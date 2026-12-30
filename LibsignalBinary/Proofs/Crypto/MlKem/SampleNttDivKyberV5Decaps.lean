/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.Spec
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs

import GeneratedLean.VDec.MlKemV5KyberDecDecomp
import GeneratedLean.CryptoAtoms
import ProofLib.Arm64.V4.Arm64WpSteps
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridges
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesExt
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize
import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
import LibsignalBinary.Proofs.Common.FastSep

/-!
# ProofLib V5 Partial-Correctness `SampleNTT` Divergence for Kyber-1024 Decapsulation

Proves that `kyber_decapsulate` (`mlkemV5KyberDec_l1`) never terminates (runs forever safely in
user space) when `¬ Kyber1024DecapsTerminates dkBs`, using PR #2448's
`ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundPartialMonNoTpidrWith_liveVeneers` and
`AtomSep.ExecAt.stop_of_partial_false_mt`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyberV5Decaps

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent SepNoStop Entails ExecAt Reaches AbiSpec AbiCallOk Dfrac MachineRegs StackBelow
  emp regsOwn ptsTo ptsToUninit stopAllowed partialStopMon stopAllowedMon sepConj_assoc sepConj_comm emp_sepConj sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left pure_sepConj_elim_left
  sepExists_intro sepExists_elim sepForall_intro sepForall_elim sepImp_intro sepImp_elim
  pers_elim pers_dup pers_mono stackFrame_ptsTo_to_uninit_len)
open AtomSep.ABI.V2 (FnSpecAt CallSig)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.SHA3 (KeccakState keccakF1600)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute (KParamDesc KExitDesc evalLoopExitArgs evalLoopParams)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak (KeccakLoopCfg checkKeccak24Flat jump_keccak24_flat_of_check)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (disjointRange)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine (
  idxTreeOfList get?_idxTreeOfList NatTrie FastEnv memWBeq memWBeq_eq_beq
  disjointRange_iff updateBytes_length updateBytes_slice_eq updateBytes_slice_disjoint
  updateBytes_getElem?_outside updateBytes_getElem? bv64_align16_or bv64_page_add_off
  ptsTo_split_slice ptsTo_merge_slice ptsTo_split_two_ordered ptsTo_split_two_disjoint ptsTo_join5
  memsetFullV4Spec memcpyFullV4Spec wpOps_cons_call_arm64 wpOps_call_memset_stack wpOps_call_memcpy_stack
  StackSeg interpStackSegs interpStackSegs_append interpStackSegs_to_uninit segsContig
  stackMatchesSegs materializeStackSegs)
open LibsignalBinary.Generated.Crypto (
  rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations13deserialize_5Atom
  rNvXs_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem6vector8portableNtNtB4_11vector_type14PortableVectorNtNtB6_6traits10Operations14deserialize_11Atom)
open GeneratedLean.VDec.MlKemV5KyberDecDecomp (
  mlkemV5KyberDec_cc mlkemV5KyberDec_ccTable mlkemV5KyberDec_hints
  mlkemV5KyberDec_l1 mlkemV5KyberDec_atom_ok mlkemV5KyberDec_no_tpidr)
open ProofLib.V4 (
  Val Ty W MemW BinOp CmpPred OvfPred Op CorePureOp Term V4Block V4Fn
  BlockId VarId SymId CallConvId AllocaId RawId V4CallSpec CallConv CallConvTable
  envGet envGetList evalCorePureOp wpOp wpOps wpTerm wpBlockStep wpBlockTerm wpBlockPartial wpFnPartial
  wpBlockPartial_fold wpBlockPartial_loop)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64CallCfg Arm64AtomCalleeDesc Arm64DataRefDesc
  arm64V4Arch allocaRes callConvToCallSig? readCallConvArgs readCallConvRets
  FrameChunksAbLayout isLiveAtomOffset AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs
  V4CallSpec.toCallSpec V4CallSpec.toAbiSpec Arm64AbiLowerSoundPartialMonNoTpidrWith
  arm64AtomBridge_abiLowerSoundPartialMonNoTpidrWith_liveVeneers abiCallOk_of_abiLowerSoundPartialMonNoTpidrWith)
open ProofLib.Core.V5 (Mem2RegPlan RegEnv StepOutcome BufMem BufCell BufReaches promoteFn interpBufMem)
open ProofLib.Arm64.V5 (arm64BufRawSem)
open VerifiedLibraries.MuslRust (memsetAtom memcpyAtom memsetSpec memcpySpec)
open LibsignalBinary.Proofs.Crypto.Spec (kyberDecapsSym)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (
  SampleNttDivergesAtPl SampleNttStuckPost SampleNttExcuseCtx sampleNttStuckPost_absorb reaches_of_sampleNttStuck)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberDecapsAtom kyberDecapsNeonAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (KyberEncapsRodataCtx KyberDecapsRodataCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  KeccakNeonPlacement KeccakNeonLoadedCtx keccakRcAtom keccak2_72_06Atom keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes keccak2_72_06SingleSpec keccak2_136_1fSingleSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (fnSpecAt_of_abiCallOk_v4_cc)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024Placement Kyber1024LoadedCtx decapsNeonCallOffs kyberCtx_memset_ok kyberCtx_memcpy_ok
  kyberCtx_keccak2_72_06_single_ok kyberCtx_keccak2_136_1f_single_ok kyberCtx_deserialize5_ok kyberCtx_deserialize11_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize (Deserialize11Ctx deserialize11Spec deserialize11Out)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (deserialize5Spec deserialize5Out)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps (ConstantTimeOpsCtx)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE rejWriteCandidates parseRej12Chunk24 parseRej12Chunk24_length_le_16
  shake128FirstBlocks_length shake128BlockAt_length shake128FirstBlocks_succ parseRej12Candidates_shake128FirstBlocks_succ)

/-! ## Section 1: `SepNoStop` & Loaded Context Projections -/

private instance instSepNoStopKyberEncapsRodataCtx (pl : LinkPlacement) : SepNoStop (KyberEncapsRodataCtx pl) := by unfold KyberEncapsRodataCtx; infer_instance
private instance instSepNoStopKyberDecapsRodataCtx (pl : LinkPlacement) : SepNoStop (KyberDecapsRodataCtx pl) := by unfold KyberDecapsRodataCtx; infer_instance
private instance instSepNoStopKeccakNeonLoadedCtx (pl : LinkPlacement) : SepNoStop (KeccakNeonLoadedCtx pl) := by unfold KeccakNeonLoadedCtx; infer_instance
private instance instSepNoStopDeserialize11Ctx (pl : LinkPlacement) : SepNoStop (Deserialize11Ctx pl) := by unfold Deserialize11Ctx; infer_instance
private instance instSepNoStopConstantTimeOpsCtx (pl : LinkPlacement) : SepNoStop (ConstantTimeOpsCtx pl) := by
  dsimp only [ConstantTimeOpsCtx, ConstantTimeOps.CompareCtx, ConstantTimeSelect.SelectSharedSecretCtx,
    ConstantTimeSelect.SelectCtCtx, ConstantTimeSelect.IsNonZeroCtx]; infer_instance
private instance instSepNoStopKyber1024LoadedCtx (pl : LinkPlacement) : SepNoStop (Kyber1024LoadedCtx pl) := by unfold Kyber1024LoadedCtx; infer_instance

local macro "sep_ac_rfl" : tactic => `(tactic| exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm))

private theorem sep_drop_all (P : SepProp) : P ⊢ emp := by sep_cancel
private theorem kyberCtx_decaps_code (pl : LinkPlacement) : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsAtom pl := by unfold Kyber1024LoadedCtx; sep_cancel
private theorem kyberCtx_decaps_neon_code (pl : LinkPlacement) : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl := by unfold Kyber1024LoadedCtx; sep_cancel
private theorem kyberCtx_decaps_rodata (pl : LinkPlacement) : Kyber1024LoadedCtx pl ⊢ KyberDecapsRodataCtx pl := by unfold Kyber1024LoadedCtx; sep_cancel
private theorem kyberCtx_keccakRc (pl : LinkPlacement) : Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded keccakRcAtom pl := by unfold Kyber1024LoadedCtx KeccakNeonLoadedCtx; sep_cancel

/-! ## Section 2: V5 Partial-Correctness Call Specs & Environment Context -/

private def msMemsetUninitV4Spec (ccId : CallConvId) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args => match args with
    | [.int .w64 dst, .int .w64 _, .int .w64 len] => ⌜dst.toNat + len.toNat ≤ 2 ^ 64⌝ ∗ |==> ptsToUninit dst len.toNat
    | _ => ⌜False⌝
  post := fun args rets => match args, rets with
    | [.int .w64 dst, .int .w64 c, .int .w64 len], [.int .w64 ret] => ⌜ret = dst⌝ ∗ ptsTo dst .full (List.replicate len.toNat (c.truncate 8))
    | _, _ => ⌜False⌝

private def msDeserV4Spec (minIn : Nat) (ccId : CallConvId) (dq : Dfrac) (inBs oldOut : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args => match args with
    | [.int .w64 inPtr, .int .w64 inLen, .int .w64 outPtr] =>
        ⌜minIn ≤ inLen.toNat ∧ inBs.length = minIn ∧ oldOut.length = 32⌝ ∗ ptsTo inPtr dq inBs ∗ ptsTo outPtr .full oldOut
    | _ => ⌜False⌝
  post := fun args rets => match args, rets with
    | [.int .w64 inPtr, .int .w64 _, .int .w64 outPtr], [] =>
        ptsTo inPtr dq inBs ∗ ∃ₛ outBs : List (BitVec 8), ⌜outBs.length = 32⌝ ∗ ptsTo outPtr .full outBs
    | _, _ => ⌜False⌝

private def msKeccak72V4Spec (ccId : CallConvId) (dqDesc dq : Dfrac) (p : BitVec 64) (msg old0 old1 : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args => match args with
    | [.int .w64 descPtr, .int .w64 out0, .int .w64 out1] =>
        ⌜msg.length < 72 ∧ p.toNat + msg.length ≤ 2 ^ 64 ∧ old0.length = 64 ∧ old1.length = 64⌝ ∗
          ptsTo descPtr dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗ ptsTo p dq msg ∗ ptsTo out0 .full old0 ∗ ptsTo out1 .full old1
    | _ => ⌜False⌝
  post := fun args rets => match args, rets with
    | [.int .w64 descPtr, .int .w64 out0, .int .w64 out1], [.int .w64 _] =>
        ptsTo descPtr dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗ ptsTo p dq msg ∗
          (∃ₛ o0 : List (BitVec 8), ⌜o0.length = 64⌝ ∗ ptsTo out0 .full o0) ∗
          (∃ₛ o1 : List (BitVec 8), ⌜o1.length = 64⌝ ∗ ptsTo out1 .full o1)
    | _, _ => ⌜False⌝

private def msKeccak136V4Spec (ccId : CallConvId) (outLen : Nat) (dqDesc dq : Dfrac) (p : BitVec 64) (msg old0 old1 : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args => match args with
    | [.int .w64 descPtr, .int .w64 out0, .int .w64 out0Len, .int .w64 out1, .int .w64 out1Len] =>
        ⌜(outLen = 32 ∨ outLen = 128) ∧ out0Len = BitVec.ofNat 64 outLen ∧ out1Len = BitVec.ofNat 64 outLen ∧
          msg.length < 2 ^ 32 ∧ p.toNat + msg.length ≤ 2 ^ 64 ∧ old0.length = outLen ∧ old1.length = outLen⌝ ∗
          ptsTo descPtr dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗ ptsTo p dq msg ∗ ptsTo out0 .full old0 ∗ ptsTo out1 .full old1
    | _ => ⌜False⌝
  post := fun args rets => match args, rets with
    | [.int .w64 descPtr, .int .w64 out0, .int .w64 _, .int .w64 out1, .int .w64 _], [.int .w64 _] =>
        ptsTo descPtr dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗ ptsTo p dq msg ∗
          (∃ₛ o0 : List (BitVec 8), ⌜o0.length = outLen⌝ ∗ ptsTo out0 .full o0) ∗
          (∃ₛ o1 : List (BitVec 8), ⌜o1.length = outLen⌝ ∗ ptsTo out1 .full o1)
    | _, _ => ⌜False⌝

private def kyberDecDivSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match mlkemV5KyberDec_hints.dataRefs.find? (fun d => d.sym == s) with
  | some d => pl.resolveTarget d.target d.addend - BitVec.ofInt 64 d.symAddend
  | none => match mlkemV5KyberDec_hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend | none => 0#64

private def kyberDecDivCalleeStack (d : Arm64AtomCalleeDesc) : Nat :=
  match d.sym with | 5 | 7 => 16 | 15 => 720 | 16 => 1136 | _ => 0

private def kyberDecDivEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := kyberDecDivSymAddr pl
  callConvs := mlkemV5KyberDec_ccTable
  callsInd := fun _ _ _ => False
  calls := fun sym ccId spec =>
    (sym = 0 ∧ ccId = 1 ∧ (spec = msMemsetUninitV4Spec 1 ∨ ∃ oldBs, spec = memsetFullV4Spec 1 oldBs)) ∨
    (sym = 2 ∧ ccId = 1 ∧ ∃ dq dstBs srcBs, spec = memcpyFullV4Spec 1 dq dstBs srcBs) ∨
    (sym = 5 ∧ ccId = 2 ∧ ∃ dq inBs oldOut, spec = msDeserV4Spec 22 2 dq inBs oldOut) ∨
    (sym = 7 ∧ ccId = 2 ∧ ∃ dq inBs oldOut, spec = msDeserV4Spec 10 2 dq inBs oldOut) ∨
    (sym = 15 ∧ ccId = 1 ∧ ∃ dqDesc dq p msg old0 old1, spec = msKeccak72V4Spec 1 dqDesc dq p msg old0 old1) ∨
    (sym = 16 ∧ ccId = 3 ∧ ∃ outLen dqDesc dq p msg old0 old1, spec = msKeccak136V4Spec 3 outLen dqDesc dq p msg old0 old1)

private theorem fnSpecAt_of_abiCallOk_bupd {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig) (hFlavor : sig.flavor = .sysv)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb, v4Spec.pre (readCallConvArgs cc rb) ⊢ |==> abiSpec.pre rb)
    (hPost : ∀ rb rb', abiSpec.post rb rb' ⊢ v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : AbiCallOk onExit addr ctx abiSpec) :
    ctx ⊢ FnSpecAt onExit addr (V4CallSpec.toCallSpec sig v4Spec) :=
  fnSpecAt_of_abiCallOk_v4_cc (abiSpec := { abiSpec with pre := fun rb => |==> abiSpec.pre rb }) hSig hFlavor hStack hPre hPost
    fun rb cap hsp hcap => AtomSep.Reaches.mono_pre (by sep_cancel)
      (AtomSep.Reaches.bupd_elim_pre (P := abiSpec.pre rb) (R := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)
        (AtomSep.Reaches.mono_pre (by sep_cancel) (hOk rb cap hsp hcap)))

set_option maxRecDepth 2000 in
private theorem kyberDecDiv_live_blocks_lt :
    ∀ bh ∈ mlkemV5KyberDec_hints.blocks, bh.dead = false → bh.off + bh.insnsLen * 4 ≤ 59116 := by decide

set_option maxRecDepth 2000 in
private theorem kyberDecDiv_relocs_lt_in_offs :
    ∀ r ∈ kyberDecapsNeonAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.offset < 59116 → r.offset ∈ decapsNeonCallOffs := by decide

private theorem kyberDecDiv_liveVeneers_ok {pl : LinkPlacement} (hpl : Kyber1024Placement pl) :
    Kyber1024LoadedCtx pl ⊢ AtomLiveVeneersLoaded kyberDecapsNeonAtom mlkemV5KyberDec_hints pl :=
  Entails.trans (sep_drop_all _) (atomLiveVeneersLoaded_of_relocs fun r hr hkind ⟨bh, hbh, hdead, _, hhi⟩ =>
    hpl.veneer_decaps r.offset (kyberDecDiv_relocs_lt_in_offs r hr hkind (by have := kyberDecDiv_live_blocks_lt bh hbh hdead; omega)))

private theorem kyberDecDiv_dataRefs_find :
    ∀ desc ∈ mlkemV5KyberDec_hints.dataRefs, mlkemV5KyberDec_hints.dataRefs.find? (fun d => d.sym == desc.sym) = some desc := by decide

private theorem kyberDecDiv_dataRefs_ok (pl : LinkPlacement) :
    ∀ desc ∈ mlkemV5KyberDec_hints.dataRefs,
      (kyberDecDivEnvCtx pl).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.resolveTarget desc.target desc.addend := fun desc h => by
  simp only [kyberDecDivEnvCtx, kyberDecDivSymAddr, kyberDecDiv_dataRefs_find desc h]; bv_omega

private theorem kyberDecDiv_syms_find :
    ∀ desc ∈ mlkemV5KyberDec_hints.syms,
      mlkemV5KyberDec_hints.dataRefs.find? (fun d => d.sym == desc.sym) = none ∧
      mlkemV5KyberDec_hints.syms.find? (fun d => d.sym == desc.sym) = some desc := by decide

private theorem kyberDecDiv_syms_ok (pl : LinkPlacement) :
    ∀ desc ∈ mlkemV5KyberDec_hints.syms,
      (kyberDecDivEnvCtx pl).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := fun desc h => by
  have ⟨h1, h2⟩ := kyberDecDiv_syms_find desc h; simp only [kyberDecDivEnvCtx, kyberDecDivSymAddr, h1, h2]

private theorem list_eq_10 {bs : List (BitVec 8)} (h : bs.length = 10) :
    bs = [bs[0]!, bs[1]!, bs[2]!, bs[3]!, bs[4]!, bs[5]!, bs[6]!, bs[7]!, bs[8]!, bs[9]!] := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp_all

private theorem list_eq_22 {bs : List (BitVec 8)} (h : bs.length = 22) :
    bs = [bs[0]!, bs[1]!, bs[2]!, bs[3]!, bs[4]!, bs[5]!, bs[6]!, bs[7]!, bs[8]!, bs[9]!, bs[10]!,
          bs[11]!, bs[12]!, bs[13]!, bs[14]!, bs[15]!, bs[16]!, bs[17]!, bs[18]!, bs[19]!, bs[20]!, bs[21]!] := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_,
    _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp_all

private theorem deserialize5Out_len (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : BitVec 8) :
    (deserialize5Out b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).length = 32 := by simp [deserialize5Out, PortableDeserializeBase.deserialize5Half]

private theorem deserialize11Out_len (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8) :
    (deserialize11Out b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21).length = 32 := by simp [deserialize11Out, PortableDeserialize.deserialize11Half]

private theorem kyberDecDiv_lowerSoundPartial {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl) :
    Arm64AbiLowerSoundPartialMonNoTpidrWith (fun _ => False) (pl.atomAddr kyberDecapsNeonAtom.id)
      (Kyber1024LoadedCtx pl) (kyberDecDivEnvCtx pl) mlkemV5KyberDec_cc
      (mlkemV5KyberDec_hints.frameSize + 1136) .sysv
      (FrameChunksAbLayout mlkemV5KyberDec_hints.frameSize mlkemV5KyberDec_hints.chunks)
      mlkemV5KyberDec_l1 := by
  refine arm64AtomBridge_abiLowerSoundPartialMonNoTpidrWith_liveVeneers
    (fun _ => False) kyberDecapsNeonAtom pl (Kyber1024LoadedCtx pl)
    mlkemV5KyberDec_ccTable mlkemV5KyberDec_cc mlkemV5KyberDec_hints mlkemV5KyberDec_l1
    (kyberDecDivEnvCtx pl) 1136 kyberDecDivCalleeStack
    rfl (by intro l hl; simp [Arm64Loc.aapcs64Preserved, mlkemV5KyberDec_cc] at hl ⊢; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (kyberCtx_decaps_neon_code pl) (kyberDecDiv_liveVeneers_ok hpl)
    mlkemV5KyberDec_atom_ok mlkemV5KyberDec_no_tpidr
    (by decide) ?_ (hDataRefs := kyberDecDiv_dataRefs_ok pl) (hSyms := kyberDecDiv_syms_ok pl)
    (hTailTop := Or.inr (Or.inr (ProofLib.Arm64.V4.arm64TailTop_of_all_not_jump26 (by decide))))
    (hProg := by decide +kernel)
  intro desc calleeCc sig spec hmem hcc hsig hcall
  have hflavor : sig.flavor = .sysv := by
    have hf : ∀ d ∈ mlkemV5KyberDec_hints.callees, d.flavor = .sysv := by decide
    rw [hf desc hmem] at hsig; unfold ProofLib.Arm64.V4.callConvToCallSig? ProofLib.Arm64.V4.callConvToCallSigAux at hsig
    cases h1 : List.mapM ProofLib.Arm64.V4.arm64LocToRegLoc? calleeCc.argLocs <;> rw [h1] at hsig
    · cases hsig
    · cases h2 : List.mapM ProofLib.Arm64.V4.arm64LocToRegLoc? calleeCc.retLocs <;> rw [h2] at hsig <;> [cases hsig; (cases hsig; rfl)]
  have hDrop : (stopAllowedMon (partialStopMon (fun _ => False)) ∗ Kyber1024LoadedCtx pl) ⊢ Kyber1024LoadedCtx pl := by sep_cancel
  have hVacAbi : ∀ addr, AbiCallOk (fun _ => False) addr (Kyber1024LoadedCtx pl) { stackNeed := 16, pre := fun _ => ⌜False⌝, post := fun _ _ => ⌜False⌝ } := fun addr rb _ _ _ => by
    refine AtomSep.Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) ?_ (AtomSep.Reaches.pure_left False.elim)
    dsimp only; exact Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (pure_sepConj_elim_left False.elim)
  have hUninit2 : ∀ {a b : BitVec 64} {n : Nat} {x y : List (BitVec 8)}, x.length = n → y.length = n → (ptsTo a .full x ∗ ptsTo b .full y) ⊢ |==> (ptsToUninit a n ∗ ptsToUninit b n) := fun hx hy =>
    Entails.trans (sepConj_mono (stackFrame_ptsTo_to_uninit_len hx) (stackFrame_ptsTo_to_uninit_len hy)) (AtomSep.bupd_sepConj ..)
  have hExLen : ∀ {p : BitVec 64} {n : Nat} {bs : List (BitVec 8)}, bs.length = n → ptsTo p .full bs ⊢ (∃ₛ out : List (BitVec 8), ⌜out.length = n⌝ ∗ ptsTo p .full out) := fun {p n bs} h =>
    Entails.trans (pure_sepConj_intro_left h (Entails.refl _)) (sepExists_intro (fun out => ⌜out.length = n⌝ ∗ ptsTo p .full out) bs)
  fin_cases hmem <;> dsimp only at hcc hsig hcall ⊢
  · rcases hcall with ⟨_, _, hms⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try contradiction
    dsimp [mlkemV5KyberDec_ccTable, CallConvTable.lookup] at hcc; cases hcc; refine ⟨rfl, Entails.trans hDrop ?_⟩; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
    rcases hms with rfl | ⟨oldBs, rfl⟩
    · refine fnSpecAt_of_abiCallOk_bupd (hOk := KyberEncapsCtx.kyberCtx_memset_uninit_ok hpl) hsig hflavor (by simp [VerifiedLibraries.MuslRust.memsetUninitSpec, kyberDecDivCalleeStack])
        (fun rb => by dsimp [msMemsetUninitV4Spec, VerifiedLibraries.MuslRust.memsetUninitSpec, readCallConvArgs, Arm64Loc.readMachineRegs]; exact AtomSep.bupd_frame_l _ _)
        (fun rb rb' => by dsimp [msMemsetUninitV4Spec, VerifiedLibraries.MuslRust.memsetUninitSpec, readCallConvArgs, readCallConvRets, Arm64Loc.readMachineRegs, BitVec.truncate]; rw [sepConj_comm]; exact Entails.refl _)
    · refine fnSpecAt_of_abiCallOk_v4_cc (hOk := kyberCtx_memset_ok hpl oldBs) hsig hflavor (by simp [memsetSpec, kyberDecDivCalleeStack])
        (fun rb => by dsimp [memsetFullV4Spec, memsetSpec, readCallConvArgs, Arm64Loc.readMachineRegs, ProofLib.V4.Val.as64]; exact Entails.refl _)
        (fun rb rb' => by dsimp [memsetFullV4Spec, memsetSpec, readCallConvArgs, readCallConvRets, Arm64Loc.readMachineRegs, ProofLib.V4.Val.as64, BitVec.truncate, List.map, List.getD, MachineRegs.readGpr]; simp only [List.cons.injEq, and_true, Val.int.injEq, heq_eq_eq, true_and]; exact Entails.refl _)
  · rcases hcall with ⟨h, _⟩ | ⟨_, _, dq, dstBs, srcBs, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try contradiction
    dsimp [mlkemV5KyberDec_ccTable, CallConvTable.lookup] at hcc; cases hcc; refine ⟨rfl, Entails.trans hDrop ?_⟩; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
    refine fnSpecAt_of_abiCallOk_v4_cc (hOk := kyberCtx_memcpy_ok hpl dq dstBs srcBs) hsig hflavor (by simp [memcpySpec, kyberDecDivCalleeStack])
      (fun rb => by dsimp [memcpyFullV4Spec, memcpySpec, readCallConvArgs, Arm64Loc.readMachineRegs, ProofLib.V4.Val.as64]; exact Entails.refl _)
      (fun rb rb' => by dsimp [memcpyFullV4Spec, memcpySpec, readCallConvArgs, readCallConvRets, Arm64Loc.readMachineRegs, ProofLib.V4.Val.as64, List.map, List.getD, MachineRegs.readGpr]; simp only [List.cons.injEq, and_true, Val.int.injEq, heq_eq_eq, true_and]; exact Entails.refl _)
  · rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, dq, inBs, oldOut, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try contradiction
    dsimp [mlkemV5KyberDec_ccTable, CallConvTable.lookup] at hcc; cases hcc; refine ⟨rfl, Entails.trans hDrop ?_⟩
    by_cases hlen : inBs.length = 22
    · have hEq := list_eq_22 hlen; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
      refine fnSpecAt_of_abiCallOk_bupd (hOk := kyberCtx_deserialize11_ok hpl dq inBs[0]! inBs[1]! inBs[2]! inBs[3]! inBs[4]! inBs[5]! inBs[6]! inBs[7]! inBs[8]! inBs[9]! inBs[10]! inBs[11]! inBs[12]! inBs[13]! inBs[14]! inBs[15]! inBs[16]! inBs[17]! inBs[18]! inBs[19]! inBs[20]! inBs[21]!) hsig hflavor (by simp [deserialize11Spec, kyberDecDivCalleeStack])
        (fun rb => by dsimp [msDeserV4Spec, deserialize11Spec, readCallConvArgs]; exact pure_sepConj_elim_left fun ⟨h22, _, hold⟩ => Entails.trans (sepConj_mono (Entails.refl _) (stackFrame_ptsTo_to_uninit_len hold)) (Entails.trans (AtomSep.bupd_frame_l ..) (AtomSep.bupd_mono (by rw [← hEq]; exact pure_sepConj_intro_left h22 (Entails.refl _)))))
        (fun rb rb' => by dsimp [msDeserV4Spec, deserialize11Spec, readCallConvArgs, readCallConvRets]; rw [← hEq]; exact sepConj_mono (Entails.refl _) (hExLen (deserialize11Out_len ..)))
    · exact fnSpecAt_of_abiCallOk_v4_cc (hOk := hVacAbi _) hsig hflavor (by simp [kyberDecDivCalleeStack]) (fun rb => by dsimp [msDeserV4Spec, readCallConvArgs]; exact pure_sepConj_elim_left fun hp => False.elim (hlen hp.2.1)) (fun _ _ => Entails.trans (by rw [sepConj_emp]; exact Entails.refl _) (pure_sepConj_elim_left False.elim))
  · rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, dq, inBs, oldOut, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try contradiction
    dsimp [mlkemV5KyberDec_ccTable, CallConvTable.lookup] at hcc; cases hcc; refine ⟨rfl, Entails.trans hDrop ?_⟩
    by_cases hlen : inBs.length = 10
    · have hEq := list_eq_10 hlen; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
      refine fnSpecAt_of_abiCallOk_bupd (hOk := kyberCtx_deserialize5_ok hpl dq inBs[0]! inBs[1]! inBs[2]! inBs[3]! inBs[4]! inBs[5]! inBs[6]! inBs[7]! inBs[8]! inBs[9]!) hsig hflavor (by simp [deserialize5Spec, kyberDecDivCalleeStack])
        (fun rb => by dsimp [msDeserV4Spec, deserialize5Spec, readCallConvArgs]; exact pure_sepConj_elim_left fun ⟨h10, _, hold⟩ => Entails.trans (sepConj_mono (Entails.refl _) (stackFrame_ptsTo_to_uninit_len hold)) (Entails.trans (AtomSep.bupd_frame_l ..) (AtomSep.bupd_mono (by rw [← hEq]; exact pure_sepConj_intro_left h10 (Entails.refl _)))))
        (fun rb rb' => by dsimp [msDeserV4Spec, deserialize5Spec, readCallConvArgs, readCallConvRets]; rw [← hEq]; exact sepConj_mono (Entails.refl _) (hExLen (deserialize5Out_len ..)))
    · exact fnSpecAt_of_abiCallOk_v4_cc (hOk := hVacAbi _) hsig hflavor (by simp [kyberDecDivCalleeStack]) (fun rb => by dsimp [msDeserV4Spec, readCallConvArgs]; exact pure_sepConj_elim_left fun hp => False.elim (hlen hp.2.1)) (fun _ _ => Entails.trans (by rw [sepConj_emp]; exact Entails.refl _) (pure_sepConj_elim_left False.elim))
  · rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, dqDesc, dq, p, msg, old0, old1, rfl⟩ | ⟨h, _⟩ <;> try contradiction
    dsimp [mlkemV5KyberDec_ccTable, CallConvTable.lookup] at hcc; cases hcc; refine ⟨rfl, Entails.trans hDrop ?_⟩; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
    refine fnSpecAt_of_abiCallOk_bupd (hOk := kyberCtx_keccak2_72_06_single_ok hk dqDesc dq p msg) hsig hflavor (by simp [keccak2_72_06SingleSpec, kyberDecDivCalleeStack])
      (fun rb => by dsimp [msKeccak72V4Spec, keccak2_72_06SingleSpec, readCallConvArgs]; exact pure_sepConj_elim_left fun ⟨hml, hp64, h0, h1⟩ => Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (hUninit2 h0 h1))) (Entails.trans (Entails.trans (sepConj_mono (Entails.refl _) (AtomSep.bupd_frame_l ..)) (AtomSep.bupd_frame_l ..)) (AtomSep.bupd_mono (pure_sepConj_intro_left ⟨hml, hp64⟩ (Entails.refl _)))))
      (fun rb rb' => by dsimp [msKeccak72V4Spec, keccak2_72_06SingleSpec, readCallConvArgs, readCallConvRets]; exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (hExLen (CryptoGames.SHA3.sha3_512 msg).2) (hExLen (CryptoGames.SHA3.sha3_512 msg).2))))
  · rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, outLen, dqDesc, dq, p, msg, old0, old1, rfl⟩ <;> try contradiction
    dsimp [mlkemV5KyberDec_ccTable, CallConvTable.lookup] at hcc; cases hcc; refine ⟨rfl, Entails.trans hDrop ?_⟩; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
    refine fnSpecAt_of_abiCallOk_bupd (hOk := kyberCtx_keccak2_136_1f_single_ok hk outLen dqDesc dq p msg) hsig hflavor (by simp [keccak2_136_1fSingleSpec, kyberDecDivCalleeStack])
      (fun rb => by dsimp [msKeccak136V4Spec, keccak2_136_1fSingleSpec, readCallConvArgs]; exact pure_sepConj_elim_left fun ⟨hol, hx2, hx4, hml, hp64, h0, h1⟩ => Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (hUninit2 h0 h1))) (Entails.trans (Entails.trans (sepConj_mono (Entails.refl _) (AtomSep.bupd_frame_l ..)) (AtomSep.bupd_frame_l ..)) (AtomSep.bupd_mono (pure_sepConj_intro_left ⟨hol, hx2, hx4, hml, hp64⟩ (Entails.refl _)))))
      (fun rb rb' => by dsimp [msKeccak136V4Spec, keccak2_136_1fSingleSpec, readCallConvArgs, readCallConvRets]; exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (hExLen (CryptoGames.SHA3.shake256 outLen msg).2) (hExLen (CryptoGames.SHA3.shake256 outLen msg).2))))
  · dsimp [kyberDecDivEnvCtx] at hcall; rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
  · dsimp [kyberDecDivEnvCtx] at hcall; rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction

/-! ## Section 3: Partial WP Abbreviations, `BufReaches` Bridge, & Keccak-24 Partial Lift -/

private abbrev wpP (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64) (b : BlockId) (vs : List Val) :
    SepProp :=
  wpBlockPartial arm64V4Arch .erased envCtx { tlsBase := 0#64 } mlkemV5KyberDec_l1 ab
    (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) b vs

private abbrev wpPStep (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (jump : BlockId → List Val → SepProp) (b : BlockId) (vs : List Val) : SepProp :=
  wpBlockStep arm64V4Arch .erased envCtx { tlsBase := 0#64 } mlkemV5KyberDec_l1 ab
    (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) jump b vs

/-! ## Section 3b: Shared Helpers (`rodata` base aliases, `SepProp` combinators, multi-slice carving) -/

private theorem sep_false_r {P Q : SepProp} : (P ∗ ⌜False⌝) ⊢ Q := by
  rw [sepConj_comm]
  exact pure_sepConj_elim_left False.elim

private theorem pure_sep_elim_l {φ : Prop} {P Q : SepProp} (h : φ → P ⊢ Q) : (⌜φ⌝ ∗ P) ⊢ Q :=
  pure_sepConj_elim_left h

private theorem sepExists_elim_l {α : Type} {Φ : α → SepProp} {R Q : SepProp}
    (h : ∀ x : α, (Φ x ∗ R) ⊢ Q) : ((∃ₛ x, Φ x) ∗ R) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]
  exact sepExists_elim h

private theorem ab0_mod16_of_frameChunks {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayout mlkemV5KyberDec_hints.frameSize mlkemV5KyberDec_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases hAb with ⟨sp0, hsp0, rfl⟩
  have hMod : (ProofLib.Arm64.V4.frameChunkAllocaOff mlkemV5KyberDec_hints.frameSize
      mlkemV5KyberDec_hints.chunks 0) % 16 = 0 := by decide
  change (sp0 + BitVec.ofInt 64 (ProofLib.Arm64.V4.frameChunkAllocaOff
    mlkemV5KyberDec_hints.frameSize mlkemV5KyberDec_hints.chunks 0)).toNat % 16 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

private def kyberDecRoBaseOff (s : SymId) : Option (SymId × Nat) :=
  match s with
  | 6 => some (6, 0)
  | 8 => some (6, 134)
  | 10 => some (6, 248)
  | 12 => some (6, 124)
  | _ => none

private theorem kyberDecRoBaseOff_sound (pl : LinkPlacement) {s s0 : SymId} {baseOff : Nat}
    (h : kyberDecRoBaseOff s = some (s0, baseOff)) :
    kyberDecDivSymAddr pl s = kyberDecDivSymAddr pl s0 + BitVec.ofNat 64 baseOff := by
  have hSym : ∀ (s : Nat) (atom : AtomSep.ObjLink.ObjDataAtom) (addend : Nat),
      mlkemV5KyberDec_hints.dataRefs.find? (fun d => d.sym == s) = none →
      (mlkemV5KyberDec_hints.syms.find? (fun d => d.sym == s)).map (fun d => (d.target, d.addend)) =
        some (.atom atom.id 0, (addend : Int)) →
      kyberDecDivSymAddr pl s = pl.atomAddr atom.id + BitVec.ofNat 64 addend := by
    intro s atom addend hnone hf
    cases hf0 : mlkemV5KyberDec_hints.syms.find? (fun d => d.sym == s) with
    | none => simp [hf0] at hf
    | some d =>
        simp only [hf0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
        rcases hf with ⟨ht, ha⟩
        simp only [kyberDecDivSymAddr, hnone, hf0, ht, ha, AtomSep.ObjLink.LinkPlacement.resolveTarget,
          AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.ofInt_natCast]
        bv_omega
  have h6 := hSym 6 Ntt1024Rodata.zetaAtom 0 (by decide) (by decide)
  match s, h with
  | 6, h => cases h; rw [h6]; bv_omega
  | 8, h => cases h; rw [h6, hSym 8 Ntt1024Rodata.zetaAtom 134 (by decide) (by decide)]; bv_omega
  | 10, h => cases h; rw [h6, hSym 10 Ntt1024Rodata.zetaAtom 248 (by decide) (by decide)]; bv_omega
  | 12, h => cases h; rw [h6, hSym 12 Ntt1024Rodata.zetaAtom 124 (by decide) (by decide)]; bv_omega

private theorem slice32_eq_keccakSlicePairBytes {stack : List (BitVec 8)} {dOff : Nat} {p : BitVec 64} {msgLen : Nat}
    (hD : dOff + 32 ≤ stack.length)
    (h0 : Val.decodeLE .w64 ((stack.drop dOff).take 8) = .int .w64 p)
    (h1 : Val.decodeLE .w64 ((stack.drop (dOff + 8)).take 8) = .int .w64 (BitVec.ofNat 64 msgLen))
    (h2 : Val.decodeLE .w64 ((stack.drop (dOff + 16)).take 8) = .int .w64 p)
    (h3 : Val.decodeLE .w64 ((stack.drop (dOff + 24)).take 8) = .int .w64 (BitVec.ofNat 64 msgLen)) :
    (stack.drop dOff).take 32 = keccakSlicePairBytes p msgLen p msgLen := by
  have hEnc : ∀ (off : Nat) (v : BitVec 64), off + 8 ≤ stack.length →
      Val.decodeLE .w64 ((stack.drop off).take 8) = .int .w64 v → (stack.drop off).take 8 = leBytes64 v := fun off v hB hDec => by
    have hEq := Val.encodeLE_decodeLE .w64 (bs := (stack.drop off).take 8) (by simp; omega); rw [hDec] at hEq; exact hEq.symm
  have hSp : ∀ o m n, (stack.drop o).take (m + n) = (stack.drop o).take m ++ (stack.drop (o + m)).take n := fun o m n => by
    rw [List.take_add, List.drop_drop, Nat.add_comm]
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) by rfl, hSp, hSp, hSp, show dOff + 8 + 8 = dOff + 16 by omega,
    show dOff + 16 + 8 = dOff + 24 by omega, hEnc dOff p (by omega) h0, hEnc (dOff + 8) _ (by omega) h1,
    hEnc (dOff + 16) p (by omega) h2, hEnc (dOff + 24) _ (by omega) h3]
  unfold keccakSlicePairBytes; simp only [List.append_assoc, leBytes64]

private theorem ptsTo_borrow_one {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {o l : Nat} (h : o + l ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64) :
    ∃ R : SepProp, ptsTo base dq bs = (ptsTo (base + BitVec.ofNat 64 o) dq ((bs.drop o).take l) ∗ R) :=
  ⟨_, by rw [ptsTo_split_slice h hBnd]; sep_ac_rfl⟩

private theorem ptsTo_split_two_ordered_upd2 {base : BitVec 64} {bs : List (BitVec 8)}
    {o1 l1 o2 l2 : Nat} (hOrd : o1 + l1 ≤ o2) (hEnd : o2 + l2 ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take o1) ∗ ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
       ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗ ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2))) ∧
    ∀ p1 p2 : List (BitVec 8), p1.length = l1 → p2.length = l2 →
      (ptsTo base .full (bs.take o1) ∗ ptsTo (base + BitVec.ofNat 64 o1) .full p1 ∗
       ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full p2 ∗ ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2))) =
      ptsTo base .full (ProofLib.Core.V5.updateBytes (ProofLib.Core.V5.updateBytes bs o1 p1) o2 p2) := by
  refine ⟨ptsTo_split_two_ordered hOrd hEnd hBnd, fun p1 p2 hp1 hp2 => ?_⟩
  have hJ := ptsTo_join5 (base := base) (dq := .full) (a := bs.take o1) (b := p1)
    (c := (bs.drop (o1 + l1)).take (o2 - (o1 + l1))) (d := p2) (e := bs.drop (o2 + l2))
    (n1 := o1) (n2 := l1) (n3 := o2 - (o1 + l1)) (n4 := l2) (by simp; omega) hp1 (by simp; omega) hp2 (by simp [hp1, hp2]; omega)
  rw [show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega] at hJ; rw [hJ]; congr 1
  have hU1 : ProofLib.Core.V5.updateBytes bs o1 p1 =
      (bs.take o1 ++ p1 ++ (bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ++ ((bs.drop o2).take l2 ++ bs.drop (o2 + l2)) := by
    have hD1 : bs.drop (o1 + l1) = (bs.drop (o1 + l1)).take (o2 - (o1 + l1)) ++ bs.drop o2 := by
      conv_lhs => rw [← List.take_append_drop (o2 - (o1 + l1)) (bs.drop (o1 + l1))]
      rw [List.drop_drop, show (o1 + l1) + (o2 - (o1 + l1)) = o2 by omega]
    have hD2 : bs.drop o2 = (bs.drop o2).take l2 ++ bs.drop (o2 + l2) := by
      conv_lhs => rw [← List.take_append_drop l2 (bs.drop o2)]; rw [List.drop_drop]
    unfold ProofLib.Core.V5.updateBytes; conv_lhs => rw [hp1, hD1, hD2]
    simp only [List.append_assoc]
  have hL1 : (bs.take o1 ++ p1 ++ (bs.drop (o1 + l1)).take (o2 - (o1 + l1))).length = o2 := by simp [hp1]; omega
  have hL2 : ((bs.drop o2).take l2).length = l2 := by simp; omega
  have hTake2 : (ProofLib.Core.V5.updateBytes bs o1 p1).take o2 = bs.take o1 ++ p1 ++ (bs.drop (o1 + l1)).take (o2 - (o1 + l1)) := by
    rw [hU1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hDrop2 : (ProofLib.Core.V5.updateBytes bs o1 p1).drop (o2 + l2) = bs.drop (o2 + l2) := by
    rw [hU1, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hL1, show o2 + l2 - o2 = l2 by omega,
      List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hL2, Nat.sub_self, List.drop_zero]
  change _ = (ProofLib.Core.V5.updateBytes bs o1 p1).take o2 ++ p2 ++ (ProofLib.Core.V5.updateBytes bs o1 p1).drop (o2 + p2.length)
  rw [hp2, hTake2, hDrop2]

private theorem ptsTo_borrow_from_gaps1 {base : BitVec 64} {bs : List (BitVec 8)}
    {o1 l1 o2 l2 r lr : Nat}
    (hOrd : o1 + l1 ≤ o2) (hEnd : o2 + l2 ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64)
    (hR : r + lr ≤ bs.length) (hD1 : r + lr ≤ o1 ∨ o1 + l1 ≤ r) (hD2 : r + lr ≤ o2 ∨ o2 + l2 ≤ r) :
    ∃ R : SepProp,
      (ptsTo base .full (bs.take o1) ∗
       ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
       ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2))) =
      (ptsTo (base + BitVec.ofNat 64 r) .full ((bs.drop r).take lr) ∗ R) := by
  let g0 := ptsTo base .full (bs.take o1)
  let g1 := ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1)))
  let g2 := ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2))
  by_cases hG0 : r + lr ≤ o1
  · have ⟨R0, hE⟩ := ptsTo_borrow_one (base := base) (dq := .full) (bs := bs.take o1) (o := r) (l := lr) (by simp; omega) (by simp; omega)
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)] at hE
    exact ⟨R0 ∗ g1 ∗ g2, by show g0 ∗ g1 ∗ g2 = _; dsimp only [g0]; rw [hE]; sep_ac_rfl⟩
  · by_cases hG1 : r + lr ≤ o2
    · have ⟨R1, hE⟩ := ptsTo_borrow_one (base := base + BitVec.ofNat 64 (o1 + l1)) (dq := .full)
        (bs := (bs.drop (o1 + l1)).take (o2 - (o1 + l1))) (o := r - (o1 + l1)) (l := lr) (by simp; omega) (by simp; omega)
      rw [MlKemV5SymEngine.bv64_add_ofNat_add, MlKemV5SymEngine.slice_of_slice (by omega), show o1 + l1 + (r - (o1 + l1)) = r by omega] at hE
      exact ⟨g0 ∗ R1 ∗ g2, by show g0 ∗ g1 ∗ g2 = _; dsimp only [g1]; rw [hE]; sep_ac_rfl⟩
    · have ⟨R2, hE⟩ := ptsTo_borrow_one (base := base + BitVec.ofNat 64 (o2 + l2)) (dq := .full)
        (bs := bs.drop (o2 + l2)) (o := r - (o2 + l2)) (l := lr) (by simp; omega) (by simp; omega)
      rw [MlKemV5SymEngine.bv64_add_ofNat_add, List.drop_drop, show o2 + l2 + (r - (o2 + l2)) = r by omega] at hE
      exact ⟨g0 ∗ g1 ∗ R2, by show g0 ∗ g1 ∗ g2 = _; dsimp only [g2]; rw [hE]; sep_ac_rfl⟩

private theorem ptsTo_borrow_from_gaps2 {base : BitVec 64} {bs : List (BitVec 8)}
    {o1 l1 o2 l2 r1 lr1 r2 lr2 : Nat}
    (hOrd : o1 + l1 ≤ o2) (hEnd : o2 + l2 ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64)
    (hR1 : r1 + lr1 ≤ bs.length) (hR2 : r2 + lr2 ≤ bs.length)
    (h11 : r1 + lr1 ≤ o1 ∨ o1 + l1 ≤ r1) (h12 : r1 + lr1 ≤ o2 ∨ o2 + l2 ≤ r1)
    (h21 : r2 + lr2 ≤ o1 ∨ o1 + l1 ≤ r2) (h22 : r2 + lr2 ≤ o2 ∨ o2 + l2 ≤ r2)
    (h12r : r1 + lr1 ≤ r2 ∨ r2 + lr2 ≤ r1) :
    ∃ R : SepProp,
      (ptsTo base .full (bs.take o1) ∗
       ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
       ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2))) =
      (ptsTo (base + BitVec.ofNat 64 r1) .full ((bs.drop r1).take lr1) ∗
       ptsTo (base + BitVec.ofNat 64 r2) .full ((bs.drop r2).take lr2) ∗ R) := by
  let g0 := ptsTo base .full (bs.take o1)
  let g1 := ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1)))
  let g2 := ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2))
  have hB1 : ∀ (k : Fin 3) (r lr : Nat),
      (k.val = 0 → r + lr ≤ o1) → (k.val = 1 → o1 + l1 ≤ r ∧ r + lr ≤ o2) → (k.val = 2 → o2 + l2 ≤ r ∧ r + lr ≤ bs.length) →
      ∃ R : SepProp, (match k.val with | 0 => g0 | 1 => g1 | _ => g2) =
        (ptsTo (base + BitVec.ofNat 64 r) .full ((bs.drop r).take lr) ∗ R) := by
    intro k r lr h0 h1 h2; fin_cases k
    · have ⟨R, hE⟩ := ptsTo_borrow_one (base := base) (dq := .full) (bs := bs.take o1) (o := r) (l := lr) (by simp; have := h0 rfl; omega) (by simp; omega)
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by have := h0 rfl; omega)] at hE; exact ⟨R, hE⟩
    · have ⟨ha, hb⟩ := h1 rfl
      have ⟨R, hE⟩ := ptsTo_borrow_one (base := base + BitVec.ofNat 64 (o1 + l1)) (dq := .full)
        (bs := (bs.drop (o1 + l1)).take (o2 - (o1 + l1))) (o := r - (o1 + l1)) (l := lr) (by simp; omega) (by simp; omega)
      rw [MlKemV5SymEngine.bv64_add_ofNat_add, MlKemV5SymEngine.slice_of_slice (by omega), show o1 + l1 + (r - (o1 + l1)) = r by omega] at hE; exact ⟨R, hE⟩
    · have ⟨ha, hb⟩ := h2 rfl
      have ⟨R, hE⟩ := ptsTo_borrow_one (base := base + BitVec.ofNat 64 (o2 + l2)) (dq := .full)
        (bs := bs.drop (o2 + l2)) (o := r - (o2 + l2)) (l := lr) (by simp; omega) (by simp; omega)
      rw [MlKemV5SymEngine.bv64_add_ofNat_add, List.drop_drop, show o2 + l2 + (r - (o2 + l2)) = r by omega] at hE; exact ⟨R, hE⟩
  have hB2 : ∀ (k : Fin 3),
      (k.val = 0 → r1 + lr1 ≤ o1 ∧ r2 + lr2 ≤ o1) →
      (k.val = 1 → o1 + l1 ≤ r1 ∧ r1 + lr1 ≤ o2 ∧ o1 + l1 ≤ r2 ∧ r2 + lr2 ≤ o2) →
      (k.val = 2 → o2 + l2 ≤ r1 ∧ o2 + l2 ≤ r2) →
      ∃ R : SepProp, (match k.val with | 0 => g0 | 1 => g1 | _ => g2) =
        (ptsTo (base + BitVec.ofNat 64 r1) .full ((bs.drop r1).take lr1) ∗
         ptsTo (base + BitVec.ofNat 64 r2) .full ((bs.drop r2).take lr2) ∗ R) := by
    intro k h0 h1 h2; fin_cases k
    · have ⟨ha, hb⟩ := h0 rfl
      have ⟨R, hE, _⟩ := ptsTo_split_two_disjoint (base := base) (dq := .full) (bs := bs.take o1) (o1 := r1) (l1 := lr1) (o2 := r2) (l2 := lr2) (by simp; omega) (by simp; omega) h12r (by simp; omega)
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.take_take, Nat.min_eq_left (by omega)] at hE; exact ⟨R, hE⟩
    · have ⟨ha1, hb1, ha2, hb2⟩ := h1 rfl
      have ⟨R, hE, _⟩ := ptsTo_split_two_disjoint (base := base + BitVec.ofNat 64 (o1 + l1)) (dq := .full)
        (bs := (bs.drop (o1 + l1)).take (o2 - (o1 + l1))) (o1 := r1 - (o1 + l1)) (l1 := lr1) (o2 := r2 - (o1 + l1)) (l2 := lr2) (by simp; omega) (by simp; omega) (by omega) (by simp; omega)
      rw [MlKemV5SymEngine.bv64_add_ofNat_add, MlKemV5SymEngine.bv64_add_ofNat_add,
        MlKemV5SymEngine.slice_of_slice (by omega), MlKemV5SymEngine.slice_of_slice (by omega),
        show o1 + l1 + (r1 - (o1 + l1)) = r1 by omega, show o1 + l1 + (r2 - (o1 + l1)) = r2 by omega] at hE; exact ⟨R, hE⟩
    · have ⟨ha1, ha2⟩ := h2 rfl
      have ⟨R, hE, _⟩ := ptsTo_split_two_disjoint (base := base + BitVec.ofNat 64 (o2 + l2)) (dq := .full)
        (bs := bs.drop (o2 + l2)) (o1 := r1 - (o2 + l2)) (l1 := lr1) (o2 := r2 - (o2 + l2)) (l2 := lr2) (by simp; omega) (by simp; omega) (by omega) (by simp; omega)
      rw [MlKemV5SymEngine.bv64_add_ofNat_add, MlKemV5SymEngine.bv64_add_ofNat_add, List.drop_drop, List.drop_drop,
        show o2 + l2 + (r1 - (o2 + l2)) = r1 by omega, show o2 + l2 + (r2 - (o2 + l2)) = r2 by omega] at hE; exact ⟨R, hE⟩
  let k1 : Fin 3 := if r1 + lr1 ≤ o1 then ⟨0, by decide⟩ else if r1 + lr1 ≤ o2 then ⟨1, by decide⟩ else ⟨2, by decide⟩
  let k2 : Fin 3 := if r2 + lr2 ≤ o1 then ⟨0, by decide⟩ else if r2 + lr2 ≤ o2 then ⟨1, by decide⟩ else ⟨2, by decide⟩
  have hPair : ∀ (a b : Fin 3),
      (a.val = 0 → r1 + lr1 ≤ o1) → (a.val = 1 → o1 + l1 ≤ r1 ∧ r1 + lr1 ≤ o2) → (a.val = 2 → o2 + l2 ≤ r1) →
      (b.val = 0 → r2 + lr2 ≤ o1) → (b.val = 1 → o1 + l1 ≤ r2 ∧ r2 + lr2 ≤ o2) → (b.val = 2 → o2 + l2 ≤ r2) →
      ∃ R : SepProp, (g0 ∗ g1 ∗ g2) =
        (ptsTo (base + BitVec.ofNat 64 r1) .full ((bs.drop r1).take lr1) ∗
         ptsTo (base + BitVec.ofNat 64 r2) .full ((bs.drop r2).take lr2) ∗ R) := by
    intro a b ha0 ha1 ha2 hb0 hb1 hb2
    by_cases hab : a = b
    · subst hab
      have ⟨R, hE⟩ := hB2 a (fun h => ⟨ha0 h, hb0 h⟩) (fun h => ⟨(ha1 h).1, (ha1 h).2, (hb1 h).1, (hb1 h).2⟩) (fun h => ⟨ha2 h, hb2 h⟩)
      rcases a with ⟨av, ha⟩
      match av, ha, hE with
      | 0, _, hE => exact ⟨R ∗ g1 ∗ g2, by change g0 = _ at hE; rw [hE]; sep_ac_rfl⟩
      | 1, _, hE => exact ⟨g0 ∗ R ∗ g2, by change g1 = _ at hE; rw [hE]; sep_ac_rfl⟩
      | 2, _, hE => exact ⟨g0 ∗ g1 ∗ R, by change g2 = _ at hE; rw [hE]; sep_ac_rfl⟩
    · have ⟨Ra, hEa⟩ := hB1 a r1 lr1 ha0 ha1 (fun h => ⟨ha2 h, hR1⟩)
      have ⟨Rb, hEb⟩ := hB1 b r2 lr2 hb0 hb1 (fun h => ⟨hb2 h, hR2⟩)
      rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
      match av, bv, ha, hb, hEa, hEb with
      | 0, 1, _, _, hEa, hEb => exact ⟨Ra ∗ Rb ∗ g2, by change g0 = _ at hEa; change g1 = _ at hEb; rw [hEa, hEb]; sep_ac_rfl⟩
      | 0, 2, _, _, hEa, hEb => exact ⟨Ra ∗ g1 ∗ Rb, by change g0 = _ at hEa; change g2 = _ at hEb; rw [hEa, hEb]; sep_ac_rfl⟩
      | 1, 0, _, _, hEa, hEb => exact ⟨Rb ∗ Ra ∗ g2, by change g1 = _ at hEa; change g0 = _ at hEb; rw [hEa, hEb]; sep_ac_rfl⟩
      | 1, 2, _, _, hEa, hEb => exact ⟨g0 ∗ Ra ∗ Rb, by change g1 = _ at hEa; change g2 = _ at hEb; rw [hEa, hEb]; sep_ac_rfl⟩
      | 2, 0, _, _, hEa, hEb => exact ⟨Rb ∗ g1 ∗ Ra, by change g2 = _ at hEa; change g0 = _ at hEb; rw [hEa, hEb]; sep_ac_rfl⟩
      | 2, 1, _, _, hEa, hEb => exact ⟨g0 ∗ Rb ∗ Ra, by change g2 = _ at hEa; change g1 = _ at hEb; rw [hEa, hEb]; sep_ac_rfl⟩
      | 0, 0, _, _, _, _ | 1, 1, _, _, _, _ | 2, 2, _, _, _, _ => exact absurd rfl hab
  exact hPair k1 k2
    (by dsimp [k1]; split <;> [omega; split <;> omega]) (by dsimp [k1]; split <;> [omega; split <;> omega]) (by dsimp [k1]; split <;> [omega; split <;> omega])
    (by dsimp [k2]; split <;> [omega; split <;> omega]) (by dsimp [k2]; split <;> [omega; split <;> omega]) (by dsimp [k2]; split <;> [omega; split <;> omega])

private theorem ptsTo_carve_keccak_stack {ab0 skPtr ctPtr : BitVec 64} {dqSk dqCt : Dfrac}
    {stack skBs ctBs : List (BitVec 8)}
    (hLen : stack.length = 34800) (hSkLen : skBs.length = 3168) (hCtLen : ctBs.length = 1568)
    {dOff o0 o1 outLen pBase pOff msgLen : Nat}
    (hD : dOff + 32 ≤ 34800) (hO0 : o0 + outLen ≤ 34800) (hO1 : o1 + outLen ≤ 34800)
    (hDO0 : dOff + 32 ≤ o0 ∨ o0 + outLen ≤ dOff)
    (hDO1 : dOff + 32 ≤ o1 ∨ o1 + outLen ≤ dOff)
    (hO01 : o0 + outLen ≤ o1 ∨ o1 + outLen ≤ o0)
    (hP : (pBase = 0 ∧ pOff + msgLen ≤ 34800 ∧ (pOff + msgLen ≤ dOff ∨ dOff + 32 ≤ pOff) ∧
            (pOff + msgLen ≤ o0 ∨ o0 + outLen ≤ pOff) ∧ (pOff + msgLen ≤ o1 ∨ o1 + outLen ≤ pOff)) ∨
          (pBase = 1 ∧ pOff + msgLen ≤ 3168) ∨
          (pBase = 2 ∧ pOff + msgLen ≤ 1568)) :
    let pAddr := match pBase with | 0 => ab0 | 1 => skPtr | 2 => ctPtr | _ => 0#64
    let dqP := match pBase with | 0 => Dfrac.full | 1 => dqSk | 2 => dqCt | _ => Dfrac.full
    let pBs := match pBase with | 0 => stack | 1 => skBs | 2 => ctBs | _ => []
    ∃ R : SepProp,
      ((ptsTo ab0 .full stack ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs) =
        (ptsTo (ab0 + BitVec.ofNat 64 dOff) .full ((stack.drop dOff).take 32) ∗
         ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen) ∗
         ptsTo (ab0 + BitVec.ofNat 64 o0) .full ((stack.drop o0).take outLen) ∗
         ptsTo (ab0 + BitVec.ofNat 64 o1) .full ((stack.drop o1).take outLen) ∗ R)) ∧
      (∀ new0 new1 : List (BitVec 8), new0.length = outLen → new1.length = outLen →
        (ptsTo (ab0 + BitVec.ofNat 64 dOff) .full ((stack.drop dOff).take 32) ∗
         ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen) ∗
         ptsTo (ab0 + BitVec.ofNat 64 o0) .full new0 ∗
         ptsTo (ab0 + BitVec.ofNat 64 o1) .full new1 ∗ R) =
        (ptsTo ab0 .full (ProofLib.Core.V5.updateBytes (ProofLib.Core.V5.updateBytes stack o0 new0) o1 new1) ∗
         ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs)) := by
  have hCommUpd : ∀ new0 new1 : List (BitVec 8), new0.length = outLen → new1.length = outLen →
      ProofLib.Core.V5.updateBytes (ProofLib.Core.V5.updateBytes stack o1 new1) o0 new0 =
      ProofLib.Core.V5.updateBytes (ProofLib.Core.V5.updateBytes stack o0 new0) o1 new1 := fun new0 new1 hn0 hn1 => by
    apply List.ext_getElem?; intro i
    rw [updateBytes_getElem? (by rw [updateBytes_length (by omega)]; omega), updateBytes_getElem? (by omega),
      updateBytes_getElem? (by rw [updateBytes_length (by omega)]; omega), updateBytes_getElem? (by omega)]
    by_cases h1 : o0 ≤ i ∧ i < o0 + new0.length <;> by_cases h2 : o1 ≤ i ∧ i < o1 + new1.length <;> [omega; simp [h1, h2]; simp [h1, h2]; simp [h1, h2]]
  let pAddr := match pBase with | 0 => ab0 | 1 => skPtr | 2 => ctPtr | _ => 0#64
  let dqP := match pBase with | 0 => Dfrac.full | 1 => dqSk | 2 => dqCt | _ => Dfrac.full
  let pBs := match pBase with | 0 => stack | 1 => skBs | 2 => ctBs | _ => []
  have hOrdered : ∀ (a b : Nat), a + outLen ≤ b → a + outLen ≤ 34800 → b + outLen ≤ 34800 → (dOff + 32 ≤ a ∨ a + outLen ≤ dOff) → (dOff + 32 ≤ b ∨ b + outLen ≤ dOff) →
      (pBase = 0 → pOff + msgLen ≤ a ∨ a + outLen ≤ pOff) → (pBase = 0 → pOff + msgLen ≤ b ∨ b + outLen ≤ pOff) →
      ∃ R : SepProp,
        ((ptsTo ab0 .full stack ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs) = (ptsTo (ab0 + BitVec.ofNat 64 dOff) .full ((stack.drop dOff).take 32) ∗ ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen) ∗ ptsTo (ab0 + BitVec.ofNat 64 a) .full ((stack.drop a).take outLen) ∗ ptsTo (ab0 + BitVec.ofNat 64 b) .full ((stack.drop b).take outLen) ∗ R)) ∧
        (∀ na nb : List (BitVec 8), na.length = outLen → nb.length = outLen → (ptsTo (ab0 + BitVec.ofNat 64 dOff) .full ((stack.drop dOff).take 32) ∗ ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen) ∗ ptsTo (ab0 + BitVec.ofNat 64 a) .full na ∗ ptsTo (ab0 + BitVec.ofNat 64 b) .full nb ∗ R) = (ptsTo ab0 .full (ProofLib.Core.V5.updateBytes (ProofLib.Core.V5.updateBytes stack a na) b nb) ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs)) := by
    intro a b hOrd hA hB hDA hDB hPA hPB
    have ⟨hSp, hRej⟩ := ptsTo_split_two_ordered_upd2 (base := ab0) (bs := stack) (o1 := a) (l1 := outLen) (o2 := b) (l2 := outLen) hOrd (by omega) (by omega)
    let gaps := ptsTo ab0 .full (stack.take a) ∗ ptsTo (ab0 + BitVec.ofNat 64 (a + outLen)) .full ((stack.drop (a + outLen)).take (b - (a + outLen))) ∗ ptsTo (ab0 + BitVec.ofNat 64 (b + outLen)) .full (stack.drop (b + outLen))
    have hLift : ∀ (R : SepProp), (gaps ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs) = (ptsTo (ab0 + BitVec.ofNat 64 dOff) .full ((stack.drop dOff).take 32) ∗ ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen) ∗ R) →
        ((ptsTo ab0 .full stack ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs) = (ptsTo (ab0 + BitVec.ofNat 64 dOff) .full ((stack.drop dOff).take 32) ∗ ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen) ∗ ptsTo (ab0 + BitVec.ofNat 64 a) .full ((stack.drop a).take outLen) ∗ ptsTo (ab0 + BitVec.ofNat 64 b) .full ((stack.drop b).take outLen) ∗ R)) ∧
        (∀ na nb : List (BitVec 8), na.length = outLen → nb.length = outLen → (ptsTo (ab0 + BitVec.ofNat 64 dOff) .full ((stack.drop dOff).take 32) ∗ ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen) ∗ ptsTo (ab0 + BitVec.ofNat 64 a) .full na ∗ ptsTo (ab0 + BitVec.ofNat 64 b) .full nb ∗ R) = (ptsTo ab0 .full (ProofLib.Core.V5.updateBytes (ProofLib.Core.V5.updateBytes stack a na) b nb) ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs)) := fun R hEq =>
      ⟨by rw [hSp]; calc _ = ((gaps ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs) ∗ ptsTo (ab0 + BitVec.ofNat 64 a) .full ((stack.drop a).take outLen) ∗ ptsTo (ab0 + BitVec.ofNat 64 b) .full ((stack.drop b).take outLen)) := by dsimp only [gaps]; sep_ac_rfl
        _ = _ := by rw [hEq]; sep_ac_rfl, fun na nb hna hnb => by rw [← hRej na nb hna hnb]; calc _ = ((ptsTo (ab0 + BitVec.ofNat 64 dOff) .full ((stack.drop dOff).take 32) ∗ ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen) ∗ R) ∗ ptsTo (ab0 + BitVec.ofNat 64 a) .full na ∗ ptsTo (ab0 + BitVec.ofNat 64 b) .full nb) := by sep_ac_rfl
        _ = _ := by rw [← hEq]; dsimp only [gaps]; sep_ac_rfl⟩
    rcases hP with ⟨hB0, hPF, hPD, _, _⟩ | ⟨hB1, hPF⟩ | ⟨hB2, hPF⟩
    · have ⟨Rg, hG⟩ := ptsTo_borrow_from_gaps2 (base := ab0) (bs := stack) hOrd (by omega) (by omega) (by omega) (by omega) hDA hDB (hPA hB0) (hPB hB0) (by omega)
      have hpE : pAddr = ab0 ∧ dqP = .full ∧ pBs = stack := by simp [pAddr, dqP, pBs, hB0]
      exact ⟨Rg ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs, hLift _ (by rw [hpE.1, hpE.2.1, hpE.2.2]; dsimp only [gaps]; rw [hG]; sep_ac_rfl)⟩
    · have ⟨Rg, hG⟩ := ptsTo_borrow_from_gaps1 (base := ab0) (bs := stack) hOrd (by omega) (by omega) (by omega) hDA hDB
      have ⟨Rp, hP1⟩ := ptsTo_borrow_one (base := skPtr) (dq := dqSk) (bs := skBs) (o := pOff) (l := msgLen) (by omega) (by omega)
      have hpE : pAddr = skPtr ∧ dqP = dqSk ∧ pBs = skBs := by simp [pAddr, dqP, pBs, hB1]
      exact ⟨Rg ∗ Rp ∗ ptsTo ctPtr dqCt ctBs, hLift _ (by rw [hpE.1, hpE.2.1, hpE.2.2]; dsimp only [gaps]; rw [hG, hP1]; sep_ac_rfl)⟩
    · have ⟨Rg, hG⟩ := ptsTo_borrow_from_gaps1 (base := ab0) (bs := stack) hOrd (by omega) (by omega) (by omega) hDA hDB
      have ⟨Rp, hP1⟩ := ptsTo_borrow_one (base := ctPtr) (dq := dqCt) (bs := ctBs) (o := pOff) (l := msgLen) (by omega) (by omega)
      have hpE : pAddr = ctPtr ∧ dqP = dqCt ∧ pBs = ctBs := by simp [pAddr, dqP, pBs, hB2]
      exact ⟨Rg ∗ ptsTo skPtr dqSk skBs ∗ Rp, hLift _ (by rw [hpE.1, hpE.2.1, hpE.2.2]; dsimp only [gaps]; rw [hG, hP1]; sep_ac_rfl)⟩
  rcases hO01 with hOrd | hOrd
  · have ⟨R, hSp, hRej⟩ := hOrdered o0 o1 hOrd hO0 hO1 hDO0 hDO1 (fun h => by rcases hP with ⟨_, _, _, h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact h0; omega; omega]) (fun h => by rcases hP with ⟨_, _, _, _, h1⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact h1; omega; omega])
    rcases hP with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨R, by simpa [pAddr, dqP, pBs] using hSp, fun na nb hna hnb => by simpa [pAddr, dqP, pBs] using hRej na nb hna hnb⟩
  · have ⟨R, hSp, hRej⟩ := hOrdered o1 o0 hOrd hO1 hO0 hDO1 hDO0 (fun h => by rcases hP with ⟨_, _, _, _, h1⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact h1; omega; omega]) (fun h => by rcases hP with ⟨_, _, _, h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact h0; omega; omega])
    rcases hP with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨R, by dsimp only [pAddr, dqP, pBs] at hSp ⊢; rw [hSp]; sep_ac_rfl, fun new0 new1 hn0 hn1 => by dsimp only [pAddr, dqP, pBs] at hRej ⊢; rw [← hCommUpd new0 new1 hn0 hn1, ← hRej new1 new0 hn1 hn0]; sep_ac_rfl⟩

/-! ## Section 4a: The 8 Verified Keccak-f[1600] Loop Specs (`K1..K8`) -/

private def mkKCfg (params : List KParamDesc)
    (inSlots outSlots : List (BitVec 64 × Option Nat))
    (exitArgs : List KExitDesc) : KeccakLoopCfg :=
  KeccakLoopCfg.ofInOut params
    (inSlots.map fun p => (p.1.toNat, p.2))
    (outSlots.map fun p => (p.1.toNat, p.2))
    exitArgs

private def k1Cfg : KeccakLoopCfg :=
  mkKCfg
    [.rcOff, .rcBase, .pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .lane 0, .pass 5, .pass 6, .pass 7, .pass 8, .lane 22, .lane 3, .lane 19, .lane 9, .lane 8, .lane 23, .lane 11, .lane 6, .lane 1, .lane 20, .lane 18, .lane 2, .lane 24, .lane 10, .lane 13, .lane 5, .lane 12, .lane 21, .lane 17, .lane 16, .lane 15, .lane 4, .lane 14]
    [(1744#64, some 7), (2176#64, none), (1648#64, none), (1664#64, none), (1760#64, none), (1792#64, none), (1776#64, none), (2544#64, none), (1616#64, none), (1632#64, none)]
    [(1744#64, some 7), (2176#64, some 3), (1648#64, none), (1664#64, none), (1760#64, none), (1792#64, none), (1776#64, none), (2544#64, none), (1616#64, some 1), (1632#64, some 2)]
    [.rcBase, .pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .lane 0, .pass 5, .pass 6, .pass 7, .pass 8, .lane 22, .lane 19, .lane 9, .lane 8, .lane 23, .lane 11, .lane 6, .lane 20, .lane 18, .lane 24, .lane 10, .lane 13, .lane 5, .lane 12, .lane 21, .lane 17, .lane 16, .lane 15, .lane 4, .lane 14]

private def k2Cfg : KeccakLoopCfg :=
  mkKCfg
    [.rcOff, .rcBase, .pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7, .pass 8, .lane 3, .lane 17, .lane 0, .lane 18, .lane 14, .lane 20, .lane 19, .lane 23, .lane 6, .lane 1, .lane 15, .lane 13, .lane 16, .lane 5, .lane 8, .lane 24, .lane 21, .lane 2, .lane 12, .lane 22, .lane 11, .lane 10]
    [(1568#64, some 7), (1600#64, some 9), (1984#64, some 4), (1584#64, none), (2448#64, none), (2128#64, none), (1712#64, none), (1728#64, none), (2544#64, none), (1552#64, none)]
    [(1568#64, some 7), (1600#64, some 9), (1984#64, some 4), (1584#64, none), (2448#64, none), (2128#64, none), (1712#64, none), (1728#64, none), (2544#64, none), (1552#64, some 1)]
    [.rcBase, .pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7, .pass 8, .lane 3, .lane 17, .lane 0, .lane 18, .lane 14, .lane 20, .lane 19, .lane 23, .lane 6, .lane 15, .lane 13, .lane 16, .lane 5, .lane 8, .lane 24, .lane 21, .lane 2, .lane 12, .lane 22, .lane 11, .lane 10]

private def k3Cfg : KeccakLoopCfg :=
  mkKCfg
    [.rcOff, .rcBase, .pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7, .pass 8, .lane 8, .lane 1, .lane 19, .lane 2, .lane 18, .lane 15, .lane 14, .lane 23, .lane 24, .lane 5, .lane 6, .lane 20, .lane 16, .lane 11, .lane 7, .lane 10, .lane 9, .lane 22, .lane 21, .lane 12, .lane 3, .lane 17, .lane 0, .lane 13]
    [(1696#64, some 4), (1520#64, none), (1408#64, none), (2480#64, none), (2160#64, none), (1424#64, none), (1536#64, none), (2544#64, none), (1376#64, none), (1392#64, none), (1360#64, none)]
    [(1696#64, some 4), (1520#64, none), (1408#64, none), (2480#64, none), (2160#64, none), (1424#64, none), (1536#64, none), (2544#64, none), (1376#64, some 2), (1392#64, some 3), (1360#64, some 1)]
    [.rcBase, .pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7, .pass 8, .lane 8, .lane 1, .lane 19, .lane 2, .lane 18, .lane 15, .lane 14, .lane 23, .lane 24, .lane 5, .lane 6, .lane 20, .lane 16, .lane 11, .lane 7, .lane 10, .lane 9, .lane 22, .lane 21, .lane 12, .lane 3, .lane 17, .lane 0, .lane 13]

private def k4Cfg : KeccakLoopCfg :=
  let outSlots : List (BitVec 64 × Option Nat) :=
    [(1920#64, none), (1888#64, none), (2464#64, some 3), (2480#64, none), (1936#64, none), (2160#64, none), (2432#64, none), (1952#64, none), (2512#64, none), (2496#64, none), (2528#64, some 2), (1824#64, some 5), (2544#64, some 4), (1904#64, some 6)]
  mkKCfg
    [.rcOff, .rcBase, .pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7, .pass 8, .lane 1, .lane 3, .lane 0, .lane 2, .lane 11, .lane 10, .lane 14, .lane 23, .lane 24, .lane 5, .lane 7, .lane 4, .lane 12, .lane 16, .lane 19, .lane 8, .lane 18, .lane 9, .lane 22, .lane 21, .lane 20, .lane 15, .lane 17, .lane 6, .lane 13]
    (outSlots.map fun p => (p.1, none))
    outSlots
    [.rcBase, .pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7, .pass 8, .lane 1, .lane 0, .lane 11, .lane 10, .lane 14, .lane 23, .lane 24, .lane 7, .lane 12, .lane 16, .lane 19, .lane 8, .lane 18, .lane 9, .lane 22, .lane 21, .lane 20, .lane 15, .lane 17, .lane 13]

private def k5Cfg : KeccakLoopCfg :=
  mkKCfg
    [.rcOff, .rcBase, .pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7, .pass 8, .lane 14, .lane 7, .lane 12, .lane 24, .lane 19, .lane 5, .lane 6, .lane 21, .lane 13, .lane 23, .lane 10, .lane 16, .lane 22, .lane 2, .lane 18, .lane 17, .lane 20, .lane 15, .lane 11, .lane 0, .lane 1]
    [(2064#64, some 9), (1680#64, some 3), (1968#64, some 8), (2096#64, some 4), (1488#64, none), (1456#64, none), (2496#64, none), (1440#64, none), (1472#64, none), (1504#64, none), (2512#64, none), (2448#64, none), (1344#64, none)]
    [(2064#64, some 9), (1680#64, some 3), (1968#64, some 8), (2096#64, some 4), (1488#64, none), (1456#64, none), (2496#64, none), (1440#64, none), (1472#64, none), (1504#64, none), (2512#64, none), (2448#64, none), (1344#64, some 1)]
    [.rcBase, .pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7, .pass 8, .lane 14, .lane 7, .lane 12, .lane 24, .lane 19, .lane 5, .lane 6, .lane 21, .lane 13, .lane 23, .lane 10, .lane 16, .lane 22, .lane 2, .lane 18, .lane 17, .lane 20, .lane 15, .lane 11, .lane 0, .lane 1]

private def k6Cfg : KeccakLoopCfg :=
  KeccakLoopCfg.ofKeccakLoopSpec
    { params := [.rcOff, .rcBase, .pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .lane 9, .lane 16, .pass 5, .pass 6, .pass 7, .pass 8, .lane 8, .lane 0, .lane 22, .lane 1, .lane 17, .lane 14, .lane 2, .lane 10, .lane 24, .lane 18, .lane 23, .lane 19, .lane 20, .lane 11, .lane 21]
      slots := [(2400#64, some 6), (2032#64, some 7), (1856#64, some 12), (2336#64, some 3), (2368#64, some 13), (2512#64, some 4), (2000#64, some 15), (2352#64, some 5), (2016#64, none), (1840#64, none), (1872#64, none), (2048#64, none), (2384#64, none), (2128#64, none), (2496#64, none), (2416#64, none), (2448#64, none)]
      exitArgs := [.rcBase, .pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .lane 9, .lane 16, .pass 5, .pass 6, .pass 7, .pass 8, .lane 8, .lane 0, .lane 22, .lane 1, .lane 17, .lane 14, .lane 2, .lane 10, .lane 24, .lane 18, .lane 23, .lane 19, .lane 20, .lane 11, .lane 21] }

private def k7Cfg : KeccakLoopCfg :=
  KeccakLoopCfg.ofKeccakLoopSpec
    { params := [.pass 0, .rcOff, .rcBase, .pass 1, .pass 2, .pass 3, .pass 4, .pass 5, .lane 0, .lane 4, .pass 6, .pass 7, .pass 8, .pass 9, .lane 5, .lane 10, .lane 1, .lane 23, .lane 20, .lane 3, .lane 16, .lane 17, .lane 14, .lane 7, .lane 19, .lane 22, .lane 11, .lane 12, .lane 21, .lane 8, .lane 6, .lane 18, .lane 9, .lane 24, .lane 13, .lane 2]
      slots := [(2208#64, some 15), (2320#64, none), (2528#64, some 2), (2288#64, none), (2464#64, none), (2304#64, none), (2480#64, none), (2432#64, none), (2544#64, some 4), (2272#64, none), (2176#64, none), (2224#64, some 1)]
      exitArgs := [.pass 0, .rcBase, .pass 1, .pass 2, .pass 3, .pass 4, .pass 5, .lane 0, .lane 4, .pass 6, .pass 7, .pass 8, .pass 9, .lane 5, .lane 10, .lane 1, .lane 23, .lane 20, .lane 3, .lane 16, .lane 17, .lane 14, .lane 7, .lane 19, .lane 22, .lane 11, .lane 12, .lane 21, .lane 8, .lane 6, .lane 18, .lane 9, .lane 24, .lane 13, .lane 2] }

private def k8Cfg : KeccakLoopCfg :=
  KeccakLoopCfg.ofKeccakLoopSpec
    { params := [.pass 0, .pass 1, .pass 2, .rcOff, .rcBase, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7, .pass 8, .pass 9, .pass 10, .pass 11, .lane 14, .lane 17, .lane 8, .lane 16, .lane 20, .lane 12, .lane 22, .lane 15, .lane 19, .lane 13, .lane 24, .lane 0, .lane 21, .lane 23, .lane 11, .lane 6, .lane 18, .lane 7]
      slots := [(2256#64, some 1), (2192#64, some 2), (2336#64, some 3), (2496#64, some 9), (2352#64, some 5), (2240#64, some 10), (2512#64, some 4), (2400#64, none), (2384#64, none), (2368#64, none), (2416#64, none), (2448#64, none), (2176#64, none)]
      exitArgs := [.pass 0, .pass 1, .pass 2, .rcBase, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7, .pass 8, .pass 9, .pass 10, .pass 11, .lane 14, .lane 17, .lane 8, .lane 16, .lane 20, .lane 12, .lane 22, .lane 15, .lane 19, .lane 13, .lane 24, .lane 0, .lane 21, .lane 23, .lane 11, .lane 6, .lane 18, .lane 7] }

private def forceNat {β : Type} (n : Nat) (k : Nat → β) : β :=
  match n with | 0 => k 0 | m + 1 => k (m + 1)

private theorem forceNat_eq {β : Type} (n : Nat) (k : Nat → β) : forceNat n k = k n := by
  cases n <;> rfl

private def forceIdxTree {α β : Type} : ProofLib.Arm64.V4.IdxTree α → (ProofLib.Arm64.V4.IdxTree α → β) → β
  | .empty, k => k .empty
  | .leaf v, k => k (.leaf v)
  | .node s l r, k => forceNat s fun s' => forceIdxTree l fun l' => forceIdxTree r fun r' => k (.node s' l' r')

private theorem forceIdxTree_eq {α β : Type} : ∀ (t : ProofLib.Arm64.V4.IdxTree α) (k : ProofLib.Arm64.V4.IdxTree α → β),
    forceIdxTree t k = k t
  | .empty, _ => rfl
  | .leaf _, _ => rfl
  | .node s l r, k => by dsimp only [forceIdxTree]; rw [forceNat_eq, forceIdxTree_eq l, forceIdxTree_eq r]

private theorem forceTrie_eq {α β : Type} (t : MlKemV5SymEngine.NatTrie α) (k : MlKemV5SymEngine.NatTrie α → β) :
    MlKemV5RejKeccak.forceTrie t k = k t := by cases t <;> rfl

private def checkKOne (bt : ProofLib.Arm64.V4.IdxTree V4Block) (bid exitBid : BlockId) (cfg : KeccakLoopCfg) : Bool :=
  cfg.flatValid 34800 &&
  MlKemV5RejKeccak.simKeccak24ChainFast bt bid exitBid cfg 8 bid
    (MlKemV5RejKeccak.ChunkEnv.ofArgs (cfg.params.map (fun p => .base p.initKVal)))
    (KeccakNeonPermute.initSymSlots 0 cfg.inSlots)

private theorem checkKOne_of_force {bid exitBid : BlockId} {cfg : KeccakLoopCfg}
    (h : (forceIdxTree (MlKemV5SymEngine.idxTreeOfList mlkemV5KyberDec_l1.blocks) fun bt => checkKOne bt bid exitBid cfg) = true) :
    checkKeccak24Flat mlkemV5KyberDec_l1 bid exitBid 34800 cfg 8 = true := by
  rw [forceIdxTree_eq] at h; exact h

private theorem k1_check : checkKeccak24Flat mlkemV5KyberDec_l1 91 95 34800 k1Cfg 8 = true := checkKOne_of_force (by decide +kernel)
private theorem k2_check : checkKeccak24Flat mlkemV5KyberDec_l1 96 99 34800 k2Cfg 8 = true := checkKOne_of_force (by decide +kernel)
private theorem k3_check : checkKeccak24Flat mlkemV5KyberDec_l1 100 104 34800 k3Cfg 8 = true := checkKOne_of_force (by decide +kernel)
private theorem k4_check : checkKeccak24Flat mlkemV5KyberDec_l1 105 109 34800 k4Cfg 8 = true := checkKOne_of_force (by decide +kernel)
private theorem k5_check : checkKeccak24Flat mlkemV5KyberDec_l1 110 114 34800 k5Cfg 8 = true := checkKOne_of_force (by decide +kernel)
private theorem k6_check : checkKeccak24Flat mlkemV5KyberDec_l1 115 119 34800 k6Cfg 8 = true := checkKOne_of_force (by decide +kernel)
private theorem k7_check : checkKeccak24Flat mlkemV5KyberDec_l1 174 178 34800 k7Cfg 8 = true := checkKOne_of_force (by decide +kernel)
private theorem k8_check : checkKeccak24Flat mlkemV5KyberDec_l1 180 184 34800 k8Cfg 8 = true := checkKOne_of_force (by decide +kernel)

/-! ## Section 4b: Pure SampleNTT Divergence & Keccak Init/Extract Lemmas -/

private abbrev seed34 (rho : List (BitVec 8)) (i j : Nat) : List (BitVec 8) :=
  rho ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j]

private def RowTerm4 (rho : List (BitVec 8)) (i : Nat) : Prop :=
  ∀ j : Nat, j < 4 → CryptoGames.MLKEM.Shake128SeedTerminates (seed34 rho i j)

private theorem exists_first_div_row {skBs : List (BitVec 8)}
    (hsk_len : skBs.length = 3168)
    (hdiv : ¬ CryptoGames.MLKEM.Kyber1024DecapsTerminates skBs) :
    let rho := (skBs.drop 3072).take 32
    ∃ i₀ : Nat, i₀ < 4 ∧ (∀ r < i₀, RowTerm4 rho r) ∧ ¬ RowTerm4 rho i₀ := by
  intro rho
  have hrho_len : rho.length = 32 := by simp [rho, hsk_len]
  have hNotAll : ¬ ∀ i < 4, RowTerm4 rho i := by
    intro hAll
    apply hdiv
    intro i j hi hj
    have hT := hAll i hi j hj
    rwa [List.take_of_length_le (by omega : rho.length ≤ 32)]
  by_cases h0 : RowTerm4 rho 0
  · by_cases h1 : RowTerm4 rho 1
    · by_cases h2 : RowTerm4 rho 2
      · by_cases h3 : RowTerm4 rho 3
        · exfalso; apply hNotAll; intro i hi
          match i with
          | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | _ + 4 => omega
        · exact ⟨3, by omega, fun r hr => by
            match r with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | _ + 3 => omega, h3⟩
      · exact ⟨2, by omega, fun r hr => by
          match r with | 0 => exact h0 | 1 => exact h1 | _ + 2 => omega, h2⟩
    · exact ⟨1, by omega, fun r hr => by
        match r with | 0 => exact h0 | _ + 1 => omega, h1⟩
  · exact ⟨0, by omega, fun r hr => by omega, h0⟩

private theorem rowTerm4_witness {rho : List (BitVec 8)} {r : Nat}
    (ht : RowTerm4 rho r) :
    ∃ W : Nat, ∀ j < 4,
      256 ≤ (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (seed34 rho r j) (W + 3))).length := by
  rcases ht 0 (by omega) with ⟨w0, hw0⟩
  rcases ht 1 (by omega) with ⟨w1, hw1⟩
  rcases ht 2 (by omega) with ⟨w2, hw2⟩
  rcases ht 3 (by omega) with ⟨w3, hw3⟩
  let W := max (max w0 w1) (max w2 w3)
  refine ⟨W, fun j hj => ?_⟩
  have hmono := @LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_shake128_mono
  match j with
  | 0 => exact Nat.le_trans hw0 (hmono (by omega))
  | 1 => exact Nat.le_trans hw1 (hmono (by omega))
  | 2 => exact Nat.le_trans hw2 (hmono (by omega))
  | 3 => exact Nat.le_trans hw3 (hmono (by omega))
  | _ + 4 => omega

private theorem not_rowTerm4_some_lt256 {rho : List (BitVec 8)} {i₀ : Nat}
    (hdiv : ¬ RowTerm4 rho i₀) (extra : Nat) :
    ∃ j < 4,
      (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks (seed34 rho i₀ j) (extra + 3))).length < 256 := by
  by_contra hAll
  apply hdiv
  intro j hj
  have hge : 256 ≤ (CryptoGames.MLKEM.parseRej12Candidates
      (CryptoGames.MLKEM.shake128FirstBlocks (seed34 rho i₀ j) (extra + 3))).length := by
    by_contra hlt
    exact hAll ⟨j, hj, Nat.lt_of_not_le hlt⟩
  exact ⟨extra, hge⟩

/-- Count-only rejection-sampling step over `n` 24-byte chunks of `buf` starting at `off`. -/
private def rejCountStep (cnt : Nat) (chunk24 : List (BitVec 8)) : Nat :=
  if cnt < 256 then
    cnt + (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk24).length
  else
    cnt

private def rejCountChunks (buf : List (BitVec 8)) (off : Nat) : Nat → Nat → Nat
  | 0, cnt => cnt
  | n + 1, cnt =>
      rejCountChunks buf (off + 24) n (rejCountStep cnt ((buf.drop off).take 24))

private theorem min256_rejCountStep (cnt : Nat) (chunk24 : List (BitVec 8)) :
    min 256 (rejCountStep cnt chunk24) =
      min 256 (min 256 cnt + (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk24).length) := by
  dsimp only [rejCountStep]
  split <;> omega

private theorem min256_rejCountChunks (buf : List (BitVec 8)) :
    ∀ (n off cnt : Nat), 24 * n + off ≤ buf.length →
      min 256 (rejCountChunks buf off n cnt) =
        min 256 (min 256 cnt +
          (CryptoGames.MLKEM.parseRej12Candidates ((buf.drop off).take (24 * n))).length)
  | 0, off, cnt, _ => by
      simp [rejCountChunks, CryptoGames.MLKEM.parseRej12Candidates]
  | n + 1, off, cnt, hlen => by
      dsimp only [rejCountChunks]
      rw [min256_rejCountChunks buf n (off + 24) _ (by omega)]
      rw [min256_rejCountStep]
      have hSplit : (buf.drop off).take (24 * (n + 1)) =
          (buf.drop off).take 24 ++ (buf.drop (off + 24)).take (24 * n) := by
        have h1 : 24 * (n + 1) = 24 + 24 * n := by omega
        rw [h1, List.take_add, List.drop_drop, Nat.add_comm]
      have hTakeLen : ((buf.drop off).take 24).length = 24 := by
        rw [List.length_take, List.length_drop]; omega
      rw [hSplit,
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_append (by omega),
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_eq_chunk24 hTakeLen,
        List.length_append]
      omega

private theorem rejCountChunks_le_272 (buf : List (BitVec 8)) :
    ∀ (n off cnt : Nat), cnt ≤ 272 → rejCountChunks buf off n cnt ≤ 272
  | 0, _, cnt, h => h
  | n + 1, off, cnt, h => by
      dsimp only [rejCountChunks]
      apply rejCountChunks_le_272
      dsimp only [rejCountStep]
      have h16 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24_length_le_16 ((buf.drop off).take 24)
      split <;> omega

private abbrev shake128InitState := LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs.shake128InitState

private theorem keccakAbsorb_shake128InitState {rho : List (BitVec 8)} (hrho : rho.length = 32)
    (b0 b1 : BitVec 8) :
    CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (rho ++ [b0, b1]) =
      CryptoGames.SHA3.keccakF1600 (shake128InitState rho b0 b1) :=
  LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs.keccakAbsorb_shake128_seed34 hrho b0 b1

private theorem unpackLane64_flatten_length (s : CryptoGames.SHA3.KeccakState) :
    ∀ n : Nat, (((List.range n).map fun idx => CryptoGames.SHA3.unpackLane64 (s.getD idx 0#64)).flatten).length = 8 * n
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, unpackLane64_flatten_length s n]; simp [CryptoGames.SHA3.unpackLane64]; omega

private theorem keccakExtractRate_21_lane (s : CryptoGames.SHA3.KeccakState) (k : Nat) (hk : k < 21) :
    ((CryptoGames.SHA3.keccakExtractRate 21 s).drop (8 * k)).take 8 = CryptoGames.SHA3.unpackLane64 (s.getD k 0#64) := by
  change ((((List.range 21).map fun idx => CryptoGames.SHA3.unpackLane64 (s.getD idx 0#64)).flatten).drop (8 * k)).take 8 = _
  have hUn : ∀ i, (CryptoGames.SHA3.unpackLane64 (s.getD i 0#64)).length = 8 := fun i => by simp [CryptoGames.SHA3.unpackLane64]
  have hR : List.range 21 = List.range k ++ (k :: (List.range (20 - k)).map (fun t => k + 1 + t)) := by
    have h1 : (21 : Nat) = (k + 1) + (20 - k) := by omega
    conv_lhs => rw [h1]; rw [List.range_add, List.range_succ]; simp [List.append_assoc]
  rw [hR, List.map_append, List.flatten_append, List.drop_append,
    List.drop_of_length_le (by rw [unpackLane64_flatten_length]), unpackLane64_flatten_length, Nat.sub_self,
    List.nil_append, List.drop_zero, List.map_cons, List.flatten_cons,
    List.take_append_of_le_length (by rw [hUn]), List.take_of_length_le (by rw [hUn])]

private theorem keccakExtractRate_21_eq_of_slices {bs : List (BitVec 8)} {s : CryptoGames.SHA3.KeccakState}
    (hlen : bs.length = 168)
    (h16 : ∀ m < 10, (bs.drop (16 * m)).take 16 =
      leBytes128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64 fun l =>
        if l.val = 0 then s.getD (2 * m) 0#64 else s.getD (2 * m + 1) 0#64))
    (h8 : (bs.drop 160).take 8 = leBytes64 (s.getD 20 0#64)) :
    bs = CryptoGames.SHA3.keccakExtractRate 21 s := by
  have hRateLen : (CryptoGames.SHA3.keccakExtractRate 21 s).length = 168 := by
    dsimp only [CryptoGames.SHA3.keccakExtractRate]; rw [unpackLane64_flatten_length]
  apply List.ext_getElem (by omega); intro idx h1 h2
  by_cases h160 : idx < 160
  · let m := idx / 16; let r := idx % 16
    have hm : m < 10 := by omega
    have hr : r < 16 := by omega
    have hSlice16 : ((CryptoGames.SHA3.keccakExtractRate 21 s).drop (16 * m)).take 16 =
        CryptoGames.SHA3.unpackLane64 (s.getD (2 * m) 0#64) ++ CryptoGames.SHA3.unpackLane64 (s.getD (2 * m + 1) 0#64) := by
      rw [← keccakExtractRate_21_lane s (2 * m) (by omega), ← keccakExtractRate_21_lane s (2 * m + 1) (by omega)]
      rw [show (16 : Nat) = 8 + 8 by rfl, List.take_add, List.drop_drop, show 16 * m = 8 * (2 * m) by omega, show 8 * (2 * m) + 8 = 8 * (2 * m + 1) by omega]
    have hEq := congrArg (fun l => l[r]?) ((h16 m hm).trans (by rw [KeccakNeonDefs.leBytes128_pack2x64, ← hSlice16]))
    simp only [List.getElem?_take, hr, ↓reduceIte, List.getElem?_drop, show 16 * m + r = idx by omega,
      List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq] at hEq; exact hEq
  · let r := idx - 160
    have hr : r < 8 := by omega
    have hEq := congrArg (fun l => l[r]?) (h8.trans (by rw [KeccakNeonDefs.leBytes64_eq_unpackLane64, ← keccakExtractRate_21_lane s 20 (by omega)]))
    simp only [List.getElem?_take, hr, ↓reduceIte, List.getElem?_drop, show 160 + r = idx by omega,
      List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq] at hEq; exact hEq

/-! ## Section 4c: Flat-Stack Carving for `loopSlotsProp` -/

private theorem leBytes128_word128OfBytesLE {bs : List (BitVec 8)} (hlen : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  have h := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega)] at h
  exact h

/-! ## Section 4d: Symbolic Executor for SampleNTT Glue & Epilogue Blocks (`b88..b237`) -/

private theorem getSimdLane_64 (vn : BitVec 128) (idx : Fin 2) :
    getSimdLane vn 64 idx.val = (AtomSep.Pure.lane64 vn idx).zeroExtend 128 := by
  have hMask : ((1#128 <<< 64) - 1#128) = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  fin_cases idx <;>
    (simp only [getSimdLane, AtomSep.Pure.lane64, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth, hMask, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and];
     by_cases h64 : i < 64 <;> simp [h64, Nat.add_comm])

private theorem rawSimdRel_of_rawRel (cfg : Arm64CallCfg) (k : ProofLib.Arm64.V4.SimdRawKey)
    (id : Nat) (hId : k.toRawId = id) (hS : 0x100 ≤ id) (hD : id ≠ 0x118)
    (ins outs : List Val) (h : ProofLib.Arm64.V4.arm64RawRel cfg id ins outs) :
    ProofLib.Arm64.V4.arm64RawSimdRel k.toRawId ins outs := by
  rw [hId]; exact (ProofLib.Arm64.V4.arm64RawSimdRel_iff_eval id _ _ hD).mpr
    ((ProofLib.Arm64.V4.arm64RawRel_simd_iff_eval cfg hS hD _ _).mp h)

private theorem rawRel_dup2d (cfg : Arm64CallCfg) (idx : Fin 2) (vn : BitVec 128) (outs : List Val)
    (h : ProofLib.Arm64.V4.arm64RawRel cfg (if idx.val = 0 then 0x1480 else 0x1580) [.v128 vn] outs) :
    outs = [.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64
      (fun _ => AtomSep.Pure.lane64 vn idx))] := by
  fin_cases idx
  · have hS := rawSimdRel_of_rawRel cfg (.insDup true false 8#5 0#4) 0x1480 (by decide) (by decide) (by decide) _ _ h
    rw [ProofLib.Arm64.V4.arm64RawSimdRel_insDup_dupElem_iff (by decide)] at hS
    rw [hS]; congr 2; rw [show ProofLib.Arm64.V4.simdInsDupEsize 8#5 = 64 by decide,
      show ProofLib.Arm64.V4.simdInsDupDstIdx 8#5 = 0 by decide, getSimdLane_64 vn ⟨0, by decide⟩, KeccakNeonDefs.ld1r_2d_pack]
  · have hS := rawSimdRel_of_rawRel cfg (.insDup true false 24#5 0#4) 0x1580 (by decide) (by decide) (by decide) _ _ h
    rw [ProofLib.Arm64.V4.arm64RawSimdRel_insDup_dupElem_iff (by decide)] at hS
    rw [hS]; congr 2; rw [show ProofLib.Arm64.V4.simdInsDupEsize 24#5 = 64 by decide,
      show ProofLib.Arm64.V4.simdInsDupDstIdx 24#5 = 1 by decide, getSimdLane_64 vn ⟨1, by decide⟩, KeccakNeonDefs.ld1r_2d_pack]

private theorem rawRel_fneg2d (cfg : Arm64CallCfg) (vn : BitVec 128) (outs : List Val)
    (h : ProofLib.Arm64.V4.arm64RawRel cfg 0x05ef [.v128 vn] outs) :
    outs = [.v128 (vn ^^^ 0x80000000000000008000000000000000#128)] := by
  have hId : (ProofLib.Arm64.V4.SimdRawKey.twoRegMisc true true 3#2 0x0f#5).toRawId = 0x05ef := by decide
  rw [← hId, ProofLib.Arm64.V4.arm64RawRel_twoRegMisc] at h; rcases h with ⟨_, hBody⟩
  rw [show ProofLib.Arm64.V4.simdTwoRegMiscReadsRd true 0x0f#5 = false by decide] at hBody
  simp only [Bool.false_eq_true, ↓reduceIte] at hBody; rcases hBody with ⟨vn', res, hIns, hEv, hOuts⟩
  injection hIns with hEq _; injection hEq with hVn; subst hVn; rw [hOuts]; congr 2
  simp [ProofLib.Arm64.V4.evalSimdTwoRegMiscVal, AsmCore.evalSimdTwoRegMiscExt, Except.toOption] at hEv
  rw [← hEv, AtomSep.mapSimdLanes_true_64]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil]; bv_solve

private theorem pack2x64_const_eq (x : BitVec 64) :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64 (fun _ => x) =
      x.zeroExtend 128 ||| (x.zeroExtend 128 <<< 64) := by
  dsimp [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64]; bv_solve

private theorem rawRel_umov64_1 (cfg : Arm64CallCfg) (vn : BitVec 128) (outs : List Val)
    (h : ProofLib.Arm64.V4.arm64RawRel cfg 0x1587 [.v128 vn] outs) :
    outs = [.int .w64 (AtomSep.Pure.lane64 vn 1)] := by
  have hS := rawSimdRel_of_rawRel cfg (.insDup true false 24#5 7#4) 0x1587 (by decide) (by decide) (by decide) _ _ h
  rw [ProofLib.Arm64.V4.arm64RawSimdRel_insDup_umov_iff (by decide)] at hS
  rw [hS]; congr 2; rw [show ProofLib.Arm64.V4.simdInsDupEsize 24#5 = 64 by decide,
    show ProofLib.Arm64.V4.simdInsDupDstIdx 24#5 = 1 by decide]; simp [getSimdLane, AtomSep.Pure.lane64]

private theorem rawRel_dupScalar_d1 (cfg : Arm64CallCfg) (vn : BitVec 128) (outs : List Val)
    (h : ProofLib.Arm64.V4.arm64RawRel cfg 0x08b8 [.v128 vn] outs) :
    outs = [.v128 ((AtomSep.Pure.lane64 vn 1).zeroExtend 128)] := by
  have hEv := (ProofLib.Arm64.V4.arm64RawRel_simd_iff_eval cfg (by decide) (by decide) _ _).mp h
  have hEval : ProofLib.Arm64.V4.arm64RawSimdEval 0x08b8 [.v128 vn] =
      some [.v128 ((AtomSep.Pure.lane64 vn 1).zeroExtend 128)] := by
    dsimp only [ProofLib.Arm64.V4.arm64RawSimdEval]
    rw [show ProofLib.Arm64.V4.SimdRawKey.ofRawId? 0x08b8 = some (.dupScalar 24#5) by decide]; dsimp only
    rw [show ProofLib.Arm64.V4.simdDupScalarValid 24#5 = true by decide]
    simp only [↓reduceIte, AsmCore.evalSimdDupScalar, show (24#5).getLsbD 0 = false by decide,
      show (24#5).getLsbD 1 = false by decide, show (24#5).getLsbD 2 = false by decide,
      show (24#5).toNat >>> 4 = 1 by decide, Bool.false_eq_true]
    congr 3; exact getSimdLane_64 vn ⟨1, by decide⟩
  rw [hEval] at hEv; exact (Option.some.inj hEv).symm

private theorem rawRel_orr16b (cfg : Arm64CallCfg) (vn : BitVec 128) (outs : List Val)
    (h : ProofLib.Arm64.V4.arm64RawRel cfg 0x0343 [.v128 vn, .v128 vn] outs) :
    outs = [.v128 vn] := by
  have hS := rawSimdRel_of_rawRel cfg (.threeSame true false 2#2 3#5) 0x0343 (by decide) (by decide) (by decide) _ _ h
  rw [ProofLib.Arm64.V4.arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide)] at hS
  rcases hS with ⟨v, hv, ho⟩; rw [ho]; congr 2; simp [ProofLib.Arm64.V4.evalSimdThreeSameVal] at hv; exact hv.symm

private theorem rawRel_zip_2d (cfg : Arm64CallCfg) (hi : Bool) (vn vm : BitVec 128) (outs : List Val)
    (h : ProofLib.Arm64.V4.arm64RawRel cfg (if hi then 0x083f else 0x083b) [.v128 vn, .v128 vm] outs) :
    outs = [.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64 fun l =>
      if l.val = 0 then AtomSep.Pure.lane64 vn (if hi then 1 else 0) else AtomSep.Pure.lane64 vm (if hi then 1 else 0))] := by
  cases hi
  · have hS := rawSimdRel_of_rawRel cfg (.permute true 3#2 3#3) 0x083b (by decide) (by decide) (by decide) _ _ h
    rw [ProofLib.Arm64.V4.arm64RawSimdRel_permute_iff (by decide)] at hS; rw [hS, KeccakNeonDefs.zip1_2d_pack]; rfl
  · have hS := rawSimdRel_of_rawRel cfg (.permute true 3#2 7#3) 0x083f (by decide) (by decide) (by decide) _ _ h
    rw [ProofLib.Arm64.V4.arm64RawSimdRel_permute_iff (by decide)] at hS; rw [hS, KeccakNeonDefs.zip2_2d_pack]; rfl

private theorem rawRel_v128ToScalar_w64 (cfg : Arm64CallCfg) (vn : BitVec 128) (outs : List Val)
    (h : ProofLib.Arm64.V4.arm64RawRel cfg 0x0107 [.v128 vn] outs) : outs = [.int .w64 (vn.truncate 64)] := by
  have hS := rawSimdRel_of_rawRel cfg (.v128ToScalar .w64) 0x0107 (by decide) (by decide) (by decide) _ _ h
  rw [ProofLib.Arm64.V4.arm64RawSimdRel_v128ToScalar_iff] at hS; rcases hS with ⟨v, hv, ho⟩; cases hv; exact ho

private theorem rawRel_fmovXFromD (cfg : Arm64CallCfg) (vn : BitVec 128) (outs : List Val)
    (h : ProofLib.Arm64.V4.arm64RawRel cfg 0x0111 [.v128 vn] outs) : outs = [.int .w64 (vn.truncate 64)] := by
  rw [ProofLib.Arm64.V4.arm64RawRel_fmovXFromD] at h; rcases h with ⟨v, hv, ho⟩; cases hv; exact ho

private theorem lane64_0_eq_truncate (v : BitVec 128) : AtomSep.Pure.lane64 v 0 = v.truncate 64 := by
  simp [AtomSep.Pure.lane64]

private theorem lane64_word128_rho (rho : List (BitVec 8)) (half : Bool) (idx : Fin 2) :
    AtomSep.Pure.lane64 (word128OfBytesLE ((rho.drop (if half then 16 else 0)).take 16) 0) idx =
      word64OfBytesLE rho (8 * ((if half then 2 else 0) + idx.val)) := by
  rw [AtomSep.Pure.lane64_word128OfBytesLE _ 0 idx.isLt]
  have hDrop : ∀ off k, k < 16 → ((rho.drop off).take 16).getD k 0#8 =
      rho.getD (off + k) 0#8 := by
    intro off k hk
    simp [List.getD_eq_getElem?_getD, hk, List.getElem?_drop]
  cases half <;> fin_cases idx <;>
    (simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add, Nat.add_zero,
      Nat.reduceMul, Nat.reduceAdd, word64OfBytesLE, word32OfBytesLE];
     repeat rw [hDrop _ _ (by omega)])

private structure GCtx where
  pl : LinkPlacement
  ab0 : BitVec 64
  skPtr : BitVec 64
  ctPtr : BitVec 64 := 0#64
  rho : List (BitVec 8)
  st : Nat → CryptoGames.SHA3.KeccakState
  cnts : Nat → Nat
  row : Nat := 0

private def gBases (ctx : GCtx) : Nat → BitVec 64
  | 0 => ctx.ab0
  | 1 => ctx.skPtr
  | 2 => ctx.ctPtr
  | _ => 0#64

private inductive GVal where
  | any
  | ptr (base : Nat) (off : Nat)
  | ro (sym : SymId) (off : Nat)
  | roPage (sym : SymId) (off : Nat)
  | roPageOff (sym : SymId) (off : Nat)
  | val (v : Val)
  | rhoVec (half : Bool)
  | rhoDup (k : Nat)
  | lane (pair : Nat) (k : Nat)
  | laneZip (hi : Bool) (pair k1 k2 : Nat)
  | lane64 (hi : Bool) (pair k : Nat)
  | laneHiZext (pair k : Nat)
  | cnt (j : Nat)
  | cntSub255 (j : Nat)
  | cntEq255 (j : Nat)
  | cntNe255 (j : Nat)
  | cntGe255 (j : Nat)
  | cntGe256 (j : Nat)
  | cntLt256 (j : Nat)
  | cntClamped (j : Nat)
  | cntClampedSub256 (j : Nat)
  | row
  | rowNext
  deriving BEq, Repr

private def GVal.Matches (ctx : GCtx) : GVal → Val → Prop
  | .any, _ => True
  | .ptr b off, v => v = .int .w64 (gBases ctx b + BitVec.ofNat 64 off)
  | .ro s off, v => v = .int .w64 (kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 off)
  | .roPage s off, v => v = .int .w64 ((kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 off) &&& 0xfffffffffffff000#64)
  | .roPageOff s off, v => v = .int .w64 ((kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 off) &&& 0xfff#64)
  | .val v0, v => v = v0
  | .rhoVec half, v => v = .v128 (word128OfBytesLE ((ctx.rho.drop (if half then 16 else 0)).take 16) 0)
  | .rhoDup k, v => v = .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64
      fun _ => word64OfBytesLE ctx.rho (8 * k))
  | .lane pair k, v => v = .v128 (KeccakNeonDefs.dualLane (ctx.st (2 * pair)) (ctx.st (2 * pair + 1)) k)
  | .laneZip hi pair k1 k2, v =>
      let s := ctx.st (2 * pair + if hi then 1 else 0)
      v = .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64 fun l =>
        if l.val = 0 then s.getD k1 0#64 else s.getD k2 0#64)
  | .lane64 hi pair k, v =>
      let s := ctx.st (2 * pair + if hi then 1 else 0)
      v = .int .w64 (s.getD k 0#64)
  | .laneHiZext pair k, v =>
      v = .v128 (((ctx.st (2 * pair + 1)).getD k 0#64).zeroExtend 128)
  | .cnt j, v => v = .int .w64 (BitVec.ofNat 64 (ctx.cnts j))
  | .cntSub255 j, v => v = .int .w64 (BitVec.ofNat 64 (ctx.cnts j) - 255#64)
  | .cntEq255 j, v => v = .bool (decide (ctx.cnts j = 255))
  | .cntNe255 j, v => v = .bool (decide (ctx.cnts j ≠ 255))
  | .cntGe255 j, v => v = .bool (decide (255 ≤ ctx.cnts j))
  | .cntGe256 j, v => v = .bool (decide (256 ≤ ctx.cnts j))
  | .cntLt256 j, v => v = .bool (decide (ctx.cnts j < 256))
  | .cntClamped j, v => v = .int .w64 (BitVec.ofNat 64 (min 256 (ctx.cnts j)))
  | .cntClampedSub256 j, v => v = .int .w64 (BitVec.ofNat 64 (min 256 (ctx.cnts j)) - 256#64)
  | .row, v => v = .int .w64 (BitVec.ofNat 64 ctx.row)
  | .rowNext, v => v = .int .w64 (BitVec.ofNat 64 (ctx.row + 1))

private def GVal.instRow (r : Nat) : GVal → GVal
  | .row => .val (.int .w64 (BitVec.ofNat 64 r))
  | .rowNext => .val (.int .w64 (BitVec.ofNat 64 (r + 1)))
  | gv => gv

private theorem GVal.Matches_instRow_iff {ctx : GCtx} {gv : GVal} {v : Val} :
    (gv.instRow ctx.row).Matches ctx v ↔ gv.Matches ctx v := by
  cases gv <;> rfl

private theorem GVal.Matches_instRow_list {ctx : GCtx} : ∀ {gs : List GVal} {vs : List Val},
    List.Forall₂ (GVal.Matches ctx) (gs.map (GVal.instRow ctx.row)) vs ↔ List.Forall₂ (GVal.Matches ctx) gs vs
  | [], [] => Iff.rfl
  | [], _ :: _ | _ :: _, [] => by simp
  | _ :: _, _ :: _ => by simp [GVal.Matches_instRow_iff, GVal.Matches_instRow_list]

private abbrev GSlot := Nat × MemW × GVal
private abbrev GSlots := List GSlot

private def GSlotsMatches (ctx : GCtx) (stack : List (BitVec 8)) (slots : GSlots) : Prop :=
  ∀ sl ∈ slots, sl.1 + sl.2.1.bytes ≤ 34800 ∧
    sl.2.2.Matches ctx (Val.decodeLE sl.2.1 ((stack.drop sl.1).take sl.2.1.bytes))

private def gSlotsDel (off endOff : Nat) : GSlots → GSlots
  | [] => []
  | (o, w, v) :: rest =>
      match Nat.ble (Nat.add o w.bytes) off || Nat.ble endOff o with
      | true => (o, w, v) :: gSlotsDel off endOff rest
      | false => gSlotsDel off endOff rest

private theorem mem_gSlotsDel {off endOff : Nat} {sl : GSlot} :
    ∀ {slots : GSlots}, sl ∈ gSlotsDel off endOff slots →
      sl ∈ slots ∧ (sl.1 + sl.2.1.bytes ≤ off ∨ endOff ≤ sl.1)
  | [], h => by cases h
  | (o, w, v) :: rest, h => by
      dsimp only [gSlotsDel] at h
      cases hc : (Nat.ble (Nat.add o w.bytes) off || Nat.ble endOff o)
      · rw [hc] at h; have ⟨hm, hd⟩ := mem_gSlotsDel h; exact ⟨List.mem_cons_of_mem _ hm, hd⟩
      · rw [hc] at h; rcases List.mem_cons.mp h with rfl | hm
        · rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at hc; exact ⟨List.mem_cons_self, hc⟩
        · have ⟨hm', hd⟩ := mem_gSlotsDel hm; exact ⟨List.mem_cons_of_mem _ hm', hd⟩

private def gSlotsInvalidate (slots : GSlots) (off len : Nat) : GSlots :=
  gSlotsDel off (Nat.add off len) slots

private def gSlotsWrite (slots : GSlots) (off : Nat) (w : MemW) (gv : GVal) : GSlots :=
  let kept := gSlotsDel off (Nat.add off w.bytes) slots
  match gv with | .any => kept | _ => (off, w, gv) :: kept

private def gSlotsFind (off : Nat) (w : MemW) : GSlots → Option GVal
  | [] => none
  | (o, w0, v) :: rest => match Nat.beq o off && memWBeq w0 w with | true => some v | false => gSlotsFind off w rest

private theorem gSlotsFind_mem {off : Nat} {w : MemW} {gv : GVal} :
    ∀ {slots : GSlots}, gSlotsFind off w slots = some gv → (off, w, gv) ∈ slots
  | [], h => by cases h
  | (o, w0, v) :: rest, h => by
      dsimp only [gSlotsFind] at h
      cases hc : (Nat.beq o off && memWBeq w0 w)
      · rw [hc] at h; exact List.mem_cons_of_mem _ (gSlotsFind_mem h)
      · rw [hc] at h; cases h; rw [Bool.and_eq_true, Nat.beq_eq, memWBeq_eq_beq, beq_iff_eq] at hc
        rcases hc with ⟨rfl, rfl⟩; exact List.mem_cons_self

private def gSlotsLookupExact (slots : GSlots) (off : Nat) (w : MemW) : GVal :=
  match gSlotsFind off w slots with | some v => v | none => .any

private theorem gSlotsLookupExact_sound {ctx : GCtx} {stack : List (BitVec 8)} {slots : GSlots}
    {off : Nat} {w : MemW} (hSl : GSlotsMatches ctx stack slots) :
    (gSlotsLookupExact slots off w).Matches ctx (Val.decodeLE w ((stack.drop off).take w.bytes)) := by
  dsimp only [gSlotsLookupExact]
  cases hf : gSlotsFind off w slots with | none => trivial | some v => exact (hSl _ (gSlotsFind_mem hf)).2

private def gSlotsLookupHi64 (slots : GSlots) (off : Nat) : GVal :=
  match Nat.ble 8 off with
  | false => .any
  | true => match gSlotsFind (Nat.sub off 8) .w128 slots with
      | some (.val (.v128 bv)) => .val (.int .w64 ((bv >>> 64).truncate 64))
      | _ => .any

private def gSlotsLookup (slots : GSlots) (off : Nat) (w : MemW) : GVal :=
  match gSlotsFind off w slots with
  | some v => v
  | none => match w with
      | .w64 => match gSlotsFind off .w128 slots with
          | some (.val (.v128 bv)) => .val (.int .w64 (bv.truncate 64))
          | _ => gSlotsLookupHi64 slots off
      | _ => .any

private theorem gSlotsLookup_sound {ctx : GCtx} {stack : List (BitVec 8)} {slots : GSlots}
    {off : Nat} {w : MemW} (hSl : GSlotsMatches ctx stack slots) :
    (gSlotsLookup slots off w).Matches ctx (Val.decodeLE w ((stack.drop off).take w.bytes)) := by
  have hLane : ∀ {baseOff o : Nat} {i : Fin 2} {bv : BitVec 128},
      (baseOff, .w128, .val (.v128 bv)) ∈ slots → baseOff + 8 * i.val = o →
      Val.decodeLE .w64 ((stack.drop o).take 8) = .int .w64 (AtomSep.Pure.lane64 bv i) := by
    intro baseOff o i bv hMem hOff
    have hM := (hSl _ hMem).2; dsimp only [GVal.Matches] at hM; rw [ProofLib.Core.V5.val_decodeLE_w128_slice] at hM; cases hM
    rw [ProofLib.Core.V5.val_decodeLE_w64_slice, ← hOff]; congr 1
    exact (AtomSep.Pure.lane64_word128OfBytesLE stack baseOff i.isLt).symm
  have hHi : (gSlotsLookupHi64 slots off).Matches ctx (Val.decodeLE .w64 ((stack.drop off).take 8)) := by
    dsimp only [gSlotsLookupHi64]
    cases h8 : Nat.ble 8 off with | false => trivial | true =>
    have h8' : 8 ≤ off := Nat.ble_eq.mp h8
    cases hf : gSlotsFind (Nat.sub off 8) .w128 slots with | none => trivial | some gv =>
    cases gv with | val v0 => (cases v0 with | v128 bv => exact hLane (i := ⟨1, by decide⟩) (gSlotsFind_mem hf) (show off - 8 + 8 * 1 = off by omega) | _ => trivial) | _ => trivial
  dsimp only [gSlotsLookup]
  cases hf : gSlotsFind off w slots with
  | some v => exact (hSl _ (gSlotsFind_mem hf)).2
  | none =>
      cases w <;> try trivial
      cases hf16 : gSlotsFind off .w128 slots with
      | none => exact hHi
      | some gv => cases gv with
          | val v0 => cases v0 with
              | v128 bv => simpa [GVal.Matches, lane64_0_eq_truncate] using hLane (i := ⟨0, by decide⟩) (gSlotsFind_mem hf16) (by simp)
              | _ => exact hHi
          | _ => exact hHi

private theorem gSlotsInvalidate_updateBytes_sound {ctx : GCtx} {stack val : List (BitVec 8)}
    {slots : GSlots} {off : Nat} (hLen : stack.length = 34800) (hEnd : off + val.length ≤ 34800)
    (hSl : GSlotsMatches ctx stack slots) :
    GSlotsMatches ctx (ProofLib.Core.V5.updateBytes stack off val) (gSlotsInvalidate slots off val.length) := fun sl hMem => by
  have ⟨hIn, hDisj⟩ := mem_gSlotsDel hMem
  have hDisj' : sl.1 + sl.2.1.bytes ≤ off ∨ off + val.length ≤ sl.1 := hDisj
  have ⟨hB, hM⟩ := hSl sl hIn; exact ⟨hB, by rw [updateBytes_slice_disjoint (by omega) hDisj']; exact hM⟩

private theorem gSlotsWrite_any_sound {ctx : GCtx} {stack : List (BitVec 8)} {slots : GSlots}
    {off : Nat} {w : MemW} {v : Val} (hLen : stack.length = 34800) (hEnd : off + w.bytes ≤ 34800)
    (hSl : GSlotsMatches ctx stack slots) :
    GSlotsMatches ctx (ProofLib.Core.V5.updateBytes stack off (Val.encodeLE w v)) (gSlotsWrite slots off w .any) := by
  have hEncLen := Val.encodeLE_length w v
  simpa [gSlotsWrite, gSlotsInvalidate, hEncLen] using gSlotsInvalidate_updateBytes_sound (off := off) (val := Val.encodeLE w v) hLen (by omega) hSl

private theorem gSlotsWrite_sound {ctx : GCtx} {stack : List (BitVec 8)} {slots : GSlots}
    {off : Nat} {w : MemW} {gv : GVal} {v : Val}
    (hLen : stack.length = 34800) (hEnd : off + w.bytes ≤ 34800)
    (hSl : GSlotsMatches ctx stack slots) (hM : gv.Matches ctx v) (hTy : v.ty = w.toTy) :
    GSlotsMatches ctx (ProofLib.Core.V5.updateBytes stack off (Val.encodeLE w v)) (gSlotsWrite slots off w gv) := by
  have hEncLen := Val.encodeLE_length w v
  have hKept := gSlotsWrite_any_sound (v := v) hLen hEnd hSl
  cases gv with | any => exact hKept | _ =>
  intro sl hMem; simp only [gSlotsWrite, List.mem_cons] at hMem
  rcases hMem with rfl | hIn
  · refine ⟨hEnd, ?_⟩; have hEq := updateBytes_slice_eq (bs := stack) (patch := Val.encodeLE w v) (off := off) (by omega)
    rw [hEncLen] at hEq; rw [hEq, Val.decodeLE_encodeLE w hTy]; exact hM
  · exact hKept sl hIn

private def kyberDecRoLen : SymId → Option Nat
  | 1 | 3 | 4 | 9 | 11 | 13 | 14 | 17 | 18 | 20 | 21 | 22 => some 16
  | 6 => some 256 | 8 => some 122 | 10 => some 8 | 12 => some 132 | 19 => some 192 | _ => none

private def kyberDecRoExactBytes : SymId → Option (List (BitVec 8))
  | 1 => some LibsignalBinary.Generated.Crypto.cst16_off2110Atom.bytes
  | 3 => some LibsignalBinary.Generated.Crypto.cst16_off2120Atom.bytes
  | 4 => some LibsignalBinary.Generated.Crypto.cst16_off2130Atom.bytes
  | 6 => some Ntt1024Rodata.zetaAtom.bytes
  | 8 => some (Ntt1024Rodata.zetaAtom.bytes.drop 134)
  | 9 => some LibsignalBinary.Generated.Crypto.cst16_off2140Atom.bytes
  | 10 => some (Ntt1024Rodata.zetaAtom.bytes.drop 248)
  | 11 => some LibsignalBinary.Generated.Crypto.cst16_off2150Atom.bytes
  | 12 => some (Ntt1024Rodata.zetaAtom.bytes.drop 124)
  | 13 => some LibsignalBinary.Generated.Crypto.cst16_off2160Atom.bytes
  | 14 => some LibsignalBinary.Generated.Crypto.cst16_off2170Atom.bytes
  | 17 => some LibsignalBinary.Generated.Crypto.cst16_off2180Atom.bytes
  | 18 => some LibsignalBinary.Generated.Crypto.cst16_off2190Atom.bytes
  | 19 => some keccakRcAtom.bytes
  | 20 => some LibsignalBinary.Generated.Crypto.cst16_off21a0Atom.bytes
  | 21 => some LibsignalBinary.Generated.Crypto.cst16_off21c0Atom.bytes
  | 22 => some LibsignalBinary.Generated.Crypto.cst16_off21b0Atom.bytes
  | _ => none

set_option maxRecDepth 2000 in
private theorem kyberDecRoExact_ptsTo_slice (pl : LinkPlacement) (s : SymId)
    (bs : List (BitVec 8)) (off w : Nat) (hBs : kyberDecRoExactBytes s = some bs) (hbnd : off + w ≤ bs.length) :
    ((bs.drop off).take w).length = w ∧
      (Kyber1024LoadedCtx pl ⊢ ptsTo (kyberDecDivSymAddr pl s + BitVec.ofNat 64 off) .discarded ((bs.drop off).take w)) := by
  let Goal (s0 : SymId) (bs0 : List (BitVec 8)) := ((bs0.drop off).take w).length = w ∧
    (Kyber1024LoadedCtx pl ⊢ ptsTo (kyberDecDivSymAddr pl s0 + BitVec.ofNat 64 off) .discarded ((bs0.drop off).take w))
  have hSub : ∀ (s0 : SymId) (bs0 : List (BitVec 8)) (hbnd0 : off + w ≤ bs0.length)
      (atom : AtomSep.ObjLink.ObjDataAtom) (base : Nat), atom.relocs = [] → base ≤ atom.size → atom.bytes.length = atom.size →
      bs0 = atom.bytes.drop base → kyberDecDivSymAddr pl s0 = pl.atomAddr atom.id + BitVec.ofNat 64 base →
      (Ntt1024Rodata.KyberDecapsRodataCtx pl ⊢ RODataAtomLoaded atom pl) → Goal s0 bs0 := by
    intro s0 bs0 hbnd0 atom base hnorel hbase hbl hEq haddr hro
    have hLenBs : bs0.length = atom.size - base := by rw [hEq, List.length_drop, hbl]
    refine ⟨by simp; omega, ?_⟩
    rw [haddr, BitVec.add_assoc, ← BitVec.ofNat_add, hEq, List.drop_drop]
    exact Entails.trans (kyberCtx_decaps_rodata pl) (Entails.trans hro (AtomSep.ObjLink.RODataAtomLoaded.to_ptsTo_slice (off := base + off) (len := w) hnorel hbl (by omega)))
  have hD : ∀ (s0 : SymId) (a : AtomSep.ObjLink.ObjDataAtom) (hbnd0 : off + w ≤ a.bytes.length),
      a.relocs = [] → a.bytes.length = a.size →
      (mlkemV5KyberDec_hints.dataRefs.find? (fun d => d.sym == s0)).map (fun d => (d.target, d.addend == d.symAddend)) = some (.atom a.id 0, true) →
      (Ntt1024Rodata.KyberDecapsRodataCtx pl ⊢ RODataAtomLoaded a pl) → Goal s0 a.bytes := by
    intro s0 a hbnd0 hrel hbl hf hro
    refine hSub s0 a.bytes hbnd0 a 0 hrel (Nat.zero_le _) hbl (by simp) ?_ hro
    cases hf0 : mlkemV5KyberDec_hints.dataRefs.find? (fun d => d.sym == s0) with
    | none => simp [hf0] at hf
    | some d =>
        simp only [hf0, Option.map_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at hf
        simp only [kyberDecDivSymAddr, hf0, hf.1, hf.2, AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]; bv_omega
  have hS : ∀ (s0 : SymId) (bs0 : List (BitVec 8)) (hbnd0 : off + w ≤ bs0.length)
      (a : AtomSep.ObjLink.ObjDataAtom) (base : Nat), bs0 = a.bytes.drop base → a.relocs = [] → base ≤ a.size → a.bytes.length = a.size →
      mlkemV5KyberDec_hints.dataRefs.find? (fun d => d.sym == s0) = none →
      (mlkemV5KyberDec_hints.syms.find? (fun d => d.sym == s0)).map (fun d => (d.target, d.addend)) = some (.atom a.id 0, (base : Int)) →
      (Ntt1024Rodata.KyberDecapsRodataCtx pl ⊢ RODataAtomLoaded a pl) → Goal s0 bs0 := by
    intro s0 bs0 hbnd0 a base hbs hrel hle hbl hn hf hro
    refine hSub s0 bs0 hbnd0 a base hrel hle hbl hbs ?_ hro
    cases hf0 : mlkemV5KyberDec_hints.syms.find? (fun d => d.sym == s0) with
    | none => simp [hf0] at hf
    | some d =>
        simp only [hf0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
        simp only [kyberDecDivSymAddr, hn, hf0, hf.1, hf.2, AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.ofInt_natCast]; bv_omega
  match s, hBs with
  | 1, h => cases h; exact hD 1 LibsignalBinary.Generated.Crypto.cst16_off2110Atom hbnd rfl rfl (by decide) (by unfold Ntt1024Rodata.KyberDecapsRodataCtx; sep_cancel)
  | 3, h => cases h; exact hD 3 LibsignalBinary.Generated.Crypto.cst16_off2120Atom hbnd rfl rfl (by decide) (by unfold Ntt1024Rodata.KyberDecapsRodataCtx; sep_cancel)
  | 4, h => cases h; exact hD 4 LibsignalBinary.Generated.Crypto.cst16_off2130Atom hbnd rfl rfl (by decide) (by unfold Ntt1024Rodata.KyberDecapsRodataCtx; sep_cancel)
  | 6, h => cases h; exact hS 6 _ hbnd Ntt1024Rodata.zetaAtom 0 (by simp) rfl (by decide) rfl (by decide) (by decide) (by unfold Ntt1024Rodata.KyberDecapsRodataCtx; sep_cancel)
  | 8, h => cases h; exact hS 8 _ hbnd Ntt1024Rodata.zetaAtom 134 rfl rfl (by decide) rfl (by decide) (by decide) (by unfold Ntt1024Rodata.KyberDecapsRodataCtx; sep_cancel)
  | 9, h => cases h; exact hD 9 LibsignalBinary.Generated.Crypto.cst16_off2140Atom hbnd rfl rfl (by decide) (by unfold Ntt1024Rodata.KyberDecapsRodataCtx; sep_cancel)
  | 10, h => cases h; exact hS 10 _ hbnd Ntt1024Rodata.zetaAtom 248 rfl rfl (by decide) rfl (by decide) (by decide) (by unfold Ntt1024Rodata.KyberDecapsRodataCtx; sep_cancel)
  | 11, h => cases h; exact hD 11 LibsignalBinary.Generated.Crypto.cst16_off2150Atom hbnd rfl rfl (by decide) (by unfold Ntt1024Rodata.KyberDecapsRodataCtx; sep_cancel)
  | 12, h => cases h; exact hS 12 _ hbnd Ntt1024Rodata.zetaAtom 124 rfl rfl (by decide) rfl (by decide) (by decide) (by unfold Ntt1024Rodata.KyberDecapsRodataCtx; sep_cancel)
  | 13, h => cases h; exact hD 13 LibsignalBinary.Generated.Crypto.cst16_off2160Atom hbnd rfl rfl (by decide) (by unfold Ntt1024Rodata.KyberDecapsRodataCtx; sep_cancel)
  | 14, h => cases h; exact hD 14 LibsignalBinary.Generated.Crypto.cst16_off2170Atom hbnd rfl rfl (by decide) (by unfold Ntt1024Rodata.KyberDecapsRodataCtx; sep_cancel)
  | 17, h => cases h; exact hD 17 LibsignalBinary.Generated.Crypto.cst16_off2180Atom hbnd rfl rfl (by decide) (by unfold Ntt1024Rodata.KyberDecapsRodataCtx; sep_cancel)
  | 18, h => cases h; exact hD 18 LibsignalBinary.Generated.Crypto.cst16_off2190Atom hbnd rfl rfl (by decide) (by unfold Ntt1024Rodata.KyberDecapsRodataCtx; sep_cancel)
  | 19, h => cases h; exact hS 19 _ hbnd keccakRcAtom 0 (by simp) rfl (by decide) rfl (by decide) (by decide) (by unfold Ntt1024Rodata.KyberDecapsRodataCtx; sep_cancel)
  | 20, h => cases h; exact hD 20 LibsignalBinary.Generated.Crypto.cst16_off21a0Atom hbnd rfl rfl (by decide) (by unfold Ntt1024Rodata.KyberDecapsRodataCtx; sep_cancel)
  | 21, h => cases h; exact hD 21 LibsignalBinary.Generated.Crypto.cst16_off21c0Atom hbnd rfl rfl (by decide) (by unfold Ntt1024Rodata.KyberDecapsRodataCtx; sep_cancel)
  | 22, h => cases h; exact hD 22 LibsignalBinary.Generated.Crypto.cst16_off21b0Atom hbnd rfl rfl (by decide) (by unfold Ntt1024Rodata.KyberDecapsRodataCtx; sep_cancel)
  | 0, h | 2, h | 5, h | 7, h | 15, h | 16, h | _ + 23, h => cases h

private theorem kyberDecRoLen_eq (s : SymId) {n : Nat} (h : kyberDecRoLen s = some n) :
    ∃ bs, kyberDecRoExactBytes s = some bs ∧ bs.length = n := by
  match s, h with
  | 1, h | 3, h | 4, h | 6, h | 8, h | 9, h | 10, h | 11, h | 12, h
  | 13, h | 14, h | 17, h | 18, h | 19, h | 20, h | 21, h | 22, h =>
      cases h; exact ⟨_, rfl, by decide +kernel⟩
  | 0, h | 2, h | 5, h | 7, h | 15, h | 16, h | _ + 23, h => cases h

private theorem kyberDecDivSymAddr_19 (pl : LinkPlacement) :
    kyberDecDivSymAddr pl 19 = pl.atomAddr keccakRcAtom.id := by
  have hnone : mlkemV5KyberDec_hints.dataRefs.find? (fun d => d.sym == 19) = none := by decide
  have hf : (mlkemV5KyberDec_hints.syms.find? (fun d => d.sym == 19)).map (fun d => (d.target, d.addend)) =
      some (.atom keccakRcAtom.id 0, 0) := by decide
  cases h : mlkemV5KyberDec_hints.syms.find? (fun d => d.sym == 19) with
  | none => simp [h] at hf
  | some d =>
      simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
      rcases hf with ⟨ht, ha⟩
      simp only [kyberDecDivSymAddr, hnone, h, ht, ha, AtomSep.ObjLink.LinkPlacement.resolveTarget,
        AtomSep.ObjLink.LinkPlacement.targetBase]
      bv_omega

private def gSimdEvalIds : List Nat :=
  [5139, 931, 963, 2111, 2107, 835, 2232, 5511, 263]

private theorem gSimdEvalIds_ok :
    ∀ id ∈ gSimdEvalIds,
      0x100 ≤ id ∧ id ≠ 0x118 ∧
      ∃ eff timing ty, ProofLib.Arm64.V4.arm64RawTable id = some (eff, timing, [ty]) := by
  have hDec : gSimdEvalIds.all (fun id =>
      decide (0x100 ≤ id) && decide (id ≠ 0x118) &&
      match ProofLib.Arm64.V4.arm64RawTable id with
      | some (_, _, [_]) => true
      | _ => false) = true := by decide
  intro id hmem
  have h := (List.all_eq_true.mp hDec) id hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  refine ⟨h1, h2, ?_⟩
  cases hT : ProofLib.Arm64.V4.arm64RawTable id with
  | none => rw [hT] at h3; cases h3
  | some p =>
      rcases p with ⟨eff, timing, retTys⟩
      rw [hT] at h3
      cases retTys with
      | nil => cases h3
      | cons ty rest =>
          cases rest with
          | nil => exact ⟨eff, timing, ty, rfl⟩
          | cons _ _ => cases h3

private def gRawIds : List Nat :=
  [5248, 5504, 835, 5139, 1519, 931, 963, 2111, 280, 2107, 2232, 263, 5511, 273,
   935, 272, 1851, 771, 899, 47885, 1322, 2097, 1344, 2136, 2456, 2328, 5347, 2460, 2332, 5283,
   5219, 2094, 275, 30560, 818, 25248, 2098, 2102, 258, 816, 944, 25568, 822,
   819, 2090, 30368, 2392, 16912, 1074, 4129, 5153, 48112, 936, 2184, 2594, 259]

private theorem gRawIds_table_ok :
    ∀ id ∈ gRawIds,
      ∃ eff timing ty, ProofLib.Arm64.V4.arm64RawTable id = some (eff, timing, [ty]) := by
  have hDec : gRawIds.all (fun id =>
      match ProofLib.Arm64.V4.arm64RawTable id with
      | some (_, _, [_]) => true
      | _ => false) = true := by decide
  intro id hmem
  have h := (List.all_eq_true.mp hDec) id hmem
  cases hT : ProofLib.Arm64.V4.arm64RawTable id with
  | none => rw [hT] at h; cases h
  | some p =>
      rcases p with ⟨eff, timing, retTys⟩
      rw [hT] at h
      cases retTys with
      | nil => cases h
      | cons ty rest =>
          cases rest with
          | nil => exact ⟨eff, timing, ty, rfl⟩
          | cons _ _ => cases h

private def extractGVals : List GVal → Option (List Val)
  | [] => some []
  | .val v :: rest => (extractGVals rest).map (v :: ·)
  | _ :: _ => none

private theorem extractGVals_sound {ctx : GCtx} {sargs : List GVal} {args : List Val} {vs : List Val}
    (hm : List.Forall₂ (GVal.Matches ctx) sargs args) (hEx : extractGVals sargs = some vs) :
    args = vs := by
  induction sargs generalizing args vs with
  | nil => cases hm; cases hEx; rfl
  | cons gv gs ih =>
      cases hm with
      | cons h1 hRest =>
          cases gv with
          | val v0 =>
              dsimp [GVal.Matches] at h1; subst h1
              dsimp [extractGVals] at hEx
              simp only [Option.map_eq_some_iff] at hEx
              rcases hEx with ⟨rest, hR, rfl⟩
              rw [ih hRest hR]
          | _ => cases hEx

private def gValHasTy (ty : ProofLib.V4.Ty) : GVal → Bool
  | .val v => v.ty == ty
  | .ptr _ _ | .ro _ _ | .roPage _ _ | .roPageOff _ _
  | .lane64 _ _ _ | .cnt _ | .cntSub255 _ | .cntClamped _ | .cntClampedSub256 _ | .row | .rowNext => ty == .int .w64
  | .rhoVec _ | .rhoDup _ | .lane _ _ | .laneZip _ _ _ _ | .laneHiZext _ _ => ty == .v128
  | .cntEq255 _ | .cntNe255 _ | .cntGe255 _ | .cntGe256 _ | .cntLt256 _ => ty == .bool
  | .any => false

private theorem gValHasTy_sound {ctx : GCtx} {ty : ProofLib.V4.Ty} {gv : GVal} {v : Val}
    (hm : gv.Matches ctx v) (ht : gValHasTy ty gv = true) :
    v.ty = ty := by
  cases gv with
  | any => cases ht
  | val v0 => subst hm; simpa [gValHasTy] using ht
  | ptr _ _ | ro _ _ | roPage _ _ | roPageOff _ _
  | lane64 _ _ _ | cnt _ | cntSub255 _ | cntClamped _ | cntClampedSub256 _ | row | rowNext =>
      dsimp only [GVal.Matches] at hm; subst hm
      have hty : ty = .int .w64 := by simpa [gValHasTy] using ht
      subst hty; rfl
  | rhoVec _ | rhoDup _ | lane _ _ | laneZip _ _ _ _ | laneHiZext _ _ =>
      dsimp only [GVal.Matches] at hm; subst hm
      have hty : ty = .v128 := by simpa [gValHasTy] using ht
      subst hty; rfl
  | cntEq255 _ | cntNe255 _ | cntGe255 _ | cntGe256 _ | cntLt256 _ =>
      dsimp only [GVal.Matches] at hm; subst hm
      have hty : ty = .bool := by simpa [gValHasTy] using ht
      subst hty; rfl

private def gValTyOk (w : MemW) (gv : GVal) : Bool := gValHasTy w.toTy gv

private theorem gValTyOk_sound {ctx : GCtx} {w : MemW} {gv : GVal} {v : Val}
    (hm : gv.Matches ctx v) (ht : gValTyOk w gv = true) : v.ty = w.toTy :=
  gValHasTy_sound hm ht

private def evalGPureSpecial (op : ProofLib.V4.CorePureOp) (sargs : List GVal) : Option GVal :=
  match op, sargs with
  | .allocaAddr 0 off, [] => if 0 ≤ off then some (.ptr 0 off.toNat) else none
  | .symAddr s addend, [] =>
      if 0 ≤ addend then
        match kyberDecRoBaseOff s with
        | some (s0, baseOff) => some (.ro s0 ((baseOff + addend.toNat) % 2 ^ 64))
        | none => some (.ro s (addend.toNat % 2 ^ 64))
      else none
  | .tlsBase, [] => some (.val (.int .w64 0#64))
  | .bin .add .w64, [.ptr b o, .val (.int .w64 k)] => some (.ptr b ((o + k.toNat) % 2 ^ 64))
  | .bin .add .w64, [.val (.int .w64 k), .ptr b o] => some (.ptr b ((o + k.toNat) % 2 ^ 64))
  | .bin .add .w64, [.ro s o, .val (.int .w64 k)] => some (.ro s ((o + k.toNat) % 2 ^ 64))
  | .bin .add .w64, [.val (.int .w64 k), .ro s o] => some (.ro s ((o + k.toNat) % 2 ^ 64))
  | .bin .add .w64, [.roPage s o, .roPageOff s' o'] =>
      if s == s' && o == o' then some (.ro s o) else none
  | .bin .add .w64, [.roPageOff s' o', .roPage s o] =>
      if s == s' && o == o' then some (.ro s o) else none
  | .bin .add .w64, [.row, .val (.int .w64 1#64)] => some .rowNext
  | .bin .add .w64, [.val (.int .w64 1#64), .row] => some .rowNext
  | .bin .sub .w64, [.ptr b o, .val (.int .w64 k)] =>
      if k.toNat ≤ o then some (.ptr b (o - k.toNat)) else none
  | .bin .sub .w64, [.cnt j, .val (.int .w64 255#64)] =>
      if j < 4 then some (.cntSub255 j) else none
  | .bin .sub .w64, [.cntClamped j, .val (.int .w64 256#64)] =>
      if j < 4 then some (.cntClampedSub256 j) else none
  | .bin .or .w64, [.val (.int .w64 0#64), x] =>
      if gValHasTy (.int .w64) x then some x else none
  | .bin .or .w64, [x, .val (.int .w64 0#64)] =>
      if gValHasTy (.int .w64) x then some x else none
  | .bin .or .w64, [.ptr 0 o, .val (.int .w64 k)] =>
      if o % 16 == 0 && k.toNat < 16 then some (.ptr 0 (o + k.toNat)) else none
  | .bin .or .w64, [.val (.int .w64 k), .ptr 0 o] =>
      if o % 16 == 0 && k.toNat < 16 then some (.ptr 0 (o + k.toNat)) else none
  | .bin .and .w64, [.ro s o, .val (.int .w64 0xfffffffffffff000#64)] => some (.roPage s o)
  | .bin .and .w64, [.ro s o, .val (.int .w64 0xfff#64)] => some (.roPageOff s o)
  | .cmp .eq .w64, [.ptr b1 o1, .ptr b2 o2] =>
      if b1 == b2 && o1 < 2 ^ 64 && o2 < 2 ^ 64 then some (.val (.bool (o1 == o2))) else none
  | .cmp .ne .w64, [.ptr b1 o1, .ptr b2 o2] =>
      if b1 == b2 && o1 < 2 ^ 64 && o2 < 2 ^ 64 then some (.val (.bool (o1 != o2))) else none
  | .cmp .eq .w64, [.cntSub255 j, .val (.int .w64 0#64)] =>
      if j < 4 then some (.cntEq255 j) else none
  | .cmp .eq .w64, [.val (.int .w64 0#64), .cntSub255 j] =>
      if j < 4 then some (.cntEq255 j) else none
  | .cmp .eq .w64, [.cntClampedSub256 j, .val (.int .w64 0#64)] =>
      if j < 4 then some (.cntGe256 j) else none
  | .cmp .eq .w64, [.val (.int .w64 0#64), .cntClampedSub256 j] =>
      if j < 4 then some (.cntGe256 j) else none
  | .cmp .uge .w64, [.cnt j, .val (.int .w64 255#64)] =>
      if j < 4 then some (.cntGe255 j) else none
  | .cmp .uge .w64, [.cntClamped j, .val (.int .w64 256#64)] =>
      if j < 4 then some (.cntGe256 j) else none
  | .cmp .uge .w64, [.cnt j, .val (.int .w64 256#64)] =>
      if j < 4 then some (.cntGe256 j) else none
  | .boolNot, [.cntEq255 j] => if j < 4 then some (.cntNe255 j) else none
  | .boolNot, [.cntGe256 j] => if j < 4 then some (.cntLt256 j) else none
  | .boolNot, [.cntLt256 j] => if j < 4 then some (.cntGe256 j) else none
  | .boolAnd, [.cntGe255 j1, .cntNe255 j2] =>
      if j1 == j2 && j1 < 4 then some (.cntGe256 j1) else none
  | .boolAnd, [.cntNe255 j2, .cntGe255 j1] =>
      if j1 == j2 && j1 < 4 then some (.cntGe256 j1) else none
  | .select ty, [.val (.bool c), x, y] =>
      let res := if c then x else y
      if gValHasTy ty res then some res else none
  | .select (.int .w64), [.cntGe256 j1, .val (.int .w64 256#64), .cnt j2] =>
      if j1 == j2 && j1 < 4 then some (.cntClamped j1) else none
  | _, _ => none

private def evalGPureFallback (op : ProofLib.V4.CorePureOp) (sargs : List GVal) : GVal :=
  match sargs with
  | [.any] | [.any, _] | [_, .any] => .any
  | _ =>
      match evalGPureSpecial op sargs with
      | some gv => gv
      | none =>
          match op with
          | .allocaAddr _ _ | .symAddr _ _ => .any
          | _ =>
              match extractGVals sargs with
              | some vs => .val (ProofLib.V4.evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 op vs)
              | none => .any

private def gGetD4 : List GVal → Nat → GVal
  | [], _ => .any
  | a :: b :: c :: d :: rest, n =>
      match Nat.blt n 4 with
      | false => gGetD4 rest (Nat.sub n 4)
      | true => match n with | 0 => a | 1 => b | 2 => c | _ => d
  | a :: rest, n => match n with | 0 => a | k + 1 => gGetD4 rest k

private theorem gGetD4_eq : ∀ (l : List GVal) (n : Nat), gGetD4 l n = l.getD n .any
  | [], _ => rfl
  | [_], n => by cases n <;> rfl
  | [_, _], n => by rcases n with _ | _ | n <;> rfl
  | [_, _, _], n => by rcases n with _ | _ | _ | n <;> rfl
  | _ :: _ :: _ :: _ :: rest, n => by
      dsimp only [gGetD4]
      cases hlt : Nat.blt n 4 with
      | true => have hn := Nat.blt_eq.mp hlt; rcases n with _ | _ | _ | _ | _ <;> first | rfl | omega
      | false =>
          have hn : 4 ≤ n := by by_contra h; have h1 := Nat.blt_eq.mpr (by omega : n < 4); rw [hlt] at h1; cases h1
          rw [gGetD4_eq rest (Nat.sub n 4)]
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
          rw [show Nat.sub (k + 4) 4 = k from Nat.add_sub_cancel k 4]; rfl

private def add64Mod (o k : Nat) : Nat :=
  let s := Nat.add o k
  match Nat.blt s 18446744073709551616 with | true => s | false => Nat.mod s 18446744073709551616

private theorem add64Mod_eq (o k : Nat) : add64Mod o k = (o + k) % 2 ^ 64 := by
  dsimp only [add64Mod]
  cases h : Nat.blt (Nat.add o k) 18446744073709551616 with
  | true => exact (Nat.mod_eq_of_lt (Nat.blt_eq.mp h)).symm
  | false => rfl

private def subMod (m x y : Nat) : Nat :=
  match Nat.ble y x with | true => Nat.sub x y | false => Nat.sub (Nat.add x m) y

private theorem bv_ofNat_add64Mod (a b : BitVec 64) :
    BitVec.ofNat 64 (add64Mod a.toFin.val b.toFin.val) = a + b := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_add, add64Mod_eq, Nat.mod_mod]; rfl

private theorem bv_ofNat_subMod {w : Nat} (a b : BitVec w) :
    BitVec.ofNat w (subMod (2 ^ w) a.toFin.val b.toFin.val) = a - b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.toFin.isLt; have hb := b.toFin.isLt; dsimp only [subMod]
  cases h : Nat.ble b.toFin.val a.toFin.val with
  | true =>
      have hle := Nat.ble_eq.mp h
      rw [BitVec.toNat_ofNat, BitVec.toNat_sub]; change (a.toFin.val - b.toFin.val) % 2 ^ w = (2 ^ w - b.toFin.val + a.toFin.val) % 2 ^ w
      rw [show 2 ^ w - b.toFin.val + a.toFin.val = 2 ^ w + (a.toFin.val - b.toFin.val) by omega, Nat.add_mod_left]
  | false =>
      have hgt : a.toFin.val < b.toFin.val := by
        by_contra h1; have h2 := Nat.ble_eq.mpr (by omega : b.toFin.val ≤ a.toFin.val); rw [h] at h2; cases h2
      rw [BitVec.toNat_ofNat, BitVec.toNat_sub]; change (a.toFin.val + 2 ^ w - b.toFin.val) % 2 ^ w = (2 ^ w - b.toFin.val + a.toFin.val) % 2 ^ w
      congr 1; omega

private def evalGPure (_extCalls : Bool) (senv : List GVal) (op : ProofLib.V4.CorePureOp) (av : List VarId) : GVal :=
  match op with
  | .allocaAddr 0 (.ofNat n) => .ptr 0 n
  | .const w v => .val (.int w v)
  | .constBool b => .val (.bool b)
  | .const128 v => .val (.v128 v)
  | .ovf _ _ => .any
  | _ => evalGPureFallback op (av.map (gGetD4 senv))

private theorem evalGPureSpecial_sound {ctx : GCtx} {ab : AllocaId → BitVec 64}
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0)
    (hCnts : ∀ j < 4, ctx.cnts j ≤ 272)
    (op : ProofLib.V4.CorePureOp) (sargs : List GVal) (args : List Val) (res : GVal)
    (hm : List.Forall₂ (GVal.Matches ctx) sargs args)
    (hs : evalGPureSpecial op sargs = some res) :
    res.Matches ctx (ProofLib.V4.evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 op args) := by
  have hOr0 : ∀ (isL : Bool) (x : GVal) (v : Val),
      x.Matches ctx v → gValHasTy (.int .w64) x = true →
      x.Matches ctx (ProofLib.V4.evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 (.bin .or .w64)
        (if isL then [.int .w64 0#64, v] else [v, .int .w64 0#64])) := fun isL x v hx ht => by
    have hvty := gValHasTy_sound hx ht
    cases v with
    | int w c => cases w <;> cases hvty; cases isL <;>
        (dsimp [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt];
         simpa [BitVec.zero_or, BitVec.or_zero] using hx)
    | _ => cases hvty
  have hPtrEq : ∀ (b : BitVec 64) (o1 o2 : Nat), o1 < 2 ^ 64 → o2 < 2 ^ 64 →
      (b + BitVec.ofNat 64 o1 = b + BitVec.ofNat 64 o2 ↔ o1 = o2) := fun b o1 o2 h1 h2 =>
    ⟨fun heq => by
      have hNat := congrArg BitVec.toNat (show BitVec.ofNat 64 o1 = BitVec.ofNat 64 o2 by bv_omega)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hNat; exact hNat,
     fun h => by rw [h]⟩
  unfold evalGPureSpecial at hs
  split at hs <;> try cases hs
  · rename_i off; cases hm; split at hs <;> cases hs; rename_i hge
    dsimp only [GVal.Matches, ProofLib.V4.evalCorePureOp, gBases]; rw [hAb0, show (off : Int) = (off.toNat : Int) by omega, BitVec.ofInt_natCast]; simp [show max off 0 = off by omega]
  · rename_i s addend; cases hm; split at hs; swap; · cases hs
    rename_i hge; cases hB : kyberDecRoBaseOff s with
    | none => simp only [hB, Option.some.injEq] at hs; subst hs; dsimp only [GVal.Matches, ProofLib.V4.evalCorePureOp]; congr 1; congr 1; rw [show (addend : Int) = (addend.toNat : Int) by omega, BitVec.ofInt_natCast]; bv_omega
    | some p => rcases p with ⟨s0, baseOff⟩; simp only [hB, Option.some.injEq] at hs; subst hs; dsimp only [GVal.Matches, ProofLib.V4.evalCorePureOp]; congr 1; rw [kyberDecRoBaseOff_sound ctx.pl hB, show (addend : Int) = (addend.toNat : Int) by omega, BitVec.ofInt_natCast]; bv_omega
  · cases hm; rfl
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD, ProofLib.V4.W.bits]; congr 1; bv_omega
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD, ProofLib.V4.W.bits]; congr 1; bv_omega
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD, ProofLib.V4.W.bits]; congr 1; bv_omega
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD, ProofLib.V4.W.bits]; congr 1; bv_omega
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD, ProofLib.V4.W.bits]; congr 1; exact bv64_page_add_off _
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD, ProofLib.V4.W.bits]; congr 1; rw [BitVec.add_comm]; exact bv64_page_add_off _
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; dsimp only [GVal.Matches] at h1 h2; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD, ProofLib.V4.W.bits]; congr 1; bv_omega
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; dsimp only [GVal.Matches] at h1 h2; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD, ProofLib.V4.W.bits]; congr 1; bv_omega
  · rename_i b o k; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; rename_i hle; subst h1; subst h2
    dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD, ProofLib.V4.W.bits]; congr 1
    have hkLt : k.toNat < 2 ^ 64 := k.isLt
    have hBv : BitVec.ofNat 64 (o - k.toNat) + k = BitVec.ofNat 64 o := by have h := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel hle); rwa [BitVec.ofNat_add, BitVec.ofNat_toNat] at h
    bv_omega
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; dsimp only [GVal.Matches] at h1 h2; subst h1; subst h2; rfl
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; dsimp only [GVal.Matches] at h1 h2; subst h1; subst h2; rfl
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; rename_i ht; subst h1; exact hOr0 true res _ h2 ht
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; rename_i ht; subst h2; exact hOr0 false res _ h1 ht
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD, ProofLib.V4.W.bits, gBases]; congr 1; exact bv64_align16_or hAlign hc.1 hc.2
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD, ProofLib.V4.W.bits, gBases]; congr 1; rw [BitVec.or_comm]; exact bv64_align16_or hAlign hc.1 hc.2
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1; subst h2; rfl
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1; subst h2; rfl
  · rename_i b1 o1 b2 o2; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; rcases hc with ⟨⟨rfl, ho1⟩, ho2⟩; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD]; congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact hPtrEq _ o1 o2 ho1 ho2
  · rename_i b1 o1 b2 o2; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; rcases hc with ⟨⟨rfl, ho1⟩, ho2⟩; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD]; congr 1; rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]; exact not_congr (hPtrEq _ o1 o2 ho1 ho2)
  · rename_i j; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; rename_i hj; have hB := hCnts j hj; dsimp only [GVal.Matches] at h1 h2; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD]; congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; bv_omega
  · rename_i j; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; rename_i hj; have hB := hCnts j hj; dsimp only [GVal.Matches] at h1 h2; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD]; congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; bv_omega
  · rename_i j; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; dsimp only [GVal.Matches] at h1 h2; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD]; congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; have hLe : min 256 (ctx.cnts j) ≤ 256 := Nat.min_le_left _ _; exact ⟨fun heq => by have : min 256 (ctx.cnts j) = 256 := (by bv_omega); omega, fun hge => by rw [Nat.min_eq_left hge]; decide⟩
  · rename_i j; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; dsimp only [GVal.Matches] at h1 h2; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD]; congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; have hLe : min 256 (ctx.cnts j) ≤ 256 := Nat.min_le_left _ _; exact ⟨fun heq => by have : min 256 (ctx.cnts j) = 256 := (by bv_omega); omega, fun hge => by rw [Nat.min_eq_left hge]; decide⟩
  · rename_i j; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; rename_i hj; have hB := hCnts j hj; dsimp only [GVal.Matches] at h1 h2; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD]; congr 1; rw [Bool.eq_iff_iff, BitVec.ule_iff_toNat_le, decide_eq_true_eq]; simp only [BitVec.toNat_ofNat, ProofLib.V4.W.bits]; omega
  · rename_i j; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; rename_i hj; have hB := hCnts j hj; dsimp only [GVal.Matches] at h1 h2; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD]; congr 1; rw [Bool.eq_iff_iff, BitVec.ule_iff_toNat_le, decide_eq_true_eq]; simp only [BitVec.toNat_ofNat, ProofLib.V4.W.bits]; omega
  · rename_i j; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; rename_i hj; have hB := hCnts j hj; dsimp only [GVal.Matches] at h1 h2; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD]; congr 1; rw [Bool.eq_iff_iff, BitVec.ule_iff_toNat_le, decide_eq_true_eq]; simp only [BitVec.toNat_ofNat, ProofLib.V4.W.bits]; omega
  · rcases hm with _ | ⟨h1, _ | _⟩; split at hs <;> cases hs; dsimp only [GVal.Matches] at h1; subst h1; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asBool, List.getD]; congr 1
  · rcases hm with _ | ⟨h1, _ | _⟩; split at hs <;> cases hs; dsimp only [GVal.Matches] at h1; subst h1; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asBool, List.getD]; congr 1; rw [Bool.eq_iff_iff]; simp
  · rcases hm with _ | ⟨h1, _ | _⟩; split at hs <;> cases hs; dsimp only [GVal.Matches] at h1; subst h1; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asBool, List.getD]; congr 1; rw [Bool.eq_iff_iff]; simp
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; rcases hc with ⟨rfl, _⟩; dsimp only [GVal.Matches] at h1 h2; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asBool, List.getD]; congr 1; rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]; omega
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at hs <;> cases hs; rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; rcases hc with ⟨rfl, _⟩; dsimp only [GVal.Matches] at h1 h2; subst h1; subst h2; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asBool, List.getD]; congr 1; rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]; omega
  · rename_i ty c x y; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩; subst h1; cases c <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hs; split at hs <;> cases hs; rename_i ht; have hty := gValHasTy_sound (by assumption) ht; simpa [ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asBool, List.getD, hty] using (by assumption : GVal.Matches ctx _ _))
  · rename_i j1 j2; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩; split at hs <;> cases hs; rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; rcases hc with ⟨rfl, _⟩; dsimp only [GVal.Matches] at h1 h2 h3; subst h1; subst h2; subst h3; dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asBool, List.getD]
    by_cases hge : 256 ≤ ctx.cnts j1
    · simp only [hge, decide_true, ↓reduceIte, Val.ty]; rw [Nat.min_eq_left hge]
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, Val.ty]; rw [Nat.min_eq_right (by omega)]

private theorem evalGPureFallback_sound {ctx : GCtx} {ab : AllocaId → BitVec 64}
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0)
    (hCnts : ∀ j < 4, ctx.cnts j ≤ 272)
    (op : ProofLib.V4.CorePureOp) (sargs : List GVal) (args : List Val)
    (hm : List.Forall₂ (GVal.Matches ctx) sargs args) :
    (evalGPureFallback op sargs).Matches ctx
      (ProofLib.V4.evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 op args) := by
  unfold evalGPureFallback
  split <;> try trivial
  cases hSp : evalGPureSpecial op sargs with
  | some gv => exact evalGPureSpecial_sound hAb0 hAlign hCnts op sargs args gv hm hSp
  | none =>
      dsimp only
      cases op with
      | allocaAddr _ _ | symAddr _ _ => trivial
      | const _ _ | const128 _ | constBool _ | tlsBase | bin _ _ | un _ _ | cmp _ _ | ovf _ _
      | adc _ | adcCarry _ | adcOvf _ | sbb _ | sbbBorrow _ | sbbOvf _
      | zext _ _ | sext _ _ | trunc _ _ | select _
      | insertBits _ _ _ | insertLane128 _ _ | parity8
      | boolNot | boolAnd | boolOr | boolXor =>
          cases hEx : extractGVals sargs with
          | none => trivial
          | some vs => have hEq := extractGVals_sound hm hEx; subst hEq; rfl

private theorem evalGPure_sound {ctx : GCtx} {ab : AllocaId → BitVec 64}
    (extCalls : Bool) (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0)
    (hCnts : ∀ j < 4, ctx.cnts j ≤ 272)
    (senv : List GVal) (op : ProofLib.V4.CorePureOp) (av : List VarId) (args : List Val)
    (hm : List.Forall₂ (GVal.Matches ctx) (av.map (gGetD4 senv)) args) :
    (evalGPure extCalls senv op av).Matches ctx
      (ProofLib.V4.evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 op args) := by
  have hFb := evalGPureFallback_sound hAb0 hAlign hCnts op _ args hm
  cases op with
  | const w v => rfl | constBool b => rfl | const128 v => rfl | ovf _ _ => trivial
  | allocaAddr aid off =>
      cases aid with | succ _ => exact hFb | zero => cases off with | negSucc _ => exact hFb | ofNat n =>
        dsimp only [evalGPure, GVal.Matches, evalCorePureOp, gBases]; rw [hAb0, show Int.ofNat n = (n : Int) from rfl, BitVec.ofInt_natCast]; rfl
  | _ => exact hFb

private def evalGIsaRaw (id : Nat) (sargs : List GVal) : Option (List GVal) :=
  match id, sargs with
  | 0x05ef, [.val (.v128 vn)] =>
      some [.val (.v128 (vn ^^^ 0x80000000000000008000000000000000#128))]
  | 0x1480, [.rhoVec half] => some [.rhoDup (if half then 2 else 0)]
  | 0x1480, [.val (.v128 vn)] =>
      let l := (vn.truncate 64).zeroExtend 128
      some [.val (.v128 (l ||| (l <<< 64)))]
  | 0x1580, [.rhoVec half] => some [.rhoDup (if half then 3 else 1)]
  | 0x1580, [.val (.v128 vn)] =>
      let h := ((vn >>> 64).truncate 64).zeroExtend 128
      some [.val (.v128 (h ||| (h <<< 64)))]
  | 0x0343, [x, y] =>
      if x == y && gValHasTy .v128 x then some [x]
      else if gRawIds.contains id then some [.any] else none
  | 0x083b, [.lane p1 k1, .lane p2 k2] =>
      if p1 == p2 then some [.laneZip false p1 k1 k2] else some [.any]
  | 0x083f, [.lane p1 k1, .lane p2 k2] =>
      if p1 == p2 then some [.laneZip true p1 k1 k2] else some [.any]
  | 0x08b8, [.lane p k] => some [.laneHiZext p k]
  | 0x1587, [.lane p k] => some [.lane64 true p k]
  | 0x0107, [.lane p k] => some [.lane64 false p k]
  | 0x0107, [.laneHiZext p k] => some [.lane64 true p k]
  | 0x0107, [.laneZip hi p k1 _] => some [.lane64 hi p k1]
  | 0x0111, [.lane p k] => some [.lane64 false p k]
  | 0x0111, [.laneHiZext p k] => some [.lane64 true p k]
  | 0x0111, [.laneZip hi p k1 _] => some [.lane64 hi p k1]
  | _, _ =>
      match extractGVals sargs with
      | some vs =>
          if gSimdEvalIds.contains id then
            match ProofLib.Arm64.V4.arm64RawSimdEval id vs with
            | some [out0] => some [.val out0]
            | _ => if gRawIds.contains id then some [.any] else none
          else if gRawIds.contains id then some [.any] else none
      | none =>
          if gRawIds.contains id then some [.any] else none

private theorem gVal_eq_of_beq {a b : GVal} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> dsimp [BEq.beq, instBEqGVal.beq, GVal.ctorIdx] at h <;> try cases h
  all_goals simp_all

private theorem lane64_pack2x64_0 (f : Fin 2 → BitVec 64) :
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64 f).truncate 64 = f 0 := by
  have h := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64_pack2x64 f ⟨0, by decide⟩
  rwa [← lane64_0_eq_truncate]

private theorem pure_lane64_eq_lane16 (v : BitVec 128) (idx : Fin 2) :
    AtomSep.Pure.lane64 v idx.val =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v idx := by
  fin_cases idx <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi;
     simp [AtomSep.Pure.lane64, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64,
       BitVec.getLsbD_ushiftRight, hi, Nat.add_comm])

private theorem pure_lane64_dualLane_0 (s0 s1 : CryptoGames.SHA3.KeccakState) (k : Nat) :
    AtomSep.Pure.lane64 (KeccakNeonDefs.dualLane s0 s1 k) 0 = s0.getD k 0#64 := by
  have h := pure_lane64_eq_lane16 (KeccakNeonDefs.dualLane s0 s1 k) ⟨0, by decide⟩
  rw [KeccakNeonDefs.lane64_dualLane] at h; simpa using h

private theorem pure_lane64_dualLane_1 (s0 s1 : CryptoGames.SHA3.KeccakState) (k : Nat) :
    AtomSep.Pure.lane64 (KeccakNeonDefs.dualLane s0 s1 k) 1 = s1.getD k 0#64 := by
  have h := pure_lane64_eq_lane16 (KeccakNeonDefs.dualLane s0 s1 k) ⟨1, by decide⟩
  rw [KeccakNeonDefs.lane64_dualLane] at h; simpa using h

private theorem evalGIsaRaw_sound {ctx : GCtx} {cfg : Arm64CallCfg}
    {id : Nat} {sargs : List GVal} {args : List Val} {res : List GVal}
    (hm : List.Forall₂ (GVal.Matches ctx) sargs args)
    (he : evalGIsaRaw id sargs = some res) :
    (∃ eff timing retTys, ProofLib.Arm64.V4.arm64RawTable id = some (eff, timing, retTys) ∧ retTys.length = res.length) ∧
    ∀ outs, ProofLib.Arm64.V4.arm64RawRel cfg id args outs → outs.length = res.length →
      List.Forall₂ (GVal.Matches ctx) res outs := by
  have hAny : ∀ (hIn : id ∈ gRawIds),
      (∃ eff timing retTys, ProofLib.Arm64.V4.arm64RawTable id = some (eff, timing, retTys) ∧ retTys.length = 1) ∧
      ∀ outs, ProofLib.Arm64.V4.arm64RawRel cfg id args outs → outs.length = 1 →
        List.Forall₂ (GVal.Matches ctx) [.any] outs := fun hIn => by
    rcases gRawIds_table_ok id hIn with ⟨eff, timing, ty, hTab⟩
    exact ⟨⟨eff, timing, [ty], hTab, rfl⟩, fun outs _ hLen => by rcases outs with _ | ⟨v, _ | _⟩ <;> simp at hLen; exact .cons trivial .nil⟩
  have hOne : ∀ (id0 : Nat) (g : GVal) (v : Val), id = id0 → id0 ∈ gRawIds → res = [g] →
      (∀ outs, ProofLib.Arm64.V4.arm64RawRel cfg id0 args outs → outs = [v]) → g.Matches ctx v →
      (∃ eff timing retTys, ProofLib.Arm64.V4.arm64RawTable id = some (eff, timing, retTys) ∧ retTys.length = res.length) ∧
      ∀ outs, ProofLib.Arm64.V4.arm64RawRel cfg id args outs → outs.length = res.length → List.Forall₂ (GVal.Matches ctx) res outs := by
    intro id0 g v hid hIn hres hRel hM; subst hid; subst hres
    rcases gRawIds_table_ok id hIn with ⟨eff, timing, ty, hTab⟩
    exact ⟨⟨eff, timing, [ty], hTab, rfl⟩, fun outs hr _ => by rw [hRel outs hr]; exact .cons hM .nil⟩
  have hFallback : (match extractGVals sargs with
      | some vs => if gSimdEvalIds.contains id then
            match ProofLib.Arm64.V4.arm64RawSimdEval id vs with
            | some [out0] => some [.val out0] | _ => if gRawIds.contains id then some [.any] else none
          else if gRawIds.contains id then some [.any] else none
      | none => if gRawIds.contains id then some [.any] else none) = some res →
      (∃ eff timing retTys, ProofLib.Arm64.V4.arm64RawTable id = some (eff, timing, retTys) ∧ retTys.length = res.length) ∧
      ∀ outs, ProofLib.Arm64.V4.arm64RawRel cfg id args outs → outs.length = res.length → List.Forall₂ (GVal.Matches ctx) res outs := by
    intro hf; cases hEx : extractGVals sargs with
    | none => simp only [hEx] at hf; split at hf <;> cases hf; exact hAny (List.contains_iff_mem.mp ‹_›)
    | some vs =>
        simp only [hEx] at hf; split at hf
        · rename_i hSimd; cases hEv : ProofLib.Arm64.V4.arm64RawSimdEval id vs with
          | none => simp only [hEv] at hf; split at hf <;> cases hf; exact hAny (List.contains_iff_mem.mp ‹_›)
          | some outs0 =>
              rcases outs0 with _ | ⟨out0, _ | _⟩
              · simp only [hEv] at hf; split at hf <;> cases hf; exact hAny (List.contains_iff_mem.mp ‹_›)
              · simp only [hEv, Option.some.injEq] at hf; subst hf; have hEqArgs := extractGVals_sound hm hEx; subst hEqArgs
                have ⟨hIsS, hDet, eff, timing, ty, hTab⟩ := gSimdEvalIds_ok id (List.contains_iff_mem.mp hSimd)
                refine ⟨⟨eff, timing, [ty], hTab, rfl⟩, fun outs hRel _ => ?_⟩
                have hEv' := (ProofLib.Arm64.V4.arm64RawRel_simd_iff_eval cfg hIsS hDet args outs).mp hRel
                rw [hEv] at hEv'; rw [(Option.some.inj hEv').symm]; exact .cons rfl .nil
              · simp only [hEv] at hf; split at hf <;> cases hf; exact hAny (List.contains_iff_mem.mp ‹_›)
        · split at hf <;> cases hf; exact hAny (List.contains_iff_mem.mp ‹_›)
  unfold evalGIsaRaw at he; split at he
  · rename_i vn; cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1; exact hOne 0x05ef _ _ rfl (by decide) rfl (rawRel_fneg2d cfg vn) rfl
  · rename_i half; cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1; exact hOne 0x1480 _ _ rfl (by decide) rfl (rawRel_dup2d cfg ⟨0, by decide⟩ _) (by dsimp [GVal.Matches]; congr 2; funext _; rw [lane64_word128_rho ctx.rho half ⟨0, by decide⟩]; simp)
  · rename_i vn; cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1; exact hOne 0x1480 _ _ rfl (by decide) rfl (rawRel_dup2d cfg ⟨0, by decide⟩ vn) (by dsimp [GVal.Matches]; rw [pack2x64_const_eq, lane64_0_eq_truncate])
  · rename_i half; cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1; exact hOne 0x1580 _ _ rfl (by decide) rfl (rawRel_dup2d cfg ⟨1, by decide⟩ _) (by dsimp [GVal.Matches]; congr 2; funext _; rw [lane64_word128_rho ctx.rho half ⟨1, by decide⟩]; cases half <;> rfl)
  · rename_i vn; cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1; exact hOne 0x1580 _ _ rfl (by decide) rfl (rawRel_dup2d cfg ⟨1, by decide⟩ vn) (by dsimp [GVal.Matches]; rw [pack2x64_const_eq]; simp [AtomSep.Pure.lane64])
  · rename_i x y; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at he
    · rename_i hc; cases he; simp only [Bool.and_eq_true] at hc; have hxy := gVal_eq_of_beq hc.1; subst hxy; have hty := gValHasTy_sound h1 hc.2
      rename_i v1 v2; cases v1 with | int _ _ | bool _ => cases hty | v128 bv1 =>
      have hveq : v2 = .v128 bv1 := by cases x <;> dsimp only [GVal.Matches] at h1 h2 <;> simp_all [gValHasTy]
      subst hveq; exact hOne 0x0343 _ _ rfl (by decide) rfl (rawRel_orr16b cfg bv1) h1
    · split at he <;> cases he; exact hAny (by decide)
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at he
    · rename_i hp; cases he; rw [beq_iff_eq] at hp; subst hp; dsimp only [GVal.Matches] at h1 h2; subst h1; subst h2; exact hOne 0x083b _ _ rfl (by decide) rfl (rawRel_zip_2d cfg false _ _) (by dsimp [GVal.Matches]; simp [pure_lane64_dualLane_0])
    · cases he; exact hAny (by decide)
  · rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; split at he
    · rename_i hp; cases he; rw [beq_iff_eq] at hp; subst hp; dsimp only [GVal.Matches] at h1 h2; subst h1; subst h2; exact hOne 0x083f _ _ rfl (by decide) rfl (rawRel_zip_2d cfg true _ _) (by dsimp [GVal.Matches]; simp [pure_lane64_dualLane_1])
    · cases he; exact hAny (by decide)
  · cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1; exact hOne 0x08b8 _ _ rfl (by decide) rfl (rawRel_dupScalar_d1 cfg _) (by dsimp [GVal.Matches]; simp [pure_lane64_dualLane_1])
  · cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1; exact hOne 0x1587 _ _ rfl (by decide) rfl (rawRel_umov64_1 cfg _) (by dsimp [GVal.Matches]; simp [pure_lane64_dualLane_1])
  · cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1; exact hOne 0x0107 _ _ rfl (by decide) rfl (rawRel_v128ToScalar_w64 cfg _) (by dsimp only [GVal.Matches]; rw [← lane64_0_eq_truncate]; simp [pure_lane64_dualLane_0])
  · cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1; exact hOne 0x0107 _ _ rfl (by decide) rfl (rawRel_v128ToScalar_w64 cfg _) (by dsimp only [GVal.Matches]; simp only [↓reduceIte]; congr 1; bv_omega)
  · cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1; exact hOne 0x0107 _ _ rfl (by decide) rfl (rawRel_v128ToScalar_w64 cfg _) (by dsimp only [GVal.Matches]; rw [lane64_pack2x64_0]; rfl)
  · cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1; exact hOne 0x0111 _ _ rfl (by decide) rfl (rawRel_fmovXFromD cfg _) (by dsimp only [GVal.Matches]; rw [← lane64_0_eq_truncate]; simp [pure_lane64_dualLane_0])
  · cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1; exact hOne 0x0111 _ _ rfl (by decide) rfl (rawRel_fmovXFromD cfg _) (by dsimp only [GVal.Matches]; simp only [↓reduceIte]; congr 1; bv_omega)
  · cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1; exact hOne 0x0111 _ _ rfl (by decide) rfl (rawRel_fmovXFromD cfg _) (by dsimp only [GVal.Matches]; rw [lane64_pack2x64_0]; rfl)
  · exact hFallback he

private def gCanReadWrite (iBase iOff iLen oOff oLen : Nat) : Bool :=
  match iBase with
  | 0 => Nat.ble (iOff + iLen) 34800 && Nat.ble (oOff + oLen) 34800 && disjointRange iOff iLen oOff oLen
  | 1 => Nat.ble (iOff + iLen) 3168 && Nat.ble (oOff + oLen) 34800
  | 2 => Nat.ble (iOff + iLen) 1568 && Nat.ble (oOff + oLen) 34800
  | _ => false

private def gCanKeccak (dOff o0 o1 outLen pBase pOff msgLen : Nat) : Bool :=
  Nat.ble (dOff + 32) 34800 && Nat.ble (o0 + outLen) 34800 && Nat.ble (o1 + outLen) 34800 &&
  disjointRange dOff 32 o0 outLen && disjointRange dOff 32 o1 outLen && disjointRange o0 outLen o1 outLen &&
  match pBase with
  | 0 => Nat.ble (pOff + msgLen) 34800 &&
         disjointRange pOff msgLen dOff 32 && disjointRange pOff msgLen o0 outLen && disjointRange pOff msgLen o1 outLen
  | 1 => Nat.ble (pOff + msgLen) 3168
  | 2 => Nat.ble (pOff + msgLen) 1568
  | _ => false

private def zetaIdx : ProofLib.Arm64.V4.IdxTree (BitVec 8) := idxTreeOfList Ntt1024Rodata.zetaAtom.bytes

private def zetaDecodeW16 (off : Nat) : Val :=
  let b0 := (zetaIdx.get? off).getD 0#8; let b1 := (zetaIdx.get? (Nat.add off 1)).getD 0#8
  .int .w16 (BitVec.ofNat 16 (Nat.add b0.toFin.val (Nat.shiftLeft b1.toFin.val 8)))

private theorem zetaDecodeW16_eq {off : Nat} (hFit : off + 2 ≤ 256) :
    zetaDecodeW16 off = Val.decodeLE .w16 ((Ntt1024Rodata.zetaAtom.bytes.drop off).take 2) := by
  have hLen : Ntt1024Rodata.zetaAtom.bytes.length = 256 := by decide +kernel
  dsimp only [zetaDecodeW16]; rw [zetaIdx, get?_idxTreeOfList, get?_idxTreeOfList, show Nat.add off 1 = off + 1 from rfl]
  rw [List.getElem?_eq_getElem (by omega : off < Ntt1024Rodata.zetaAtom.bytes.length),
      List.getElem?_eq_getElem (by omega : off + 1 < Ntt1024Rodata.zetaAtom.bytes.length)]
  dsimp only [Option.getD_some]
  rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  dsimp only [Val.decodeLE, AsmCore.word16OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  congr 1; generalize Ntt1024Rodata.zetaAtom.bytes[off]'(by omega) = b0; generalize Ntt1024Rodata.zetaAtom.bytes[off + 1]'(by omega) = b1
  apply BitVec.eq_of_toNat_eq; have h0 := b0.isLt; have h1 := b1.isLt
  rw [BitVec.toNat_ofNat, BitVec.toNat_append_eq_mul_add]; change (b0.toNat + (b1.toNat <<< 8)) % 2 ^ 16 = _; rw [Nat.shiftLeft_eq]; omega

private inductive GOpOut
  | none
  | keep (slots : GSlots)
  | push1 (gv : GVal) (slots : GSlots)
  | pushMany (gvs : List GVal) (slots : GSlots)

private def gOpOutToOpt (senv : List GVal) : GOpOut → Option (List GVal × GSlots)
  | .none => none
  | .keep slots' => some (senv, slots')
  | .push1 gv slots' => some (gv :: senv, slots')
  | .pushMany gvs slots' => some (gvs.reverse ++ senv, slots')

private def gStepLoad (extCalls : Bool) (senv : List GVal) (w : MemW) (addrVar : VarId) (slots : GSlots) : Option GVal :=
  match gGetD4 senv addrVar with
  | .ptr 0 off =>
      match Nat.ble (Nat.add off w.bytes) 34800 with
      | true => match extCalls with
          | true => match w with | .w64 => some (gSlotsLookupExact slots off .w64) | _ => some .any
          | false => some (gSlotsLookup slots off w)
      | false => none
  | .ptr 1 off =>
      match Nat.ble (Nat.add off w.bytes) 3168 with
      | true => match extCalls with
          | true => some .any
          | false =>
              if memWBeq w .w128 && Nat.beq off 3072 then some (.rhoVec false)
              else if memWBeq w .w128 && Nat.beq off 3088 then some (.rhoVec true)
              else some .any
      | false => none
  | .ptr 2 off =>
      if extCalls && Nat.ble (Nat.add off w.bytes) 1568 then some .any else none
  | .ro s off =>
      if extCalls then
        if Nat.beq s 6 then
          if Nat.ble (Nat.add off w.bytes) 256 then
            let v := match w with
              | .w16 => zetaDecodeW16 off
              | _ => Val.decodeLE w ((Ntt1024Rodata.zetaAtom.bytes.drop off).take w.bytes)
            some (.val v)
          else none
        else match kyberDecRoLen s with
          | some n => if Nat.ble (Nat.add off w.bytes) n then some .any else none
          | none => none
      else match kyberDecRoExactBytes s with
        | some bs => if Nat.ble (Nat.add off w.bytes) bs.length then some (.val (Val.decodeLE w ((bs.drop off).take w.bytes))) else none
        | none => none
  | _ => none

private def gStepStore (extCalls : Bool) (senv : List GVal) (w : MemW) (addrVar valVar : VarId) (slots : GSlots) : Option GSlots :=
  match gGetD4 senv addrVar with
  | .ptr 0 off =>
      match Nat.ble (Nat.add off w.bytes) 34800 with
      | true => match extCalls with
          | true => match w with
              | .w64 => let gv := gGetD4 senv valVar; some (gSlotsWrite slots off .w64 (if gValTyOk .w64 gv then gv else .any))
              | _ => some (gSlotsWrite slots off w .any)
          | false => let gv := gGetD4 senv valVar; some (gSlotsWrite slots off w (if gValTyOk w gv then gv else .any))
      | false => none
  | _ => none

private def gStepCall (extCalls : Bool) (getV : VarId → GVal) (sym cc : Nat) (argVars : List VarId) (slots : GSlots) : GOpOut :=
  if Nat.beq sym 0 && Nat.beq cc 1 then
    match argVars with
    | [dstVar, cVar, lenVar] =>
        match getV dstVar, getV cVar, getV lenVar with
        | .ptr 0 off, .val (.int .w64 _), .val (.int .w64 lenBv) =>
            if Nat.ble (off + lenBv.toNat) 34800 then
              .push1 (.ptr 0 off) (gSlotsInvalidate slots off lenBv.toNat)
            else .none
        | _, _, _ => .none
    | _ => .none
  else if Nat.beq sym 2 && Nat.beq cc 1 then
    match argVars with
    | [dstVar, srcVar, lenVar] =>
        match getV dstVar, getV srcVar, getV lenVar with
        | .ptr 0 dOff, .ptr sBase sOff, .val (.int .w64 lenBv) =>
            if (extCalls || Nat.beq sBase 0) && gCanReadWrite sBase sOff lenBv.toNat dOff lenBv.toNat then
              .push1 (.ptr 0 dOff) (gSlotsInvalidate slots dOff lenBv.toNat)
            else .none
        | _, _, _ => .none
    | _ => .none
  else if !extCalls then .none
  else if Nat.beq sym 5 && Nat.beq cc 2 then
    match argVars with
    | [inVar, lenVar, outVar] =>
        match getV inVar, getV lenVar, getV outVar with
        | .ptr iBase iOff, .val (.int .w64 inLen), .ptr 0 oOff =>
            if Nat.ble 22 inLen.toNat && gCanReadWrite iBase iOff 22 oOff 32 then
              .keep (gSlotsInvalidate slots oOff 32)
            else .none
        | _, _, _ => .none
    | _ => .none
  else if Nat.beq sym 7 && Nat.beq cc 2 then
    match argVars with
    | [inVar, lenVar, outVar] =>
        match getV inVar, getV lenVar, getV outVar with
        | .ptr iBase iOff, .val (.int .w64 inLen), .ptr 0 oOff =>
            if Nat.ble 10 inLen.toNat && gCanReadWrite iBase iOff 10 oOff 32 then
              .keep (gSlotsInvalidate slots oOff 32)
            else .none
        | _, _, _ => .none
    | _ => .none
  else if Nat.beq sym 15 && Nat.beq cc 1 then
    match argVars with
    | [descVar, out0Var, out1Var] =>
        match getV descVar, getV out0Var, getV out1Var with
        | .ptr 0 dOff, .ptr 0 o0, .ptr 0 o1 =>
            match gSlotsLookupExact slots dOff .w64, gSlotsLookupExact slots (dOff + 8) .w64,
                  gSlotsLookupExact slots (dOff + 16) .w64, gSlotsLookupExact slots (dOff + 24) .w64 with
            | .ptr pBase pOff, .val (.int .w64 msgLen), .ptr pBase2 pOff2, .val (.int .w64 msgLen2) =>
                if Nat.beq pBase pBase2 && Nat.beq pOff pOff2 && msgLen == msgLen2 && Nat.blt msgLen.toNat 72 &&
                    gCanKeccak dOff o0 o1 64 pBase pOff msgLen.toNat then
                  .push1 .any (gSlotsInvalidate (gSlotsInvalidate slots o0 64) o1 64)
                else .none
            | _, _, _, _ => .none
        | _, _, _ => .none
    | _ => .none
  else if Nat.beq sym 16 && Nat.beq cc 3 then
    match argVars with
    | [descVar, out0Var, out0LenVar, out1Var, out1LenVar] =>
        match getV descVar, getV out0Var, getV out0LenVar, getV out1Var, getV out1LenVar with
        | .ptr 0 dOff, .ptr 0 o0, .val (.int .w64 ol0), .ptr 0 o1, .val (.int .w64 ol1) =>
            if ol0 == ol1 && (Nat.beq ol0.toNat 32 || Nat.beq ol0.toNat 128) then
              let outLen := ol0.toNat
              match gSlotsLookupExact slots dOff .w64, gSlotsLookupExact slots (dOff + 8) .w64,
                    gSlotsLookupExact slots (dOff + 16) .w64, gSlotsLookupExact slots (dOff + 24) .w64 with
              | .ptr pBase pOff, .val (.int .w64 msgLen), .ptr pBase2 pOff2, .val (.int .w64 msgLen2) =>
                  if Nat.beq pBase pBase2 && Nat.beq pOff pOff2 && msgLen == msgLen2 && Nat.blt msgLen.toNat (2 ^ 32) &&
                      gCanKeccak dOff o0 o1 outLen pBase pOff msgLen.toNat then
                    .push1 .any (gSlotsInvalidate (gSlotsInvalidate slots o0 outLen) o1 outLen)
                  else .none
              | _, _, _, _ => .none
            else .none
        | _, _, _, _, _ => .none
    | _ => .none
  else .none

private def gStepOpCore (extCalls : Bool) (senv : List GVal) (op : ProofLib.V4.Op) (slots : GSlots) : GOpOut :=
  match op with
  | .pure pop argVars => .push1 (evalGPure extCalls senv pop argVars) slots
  | .undef _ => if extCalls then .push1 .any slots else .none
  | .isaRaw id argVars =>
      if extCalls then
        if gRawIds.any (Nat.beq id) then .push1 .any slots else .none
      else match evalGIsaRaw id (argVars.map (gGetD4 senv)) with
        | some outs => .pushMany outs slots | none => .none
  | .load w addrVar => match gStepLoad extCalls senv w addrVar slots with | some gv => .push1 gv slots | none => .none
  | .store w addrVar valVar => match gStepStore extCalls senv w addrVar valVar slots with | some sl => .keep sl | none => .none
  | .call sym cc argVars => gStepCall extCalls (fun v => senv.getD v .any) sym cc argVars slots
  | _ => .none

private def gStepOp (extCalls : Bool) (op : ProofLib.V4.Op) (st : List GVal × GSlots) : Option (List GVal × GSlots) :=
  gOpOutToOpt st.1 (gStepOpCore extCalls st.1 op st.2)

private def buildNatSetTrie : List Nat → MlKemV5SymEngine.NatTrie Unit → MlKemV5SymEngine.NatTrie Unit
  | [], t => t
  | x :: xs, t => MlKemV5RejKeccak.forceTrie (t.set x (some ())) fun t' => buildNatSetTrie xs t'

private theorem buildNatSetTrie_get? : ∀ (xs : List Nat) (t : MlKemV5SymEngine.NatTrie Unit) (id : Nat),
    (buildNatSetTrie xs t).get? id = some () → xs.any (Nat.beq id) = true ∨ t.get? id = some ()
  | [], _, _, h => Or.inr h
  | x :: xs, t, id, h => by
      dsimp only [buildNatSetTrie] at h
      rw [forceTrie_eq] at h
      rcases buildNatSetTrie_get? xs (t.set x (some ())) id h with hIn | hSet
      · exact Or.inl (by simp [List.any_cons, hIn])
      · rw [MlKemV5SymEngine.NatTrie.get?_set] at hSet
        by_cases hEq : id = x
        · subst hEq; exact Or.inl (by simp [List.any_cons])
        · simp only [hEq, ↓reduceIte] at hSet; exact Or.inr hSet

private def allPrefixRawIdsOk : Bool :=
  (mlkemV5KyberDec_l1.blocks.take 88).all fun blk =>
    blk.ops.all fun | .isaRaw id _ => gRawIds.any (Nat.beq id) | _ => true

private def allPrefixRawIdsOkFast : Bool :=
  MlKemV5RejKeccak.forceTrie (buildNatSetTrie gRawIds .empty) fun rt =>
    (mlkemV5KyberDec_l1.blocks.take 88).all fun blk =>
      blk.ops.all fun | .isaRaw id _ => (rt.get? id).isSome | _ => true

private theorem allPrefixRawIdsOkFast_ok : allPrefixRawIdsOkFast = true := by decide +kernel

private theorem allPrefixRawIdsOk_ok : allPrefixRawIdsOk = true := by
  have h := allPrefixRawIdsOkFast_ok; dsimp only [allPrefixRawIdsOkFast] at h; rw [forceTrie_eq] at h
  refine List.all_eq_true.mpr fun blk hBlk => List.all_eq_true.mpr fun op hOp => ?_
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h blk hBlk) op hOp
  cases op with
  | isaRaw id _ =>
      dsimp only at h1 ⊢
      cases hG : (buildNatSetTrie gRawIds .empty).get? id with
      | none => rw [hG] at h1; cases h1
      | some u =>
          cases u; rcases buildNatSetTrie_get? gRawIds .empty id hG with hA | hE
          · exact hA
          · cases hE
  | _ => rfl

private theorem prefixBlock_rawIds_ok {bid : BlockId} {blk : V4Block}
    (hLt : bid < 88) (hBlk : mlkemV5KyberDec_l1.blocks[bid]? = some blk) :
    blk.ops.all (fun | .isaRaw id _ => gRawIds.any (Nat.beq id) | _ => true) = true := by
  have ⟨hLen, hGet⟩ := List.getElem?_eq_some_iff.mp hBlk
  have hTakeLen : bid < (mlkemV5KyberDec_l1.blocks.take 88).length := by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hLt, hLen⟩
  have hIn : blk ∈ mlkemV5KyberDec_l1.blocks.take 88 := by
    rw [← hGet, ← List.getElem_take (h := hTakeLen)]; exact List.getElem_mem hTakeLen
  exact List.all_eq_true.mp allPrefixRawIdsOk_ok blk hIn

private def gStepTermCore (doneFlags : Option (Nat → Bool)) (getV : VarId → GVal) (tm : ProofLib.V4.Term) :
    Option (BlockId × List GVal) :=
  match tm with
  | .br tgt argVars => some (tgt, argVars.map getV)
  | .condBr condVar tBlk tArgs fBlk fArgs =>
      match getV condVar with
      | .val (.bool true) => some (tBlk, tArgs.map getV)
      | .val (.bool false) => some (fBlk, fArgs.map getV)
      | .cntGe256 j => match doneFlags with
        | some df => match Nat.blt j 4 with
          | true => some (if df j then (tBlk, tArgs.map getV) else (fBlk, fArgs.map getV))
          | false => none
        | none => none
      | .cntLt256 j => match doneFlags with
        | some df => match Nat.blt j 4 with
          | true => some (if !(df j) then (tBlk, tArgs.map getV) else (fBlk, fArgs.map getV))
          | false => none
        | none => none
      | _ => none
  | _ => none

private def gStepTerm (doneFlags : Option (Nat → Bool)) (tm : ProofLib.V4.Term) (senv : List GVal) :
    Option (BlockId × List GVal) :=
  gStepTermCore doneFlags (fun v => senv.getD v .any) tm

private def gStopHit (stopBlk : Option BlockId) (bid : BlockId) : Bool :=
  match stopBlk with | none => false | some s => Nat.beq bid s

private def kyberDecBlocksTree : ProofLib.Arm64.V4.IdxTree V4Block :=
  idxTreeOfList mlkemV5KyberDec_l1.blocks

private theorem gEnvGet_matches {ctx : GCtx} {senv : List GVal} {env : List Val}
    (hm : List.Forall₂ (GVal.Matches ctx) senv env) (v : VarId) :
    (senv.getD v .any).Matches ctx (ProofLib.V4.envGet env v) := by
  induction hm generalizing v with
  | nil => simp [ProofLib.V4.envGet, List.getD]; trivial
  | cons h1 _ ih =>
      cases v with
      | zero => simpa [ProofLib.V4.envGet, List.getD] using h1
      | succ v' => simpa [ProofLib.V4.envGet, List.getD] using ih v'

private theorem gEnvGetList_matches {ctx : GCtx} {senv : List GVal} {env : List Val}
    (hm : List.Forall₂ (GVal.Matches ctx) senv env) (vs : List VarId) :
    List.Forall₂ (GVal.Matches ctx) (vs.map fun v => senv.getD v .any) (ProofLib.V4.envGetList env vs) := by
  induction vs with
  | nil => exact List.Forall₂.nil
  | cons v vs ih => exact List.Forall₂.cons (gEnvGet_matches hm v) ih

private theorem gStepCallDeser_sound {ctx : GCtx} {ab : AllocaId → BitVec 64}
    {dqSk dqCt : Dfrac} {skBs ctBs : List (BitVec 8)}
    (_hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168) (hCtLen : ctBs.length = 1568)
    (sym minIn : Nat) (hSym : (sym = 5 ∧ minIn = 22) ∨ (sym = 7 ∧ minIn = 10))
    {inVar lenVar outVar : VarId} {rest : List ProofLib.V4.Op} {k : List Val → SepProp} {F : SepProp}
    {senv : List GVal} {slots : GSlots} {env : List Val} {stack : List (BitVec 8)}
    {iBase iOff oOff : Nat} {inLen : BitVec 64}
    (hI : senv.getD inVar .any = .ptr iBase iOff) (hL : senv.getD lenVar .any = .val (.int .w64 inLen))
    (hO : senv.getD outVar .any = .ptr 0 oOff) (hMin : minIn ≤ inLen.toNat)
    (hRW : gCanReadWrite iBase iOff minIn oOff 32 = true) (hLen : stack.length = 34800)
    (hEnv : List.Forall₂ (GVal.Matches ctx) senv env) (hSl : GSlotsMatches ctx stack slots)
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 34800 →
      GSlotsMatches ctx stack' (gSlotsInvalidate slots oOff 32) →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢
        wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) rest env k) :
    (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) (.call sym 2 [inVar, lenVar, outVar] :: rest) env k := by
  have hArgs : ProofLib.V4.envGetList env [inVar, lenVar, outVar] =
      [.int .w64 (gBases ctx iBase + BitVec.ofNat 64 iOff), .int .w64 inLen, .int .w64 (ctx.ab0 + BitVec.ofNat 64 oOff)] := by
    have h1 := gEnvGet_matches hEnv inVar; rw [hI] at h1; have h2 := gEnvGet_matches hEnv lenVar; rw [hL] at h2
    have h3 := gEnvGet_matches hEnv outVar; rw [hO] at h3; dsimp only [GVal.Matches] at h1 h2; dsimp only [GVal.Matches, gBases] at h3
    simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h1, h2, h3]
  have hStepDeser : ∀ (dqI : Dfrac) (inBs : List (BitVec 8)) (R : SepProp),
      oOff + 32 ≤ 34800 → inBs.length = minIn →
      (ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs) =
        (ptsTo (gBases ctx iBase + BitVec.ofNat 64 iOff) dqI inBs ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 oOff) .full ((stack.drop oOff).take 32) ∗ R) →
      (∀ newOut : List (BitVec 8), newOut.length = 32 →
        (ptsTo (gBases ctx iBase + BitVec.ofNat 64 iOff) dqI inBs ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 oOff) .full newOut ∗ R) =
        (ptsTo ctx.ab0 .full (ProofLib.Core.V5.updateBytes stack oOff newOut) ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs)) →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢
        wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) (.call sym 2 [inVar, lenVar, outVar] :: rest) env k := by
    intro dqI inBs R hOFit hInL hSp hRej
    have hPost : ((Kyber1024LoadedCtx ctx.pl ∗ R ∗ F) ∗ ptsTo (gBases ctx iBase + BitVec.ofNat 64 iOff) dqI inBs ∗
          ∃ₛ outBs, ⌜outBs.length = 32⌝ ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 oOff) .full outBs) ⊢
        wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) rest env k := by
      refine Entails.trans (by sep_cancel : _ ⊢ ((∃ₛ outBs, ⌜outBs.length = 32⌝ ∗ ptsTo _ .full outBs) ∗ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo _ dqI inBs ∗ R ∗ F))) ?_
      refine sepExists_elim_l fun newOut => Entails.trans (by sep_cancel : _ ⊢ (⌜newOut.length = 32⌝ ∗ (ptsTo _ .full newOut ∗ Kyber1024LoadedCtx ctx.pl ∗ ptsTo _ dqI inBs ∗ R ∗ F))) (pure_sep_elim_l fun hn => ?_)
      have hR := hRej newOut hn
      have hUpdLen : (ProofLib.Core.V5.updateBytes stack oOff newOut).length = 34800 := by
        rw [updateBytes_length (by omega), hLen]
      have hUpdSl : GSlotsMatches ctx (ProofLib.Core.V5.updateBytes stack oOff newOut) (gSlotsInvalidate slots oOff 32) := by
        simpa [hn] using gSlotsInvalidate_updateBytes_sound (off := oOff) (val := newOut) hLen (by omega) hSl
      exact Entails.trans (Entails.of_eq (by
        calc (ptsTo (ctx.ab0 + BitVec.ofNat 64 oOff) .full newOut ∗ Kyber1024LoadedCtx ctx.pl ∗ ptsTo (gBases ctx iBase + BitVec.ofNat 64 iOff) dqI inBs ∗ R ∗ F)
            = (Kyber1024LoadedCtx ctx.pl ∗ (ptsTo (gBases ctx iBase + BitVec.ofNat 64 iOff) dqI inBs ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 oOff) .full newOut ∗ R) ∗ F) := by sep_ac_rfl
          _ = (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full (ProofLib.Core.V5.updateBytes stack oOff newOut) ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) := by rw [hR]; sep_ac_rfl))
        (hCont (ProofLib.Core.V5.updateBytes stack oOff newOut) hUpdLen hUpdSl)
    have hSpF : (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) =
        (Kyber1024LoadedCtx ctx.pl ∗ (ptsTo (gBases ctx iBase + BitVec.ofNat 64 iOff) dqI inBs ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 oOff) .full ((stack.drop oOff).take 32) ∗ R) ∗ F) := by
      rw [← hSp]; sep_ac_rfl
    have hOld32 : ((stack.drop oOff).take 32).length = 32 := by simp; omega
    rcases hSym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine wpOps_cons_call_arm64 (F := Kyber1024LoadedCtx ctx.pl ∗ R ∗ F) (msDeserV4Spec 22 2 dqI inBs ((stack.drop oOff).take 32))
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dqI, inBs, _, rfl⟩)))
        (by rw [hArgs]; dsimp only [msDeserV4Spec]; rw [hSpF]; exact Entails.trans (pure_sepConj_intro_left (And.intro hMin (And.intro hInL hOld32)) (Entails.refl _)) (by sep_cancel))
        (fun rets => by rw [hArgs]; dsimp only [msDeserV4Spec]; cases rets with | nil => exact hPost | cons _ _ => exact sep_false_r)
    · refine wpOps_cons_call_arm64 (F := Kyber1024LoadedCtx ctx.pl ∗ R ∗ F) (msDeserV4Spec 10 2 dqI inBs ((stack.drop oOff).take 32))
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dqI, inBs, _, rfl⟩))))
        (by rw [hArgs]; dsimp only [msDeserV4Spec]; rw [hSpF]; exact Entails.trans (pure_sepConj_intro_left (And.intro hMin (And.intro hInL hOld32)) (Entails.refl _)) (by sep_cancel))
        (fun rets => by rw [hArgs]; dsimp only [msDeserV4Spec]; cases rets with | nil => exact hPost | cons _ _ => exact sep_false_r)
  have hExt : ∀ (dqI : Dfrac) (buf : List (BitVec 8)) (R1 R2 : SepProp),
      iOff + minIn ≤ buf.length → buf.length ≤ 2 ^ 64 → oOff + 32 ≤ 34800 →
      (ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs) = (ptsTo (gBases ctx iBase) dqI buf ∗ R2) →
      (ptsTo (gBases ctx iBase) dqI buf = (ptsTo (gBases ctx iBase + BitVec.ofNat 64 iOff) dqI ((buf.drop iOff).take minIn) ∗ R1)) →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢
        wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) (.call sym 2 [inVar, lenVar, outVar] :: rest) env k := by
    intro dqI buf R1 R2 hI1 hBL hO0 hSplit hB1
    have hSp0 := ptsTo_split_slice (base := ctx.ab0) (dq := .full) (bs := stack) (off := oOff) (len := 32) (by omega) (by omega)
    exact hStepDeser dqI ((buf.drop iOff).take minIn)
      (ptsTo ctx.ab0 .full (stack.take oOff) ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 (oOff + 32)) .full (stack.drop (oOff + 32)) ∗ R1 ∗ R2)
      hO0 (by simp; omega) (by rw [hSp0, hSplit, hB1]; sep_ac_rfl)
      (fun newOut hn => by rw [← ptsTo_merge_slice (base := ctx.ab0) (dq := .full) (bs := stack) (patch := newOut) (off := oOff) (len := 32) (by omega) (by omega) hn, hSplit, hB1]; sep_ac_rfl)
  match iBase, hRW with
  | 0, hRW =>
      simp only [gCanReadWrite, Bool.and_eq_true, Nat.ble_eq, disjointRange_iff] at hRW; rcases hRW with ⟨⟨hI0, hO0⟩, hD⟩
      have ⟨R0, hSp, hUpd⟩ := ptsTo_split_two_disjoint (base := ctx.ab0) (dq := .full) (bs := stack) (o1 := oOff) (l1 := 32) (o2 := iOff) (l2 := minIn) (by omega) (by omega) (by omega) (by omega)
      exact hStepDeser .full ((stack.drop iOff).take minIn) (R0 ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs)
        hO0 (by simp; omega) (by change _ = (ptsTo (ctx.ab0 + BitVec.ofNat 64 iOff) _ _ ∗ _); rw [hSp]; sep_ac_rfl)
        (fun newOut hn => by change (ptsTo (ctx.ab0 + BitVec.ofNat 64 iOff) _ _ ∗ _) = _; rw [← hUpd newOut hn]; sep_ac_rfl)
  | 1, hRW =>
      simp only [gCanReadWrite, Bool.and_eq_true, Nat.ble_eq] at hRW
      have ⟨R1, hSp1⟩ := ptsTo_borrow_one (base := ctx.skPtr) (dq := dqSk) (bs := skBs) (o := iOff) (l := minIn) (by omega) (by omega)
      exact hExt dqSk skBs R1 (ptsTo ctx.ctPtr dqCt ctBs) (by omega) (by omega) hRW.2 rfl hSp1
  | 2, hRW =>
      simp only [gCanReadWrite, Bool.and_eq_true, Nat.ble_eq] at hRW
      have ⟨R2, hSp2⟩ := ptsTo_borrow_one (base := ctx.ctPtr) (dq := dqCt) (bs := ctBs) (o := iOff) (l := minIn) (by omega) (by omega)
      exact hExt dqCt ctBs R2 (ptsTo ctx.skPtr dqSk skBs) (by omega) (by omega) hRW.2 (sepConj_comm _ _) hSp2

private theorem gStepCallKeccak_sound {ctx : GCtx} {ab : AllocaId → BitVec 64}
    {dqSk dqCt : Dfrac} {skBs ctBs : List (BitVec 8)}
    (hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : ctx.skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (hCtBound : ctx.ctPtr.toNat + 1568 ≤ 2 ^ 64) (hCtLen : ctBs.length = 1568)
    (is136 : Bool) (outLen : Nat) (argVars : List VarId)
    {rest : List ProofLib.V4.Op} {k : List Val → SepProp} {F : SepProp}
    {senv : List GVal} {slots : GSlots} {env : List Val} {stack : List (BitVec 8)}
    {dOff o0 o1 pBase pOff : Nat} {msgLen : BitVec 64}
    (hArgs : ProofLib.V4.envGetList env argVars =
      if is136 then [.int .w64 (ctx.ab0 + BitVec.ofNat 64 dOff), .int .w64 (ctx.ab0 + BitVec.ofNat 64 o0),
        .int .w64 (BitVec.ofNat 64 outLen), .int .w64 (ctx.ab0 + BitVec.ofNat 64 o1), .int .w64 (BitVec.ofNat 64 outLen)]
      else [.int .w64 (ctx.ab0 + BitVec.ofNat 64 dOff), .int .w64 (ctx.ab0 + BitVec.ofNat 64 o0), .int .w64 (ctx.ab0 + BitVec.ofNat 64 o1)])
    (hL0 : gSlotsLookupExact slots dOff .w64 = .ptr pBase pOff) (hL1 : gSlotsLookupExact slots (dOff + 8) .w64 = .val (.int .w64 msgLen))
    (hL2 : gSlotsLookupExact slots (dOff + 16) .w64 = .ptr pBase pOff) (hL3 : gSlotsLookupExact slots (dOff + 24) .w64 = .val (.int .w64 msgLen))
    (hMsg : if is136 then msgLen.toNat < 2 ^ 32 ∧ (outLen = 32 ∨ outLen = 128) else msgLen.toNat < 72 ∧ outLen = 64)
    (hK : gCanKeccak dOff o0 o1 outLen pBase pOff msgLen.toNat = true)
    (hLen : stack.length = 34800) (_hEnv : List.Forall₂ (GVal.Matches ctx) senv env) (hSl : GSlotsMatches ctx stack slots)
    (hCont : ∀ (r0 : Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
      GSlotsMatches ctx stack' (gSlotsInvalidate (gSlotsInvalidate slots o0 outLen) o1 outLen) →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢
        wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) rest (r0 :: env) k) :
    (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False)
        (.call (if is136 then 16 else 15) (if is136 then 3 else 1) argVars :: rest) env k := by
  simp only [gCanKeccak, Bool.and_eq_true, Nat.ble_eq, disjointRange_iff] at hK
  rcases hK with ⟨⟨⟨⟨⟨⟨hD, hO0⟩, hO1⟩, hDO0⟩, hDO1⟩, hO01⟩, hPK⟩
  have hP : (pBase = 0 ∧ pOff + msgLen.toNat ≤ 34800 ∧ (pOff + msgLen.toNat ≤ dOff ∨ dOff + 32 ≤ pOff) ∧
              (pOff + msgLen.toNat ≤ o0 ∨ o0 + outLen ≤ pOff) ∧ (pOff + msgLen.toNat ≤ o1 ∨ o1 + outLen ≤ pOff)) ∨
            (pBase = 1 ∧ pOff + msgLen.toNat ≤ 3168) ∨ (pBase = 2 ∧ pOff + msgLen.toNat ≤ 1568) := by
    match pBase, hPK with
    | 0, h => simp only [Bool.and_eq_true, Nat.ble_eq, disjointRange_iff] at h; exact Or.inl ⟨rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    | 1, h => exact Or.inr (Or.inl ⟨rfl, by simpa [Nat.ble_eq] using h⟩)
    | 2, h => exact Or.inr (Or.inr ⟨rfl, by simpa [Nat.ble_eq] using h⟩)
  have ⟨R, hSp, hRej⟩ := ptsTo_carve_keccak_stack (ab0 := ctx.ab0) (skPtr := ctx.skPtr) (ctPtr := ctx.ctPtr)
    (dqSk := dqSk) (dqCt := dqCt) hLen hSkLen hCtLen hD hO0 hO1 hDO0 hDO1 hO01 hP
  let pAddr := match pBase with | 0 => ctx.ab0 | 1 => ctx.skPtr | 2 => ctx.ctPtr | _ => 0#64
  let dqP := match pBase with | 0 => Dfrac.full | 1 => dqSk | 2 => dqCt | _ => Dfrac.full
  let pBs := match pBase with | 0 => stack | 1 => skBs | 2 => ctBs | _ => []
  have hpAddrEq : gBases ctx pBase = pAddr := by rcases hP with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have hMsgLenEq : ((pBs.drop pOff).take msgLen.toNat).length = msgLen.toNat := by
    rcases hP with ⟨rfl, hPF, _⟩ | ⟨rfl, hPF⟩ | ⟨rfl, hPF⟩ <;> (dsimp [pBs]; simp; omega)
  have hPBnd : (pAddr + BitVec.ofNat 64 pOff).toNat + ((pBs.drop pOff).take msgLen.toNat).length ≤ 2 ^ 64 := by
    rw [hMsgLenEq]; rcases hP with ⟨rfl, hPF, _⟩ | ⟨rfl, hPF⟩ | ⟨rfl, hPF⟩
    · exact MlKemV5SymEngine.bv64_add_toNat_le hAbBound hPF
    · exact MlKemV5SymEngine.bv64_add_toNat_le hSkBound hPF
    · exact MlKemV5SymEngine.bv64_add_toNat_le hCtBound hPF
  have hDescEq : (stack.drop dOff).take 32 =
      keccakSlicePairBytes (pAddr + BitVec.ofNat 64 pOff) ((pBs.drop pOff).take msgLen.toNat).length
        (pAddr + BitVec.ofNat 64 pOff) ((pBs.drop pOff).take msgLen.toNat).length := by
    rw [hMsgLenEq]
    have hm0 := gSlotsLookupExact_sound (off := dOff) (w := .w64) hSl; rw [hL0] at hm0
    have hm1 := gSlotsLookupExact_sound (off := dOff + 8) (w := .w64) hSl; rw [hL1] at hm1
    have hm2 := gSlotsLookupExact_sound (off := dOff + 16) (w := .w64) hSl; rw [hL2] at hm2
    have hm3 := gSlotsLookupExact_sound (off := dOff + 24) (w := .w64) hSl; rw [hL3] at hm3
    dsimp only [GVal.Matches] at hm0 hm1 hm2 hm3; rw [hpAddrEq] at hm0 hm2
    exact slice32_eq_keccakSlicePairBytes (by omega) hm0 (by simpa using hm1) hm2 (by simpa using hm3)
  have hPost : ∀ (rv : BitVec 64),
      ((Kyber1024LoadedCtx ctx.pl ∗ R ∗ F) ∗
        ptsTo (ctx.ab0 + BitVec.ofNat 64 dOff) .full (keccakSlicePairBytes (pAddr + BitVec.ofNat 64 pOff) ((pBs.drop pOff).take msgLen.toNat).length (pAddr + BitVec.ofNat 64 pOff) ((pBs.drop pOff).take msgLen.toNat).length) ∗
        ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen.toNat) ∗
        (∃ₛ o0', ⌜o0'.length = outLen⌝ ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 o0) .full o0') ∗
        (∃ₛ o1', ⌜o1'.length = outLen⌝ ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 o1) .full o1')) ⊢
      wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) rest (.int .w64 rv :: env) k := by
    intro rv
    refine Entails.trans (Entails.of_eq (by sep_ac_rfl : _ = ((∃ₛ o0', ⌜o0'.length = outLen⌝ ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 o0) .full o0') ∗ ((∃ₛ o1', ⌜o1'.length = outLen⌝ ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 o1) .full o1') ∗ (ptsTo (ctx.ab0 + BitVec.ofNat 64 dOff) .full (keccakSlicePairBytes (pAddr + BitVec.ofNat 64 pOff) ((pBs.drop pOff).take msgLen.toNat).length (pAddr + BitVec.ofNat 64 pOff) ((pBs.drop pOff).take msgLen.toNat).length) ∗ ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen.toNat) ∗ R ∗ Kyber1024LoadedCtx ctx.pl ∗ F))))) ?_
    refine sepExists_elim_l fun new0 => Entails.trans (Entails.of_eq (sepConj_assoc ..)) (pure_sep_elim_l fun hn0 => ?_)
    refine Entails.trans (Entails.of_eq (by sep_ac_rfl : _ = ((∃ₛ o1', ⌜o1'.length = outLen⌝ ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 o1) .full o1') ∗ (ptsTo (ctx.ab0 + BitVec.ofNat 64 o0) .full new0 ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 dOff) .full (keccakSlicePairBytes (pAddr + BitVec.ofNat 64 pOff) ((pBs.drop pOff).take msgLen.toNat).length (pAddr + BitVec.ofNat 64 pOff) ((pBs.drop pOff).take msgLen.toNat).length) ∗ ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen.toNat) ∗ R ∗ Kyber1024LoadedCtx ctx.pl ∗ F)))) ?_
    refine sepExists_elim_l fun new1 => Entails.trans (Entails.of_eq (sepConj_assoc ..)) (pure_sep_elim_l fun hn1 => ?_)
    rw [← hDescEq]
    have hL1 : (ProofLib.Core.V5.updateBytes stack o0 new0).length = 34800 := by rw [updateBytes_length (by omega), hLen]
    have hL2 : (ProofLib.Core.V5.updateBytes (ProofLib.Core.V5.updateBytes stack o0 new0) o1 new1).length = 34800 := by rw [updateBytes_length (by omega), hL1]
    have hSl2 : GSlotsMatches ctx (ProofLib.Core.V5.updateBytes (ProofLib.Core.V5.updateBytes stack o0 new0) o1 new1) (gSlotsInvalidate (gSlotsInvalidate slots o0 outLen) o1 outLen) := by
      simpa [hn1] using gSlotsInvalidate_updateBytes_sound (off := o1) (val := new1) hL1 (by omega) (by simpa [hn0] using gSlotsInvalidate_updateBytes_sound (off := o0) (val := new0) hLen (by omega) hSl)
    have hRej' := hRej new0 new1 hn0 hn1
    exact Entails.trans (by
      calc _ = (Kyber1024LoadedCtx ctx.pl ∗ (ptsTo (ctx.ab0 + BitVec.ofNat 64 dOff) .full ((stack.drop dOff).take 32) ∗ ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen.toNat) ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 o0) .full new0 ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 o1) .full new1 ∗ R) ∗ F) := by sep_ac_rfl
        _ ⊢ _ := by rcases hP with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (simp only [pAddr, dqP, pBs] at hRej' ⊢; rw [hRej']; sep_cancel)) (hCont (.int .w64 rv) _ hL2 hSl2)
  have hSpF : (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) =
      (Kyber1024LoadedCtx ctx.pl ∗ (ptsTo (ctx.ab0 + BitVec.ofNat 64 dOff) .full ((stack.drop dOff).take 32) ∗ ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen.toNat) ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 o0) .full ((stack.drop o0).take outLen) ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 o1) .full ((stack.drop o1).take outLen) ∗ R) ∗ F) := by
    calc _ = (Kyber1024LoadedCtx ctx.pl ∗ (ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs) ∗ F) := by sep_ac_rfl
      _ = _ := by dsimp only [pAddr, dqP, pBs]; rw [hSp]; rcases hP with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have hOld0 : ((stack.drop o0).take outLen).length = outLen := by simp; omega
  have hOld1 : ((stack.drop o1).take outLen).length = outLen := by simp; omega
  cases is136 with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hArgs hMsg ⊢; rcases hMsg with ⟨hMLt, rfl⟩
      have hM72 : ((pBs.drop pOff).take msgLen.toNat).length < 72 := by omega
      refine wpOps_cons_call_arm64 (F := Kyber1024LoadedCtx ctx.pl ∗ R ∗ F) (msKeccak72V4Spec 1 .full dqP (pAddr + BitVec.ofNat 64 pOff) ((pBs.drop pOff).take msgLen.toNat) ((stack.drop o0).take 64) ((stack.drop o1).take 64)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, .full, dqP, _, _, _, _, rfl⟩)))))
        (by rw [hArgs]; dsimp only [msKeccak72V4Spec]; rw [hSpF, hDescEq]; exact Entails.trans (pure_sepConj_intro_left (And.intro hM72 (And.intro hPBnd (And.intro hOld0 hOld1))) (Entails.refl _)) (by sep_cancel))
        (fun rets => by
          rw [hArgs]; dsimp only [msKeccak72V4Spec]; rcases rets with _ | ⟨r0, _ | _⟩
          · exact sep_false_r
          · cases r0 with | int wr rv => (cases wr <;> first | exact sep_false_r | (simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]; exact hPost rv)) | _ => exact sep_false_r
          · cases r0 with | int wr _ => (cases wr <;> exact sep_false_r) | _ => exact sep_false_r)
  | true =>
      simp only [↓reduceIte] at hArgs hMsg ⊢; rcases hMsg with ⟨hMLt, hOL⟩
      have hM32 : ((pBs.drop pOff).take msgLen.toNat).length < 2 ^ 32 := by omega
      refine wpOps_cons_call_arm64 (F := Kyber1024LoadedCtx ctx.pl ∗ R ∗ F) (msKeccak136V4Spec 3 outLen .full dqP (pAddr + BitVec.ofNat 64 pOff) ((pBs.drop pOff).take msgLen.toNat) ((stack.drop o0).take outLen) ((stack.drop o1).take outLen)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, outLen, .full, dqP, _, _, _, _, rfl⟩)))))
        (by rw [hArgs]; dsimp only [msKeccak136V4Spec]; rw [hSpF, hDescEq]; exact Entails.trans (pure_sepConj_intro_left (And.intro hOL (And.intro (Eq.refl (BitVec.ofNat 64 outLen)) (And.intro (Eq.refl (BitVec.ofNat 64 outLen)) (And.intro hM32 (And.intro hPBnd (And.intro hOld0 hOld1)))))) (Entails.refl _)) (by sep_cancel))
        (fun rets => by
          rw [hArgs]; dsimp only [msKeccak136V4Spec]; rcases rets with _ | ⟨r0, _ | _⟩
          · exact sep_false_r
          · cases r0 with | int wr rv => (cases wr <;> first | exact sep_false_r | (simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]; exact hPost rv)) | _ => exact sep_false_r
          · cases r0 with | int wr _ => (cases wr <;> exact sep_false_r) | _ => exact sep_false_r)

private theorem gStepOp_sound {ctx : GCtx} {ab : AllocaId → BitVec 64}
    {dqSk dqCt : Dfrac} {skBs ctBs : List (BitVec 8)}
    (extCalls : Bool)
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0)
    (hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : ctx.skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (hCtBound : extCalls = true → ctx.ctPtr.toNat + 1568 ≤ 2 ^ 64)
    (hCtLen : extCalls = true → ctBs.length = 1568)
    (hRhoEq : extCalls = false → ctx.rho = (skBs.drop 3072).take 32)
    (hCnts : ∀ j < 4, ctx.cnts j ≤ 272)
    (op : ProofLib.V4.Op) (rest : List ProofLib.V4.Op) (k : List Val → SepProp) (F : SepProp)
    (senv senv' : List GVal) (slots slots' : GSlots)
    (hOp : gStepOp extCalls op (senv, slots) = some (senv', slots'))
    (hCont : ∀ (env' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
      List.Forall₂ (GVal.Matches ctx) senv' env' → GSlotsMatches ctx stack' slots' →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗
        (if extCalls then ptsTo ctx.ctPtr dqCt ctBs else emp) ∗ F) ⊢
        wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) rest env' k)
    (env : List Val) (stack : List (BitVec 8)) (hLen : stack.length = 34800)
    (hEnv : List.Forall₂ (GVal.Matches ctx) senv env) (hSl : GSlotsMatches ctx stack slots) :
    (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗
      (if extCalls then ptsTo ctx.ctPtr dqCt ctBs else emp) ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) (op :: rest) env k := by
  let ctRes : SepProp := if extCalls then ptsTo ctx.ctPtr dqCt ctBs else emp
  cases op with
  | pure pop argVars =>
      simp only [gStepOp, gStepOpCore, gOpOutToOpt, Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
      have hListM : List.Forall₂ (GVal.Matches ctx) (argVars.map (gGetD4 senv)) (ProofLib.V4.envGetList env argVars) := by
        rw [show gGetD4 senv = fun v => senv.getD v .any from funext (gGetD4_eq senv)]; exact gEnvGetList_matches hEnv argVars
      exact ProofLib.Arm64.V4.wpOps_cons_pure_erased (hCont _ stack hLen
        (.cons (evalGPure_sound extCalls hAb0 hAlign hCnts senv pop argVars _ hListM) hEnv) hSl)
  | undef ty =>
      simp only [gStepOp, gStepOpCore] at hOp; cases extCalls with | false => simp [gOpOutToOpt] at hOp | true =>
      simp only [↓reduceIte, gOpOutToOpt, Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
      dsimp only [wpOps, wpOp]
      exact sepForall_intro fun v => sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sep_elim_l fun _ => hCont (v :: env) stack hLen (.cons trivial hEnv) hSl))
  | isaRaw id argVars =>
      simp only [gStepOp, gStepOpCore] at hOp; cases extCalls with
      | true =>
          simp only [↓reduceIte] at hOp; split at hOp; swap; · cases hOp
          rename_i hMem; rcases List.any_eq_true.mp hMem with ⟨x, hx, heq⟩; rw [Nat.beq_eq] at heq; subst heq
          simp only [gOpOutToOpt, Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
          have ⟨eff, timing, ty, hTab⟩ := gRawIds_table_ok id hx
          refine ProofLib.Arm64.V4.wpOps_cons_isaRaw_erased hTab fun outs _ hTys => ?_
          rcases outs with _ | ⟨v0, _ | _⟩ <;> simp at hTys; exact hCont _ stack hLen (.cons trivial hEnv) hSl
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hOp
          rw [show argVars.map (gGetD4 senv) = argVars.map (fun v => senv.getD v .any) by rw [show gGetD4 senv = fun v => senv.getD v .any from funext (gGetD4_eq senv)]] at hOp
          cases hRaw : evalGIsaRaw id (argVars.map fun v => senv.getD v .any) with | none => rw [hRaw] at hOp; cases hOp | some outs =>
          rw [hRaw] at hOp; simp only [gOpOutToOpt, Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
          have ⟨⟨eff, timing, retTys, hTab, hLenR⟩, hMatch⟩ := evalGIsaRaw_sound (cfg := {}) (gEnvGetList_matches hEnv argVars) hRaw
          refine ProofLib.Arm64.V4.wpOps_cons_isaRaw_erased hTab fun vouts hRel hTys => ?_
          have hAppM : ∀ {a b c d}, List.Forall₂ (GVal.Matches ctx) a b → List.Forall₂ (GVal.Matches ctx) c d → List.Forall₂ (GVal.Matches ctx) (a ++ c) (b ++ d) := fun h1 h2 => by induction h1 with | nil => exact h2 | cons h _ ih => exact .cons h ih
          exact hCont _ stack hLen (hAppM (List.forall₂_reverse_iff.mpr (hMatch vouts hRel (by omega))) hEnv) hSl
  | load w addrVar =>
      have hLoadBuf : ∀ (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (off : Nat) (gv : GVal) (R : SepProp),
          (ProofLib.V4.envGet env addrVar).as64 = base + BitVec.ofNat 64 off → off + w.bytes ≤ bs.length → bs.length ≤ 2 ^ 64 →
          (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F) = (ptsTo base dq bs ∗ R) →
          senv' = gv :: senv → slots' = slots → gv.Matches ctx (Val.decodeLE w ((bs.drop off).take w.bytes)) →
          (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F) ⊢
            wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) (.load w addrVar :: rest) env k := by
        intro base dq bs off gv R hAddr hFit hBnd hSplit hSe hSlEq hValM; subst hSe; subst hSlEq
        have hSp := ptsTo_split_slice (base := base) (dq := dq) (bs := bs) (off := off) (len := w.bytes) hFit hBnd
        refine Entails.trans (Entails.of_eq (by rw [hSplit, hSp]; sep_ac_rfl : _ = (ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take w.bytes) ∗ (ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + w.bytes)) dq (bs.drop (off + w.bytes)) ∗ R))))
          (ProofLib.Arm64.V4.wpOps_cons_load_erased hAddr (by simp; omega) (Entails.trans (Entails.of_eq (by dsimp only [ctRes] at hSplit ⊢; rw [hSplit, hSp]; sep_ac_rfl)) (hCont _ stack hLen (.cons hValM hEnv) hSl)))
      cases hL : gStepLoad extCalls senv w addrVar slots with | none => simp only [gStepOp, gStepOpCore, hL, gOpOutToOpt] at hOp; cases hOp | some gv =>
        simp only [gStepOp, gStepOpCore, hL, gOpOutToOpt, Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
        cases hA : gGetD4 senv addrVar <;> simp only [gStepLoad, hA] at hL <;> try cases hL
        · rename_i b off; have hAM := gEnvGet_matches hEnv addrVar; rw [← gGetD4_eq, hA] at hAM
          have hAddr : (ProofLib.V4.envGet env addrVar).as64 = gBases ctx b + BitVec.ofNat 64 off := by dsimp only [GVal.Matches] at hAM; rw [hAM]
          rcases b with _ | _ | _ | _
          · simp only at hL; split at hL; swap; · cases hL
            rename_i hFit; rw [Nat.ble_eq] at hFit; have hFit : off + w.bytes ≤ 34800 := hFit
            cases extCalls with
            | false => cases hL; exact hLoadBuf ctx.ab0 .full stack off _ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F) hAddr (by omega) (by omega) (by sep_ac_rfl) rfl rfl (gSlotsLookup_sound hSl)
            | true => cases w with
                | w64 => cases hL; exact hLoadBuf ctx.ab0 .full stack off _ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F) hAddr (by omega) (by omega) (by sep_ac_rfl) rfl rfl (gSlotsLookupExact_sound hSl)
                | w8 | w16 | w32 | w128 => cases hL; exact hLoadBuf ctx.ab0 .full stack off _ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F) hAddr (by omega) (by omega) (by sep_ac_rfl) rfl rfl trivial
          · simp only at hL; split at hL; swap; · cases hL
            rename_i hFit; rw [Nat.ble_eq] at hFit; have hFit : off + w.bytes ≤ 3168 := hFit
            cases extCalls with
            | true => cases hL; exact hLoadBuf ctx.skPtr dqSk skBs off _ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ctRes ∗ F) hAddr (by omega) (by omega) (by sep_ac_rfl) rfl rfl trivial
            | false =>
                dsimp only at hL; split at hL
                · rename_i hc; cases hL; simp only [Bool.and_eq_true, memWBeq_eq_beq, Nat.beq_eq, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩
                  refine hLoadBuf ctx.skPtr dqSk skBs 3072 _ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ctRes ∗ F) hAddr (by omega) (by omega) (by sep_ac_rfl) rfl rfl ?_
                  dsimp only [GVal.Matches, Val.decodeLE, MemW.bytes]; simp only [Bool.false_eq_true, ↓reduceIte, List.drop_zero]; rw [hRhoEq rfl, List.take_take, Nat.min_eq_left (by decide)]
                · split at hL
                  · rename_i hc; cases hL; simp only [Bool.and_eq_true, memWBeq_eq_beq, Nat.beq_eq, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩
                    refine hLoadBuf ctx.skPtr dqSk skBs 3088 _ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ctRes ∗ F) hAddr (by omega) (by omega) (by sep_ac_rfl) rfl rfl ?_
                    dsimp only [GVal.Matches, Val.decodeLE, MemW.bytes]; simp only [↓reduceIte]; rw [hRhoEq rfl, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by decide)]
                  · cases hL; exact hLoadBuf ctx.skPtr dqSk skBs off _ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ctRes ∗ F) hAddr (by omega) (by omega) (by sep_ac_rfl) rfl rfl trivial
          · simp only at hL; split at hL; swap; · cases hL
            rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq] at hCond; rcases hCond with ⟨hExt, hFit⟩
            have hFit : off + w.bytes ≤ 1568 := hFit; cases hL; have hCtL := hCtLen hExt; subst hExt
            exact hLoadBuf ctx.ctPtr dqCt ctBs off .any (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ F) hAddr (by omega) (by omega) (by dsimp only [ctRes]; simp only [↓reduceIte]; sep_ac_rfl) rfl rfl trivial
          · cases hL
        · rename_i s off; have hAM := gEnvGet_matches hEnv addrVar; rw [← gGetD4_eq, hA] at hAM
          have hAddr : (ProofLib.V4.envGet env addrVar).as64 = kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 off := by dsimp only [GVal.Matches] at hAM; rw [hAM]
          have hStepRo : ∀ (bs : List (BitVec 8)) (gv' : GVal), kyberDecRoExactBytes s = some bs → off + w.bytes ≤ bs.length → gv = gv' →
              gv'.Matches ctx (Val.decodeLE w ((bs.drop off).take w.bytes)) →
              (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F) ⊢
                wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) (.load w addrVar :: rest) env k := by
            intro bs gv' hBs hFit hGvEq hValM; subst hGvEq
            have hDup : Kyber1024LoadedCtx ctx.pl ⊢ (ptsTo (kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 off) .discarded ((bs.drop off).take w.bytes) ∗ Kyber1024LoadedCtx ctx.pl) := by
              conv_lhs => rw [pers_dup (Kyber1024LoadedCtx ctx.pl)]
              exact sepConj_mono (kyberDecRoExact_ptsTo_slice ctx.pl s bs off w.bytes hBs hFit).2 (Entails.refl _)
            refine Entails.trans (sepConj_mono hDup (Entails.refl _)) (Entails.trans (Entails.of_eq (by sep_ac_rfl : _ = (ptsTo (kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 off) .discarded ((bs.drop off).take w.bytes) ∗ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F)))) (ProofLib.Arm64.V4.wpOps_cons_load_erased hAddr (by simp; omega) (Entails.trans (sepConj_mono (Entails.refl _) (sep_drop_all _)) (by rw [sepConj_emp]; dsimp only [ctRes]; exact hCont _ stack hLen (.cons hValM hEnv) hSl))))
          cases extCalls with
          | true =>
              simp only [↓reduceIte] at hL; by_cases hs6 : Nat.beq s 6 = true
              · simp only [hs6, ↓reduceIte] at hL; split at hL; swap; · cases hL
                rename_i hFit; rw [Nat.ble_eq] at hFit; have hFit : off + w.bytes ≤ 256 := hFit; cases hL
                have hsEq : s = 6 := Nat.beq_eq.mp hs6; subst hsEq; have ⟨bs6, hRo6, hZLen⟩ := kyberDecRoLen_eq 6 rfl; simp only [kyberDecRoExactBytes, Option.some.injEq] at hRo6; subst hRo6
                exact hStepRo Ntt1024Rodata.zetaAtom.bytes _ rfl (by omega) rfl (by cases w with | w16 => exact (zetaDecodeW16_eq hFit).symm | _ => rfl)
              · simp only [hs6, Bool.false_eq_true, ↓reduceIte] at hL; cases hRL : kyberDecRoLen s with | none => simp [hRL] at hL | some n =>
                simp only [hRL] at hL; split at hL; swap; · cases hL
                rename_i hFit; rw [Nat.ble_eq] at hFit; have hFit : off + w.bytes ≤ n := hFit; cases hL
                have ⟨bs, hRo, hBLen⟩ := kyberDecRoLen_eq s hRL; exact hStepRo bs .any hRo (by omega) rfl trivial
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hL; cases hRo : kyberDecRoExactBytes s with | none => simp [hRo] at hL | some bs =>
              simp only [hRo] at hL; split at hL; swap; · cases hL
              rename_i hFit; rw [Nat.ble_eq] at hFit; have hFit : off + w.bytes ≤ bs.length := hFit; cases hL; exact hStepRo bs _ hRo hFit rfl rfl
  | store w addrVar valVar =>
      cases hS : gStepStore extCalls senv w addrVar valVar slots with | none => simp only [gStepOp, gStepOpCore, hS, gOpOutToOpt] at hOp; cases hOp | some sl =>
        simp only [gStepOp, gStepOpCore, hS, gOpOutToOpt, Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
        cases hA : gGetD4 senv addrVar <;> simp only [gStepStore, hA] at hS <;> try cases hS
        rename_i b off; cases b with | succ _ => cases hS | zero =>
        simp only at hS; split at hS; swap; · cases hS
        rename_i hFit; rw [Nat.ble_eq] at hFit; have hFit : off + w.bytes ≤ 34800 := hFit
        have hAM := gEnvGet_matches hEnv addrVar; rw [← gGetD4_eq, hA] at hAM
        have hAddr : (ProofLib.V4.envGet env addrVar).as64 = ctx.ab0 + BitVec.ofNat 64 off := by dsimp only [GVal.Matches, gBases] at hAM; rw [hAM]; rfl
        have hSp := ptsTo_split_slice (base := ctx.ab0) (dq := .full) (bs := stack) (off := off) (len := w.bytes) (by omega) (by omega)
        refine Entails.trans (Entails.of_eq (by rw [hSp]; sep_ac_rfl : _ = (ptsTo (ctx.ab0 + BitVec.ofNat 64 off) .full ((stack.drop off).take w.bytes) ∗ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full (stack.take off) ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 (off + w.bytes)) .full (stack.drop (off + w.bytes)) ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F))))
          (ProofLib.Arm64.V4.wpOps_cons_store_full_erased hAddr (by simp; omega) ?_)
        set enc := Val.encodeLE w (ProofLib.V4.envGet env valVar); have hEncLen : enc.length = w.bytes := Val.encodeLE_length w _
        have hM := ptsTo_merge_slice (base := ctx.ab0) (dq := .full) (bs := stack) (patch := enc) (off := off) (len := w.bytes) (by omega) (by omega) hEncLen
        have hValM : (gGetD4 senv valVar).Matches ctx (ProofLib.V4.envGet env valVar) := by rw [gGetD4_eq]; exact gEnvGet_matches hEnv valVar
        have hSl1 : GSlotsMatches ctx (ProofLib.Core.V5.updateBytes stack off enc) sl := by
          cases extCalls with
          | false =>
              cases hS
              by_cases hTy : gValTyOk w (gGetD4 senv valVar) = true
              · simp only [hTy, ↓reduceIte]; exact gSlotsWrite_sound hLen hFit hSl hValM (gValTyOk_sound hValM hTy)
              · simp only [hTy, Bool.false_eq_true, ↓reduceIte]; exact gSlotsWrite_any_sound hLen hFit hSl
          | true =>
              cases w with
              | w64 =>
                  cases hS
                  by_cases hTy : gValTyOk .w64 (gGetD4 senv valVar) = true
                  · simp only [hTy, ↓reduceIte]; exact gSlotsWrite_sound hLen hFit hSl hValM (gValTyOk_sound hValM hTy)
                  · simp only [hTy, Bool.false_eq_true, ↓reduceIte]; exact gSlotsWrite_any_sound hLen hFit hSl
              | w8 | w16 | w32 | w128 => cases hS; exact gSlotsWrite_any_sound hLen hFit hSl
        exact Entails.trans (Entails.of_eq (by dsimp only [ctRes]; rw [← hM]; sep_ac_rfl)) (hCont env _ (by rw [updateBytes_length (by omega), hLen]) hEnv hSl1)
  | call sym cc argVars =>
      simp only [gStepOp, gStepOpCore, gStepCall] at hOp
      by_cases hC0 : (Nat.beq sym 0 && Nat.beq cc 1) = true
      · simp only [hC0, ↓reduceIte] at hOp; simp only [Bool.and_eq_true, Nat.beq_eq] at hC0; rcases hC0 with ⟨rfl, rfl⟩
        rcases argVars with _ | ⟨dstVar, _ | ⟨cVar, _ | ⟨lenVar, _ | _⟩⟩⟩ <;> try cases hOp
        dsimp only at hOp; split at hOp; swap; · cases hOp
        rename_i off cBv lenBv hD hC hL; split at hOp; swap; · cases hOp
        rename_i hFit; rw [Nat.ble_eq] at hFit; simp only [gOpOutToOpt, Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
        have hDM := gEnvGet_matches hEnv dstVar; rw [hD] at hDM; have hCM := gEnvGet_matches hEnv cVar; rw [hC] at hCM; have hLM := gEnvGet_matches hEnv lenVar; rw [hL] at hLM; dsimp only [GVal.Matches, gBases] at hDM hCM hLM
        have hArgs : ProofLib.V4.envGetList env [dstVar, cVar, lenVar] = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 off), .int .w64 cBv, .int .w64 (BitVec.ofNat 64 lenBv.toNat)] := by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hDM, hCM, hLM, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        refine Entails.trans (by sep_cancel : _ ⊢ (ptsTo ctx.ab0 .full stack ∗ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F))) (wpOps_call_memset_stack hArgs (Or.inl ⟨rfl, rfl, Or.inr ⟨_, rfl⟩⟩) (by omega) (by omega) (by omega) (Entails.trans (by sep_cancel) (hCont _ _ (by rw [updateBytes_length (by simp; omega), hLen]) (.cons rfl hEnv) (by simpa using gSlotsInvalidate_updateBytes_sound (off := off) (val := List.replicate lenBv.toNat (cBv.truncate 8)) hLen (by simp; omega) hSl))))
      · simp only [hC0, Bool.false_eq_true, ↓reduceIte] at hOp
        by_cases hC2 : (Nat.beq sym 2 && Nat.beq cc 1) = true
        · simp only [hC2, ↓reduceIte] at hOp; simp only [Bool.and_eq_true, Nat.beq_eq] at hC2; rcases hC2 with ⟨rfl, rfl⟩
          rcases argVars with _ | ⟨dstVar, _ | ⟨srcVar, _ | ⟨lenVar, _ | _⟩⟩⟩ <;> try cases hOp
          dsimp only at hOp; split at hOp; swap; · cases hOp
          rename_i dOff sBase sOff lenBv hD hS hL; split at hOp; swap; · cases hOp
          rename_i hCond; simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hCond; rcases hCond with ⟨hExtOr0, hRW⟩
          simp only [gOpOutToOpt, Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
          have hDM := gEnvGet_matches hEnv dstVar; rw [hD] at hDM; have hSM := gEnvGet_matches hEnv srcVar; rw [hS] at hSM; have hLM := gEnvGet_matches hEnv lenVar; rw [hL] at hLM; dsimp only [GVal.Matches, gBases] at hDM hSM hLM
          have hMemcpyBuf : ∀ (srcPtr : BitVec 64) (dqS : Dfrac) (buf : List (BitVec 8)) (R : SepProp), sOff + lenBv.toNat ≤ buf.length → dOff + lenBv.toNat ≤ 34800 → srcPtr.toNat + buf.length ≤ 2 ^ 64 →
              ProofLib.V4.envGetList env [dstVar, srcVar, lenVar] = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 dOff), .int .w64 (srcPtr + BitVec.ofNat 64 sOff), .int .w64 (BitVec.ofNat 64 lenBv.toNat)] →
              (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F) = (ptsTo ctx.ab0 .full stack ∗ ptsTo srcPtr dqS buf ∗ R) →
              (∀ s', (ptsTo ctx.ab0 .full s' ∗ ptsTo srcPtr dqS buf ∗ R) = (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full s' ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F)) →
              (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F) ⊢ wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) (.call 2 1 [dstVar, srcVar, lenVar] :: rest) env k := by
            intro srcPtr dqS buf R hS1 hD0 hSrcB hArgs hSplit hRej
            have hSp0 := ptsTo_split_slice (base := ctx.ab0) (dq := .full) (bs := stack) (off := dOff) (len := lenBv.toNat) (by omega) (by omega)
            have ⟨R1, hSp1⟩ := ptsTo_borrow_one (base := srcPtr) (dq := dqS) (bs := buf) (o := sOff) (l := lenBv.toNat) hS1 (by omega)
            set srcBs := (buf.drop sOff).take lenBv.toNat; have hSrcL : srcBs.length = lenBv.toNat := by simp [srcBs]; omega
            refine wpOps_cons_call_arm64 (F := ptsTo ctx.ab0 .full (stack.take dOff) ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 (dOff + lenBv.toNat)) .full (stack.drop (dOff + lenBv.toNat)) ∗ R1 ∗ R) (memcpyFullV4Spec 1 dqS ((stack.drop dOff).take lenBv.toNat) srcBs) (Or.inr (Or.inl ⟨rfl, rfl, dqS, _, _, rfl⟩)) ?_ ?_
            · rw [hArgs]; dsimp only [memcpyFullV4Spec, ProofLib.V4.Val.as64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; rw [hSplit, hSp0, hSp1]
              have hDstL : ((stack.drop dOff).take lenBv.toNat).length = (BitVec.ofNat 64 lenBv.toNat).toNat := by simp; omega
              have hSrcL' : srcBs.length = (BitVec.ofNat 64 lenBv.toNat).toNat := by simpa [BitVec.ofNat_toNat] using hSrcL
              have hDB : (ctx.ab0 + BitVec.ofNat 64 dOff).toNat + (BitVec.ofNat 64 lenBv.toNat).toNat ≤ 2 ^ 64 := by simpa using MlKemV5SymEngine.bv64_add_toNat_le hAbBound hD0
              have hSB : (srcPtr + BitVec.ofNat 64 sOff).toNat + (BitVec.ofNat 64 lenBv.toNat).toNat ≤ 2 ^ 64 := by simpa using MlKemV5SymEngine.bv64_add_toNat_le hSrcB hS1
              exact Entails.trans (pure_sepConj_intro_left (And.intro hDstL (And.intro hSrcL' (And.intro hDB hSB))) (Entails.refl _)) (by sep_cancel)
            · intro rets; rw [hArgs]; dsimp only [memcpyFullV4Spec, ProofLib.V4.Val.as64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
              refine Entails.trans (by sep_cancel : _ ⊢ (⌜rets = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 dOff)]⌝ ∗ (ptsTo ctx.ab0 .full (stack.take dOff) ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 (dOff + lenBv.toNat)) .full (stack.drop (dOff + lenBv.toNat)) ∗ R1 ∗ R ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 dOff) .full srcBs ∗ ptsTo (srcPtr + BitVec.ofNat 64 sOff) dqS srcBs))) (pure_sep_elim_l fun hRet => ?_)
              subst hRet; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
              have hM0 := ptsTo_merge_slice (base := ctx.ab0) (dq := .full) (bs := stack) (patch := srcBs) (off := dOff) (len := lenBv.toNat) (by omega) (by omega) hSrcL
              exact Entails.trans (Entails.of_eq (by rw [← hRej, ← hM0, hSp1]; sep_ac_rfl)) (hCont _ _ (by rw [updateBytes_length (by omega), hLen]) (.cons rfl hEnv) (by simpa [hSrcL] using gSlotsInvalidate_updateBytes_sound (off := dOff) (val := srcBs) hLen (by omega) hSl))
          match sBase, hRW with
          | 0, hRW =>
              simp only [gCanReadWrite, Bool.and_eq_true, Nat.ble_eq, disjointRange_iff] at hRW; rcases hRW with ⟨⟨hS0, hD0⟩, hDisj⟩
              have hArgs : ProofLib.V4.envGetList env [dstVar, srcVar, lenVar] = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 dOff), .int .w64 (ctx.ab0 + BitVec.ofNat 64 sOff), .int .w64 (BitVec.ofNat 64 lenBv.toNat)] := by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hDM, hSM, hLM, BitVec.ofNat_toNat, BitVec.setWidth_eq]
              refine Entails.trans (by sep_cancel : _ ⊢ (ptsTo ctx.ab0 .full stack ∗ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F))) (wpOps_call_memcpy_stack hArgs (Or.inr (Or.inl ⟨rfl, rfl, .full, _, _, rfl⟩)) (by omega) (by omega) (by omega) (by omega) (by omega) (Entails.trans (by sep_cancel) (hCont _ _ (by rw [updateBytes_length (by simp; omega), hLen]) (.cons rfl hEnv) (by simpa [List.length_take, List.length_drop, hLen, Nat.min_eq_left (by omega : lenBv.toNat ≤ 34800 - sOff)] using gSlotsInvalidate_updateBytes_sound (off := dOff) (val := (stack.drop sOff).take lenBv.toNat) hLen (by simp; omega) hSl))))
          | 1, hRW => simp only [gCanReadWrite, Bool.and_eq_true, Nat.ble_eq] at hRW; exact hMemcpyBuf ctx.skPtr dqSk skBs (Kyber1024LoadedCtx ctx.pl ∗ ctRes ∗ F) (by omega) hRW.2 (by omega) (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hDM, hSM, hLM, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by sep_ac_rfl) (fun _ => by sep_ac_rfl)
          | 2, hRW =>
              have hExt : extCalls = true := by rcases hExtOr0 with h | h; exact h; cases h
              simp only [gCanReadWrite, Bool.and_eq_true, Nat.ble_eq] at hRW; have hCtL := hCtLen hExt; have hCtB := hCtBound hExt; subst hExt
              exact hMemcpyBuf ctx.ctPtr dqCt ctBs (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ F) (by omega) hRW.2 (by omega) (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hDM, hSM, hLM, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by dsimp only [ctRes]; simp only [↓reduceIte]; sep_ac_rfl) (fun _ => by dsimp only [ctRes]; simp only [↓reduceIte]; sep_ac_rfl)
          | _ + 3, hRW => simp [gCanReadWrite] at hRW
        · simp only [hC2, Bool.false_eq_true, ↓reduceIte] at hOp
          cases extCalls; · simp [gOpOutToOpt] at hOp
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOp
          by_cases hC5 : (Nat.beq sym 5 && Nat.beq cc 2) = true
          · simp only [hC5, ↓reduceIte] at hOp; simp only [Bool.and_eq_true, Nat.beq_eq] at hC5; rcases hC5 with ⟨rfl, rfl⟩
            rcases argVars with _ | ⟨inVar, _ | ⟨lenVar, _ | ⟨outVar, _ | _⟩⟩⟩ <;> try cases hOp
            dsimp only at hOp; split at hOp; swap; · cases hOp
            rename_i iBase iOff inLen oOff hI hL hO; split at hOp; swap; · cases hOp
            rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq] at hCond; simp only [gOpOutToOpt, Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
            exact gStepCallDeser_sound hAbBound hSkLen (hCtLen rfl) 5 22 (Or.inl ⟨rfl, rfl⟩) hI hL hO hCond.1 hCond.2 hLen hEnv hSl (fun s' hl hs => hCont env s' hl hEnv hs)
          · simp only [hC5, Bool.false_eq_true, ↓reduceIte] at hOp
            by_cases hC7 : (Nat.beq sym 7 && Nat.beq cc 2) = true
            · simp only [hC7, ↓reduceIte] at hOp; simp only [Bool.and_eq_true, Nat.beq_eq] at hC7; rcases hC7 with ⟨rfl, rfl⟩
              rcases argVars with _ | ⟨inVar, _ | ⟨lenVar, _ | ⟨outVar, _ | _⟩⟩⟩ <;> try cases hOp
              dsimp only at hOp; split at hOp; swap; · cases hOp
              rename_i iBase iOff inLen oOff hI hL hO; split at hOp; swap; · cases hOp
              rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq] at hCond; simp only [gOpOutToOpt, Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
              exact gStepCallDeser_sound hAbBound hSkLen (hCtLen rfl) 7 10 (Or.inr ⟨rfl, rfl⟩) hI hL hO hCond.1 hCond.2 hLen hEnv hSl (fun s' hl hs => hCont env s' hl hEnv hs)
            · simp only [hC7, Bool.false_eq_true, ↓reduceIte] at hOp
              by_cases hC15 : (Nat.beq sym 15 && Nat.beq cc 1) = true
              · simp only [hC15, ↓reduceIte] at hOp; simp only [Bool.and_eq_true, Nat.beq_eq] at hC15; rcases hC15 with ⟨rfl, rfl⟩
                rcases argVars with _ | ⟨descVar, _ | ⟨out0Var, _ | ⟨out1Var, _ | _⟩⟩⟩ <;> try cases hOp
                dsimp only at hOp; split at hOp; swap; · cases hOp
                rename_i dOff o0 o1 hD hO0 hO1; split at hOp; swap; · cases hOp
                rename_i pBase pOff msgLen pBase2 pOff2 msgLen2 hL0 hL1 hL2 hL3; split at hOp; swap; · cases hOp
                rename_i hCond; simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, Nat.blt_eq] at hCond; rcases hCond with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hMLt⟩, hK⟩
                simp only [gOpOutToOpt, Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
                have hArgs : ProofLib.V4.envGetList env [descVar, out0Var, out1Var] = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 dOff), .int .w64 (ctx.ab0 + BitVec.ofNat 64 o0), .int .w64 (ctx.ab0 + BitVec.ofNat 64 o1)] := by
                  have h1 := gEnvGet_matches hEnv descVar; rw [hD] at h1; have h2 := gEnvGet_matches hEnv out0Var; rw [hO0] at h2; have h3 := gEnvGet_matches hEnv out1Var; rw [hO1] at h3; dsimp only [GVal.Matches, gBases] at h1 h2 h3; simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h1, h2, h3]
                exact gStepCallKeccak_sound hAbBound hSkBound hSkLen (hCtBound rfl) (hCtLen rfl) false 64 [descVar, out0Var, out1Var] hArgs hL0 hL1 hL2 hL3 ⟨hMLt, rfl⟩ hK hLen hEnv hSl (fun r0 s' hl hs => hCont (r0 :: env) s' hl (.cons trivial hEnv) hs)
              · simp only [hC15, Bool.false_eq_true, ↓reduceIte] at hOp
                by_cases hC16 : (Nat.beq sym 16 && Nat.beq cc 3) = true
                · simp only [hC16, ↓reduceIte] at hOp; simp only [Bool.and_eq_true, Nat.beq_eq] at hC16; rcases hC16 with ⟨rfl, rfl⟩
                  rcases argVars with _ | ⟨descVar, _ | ⟨out0Var, _ | ⟨out0LenVar, _ | ⟨out1Var, _ | ⟨out1LenVar, _ | _⟩⟩⟩⟩⟩ <;> try cases hOp
                  dsimp only at hOp; split at hOp; swap; · cases hOp
                  rename_i dOff o0 ol0 o1 ol1 hD hO0 hOL0 hO1 hOL1; split at hOp; swap; · cases hOp
                  rename_i hOlCond; simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, beq_iff_eq] at hOlCond; rcases hOlCond with ⟨rfl, hOL⟩
                  split at hOp; swap; · cases hOp
                  rename_i pBase pOff msgLen pBase2 pOff2 msgLen2 hL0 hL1 hL2 hL3; split at hOp; swap; · cases hOp
                  rename_i hCond; simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, Nat.blt_eq] at hCond; rcases hCond with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hMLt⟩, hK⟩
                  simp only [gOpOutToOpt, Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
                  have hArgs : ProofLib.V4.envGetList env [descVar, out0Var, out0LenVar, out1Var, out1LenVar] = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 dOff), .int .w64 (ctx.ab0 + BitVec.ofNat 64 o0), .int .w64 (BitVec.ofNat 64 ol0.toNat), .int .w64 (ctx.ab0 + BitVec.ofNat 64 o1), .int .w64 (BitVec.ofNat 64 ol0.toNat)] := by
                    have h1 := gEnvGet_matches hEnv descVar; rw [hD] at h1; have h2 := gEnvGet_matches hEnv out0Var; rw [hO0] at h2; have h3 := gEnvGet_matches hEnv out0LenVar; rw [hOL0] at h3; have h4 := gEnvGet_matches hEnv out1Var; rw [hO1] at h4; have h5 := gEnvGet_matches hEnv out1LenVar; rw [hOL1] at h5; dsimp only [GVal.Matches, gBases] at h1 h2 h3 h4 h5; simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h1, h2, h3, h4, h5, BitVec.ofNat_toNat, BitVec.setWidth_eq]
                  exact gStepCallKeccak_sound hAbBound hSkBound hSkLen (hCtBound rfl) (hCtLen rfl) true ol0.toNat [descVar, out0Var, out0LenVar, out1Var, out1LenVar] hArgs hL0 hL1 hL2 hL3 ⟨hMLt, hOL⟩ hK hLen hEnv hSl (fun r0 s' hl hs => hCont (r0 :: env) s' hl (.cons trivial hEnv) hs)
                · simp [hC16, gOpOutToOpt] at hOp
  | _ => simp [gStepOp, gStepOpCore, gOpOutToOpt] at hOp

private theorem gStepTerm_sound {ctx : GCtx} {jump : BlockId → List Val → SepProp}
    {bid : BlockId} {doneFlags : Option (Nat → Bool)}
    (hDone : ∀ df, doneFlags = some df → ∀ j < 4, df j = decide (256 ≤ ctx.cnts j))
    {tm : ProofLib.V4.Term} {senv : List GVal} {env : List Val} {nextBid : BlockId} {nextArgs : List GVal} {P : SepProp}
    (hEnv : List.Forall₂ (GVal.Matches ctx) senv env) (hTm : gStepTerm doneFlags tm senv = some (nextBid, nextArgs))
    (hNext : ∀ args, List.Forall₂ (GVal.Matches ctx) nextArgs args → P ⊢ jump nextBid args) :
    P ⊢ ProofLib.V4.wpTerm arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) bid jump (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) tm env := by
  cases tm with
  | br tgt argVars =>
      simp only [gStepTerm, gStepTermCore, Option.some.injEq, Prod.mk.injEq] at hTm; rcases hTm with ⟨rfl, rfl⟩
      exact hNext _ (gEnvGetList_matches hEnv argVars)
  | condBr condVar tBlk tArgs fBlk fArgs =>
      simp only [gStepTerm, gStepTermCore] at hTm; dsimp only [ProofLib.V4.wpTerm]
      have hBr : ∀ (b : Bool) (hCM : envGet env condVar = .bool b)
          (hEq : some (if b then (tBlk, tArgs.map fun v => senv.getD v .any) else (fBlk, fArgs.map fun v => senv.getD v .any)) = some (nextBid, nextArgs)),
          P ⊢ emp ∗ (if (envGet env condVar).asBool = true then jump tBlk (envGetList env tArgs) else jump fBlk (envGetList env fArgs)) := by
        intro b hCM hEq; rw [hCM]; cases b <;> (
          simp only [↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq, ProofLib.V4.Val.asBool] at hEq ⊢
          rcases hEq with ⟨rfl, rfl⟩; rw [emp_sepConj]; exact hNext _ (gEnvGetList_matches hEnv _))
      cases hC : senv.getD condVar .any with
      | val vC => cases vC with
          | bool b =>
              have hCM := gEnvGet_matches hEnv condVar; rw [hC] at hCM; simp only [hC] at hTm
              exact hBr b hCM (by cases b <;> simpa using hTm)
          | int _ _ | v128 _ => simp only [hC] at hTm; cases hTm
      | cntGe256 j =>
          cases hDF : doneFlags with | none => simp only [hC, hDF] at hTm; cases hTm | some df =>
          simp only [hC, hDF] at hTm; cases hlt : Nat.blt j 4 with | false => rw [hlt] at hTm; cases hTm | true =>
          rw [hlt] at hTm; have hj := Nat.blt_eq.mp hlt
          have hCM := gEnvGet_matches hEnv condVar; rw [hC] at hCM; dsimp only [GVal.Matches] at hCM
          rw [← hDone df hDF j hj] at hCM; exact hBr (df j) hCM hTm
      | cntLt256 j =>
          cases hDF : doneFlags with | none => simp only [hC, hDF] at hTm; cases hTm | some df =>
          simp only [hC, hDF] at hTm; cases hlt : Nat.blt j 4 with | false => rw [hlt] at hTm; cases hTm | true =>
          rw [hlt] at hTm; have hj := Nat.blt_eq.mp hlt
          have hCM := gEnvGet_matches hEnv condVar; rw [hC] at hCM; dsimp only [GVal.Matches] at hCM
          have hLt : decide (ctx.cnts j < 256) = !(df j) := by rw [hDone df hDF j hj, Bool.eq_iff_iff]; simp
          rw [hLt] at hCM; exact hBr (!(df j)) hCM hTm
      | _ => simp only [hC] at hTm; cases hTm
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable | switch _ _ _ => simp [gStepTerm, gStepTermCore] at hTm

/-! ### Section 4d-pre: Uninit Stack Prefix (`b0[0..75]`) & `step_b0_to_b88` via `MlKemV5SymEngine.StackSeg` -/

private def maskLen : List (Bool × Nat) → Nat | [] => 0 | (_, n) :: r => n + maskLen r

private theorem maskLen_append (a b : List (Bool × Nat)) : maskLen (a ++ b) = maskLen a + maskLen b := by
  induction a with | nil => simp [maskLen] | cons p _ ih => simp [maskLen, ih, Nat.add_assoc]

private def segsOfMask (stack : List (BitVec 8)) (off : Nat) : List (Bool × Nat) → List StackSeg
  | [] => []
  | (false, n) :: rest => .uninit off n :: segsOfMask stack (off + n) rest
  | (true, n) :: rest => .init off n ((stack.drop off).take n) :: segsOfMask stack (off + n) rest

private theorem segsOfMask_append (stack : List (BitVec 8)) (off : Nat) (a b : List (Bool × Nat)) :
    segsOfMask stack off (a ++ b) = segsOfMask stack off a ++ segsOfMask stack (off + maskLen a) b := by
  induction a generalizing off with
  | nil => simp [segsOfMask, maskLen]
  | cons p _ ih => rcases p with ⟨b0, n⟩; cases b0 <;> simp [segsOfMask, maskLen, ih, Nat.add_assoc]

private theorem segsOfMask_contig (stack : List (BitVec 8)) : ∀ (off : Nat) (m : List (Bool × Nat)),
    off + maskLen m ≤ stack.length → stack.length ≤ 2 ^ 64 → segsContig off (segsOfMask stack off m) (off + maskLen m)
  | _, [], _, _ => by simp [segsOfMask, maskLen, segsContig]
  | off, (false, n) :: rest, hB, h64 => by
      dsimp only [segsOfMask, maskLen, segsContig] at hB ⊢
      exact ⟨rfl, by omega, by rw [← Nat.add_assoc]; exact segsOfMask_contig stack (off + n) rest (by omega) h64⟩
  | off, (true, n) :: rest, hB, h64 => by
      dsimp only [segsOfMask, maskLen, segsContig] at hB ⊢
      exact ⟨rfl, by simp; omega, by omega, by rw [← Nat.add_assoc]; exact segsOfMask_contig stack (off + n) rest (by omega) h64⟩

private theorem segsOfMask_updateBytes_disjoint {stack val : List (BitVec 8)} {pos : Nat}
    (hEnd : pos + val.length ≤ stack.length) : ∀ (off : Nat) (m : List (Bool × Nat)),
    (pos + val.length ≤ off ∨ off + maskLen m ≤ pos) →
    segsOfMask (ProofLib.Core.V5.updateBytes stack pos val) off m = segsOfMask stack off m
  | _, [], _ => rfl
  | off, (false, n) :: rest, hD => by simp only [maskLen] at hD; simp only [segsOfMask, segsOfMask_updateBytes_disjoint hEnd (off + n) rest (by omega)]
  | off, (true, n) :: rest, hD => by
      simp only [maskLen] at hD
      have hD1 : off + n ≤ pos ∨ pos + val.length ≤ off := by rcases hD with h1 | h2; exact Or.inr h1; exact Or.inl (by omega)
      simp only [segsOfMask, updateBytes_slice_disjoint hEnd hD1, segsOfMask_updateBytes_disjoint hEnd (off + n) rest (by omega)]

private def splitMask (k : Nat) : List (Bool × Nat) → List (Bool × Nat) × List (Bool × Nat)
  | [] => ([], [])
  | (b, n) :: rest =>
      if k == 0 then ([], (b, n) :: rest)
      else if k < n then ([(b, k)], (b, n - k) :: rest)
      else let (l, r) := splitMask (k - n) rest; ((b, n) :: l, r)

private theorem splitMask_len {k : Nat} : ∀ {m : List (Bool × Nat)}, k ≤ maskLen m →
    maskLen (splitMask k m).1 = k ∧ maskLen (splitMask k m).2 = maskLen m - k
  | [], hk => by simp [maskLen] at hk; subst hk; simp [splitMask, maskLen]
  | (b, n) :: rest, hk => by
      dsimp only [splitMask, maskLen] at hk ⊢
      by_cases h0 : k = 0
      · subst h0; simp [maskLen]
      · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : k < n
        · simp only [hlt, ↓reduceIte, maskLen]; omega
        · simp only [hlt, ↓reduceIte]; have := splitMask_len (k := k - n) (m := rest) (by omega); simp only [maskLen]; omega

private theorem splitMask_interp {base : BitVec 64} {stack : List (BitVec 8)} :
    ∀ {off k : Nat} {m : List (Bool × Nat)},
      off + maskLen m ≤ stack.length → stack.length ≤ 2 ^ 64 → k ≤ maskLen m →
      interpStackSegs base (segsOfMask stack off m) =
        (interpStackSegs base (segsOfMask stack off (splitMask k m).1) ∗ interpStackSegs base (segsOfMask stack (off + k) (splitMask k m).2))
  | off, k, [], _, _, hk => by simp [maskLen] at hk; subst hk; simp [splitMask, segsOfMask, interpStackSegs, sepConj_emp]
  | off, k, (b, n) :: rest, hB, h64, hk => by
      dsimp only [splitMask, maskLen] at hB hk ⊢
      by_cases h0 : k = 0
      · subst h0; simp [segsOfMask, interpStackSegs, emp_sepConj]
      · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : k < n
        · simp only [hlt, ↓reduceIte]
          cases b with
          | false =>
              have hU := AtomSep.ptsToUninit_split (base + BitVec.ofNat 64 off) k (n - k) (by omega)
              rw [show k + (n - k) = n by omega, MlKemV5SymEngine.bv64_add_ofNat_add] at hU
              simp only [segsOfMask, interpStackSegs, StackSeg.interp, sepConj_emp]
              rw [hU, show off + k + (n - k) = off + n by omega, sepConj_assoc]
          | true =>
              have hP := AtomSep.ptsTo_split_at_eq (base := base + BitVec.ofNat 64 off) (dq := .full)
                (bs := (stack.drop off).take n) (k := k) (by simp; omega) (by simp; omega)
              rw [MlKemV5SymEngine.bv64_add_ofNat_add, List.take_take, Nat.min_eq_left (by omega),
                List.drop_take, List.drop_drop] at hP
              simp only [segsOfMask, interpStackSegs, StackSeg.interp, sepConj_emp]
              rw [hP, show off + k + (n - k) = off + n by omega, sepConj_assoc]
        · simp only [hlt, ↓reduceIte]
          have ih := splitMask_interp (base := base) (stack := stack) (off := off + n) (k := k - n) (m := rest) (by omega) h64 (by omega)
          rw [show off + n + (k - n) = off + k by omega] at ih
          cases b <;> simp only [segsOfMask, interpStackSegs, ih, sepConj_assoc]

private def writeMask (pos len : Nat) (m : List (Bool × Nat)) : List (Bool × Nat) :=
  let (pre, rest) := splitMask pos m; let (_, post) := splitMask len rest; pre ++ [(true, len)] ++ post

private theorem writeMask_len {pos len : Nat} {m : List (Bool × Nat)} (h : pos + len ≤ maskLen m) :
    maskLen (writeMask pos len m) = maskLen m := by
  unfold writeMask
  have h1 := splitMask_len (k := pos) (m := m) (by omega)
  have h2 := splitMask_len (k := len) (m := (splitMask pos m).2) (by omega)
  simp only [maskLen_append, maskLen]; omega

private def maskInitAt (off : Nat) : List (Bool × Nat) → Nat → Bool
  | [], _ => false
  | (b, n) :: rest, i => if i < off + n then b else maskInitAt (off + n) rest i

private theorem stackMatchesSegs_getElem?_of_maskInitAt {stack flat : List (BitVec 8)} :
    ∀ {off : Nat} {m : List (Bool × Nat)} {i : Nat}, off ≤ i → off + maskLen m ≤ stack.length →
      stackMatchesSegs 0 flat (segsOfMask stack off m) → maskInitAt off m i = true → flat[i]? = stack[i]?
  | _, [], _, _, _, _, h => by cases h
  | off, (false, n) :: rest, i, hLo, hB, hM, hI => by
      dsimp only [maskInitAt] at hI; split at hI; · cases hI
      exact stackMatchesSegs_getElem?_of_maskInitAt (off := off + n) (by omega) (by simp [maskLen] at hB; omega) hM hI
  | off, (true, n) :: rest, i, hLo, hB, hM, hI => by
      dsimp only [maskInitAt] at hI; dsimp only [segsOfMask, stackMatchesSegs, Nat.sub_zero] at hM
      split at hI
      · rename_i hLt; have hEq := congrArg (fun l => l[i - off]?) hM.1
        simp only [List.getElem?_take_of_lt (by omega : i - off < n), List.getElem?_drop, show off + (i - off) = i by omega] at hEq; exact hEq
      · exact stackMatchesSegs_getElem?_of_maskInitAt (off := off + n) (by omega) (by simp [maskLen] at hB; omega) hM.2 hI

private def gSlotsCovered (m : List (Bool × Nat)) (slots : GSlots) : Bool :=
  slots.all fun sl => (List.range sl.2.1.bytes).all fun i => maskInitAt 0 m (sl.1 + i)

private theorem gSlots_of_stackMatchesSegs {ctx : GCtx} {stack flat : List (BitVec 8)} {m : List (Bool × Nat)} {slots : GSlots}
    (hSLen : stack.length = 34800) (_hFLen : flat.length = 34800) (hMLen : maskLen m = 34800)
    (hM : stackMatchesSegs 0 flat (segsOfMask stack 0 m)) (hCov : gSlotsCovered m slots = true)
    (hSl : GSlotsMatches ctx stack slots) : GSlotsMatches ctx flat slots := fun sl hMem => by
  have ⟨hB, hMatch⟩ := hSl sl hMem; refine ⟨hB, ?_⟩
  have hSC := (List.all_eq_true.mp hCov) sl hMem
  have hSlEq : (flat.drop sl.1).take sl.2.1.bytes = (stack.drop sl.1).take sl.2.1.bytes :=
    MlKemV5SymEngine.list_slice_eq_of_getElem? fun j hj1 hj2 =>
      stackMatchesSegs_getElem?_of_maskInitAt (off := 0) (by omega) (by omega) hM
        (by simpa [show sl.1 + (j - sl.1) = j by omega] using (List.all_eq_true.mp hSC) (j - sl.1) (List.mem_range.mpr (by omega)))
  rwa [hSlEq]

private def gStepPrefixOp (op : ProofLib.V4.Op) (st : List GVal × List (Bool × Nat) × GSlots) :
    Option (List GVal × List (Bool × Nat) × GSlots) :=
  let (senv, m, slots) := st
  match op with
  | .pure pop argVars => some (evalGPure true senv pop argVars :: senv, m, slots)
  | .store .w64 addrVar valVar => match senv.getD addrVar .any with
      | .ptr 0 off => if off + 8 ≤ 34800 then let gv := senv.getD valVar .any
          some (senv, writeMask off 8 m, gSlotsWrite slots off .w64 (if gValTyOk .w64 gv then gv else .any)) else none
      | _ => none
  | .call 0 1 [dstVar, cVar, lenVar] => match senv.getD dstVar .any, senv.getD cVar .any, senv.getD lenVar .any with
      | .ptr 0 off, .val (.int .w64 _), .val (.int .w64 lenBv) =>
          if off + lenBv.toNat ≤ 34800 then some (.ptr 0 off :: senv, writeMask off lenBv.toNat m, gSlotsInvalidate slots off lenBv.toNat) else none
      | _, _, _ => none
  | _ => none

private def gStepPrefixOps : List ProofLib.V4.Op → List GVal × List (Bool × Nat) × GSlots → Option (List GVal × List (Bool × Nat) × GSlots)
  | [], st => some st
  | op :: rest, st => match gStepPrefixOp op st with | some st' => gStepPrefixOps rest st' | none => none

private theorem gStepPrefixOps_sound {ctx : GCtx} {ab : AllocaId → BitVec 64}
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0)
    (hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64) (hCnts : ∀ j < 4, ctx.cnts j ≤ 272)
    (ops rest : List ProofLib.V4.Op) (k : List Val → SepProp) (F : SepProp) :
    ∀ (senv senv' : List GVal) (m m' : List (Bool × Nat)) (slots slots' : GSlots),
      gStepPrefixOps ops (senv, m, slots) = some (senv', m', slots') → maskLen m = 34800 →
      (∀ (env' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 → maskLen m' = 34800 →
        List.Forall₂ (GVal.Matches ctx) senv' env' → GSlotsMatches ctx stack' slots' →
        (interpStackSegs ctx.ab0 (segsOfMask stack' 0 m') ∗ F) ⊢
          wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) rest env' k) →
      ∀ (env : List Val) (stack : List (BitVec 8)), stack.length = 34800 →
        List.Forall₂ (GVal.Matches ctx) senv env → GSlotsMatches ctx stack slots →
        (interpStackSegs ctx.ab0 (segsOfMask stack 0 m) ∗ F) ⊢
          wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) (ops ++ rest) env k := by
  induction ops with
  | nil => intro _ _ _ _ _ _ h hM hC _ _ hL hE hS; cases h; exact hC _ _ hL hM hE hS
  | cons op tl ih =>
      intro senv senv' m m' slots slots' hOps hMLen hCont env stack hLen hEnv hSl
      dsimp only [gStepPrefixOps] at hOps
      cases h1 : gStepPrefixOp op (senv, m, slots) with | none => rw [h1] at hOps; cases hOps | some st1 =>
      rcases st1 with ⟨s1, m1, sl1⟩; rw [h1] at hOps
      have hSplit3 : ∀ (off len : Nat) (hFit : off + len ≤ 34800),
          (interpStackSegs ctx.ab0 (segsOfMask stack 0 m) =
            (interpStackSegs ctx.ab0 (segsOfMask stack 0 (splitMask off m).1) ∗
             interpStackSegs ctx.ab0 (segsOfMask stack off (splitMask len (splitMask off m).2).1) ∗
             interpStackSegs ctx.ab0 (segsOfMask stack (off + len) (splitMask len (splitMask off m).2).2))) ∧
          (interpStackSegs ctx.ab0 (segsOfMask stack off (splitMask len (splitMask off m).2).1) ⊢ |==> ptsToUninit (ctx.ab0 + BitVec.ofNat 64 off) len) ∧
          (∀ (patch : List (BitVec 8)), patch.length = len →
            (interpStackSegs ctx.ab0 (segsOfMask stack 0 (splitMask off m).1) ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 off) .full patch ∗
             interpStackSegs ctx.ab0 (segsOfMask stack (off + len) (splitMask len (splitMask off m).2).2)) =
            interpStackSegs ctx.ab0 (segsOfMask (ProofLib.Core.V5.updateBytes stack off patch) 0 (writeMask off len m))) := by
        intro off len hFit
        have hL1 := splitMask_len (k := off) (m := m) (by omega)
        have hL2 := splitMask_len (k := len) (m := (splitMask off m).2) (by omega)
        have hSpA := splitMask_interp (base := ctx.ab0) (stack := stack) (off := 0) (k := off) (m := m) (by omega) (by omega) (by omega)
        have hSpB := splitMask_interp (base := ctx.ab0) (stack := stack) (off := off) (k := len) (m := (splitMask off m).2) (by omega) (by omega) (by omega)
        have hToU := interpStackSegs_to_uninit ctx.ab0 (segsOfMask_contig stack off (splitMask len (splitMask off m).2).1 (by omega) (by omega)) (by omega)
        simp only [Nat.zero_add] at hSpA; rw [hL2.1, Nat.add_sub_cancel_left] at hToU
        refine ⟨by rw [hSpA, hSpB], hToU, fun patch hp => ?_⟩
        unfold writeMask
        rw [segsOfMask_append, segsOfMask_append, interpStackSegs_append, interpStackSegs_append,
          hL1.1, maskLen_append, hL1.1, show maskLen [(true, len)] = len by rfl, Nat.zero_add, Nat.zero_add,
          segsOfMask_updateBytes_disjoint (by omega) 0 _ (Or.inr (by omega)),
          segsOfMask_updateBytes_disjoint (by omega) (off + len) _ (Or.inl (by omega))]
        simp only [segsOfMask, interpStackSegs, StackSeg.interp, sepConj_emp]
        have hEq := updateBytes_slice_eq (bs := stack) (patch := patch) (off := off) (by omega); rw [hp] at hEq; rw [hEq, sepConj_assoc]
      cases op with
      | pure pop argVars =>
          simp only [gStepPrefixOp, Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl, rfl⟩
          have hListM : List.Forall₂ (GVal.Matches ctx) (argVars.map (gGetD4 senv)) (ProofLib.V4.envGetList env argVars) := by
            rw [show gGetD4 senv = fun v => senv.getD v .any from funext (gGetD4_eq senv)]; exact gEnvGetList_matches hEnv argVars
          exact ProofLib.Arm64.V4.wpOps_cons_pure_erased
            (ih _ senv' m m' slots slots' hOps hMLen hCont _ stack hLen (.cons (evalGPure_sound true hAb0 hAlign hCnts senv pop argVars _ hListM) hEnv) hSl)
      | store w addrVar valVar =>
          cases w <;> simp only [gStepPrefixOp] at h1 <;> try cases h1
          split at h1; swap; · cases h1
          rename_i off hA; split at h1; swap; · cases h1
          rename_i hFit; simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl, rfl⟩
          have hAM := gEnvGet_matches hEnv addrVar; rw [hA] at hAM
          have hAddr : (ProofLib.V4.envGet env addrVar).as64 = ctx.ab0 + BitVec.ofNat 64 off := by dsimp only [GVal.Matches, gBases] at hAM; rw [hAM]; rfl
          have ⟨hSp, hToU, hMerge⟩ := hSplit3 off 8 hFit
          refine ProofLib.Arm64.V4.wpOps_cons_store_bupd_uninit_erased hAddr (Entails.trans (by rw [hSp]; sep_cancel : _ ⊢ (interpStackSegs ctx.ab0 (segsOfMask stack off (splitMask 8 (splitMask off m).2).1) ∗ (interpStackSegs ctx.ab0 (segsOfMask stack 0 (splitMask off m).1) ∗ interpStackSegs ctx.ab0 (segsOfMask stack (off + 8) (splitMask 8 (splitMask off m).2).2) ∗ F))) (Entails.trans (sepConj_mono hToU (Entails.refl _)) (AtomSep.bupd_frame_r ..))) ?_
          set enc := Val.encodeLE .w64 (ProofLib.V4.envGet env valVar); have hEncL : enc.length = 8 := Val.encodeLE_length .w64 _
          have hSl1 : GSlotsMatches ctx (ProofLib.Core.V5.updateBytes stack off enc) (gSlotsWrite slots off .w64 (if gValTyOk .w64 (senv.getD valVar .any) then senv.getD valVar .any else .any)) := by
            by_cases hTyOk : gValTyOk .w64 (senv.getD valVar .any) = true <;> [simp only [hTyOk, ↓reduceIte]; simp only [hTyOk, Bool.false_eq_true, ↓reduceIte]]
            · exact gSlotsWrite_sound hLen hFit hSl (gEnvGet_matches hEnv valVar) (gValTyOk_sound (gEnvGet_matches hEnv valVar) hTyOk)
            · exact gSlotsWrite_any_sound hLen hFit hSl
          exact Entails.trans (by rw [← hMerge enc hEncL]; sep_cancel) (ih senv senv' _ m' _ slots' hOps (by rw [writeMask_len (by omega), hMLen]) hCont env _ (by rw [updateBytes_length (by omega), hLen]) hEnv hSl1)
      | call sym cc argVars =>
          cases sym <;> try (simp only [gStepPrefixOp] at h1; cases h1)
          rcases cc with _ | _ | _ <;> try (simp only [gStepPrefixOp] at h1; cases h1)
          rcases argVars with _ | ⟨dstVar, _ | ⟨cVar, _ | ⟨lenVar, _ | _⟩⟩⟩ <;> try (simp only [gStepPrefixOp] at h1; cases h1)
          simp only [gStepPrefixOp] at h1; split at h1; swap; · cases h1
          rename_i off cBv lenBv hD hC hL; split at h1; swap; · cases h1
          rename_i hFit; simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl, rfl⟩
          have hDM := gEnvGet_matches hEnv dstVar; rw [hD] at hDM; have hCM := gEnvGet_matches hEnv cVar; rw [hC] at hCM; have hLM := gEnvGet_matches hEnv lenVar; rw [hL] at hLM; dsimp only [GVal.Matches, gBases] at hDM hCM hLM
          have hArgs : ProofLib.V4.envGetList env [dstVar, cVar, lenVar] = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 off), .int .w64 cBv, .int .w64 lenBv] := by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hDM, hCM, hLM]
          have ⟨hSp, hToU, hMerge⟩ := hSplit3 off lenBv.toNat hFit
          refine wpOps_cons_call_arm64 (F := interpStackSegs ctx.ab0 (segsOfMask stack 0 (splitMask off m).1) ∗ interpStackSegs ctx.ab0 (segsOfMask stack (off + lenBv.toNat) (splitMask lenBv.toNat (splitMask off m).2).2) ∗ F) (msMemsetUninitV4Spec 1) (Or.inl ⟨rfl, rfl, Or.inl rfl⟩) ?_ ?_
          · rw [hArgs]; dsimp only [msMemsetUninitV4Spec]; rw [hSp]
            exact Entails.trans (pure_sepConj_intro_left (MlKemV5SymEngine.bv64_add_toNat_le hAbBound hFit) (Entails.refl _)) (Entails.trans (by sep_cancel : _ ⊢ ((⌜_⌝ ∗ interpStackSegs ctx.ab0 _) ∗ (interpStackSegs ctx.ab0 _ ∗ interpStackSegs ctx.ab0 _ ∗ F))) (sepConj_mono (sepConj_mono (Entails.refl _) hToU) (Entails.refl _)))
          · intro rets; rw [hArgs]; dsimp only [msMemsetUninitV4Spec]
            rcases rets with _ | ⟨r0, _ | _⟩
            · exact sep_false_r
            · cases r0 with | int wr rv => (cases wr with | w8 | w16 | w32 => exact sep_false_r | w64 =>
                simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]; rw [sepConj_comm, sepConj_assoc]
                refine pure_sep_elim_l fun hRet => ?_; subst hRet; set fill := List.replicate lenBv.toNat (cBv.truncate 8); have hFL : fill.length = lenBv.toNat := List.length_replicate
                exact Entails.trans (by rw [← hMerge fill hFL]; sep_cancel) (ih _ senv' _ m' _ slots' hOps (by rw [writeMask_len (by omega), hMLen]) hCont _ _ (by rw [updateBytes_length (by omega), hLen]) (.cons rfl hEnv) (by simpa [hFL] using gSlotsInvalidate_updateBytes_sound (off := off) (val := fill) hLen (by omega) hSl))) | _ => exact sep_false_r
            · cases r0 with | int wr _ => cases wr <;> exact sep_false_r | _ => exact sep_false_r
      | _ => simp [gStepPrefixOp] at h1

private inductive PVal | any | ptr (b o : Nat) | ro (s o : Nat) | roPage (s o : Nat) | roPageOff (s o : Nat) | val (v : Val)
private def PVal.toGVal : PVal → GVal
  | .any => .any | .ptr b o => .ptr b o | .ro s o => .ro s o
  | .roPage s o => .roPage s o | .roPageOff s o => .roPageOff s o | .val v => .val v
private def pOfGVal : GVal → PVal
  | .ptr b o => .ptr b o | .ro s o => .ro s o | .roPage s o => .roPage s o | .roPageOff s o => .roPageOff s o | .val v => .val v | _ => .any
private theorem pOfGVal_sound {ctx : GCtx} {gv : GVal} {v : Val} (h : gv.Matches ctx v) : (pOfGVal gv).toGVal.Matches ctx v := by
  cases gv <;> first | exact h | trivial
private def pValBeq : PVal → PVal → Bool
  | .any, .any => true | .ptr b1 o1, .ptr b2 o2 => Nat.beq b1 b2 && Nat.beq o1 o2
  | .ro s1 o1, .ro s2 o2 => Nat.beq s1 s2 && Nat.beq o1 o2
  | .roPage s1 o1, .roPage s2 o2 => Nat.beq s1 s2 && Nat.beq o1 o2
  | .roPageOff s1 o1, .roPageOff s2 o2 => Nat.beq s1 s2 && Nat.beq o1 o2
  | .val v1, .val v2 => v1 == v2 | _, _ => false
private theorem pValBeq_eq {a b : PVal} (h : pValBeq a b = true) : a = b := by
  cases a <;> cases b <;> dsimp only [pValBeq] at h <;> try cases h
  · rfl
  · simp only [Bool.and_eq_true, Nat.beq_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  · simp only [Bool.and_eq_true, Nat.beq_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  · simp only [Bool.and_eq_true, Nat.beq_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  · simp only [Bool.and_eq_true, Nat.beq_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  · rename_i v1 v2; have hg : (GVal.val v1 == GVal.val v2) = true := h; cases gVal_eq_of_beq hg; rfl
private def pValListBeq : List PVal → List PVal → Bool
  | [], [] => true | a :: xs, b :: ys => pValBeq a b && pValListBeq xs ys | _, _ => false
private theorem pValListBeq_eq : ∀ {xs ys : List PVal}, pValListBeq xs ys = true → xs = ys
  | [], [], _ => rfl | [], _ :: _, h | _ :: _, [], h => by cases h
  | a :: xs, b :: ys, h => by simp only [pValListBeq, Bool.and_eq_true] at h; rw [pValBeq_eq h.1, pValListBeq_eq h.2]

private abbrev PSlots := List (Nat × PVal)
private def pSlotsToG (sl : PSlots) : GSlots := sl.map fun (o, v) => (o, .w64, v.toGVal)
private def gSlotsToP : GSlots → PSlots | [] => [] | (o, .w64, v) :: r => (o, pOfGVal v) :: gSlotsToP r | _ :: r => gSlotsToP r
private theorem gSlotsToP_sound {ctx : GCtx} {stack : List (BitVec 8)} : ∀ {sl : GSlots},
    GSlotsMatches ctx stack sl → GSlotsMatches ctx stack (pSlotsToG (gSlotsToP sl))
  | [], _ => fun _ h => nomatch h
  | (o, w, v) :: r, hSl => by
      have hr := gSlotsToP_sound (fun s hs => hSl s (List.mem_cons_of_mem _ hs))
      cases w with
      | w64 => intro s hs; rcases List.mem_cons.mp hs with rfl | hm
               · have ⟨hB, hM⟩ := hSl (o, .w64, v) List.mem_cons_self; exact ⟨hB, pOfGVal_sound hM⟩
               · exact hr s hm
      | w8 | w16 | w32 | w128 => exact hr
private def pSlotsDel (off endOff : Nat) : PSlots → PSlots
  | [] => []
  | (o, v) :: r => match Nat.ble (Nat.add o 8) off || Nat.ble endOff o with | true => (o, v) :: pSlotsDel off endOff r | false => pSlotsDel off endOff r
private theorem pSlotsToG_del (off endOff : Nat) : ∀ sl, pSlotsToG (pSlotsDel off endOff sl) = gSlotsDel off endOff (pSlotsToG sl)
  | [] => rfl
  | (o, v) :: r => by
      cases hc : (Nat.ble (Nat.add o 8) off || Nat.ble endOff o) <;>
      · simp only [pSlotsDel, pSlotsToG, List.map_cons, gSlotsDel, MemW.bytes, hc]
        first | exact pSlotsToG_del off endOff r | exact congrArg _ (pSlotsToG_del off endOff r)
private def pSlotsFindOpt (off : Nat) : PSlots → Option PVal
  | [] => none | (o, v) :: r => match Nat.beq o off with | true => some v | false => pSlotsFindOpt off r
private theorem pSlotsFindOpt_toG (off : Nat) : ∀ sl, (pSlotsFindOpt off sl).map PVal.toGVal = gSlotsFind off .w64 (pSlotsToG sl)
  | [] => rfl
  | (o, v) :: r => by
      dsimp only [pSlotsFindOpt]
      cases hc : Nat.beq o off
      · rw [pSlotsToG, List.map_cons]; dsimp only [gSlotsFind, memWBeq]; rw [hc]; exact pSlotsFindOpt_toG off r
      · rw [pSlotsToG, List.map_cons]; dsimp only [gSlotsFind, memWBeq]; rw [hc]; rfl
private def pSlotsFind (off : Nat) (sl : PSlots) : PVal := match pSlotsFindOpt off sl with | some v => v | none => .any
private theorem pSlotsFind_toG (off : Nat) (sl : PSlots) : (pSlotsFind off sl).toGVal = gSlotsLookupExact (pSlotsToG sl) off .w64 := by
  dsimp only [pSlotsFind, gSlotsLookupExact]; rw [← pSlotsFindOpt_toG off sl]; cases pSlotsFindOpt off sl <;> rfl
private def pSlotsWrite64 (sl : PSlots) (off : Nat) (pv : PVal) : PSlots :=
  let c := pSlotsDel off (Nat.add off 8) sl
  match pv with
  | .ptr b o => (off, .ptr b o) :: c
  | .ro s o => (off, .ro s o) :: c
  | .roPage s o => (off, .roPage s o) :: c
  | .roPageOff s o => (off, .roPageOff s o) :: c
  | .val (.int .w64 x) => (off, .val (.int .w64 x)) :: c
  | _ => c
private theorem pSlotsToG_write64 (sl : PSlots) (off : Nat) (pv : PVal) :
    pSlotsToG (pSlotsWrite64 sl off pv) = gSlotsWrite (pSlotsToG sl) off .w64 (if gValTyOk .w64 pv.toGVal then pv.toGVal else .any) := by
  dsimp only [pSlotsWrite64, gSlotsWrite]
  cases pv with
  | any => exact pSlotsToG_del off (Nat.add off 8) sl
  | ptr _ _ | ro _ _ | roPage _ _ | roPageOff _ _ => dsimp only [pSlotsToG, List.map_cons, PVal.toGVal, gValTyOk, ↓reduceIte]; exact congrArg _ (pSlotsToG_del off (Nat.add off 8) sl)
  | val v => cases v with
      | int wi _ => cases wi <;> first | exact pSlotsToG_del off (Nat.add off 8) sl | (dsimp only [pSlotsToG, List.map_cons, PVal.toGVal, gValTyOk, ↓reduceIte]; exact congrArg _ (pSlotsToG_del off (Nat.add off 8) sl))
      | _ => exact pSlotsToG_del off (Nat.add off 8) sl
private def pSlotsSub (sub sup : PSlots) : Bool :=
  sub.all fun (o, v) => match pSlotsFindOpt o sup with | some v' => pValBeq v v' | none => false
private theorem pSlotsSub_sound {ctx : GCtx} {stack : List (BitVec 8)} {sub sup : PSlots}
    (hSub : pSlotsSub sub sup = true) (hSup : GSlotsMatches ctx stack (pSlotsToG sup)) : GSlotsMatches ctx stack (pSlotsToG sub) := by
  intro sl hMem; rcases List.mem_map.mp hMem with ⟨⟨o, v⟩, hIn, rfl⟩
  have h1 := List.all_eq_true.mp hSub (o, v) hIn; dsimp only at h1
  cases hf : pSlotsFindOpt o sup with
  | none => rw [hf] at h1; cases h1
  | some v' =>
      rw [hf] at h1; rw [pValBeq_eq h1]
      have hGf : gSlotsFind o .w64 (pSlotsToG sup) = some v'.toGVal := by rw [← pSlotsFindOpt_toG o sup, hf]; rfl
      exact hSup (o, .w64, v'.toGVal) (gSlotsFind_mem hGf)

private theorem pGetD_toG : ∀ (l : List PVal) (n : Nat), (l.getD n .any).toGVal = (l.map PVal.toGVal).getD n .any
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, n + 1 => pGetD_toG rest n

private inductive Chunk8 (α : Type) where
  | mk (v0 v1 v2 v3 v4 v5 v6 v7 : α)

private def Chunk8.get {α : Type} (c : Chunk8 α) (r : Nat) : α :=
  match c with
  | .mk v0 v1 v2 v3 v4 v5 v6 v7 =>
      match Nat.ble r 3 with
      | true => match Nat.ble r 1 with
          | true => match Nat.beq r 0 with | true => v0 | false => v1
          | false => match Nat.beq r 2 with | true => v2 | false => v3
      | false => match Nat.ble r 5 with
          | true => match Nat.beq r 4 with | true => v4 | false => v5
          | false => match Nat.beq r 6 with | true => v6 | false => v7

private def Chunk8.toList {α : Type} : Chunk8 α → List α
  | .mk v0 v1 v2 v3 v4 v5 v6 v7 => [v0, v1, v2, v3, v4, v5, v6, v7]

private theorem Chunk8.get_eq {α : Type} (dflt : α) (c : Chunk8 α) {r : Nat} (hr : r ≤ 7) :
    c.get r = c.toList.getD r dflt := by
  cases c; rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega

private def chunkListToList {α : Type} : List (Chunk8 α) → List α
  | [] => []
  | c :: rest => c.toList ++ chunkListToList rest

private def chunkListGet {α : Type} (dflt : α) : List (Chunk8 α) → Nat → α
  | [], _ => dflt
  | c :: rest, n =>
      match Nat.ble n 7 with
      | true => c.get n
      | false => forceNat (Nat.sub n 8) fun n' => chunkListGet dflt rest n'

private theorem chunkListGet_eq {α : Type} (dflt : α) : ∀ (cs : List (Chunk8 α)) (n : Nat),
    chunkListGet dflt cs n = (chunkListToList cs).getD n dflt
  | [], n => by cases n <;> rfl
  | c :: rest, n => by
      dsimp only [chunkListGet, chunkListToList]
      cases hle : Nat.ble n 7 with
      | true =>
          have hn : n ≤ 7 := Nat.ble_eq.mp hle
          rw [Chunk8.get_eq dflt c hn]
          cases c; rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
      | false =>
          have hn : 8 ≤ n := by by_contra h; have h1 := Nat.ble_eq.mpr (by omega : n ≤ 7); rw [hle] at h1; cases h1
          rw [forceNat_eq, chunkListGet_eq dflt rest (Nat.sub n 8)]
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
          rw [show Nat.sub (k + 8) 8 = k from Nat.add_sub_cancel k 8]
          cases c; rfl

private inductive CEnv (α : Type) where
  | e0 (r : List (Chunk8 α))
  | e1 (a : α) (r : List (Chunk8 α))
  | e2 (a b : α) (r : List (Chunk8 α))
  | e3 (a b c : α) (r : List (Chunk8 α))
  | e4 (a b c d : α) (r : List (Chunk8 α))
  | e5 (a b c d e : α) (r : List (Chunk8 α))
  | e6 (a b c d e f : α) (r : List (Chunk8 α))
  | e7 (a b c d e f g : α) (r : List (Chunk8 α))

private def CEnv.toList {α : Type} : CEnv α → List α
  | .e0 r => chunkListToList r
  | .e1 a r => a :: chunkListToList r
  | .e2 a b r => a :: b :: chunkListToList r
  | .e3 a b c r => a :: b :: c :: chunkListToList r
  | .e4 a b c d r => a :: b :: c :: d :: chunkListToList r
  | .e5 a b c d e r => a :: b :: c :: d :: e :: chunkListToList r
  | .e6 a b c d e f r => a :: b :: c :: d :: e :: f :: chunkListToList r
  | .e7 a b c d e f g r => a :: b :: c :: d :: e :: f :: g :: chunkListToList r

private def CEnv.push {α : Type} (v : α) : CEnv α → CEnv α
  | .e0 r => .e1 v r
  | .e1 a r => .e2 v a r
  | .e2 a b r => .e3 v a b r
  | .e3 a b c r => .e4 v a b c r
  | .e4 a b c d r => .e5 v a b c d r
  | .e5 a b c d e r => .e6 v a b c d e r
  | .e6 a b c d e f r => .e7 v a b c d e f r
  | .e7 a b c d e f g r => .e0 (.mk v a b c d e f g :: r)

private theorem CEnv.toList_push {α : Type} (v : α) (e : CEnv α) : (e.push v).toList = v :: e.toList := by
  cases e <;> rfl

private def CEnv.get {α : Type} (dflt : α) (e : CEnv α) (i : Nat) : α :=
  match e with
  | .e0 r => chunkListGet dflt r i
  | .e1 a r => match Nat.beq i 0 with | true => a | false => chunkListGet dflt r (Nat.sub i 1)
  | .e2 a b r => match Nat.ble i 1 with | true => (match Nat.beq i 0 with | true => a | false => b) | false => chunkListGet dflt r (Nat.sub i 2)
  | .e3 a b c r => match Nat.ble i 2 with | true => (match Nat.ble i 1 with | true => (match Nat.beq i 0 with | true => a | false => b) | false => c) | false => chunkListGet dflt r (Nat.sub i 3)
  | .e4 a b c d r => match Nat.ble i 3 with | true => (match Nat.ble i 1 with | true => (match Nat.beq i 0 with | true => a | false => b) | false => (match Nat.beq i 2 with | true => c | false => d)) | false => chunkListGet dflt r (Nat.sub i 4)
  | .e5 a b c d e r => match Nat.ble i 4 with | true => (match Nat.ble i 1 with | true => (match Nat.beq i 0 with | true => a | false => b) | false => (match Nat.ble i 3 with | true => (match Nat.beq i 2 with | true => c | false => d) | false => e)) | false => chunkListGet dflt r (Nat.sub i 5)
  | .e6 a b c d e f r => match Nat.ble i 5 with | true => (match Nat.ble i 2 with | true => (match Nat.ble i 1 with | true => (match Nat.beq i 0 with | true => a | false => b) | false => c) | false => (match Nat.ble i 4 with | true => (match Nat.beq i 3 with | true => d | false => e) | false => f)) | false => chunkListGet dflt r (Nat.sub i 6)
  | .e7 a b c d e f g r => match Nat.ble i 6 with | true => (match Nat.ble i 3 with | true => (match Nat.ble i 1 with | true => (match Nat.beq i 0 with | true => a | false => b) | false => (match Nat.beq i 2 with | true => c | false => d)) | false => (match Nat.ble i 5 with | true => (match Nat.beq i 4 with | true => e | false => f) | false => g)) | false => chunkListGet dflt r (Nat.sub i 7)

private theorem CEnv.get_eq {α : Type} (dflt : α) (e : CEnv α) (i : Nat) : e.get dflt i = e.toList.getD i dflt := by
  have hBleF : ∀ k n, Nat.ble (n + (k + 1)) k = false := fun k n => by rw [Bool.eq_false_iff]; intro h; have := Nat.ble_eq.mp h; omega
  have hBeq0 : ∀ n, Nat.beq (n + 1) 0 = false := fun _ => rfl
  have hSub : ∀ k n, Nat.sub (n + k) k = n := fun k n => Nat.add_sub_cancel n k
  cases e with
  | e0 r => exact chunkListGet_eq dflt r i
  | e1 a r => rcases i with _ | i <;> first | rfl | (dsimp only [CEnv.get, CEnv.toList, List.getD, List.getElem?_cons_succ]; rw [hBeq0]; dsimp only; rw [hSub 1 i]; exact chunkListGet_eq dflt r i)
  | e2 a b r => rcases i with _ | _ | i <;> first | rfl | (dsimp only [CEnv.get, CEnv.toList, List.getD, List.getElem?_cons_succ]; rw [hBleF 1 i]; dsimp only; rw [hSub 2 i]; exact chunkListGet_eq dflt r i)
  | e3 a b c r => rcases i with _ | _ | _ | i <;> first | rfl | (dsimp only [CEnv.get, CEnv.toList, List.getD, List.getElem?_cons_succ]; rw [hBleF 2 i]; dsimp only; rw [hSub 3 i]; exact chunkListGet_eq dflt r i)
  | e4 a b c d r => rcases i with _ | _ | _ | _ | i <;> first | rfl | (dsimp only [CEnv.get, CEnv.toList, List.getD, List.getElem?_cons_succ]; rw [hBleF 3 i]; dsimp only; rw [hSub 4 i]; exact chunkListGet_eq dflt r i)
  | e5 a b c d e r => rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | (dsimp only [CEnv.get, CEnv.toList, List.getD, List.getElem?_cons_succ]; rw [hBleF 4 i]; dsimp only; rw [hSub 5 i]; exact chunkListGet_eq dflt r i)
  | e6 a b c d e f r => rcases i with _ | _ | _ | _ | _ | _ | i <;> first | rfl | (dsimp only [CEnv.get, CEnv.toList, List.getD, List.getElem?_cons_succ]; rw [hBleF 5 i]; dsimp only; rw [hSub 6 i]; exact chunkListGet_eq dflt r i)
  | e7 a b c d e f g r => rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | (dsimp only [CEnv.get, CEnv.toList, List.getD, List.getElem?_cons_succ]; rw [hBleF 6 i]; dsimp only; rw [hSub 7 i]; exact chunkListGet_eq dflt r i)

private def forceBv {w : Nat} {β : Type} (x : BitVec w) (cont : BitVec w → β) : β :=
  match x with
  | ⟨⟨0, h⟩⟩ => cont ⟨⟨0, h⟩⟩
  | ⟨⟨m + 1, h⟩⟩ => cont ⟨⟨m + 1, h⟩⟩

private theorem forceBv_eq {w : Nat} {β : Type} (x : BitVec w) (cont : BitVec w → β) :
    forceBv x cont = cont x := by
  rcases x with ⟨⟨_ | _, _⟩⟩ <;> rfl

private def forceBool {β : Type} (b : Bool) (cont : Bool → β) : β :=
  match b with | true => cont true | false => cont false

private theorem forceBool_eq {β : Type} (b : Bool) (cont : Bool → β) :
    forceBool b cont = cont b := by
  cases b <;> rfl

private def bv64OfNatFast (n : Nat) : BitVec 64 :=
  if h : Nat.blt n 18446744073709551616 then ⟨⟨n, Nat.blt_eq.mp h⟩⟩
  else BitVec.ofNat 64 (Nat.land n 18446744073709551615)

private theorem bv64OfNatFast_eq (n : Nat) : bv64OfNatFast n = BitVec.ofNat 64 n := by
  dsimp only [bv64OfNatFast]; split
  · rename_i h; have hlt : n < 2 ^ 64 := Nat.blt_eq.mp h
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_ofFin, Nat.mod_eq_of_lt hlt]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, show Nat.land n 18446744073709551615 = n % 2 ^ 64 from Nat.and_two_pow_sub_one_eq_mod n 64, Nat.mod_mod]

private def bv32OfNatFast (n : Nat) : BitVec 32 :=
  if h : Nat.blt n 4294967296 then ⟨⟨n, Nat.blt_eq.mp h⟩⟩
  else BitVec.ofNat 32 (Nat.land n 4294967295)

private theorem bv32OfNatFast_eq (n : Nat) : bv32OfNatFast n = BitVec.ofNat 32 n := by
  dsimp only [bv32OfNatFast]; split
  · rename_i h; have hlt : n < 2 ^ 32 := Nat.blt_eq.mp h
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_ofFin, Nat.mod_eq_of_lt hlt]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, show Nat.land n 4294967295 = n % 2 ^ 32 from Nat.and_two_pow_sub_one_eq_mod n 32, Nat.mod_mod]

private def bv16OfNatFast (n : Nat) : BitVec 16 :=
  if h : Nat.blt n 65536 then ⟨⟨n, Nat.blt_eq.mp h⟩⟩
  else BitVec.ofNat 16 (Nat.land n 65535)

private theorem bv16OfNatFast_eq (n : Nat) : bv16OfNatFast n = BitVec.ofNat 16 n := by
  dsimp only [bv16OfNatFast]; split
  · rename_i h; have hlt : n < 2 ^ 16 := Nat.blt_eq.mp h
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_ofFin, Nat.mod_eq_of_lt hlt]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, show Nat.land n 65535 = n % 2 ^ 16 from Nat.and_two_pow_sub_one_eq_mod n 16, Nat.mod_mod]

private theorem bv_and_eq {w : Nat} (x y : BitVec w) :
    BitVec.ofNat w (Nat.land x.toFin.val y.toFin.val) = x &&& y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_and]
  exact Nat.mod_eq_of_lt (Nat.and_lt_two_pow x.toFin.val y.isLt)

private theorem bv_or_eq {w : Nat} (x y : BitVec w) :
    BitVec.ofNat w (Nat.lor x.toFin.val y.toFin.val) = x ||| y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_or]
  exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow x.isLt y.isLt)

private def pForceK {β : Type} (v : PVal) (cont : PVal → β) : β :=
  match v with
  | .any => cont .any
  | .ptr b o => forceNat o fun o' => cont (.ptr b o')
  | .ro s o => forceNat o fun o' => cont (.ro s o')
  | .roPage s o => forceNat o fun o' => cont (.roPage s o')
  | .roPageOff s o => forceNat o fun o' => cont (.roPageOff s o')
  | .val (.int w x) => forceBv x fun x' => cont (.val (.int w x'))
  | .val (.bool b) => forceBool b fun b' => cont (.val (.bool b'))
  | .val (.v128 x) => forceBv x fun x' => cont (.val (.v128 x'))

private theorem pForceK_eq {β : Type} (v : PVal) (cont : PVal → β) : pForceK v cont = cont v := by
  cases v with
  | val x => cases x <;> simp only [pForceK, forceBv_eq, forceBool_eq]
  | _ => simp only [pForceK, forceNat_eq]

private def pPushK {β : Type} (fe : CEnv PVal) (v : PVal) (cont : CEnv PVal → β) : β :=
  pForceK v fun v' =>
    match fe with
    | .e0 r => cont (.e1 v' r)
    | .e1 a r => cont (.e2 v' a r)
    | .e2 a b r => cont (.e3 v' a b r)
    | .e3 a b c r => cont (.e4 v' a b c r)
    | .e4 a b c d r => cont (.e5 v' a b c d r)
    | .e5 a b c d e r => cont (.e6 v' a b c d e r)
    | .e6 a b c d e f r => cont (.e7 v' a b c d e f r)
    | .e7 a b c d e f g r => cont (.e0 (.mk v' a b c d e f g :: r))

private theorem pPushK_eq {β : Type} (fe : CEnv PVal) (v : PVal) (cont : CEnv PVal → β) :
    pPushK fe v cont = cont (fe.push v) := by
  dsimp only [pPushK]; rw [pForceK_eq]; cases fe <;> rfl

private def pPushAnyK {β : Type} (fe : CEnv PVal) (cont : CEnv PVal → β) : β :=
  match fe with
  | .e0 r => cont (.e1 .any r)
  | .e1 a r => cont (.e2 .any a r)
  | .e2 a b r => cont (.e3 .any a b r)
  | .e3 a b c r => cont (.e4 .any a b c r)
  | .e4 a b c d r => cont (.e5 .any a b c d r)
  | .e5 a b c d e r => cont (.e6 .any a b c d e r)
  | .e6 a b c d e f r => cont (.e7 .any a b c d e f r)
  | .e7 a b c d e f g r => cont (.e0 (.mk .any a b c d e f g :: r))

private theorem pPushAnyK_eq {β : Type} (fe : CEnv PVal) (cont : CEnv PVal → β) :
    pPushAnyK fe cont = cont (fe.push .any) := by
  cases fe <;> rfl

private def pPushList (fe : CEnv PVal) : List PVal → CEnv PVal
  | [] => fe | v :: vs => pPushList (fe.push v) vs

private def pPushListK {β : Type} (fe : CEnv PVal) : List PVal → (CEnv PVal → β) → β
  | [], cont => cont fe | v :: vs, cont => pPushK fe v fun fe' => pPushListK fe' vs cont

private theorem pPushListK_eq {β : Type} : ∀ (fe : CEnv PVal) (vs : List PVal) (cont : CEnv PVal → β),
    pPushListK fe vs cont = cont (pPushList fe vs)
  | _, [], _ => rfl
  | fe, v :: vs, cont => by simp only [pPushListK, pPushK_eq, pPushList, pPushListK_eq]

private theorem CEnv.toList_pushList : ∀ (fe : CEnv PVal) (vs : List PVal),
    (pPushList fe vs).toList = vs.reverse ++ fe.toList
  | _, [] => rfl
  | fe, v :: vs => by simp [pPushList, CEnv.toList_pushList, CEnv.toList_push]

private def pOfArgsAux : List PVal → List (Chunk8 PVal) → CEnv PVal
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, acc =>
      pForceK a0 fun b0 => pForceK a1 fun b1 => pForceK a2 fun b2 => pForceK a3 fun b3 =>
      pForceK a4 fun b4 => pForceK a5 fun b5 => pForceK a6 fun b6 => pForceK a7 fun b7 =>
      pOfArgsAux rest (.mk b7 b6 b5 b4 b3 b2 b1 b0 :: acc)
  | [a0, a1, a2, a3, a4, a5, a6], acc =>
      pForceK a0 fun b0 => pForceK a1 fun b1 => pForceK a2 fun b2 => pForceK a3 fun b3 =>
      pForceK a4 fun b4 => pForceK a5 fun b5 => pForceK a6 fun b6 => .e7 b6 b5 b4 b3 b2 b1 b0 acc
  | [a0, a1, a2, a3, a4, a5], acc =>
      pForceK a0 fun b0 => pForceK a1 fun b1 => pForceK a2 fun b2 => pForceK a3 fun b3 =>
      pForceK a4 fun b4 => pForceK a5 fun b5 => .e6 b5 b4 b3 b2 b1 b0 acc
  | [a0, a1, a2, a3, a4], acc =>
      pForceK a0 fun b0 => pForceK a1 fun b1 => pForceK a2 fun b2 => pForceK a3 fun b3 =>
      pForceK a4 fun b4 => .e5 b4 b3 b2 b1 b0 acc
  | [a0, a1, a2, a3], acc =>
      pForceK a0 fun b0 => pForceK a1 fun b1 => pForceK a2 fun b2 => pForceK a3 fun b3 => .e4 b3 b2 b1 b0 acc
  | [a0, a1, a2], acc => pForceK a0 fun b0 => pForceK a1 fun b1 => pForceK a2 fun b2 => .e3 b2 b1 b0 acc
  | [a0, a1], acc => pForceK a0 fun b0 => pForceK a1 fun b1 => .e2 b1 b0 acc
  | [a0], acc => pForceK a0 fun b0 => .e1 b0 acc
  | [], acc => .e0 acc

private theorem pOfArgsAux_toList : ∀ (args : List PVal) (acc : List (Chunk8 PVal)),
    (pOfArgsAux args acc).toList = args.reverse ++ chunkListToList acc
  | [], _ => rfl
  | [_], _ => by simp [pOfArgsAux, pForceK_eq, CEnv.toList]
  | [_, _], _ => by simp [pOfArgsAux, pForceK_eq, CEnv.toList]
  | [_, _, _], _ => by simp [pOfArgsAux, pForceK_eq, CEnv.toList]
  | [_, _, _, _], _ => by simp [pOfArgsAux, pForceK_eq, CEnv.toList]
  | [_, _, _, _, _], _ => by simp [pOfArgsAux, pForceK_eq, CEnv.toList]
  | [_, _, _, _, _, _], _ => by simp [pOfArgsAux, pForceK_eq, CEnv.toList]
  | [_, _, _, _, _, _, _], _ => by simp [pOfArgsAux, pForceK_eq, CEnv.toList]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest, acc => by
      simp only [pOfArgsAux, pForceK_eq, pOfArgsAux_toList, chunkListToList, Chunk8.toList, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

private def pOfArgs (args : List PVal) : CEnv PVal := pOfArgsAux args []

private theorem pOfArgs_toList (args : List PVal) : (pOfArgs args).toList = args.reverse := by
  simp [pOfArgs, pOfArgsAux_toList, chunkListToList]
private def pStrict {β : Type} (pv : PVal) (k : PVal → β) : β :=
  match pv with | .ptr b o => forceNat o fun o' => k (.ptr b o') | .ro s o => forceNat o fun o' => k (.ro s o') | x => k x
private theorem pStrict_eq {β : Type} (pv : PVal) (k : PVal → β) : pStrict pv k = k pv := by cases pv <;> simp only [pStrict, forceNat_eq]

private def pEvalAdd64 (a b : PVal) : PVal :=
  match a with
  | .ptr bx o => match b with | .val (.int .w64 k) => .ptr bx (add64Mod o k.toFin.val) | _ => .any
  | .ro s o => match b with | .val (.int .w64 k) => .ro s (add64Mod o k.toFin.val) | _ => .any
  | .roPage s o => match b with | .roPageOff s' o' => if Nat.beq s s' && Nat.beq o o' then .ro s o else .any | _ => .any
  | .roPageOff s' o' => match b with | .roPage s o => if Nat.beq s s' && Nat.beq o o' then .ro s o else .any | _ => .any
  | .val (.int .w64 x) => match b with
      | .val (.int .w64 y) => .val (.int .w64 (bv64OfNatFast (add64Mod x.toFin.val y.toFin.val)))
      | .ptr bx o => .ptr bx (add64Mod o x.toFin.val) | .ro s o => .ro s (add64Mod o x.toFin.val) | _ => .any
  | _ => .any
private def pEvalAnd64 (a b : PVal) : PVal :=
  match a with
  | .ro s o => match b with | .val (.int .w64 k) => if Nat.beq k.toFin.val 18446744073709547520 then .roPage s o else if Nat.beq k.toFin.val 4095 then .roPageOff s o else .any | _ => .any
  | .val (.int .w64 x) => match b with | .val (.int .w64 y) => .val (.int .w64 (bv64OfNatFast (Nat.land x.toFin.val y.toFin.val))) | _ => .any
  | _ => .any
private def pEvalSub64 (a b : PVal) : PVal :=
  match a with
  | .val (.int .w64 x) => match b with | .val (.int .w64 y) => .val (.int .w64 (bv64OfNatFast (subMod 18446744073709551616 x.toFin.val y.toFin.val))) | _ => .any
  | .ptr bx o => match b with | .val (.int .w64 k) => if Nat.ble k.toFin.val o then .ptr bx (Nat.sub o k.toFin.val) else .any | _ => .any
  | _ => .any
private def pEvalOr64 (a b : PVal) : PVal :=
  match a with
  | .ptr bx o => match b with
      | .val (.int .w64 k) => match Nat.beq k.toFin.val 0 with | true => .ptr bx o | false => match bx with | 0 => if Nat.beq (Nat.land o 15) 0 && Nat.blt k.toFin.val 16 then .ptr 0 (Nat.add o k.toFin.val) else .any | _ => .any
      | _ => .any
  | .ro s o => match b with | .val (.int .w64 k) => if Nat.beq k.toFin.val 0 then .ro s o else .any | _ => .any
  | .val (.int .w64 x) => match b with
      | .val (.int .w64 y) => .val (.int .w64 (bv64OfNatFast (Nat.lor x.toFin.val y.toFin.val)))
      | .ptr bx o => match Nat.beq x.toFin.val 0 with | true => .ptr bx o | false => match bx with | 0 => if Nat.beq (Nat.land o 15) 0 && Nat.blt x.toFin.val 16 then .ptr 0 (Nat.add o x.toFin.val) else .any | _ => .any
      | .ro s o => if Nat.beq x.toFin.val 0 then .ro s o else .any | _ => .any
  | _ => .any
private def pEvalEq64 (isNe : Bool) (a b : PVal) : PVal :=
  match a with
  | .val (.int .w64 x) => match b with | .val (.int .w64 y) => .val (.bool (if isNe then !(Nat.beq x.toFin.val y.toFin.val) else Nat.beq x.toFin.val y.toFin.val)) | _ => .any
  | .ptr b1 o1 => match b with
      | .ptr b2 o2 => if Nat.beq b1 b2 && Nat.blt o1 18446744073709551616 && Nat.blt o2 18446744073709551616 then .val (.bool (if isNe then !(Nat.beq o1 o2) else Nat.beq o1 o2)) else .any
      | _ => .any
  | _ => .any
private def pEvalVal2 (op : ProofLib.V4.CorePureOp) (a b : PVal) : PVal :=
  match a with | .val va => (match b with | .val vb => .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 op [va, vb]) | _ => .any) | _ => .any
private def pEvalPure (fe : CEnv PVal) (op : ProofLib.V4.CorePureOp) (av : List VarId) : PVal :=
  match op with
  | .allocaAddr 0 (.ofNat n) => .ptr 0 n | .const w v => .val (.int w v) | .constBool b => .val (.bool b) | .const128 v => .val (.v128 v) | .tlsBase => .val (.int .w64 0#64) | .ovf _ _ => .any
  | .symAddr s (.ofNat n) => match s with | 6 => .ro 6 (add64Mod 0 n) | 8 => .ro 6 (add64Mod 134 n) | 10 => .ro 6 (add64Mod 248 n) | 12 => .ro 6 (add64Mod 124 n) | _ => .ro s (add64Mod 0 n)
  | .bin bop w => match av with
      | [v1, v2] => match bop with
          | .add => match w with | .w64 => pEvalAdd64 (fe.get .any v1) (fe.get .any v2) | _ => pEvalVal2 (.bin .add w) (fe.get .any v1) (fe.get .any v2)
          | .sub => match w with
              | .w64 => pEvalSub64 (fe.get .any v1) (fe.get .any v2)
              | .w32 => match fe.get .any v1 with | .val (.int .w32 x) => (match fe.get .any v2 with | .val (.int .w32 y) => .val (.int .w32 (bv32OfNatFast (subMod 4294967296 x.toFin.val y.toFin.val))) | _ => .any) | _ => .any
              | _ => pEvalVal2 (.bin .sub w) (fe.get .any v1) (fe.get .any v2)
          | .or => match w with
              | .w64 => pEvalOr64 (fe.get .any v1) (fe.get .any v2)
              | .w32 => match fe.get .any v1 with | .val (.int .w32 x) => (match fe.get .any v2 with | .val (.int .w32 y) => .val (.int .w32 (bv32OfNatFast (Nat.lor x.toFin.val y.toFin.val))) | _ => .any) | _ => .any
              | _ => pEvalVal2 (.bin .or w) (fe.get .any v1) (fe.get .any v2)
          | .and => match w with | .w64 => pEvalAnd64 (fe.get .any v1) (fe.get .any v2) | _ => pEvalVal2 (.bin .and w) (fe.get .any v1) (fe.get .any v2)
          | _ => pEvalVal2 (.bin bop w) (fe.get .any v1) (fe.get .any v2)
      | _ => .any
  | .zext w1 w2 => match w2 with
      | .w64 => match w1 with
          | .w32 => match av with | [v1] => (match fe.get .any v1 with | .val (.int .w32 x) => .val (.int .w64 (bv64OfNatFast x.toFin.val)) | _ => .any) | _ => .any
          | .w16 => match av with | [v1] => (match fe.get .any v1 with | .val (.int .w16 x) => .val (.int .w64 (bv64OfNatFast x.toFin.val)) | _ => .any) | _ => .any
          | .w8 => match av with | [v1] => (match fe.get .any v1 with | .val (.int .w8 x) => .val (.int .w64 (bv64OfNatFast x.toFin.val)) | _ => .any) | _ => .any
          | .w64 => match av with | [v1] => (match fe.get .any v1 with | .val va => .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.zext .w64 .w64) [va]) | _ => .any) | _ => .any
      | _ => .any
  | .trunc w1 w2 => match w1, w2 with
      | .w64, .w32 => match av with | [v1] => (match fe.get .any v1 with | .val (.int .w64 x) => .val (.int .w32 (bv32OfNatFast (Nat.land x.toFin.val 4294967295))) | _ => .any) | _ => .any
      | _, _ => .any
  | .cmp pred w => match pred with
      | .slt | .uge => .any
      | .eq => match av with
          | [v1, v2] => match w with
              | .w64 => pEvalEq64 false (fe.get .any v1) (fe.get .any v2)
              | .w32 => match fe.get .any v1 with | .val (.int .w32 x) => (match fe.get .any v2 with | .val (.int .w32 y) => .val (.bool (Nat.beq x.toFin.val y.toFin.val)) | _ => .any) | _ => .any
              | _ => pEvalVal2 (.cmp .eq w) (fe.get .any v1) (fe.get .any v2)
          | _ => .any
      | .ne => match av with | [v1, v2] => (match w with | .w64 => pEvalEq64 true (fe.get .any v1) (fe.get .any v2) | _ => pEvalVal2 (.cmp .ne w) (fe.get .any v1) (fe.get .any v2)) | _ => .any
      | _ => match av with | [v1, v2] => pEvalVal2 (.cmp pred w) (fe.get .any v1) (fe.get .any v2) | _ => .any
  | .boolNot => match av with | [v1] => (match fe.get .any v1 with | .val (.bool b) => .val (.bool (!b)) | _ => .any) | _ => .any
  | .select ty => match av with | [vc, vx, vy] => (match fe.get .any vc with | .val (.bool c) => let r := if c then fe.get .any vx else fe.get .any vy; if gValHasTy ty r.toGVal then r else .any | _ => .any) | _ => .any
  | _ => .any

private theorem pEvalPure_sound {ctx : GCtx} {ab : AllocaId → BitVec 64}
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0)
    (fe : CEnv PVal) (op : ProofLib.V4.CorePureOp) (av : List VarId) (args : List Val)
    (hm : List.Forall₂ (GVal.Matches ctx) (av.map fun v => (fe.get .any v).toGVal) args) :
    (pEvalPure fe op av).toGVal.Matches ctx (evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 op args) := by
  have hPtrAdd : ∀ (base : BitVec 64) (o : Nat) (k : BitVec 64), base + BitVec.ofNat 64 (add64Mod o k.toFin.val) = base + BitVec.ofNat 64 o + k := fun base o k => by
    rw [add64Mod_eq, show k.toFin.val = k.toNat from rfl, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_add, Nat.mod_mod, Nat.mod_add_mod]
  have hVal2 : ∀ (op' : CorePureOp), (∀ vs, evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 op' vs = evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 op' vs) →
      ∀ {a b va vb}, a.toGVal.Matches ctx va → b.toGVal.Matches ctx vb → (pEvalVal2 op' a b).toGVal.Matches ctx (evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 op' [va, vb]) := fun op' hInd a b va vb h1 h2 => by
    cases a with
    | val xa => cases b with | val xb => dsimp only [pEvalVal2, PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; exact hInd _ | _ => trivial
    | _ => trivial
  have hEqPtr : ∀ (b : BitVec 64) (o1 o2 : Nat), o1 < 2 ^ 64 → o2 < 2 ^ 64 → (b + BitVec.ofNat 64 o1 = b + BitVec.ofNat 64 o2 ↔ o1 = o2) := fun b o1 o2 h1 h2 =>
    ⟨fun h => by have h' : BitVec.ofNat 64 o1 = BitVec.ofNat 64 o2 := by bv_omega
                 have ht := congrArg BitVec.toNat h'; simp only [BitVec.toNat_ofNat] at ht; rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at ht, fun h => by rw [h]⟩
  have hOrPtr : ∀ (bx o : Nat) (k : BitVec 64) (p : BitVec 64), p = gBases ctx bx + BitVec.ofNat 64 o →
      (match Nat.beq k.toFin.val 0 with | true => PVal.ptr bx o | false => match bx with | 0 => if Nat.beq (Nat.land o 15) 0 && Nat.blt k.toFin.val 16 then .ptr 0 (Nat.add o k.toFin.val) else .any | _ => .any).toGVal.Matches ctx (.int .w64 (p ||| k)) := by
    intro bx o k p hp; subst hp
    cases hk0 : Nat.beq k.toFin.val 0 with
    | true => have hkZ : k = 0#64 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.beq_eq.mp hk0)); subst hkZ; exact congrArg (Val.int .w64) BitVec.or_zero
    | false => cases bx with | succ _ => trivial | zero =>
        dsimp only; by_cases hc : (Nat.beq (Nat.land o 15) 0 && Nat.blt k.toFin.val 16) = true
        · simp only [hc, ↓reduceIte]; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, show Nat.land o 15 = o % 16 from Nat.and_two_pow_sub_one_eq_mod o 4] at hc; exact congrArg (Val.int .w64) (bv64_align16_or hAlign hc.1 hc.2)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; trivial
  have hAdd64 : ∀ {a b va vb}, a.toGVal.Matches ctx va → b.toGVal.Matches ctx vb →
      (pEvalAdd64 a b).toGVal.Matches ctx (evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 (.bin .add .w64) [va, vb]) := by
    intro a b va vb h1 h2; dsimp only [pEvalAdd64]; split
    · split <;> [ (rename_i _ _ k; dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; exact congrArg (Val.int .w64) (hPtrAdd _ _ k).symm); trivial ]
    · split <;> [ (rename_i _ _ k; dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; exact congrArg (Val.int .w64) (hPtrAdd _ _ k).symm); trivial ]
    · rename_i s o; split <;> [ (rename_i s' o'; by_cases hc : (Nat.beq s s' && Nat.beq o o') = true <;> [ (simp only [hc, ↓reduceIte]; simp only [Bool.and_eq_true, Nat.beq_eq] at hc; rcases hc with ⟨rfl, rfl⟩; dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; exact congrArg (Val.int .w64) (bv64_page_add_off _)); (simp only [hc, Bool.false_eq_true, ↓reduceIte]; trivial) ]); trivial ]
    · rename_i s' o'; split <;> [ (rename_i s o; by_cases hc : (Nat.beq s s' && Nat.beq o o') = true <;> [ (simp only [hc, ↓reduceIte]; simp only [Bool.and_eq_true, Nat.beq_eq] at hc; rcases hc with ⟨rfl, rfl⟩; dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; exact congrArg (Val.int .w64) ((BitVec.add_comm _ _).trans (bv64_page_add_off _))); (simp only [hc, Bool.false_eq_true, ↓reduceIte]; trivial) ]); trivial ]
    · rename_i x; split
      · rename_i y; dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; rw [bv64OfNatFast_eq]; exact congrArg (Val.int .w64) (bv_ofNat_add64Mod x y).symm
      · dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; exact congrArg (Val.int .w64) ((BitVec.add_comm _ _).trans (hPtrAdd _ _ x).symm)
      · dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; exact congrArg (Val.int .w64) ((BitVec.add_comm _ _).trans (hPtrAdd _ _ x).symm)
      · trivial
    · trivial
  have hSub64 : ∀ {a b va vb}, a.toGVal.Matches ctx va → b.toGVal.Matches ctx vb →
      (pEvalSub64 a b).toGVal.Matches ctx (evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 (.bin .sub .w64) [va, vb]) := by
    intro a b va vb h1 h2; dsimp only [pEvalSub64]; split
    · rename_i x; split <;> [ (rename_i y; dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; rw [bv64OfNatFast_eq]; exact congrArg (Val.int .w64) (bv_ofNat_subMod x y).symm); trivial ]
    · rename_i bx o; split <;> [ (rename_i k; by_cases hle : Nat.ble k.toFin.val o = true <;> [ (simp only [hle, ↓reduceIte]; have hle' := Nat.ble_eq.mp hle; dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; have hBv : BitVec.ofNat 64 (o - k.toFin.val) + k = BitVec.ofNat 64 o := BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; change ((o - k.toFin.val) % 2 ^ 64 + k.toFin.val) % 2 ^ 64 = o % 2 ^ 64; rw [Nat.mod_add_mod, Nat.sub_add_cancel hle']); exact congrArg (Val.int .w64) (show gBases ctx bx + BitVec.ofNat 64 o - k = gBases ctx bx + BitVec.ofNat 64 (o - k.toFin.val) by bv_omega)); (simp only [hle, Bool.false_eq_true, ↓reduceIte]; trivial) ]); trivial ]
    · trivial
  have hOr64 : ∀ {a b va vb}, a.toGVal.Matches ctx va → b.toGVal.Matches ctx vb →
      (pEvalOr64 a b).toGVal.Matches ctx (evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 (.bin .or .w64) [va, vb]) := by
    intro a b va vb h1 h2; dsimp only [pEvalOr64]; split
    · rename_i bx o; split <;> [ (rename_i k; dsimp only [PVal.toGVal, GVal.Matches] at h1 h2; subst h1; subst h2; exact hOrPtr bx o k _ rfl); trivial ]
    · rename_i s o; split <;> [ (rename_i k; by_cases hk0 : Nat.beq k.toFin.val 0 = true <;> [ (simp only [hk0, ↓reduceIte]; have hkZ : k = 0#64 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.beq_eq.mp hk0)); subst hkZ; dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; exact congrArg (Val.int .w64) BitVec.or_zero); (simp only [hk0, Bool.false_eq_true, ↓reduceIte]; trivial) ]); trivial ]
    · rename_i x; split
      · rename_i y; dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; rw [bv64OfNatFast_eq, bv_or_eq]; rfl
      · rename_i bx o; dsimp only [PVal.toGVal, GVal.Matches] at h1 h2; subst h1; subst h2; change GVal.Matches ctx _ (.int .w64 (x ||| _)); rw [BitVec.or_comm]; exact hOrPtr bx o x _ rfl
      · by_cases hk0 : Nat.beq x.toFin.val 0 = true <;> [ (simp only [hk0, ↓reduceIte]; have hkZ : x = 0#64 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.beq_eq.mp hk0)); subst hkZ; dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; exact congrArg (Val.int .w64) BitVec.zero_or); (simp only [hk0, Bool.false_eq_true, ↓reduceIte]; trivial) ]
      · trivial
    · trivial
  have hAnd64 : ∀ {a b va vb}, a.toGVal.Matches ctx va → b.toGVal.Matches ctx vb →
      (pEvalAnd64 a b).toGVal.Matches ctx (evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 (.bin .and .w64) [va, vb]) := by
    intro a b va vb h1 h2; dsimp only [pEvalAnd64]; split
    · rename_i s o; split <;> [ (rename_i k; by_cases h1k : Nat.beq k.toFin.val 18446744073709547520 = true <;> [ (simp only [h1k, ↓reduceIte]; have hk : k = 0xfffffffffffff000#64 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.beq_eq.mp h1k)); subst hk; dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; rfl); (simp only [h1k, Bool.false_eq_true, ↓reduceIte]; by_cases h2k : Nat.beq k.toFin.val 4095 = true <;> [ (simp only [h2k, ↓reduceIte]; have hk : k = 0xfff#64 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.beq_eq.mp h2k)); subst hk; dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; rfl); (simp only [h2k, Bool.false_eq_true, ↓reduceIte]; trivial) ]) ]); trivial ]
    · rename_i x; split <;> [ (rename_i y; dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; rw [bv64OfNatFast_eq, bv_and_eq]; rfl); trivial ]
    · trivial
  have hEq64 : ∀ (isNe : Bool) {a b va vb}, a.toGVal.Matches ctx va → b.toGVal.Matches ctx vb →
      (pEvalEq64 isNe a b).toGVal.Matches ctx (evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 (.cmp (if isNe then .ne else .eq) .w64) [va, vb]) := by
    intro isNe a b va vb h1 h2; dsimp only [pEvalEq64]; split
    · split <;> [ (dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; cases isNe <;> rfl); trivial ]
    · rename_i b1 o1; split
      · rename_i b2 o2
        by_cases hc : (Nat.beq b1 b2 && Nat.blt o1 18446744073709551616 && Nat.blt o2 18446744073709551616) = true
        · simp only [hc, ↓reduceIte]; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc; rcases hc with ⟨⟨rfl, ho1⟩, ho2⟩
          dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2
          have hFalse : ∀ (h : o1 ≠ o2), (gBases ctx b1 + BitVec.ofNat 64 o1 == gBases ctx b1 + BitVec.ofNat 64 o2) = false ∧ Nat.beq o1 o2 = false := fun h =>
            ⟨beq_false_of_ne (mt (hEqPtr (gBases ctx b1) o1 o2 ho1 ho2).mp h), by cases hb : Nat.beq o1 o2 <;> [rfl; exact absurd (Nat.beq_eq.mp hb) h]⟩
          cases isNe with
          | false => change Val.bool (gBases ctx b1 + BitVec.ofNat 64 o1 == gBases ctx b1 + BitVec.ofNat 64 o2) = Val.bool (Nat.beq o1 o2); congr 1; by_cases h : o1 = o2 <;> [ (subst h; simp); (have ⟨h1', h2'⟩ := hFalse h; rw [h1', h2']) ]
          | true => change Val.bool (gBases ctx b1 + BitVec.ofNat 64 o1 != gBases ctx b1 + BitVec.ofNat 64 o2) = Val.bool (!Nat.beq o1 o2); congr 1; by_cases h : o1 = o2 <;> [ (subst h; simp); (have ⟨h1', h2'⟩ := hFalse h; change (!(gBases ctx b1 + BitVec.ofNat 64 o1 == gBases ctx b1 + BitVec.ofNat 64 o2)) = _; rw [h1', h2']) ]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; trivial
      · trivial
    · trivial
  cases op with
  | const _ _ | constBool _ | const128 _ | tlsBase => rfl
  | ovf _ _ => trivial
  | allocaAddr aid off => cases aid with | succ _ => trivial | zero => cases off with | negSucc _ => trivial | ofNat n =>
      dsimp only [pEvalPure, PVal.toGVal, GVal.Matches, evalCorePureOp, gBases]; rw [hAb0, show Int.ofNat n = (n : Int) from rfl, BitVec.ofInt_natCast]; rfl
  | symAddr s off => cases off with | negSucc _ => trivial | ofNat n =>
      dsimp only [pEvalPure, evalCorePureOp]
      have hMod : ∀ (a b : Nat), BitVec.ofNat 64 (add64Mod a b) = BitVec.ofNat 64 a + BitVec.ofNat 64 b := fun a b => by
        rw [add64Mod_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]
      match s with
      | 8 => dsimp only [PVal.toGVal, GVal.Matches]; congr 1; rw [kyberDecRoBaseOff_sound ctx.pl (s := 8) (s0 := 6) (baseOff := 134) rfl, hMod, show Int.ofNat n = (n : Int) from rfl, BitVec.ofInt_natCast]; bv_omega
      | 10 => dsimp only [PVal.toGVal, GVal.Matches]; congr 1; rw [kyberDecRoBaseOff_sound ctx.pl (s := 10) (s0 := 6) (baseOff := 248) rfl, hMod, show Int.ofNat n = (n : Int) from rfl, BitVec.ofInt_natCast]; bv_omega
      | 12 => dsimp only [PVal.toGVal, GVal.Matches]; congr 1; rw [kyberDecRoBaseOff_sound ctx.pl (s := 12) (s0 := 6) (baseOff := 124) rfl, hMod, show Int.ofNat n = (n : Int) from rfl, BitVec.ofInt_natCast]; bv_omega
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 11 | _ + 13 => dsimp only [PVal.toGVal, GVal.Matches]; congr 1; rw [hMod, show Int.ofNat n = (n : Int) from rfl, BitVec.ofInt_natCast]; bv_omega
  | bin bop w =>
      rcases av with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩ <;> try trivial
      rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; dsimp only [pEvalPure] at *
      cases bop with
      | add => cases w with | w64 => exact hAdd64 h1 h2 | w8 | w16 | w32 => exact hVal2 _ (fun _ => rfl) h1 h2
      | sub => cases w with
          | w64 => exact hSub64 h1 h2
          | w32 =>
              cases ha : fe.get .any v1 with
              | val va' => cases va' with
                  | int wi x => cases wi with
                      | w32 => cases hb : fe.get .any v2 with
                          | val vb' => cases vb' with | int wj y => (cases wj with | w32 => rw [ha] at h1; rw [hb] at h2; dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; rw [bv32OfNatFast_eq]; exact congrArg (Val.int .w32) (bv_ofNat_subMod x y).symm | _ => trivial) | _ => trivial
                          | _ => trivial
                      | _ => trivial
                  | _ => trivial
              | _ => trivial
          | w8 | w16 => exact hVal2 _ (fun _ => rfl) h1 h2
      | or => cases w with
          | w64 => exact hOr64 h1 h2
          | w32 =>
              cases ha : fe.get .any v1 with
              | val va' => cases va' with
                  | int wi x => cases wi with
                      | w32 => cases hb : fe.get .any v2 with
                          | val vb' => cases vb' with | int wj y => (cases wj with | w32 => rw [ha] at h1; rw [hb] at h2; dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; rw [bv32OfNatFast_eq, bv_or_eq]; rfl | _ => trivial) | _ => trivial
                          | _ => trivial
                      | _ => trivial
                  | _ => trivial
              | _ => trivial
          | w8 | w16 => exact hVal2 _ (fun _ => rfl) h1 h2
      | and => cases w with | w64 => exact hAnd64 h1 h2 | w8 | w16 | w32 => exact hVal2 _ (fun _ => rfl) h1 h2
      | _ => exact hVal2 _ (fun _ => rfl) h1 h2
  | zext w1 w2 =>
      cases w2 with | w8 | w16 | w32 => trivial | w64 =>
      cases w1 with
      | w32 =>
          rcases av with _ | ⟨v1, _ | _⟩ <;> try trivial
          rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [pEvalPure] at *; cases ha : fe.get .any v1 with
          | val va' => cases va' with | int wi x => (cases wi with | w32 => rw [ha] at h1; dsimp only [PVal.toGVal, GVal.Matches] at h1 ⊢; subst h1; rw [bv64OfNatFast_eq]; exact congrArg (Val.int .w64) (by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]; rfl) | _ => trivial) | _ => trivial
          | _ => trivial
      | w16 =>
          rcases av with _ | ⟨v1, _ | _⟩ <;> try trivial
          rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [pEvalPure] at *; cases ha : fe.get .any v1 with
          | val va' => cases va' with | int wi x => (cases wi with | w16 => rw [ha] at h1; dsimp only [PVal.toGVal, GVal.Matches] at h1 ⊢; subst h1; rw [bv64OfNatFast_eq]; exact congrArg (Val.int .w64) (by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]; rfl) | _ => trivial) | _ => trivial
          | _ => trivial
      | w8 =>
          rcases av with _ | ⟨v1, _ | _⟩ <;> try trivial
          rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [pEvalPure] at *; cases ha : fe.get .any v1 with
          | val va' => cases va' with | int wi x => (cases wi with | w8 => rw [ha] at h1; dsimp only [PVal.toGVal, GVal.Matches] at h1 ⊢; subst h1; rw [bv64OfNatFast_eq]; exact congrArg (Val.int .w64) (by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]; rfl) | _ => trivial) | _ => trivial
          | _ => trivial
      | w64 =>
          rcases av with _ | ⟨v1, _ | _⟩ <;> try trivial
          rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [pEvalPure] at *; cases ha : fe.get .any v1 with | val va' => rw [ha] at h1; dsimp only [PVal.toGVal, GVal.Matches] at h1 ⊢; subst h1; rfl | _ => trivial
  | trunc w1 w2 =>
      cases w1 <;> cases w2 <;> try trivial
      rcases av with _ | ⟨v1, _ | _⟩ <;> try trivial
      rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [pEvalPure]; dsimp only at h1
      cases ha : fe.get .any v1 with
      | val va' => cases va' with | int wi x => (cases wi with | w64 => rw [ha] at h1; dsimp only [PVal.toGVal, GVal.Matches] at h1 ⊢; subst h1; rw [bv32OfNatFast_eq]; exact congrArg (Val.int .w32) (by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; change x.toFin.val % 2 ^ 32 = (x.toFin.val &&& (2 ^ 32 - 1)) % 2 ^ 32; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]) | _ => trivial) | _ => trivial
      | _ => trivial
  | cmp pred w =>
      cases pred with
      | slt | uge => trivial
      | eq =>
          rcases av with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩ <;> try trivial
          rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; dsimp only [pEvalPure]; dsimp only at h1 h2
          cases w with
          | w64 => exact hEq64 false h1 h2
          | w8 | w16 => exact hVal2 _ (fun _ => rfl) h1 h2
          | w32 => cases ha : fe.get .any v1 with
              | val va' => cases va' with
                  | int wi x => cases wi with
                      | w32 => cases hb : fe.get .any v2 with
                          | val vb' => cases vb' with | int wj y => (cases wj with | w32 => rw [ha] at h1; rw [hb] at h2; dsimp only [PVal.toGVal, GVal.Matches] at h1 h2 ⊢; subst h1; subst h2; rfl | _ => trivial) | _ => trivial
                          | _ => trivial
                      | _ => trivial
                  | _ => trivial
              | _ => trivial
      | ne =>
          rcases av with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩ <;> try trivial
          rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; dsimp only [pEvalPure]
          cases w with | w64 => exact hEq64 true h1 h2 | w8 | w16 | w32 => exact hVal2 _ (fun _ => rfl) h1 h2
      | _ =>
          rcases av with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩ <;> try trivial
          rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; exact hVal2 _ (fun _ => rfl) h1 h2
  | boolNot =>
      rcases av with _ | ⟨v1, _ | _⟩ <;> try trivial
      rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [pEvalPure]; dsimp only at h1
      cases ha : fe.get .any v1 with | val va' => (cases va' with | bool b => rw [ha] at h1; dsimp only [PVal.toGVal, GVal.Matches] at h1 ⊢; subst h1; rfl | _ => trivial) | _ => trivial
  | select ty =>
      rcases av with _ | ⟨vc, _ | ⟨vx, _ | ⟨vy, _ | _⟩⟩⟩ <;> try trivial
      rcases hm with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩; dsimp only [pEvalPure]
      cases hc : fe.get .any vc with
      | val va' => cases va' with
          | bool b =>
              dsimp only at h1 ⊢; rw [hc] at h1; dsimp only [PVal.toGVal, GVal.Matches] at h1; subst h1
              by_cases ht : gValHasTy ty (if b then fe.get .any vx else fe.get .any vy).toGVal = true
              · simp only [ht, ↓reduceIte]; cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢; have hty := gValHasTy_sound (by assumption) ht; simpa [evalCorePureOp, Val.asBool, List.getD, hty] using (by assumption : GVal.Matches ctx _ _))
              · simp only [ht, Bool.false_eq_true, ↓reduceIte]; trivial
          | _ => trivial
      | _ => trivial
  | _ => trivial

private abbrev PTrie := MlKemV5SymEngine.NatTrie PVal

private theorem nat_land7_p (n : Nat) : Nat.land n 7 = n % 8 :=
  Nat.and_two_pow_sub_one_eq_mod n 3
private theorem nat_shr3_p (n : Nat) : Nat.shiftRight n 3 = n / 8 :=
  Nat.shiftRight_eq_div_pow n 3
private theorem nat_shl3_p (n : Nat) : Nat.shiftLeft n 3 = 8 * n := by
  change n <<< 3 = 8 * n; rw [Nat.shiftLeft_eq]; omega
private theorem forceTrie_p {α β : Type} (t : MlKemV5SymEngine.NatTrie α) (k : MlKemV5SymEngine.NatTrie α → β) :
    MlKemV5RejKeccak.forceTrie t k = k t := by cases t <;> rfl

private def PTrieMatches (ctx : GCtx) (stack : List (BitVec 8)) (t : PTrie) : Prop :=
  ∀ q pv, t.get? q = some pv →
    8 * q + 8 ≤ 34800 ∧ pv.toGVal.Matches ctx (Val.decodeLE .w64 ((stack.drop (8 * q)).take 8))

private def pTrieLookup (off : Nat) (t : PTrie) : PVal :=
  match Nat.beq (Nat.land off 7) 0 with
  | true => match t.get? (Nat.shiftRight off 3) with | some v => v | none => .any
  | false => .any

private def pTrieMkNode (cur : Option PVal) (lo hi : PTrie) : PTrie :=
  match lo with
  | .empty =>
      match hi with
      | .empty => match cur with | none => .empty | some x => .node (some x) .empty .empty
      | .node a b c => .node cur .empty (.node a b c)
  | .node a b c =>
      match hi with
      | .empty => .node cur (.node a b c) .empty
      | .node d e f => .node cur (.node a b c) (.node d e f)

private def pTrieSetAux : Nat → PTrie → Nat → Option PVal → PTrie
  | 0, t, _, _ => t
  | fuel + 1, t, k, v =>
      match Nat.beq k 0 with
      | true =>
          match t with
          | .empty => match v with | none => .empty | some x => .node (some x) .empty .empty
          | .node _ lo hi => pTrieMkNode v lo hi
      | false =>
          let k' := Nat.sub k 1
          let next := Nat.shiftRight k' 1
          match t with
          | .empty =>
              match v with
              | none => .empty
              | some _ =>
                  match Nat.beq (Nat.land k' 1) 0 with
                  | true => pTrieMkNode none (pTrieSetAux fuel .empty next v) .empty
                  | false => pTrieMkNode none .empty (pTrieSetAux fuel .empty next v)
          | .node cur lo hi =>
              match Nat.beq (Nat.land k' 1) 0 with
              | true => pTrieMkNode cur (pTrieSetAux fuel lo next v) hi
              | false => pTrieMkNode cur lo (pTrieSetAux fuel hi next v)

private def pTrieSet (t : PTrie) (k : Nat) (v : Option PVal) : PTrie :=
  pTrieSetAux (Nat.add k 1) t k v

private theorem pTrieNode_get? (cur : Option PVal) (lo hi : PTrie) (p : Nat) :
    (NatTrie.node cur lo hi).get? p =
      if p = 0 then cur
      else if (p - 1) % 2 = 0 then lo.get? ((p - 1) / 2)
      else hi.get? ((p - 1) / 2) := by
  dsimp only [MlKemV5SymEngine.NatTrie.get?]
  rw [show Nat.sub p 1 = p - 1 from rfl,
      show Nat.land (p - 1) 1 = (p - 1) % 2 from Nat.and_two_pow_sub_one_eq_mod (p - 1) 1,
      show Nat.shiftRight (p - 1) 1 = (p - 1) / 2 from Nat.shiftRight_eq_div_pow (p - 1) 1]
  by_cases hp0 : p = 0
  · subst hp0; rfl
  · have hF : Nat.beq p 0 = false := by cases hb : Nat.beq p 0 <;> [rfl; exact absurd (Nat.beq_eq.mp hb) hp0]
    simp only [hF, hp0, ↓reduceIte]
    by_cases hm : (p - 1) % 2 = 0
    · simp [hm]
    · have hFm : Nat.beq ((p - 1) % 2) 0 = false := by cases hb : Nat.beq ((p - 1) % 2) 0 <;> [rfl; exact absurd (Nat.beq_eq.mp hb) hm]
      simp [hFm, hm]

private theorem get?_pTrieMkNode (cur : Option PVal) (lo hi : PTrie) (p : Nat) :
    (pTrieMkNode cur lo hi).get? p = (NatTrie.node cur lo hi).get? p := by
  cases lo <;> cases hi <;> cases cur <;> simp only [pTrieMkNode]
  rw [pTrieNode_get?, MlKemV5SymEngine.NatTrie.get?]; split_ifs <;> rfl

private theorem get?_pTrieSetAux :
    ∀ (fuel : Nat) (t : PTrie) (k p : Nat) (v : Option PVal), k < fuel →
      (pTrieSetAux fuel t k v).get? p = if p = k then v else t.get? p
  | 0, _, _, _, _, hk => by omega
  | fuel + 1, t, k, p, v, hk => by
      dsimp only [pTrieSetAux]
      by_cases hk0 : k = 0
      · subst hk0; dsimp only [Nat.beq]
        cases t with
        | empty =>
            cases v with
            | none => by_cases hp0 : p = 0 <;> simp [MlKemV5SymEngine.NatTrie.get?, hp0]
            | some x => rw [pTrieNode_get?]; split_ifs <;> rfl
        | node cur lo hi => rw [get?_pTrieMkNode, pTrieNode_get?, pTrieNode_get?]; by_cases hp0 : p = 0 <;> simp [hp0]
      · have hFk : Nat.beq k 0 = false := by cases hb : Nat.beq k 0 <;> [rfl; exact absurd (Nat.beq_eq.mp hb) hk0]
        simp only [hFk]
        rw [show Nat.sub k 1 = k - 1 from rfl,
            show Nat.land (k - 1) 1 = (k - 1) % 2 from Nat.and_two_pow_sub_one_eq_mod (k - 1) 1,
            show Nat.shiftRight (k - 1) 1 = (k - 1) / 2 from Nat.shiftRight_eq_div_pow (k - 1) 1]
        have hNextLt : (k - 1) / 2 < fuel := by omega
        have hstep : ∀ (cur : Option PVal) (lo hi : PTrie),
            (match Nat.beq ((k - 1) % 2) 0 with
             | true => pTrieMkNode cur (pTrieSetAux fuel lo ((k - 1) / 2) v) hi
             | false => pTrieMkNode cur lo (pTrieSetAux fuel hi ((k - 1) / 2) v)).get? p =
            if p = k then v else (NatTrie.node cur lo hi).get? p := fun cur lo hi => by
          by_cases hmk : (k - 1) % 2 = 0
          · simp only [hmk, Nat.beq_refl, get?_pTrieMkNode, pTrieNode_get?, get?_pTrieSetAux fuel lo _ _ _ hNextLt]
            split_ifs <;> first | rfl | omega
          · have hFm : Nat.beq ((k - 1) % 2) 0 = false := by cases hb : Nat.beq ((k - 1) % 2) 0 <;> [rfl; exact absurd (Nat.beq_eq.mp hb) hmk]
            simp only [hFm, get?_pTrieMkNode, pTrieNode_get?, get?_pTrieSetAux fuel hi _ _ _ hNextLt]
            split_ifs <;> first | rfl | omega
        cases t with
        | empty =>
            cases v with
            | none => by_cases hpk : p = k <;> simp [MlKemV5SymEngine.NatTrie.get?, hpk]
            | some x =>
                have h := hstep none .empty .empty
                rw [show (NatTrie.node none (.empty : PTrie) .empty).get? p = none by
                  rw [pTrieNode_get?]; split_ifs <;> rfl] at h
                exact h
        | node cur lo hi => exact hstep cur lo hi

private theorem get?_pTrieSet (t : PTrie) (k p : Nat) (v : Option PVal) :
    (pTrieSet t k v).get? p = if p = k then v else t.get? p :=
  get?_pTrieSetAux (Nat.add k 1) t k p v (Nat.lt_succ_self k)

private def pTrieClearW (t : PTrie) (off : Nat) (w : MemW) : PTrie :=
  let k0 := Nat.shiftRight off 3
  match w with
  | .w8 => pTrieSet t k0 none
  | .w16 | .w32 | .w64 =>
      let k1 := Nat.shiftRight (Nat.add off (Nat.sub w.bytes 1)) 3
      match Nat.beq k0 k1 with
      | true => pTrieSet t k0 none
      | false => MlKemV5RejKeccak.forceTrie (pTrieSet t k0 none) fun t1 => pTrieSet t1 k1 none
  | .w128 =>
      let k1 := Nat.add k0 1
      let k2 := Nat.shiftRight (Nat.add off 15) 3
      MlKemV5RejKeccak.forceTrie (pTrieSet t k0 none) fun t1 =>
        match Nat.beq k1 k2 with
        | true => pTrieSet t1 k1 none
        | false => MlKemV5RejKeccak.forceTrie (pTrieSet t1 k1 none) fun t2 => pTrieSet t2 k2 none

private def pTrieWrite64 (t : PTrie) (off : Nat) (pv : PVal) : PTrie :=
  match Nat.beq (Nat.land off 7) 0 with
  | true =>
      let k := Nat.shiftRight off 3
      match pv with
      | .ptr b o => pTrieSet t k (some (.ptr b o))
      | .ro s o => pTrieSet t k (some (.ro s o))
      | .roPage s o => pTrieSet t k (some (.roPage s o))
      | .roPageOff s o => pTrieSet t k (some (.roPageOff s o))
      | .val (.int .w64 x) => pTrieSet t k (some (.val (.int .w64 x)))
      | _ => pTrieSet t k none
  | false => pTrieClearW t off .w64

private def pTrieInvalidate (t : PTrie) (off len : Nat) : PTrie :=
  let endOff := Nat.add off len
  t.filterKey fun q =>
    let lo := Nat.shiftLeft q 3
    Nat.ble (Nat.add lo 8) off || Nat.ble endOff lo

private def pTrieOfSlotsAux : PSlots → PTrie → PTrie
  | [], t => t
  | (o, v) :: rest, t =>
      match Nat.beq (Nat.land o 7) 0 with
      | true => MlKemV5RejKeccak.forceTrie (pTrieSet t (Nat.shiftRight o 3) (some v)) fun t' => pTrieOfSlotsAux rest t'
      | false => pTrieOfSlotsAux rest t

private def pTrieOfSlots (sl : PSlots) : PTrie := pTrieOfSlotsAux sl .empty

private def pTrieSub (sub : PSlots) (sup : PTrie) : Bool :=
  sub.all fun (o, v) =>
    Nat.beq (Nat.land o 7) 0 &&
    match sup.get? (Nat.shiftRight o 3) with
    | some v' => pValBeq v v'
    | none => false

private def pTrieToGSlotsAux (step base : Nat) : PTrie → GSlots
  | .empty => []
  | .node v lo hi =>
      let rest := pTrieToGSlotsAux (2 * step) (base + step) lo ++
                  pTrieToGSlotsAux (2 * step) (base + 2 * step) hi
      match v with
      | none => rest
      | some pv => (8 * base, .w64, pv.toGVal) :: rest

private def pTrieToGSlots (t : PTrie) : GSlots := pTrieToGSlotsAux 1 0 t

private theorem gSlotsFind_append (off : Nat) (w : MemW) : ∀ (l1 l2 : GSlots),
    gSlotsFind off w (l1 ++ l2) = match gSlotsFind off w l1 with | some v => some v | none => gSlotsFind off w l2
  | [], _ => rfl
  | (o, w0, v) :: r, l2 => by
      dsimp only [List.cons_append, gSlotsFind]
      cases Nat.beq o off && memWBeq w0 w
      · exact gSlotsFind_append off w r l2
      · rfl

private theorem mem_pTrieToGSlotsAux :
    ∀ (t : PTrie) (step base : Nat) (s : GSlot),
      s ∈ pTrieToGSlotsAux step base t ↔
      ∃ q pv, t.get? q = some pv ∧ s = (8 * (base + step * q), .w64, pv.toGVal)
  | .empty, _, _, _ => Iff.intro (fun h => by cases h) (fun ⟨_, _, h, _⟩ => by cases h)
  | .node v lo hi, step, base, s => by
      have hRest : ∀ (x : GSlot),
          x ∈ pTrieToGSlotsAux (2 * step) (base + step) lo ++ pTrieToGSlotsAux (2 * step) (base + 2 * step) hi ↔
          ∃ q pv, (NatTrie.node none lo hi).get? q = some pv ∧ x = (8 * (base + step * q), .w64, pv.toGVal) := fun x => by
        rw [List.mem_append, mem_pTrieToGSlotsAux lo, mem_pTrieToGSlotsAux hi]
        constructor
        · rintro (⟨q', pv, hq, rfl⟩ | ⟨q', pv, hq, rfl⟩)
          · refine ⟨2 * q' + 1, pv, ?_, ?_⟩
            · dsimp only [NatTrie.get?]
              have h1 : Nat.beq (2 * q' + 1) 0 = false := rfl
              have h2 : Nat.sub (2 * q' + 1) 1 = 2 * q' := by change 2 * q' + 1 - 1 = 2 * q'; omega
              have h3 : Nat.beq (Nat.land (2 * q') 1) 0 = true := by
                rw [Nat.beq_eq, show Nat.land (2 * q') 1 = (2 * q') % 2 from by simp [Nat.and_one_is_mod]]; omega
              have h4 : Nat.shiftRight (2 * q') 1 = q' := by
                change (2 * q') >>> 1 = q'; rw [Nat.shiftRight_eq_div_pow]; omega
              rw [h1, h2, h3, h4]; exact hq
            · congr 2; rw [Nat.mul_add, Nat.mul_one, show 2 * step * q' = step * (2 * q') by rw [Nat.mul_comm 2 step, Nat.mul_assoc]]; omega
          · refine ⟨2 * q' + 2, pv, ?_, ?_⟩
            · dsimp only [NatTrie.get?]
              have h1 : Nat.beq (2 * q' + 2) 0 = false := rfl
              have h2 : Nat.sub (2 * q' + 2) 1 = 2 * q' + 1 := by change 2 * q' + 2 - 1 = 2 * q' + 1; omega
              have h3 : Nat.beq (Nat.land (2 * q' + 1) 1) 0 = false := by
                rw [Bool.eq_false_iff]; intro h; rw [Nat.beq_eq, show Nat.land (2 * q' + 1) 1 = (2 * q' + 1) % 2 from by simp [Nat.and_one_is_mod]] at h; omega
              have h4 : Nat.shiftRight (2 * q' + 1) 1 = q' := by
                change (2 * q' + 1) >>> 1 = q'; rw [Nat.shiftRight_eq_div_pow]; omega
              rw [h1, h2, h3, h4]; exact hq
            · congr 2; rw [Nat.mul_add, Nat.mul_comm step 2, show 2 * step * q' = step * (2 * q') by rw [Nat.mul_comm 2 step, Nat.mul_assoc]]; omega
        · rintro ⟨q, pv, hq, rfl⟩
          cases q with
          | zero => cases hq
          | succ m =>
              dsimp only [NatTrie.get?] at hq
              have hSub : Nat.sub (m + 1) 1 = m := by change m + 1 - 1 = m; omega
              rw [hSub] at hq
              have hMod : Nat.land m 1 = m % 2 := by simp [Nat.and_one_is_mod]
              have hDiv : Nat.shiftRight m 1 = m / 2 := by change m >>> 1 = m / 2; simpa using Nat.shiftRight_eq_div_pow m 1
              by_cases hm : m % 2 = 0
              · left; rw [show Nat.beq (Nat.land m 1) 0 = true from Nat.beq_eq.mpr (by omega), hDiv] at hq
                refine ⟨m / 2, pv, hq, ?_⟩
                congr 2; have hm2 : m = 2 * (m / 2) := by omega
                symm
                calc base + step + 2 * step * (m / 2)
                    = base + step + step * (2 * (m / 2)) := by rw [Nat.mul_comm 2 step, Nat.mul_assoc]
                  _ = base + step + step * m := by rw [← hm2]
                  _ = base + step * (m + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
              · right; rw [show Nat.beq (Nat.land m 1) 0 = false from Bool.eq_false_iff.mpr fun h => hm (by rw [← hMod]; exact Nat.beq_eq.mp h), hDiv] at hq
                refine ⟨m / 2, pv, hq, ?_⟩
                congr 2; have hm2 : m + 1 = 2 * (m / 2) + 2 := by omega
                rw [hm2, Nat.mul_add, Nat.mul_comm step 2, show 2 * step * (m / 2) = step * (2 * (m / 2)) by rw [Nat.mul_comm 2 step, Nat.mul_assoc]]; omega
      cases v with
      | none => exact hRest s
      | some pv0 =>
          dsimp only [pTrieToGSlotsAux]; rw [List.mem_cons, hRest s]
          constructor
          · rintro (rfl | ⟨q, pv, hq, rfl⟩)
            · exact ⟨0, pv0, rfl, by simp⟩
            · cases q with | zero => cases hq | succ m => exact ⟨m + 1, pv, hq, rfl⟩
          · rintro ⟨q, pv, hq, rfl⟩
            cases q with
            | zero => cases hq; exact Or.inl (by simp)
            | succ m => exact Or.inr ⟨m + 1, pv, hq, rfl⟩

private theorem gSlotsMatches_pTrieToGSlots_iff {ctx : GCtx} {stack : List (BitVec 8)} {t : PTrie} :
    GSlotsMatches ctx stack (pTrieToGSlots t) ↔ PTrieMatches ctx stack t := by
  constructor
  · intro h q pv hq; exact h (8 * q, .w64, pv.toGVal) ((mem_pTrieToGSlotsAux t 1 0 _).mpr ⟨q, pv, hq, by simp⟩)
  · intro h s hs; rcases (mem_pTrieToGSlotsAux t 1 0 s).mp hs with ⟨q, pv, hq, rfl⟩; simp only [Nat.one_mul, Nat.zero_add]; exact h q pv hq

private theorem gSlotsFind_some_mem {off : Nat} {w : MemW} {gv : GVal} :
    ∀ {l : GSlots}, gSlotsFind off w l = some gv → (off, w, gv) ∈ l
  | [], h => by cases h
  | (o, w0, v) :: rest, h => by
      dsimp only [gSlotsFind] at h
      cases hc : (Nat.beq o off && memWBeq w0 w) with
      | true =>
          rw [hc] at h; cases h; simp only [Bool.and_eq_true, Nat.beq_eq, memWBeq_eq_beq, beq_iff_eq] at hc
          rcases hc with ⟨rfl, rfl⟩; exact List.mem_cons_self
      | false =>
          rw [hc] at h; exact List.mem_cons_of_mem _ (gSlotsFind_some_mem h)

private theorem gSlotsFind_none_not_mem {off : Nat} {w : MemW} {gv : GVal} :
    ∀ {l : GSlots}, gSlotsFind off w l = none → (off, w, gv) ∉ l
  | [], _, hm => by cases hm
  | (o, w0, v) :: rest, h, hm => by
      dsimp only [gSlotsFind] at h
      cases hc : (Nat.beq o off && memWBeq w0 w) with
      | true => rw [hc] at h; cases h
      | false =>
          rw [hc] at h
          rcases List.mem_cons.mp hm with hEq | hTail
          · cases hEq; have : (Nat.beq off off && memWBeq w w) = true := by simp [memWBeq_eq_beq]
            rw [this] at hc; cases hc
          · exact gSlotsFind_none_not_mem h hTail

private theorem gSlotsFind_pTrieToGSlots (off : Nat) (t : PTrie) :
    gSlotsFind off .w64 (pTrieToGSlots t) =
      if off % 8 = 0 then (t.get? (off / 8)).map PVal.toGVal else none := by
  cases hf : gSlotsFind off .w64 (pTrieToGSlots t) with
  | some gv =>
      have hMem := gSlotsFind_some_mem hf
      rcases (mem_pTrieToGSlotsAux t 1 0 _).mp hMem with ⟨q, pv, hq, hEq⟩
      simp only [Nat.one_mul, Nat.zero_add, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, _, rfl⟩
      have hm : (8 * q) % 8 = 0 := by omega
      have hd : (8 * q) / 8 = q := by omega
      simp only [hm, hd, ↓reduceIte, hq, Option.map_some]
  | none =>
      by_cases hm : off % 8 = 0
      · simp only [hm, ↓reduceIte]
        cases hq : t.get? (off / 8) with
        | none => rfl
        | some pv =>
            exfalso; apply gSlotsFind_none_not_mem hf
            exact (mem_pTrieToGSlotsAux t 1 0 _).mpr ⟨off / 8, pv, hq, by simp only [Nat.one_mul, Nat.zero_add]; congr 1; omega⟩
      · simp only [hm, ↓reduceIte]

private theorem pTrieLookup_toG (off : Nat) (t : PTrie) :
    (pTrieLookup off t).toGVal = gSlotsLookupExact (pTrieToGSlots t) off .w64 := by
  dsimp only [pTrieLookup, gSlotsLookupExact]
  rw [gSlotsFind_pTrieToGSlots off t, nat_land7_p, nat_shr3_p]
  by_cases hm : off % 8 = 0
  · simp only [hm, ↓reduceIte]
    cases t.get? (off / 8) <;> rfl
  · simp only [show Nat.beq (off % 8) 0 = false from Bool.eq_false_iff.mpr fun h => hm (Nat.beq_eq.mp h), hm, ↓reduceIte]; rfl

private theorem pTrieClearW_get? {t : PTrie} {off q : Nat} {w : MemW} {pv : PVal}
    (h : (pTrieClearW t off w).get? q = some pv) :
    t.get? q = some pv ∧ (8 * q + 8 ≤ off ∨ off + w.bytes ≤ 8 * q) := by
  simp only [pTrieClearW, forceTrie_p] at h
  cases w with
  | w8 =>
      rw [get?_pTrieSet] at h; split at h; · cases h
      rename_i hne; rw [nat_shr3_p] at hne; exact ⟨h, by simp only [MemW.bytes]; omega⟩
  | w16 | w32 | w64 =>
      cases hEq : Nat.beq (Nat.shiftRight off 3) (Nat.shiftRight (Nat.add off (Nat.sub _ 1)) 3) <;>
        rw [hEq] at h <;> dsimp only at h
      · rw [get?_pTrieSet] at h; split at h; · cases h
        rename_i hnq1; rw [get?_pTrieSet] at h; split at h; · cases h
        rename_i hnq0; rw [nat_shr3_p] at hnq0 hnq1
        simp only [Nat.add_eq, Nat.sub_eq, MemW.bytes] at hnq0 hnq1 ⊢
        exact ⟨h, by omega⟩
      · rw [get?_pTrieSet] at h; split at h; · cases h
        rename_i hne; rw [Nat.beq_eq, nat_shr3_p, nat_shr3_p] at hEq; rw [nat_shr3_p] at hne
        simp only [Nat.add_eq, Nat.sub_eq, MemW.bytes] at hEq hne ⊢
        exact ⟨h, by omega⟩
  | w128 =>
      cases hEq : Nat.beq (Nat.add (Nat.shiftRight off 3) 1) (Nat.shiftRight (Nat.add off 15) 3) <;>
        rw [hEq] at h <;> dsimp only at h
      · rw [get?_pTrieSet] at h; split at h; · cases h
        rename_i hnq2; rw [get?_pTrieSet] at h; split at h; · cases h
        rename_i hnq1; rw [get?_pTrieSet] at h; split at h; · cases h
        rename_i hnq0; rw [nat_shr3_p] at hnq0 hnq1 hnq2
        simp only [Nat.add_eq, MemW.bytes] at hnq0 hnq1 hnq2 ⊢
        exact ⟨h, by omega⟩
      · rw [get?_pTrieSet] at h; split at h; · cases h
        rename_i hnq1; rw [get?_pTrieSet] at h; split at h; · cases h
        rename_i hnq0; rw [Nat.beq_eq, nat_shr3_p, nat_shr3_p] at hEq; rw [nat_shr3_p] at hnq0 hnq1
        simp only [Nat.add_eq, MemW.bytes] at hEq hnq0 hnq1 ⊢
        exact ⟨h, by omega⟩

private theorem mem_gSlotsDel_of {off endOff : Nat} {s : GSlot} :
    ∀ {slots : GSlots}, s ∈ slots → (s.1 + s.2.1.bytes ≤ off ∨ endOff ≤ s.1) → s ∈ gSlotsDel off endOff slots
  | [], h, _ => nomatch h
  | (o, w, v) :: rest, h, hd => by
      dsimp only [gSlotsDel]
      rcases List.mem_cons.mp h with rfl | hR
      · have hb : (Nat.ble (Nat.add o w.bytes) off || Nat.ble endOff o) = true := by
          simp only [Bool.or_eq_true, Nat.ble_eq]; exact hd
        rw [hb]; exact List.mem_cons_self
      · cases Nat.ble (Nat.add o w.bytes) off || Nat.ble endOff o
        · exact mem_gSlotsDel_of hR hd
        · exact List.mem_cons_of_mem _ (mem_gSlotsDel_of hR hd)

private theorem pTrieMatches_clearW_of_del {ctx : GCtx} {stack : List (BitVec 8)} {t : PTrie} {off : Nat} {w : MemW}
    (h : GSlotsMatches ctx stack (gSlotsDel off (Nat.add off w.bytes) (pTrieToGSlots t))) :
    PTrieMatches ctx stack (pTrieClearW t off w) := fun q pv hq => by
  rcases pTrieClearW_get? hq with ⟨hOld, hDisj⟩
  exact h (8 * q, .w64, pv.toGVal) (mem_gSlotsDel_of ((mem_pTrieToGSlotsAux t 1 0 _).mpr ⟨q, pv, hOld, by simp⟩) (by simpa [MemW.bytes] using hDisj))

private theorem pTrieMatches_write64_of_gWrite {ctx : GCtx} {stack : List (BitVec 8)} {t : PTrie} {off : Nat} {pv : PVal}
    (h : GSlotsMatches ctx stack (gSlotsWrite (pTrieToGSlots t) off .w64 (if gValTyOk .w64 pv.toGVal then pv.toGVal else .any))) :
    PTrieMatches ctx stack (pTrieWrite64 t off pv) := by
  have hDel : GSlotsMatches ctx stack (gSlotsDel off (Nat.add off 8) (pTrieToGSlots t)) := fun s hs => by
    apply h s; dsimp only [gSlotsWrite]; split
    · exact hs
    · exact List.mem_cons_of_mem _ hs
  dsimp only [pTrieWrite64]
  cases hM : Nat.beq (Nat.land off 7) 0 with
  | false => exact pTrieMatches_clearW_of_del (w := .w64) hDel
  | true =>
      have hMod : off % 8 = 0 := by rw [← nat_land7_p]; exact Nat.beq_eq.mp hM
      have hOff8 : 8 * Nat.shiftRight off 3 = off := by rw [nat_shr3_p]; omega
      intro q pv' hq
      have hStep : ∀ (opt : Option PVal),
          (pTrieSet t (Nat.shiftRight off 3) opt).get? q = some pv' →
          (opt = some pv' → gValTyOk .w64 pv.toGVal = true ∧ pv'.toGVal = pv.toGVal ∧ pv.toGVal ≠ .any) →
          8 * q + 8 ≤ 34800 ∧ pv'.toGVal.Matches ctx (Val.decodeLE .w64 ((stack.drop (8 * q)).take 8)) := fun opt hGet hOpt => by
        rw [get?_pTrieSet] at hGet
        by_cases hEq : q = Nat.shiftRight off 3
        · subst hEq; simp only [↓reduceIte] at hGet
          rcases hOpt hGet with ⟨hTy, hPvEq, hNeAny⟩
          rw [hOff8, hPvEq]
          have hMem : (off, .w64, pv.toGVal) ∈ gSlotsWrite (pTrieToGSlots t) off .w64 (if gValTyOk .w64 pv.toGVal then pv.toGVal else .any) := by
            simp only [gSlotsWrite, hTy, ↓reduceIte]
            cases hG : pv.toGVal <;> first | exact absurd hG hNeAny | exact List.mem_cons_self
          exact h _ hMem
        · simp only [hEq, ↓reduceIte] at hGet
          have hDisj : 8 * q + 8 ≤ off ∨ off + 8 ≤ 8 * q := by rw [nat_shr3_p] at hEq; omega
          exact hDel (8 * q, .w64, pv'.toGVal) (mem_gSlotsDel_of ((mem_pTrieToGSlotsAux t 1 0 _).mpr ⟨q, pv', hGet, by simp⟩) hDisj)
      cases pv with
      | any => exact hStep none hq (fun hc => by cases hc)
      | ptr _ _ | ro _ _ | roPage _ _ | roPageOff _ _ => exact hStep (some _) hq (fun hc => by cases hc; exact ⟨rfl, rfl, fun hn => by cases hn⟩)
      | val v => cases v with
          | int wi _ => cases wi with
              | w64 => exact hStep (some _) hq (fun hc => by cases hc; exact ⟨rfl, rfl, fun hn => by cases hn⟩)
              | w8 | w16 | w32 => exact hStep none hq (fun hc => by cases hc)
          | _ => exact hStep none hq (fun hc => by cases hc)

private theorem pTrieMatches_invalidate_of_gInv {ctx : GCtx} {stack : List (BitVec 8)} {t : PTrie} {off len : Nat}
    (h : GSlotsMatches ctx stack (gSlotsInvalidate (pTrieToGSlots t) off len)) :
    PTrieMatches ctx stack (pTrieInvalidate t off len) := fun q pv hq => by
  dsimp only [pTrieInvalidate] at hq; rw [MlKemV5SymEngine.NatTrie.get?_filterKey] at hq
  split at hq; swap; · cases hq
  rename_i hD; simp only [Bool.or_eq_true, Nat.ble_eq, nat_shl3_p] at hD
  exact h (8 * q, .w64, pv.toGVal) (mem_gSlotsDel_of ((mem_pTrieToGSlotsAux t 1 0 _).mpr ⟨q, pv, hq, by simp⟩) hD)

private theorem pTrieMatches_ofSlotsAux {ctx : GCtx} {stack : List (BitVec 8)} :
    ∀ {sl : PSlots} {t : PTrie}, PTrieMatches ctx stack t → GSlotsMatches ctx stack (pSlotsToG sl) →
      PTrieMatches ctx stack (pTrieOfSlotsAux sl t)
  | [], _, hT, _ => hT
  | (o, v) :: rest, t, hT, hSl => by
      have hHead := hSl (o, .w64, v.toGVal) List.mem_cons_self
      have hRest : GSlotsMatches ctx stack (pSlotsToG rest) := fun s hs => hSl s (List.mem_cons_of_mem _ hs)
      dsimp only [pTrieOfSlotsAux]
      cases hM : Nat.beq (Nat.land o 7) 0 with
      | false => exact pTrieMatches_ofSlotsAux hT hRest
      | true =>
          rw [forceTrie_p]
          refine pTrieMatches_ofSlotsAux (fun q pv hq => ?_) hRest
          rw [get?_pTrieSet] at hq
          by_cases hEq : q = Nat.shiftRight o 3
          · subst hEq; simp only [↓reduceIte] at hq; cases hq
            have hMod : o % 8 = 0 := by rw [← nat_land7_p]; exact Nat.beq_eq.mp hM
            have hOff8 : 8 * Nat.shiftRight o 3 = o := by rw [nat_shr3_p]; omega
            rw [hOff8]; exact hHead
          · simp only [hEq, ↓reduceIte] at hq; exact hT q pv hq

private theorem pTrieMatches_ofSlots {ctx : GCtx} {stack : List (BitVec 8)} {sl : PSlots}
    (h : GSlotsMatches ctx stack (pSlotsToG sl)) : PTrieMatches ctx stack (pTrieOfSlots sl) :=
  pTrieMatches_ofSlotsAux (fun _ _ hq => by cases hq) h

private theorem pTrieSub_sound {ctx : GCtx} {stack : List (BitVec 8)} {sub : PSlots} {sup : PTrie}
    (hSub : pTrieSub sub sup = true) (hSup : PTrieMatches ctx stack sup) : GSlotsMatches ctx stack (pSlotsToG sub) := by
  intro sl hMem; rcases List.mem_map.mp hMem with ⟨⟨o, v⟩, hIn, rfl⟩
  have h1 := List.all_eq_true.mp hSub (o, v) hIn; simp only [Bool.and_eq_true] at h1
  have hMod : o % 8 = 0 := by rw [← nat_land7_p]; exact Nat.beq_eq.mp h1.1
  have hOff8 : 8 * Nat.shiftRight o 3 = o := by rw [nat_shr3_p]; omega
  cases hf : sup.get? (Nat.shiftRight o 3) with
  | none => rw [hf] at h1; cases h1.2
  | some v' =>
      rw [hf] at h1; rw [pValBeq_eq h1.2, ← hOff8]
      exact hSup (Nat.shiftRight o 3) v' hf

private inductive PCallOut
  | none
  | keep (t : PTrie)
  | push1 (pv : PVal) (t : PTrie)

private def pStepCall (fe : CEnv PVal) (sym cc : Nat) (argVars : List VarId) (t : PTrie) : PCallOut :=
  if Nat.beq sym 0 && Nat.beq cc 1 then
    match argVars with
    | [dstVar, cVar, lenVar] =>
        match fe.get .any dstVar, fe.get .any cVar, fe.get .any lenVar with
        | .ptr 0 off, .val (.int .w64 _), .val (.int .w64 lenBv) =>
            if Nat.ble (Nat.add off lenBv.toNat) 34800 then
              MlKemV5RejKeccak.forceTrie (pTrieInvalidate t off lenBv.toNat) fun t' => .push1 (.ptr 0 off) t'
            else .none
        | _, _, _ => .none
    | _ => .none
  else if Nat.beq sym 2 && Nat.beq cc 1 then
    match argVars with
    | [dstVar, srcVar, lenVar] =>
        match fe.get .any dstVar, fe.get .any srcVar, fe.get .any lenVar with
        | .ptr 0 dOff, .ptr sBase sOff, .val (.int .w64 lenBv) =>
            if gCanReadWrite sBase sOff lenBv.toNat dOff lenBv.toNat then
              MlKemV5RejKeccak.forceTrie (pTrieInvalidate t dOff lenBv.toNat) fun t' => .push1 (.ptr 0 dOff) t'
            else .none
        | _, _, _ => .none
    | _ => .none
  else if Nat.beq sym 5 && Nat.beq cc 2 then
    match argVars with
    | [inVar, lenVar, outVar] =>
        match fe.get .any inVar, fe.get .any lenVar, fe.get .any outVar with
        | .ptr iBase iOff, .val (.int .w64 inLen), .ptr 0 oOff =>
            if Nat.ble 22 inLen.toNat && gCanReadWrite iBase iOff 22 oOff 32 then
              MlKemV5RejKeccak.forceTrie (pTrieInvalidate t oOff 32) fun t' => .keep t'
            else .none
        | _, _, _ => .none
    | _ => .none
  else if Nat.beq sym 7 && Nat.beq cc 2 then
    match argVars with
    | [inVar, lenVar, outVar] =>
        match fe.get .any inVar, fe.get .any lenVar, fe.get .any outVar with
        | .ptr iBase iOff, .val (.int .w64 inLen), .ptr 0 oOff =>
            if Nat.ble 10 inLen.toNat && gCanReadWrite iBase iOff 10 oOff 32 then
              MlKemV5RejKeccak.forceTrie (pTrieInvalidate t oOff 32) fun t' => .keep t'
            else .none
        | _, _, _ => .none
    | _ => .none
  else if Nat.beq sym 15 && Nat.beq cc 1 then
    match argVars with
    | [descVar, out0Var, out1Var] =>
        match fe.get .any descVar, fe.get .any out0Var, fe.get .any out1Var with
        | .ptr 0 dOff, .ptr 0 o0, .ptr 0 o1 =>
            match pTrieLookup dOff t, pTrieLookup (Nat.add dOff 8) t,
                  pTrieLookup (Nat.add dOff 16) t, pTrieLookup (Nat.add dOff 24) t with
            | .ptr pBase pOff, .val (.int .w64 msgLen), .ptr pBase2 pOff2, .val (.int .w64 msgLen2) =>
                if Nat.beq pBase pBase2 && Nat.beq pOff pOff2 && Nat.beq msgLen.toNat msgLen2.toNat && Nat.blt msgLen.toNat 72 &&
                    gCanKeccak dOff o0 o1 64 pBase pOff msgLen.toNat then
                  MlKemV5RejKeccak.forceTrie (pTrieInvalidate (pTrieInvalidate t o0 64) o1 64) fun t' => .push1 .any t'
                else .none
            | _, _, _, _ => .none
        | _, _, _ => .none
    | _ => .none
  else if Nat.beq sym 16 && Nat.beq cc 3 then
    match argVars with
    | [descVar, out0Var, out0LenVar, out1Var, out1LenVar] =>
        match fe.get .any descVar, fe.get .any out0Var, fe.get .any out0LenVar, fe.get .any out1Var, fe.get .any out1LenVar with
        | .ptr 0 dOff, .ptr 0 o0, .val (.int .w64 ol0), .ptr 0 o1, .val (.int .w64 ol1) =>
            if Nat.beq ol0.toNat ol1.toNat && (Nat.beq ol0.toNat 32 || Nat.beq ol0.toNat 128) then
              let outLen := ol0.toNat
              match pTrieLookup dOff t, pTrieLookup (Nat.add dOff 8) t,
                    pTrieLookup (Nat.add dOff 16) t, pTrieLookup (Nat.add dOff 24) t with
              | .ptr pBase pOff, .val (.int .w64 msgLen), .ptr pBase2 pOff2, .val (.int .w64 msgLen2) =>
                  if Nat.beq pBase pBase2 && Nat.beq pOff pOff2 && Nat.beq msgLen.toNat msgLen2.toNat && Nat.blt msgLen.toNat (2 ^ 32) &&
                      gCanKeccak dOff o0 o1 outLen pBase pOff msgLen.toNat then
                    MlKemV5RejKeccak.forceTrie (pTrieInvalidate (pTrieInvalidate t o0 outLen) o1 outLen) fun t' => .push1 .any t'
                  else .none
              | _, _, _, _ => .none
            else .none
        | _, _, _, _, _ => .none
    | _ => .none
  else .none

private def pStepOps (zetaTree : ProofLib.Arm64.V4.IdxTree (BitVec 8)) :
    List ProofLib.V4.Op → CEnv PVal → PTrie → Option (CEnv PVal × PTrie)
  | [], fe, sl => some (fe, sl)
  | op :: rest, fe, sl => match op with
      | .isaRaw _ _ | .undef _ => pPushAnyK fe fun fe' => pStepOps zetaTree rest fe' sl
      | .pure pop av => pPushK fe (pEvalPure fe pop av) fun fe' => pStepOps zetaTree rest fe' sl
      | .load w av => match fe.get .any av with
          | .ptr 0 off => match Nat.ble (Nat.add off w.bytes) 34800 with | false => none | true => match w with | .w64 => pPushK fe (pTrieLookup off sl) fun fe' => pStepOps zetaTree rest fe' sl | _ => pPushAnyK fe fun fe' => pStepOps zetaTree rest fe' sl
          | .ptr 1 off => match Nat.ble (Nat.add off w.bytes) 3168 with | true => pPushAnyK fe fun fe' => pStepOps zetaTree rest fe' sl | false => none
          | .ptr 2 off => match Nat.ble (Nat.add off w.bytes) 1568 with | true => pPushAnyK fe fun fe' => pStepOps zetaTree rest fe' sl | false => none
          | .ro s off => match Nat.beq s 6 with
              | true => match Nat.ble (Nat.add off w.bytes) 256 with | false => none | true => match w with
                  | .w16 => let b0 := (zetaTree.get? off).getD 0#8; let b1 := (zetaTree.get? (Nat.add off 1)).getD 0#8
                            forceNat (Nat.add b0.toFin.val (Nat.shiftLeft b1.toFin.val 8)) fun n => pPushK fe (.val (.int .w16 (bv16OfNatFast n))) fun fe' => pStepOps zetaTree rest fe' sl
                  | _ => pPushAnyK fe fun fe' => pStepOps zetaTree rest fe' sl
              | false => match kyberDecRoLen s with | some n => (match Nat.ble (Nat.add off w.bytes) n with | true => pPushAnyK fe fun fe' => pStepOps zetaTree rest fe' sl | false => none) | none => none
          | _ => none
      | .store w av vv => match fe.get .any av with
          | .ptr 0 off => match Nat.ble (Nat.add off w.bytes) 34800 with
              | false => none
              | true => match w with
                  | .w64 => MlKemV5RejKeccak.forceTrie (pTrieWrite64 sl off (fe.get .any vv)) fun sl' => pStepOps zetaTree rest fe sl'
                  | _ => MlKemV5RejKeccak.forceTrie (pTrieClearW sl off w) fun sl' => pStepOps zetaTree rest fe sl'
          | _ => none
      | .call sym cc av => match pStepCall fe sym cc av sl with
          | .none => none | .keep sl' => pStepOps zetaTree rest fe sl'
          | .push1 pv sl' => pPushK fe pv fun fe' => pStepOps zetaTree rest fe' sl'
      | _ => none

private theorem pStepOps_sound {ctx : GCtx} {ab : AllocaId → BitVec 64} {dqSk dqCt : Dfrac} {skBs ctBs : List (BitVec 8)}
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0) (hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : ctx.skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (hCtBound : ctx.ctPtr.toNat + 1568 ≤ 2 ^ 64) (hCtLen : ctBs.length = 1568) (hCnts : ∀ j < 4, ctx.cnts j ≤ 272) :
    ∀ (ops : List ProofLib.V4.Op) (k : List Val → SepProp) (F : SepProp) (fe fe' : CEnv PVal) (sl sl' : PTrie),
      ops.all (fun | .isaRaw id _ => gRawIds.any (Nat.beq id) | _ => true) = true →
      pStepOps zetaIdx ops fe sl = some (fe', sl') →
      (∀ (env' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
        List.Forall₂ (GVal.Matches ctx) (fe'.toList.map PVal.toGVal) env' → PTrieMatches ctx stack' sl' →
        (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢
          wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) [] env' k) →
      ∀ (env : List Val) (stack : List (BitVec 8)), stack.length = 34800 →
        List.Forall₂ (GVal.Matches ctx) (fe.toList.map PVal.toGVal) env → PTrieMatches ctx stack sl →
        (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢
          wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) ops env k
  | [], k, F, fe, fe', sl, sl', _, hStep, hCont, env, stack, hLen, hEnv, hSl => by
      cases hStep; exact hCont env stack hLen hEnv hSl
  | op :: rest, k, F, fe, fe', sl, sl', hRaw, hStep, hCont, env, stack, hLen, hEnv, hSl => by
      have hRestRaw : rest.all (fun | .isaRaw id _ => gRawIds.any (Nat.beq id) | _ => true) = true := (by simpa [List.all_cons] using hRaw : _ ∧ _).2
      have hGetFn : (fun v => (fe.get .any v).toGVal) = (fun v => (fe.toList.map PVal.toGVal).getD v .any) :=
        funext fun v => by rw [CEnv.get_eq, pGetD_toG]
      have hGetG4 : ∀ v, (fe.get .any v).toGVal = gGetD4 (fe.toList.map PVal.toGVal) v := fun v => by
        rw [gGetD4_eq, CEnv.get_eq, pGetD_toG]
      have hSlG : GSlotsMatches ctx stack (pTrieToGSlots sl) := gSlotsMatches_pTrieToGSlots_iff.mpr hSl
      have hStep1 : ∀ {se1 sl1}, gStepOp true op (fe.toList.map PVal.toGVal, pTrieToGSlots sl) = some (se1, sl1) →
          (∀ (env1 : List Val) (stack1 : List (BitVec 8)), stack1.length = 34800 → List.Forall₂ (GVal.Matches ctx) se1 env1 → GSlotsMatches ctx stack1 sl1 →
            (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack1 ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢
              wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) rest env1 k) →
          (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢
            wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) (op :: rest) env k := fun hOp hC =>
        gStepOp_sound (ctx := ctx) true hAb0 hAlign hAbBound hSkBound hSkLen (fun _ => hCtBound) (fun _ => hCtLen) (fun h => nomatch h) hCnts
          op rest k F (fe.toList.map PVal.toGVal) _ (pTrieToGSlots sl) _ hOp (fun e1 s1 hl he hs => by simpa only [↓reduceIte] using hC e1 s1 hl he hs) env stack hLen hEnv hSlG
      have hCallCont := fun fe1 sl1 (hP : pStepOps zetaIdx rest fe1 sl1 = some (fe', sl')) =>
        pStepOps_sound hAb0 hAlign hAbBound hSkBound hSkLen hCtBound hCtLen hCnts rest k F fe1 fe' sl1 sl' hRestRaw hP hCont
      cases op with
      | pure pop av =>
          dsimp only [pStepOps] at hStep; rw [pPushK_eq] at hStep
          have hListM : List.Forall₂ (GVal.Matches ctx) (av.map fun v => (fe.get .any v).toGVal) (ProofLib.V4.envGetList env av) := by
            rw [hGetFn]; exact gEnvGetList_matches hEnv av
          exact ProofLib.Arm64.V4.wpOps_cons_pure_erased (hCallCont _ sl hStep _ stack hLen (by rw [CEnv.toList_push]; exact .cons (pEvalPure_sound hAb0 hAlign fe pop av _ hListM) hEnv) hSl)
      | undef ty => dsimp only [pStepOps] at hStep; rw [pPushAnyK_eq] at hStep; exact hStep1 rfl (fun e1 s1 hl he hs => hCallCont (fe.push .any) sl hStep e1 s1 hl (by rw [CEnv.toList_push, List.map_cons]; exact he) (gSlotsMatches_pTrieToGSlots_iff.mp hs))
      | isaRaw id av =>
          dsimp only [pStepOps] at hStep; rw [pPushAnyK_eq] at hStep
          have hId : gRawIds.any (Nat.beq id) = true := (by simpa [List.all_cons] using hRaw : _ ∧ _).1
          exact hStep1 (by simp [gStepOp, gStepOpCore, gOpOutToOpt, hId]; rfl) (fun e1 s1 hl he hs => hCallCont (fe.push .any) sl hStep e1 s1 hl (by rw [CEnv.toList_push, List.map_cons]; exact he) (gSlotsMatches_pTrieToGSlots_iff.mp hs))
      | load w av =>
          dsimp only [pStepOps] at hStep
          cases hA : fe.get .any av with
          | any | roPage _ _ | roPageOff _ _ | val _ => rw [hA] at hStep; cases hStep
          | ptr b off =>
              have hG : gGetD4 (fe.toList.map PVal.toGVal) av = .ptr b off := by rw [← hGetG4 av, hA]; rfl
              rcases b with _ | _ | _ | _
              · simp only [hA] at hStep; cases hFit : Nat.ble (Nat.add off w.bytes) 34800 with | false => rw [hFit] at hStep; cases hStep | true =>
                  rw [hFit] at hStep; dsimp only at hStep; cases w with
                  | w64 => rw [pPushK_eq] at hStep; exact hStep1 (by dsimp only [gStepOp, gStepOpCore, gStepLoad]; simp only [hG, hFit, gOpOutToOpt]; rfl) (fun e1 s1 hl he hs => hCallCont _ sl hStep e1 s1 hl (by rw [CEnv.toList_push, List.map_cons, pTrieLookup_toG]; exact he) (gSlotsMatches_pTrieToGSlots_iff.mp hs))
                  | w8 | w16 | w32 | w128 => rw [pPushAnyK_eq] at hStep; exact hStep1 (by dsimp only [gStepOp, gStepOpCore, gStepLoad]; simp only [hG, hFit, gOpOutToOpt]; rfl) (fun e1 s1 hl he hs => hCallCont _ sl hStep e1 s1 hl (by rw [CEnv.toList_push, List.map_cons]; exact he) (gSlotsMatches_pTrieToGSlots_iff.mp hs))
              · simp only [hA] at hStep; cases hFit : Nat.ble (Nat.add off w.bytes) 3168 with | false => rw [hFit] at hStep; cases hStep | true =>
                  rw [hFit] at hStep; dsimp only at hStep; rw [pPushAnyK_eq] at hStep; exact hStep1 (by dsimp only [gStepOp, gStepOpCore, gStepLoad]; simp only [hG, hFit, gOpOutToOpt]; rfl) (fun e1 s1 hl he hs => hCallCont _ sl hStep e1 s1 hl (by rw [CEnv.toList_push, List.map_cons]; exact he) (gSlotsMatches_pTrieToGSlots_iff.mp hs))
              · simp only [hA] at hStep; cases hFit : Nat.ble (Nat.add off w.bytes) 1568 with | false => rw [hFit] at hStep; cases hStep | true =>
                  rw [hFit] at hStep; dsimp only at hStep; rw [pPushAnyK_eq] at hStep; exact hStep1 (by dsimp only [gStepOp, gStepOpCore, gStepLoad]; simp only [hG, hFit, Bool.true_and, ↓reduceIte, gOpOutToOpt]; rfl) (fun e1 s1 hl he hs => hCallCont _ sl hStep e1 s1 hl (by rw [CEnv.toList_push, List.map_cons]; exact he) (gSlotsMatches_pTrieToGSlots_iff.mp hs))
              · rw [hA] at hStep; cases hStep
          | ro s off =>
              rw [hA] at hStep; dsimp only at hStep
              have hG : gGetD4 (fe.toList.map PVal.toGVal) av = .ro s off := by rw [← hGetG4 av, hA]; rfl
              cases hs6 : Nat.beq s 6 with
              | true =>
                  rw [hs6] at hStep; dsimp only at hStep
                  cases hFit : Nat.ble (Nat.add off w.bytes) 256 with | false => rw [hFit] at hStep; cases hStep | true =>
                    rw [hFit] at hStep; dsimp only at hStep; cases w with
                    | w16 => rw [forceNat_eq, pPushK_eq] at hStep; exact hStep1 (by dsimp only [gStepOp, gStepOpCore, gStepLoad]; rw [hG]; dsimp only; rw [hs6, hFit]; rfl) (fun e1 s1 hl he hs => hCallCont _ sl hStep e1 s1 hl (by rw [CEnv.toList_push, List.map_cons, bv16OfNatFast_eq]; exact he) (gSlotsMatches_pTrieToGSlots_iff.mp hs))
                    | w8 | w32 | w64 | w128 =>
                        rw [pPushAnyK_eq] at hStep
                        exact hStep1 (by dsimp only [gStepOp, gStepOpCore, gStepLoad]; rw [hG]; dsimp only; rw [hs6, hFit]; rfl) (fun e1 s1 hl he hs => by
                          rcases he with _ | ⟨_, heTail⟩
                          exact hCallCont _ sl hStep _ s1 hl (by rw [CEnv.toList_push, List.map_cons]; exact .cons trivial heTail) (gSlotsMatches_pTrieToGSlots_iff.mp hs))
              | false =>
                  rw [hs6] at hStep; dsimp only at hStep
                  cases hRL : kyberDecRoLen s with | none => rw [hRL] at hStep; cases hStep | some n =>
                    rw [hRL] at hStep; dsimp only at hStep
                    cases hFit : Nat.ble (Nat.add off w.bytes) n with | false => rw [hFit] at hStep; cases hStep | true =>
                      rw [hFit] at hStep; dsimp only at hStep; rw [pPushAnyK_eq] at hStep; exact hStep1 (by dsimp only [gStepOp, gStepOpCore, gStepLoad]; simp only [hG, hs6, hRL, hFit, Bool.false_eq_true, ↓reduceIte, gOpOutToOpt]; rfl) (fun e1 s1 hl he hs => hCallCont _ sl hStep e1 s1 hl (by rw [CEnv.toList_push, List.map_cons]; exact he) (gSlotsMatches_pTrieToGSlots_iff.mp hs))
      | store w av vv =>
          dsimp only [pStepOps] at hStep
          cases hA : fe.get .any av with
          | any | ro _ _ | roPage _ _ | roPageOff _ _ | val _ => rw [hA] at hStep; cases hStep
          | ptr b off =>
              cases b with | succ _ => rw [hA] at hStep; cases hStep | zero =>
              simp only [hA] at hStep
              have hG : gGetD4 (fe.toList.map PVal.toGVal) av = .ptr 0 off := by rw [← hGetG4 av, hA]; rfl
              cases hFit : Nat.ble (Nat.add off w.bytes) 34800 with | false => rw [hFit] at hStep; cases hStep | true =>
                rw [hFit] at hStep; dsimp only at hStep; cases w with
                | w64 =>
                    dsimp only at hStep; rw [forceTrie_p] at hStep
                    exact hStep1 (by dsimp only [gStepOp, gStepOpCore, gStepStore]; simp only [hG, hFit, ← hGetG4 vv, gOpOutToOpt]) (fun e1 s1 hl he hs => hCallCont fe _ hStep e1 s1 hl he (pTrieMatches_write64_of_gWrite hs))
                | w8 | w16 | w32 | w128 =>
                    dsimp only at hStep; rw [forceTrie_p] at hStep
                    exact hStep1 (by dsimp only [gStepOp, gStepOpCore, gStepStore]; simp only [hG, hFit, gOpOutToOpt, gSlotsWrite]) (fun e1 s1 hl he hs => hCallCont fe _ hStep e1 s1 hl he (pTrieMatches_clearW_of_del hs))
      | call sym cc av =>
          dsimp only [pStepOps] at hStep
          have hCallEq : ∀ (t1 : PTrie), gStepOp true (.call sym cc av) (fe.toList.map PVal.toGVal, pTrieToGSlots t1) =
              gOpOutToOpt (fe.toList.map PVal.toGVal) (gStepCall true (fun v => (fe.get .any v).toGVal) sym cc av (pTrieToGSlots t1)) := fun _ => by
            dsimp only [gStepOp, gStepOpCore]; rw [hGetFn]
          have hBvEq : ∀ (a b : BitVec 64), Nat.beq a.toNat b.toNat = true → (a == b) = true := fun a b h =>
            beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (Nat.beq_eq.mp h))
          dsimp only [pStepCall] at hStep
          by_cases hC0 : (Nat.beq sym 0 && Nat.beq cc 1) = true
          · simp only [hC0, ↓reduceIte] at hStep; rcases av with _ | ⟨dv, _ | ⟨cv, _ | ⟨lv, _ | _⟩⟩⟩ <;> try cases hStep
            dsimp only at hStep
            cases hD : fe.get .any dv <;> rw [hD] at hStep <;> try cases hStep
            rename_i b off; cases b with | succ _ => cases hStep | zero =>
            cases hC : fe.get .any cv <;> rw [hC] at hStep <;> try cases hStep
            rename_i vc; cases vc with | int wc cBv => _ | _ => cases hStep
            cases wc <;> try cases hStep
            cases hL : fe.get .any lv <;> rw [hL] at hStep <;> try cases hStep
            rename_i vl; cases vl with | int wl lenBv => _ | _ => cases hStep
            cases wl <;> try cases hStep
            cases hFit : Nat.ble (Nat.add off lenBv.toNat) 34800 with
            | false => simp only [hFit, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
            | true =>
            simp only [hFit, ↓reduceIte, forceTrie_p] at hStep; rw [pPushK_eq] at hStep
            refine hStep1 (by rw [hCallEq]; simp only [gStepCall, hC0, ↓reduceIte, hD, hC, hL, PVal.toGVal, show Nat.ble (off + lenBv.toNat) 34800 = true from hFit, gOpOutToOpt]; rfl) ?_
            intro e1 s1 hl he hs
            exact hCallCont _ _ hStep e1 s1 hl (by rw [CEnv.toList_push, List.map_cons]; exact he) (pTrieMatches_invalidate_of_gInv hs)
          · simp only [hC0, Bool.false_eq_true, ↓reduceIte] at hStep
            by_cases hC2 : (Nat.beq sym 2 && Nat.beq cc 1) = true
            · simp only [hC2, ↓reduceIte] at hStep; rcases av with _ | ⟨dv, _ | ⟨sv, _ | ⟨lv, _ | _⟩⟩⟩ <;> try cases hStep
              dsimp only at hStep
              cases hD : fe.get .any dv <;> rw [hD] at hStep <;> try cases hStep
              rename_i b dOff; cases b with | succ _ => cases hStep | zero =>
              cases hS : fe.get .any sv <;> rw [hS] at hStep <;> try cases hStep
              rename_i sBase sOff
              cases hL : fe.get .any lv <;> rw [hL] at hStep <;> try cases hStep
              rename_i vl; cases vl with | int wl lenBv => _ | _ => cases hStep
              cases wl <;> try cases hStep
              cases hRW : gCanReadWrite sBase sOff lenBv.toNat dOff lenBv.toNat with
              | false => simp only [hRW, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
              | true =>
              simp only [hRW, ↓reduceIte, forceTrie_p] at hStep; rw [pPushK_eq] at hStep
              refine hStep1 (by rw [hCallEq]; simp only [gStepCall, hC0, hC2, Bool.false_eq_true, ↓reduceIte, hD, hS, hL, PVal.toGVal, Bool.true_or, Bool.true_and, hRW, gOpOutToOpt]; rfl) ?_
              intro e1 s1 hl he hs
              exact hCallCont _ _ hStep e1 s1 hl (by rw [CEnv.toList_push, List.map_cons]; exact he) (pTrieMatches_invalidate_of_gInv hs)
            · simp only [hC2, Bool.false_eq_true, ↓reduceIte] at hStep
              by_cases hC5 : (Nat.beq sym 5 && Nat.beq cc 2) = true
              · simp only [hC5, ↓reduceIte] at hStep; rcases av with _ | ⟨iv, _ | ⟨lv, _ | ⟨ov, _ | _⟩⟩⟩ <;> try cases hStep
                dsimp only at hStep
                cases hI : fe.get .any iv <;> rw [hI] at hStep <;> try cases hStep
                rename_i iBase iOff
                cases hL : fe.get .any lv <;> rw [hL] at hStep <;> try cases hStep
                rename_i vl; cases vl with | int wl inLen => _ | _ => cases hStep
                cases wl <;> try cases hStep
                cases hO : fe.get .any ov <;> rw [hO] at hStep <;> try cases hStep
                rename_i ob oOff; cases ob with | succ _ => cases hStep | zero =>
                cases hRW : (Nat.ble 22 inLen.toNat && gCanReadWrite iBase iOff 22 oOff 32) with
                | false => simp only [hRW, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
                | true =>
                simp only [hRW, ↓reduceIte, forceTrie_p] at hStep
                refine hStep1 (by rw [hCallEq]; simp only [gStepCall, hC0, hC2, hC5, Bool.false_eq_true, Bool.not_true, ↓reduceIte, hI, hL, hO, PVal.toGVal, hRW, gOpOutToOpt]; rfl) ?_
                intro e1 s1 hl he hs
                exact hCallCont fe _ hStep e1 s1 hl he (pTrieMatches_invalidate_of_gInv hs)
              · simp only [hC5, Bool.false_eq_true, ↓reduceIte] at hStep
                by_cases hC7 : (Nat.beq sym 7 && Nat.beq cc 2) = true
                · simp only [hC7, ↓reduceIte] at hStep; rcases av with _ | ⟨iv, _ | ⟨lv, _ | ⟨ov, _ | _⟩⟩⟩ <;> try cases hStep
                  dsimp only at hStep
                  cases hI : fe.get .any iv <;> rw [hI] at hStep <;> try cases hStep
                  rename_i iBase iOff
                  cases hL : fe.get .any lv <;> rw [hL] at hStep <;> try cases hStep
                  rename_i vl; cases vl with | int wl inLen => _ | _ => cases hStep
                  cases wl <;> try cases hStep
                  cases hO : fe.get .any ov <;> rw [hO] at hStep <;> try cases hStep
                  rename_i ob oOff; cases ob with | succ _ => cases hStep | zero =>
                  cases hRW : (Nat.ble 10 inLen.toNat && gCanReadWrite iBase iOff 10 oOff 32) with
                  | false => simp only [hRW, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
                  | true =>
                  simp only [hRW, ↓reduceIte, forceTrie_p] at hStep
                  refine hStep1 (by rw [hCallEq]; simp only [gStepCall, hC0, hC2, hC5, hC7, Bool.false_eq_true, Bool.not_true, ↓reduceIte, hI, hL, hO, PVal.toGVal, hRW, gOpOutToOpt]; rfl) ?_
                  intro e1 s1 hl he hs
                  exact hCallCont fe _ hStep e1 s1 hl he (pTrieMatches_invalidate_of_gInv hs)
                · simp only [hC7, Bool.false_eq_true, ↓reduceIte] at hStep
                  by_cases hC15 : (Nat.beq sym 15 && Nat.beq cc 1) = true
                  · simp only [hC15, ↓reduceIte] at hStep; rcases av with _ | ⟨dv, _ | ⟨o0v, _ | ⟨o1v, _ | _⟩⟩⟩ <;> try cases hStep
                    dsimp only at hStep
                    cases hD : fe.get .any dv <;> rw [hD] at hStep <;> try cases hStep
                    rename_i db dOff; cases db with | succ _ => cases hStep | zero =>
                    cases hO0 : fe.get .any o0v <;> rw [hO0] at hStep <;> try cases hStep
                    rename_i b0 o0; cases b0 with | succ _ => cases hStep | zero =>
                    cases hO1 : fe.get .any o1v <;> rw [hO1] at hStep <;> try cases hStep
                    rename_i b1 o1; cases b1 with | succ _ => cases hStep | zero =>
                    simp only [] at hStep
                    cases hLk0 : pTrieLookup dOff sl <;> rw [hLk0] at hStep <;> try cases hStep
                    rename_i pBase pOff
                    cases hLk1 : pTrieLookup (Nat.add dOff 8) sl <;> rw [hLk1] at hStep <;> try cases hStep
                    rename_i v1; cases v1 with | int w1 msgLen => _ | _ => cases hStep
                    cases w1 <;> try cases hStep
                    cases hLk2 : pTrieLookup (Nat.add dOff 16) sl <;> rw [hLk2] at hStep <;> try cases hStep
                    rename_i pBase2 pOff2
                    cases hLk3 : pTrieLookup (Nat.add dOff 24) sl <;> rw [hLk3] at hStep <;> try cases hStep
                    rename_i v3; cases v3 with | int w3 msgLen2 => _ | _ => cases hStep
                    cases w3 <;> try cases hStep
                    cases hCond : (Nat.beq pBase pBase2 && Nat.beq pOff pOff2 && Nat.beq msgLen.toNat msgLen2.toNat && Nat.blt msgLen.toNat 72 && gCanKeccak dOff o0 o1 64 pBase pOff msgLen.toNat) with
                    | false => simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
                    | true =>
                    simp only [hCond, ↓reduceIte, forceTrie_p] at hStep; rw [pPushK_eq] at hStep
                    simp only [Bool.and_eq_true] at hCond
                    have hG0 : gSlotsLookupExact (pTrieToGSlots sl) dOff .w64 = .ptr pBase pOff := by rw [← pTrieLookup_toG, hLk0]; rfl
                    have hG1 : gSlotsLookupExact (pTrieToGSlots sl) (dOff + 8) .w64 = .val (.int .w64 msgLen) := by rw [← pTrieLookup_toG, show dOff + 8 = Nat.add dOff 8 from rfl, hLk1]; rfl
                    have hG2 : gSlotsLookupExact (pTrieToGSlots sl) (dOff + 16) .w64 = .ptr pBase2 pOff2 := by rw [← pTrieLookup_toG, show dOff + 16 = Nat.add dOff 16 from rfl, hLk2]; rfl
                    have hG3 : gSlotsLookupExact (pTrieToGSlots sl) (dOff + 24) .w64 = .val (.int .w64 msgLen2) := by rw [← pTrieLookup_toG, show dOff + 24 = Nat.add dOff 24 from rfl, hLk3]; rfl
                    have hCondG : (Nat.beq pBase pBase2 && Nat.beq pOff pOff2 && (msgLen == msgLen2) && Nat.blt msgLen.toNat 72 && gCanKeccak dOff o0 o1 64 pBase pOff msgLen.toNat) = true := by
                      simp only [Bool.and_eq_true, hCond.1.1.1.1, hCond.1.1.1.2, hBvEq _ _ hCond.1.1.2, hCond.1.2, hCond.2, and_self]
                    refine hStep1 (by rw [hCallEq]; simp only [gStepCall, hC0, hC2, hC5, hC7, hC15, Bool.false_eq_true, Bool.not_true, ↓reduceIte, hD, hO0, hO1, PVal.toGVal, hG0, hG1, hG2, hG3, hCondG, gOpOutToOpt]; rfl) ?_
                    intro e1 s1 hl he hs
                    have hInv2 : PTrieMatches ctx s1 (pTrieInvalidate (pTrieInvalidate sl o0 64) o1 64) := fun q pv hq => by
                      dsimp only [pTrieInvalidate] at hq; rw [MlKemV5SymEngine.NatTrie.get?_filterKey] at hq
                      split at hq; swap; · cases hq
                      rename_i hD1; rw [MlKemV5SymEngine.NatTrie.get?_filterKey] at hq
                      split at hq; swap; · cases hq
                      rename_i hD0; simp only [Bool.or_eq_true, Nat.ble_eq, nat_shl3_p] at hD0 hD1
                      exact hs (8 * q, .w64, pv.toGVal) (mem_gSlotsDel_of (mem_gSlotsDel_of ((mem_pTrieToGSlotsAux sl 1 0 _).mpr ⟨q, pv, hq, by simp⟩) hD0) hD1)
                    exact hCallCont _ _ hStep e1 s1 hl (by rw [CEnv.toList_push, List.map_cons]; exact he) hInv2
                  · simp only [hC15, Bool.false_eq_true, ↓reduceIte] at hStep
                    by_cases hC16 : (Nat.beq sym 16 && Nat.beq cc 3) = true
                    · simp only [hC16, ↓reduceIte] at hStep; rcases av with _ | ⟨dv, _ | ⟨o0v, _ | ⟨ol0v, _ | ⟨o1v, _ | ⟨ol1v, _ | _⟩⟩⟩⟩⟩ <;> try cases hStep
                      dsimp only at hStep
                      cases hD : fe.get .any dv <;> rw [hD] at hStep <;> try cases hStep
                      rename_i db dOff; cases db with | succ _ => cases hStep | zero =>
                      cases hO0 : fe.get .any o0v <;> rw [hO0] at hStep <;> try cases hStep
                      rename_i b0 o0; cases b0 with | succ _ => cases hStep | zero =>
                      cases hOL0 : fe.get .any ol0v <;> rw [hOL0] at hStep <;> try cases hStep
                      rename_i vol0; cases vol0 with | int wol0 ol0 => _ | _ => cases hStep
                      cases wol0 <;> try cases hStep
                      cases hO1 : fe.get .any o1v <;> rw [hO1] at hStep <;> try cases hStep
                      rename_i b1 o1; cases b1 with | succ _ => cases hStep | zero =>
                      cases hOL1 : fe.get .any ol1v <;> rw [hOL1] at hStep <;> try cases hStep
                      rename_i vol1; cases vol1 with | int wol1 ol1 => _ | _ => cases hStep
                      cases wol1 <;> try cases hStep
                      cases hOlCond : (Nat.beq ol0.toNat ol1.toNat && (Nat.beq ol0.toNat 32 || Nat.beq ol0.toNat 128)) with
                      | false => simp only [hOlCond, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
                      | true =>
                      simp only [hOlCond, ↓reduceIte] at hStep; simp only [Bool.and_eq_true] at hOlCond
                      cases hLk0 : pTrieLookup dOff sl <;> rw [hLk0] at hStep <;> try cases hStep
                      rename_i pBase pOff
                      cases hLk1 : pTrieLookup (Nat.add dOff 8) sl <;> rw [hLk1] at hStep <;> try cases hStep
                      rename_i v1; cases v1 with | int w1 msgLen => _ | _ => cases hStep
                      cases w1 <;> try cases hStep
                      cases hLk2 : pTrieLookup (Nat.add dOff 16) sl <;> rw [hLk2] at hStep <;> try cases hStep
                      rename_i pBase2 pOff2
                      cases hLk3 : pTrieLookup (Nat.add dOff 24) sl <;> rw [hLk3] at hStep <;> try cases hStep
                      rename_i v3; cases v3 with | int w3 msgLen2 => _ | _ => cases hStep
                      cases w3 <;> try cases hStep
                      cases hCond : (Nat.beq pBase pBase2 && Nat.beq pOff pOff2 && Nat.beq msgLen.toNat msgLen2.toNat && Nat.blt msgLen.toNat (2 ^ 32) && gCanKeccak dOff o0 o1 ol0.toNat pBase pOff msgLen.toNat) with
                      | false => simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
                      | true =>
                      simp only [hCond, ↓reduceIte, forceTrie_p] at hStep; rw [pPushK_eq] at hStep
                      simp only [Bool.and_eq_true] at hCond
                      have hG0 : gSlotsLookupExact (pTrieToGSlots sl) dOff .w64 = .ptr pBase pOff := by rw [← pTrieLookup_toG, hLk0]; rfl
                      have hG1 : gSlotsLookupExact (pTrieToGSlots sl) (dOff + 8) .w64 = .val (.int .w64 msgLen) := by rw [← pTrieLookup_toG, show dOff + 8 = Nat.add dOff 8 from rfl, hLk1]; rfl
                      have hG2 : gSlotsLookupExact (pTrieToGSlots sl) (dOff + 16) .w64 = .ptr pBase2 pOff2 := by rw [← pTrieLookup_toG, show dOff + 16 = Nat.add dOff 16 from rfl, hLk2]; rfl
                      have hG3 : gSlotsLookupExact (pTrieToGSlots sl) (dOff + 24) .w64 = .val (.int .w64 msgLen2) := by rw [← pTrieLookup_toG, show dOff + 24 = Nat.add dOff 24 from rfl, hLk3]; rfl
                      have hOlG : ((ol0 == ol1) && (Nat.beq ol0.toNat 32 || Nat.beq ol0.toNat 128)) = true := by
                        simp only [Bool.and_eq_true, hBvEq _ _ hOlCond.1, hOlCond.2, and_self]
                      have hCondG : (Nat.beq pBase pBase2 && Nat.beq pOff pOff2 && (msgLen == msgLen2) && Nat.blt msgLen.toNat (2 ^ 32) && gCanKeccak dOff o0 o1 ol0.toNat pBase pOff msgLen.toNat) = true := by
                        simp only [Bool.and_eq_true, hCond.1.1.1.1, hCond.1.1.1.2, hBvEq _ _ hCond.1.1.2, hCond.1.2, hCond.2, and_self]
                      refine hStep1 (by rw [hCallEq]; simp only [gStepCall, hC0, hC2, hC5, hC7, hC15, hC16, Bool.false_eq_true, Bool.not_true, ↓reduceIte, hD, hO0, hOL0, hO1, hOL1, PVal.toGVal, hOlG, hG0, hG1, hG2, hG3, hCondG, gOpOutToOpt]; rfl) ?_
                      intro e1 s1 hl he hs
                      have hInv2 : PTrieMatches ctx s1 (pTrieInvalidate (pTrieInvalidate sl o0 ol0.toNat) o1 ol0.toNat) := fun q pv hq => by
                        dsimp only [pTrieInvalidate] at hq; rw [MlKemV5SymEngine.NatTrie.get?_filterKey] at hq
                        split at hq; swap; · cases hq
                        rename_i hD1; rw [MlKemV5SymEngine.NatTrie.get?_filterKey] at hq
                        split at hq; swap; · cases hq
                        rename_i hD0; simp only [Bool.or_eq_true, Nat.ble_eq, nat_shl3_p] at hD0 hD1
                        exact hs (8 * q, .w64, pv.toGVal) (mem_gSlotsDel_of (mem_gSlotsDel_of ((mem_pTrieToGSlotsAux sl 1 0 _).mpr ⟨q, pv, hq, by simp⟩) hD0) hD1)
                      exact hCallCont _ _ hStep e1 s1 hl (by rw [CEnv.toList_push, List.map_cons]; exact he) hInv2
                    · simp only [hC16, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
      | _ => dsimp only [pStepOps] at hStep; cases hStep

private def pStepTerm (fe : CEnv PVal) (tm : ProofLib.V4.Term) : Option (BlockId × List PVal) :=
  match tm with
  | .br tgt av => some (tgt, av.map fun v => fe.get .any v)
  | .condBr cv tb ta fb fa => match fe.get .any cv with | .val (.bool true) => some (tb, ta.map fun v => fe.get .any v) | .val (.bool false) => some (fb, fa.map fun v => fe.get .any v) | _ => none
  | _ => none

private theorem pStepTerm_toG {fe : CEnv PVal} {tm : ProofLib.V4.Term} {nb : BlockId} {na : List PVal}
    (h : pStepTerm fe tm = some (nb, na)) : gStepTerm none tm (fe.toList.map PVal.toGVal) = some (nb, na.map PVal.toGVal) := by
  have hFn : (fun v => (fe.toList.map PVal.toGVal).getD v .any) = (fun v => (fe.get .any v).toGVal) := funext fun v => by rw [CEnv.get_eq, pGetD_toG]
  cases tm with
  | br tgt av => dsimp only [pStepTerm] at h; cases h; dsimp only [gStepTerm]; rw [hFn]; simp [gStepTermCore, List.map_map]
  | condBr cv tb ta fb fa =>
      dsimp only [pStepTerm] at h; dsimp only [gStepTerm]; rw [hFn]; dsimp only [gStepTermCore]
      cases hc : fe.get .any cv with
      | any | ptr _ _ | ro _ _ | roPage _ _ | roPageOff _ _ => rw [hc] at h; cases h
      | val v => rw [hc] at h; cases v with
          | int _ _ | v128 _ => cases h
          | bool b => cases b <;> (cases h; simp [PVal.toGVal, List.map_map])
  | _ => dsimp only [pStepTerm] at h; cases h

private def pRun (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) (zetaTree : ProofLib.Arm64.V4.IdxTree (BitVec 8)) :
    Nat → Option BlockId → BlockId → List PVal → PTrie → Option (BlockId × List PVal × PTrie)
  | 0, stopBlk, bid, sargs, sl => match stopBlk with | none => some (bid, sargs, sl) | some s => if Nat.beq bid s then some (bid, sargs, sl) else none
  | fuel + 1, stopBlk, bid, sargs, sl => match gStopHit stopBlk bid with
      | true => some (bid, sargs, sl)
      | false => match Nat.blt bid 88 with
          | false => none
          | true => match blkTree.get? bid with
              | none => none
              | some blk => match Nat.beq sargs.length blk.params.length with
                  | false => none
                  | true => match pStepOps zetaTree blk.ops (pOfArgs sargs) sl with
                      | none => none
                      | some (fe', sl') => match pStepTerm fe' blk.term with
                          | none => none
                          | some (nb, na) => pRun blkTree zetaTree fuel stopBlk nb na sl'

private theorem pRun_sound {ctx : GCtx} {ab : AllocaId → BitVec 64} {dqSk dqCt : Dfrac} {skBs ctBs : List (BitVec 8)}
    {jump : BlockId → List Val → SepProp} (hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx ctx.pl) ab jump b vs ⊢ jump b vs)
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0) (hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : ctx.skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (hCtBound : ctx.ctPtr.toNat + 1568 ≤ 2 ^ 64) (hCtLen : ctBs.length = 1568) (hCnts : ∀ j < 4, ctx.cnts j ≤ 272) :
    ∀ (fuel : Nat) (stopBlk : Option BlockId) (bid endBid : BlockId) (sargs endArgs : List PVal) (sl endSl : PTrie) (F : SepProp),
      pRun kyberDecBlocksTree zetaIdx fuel stopBlk bid sargs sl = some (endBid, endArgs, endSl) →
      (∀ (args' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
        List.Forall₂ (GVal.Matches ctx) (endArgs.map PVal.toGVal) args' → PTrieMatches ctx stack' endSl →
        (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢ jump endBid args') →
      ∀ (args : List Val) (stack : List (BitVec 8)), stack.length = 34800 →
        List.Forall₂ (GVal.Matches ctx) (sargs.map PVal.toGVal) args → PTrieMatches ctx stack sl →
        (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢ jump bid args
  | 0, stopBlk, bid, endBid, sargs, endArgs, sl, endSl, F, hRun, hCont, args, stack, hLen, hArgs, hSl => by
      dsimp only [pRun] at hRun
      cases stopBlk with
      | none => cases hRun; exact hCont args stack hLen hArgs hSl
      | some s => dsimp only at hRun; cases hEq : Nat.beq bid s <;> rw [hEq] at hRun <;> simp only [↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at hRun
                  · cases hRun
                  · rcases hRun with ⟨rfl, rfl, rfl⟩; exact hCont args stack hLen hArgs hSl
  | fuel + 1, stopBlk, bid, endBid, sargs, endArgs, sl, endSl, F, hRun, hCont, args, stack, hLen, hArgs, hSl => by
      dsimp only [pRun] at hRun
      cases hStop : gStopHit stopBlk bid with
      | true => rw [hStop] at hRun; cases hRun; exact hCont args stack hLen hArgs hSl
      | false =>
          rw [hStop] at hRun; dsimp only at hRun
          cases hLt : Nat.blt bid 88 with
          | false => rw [hLt] at hRun; cases hRun
          | true =>
              rw [hLt, kyberDecBlocksTree, get?_idxTreeOfList] at hRun; dsimp only at hRun
              cases hBlk : mlkemV5KyberDec_l1.blocks[bid]? with
              | none => rw [hBlk] at hRun; cases hRun
              | some blk =>
                  rw [hBlk] at hRun; dsimp only at hRun
                  cases hLenEq : Nat.beq sargs.length blk.params.length with
                  | false => rw [hLenEq] at hRun; cases hRun
                  | true =>
                      rw [hLenEq] at hRun; dsimp only at hRun
                      cases hOps : pStepOps zetaIdx blk.ops (pOfArgs sargs) sl with
                      | none => rw [hOps] at hRun; cases hRun
                      | some st' =>
                          rcases st' with ⟨fe', sl'⟩; rw [hOps] at hRun; dsimp only at hRun
                          cases hTm : pStepTerm fe' blk.term with
                          | none => rw [hTm] at hRun; cases hRun
                          | some nxt =>
                              rcases nxt with ⟨nb, na⟩; rw [hTm] at hRun; dsimp only at hRun
                              have hRaw := prefixBlock_rawIds_ok (Nat.blt_eq.mp hLt) hBlk
                              refine Entails.trans ?_ (hStepJ bid args)
                              unfold wpPStep ProofLib.V4.wpBlockStep; rw [hBlk]
                              change _ ⊢ emp ∗ wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) blk.ops args.reverse _
                              rw [emp_sepConj]
                              refine pStepOps_sound hAb0 hAlign hAbBound hSkBound hSkLen hCtBound hCtLen hCnts blk.ops _ F (pOfArgs sargs) fe' sl sl' hRaw hOps ?_ args.reverse stack hLen (by rw [pOfArgs_toList, List.map_reverse]; exact List.forall₂_reverse_iff.mpr hArgs) hSl
                              intro env' stack' hLen' hEnv' hSl'
                              refine ProofLib.Arm64.V4.wpOps_nil_erased ?_
                              exact gStepTerm_sound (ctx := ctx) (doneFlags := none) (fun _ h => nomatch h) hEnv' (pStepTerm_toG hTm) fun naV hNaM =>
                                pRun_sound hStepJ hAb0 hAlign hAbBound hSkBound hSkLen hCtBound hCtLen hCnts fuel stopBlk nb endBid na endArgs sl' endSl F hRun hCont naV stack' hLen' hNaM hSl'

private def pB88Args : List PVal := [.ptr 0 28760, .ptr 0 28496, .ptr 0 34864]
private def pB45Args : List PVal := [.ptr 0 28760, .ptr 2 0, .ptr 0 28496, .ptr 0 34864]
private def pMidSlots : PSlots := [(136, .ptr 2 0), (2176, .ptr 1 384), (2192, .ptr 1 0), (2160, .ptr 1 3136), (2128, .ptr 1 3104), (264, .ptr 0 30840)]
private def pB12Args : List PVal :=
  [.ptr 2 0, .ptr 2 352, .ptr 0 28760, .val (.int .w64 0#64), .ptr 0 28496, .ptr 0 34864,
   .val (.int .w64 0#64), .ptr 0 14576, .val (.int .w64 62209#64), .ptr 0 4288, .any, .val (.int .w64 1#64)]
private def pB27aArgs : List PVal :=
  [.val (.int .w64 8#64), .ptr 0 15152, .ptr 2 704, .ptr 0 28760, .ptr 0 15072, .ptr 0 28496, .ptr 0 34864,
   .ptr 0 15088, .val (.int .w64 62209#64), .ptr 0 4288, .any, .val (.int .w64 2#64), .ro 6 0, .any, .any]
private def pB27bArgs : List PVal :=
  [.val (.int .w64 60#64), .ptr 0 16080, .ptr 2 1056, .ptr 0 28760, .ptr 0 15584, .ptr 0 28496, .ptr 0 34864,
   .ptr 0 15600, .val (.int .w64 62209#64), .ptr 0 4288, .any, .val (.int .w64 3#64), .ro 6 0, .any, .any]
private def pB38Args : List PVal :=
  [.val (.int .w64 1#64), .ptr 0 30576, .ro 6 134, .ptr 0 28760, .ptr 2 0, .ptr 0 28496, .ptr 0 34864, .val (.v128 0#128),
   .any, .any, .ptr 0 4288, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any,
   .val (.int .w64 62209#64), .val (.int .w64 3329#64), .ptr 0 14560, .any, .any, .any, .val (.int .w64 448#64), .ro 6 246]
private def pB40Args : List PVal :=
  [.val (.int .w64 2#64), .ptr 0 31088, .ro 6 134, .ptr 0 28760, .ptr 2 0, .ptr 0 28496, .ptr 0 34864, .val (.v128 0#128),
   .any, .any, .ptr 0 4800, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any,
   .val (.int .w64 62209#64), .val (.int .w64 3329#64), .ptr 0 14560, .any, .any, .any, .val (.int .w64 480#64), .ro 6 254,
   .val (.int .w64 958#64), .val (.int .w64 1522#64)]
private def pB39Args : List PVal :=
  [.val (.int .w64 4#64), .ptr 0 32112, .ro 6 134, .ptr 0 28760, .ptr 2 0, .ptr 0 28496, .ptr 0 34864, .val (.v128 0#128),
   .any, .any, .ptr 0 5824, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any,
   .val (.int .w64 62209#64), .val (.int .w64 3329#64), .ptr 0 14560, .any, .any, .any, .val (.int .w64 0#64), .ro 6 134,
   .val (.int .w64 64433#64)]
private def pB80Args : List PVal :=
  [.val (.int .w64 0#64), .ptr 1 1548, .ptr 0 4288, .ptr 0 28760, .ptr 0 14560, .ptr 0 28496, .ptr 0 34864,
   .val (.v128 0#128), .any, .ptr 1 1920, .ptr 1 384, .val (.v128 0#128), .any]
private def pB80Slots : PSlots := [(2192, .ptr 1 0), (264, .ptr 0 30840)]

private theorem zetaAtom_ne_32768_all :
    (List.range 128).all (fun i =>
      let b0 := (Ntt1024Rodata.zetaAtom.bytes[2 * i]?).getD 0#8
      let b1 := (Ntt1024Rodata.zetaAtom.bytes[2 * i + 1]?).getD 0#8
      !Nat.beq (Nat.add b0.toFin.val (Nat.shiftLeft b1.toFin.val 8)) 32768) = true := by decide +kernel

private theorem zetaDecodeW16_ne_32768 {off : Nat} (hEven : off % 2 = 0) (hFit : off + 2 ≤ 256) :
    ∃ v : BitVec 16, zetaDecodeW16 off = .int .w16 v ∧ v.toNat < 65536 ∧ v.toNat ≠ 32768 := by
  have hAll := List.all_eq_true.mp zetaAtom_ne_32768_all (off / 2) (List.mem_range.mpr (by omega))
  have h2 : 2 * (off / 2) = off := by omega
  dsimp only [zetaDecodeW16]; rw [zetaIdx, get?_idxTreeOfList, get?_idxTreeOfList, show Nat.add off 1 = off + 1 from rfl]
  refine ⟨_, rfl, BitVec.isLt _, ?_⟩
  dsimp only at hAll; rw [h2] at hAll
  intro hEq
  have hb0 := ((Ntt1024Rodata.zetaAtom.bytes[off]?).getD 0#8).isLt
  have hb1 := ((Ntt1024Rodata.zetaAtom.bytes[off + 1]?).getD 0#8).isLt
  have hSh : Nat.shiftLeft ((Ntt1024Rodata.zetaAtom.bytes[off + 1]?).getD 0#8).toFin.val 8 =
      ((Ntt1024Rodata.zetaAtom.bytes[off + 1]?).getD 0#8).toFin.val * 256 := by
    show _ <<< 8 = _; rw [Nat.shiftLeft_eq]
  have hLt : Nat.add ((Ntt1024Rodata.zetaAtom.bytes[off]?).getD 0#8).toFin.val (Nat.shiftLeft ((Ntt1024Rodata.zetaAtom.bytes[off + 1]?).getD 0#8).toFin.val 8) < 2 ^ 16 := by
    rw [hSh]; change _ + _ * 256 < 65536; omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt] at hEq
  rw [Nat.beq_eq.mpr hEq] at hAll; cases hAll

private structure PAff where
  c : Nat
  dk : Nat
  neg : Bool := false

private def PAff.const (n : Nat) : PAff := ⟨n, 0, false⟩
private def PAff.isConst (a : PAff) : Bool := Nat.beq a.dk 0
private def PAff.wf (kMax : Nat) (a : PAff) : Bool := !a.neg || Nat.ble (Nat.mul a.dk kMax) a.c
private def PAff.eval (a : PAff) (k : Nat) : Nat := if a.neg then Nat.sub a.c (Nat.mul a.dk k) else Nat.add a.c (Nat.mul a.dk k)
private def PAff.minVal (kMax : Nat) (a : PAff) : Nat := if a.neg then Nat.sub a.c (Nat.mul a.dk kMax) else a.c
private def PAff.maxVal (kMax : Nat) (a : PAff) : Nat := if a.neg then a.c else Nat.add a.c (Nat.mul a.dk kMax)
private def PAff.shiftK (a : PAff) : PAff := if a.neg then ⟨Nat.sub a.c a.dk, a.dk, true⟩ else ⟨Nat.add a.c a.dk, a.dk, false⟩
private def PAff.substK (k : Nat) (a : PAff) : PAff := ⟨a.eval k, 0, false⟩
private def PAff.beq (a b : PAff) : Bool := Nat.beq a.c b.c && Nat.beq a.dk b.dk && (a.neg == b.neg)

private theorem PAff.beq_eq {a b : PAff} (h : a.beq b = true) : a = b := by
  rcases a with ⟨c1, d1, n1⟩; rcases b with ⟨c2, d2, n2⟩
  simp only [PAff.beq, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl

private def PAff.addConst (kMax : Nat) (a : PAff) (k : Nat) : Option PAff :=
  if Nat.ble 18446744073709547520 k && Nat.blt k 18446744073709551616 then
    let d := Nat.sub 18446744073709551616 k
    if Nat.ble d (a.minVal kMax) then some ⟨Nat.sub a.c d, a.dk, a.neg⟩ else none
  else
    let r : PAff := ⟨Nat.add a.c k, a.dk, a.neg⟩
    if Nat.blt (r.maxVal kMax) 18446744073709551616 then some r else none

private def PAff.addAff (kMax : Nat) (a b : PAff) : Option PAff :=
  if b.isConst then a.addConst kMax b.c
  else if a.isConst then b.addConst kMax a.c
  else if a.neg == b.neg then
    let r : PAff := ⟨Nat.add a.c b.c, Nat.add a.dk b.dk, a.neg⟩
    if r.wf kMax && Nat.blt (r.maxVal kMax) 18446744073709551616 then some r else none
  else none

private theorem PAff.isConst_eval {a : PAff} (hc : a.isConst = true) (k : Nat) : a.eval k = a.c := by
  have hd : a.dk = 0 := Nat.beq_eq.mp hc
  rcases a with ⟨c, dk, neg⟩; dsimp only at hd; subst hd
  cases neg <;> simp [PAff.eval]

private theorem PAff.minVal_le_eval {a : PAff} {k kMax : Nat} (hk : k ≤ kMax) : a.minVal kMax ≤ a.eval k := by
  rcases a with ⟨c, dk, neg⟩; cases neg <;> simp only [PAff.minVal, PAff.eval, ↓reduceIte, Bool.false_eq_true, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  · omega
  · exact Nat.sub_le_sub_left (Nat.mul_le_mul_left dk hk) c

private theorem PAff.eval_le_maxVal {a : PAff} {k kMax : Nat} (hk : k ≤ kMax) : a.eval k ≤ a.maxVal kMax := by
  rcases a with ⟨c, dk, neg⟩; cases neg <;> simp only [PAff.maxVal, PAff.eval, ↓reduceIte, Bool.false_eq_true, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left dk hk) c
  · exact Nat.sub_le c (dk * k)

private theorem PAff.eval_shiftK {a : PAff} {k kMax : Nat} (hWf : a.wf kMax = true) (hk : k < kMax) :
    a.shiftK.eval k = a.eval (k + 1) := by
  rcases a with ⟨c, dk, neg⟩; cases neg
  · simp only [PAff.shiftK, PAff.eval, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq]; rw [Nat.mul_succ]; omega
  · simp only [PAff.wf, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.mul_eq] at hWf
    simp only [PAff.shiftK, PAff.eval, ↓reduceIte, Nat.sub_eq, Nat.mul_eq]
    have h1 : dk * (k + 1) ≤ c := Nat.le_trans (Nat.mul_le_mul_left dk hk) hWf
    rw [Nat.mul_succ] at h1 ⊢; omega

private theorem PAff.wf_shiftK {a : PAff} {kMax : Nat} (hWf : a.wf kMax = true) (hk : 1 ≤ kMax) :
    a.shiftK.wf (kMax - 1) = true := by
  rcases a with ⟨c, dk, neg⟩; cases neg
  · rfl
  · simp only [PAff.shiftK, PAff.wf, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.mul_eq, Nat.sub_eq, ↓reduceIte] at hWf ⊢
    have hmul : dk * (kMax - 1) + dk = dk * kMax := by
      cases kMax with | zero => omega | succ m => simp [Nat.mul_succ]
    omega

private theorem PAff.addConst_sound {a r : PAff} {k kMax c : Nat}
    (hWf : a.wf kMax = true) (hk : k ≤ kMax) (h : a.addConst kMax c = some r) :
    r.wf kMax = true ∧ BitVec.ofNat 64 (r.eval k) = BitVec.ofNat 64 (a.eval k) + BitVec.ofNat 64 c := by
  dsimp only [PAff.addConst] at h
  by_cases hNeg : (Nat.ble 18446744073709547520 c && Nat.blt c 18446744073709551616) = true
  · simp only [hNeg, ↓reduceIte] at h
    split at h; swap; · cases h
    rename_i hLe; cases h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hNeg
    have hLe' : 18446744073709551616 - c ≤ a.minVal kMax := Nat.ble_eq.mp hLe
    have hMin := a.minVal_le_eval hk
    have hWfR : (PAff.mk (Nat.sub a.c (Nat.sub 18446744073709551616 c)) a.dk a.neg).wf kMax = true := by
      rcases a with ⟨ac, adk, aneg⟩; cases aneg
      · rfl
      · simp only [PAff.wf, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.mul_eq] at hWf ⊢
        simp only [PAff.minVal, ↓reduceIte, Nat.sub_eq, Nat.mul_eq] at hLe'
        change adk * kMax ≤ ac - (18446744073709551616 - c); omega
    refine ⟨hWfR, ?_⟩
    have hEv : (PAff.mk (Nat.sub a.c (Nat.sub 18446744073709551616 c)) a.dk a.neg).eval k = a.eval k - (18446744073709551616 - c) := by
      rcases a with ⟨ac, adk, aneg⟩; cases aneg
      · simp only [PAff.eval, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
        simp only [PAff.minVal, Bool.false_eq_true, ↓reduceIte] at hLe'; omega
      · simp only [PAff.eval, ↓reduceIte, Nat.sub_eq, Nat.mul_eq]
        simp only [PAff.minVal, ↓reduceIte, Nat.sub_eq, Nat.mul_eq] at hLe'
        have : adk * k ≤ adk * kMax := Nat.mul_le_mul_left adk hk; omega
    rw [hEv]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
    have hSub : a.eval k - (2 ^ 64 - c) + 2 ^ 64 = a.eval k + c := by omega
    rw [show (a.eval k - (18446744073709551616 - c)) % 2 ^ 64 = (a.eval k - (2 ^ 64 - c) + 2 ^ 64) % 2 ^ 64 by rw [Nat.add_mod_right]; rfl,
        hSub, Nat.mod_add_mod, Nat.add_mod_mod]
  · simp only [hNeg, Bool.false_eq_true, ↓reduceIte] at h
    split at h; swap; · cases h
    rename_i hLt; cases h
    have hWfR : (PAff.mk (Nat.add a.c c) a.dk a.neg).wf kMax = true := by
      rcases a with ⟨ac, adk, aneg⟩; cases aneg; · rfl
      · simp only [PAff.wf, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.mul_eq] at hWf ⊢; change adk * kMax ≤ ac + c; omega
    refine ⟨hWfR, ?_⟩
    have hEv : (PAff.mk (Nat.add a.c c) a.dk a.neg).eval k = a.eval k + c := by
      rcases a with ⟨ac, adk, aneg⟩; cases aneg
      · simp only [PAff.eval, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq]; omega
      · simp only [PAff.wf, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.mul_eq] at hWf
        simp only [PAff.eval, ↓reduceIte, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
        have : adk * k ≤ adk * kMax := Nat.mul_le_mul_left adk hk; omega
    rw [hEv]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem PAff.addConst_maxVal_lt {a r : PAff} {kMax c : Nat}
    (hA : a.maxVal kMax < 2 ^ 64) (h : a.addConst kMax c = some r) : r.maxVal kMax < 2 ^ 64 := by
  dsimp only [PAff.addConst] at h
  by_cases hNeg : (Nat.ble 18446744073709547520 c && Nat.blt c 18446744073709551616) = true
  · simp only [hNeg, ↓reduceIte] at h; split at h; swap; · cases h
    cases h; rcases a with ⟨ac, adk, aneg⟩; cases aneg <;> simp only [PAff.maxVal, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at hA ⊢ <;> omega
  · simp only [hNeg, Bool.false_eq_true, ↓reduceIte] at h; split at h; swap; · cases h
    rename_i hLt; cases h; exact Nat.blt_eq.mp hLt

private theorem PAff.addAff_sound {a b r : PAff} {k kMax : Nat}
    (hWfA : a.wf kMax = true) (hWfB : b.wf kMax = true) (hk : k ≤ kMax) (h : a.addAff kMax b = some r) :
    r.wf kMax = true ∧ BitVec.ofNat 64 (r.eval k) = BitVec.ofNat 64 (a.eval k) + BitVec.ofNat 64 (b.eval k) := by
  dsimp only [PAff.addAff] at h
  by_cases hb : b.isConst = true
  · simp only [hb, ↓reduceIte] at h; rw [b.isConst_eval hb]; exact a.addConst_sound hWfA hk h
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    by_cases ha : a.isConst = true
    · simp only [ha, ↓reduceIte] at h; rw [a.isConst_eval ha, BitVec.add_comm]; exact b.addConst_sound hWfB hk h
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
      split at h; swap; · cases h
      rename_i hNegEq; split at h; swap; · cases h
      rename_i hCond; cases h
      simp only [Bool.and_eq_true] at hCond
      refine ⟨hCond.1, ?_⟩
      have hEv : (PAff.mk (Nat.add a.c b.c) (Nat.add a.dk b.dk) a.neg).eval k = a.eval k + b.eval k := by
        rcases a with ⟨ac, adk, aneg⟩; rcases b with ⟨bc, bdk, bneg⟩
        have hne : aneg = bneg := beq_iff_eq.mp hNegEq; subst hne
        cases aneg
        · simp only [PAff.eval, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq]; rw [Nat.add_mul]; omega
        · simp only [PAff.wf, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.mul_eq] at hWfA hWfB
          simp only [PAff.eval, ↓reduceIte, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
          have h1 : adk * k ≤ ac := Nat.le_trans (Nat.mul_le_mul_left adk hk) hWfA
          have h2 : bdk * k ≤ bc := Nat.le_trans (Nat.mul_le_mul_left bdk hk) hWfB
          rw [Nat.add_mul]; omega
      rw [hEv]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_add, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem PAff.addAff_maxVal_lt {a b r : PAff} {kMax : Nat}
    (hA : a.maxVal kMax < 2 ^ 64) (hB : b.maxVal kMax < 2 ^ 64) (h : a.addAff kMax b = some r) :
    r.maxVal kMax < 2 ^ 64 := by
  dsimp only [PAff.addAff] at h
  by_cases hb : b.isConst = true
  · simp only [hb, ↓reduceIte] at h; exact a.addConst_maxVal_lt hA h
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    by_cases ha : a.isConst = true
    · simp only [ha, ↓reduceIte] at h; exact b.addConst_maxVal_lt hB h
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
      split at h; swap; · cases h
      split at h; swap; · cases h
      rename_i hCond; cases h; simp only [Bool.and_eq_true, Nat.blt_eq] at hCond; exact hCond.2

private theorem PAff.eval_eq_end_iff {a : PAff} {k kMax : Nat}
    (hWf : a.wf kMax = true) (hNe0 : a.isConst = false) (hk : k ≤ kMax) :
    a.eval k = a.eval kMax ↔ k = kMax := by
  have hDk : a.dk > 0 := by
    have : a.dk ≠ 0 := fun h0 => by simp [PAff.isConst, h0] at hNe0
    omega
  rcases a with ⟨ac, adk, aneg⟩; dsimp only at hDk
  cases aneg
  · simp only [PAff.eval, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq]
    constructor
    · intro h; have : adk * k = adk * kMax := by omega
      exact Nat.eq_of_mul_eq_mul_left hDk this
    · intro h; rw [h]
  · simp only [PAff.wf, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.mul_eq] at hWf
    simp only [PAff.eval, ↓reduceIte, Nat.sub_eq, Nat.mul_eq]
    have h1 : adk * k ≤ adk * kMax := Nat.mul_le_mul_left adk hk
    constructor
    · intro h; have : adk * k = adk * kMax := by omega
      exact Nat.eq_of_mul_eq_mul_left hDk this
    · intro h; rw [h]

private inductive PAffVal where
  | any | ptr (b : Nat) (a : PAff) | ro (s : Nat) (a : PAff) | roPage (s o : Nat) | roPageOff (s o : Nat)
  | u64 (a : PAff) | u32 (a : PAff) | val (v : Val) | ne32768 (w : W) | neZero32 | subK | boolK (isNe : Bool)

private def PAffVal.ofPVal : PVal → PAffVal
  | .any => .any
  | .ptr b o => .ptr b (.const o)
  | .ro s o => .ro s (.const o)
  | .roPage s o => .roPage s o
  | .roPageOff s o => .roPageOff s o
  | .val (.int .w64 x) => .u64 (.const x.toFin.val)
  | .val v => .val v

private def PAffVal.toGVal (k : Nat) : PAffVal → GVal
  | .any | .ne32768 _ | .neZero32 | .subK | .boolK _ => .any
  | .ptr b a => .ptr b (a.eval k)
  | .ro s a => .ro s (a.eval k)
  | .roPage s o => .roPage s o
  | .roPageOff s o => .roPageOff s o
  | .u64 a => .val (.int .w64 (BitVec.ofNat 64 (a.eval k)))
  | .u32 a => .val (.int .w32 (BitVec.ofNat 32 (a.eval k)))
  | .val v => .val v

private def PAffVal.Matches (ctx : GCtx) (k kMax : Nat) : PAffVal → Val → Prop
  | .any, _ => True
  | .ptr b a, v => a.wf kMax = true ∧ v = .int .w64 (gBases ctx b + BitVec.ofNat 64 (a.eval k))
  | .ro s a, v => a.wf kMax = true ∧ v = .int .w64 (kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 (a.eval k))
  | .roPage s o, v => v = .int .w64 ((kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 o) &&& 0xfffffffffffff000#64)
  | .roPageOff s o, v => v = .int .w64 ((kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 o) &&& 0xfff#64)
  | .u64 a, v => a.wf kMax = true ∧ a.maxVal kMax < 2 ^ 64 ∧ v = .int .w64 (BitVec.ofNat 64 (a.eval k))
  | .u32 a, v => a.wf kMax = true ∧ a.maxVal kMax < 2 ^ 32 ∧ v = .int .w32 (BitVec.ofNat 32 (a.eval k))
  | .val x, v => v = x
  | .ne32768 w, v => ∃ x : BitVec w.bits, v = .int w x ∧ x.toNat < 65536 ∧ x.toNat ≠ 32768
  | .neZero32, v => ∃ x : BitVec 32, v = .int .w32 x ∧ x ≠ 0#32
  | .subK, v => ∃ x : BitVec 64, v = .int .w64 x ∧ (x = 0#64 ↔ k = kMax)
  | .boolK isNe, v => v = .bool (if isNe then decide (k ≠ kMax) else decide (k = kMax))

private theorem PAffVal.toGVal_matches {ctx : GCtx} {k kMax : Nat} {pv : PAffVal} {v : Val}
    (h : pv.Matches ctx k kMax v) : (pv.toGVal k).Matches ctx v := by
  cases pv with
  | any | ne32768 _ | neZero32 | subK | boolK _ => trivial
  | ptr _ _ | ro _ _ => exact h.2
  | u64 _ | u32 _ => exact h.2.2
  | roPage _ _ | roPageOff _ _ | val _ => exact h

private theorem PAffVal.ofPVal_matches {ctx : GCtx} {pv : PVal} {v : Val}
    (h : pv.toGVal.Matches ctx v) : (PAffVal.ofPVal pv).Matches ctx 0 0 v := by
  cases pv with
  | any => trivial
  | ptr _ _ | ro _ _ => exact ⟨rfl, h⟩
  | roPage _ _ | roPageOff _ _ => exact h
  | val x =>
    cases x with
    | int w bv =>
      cases w with
      | w64 =>
        refine ⟨rfl, ?_, ?_⟩
        · simp only [PAff.const, PAff.maxVal, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.zero_mul, Nat.add_zero]; exact bv.isLt
        · dsimp only [PVal.toGVal, GVal.Matches] at h; subst h; congr 1
          apply BitVec.eq_of_toNat_eq; simp [PAff.const, PAff.eval]
      | w8 | w16 | w32 => exact h
    | bool _ | v128 _ => exact h

private def PAffVal.shiftK : PAffVal → PAffVal
  | .ptr b a => .ptr b a.shiftK | .ro s a => .ro s a.shiftK | .u64 a => .u64 a.shiftK | .u32 a => .u32 a.shiftK | x => x

private def PAffVal.substK (k : Nat) : PAffVal → PAffVal
  | .ptr b a => .ptr b (a.substK k) | .ro s a => .ro s (a.substK k) | .u64 a => .u64 (a.substK k) | .u32 a => .u32 (a.substK k)
  | .ne32768 _ | .neZero32 | .subK | .boolK _ => .any | x => x

private def PAffVal.wf (kMax : Nat) : PAffVal → Bool
  | .ptr _ a | .ro _ a => a.wf kMax
  | .u64 a => a.wf kMax && Nat.blt (a.maxVal kMax) 18446744073709551616
  | .u32 a => a.wf kMax && Nat.blt (a.maxVal kMax) 4294967296
  | .subK | .boolK _ => false
  | _ => true

private def PAffVal.sub : PAffVal → PAffVal → Bool
  | _, .any => true
  | .ptr b1 a1, .ptr b2 a2 => Nat.beq b1 b2 && a1.beq a2
  | .ro s1 a1, .ro s2 a2 => Nat.beq s1 s2 && a1.beq a2
  | .roPage s1 o1, .roPage s2 o2 => Nat.beq s1 s2 && Nat.beq o1 o2
  | .roPageOff s1 o1, .roPageOff s2 o2 => Nat.beq s1 s2 && Nat.beq o1 o2
  | .u64 a1, .u64 a2 => a1.beq a2
  | .u32 a1, .u32 a2 => a1.beq a2
  | .val v1, .val v2 => v1 == v2
  | .ne32768 w1, .ne32768 w2 => w1 == w2
  | .neZero32, .neZero32 => true
  | _, _ => false

private def pAffListSub : List PAffVal → List PAffVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.sub y && pAffListSub xs ys
  | _, _ => false

private theorem PAffVal.sub_matches {ctx : GCtx} {k kMax : Nat} {a b : PAffVal} {v : Val}
    (hs : a.sub b = true) (hm : a.Matches ctx k kMax v) : b.Matches ctx k kMax v := by
  cases b with
  | any => trivial
  | ptr b2 a2 => cases a <;> try cases hs
                 simp only [PAffVal.sub, Bool.and_eq_true, Nat.beq_eq] at hs; rcases hs with ⟨rfl, ha⟩; rw [PAff.beq_eq ha] at hm; exact hm
  | ro s2 a2 => cases a <;> try cases hs
                simp only [PAffVal.sub, Bool.and_eq_true, Nat.beq_eq] at hs; rcases hs with ⟨rfl, ha⟩; rw [PAff.beq_eq ha] at hm; exact hm
  | roPage s2 o2 => cases a <;> try cases hs
                    simp only [PAffVal.sub, Bool.and_eq_true, Nat.beq_eq] at hs; rcases hs with ⟨rfl, rfl⟩; exact hm
  | roPageOff s2 o2 => cases a <;> try cases hs
                       simp only [PAffVal.sub, Bool.and_eq_true, Nat.beq_eq] at hs; rcases hs with ⟨rfl, rfl⟩; exact hm
  | u64 a2 => cases a <;> try cases hs
              rw [PAff.beq_eq hs] at hm; exact hm
  | u32 a2 => cases a <;> try cases hs
              rw [PAff.beq_eq hs] at hm; exact hm
  | val v2 => cases a <;> try cases hs
              have hEq : _ = v2 := beq_iff_eq.mp hs; rw [hEq] at hm; exact hm
  | ne32768 w2 => cases a <;> try cases hs
                  have hEq : _ = w2 := beq_iff_eq.mp hs; rw [hEq] at hm; exact hm
  | neZero32 => cases a <;> cases hs
                exact hm
  | subK | boolK _ => cases a <;> cases hs

private theorem PAffVal.shiftK_matches {ctx : GCtx} {k kMax : Nat} {a : PAffVal} {v : Val}
    (hWf : a.wf kMax = true) (hk : k < kMax) (hm : a.shiftK.Matches ctx k kMax v) :
    a.Matches ctx (k + 1) kMax v := by
  cases a with
  | any | roPage _ _ | roPageOff _ _ | val _ | ne32768 _ | neZero32 => exact hm
  | ptr b pa => exact ⟨hWf, by rw [← pa.eval_shiftK hWf hk]; exact hm.2⟩
  | ro s pa => exact ⟨hWf, by rw [← pa.eval_shiftK hWf hk]; exact hm.2⟩
  | u64 pa =>
    simp only [PAffVal.wf, Bool.and_eq_true, Nat.blt_eq] at hWf
    exact ⟨hWf.1, hWf.2, by rw [← pa.eval_shiftK hWf.1 hk]; exact hm.2.2⟩
  | u32 pa =>
    simp only [PAffVal.wf, Bool.and_eq_true, Nat.blt_eq] at hWf
    exact ⟨hWf.1, hWf.2, by rw [← pa.eval_shiftK hWf.1 hk]; exact hm.2.2⟩
  | subK | boolK _ => cases hWf

private theorem PAffVal.substK_matches {ctx : GCtx} {k kMax : Nat} {a : PAffVal} {v : Val}
    (hk : k ≤ kMax) (hm : a.Matches ctx k kMax v) : (a.substK k).Matches ctx 0 0 v := by
  cases a with
  | any | ne32768 _ | neZero32 | subK | boolK _ => trivial
  | roPage _ _ | roPageOff _ _ | val _ => exact hm
  | ptr b pa => exact ⟨rfl, by simpa [PAff.substK, PAff.eval] using hm.2⟩
  | ro s pa => exact ⟨rfl, by simpa [PAff.substK, PAff.eval] using hm.2⟩
  | u64 pa => exact ⟨rfl, by simpa [PAff.substK, PAff.maxVal] using Nat.lt_of_le_of_lt (pa.eval_le_maxVal hk) hm.2.1, by simpa [PAff.substK, PAff.eval] using hm.2.2⟩
  | u32 pa => exact ⟨rfl, by simpa [PAff.substK, PAff.maxVal] using Nat.lt_of_le_of_lt (pa.eval_le_maxVal hk) hm.2.1, by simpa [PAff.substK, PAff.eval] using hm.2.2⟩

private def attachStride (v : PAffVal) (dk : Nat) (neg : Bool) : Option PAffVal :=
  match v with
  | .ptr b a => if a.isConst then some (.ptr b ⟨a.c, dk, neg⟩) else none
  | .ro s a => if a.isConst then some (.ro s ⟨a.c, dk, neg⟩) else none
  | .u64 a => if a.isConst then some (.u64 ⟨a.c, dk, neg⟩) else none
  | _ => none

private def attachStrides (args : List PAffVal) : List (Nat × Nat × Bool) → Option (List PAffVal)
  | [] => some args
  | (idx, dk, neg) :: rest =>
    match args[idx]? with
    | none => none
    | some v => match attachStride v dk neg with
      | none => none
      | some v' => attachStrides (args.set idx v') rest

private theorem attachStride_matches0 {ctx : GCtx} {kMax dk : Nat} {neg : Bool} {v v' : PAffVal} {x : Val}
    (hAt : attachStride v dk neg = some v') (hWf : v'.wf kMax = true) (hm : v.Matches ctx 0 0 x) :
    v'.Matches ctx 0 kMax x := by
  cases v with
  | ptr b a =>
    dsimp only [attachStride] at hAt; split at hAt; swap; · cases hAt
    rename_i hc; cases hAt
    refine ⟨hWf, ?_⟩
    have h0 : (PAff.mk a.c dk neg).eval 0 = a.eval 0 := by rw [a.isConst_eval hc]; cases neg <;> simp [PAff.eval]
    rw [h0]; exact hm.2
  | ro s a =>
    dsimp only [attachStride] at hAt; split at hAt; swap; · cases hAt
    rename_i hc; cases hAt
    refine ⟨hWf, ?_⟩
    have h0 : (PAff.mk a.c dk neg).eval 0 = a.eval 0 := by rw [a.isConst_eval hc]; cases neg <;> simp [PAff.eval]
    rw [h0]; exact hm.2
  | u64 a =>
    dsimp only [attachStride] at hAt; split at hAt; swap; · cases hAt
    rename_i hc; cases hAt
    simp only [PAffVal.wf, Bool.and_eq_true, Nat.blt_eq] at hWf
    refine ⟨hWf.1, hWf.2, ?_⟩
    have h0 : (PAff.mk a.c dk neg).eval 0 = a.eval 0 := by rw [a.isConst_eval hc]; cases neg <;> simp [PAff.eval]
    rw [h0]; exact hm.2.2
  | _ => cases hAt

private def PAffVal.noK : PAffVal → Bool
  | .ptr _ pa | .ro _ pa | .u64 pa | .u32 pa => pa.isConst
  | .subK | .boolK _ => false
  | _ => true

private theorem pAffVal_const_anyK {ctx : GCtx} {kMax : Nat} {a : PAffVal} {x : Val}
    (hNoK : a.noK = true) (hWf : a.wf kMax = true) (hm : a.Matches ctx 0 0 x) : a.Matches ctx 0 kMax x := by
  cases a with
  | any | roPage _ _ | roPageOff _ _ | val _ | ne32768 _ | neZero32 => exact hm
  | ptr b pa => exact ⟨hWf, hm.2⟩
  | ro s pa => exact ⟨hWf, hm.2⟩
  | u64 pa => simp only [PAffVal.wf, Bool.and_eq_true, Nat.blt_eq] at hWf; exact ⟨hWf.1, hWf.2, hm.2.2⟩
  | u32 pa => simp only [PAffVal.wf, Bool.and_eq_true, Nat.blt_eq] at hWf; exact ⟨hWf.1, hWf.2, hm.2.2⟩
  | subK | boolK _ => cases hNoK

private theorem forall₂_of_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      (∀ i (h1 : i < xs.length) (h2 : i < ys.length), R xs[i] ys[i]) → List.Forall₂ R xs ys
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hLen, h =>
    .cons (h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      (forall₂_of_getElem (Nat.succ.inj hLen) fun i h1 h2 => h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))

private theorem forall₂_getElem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ∀ i (h1 : i < xs.length) (h2 : i < ys.length), R xs[i] ys[i] := by
  induction h with
  | nil => intro _ h1 _; cases h1
  | cons hx _ ih => intro i h1 h2; cases i with | zero => exact hx | succ j => exact ih j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem attachStrides_matches0 {ctx : GCtx} {kMax : Nat} :
    ∀ {strides : List (Nat × Nat × Bool)} {args kArgs : List PAffVal} {vs : List Val},
      attachStrides args strides = some kArgs →
      kArgs.all (PAffVal.wf kMax) = true →
      List.Forall₂ (PAffVal.Matches ctx 0 0) args vs →
      args.all PAffVal.noK = true →
      List.Forall₂ (PAffVal.Matches ctx 0 kMax) kArgs vs
  | [], args, kArgs, vs, hAt, hWf, hm, hNoK => by
    cases hAt
    have hGo : ∀ {xs vs}, List.Forall₂ (PAffVal.Matches ctx 0 0) xs vs →
        xs.all (PAffVal.wf kMax) = true → xs.all PAffVal.noK = true →
        List.Forall₂ (PAffVal.Matches ctx 0 kMax) xs vs := by
      intro xs vs h; induction h with
      | nil => intros; exact .nil
      | cons h1 _ ih =>
        intro hw hn; simp only [List.all_cons, Bool.and_eq_true] at hw hn
        exact .cons (pAffVal_const_anyK hn.1 hw.1 h1) (ih hw.2 hn.2)
    exact hGo hm hWf hNoK
  | (idx, dk, neg) :: rest, args, kArgs, vs, hAt, hWf, hm, hNoK => by
    dsimp only [attachStrides] at hAt
    cases hG : args[idx]? with
    | none => rw [hG] at hAt; cases hAt
    | some v =>
      rw [hG] at hAt; dsimp only at hAt
      cases hS : attachStride v dk neg with
      | none => rw [hS] at hAt; cases hAt
      | some v' =>
        rw [hS] at hAt
        have hSetMatches : List.Forall₂ (PAffVal.Matches ctx 0 kMax) kArgs vs := by
          -- Directly prove by showing kArgs[i] matches vs[i] via general helper:
          have hStep : ∀ (l : List PAffVal) (st : List (Nat × Nat × Bool)) (res : List PAffVal),
              attachStrides l st = some res →
              res.length = l.length ∧ ∀ i (hi : i < l.length),
                res[i]? = l[i]? ∨ ∃ dk' neg' v0, l[i]? = some v0 ∧ res[i]? = some (match v0 with
                  | .ptr b a => .ptr b ⟨a.c, dk', neg'⟩ | .ro s a => .ro s ⟨a.c, dk', neg'⟩ | .u64 a => .u64 ⟨a.c, dk', neg'⟩ | x => x) ∧
                  match v0 with | .ptr _ a | .ro _ a | .u64 a => a.isConst = true | _ => False := by
            intro l st; induction st generalizing l with
            | nil => intro res hr; cases hr; exact ⟨rfl, fun _ _ => Or.inl rfl⟩
            | cons p ps ih =>
              rcases p with ⟨j, dj, nj⟩; intro res hr; dsimp only [attachStrides] at hr
              cases hg : l[j]? with | none => rw [hg] at hr; cases hr | some vj =>
              rw [hg] at hr; dsimp only at hr
              cases hs : attachStride vj dj nj with | none => rw [hs] at hr; cases hr | some vj' =>
              rw [hs] at hr
              obtain ⟨hLen, hEl⟩ := ih (l.set j vj') res hr
              refine ⟨by rw [hLen, List.length_set], fun i hi => ?_⟩
              rcases hEl i (by rw [List.length_set]; exact hi) with hEq | ⟨dk', neg', v0, hv0, hres, hc0⟩
              · by_cases hij : i = j
                · subst hij; right
                  rw [List.getElem?_set_self (by have := List.getElem?_eq_some_iff.mp hg; omega)] at hEq
                  cases vj with
                  | ptr b a =>
                    dsimp only [attachStride] at hs; split at hs; swap; · cases hs
                    rename_i hc; cases hs; exact ⟨dj, nj, .ptr b a, hg, hEq, hc⟩
                  | ro s a =>
                    dsimp only [attachStride] at hs; split at hs; swap; · cases hs
                    rename_i hc; cases hs; exact ⟨dj, nj, .ro s a, hg, hEq, hc⟩
                  | u64 a =>
                    dsimp only [attachStride] at hs; split at hs; swap; · cases hs
                    rename_i hc; cases hs; exact ⟨dj, nj, .u64 a, hg, hEq, hc⟩
                  | _ => cases hs
                · left; rwa [List.getElem?_set_ne (Ne.symm hij)] at hEq
              · by_cases hij : i = j
                · subst hij
                  rw [List.getElem?_set_self (by have := List.getElem?_eq_some_iff.mp hg; omega), Option.some.injEq] at hv0
                  subst hv0; right
                  cases vj with
                  | ptr b a =>
                    dsimp only [attachStride] at hs; split at hs; swap; · cases hs
                    rename_i hc; cases hs; exact ⟨dk', neg', .ptr b a, hg, hres, hc⟩
                  | ro s a =>
                    dsimp only [attachStride] at hs; split at hs; swap; · cases hs
                    rename_i hc; cases hs; exact ⟨dk', neg', .ro s a, hg, hres, hc⟩
                  | u64 a =>
                    dsimp only [attachStride] at hs; split at hs; swap; · cases hs
                    rename_i hc; cases hs; exact ⟨dk', neg', .u64 a, hg, hres, hc⟩
                  | _ => cases hs
                · rw [List.getElem?_set_ne (Ne.symm hij)] at hv0; exact Or.inr ⟨dk', neg', v0, hv0, hres, hc0⟩
          have hFull : attachStrides args ((idx, dk, neg) :: rest) = some kArgs := by simp [attachStrides, hG, hS, hAt]
          obtain ⟨hLen, hEl⟩ := hStep args ((idx, dk, neg) :: rest) kArgs hFull
          have hLenV : args.length = vs.length := List.Forall₂.length_eq hm
          refine forall₂_of_getElem (by omega) fun i h1 h2 => ?_
          have hM0 : args[i].Matches ctx 0 0 vs[i] := forall₂_getElem hm i (by omega) h2
          have hWfI : kArgs[i].wf kMax = true := List.all_eq_true.mp hWf kArgs[i] (List.getElem_mem h1)
          rcases hEl i (by omega) with hEq | ⟨dk', neg', v0, hv0, hres, hc0⟩
          · rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hEq
            rw [hEq] at hWfI ⊢
            have hnk := List.all_eq_true.mp hNoK args[i] (List.getElem_mem (by omega))
            exact pAffVal_const_anyK hnk hWfI hM0
          · rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hv0
            rw [List.getElem?_eq_getElem h1, Option.some.injEq] at hres
            subst hv0; rw [hres] at hWfI ⊢
            cases hAi : args[i] with
            | ptr b a =>
              rw [hAi] at hc0 hM0 hWfI
              refine ⟨hWfI, ?_⟩
              have h0 : (PAff.mk a.c dk' neg').eval 0 = a.eval 0 := by rw [a.isConst_eval hc0]; cases neg' <;> simp [PAff.eval]
              rw [h0]; exact hM0.2
            | ro s a =>
              rw [hAi] at hc0 hM0 hWfI
              refine ⟨hWfI, ?_⟩
              have h0 : (PAff.mk a.c dk' neg').eval 0 = a.eval 0 := by rw [a.isConst_eval hc0]; cases neg' <;> simp [PAff.eval]
              rw [h0]; exact hM0.2
            | u64 a =>
              rw [hAi] at hc0 hM0 hWfI
              simp only [PAffVal.wf, Bool.and_eq_true, Nat.blt_eq] at hWfI
              refine ⟨hWfI.1, hWfI.2, ?_⟩
              have h0 : (PAff.mk a.c dk' neg').eval 0 = a.eval 0 := by rw [a.isConst_eval hc0]; cases neg' <;> simp [PAff.eval]
              rw [h0]; exact hM0.2.2
            | _ => rw [hAi] at hc0; exact False.elim hc0
        exact hSetMatches

private def pAffForceK {β : Type} (v : PAffVal) (cont : PAffVal → β) : β :=
  match v with
  | .ptr b a => forceNat a.c fun c' => forceNat a.dk fun d' => cont (.ptr b ⟨c', d', a.neg⟩)
  | .ro s a => forceNat a.c fun c' => forceNat a.dk fun d' => cont (.ro s ⟨c', d', a.neg⟩)
  | .u64 a => forceNat a.c fun c' => forceNat a.dk fun d' => cont (.u64 ⟨c', d', a.neg⟩)
  | .u32 a => forceNat a.c fun c' => forceNat a.dk fun d' => cont (.u32 ⟨c', d', a.neg⟩)
  | x => cont x

private theorem pAffForceK_eq {β : Type} (v : PAffVal) (cont : PAffVal → β) : pAffForceK v cont = cont v := by
  cases v <;> simp only [pAffForceK, forceNat_eq]

private def pAffPushK {β : Type} (fe : CEnv PAffVal) (v : PAffVal) (cont : CEnv PAffVal → β) : β :=
  pAffForceK v fun v' =>
    match fe with
    | .e0 r => cont (.e1 v' r) | .e1 a r => cont (.e2 v' a r) | .e2 a b r => cont (.e3 v' a b r)
    | .e3 a b c r => cont (.e4 v' a b c r) | .e4 a b c d r => cont (.e5 v' a b c d r)
    | .e5 a b c d e r => cont (.e6 v' a b c d e r) | .e6 a b c d e f r => cont (.e7 v' a b c d e f r)
    | .e7 a b c d e f g r => cont (.e0 (.mk v' a b c d e f g :: r))

private theorem pAffPushK_eq {β : Type} (fe : CEnv PAffVal) (v : PAffVal) (cont : CEnv PAffVal → β) :
    pAffPushK fe v cont = cont (fe.push v) := by
  dsimp only [pAffPushK]; rw [pAffForceK_eq]; cases fe <;> rfl

private def pAffPushAnyK {β : Type} (fe : CEnv PAffVal) (cont : CEnv PAffVal → β) : β :=
  match fe with
  | .e0 r => cont (.e1 .any r) | .e1 a r => cont (.e2 .any a r) | .e2 a b r => cont (.e3 .any a b r)
  | .e3 a b c r => cont (.e4 .any a b c r) | .e4 a b c d r => cont (.e5 .any a b c d r)
  | .e5 a b c d e r => cont (.e6 .any a b c d e r) | .e6 a b c d e f r => cont (.e7 .any a b c d e f r)
  | .e7 a b c d e f g r => cont (.e0 (.mk .any a b c d e f g :: r))

private theorem pAffPushAnyK_eq {β : Type} (fe : CEnv PAffVal) (cont : CEnv PAffVal → β) :
    pAffPushAnyK fe cont = cont (fe.push .any) := by cases fe <;> rfl

private def pAffOfArgsAux : List PAffVal → List (Chunk8 PAffVal) → CEnv PAffVal
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, acc => pAffOfArgsAux rest (.mk a7 a6 a5 a4 a3 a2 a1 a0 :: acc)
  | [a0, a1, a2, a3, a4, a5, a6], acc => .e7 a6 a5 a4 a3 a2 a1 a0 acc
  | [a0, a1, a2, a3, a4, a5], acc => .e6 a5 a4 a3 a2 a1 a0 acc
  | [a0, a1, a2, a3, a4], acc => .e5 a4 a3 a2 a1 a0 acc
  | [a0, a1, a2, a3], acc => .e4 a3 a2 a1 a0 acc
  | [a0, a1, a2], acc => .e3 a2 a1 a0 acc
  | [a0, a1], acc => .e2 a1 a0 acc
  | [a0], acc => .e1 a0 acc
  | [], acc => .e0 acc

private theorem pAffOfArgsAux_toList : ∀ (args : List PAffVal) (acc : List (Chunk8 PAffVal)),
    (pAffOfArgsAux args acc).toList = args.reverse ++ chunkListToList acc
  | [], _ => rfl | [_], _ => rfl | [_, _], _ => rfl | [_, _, _], _ => rfl | [_, _, _, _], _ => rfl
  | [_, _, _, _, _], _ => rfl | [_, _, _, _, _, _], _ => rfl | [_, _, _, _, _, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest, acc => by
    simp only [pAffOfArgsAux, pAffOfArgsAux_toList, chunkListToList, Chunk8.toList, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

private def pAffOfArgs (args : List PAffVal) : CEnv PAffVal := pAffOfArgsAux args []
private theorem pAffOfArgs_toList (args : List PAffVal) : (pAffOfArgs args).toList = args.reverse := by
  simp [pAffOfArgs, pAffOfArgsAux_toList, chunkListToList]

private def pAffEvalPure (kMax : Nat) (fe : CEnv PAffVal) (op : CorePureOp) (av : List VarId) : PAffVal :=
  match op with
  | .allocaAddr 0 (.ofNat n) => .ptr 0 (.const n)
  | .const .w64 v => .u64 (.const v.toFin.val)
  | .const w v => .val (.int w v)
  | .constBool b => .val (.bool b)
  | .const128 v => .val (.v128 v)
  | .tlsBase => .u64 (.const 0)
  | .symAddr s (.ofNat n) => match s with
    | 6 => .ro 6 (.const (add64Mod 0 n)) | 8 => .ro 6 (.const (add64Mod 134 n))
    | 10 => .ro 6 (.const (add64Mod 248 n)) | 12 => .ro 6 (.const (add64Mod 124 n))
    | _ => .ro s (.const (add64Mod 0 n))
  | .bin bop w => match av with
    | [v1, v2] => match bop, w with
      | .add, .w64 => match fe.get .any v1, fe.get .any v2 with
        | .ptr b a, .u64 x | .u64 x, .ptr b a => match a.addAff kMax x with | some r => .ptr b r | none => .any
        | .ro s a, .u64 x | .u64 x, .ro s a => match a.addAff kMax x with | some r => .ro s r | none => .any
        | .u64 a, .u64 b => match a.addAff kMax b with | some r => .u64 r | none => .any
        | .roPage s o, .roPageOff s' o' | .roPageOff s' o', .roPage s o => if Nat.beq s s' && Nat.beq o o' then .ro s (.const o) else .any
        | _, _ => .any
      | .sub, .w64 => match fe.get .any v1, fe.get .any v2 with
        | .u64 a, .u64 b =>
          if b.isConst then
            if !a.isConst && Nat.beq (a.eval kMax) b.c && a.wf kMax then .subK
            else if a.isConst then .u64 (.const (subMod 18446744073709551616 a.c b.c))
            else if Nat.ble b.c (a.minVal kMax) then .u64 ⟨Nat.sub a.c b.c, a.dk, a.neg⟩
            else .any
          else .any
        | .ptr bx a, .u64 b => if b.isConst && Nat.ble b.c (a.minVal kMax) then .ptr bx ⟨Nat.sub a.c b.c, a.dk, a.neg⟩ else .any
        | _, _ => .any
      | .sub, .w32 => match fe.get .any v1, fe.get .any v2 with
        | .ne32768 .w32, .val (.int .w32 y) => if Nat.beq y.toFin.val 32768 then .neZero32 else .any
        | .val (.int .w32 x), .val (.int .w32 y) => .val (.int .w32 (bv32OfNatFast (subMod 4294967296 x.toFin.val y.toFin.val)))
        | _, _ => .any
      | .or, .w64 => match fe.get .any v1, fe.get .any v2 with
        | .ptr b a, .u64 k | .u64 k, .ptr b a =>
          if k.isConst then
            if Nat.beq k.c 0 then .ptr b a
            else if Nat.beq b 0 && Nat.beq (Nat.land a.c 15) 0 && Nat.beq (Nat.land a.dk 15) 0 && Nat.blt k.c 16 then
              match a.addConst kMax k.c with | some r => .ptr 0 r | none => .any
            else .any
          else .any
        | .ro s a, .u64 k | .u64 k, .ro s a => if k.isConst && Nat.beq k.c 0 then .ro s a else .any
        | .u64 a, .u64 b =>
          if a.isConst && Nat.beq a.c 0 then .u64 b
          else if b.isConst && Nat.beq b.c 0 then .u64 a
          else if a.isConst && b.isConst then .u64 (.const (Nat.lor a.c b.c)) else .any
        | _, _ => .any
      | .and, .w64 => match fe.get .any v1, fe.get .any v2 with
        | .ro s a, .u64 k => if a.isConst && k.isConst then
            if Nat.beq k.c 18446744073709547520 then .roPage s a.c
            else if Nat.beq k.c 4095 then .roPageOff s a.c else .any
          else .any
        | .u64 a, .u64 b => if a.isConst && b.isConst then .u64 (.const (Nat.land a.c b.c)) else .any
        | _, _ => .any
      | .shl, .w64 => match fe.get .any v1, fe.get .any v2 with
        | .u64 a, .u64 s => if s.isConst && Nat.blt s.c 64 && !a.neg then
            let r : PAff := ⟨Nat.shiftLeft a.c s.c, Nat.shiftLeft a.dk s.c, false⟩
            if Nat.blt (r.maxVal kMax) 18446744073709551616 then .u64 r else .any
          else .any
        | _, _ => .any
      | _, _ => .any
    | _ => .any
  | .zext w1 .w64 => match av with
    | [v1] => match w1, fe.get .any v1 with
      | .w16, .ne32768 .w16 => .ne32768 .w64
      | .w32, .u32 a => .u64 a
      | .w32, .val (.int .w32 x) => .u64 (.const x.toFin.val)
      | .w16, .val (.int .w16 x) => .u64 (.const x.toFin.val)
      | _, _ => .any
    | _ => .any
  | .trunc .w64 .w32 => match av with
    | [v1] => match fe.get .any v1 with
      | .ne32768 .w64 => .ne32768 .w32
      | .u64 a =>
        if Nat.blt (a.maxVal kMax) 4294967296 then .u32 a
        else if a.isConst then .val (.int .w32 (bv32OfNatFast (Nat.land a.c 4294967295))) else .any
      | _ => .any
    | _ => .any
  | .cmp pred w => match pred, av with
    | .eq, [v1, v2] => match w, fe.get .any v1, fe.get .any v2 with
      | .w64, .subK, .u64 z | .w64, .u64 z, .subK => if z.isConst && Nat.beq z.c 0 then .boolK false else .any
      | .w64, .u64 a, .u64 b =>
        if a.isConst && b.isConst then .val (.bool (Nat.beq a.c b.c))
        else if b.isConst && !a.isConst && Nat.beq (a.eval kMax) b.c && a.wf kMax then .boolK false
        else if a.isConst && !b.isConst && Nat.beq (b.eval kMax) a.c && b.wf kMax then .boolK false
        else .any
      | .w32, .neZero32, .val (.int .w32 z) | .w32, .val (.int .w32 z), .neZero32 =>
        if Nat.beq z.toFin.val 0 then .val (.bool false) else .any
      | _, _, _ => .any
    | _, _ => .any
  | .boolNot => match av with
    | [v1] => match fe.get .any v1 with | .boolK b => .boolK (!b) | .val (.bool b) => .val (.bool (!b)) | _ => .any
    | _ => .any
  | _ => .any

private theorem pAffEvalPure_sound {ctx : GCtx} {ab : AllocaId → BitVec 64} {k kMax : Nat}
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0) (hk : k ≤ kMax)
    (fe : CEnv PAffVal) (op : CorePureOp) (av : List VarId) (args : List Val)
    (hm : List.Forall₂ (PAffVal.Matches ctx k kMax) (av.map fun v => fe.get .any v) args) :
    (pAffEvalPure kMax fe op av).Matches ctx k kMax (evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 op args) := by
  have hMod : ∀ (a b : Nat), BitVec.ofNat 64 (add64Mod a b) = BitVec.ofNat 64 a + BitVec.ofNat 64 b := fun a b => by
    rw [add64Mod_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]
  have hOrPtr : ∀ (b : Nat) (a : PAff) (kv : PAff) (va vb : Val),
      (PAffVal.ptr b a).Matches ctx k kMax va → (PAffVal.u64 kv).Matches ctx k kMax vb →
      (if kv.isConst then if Nat.beq kv.c 0 then PAffVal.ptr b a
        else if Nat.beq b 0 && Nat.beq (Nat.land a.c 15) 0 && Nat.beq (Nat.land a.dk 15) 0 && Nat.blt kv.c 16 then
          match a.addConst kMax kv.c with | some r => .ptr 0 r | none => .any
        else .any else .any).Matches ctx k kMax (.int .w64 ((gBases ctx b + BitVec.ofNat 64 (a.eval k)) ||| BitVec.ofNat 64 (kv.eval k))) := by
    intro b a kv va vb h1 h2; rcases h1 with ⟨hwA, _⟩; rcases h2 with ⟨_, _, _⟩
    split; swap; · trivial
    rename_i hkc; rw [kv.isConst_eval hkc]
    split
    · rename_i hz; have h0 : kv.c = 0 := Nat.beq_eq.mp hz; simp [h0, PAffVal.Matches, hwA]
    · split; swap; · trivial
      rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
      rcases hc with ⟨⟨⟨rfl, hc16⟩, hd16⟩, hlt16⟩
      cases hAdd : a.addConst kMax kv.c with
      | none => trivial
      | some r =>
        obtain ⟨hwR, hEqR⟩ := a.addConst_sound hwA hk hAdd
        refine ⟨hwR, ?_⟩
        have hEvMod : a.eval k % 16 = 0 := by
          rcases a with ⟨ac, adk, aneg⟩
          have h16c : ac % 16 = 0 := by rw [← Nat.and_two_pow_sub_one_eq_mod ac 4]; exact hc16
          have h16d : adk % 16 = 0 := by rw [← Nat.and_two_pow_sub_one_eq_mod adk 4]; exact hd16
          have h16m : (adk * k) % 16 = 0 := by rw [Nat.mul_mod, h16d]; simp
          cases aneg
          · simp only [PAff.eval, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq]; omega
          · simp only [PAff.wf, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.mul_eq] at hwA
            simp only [PAff.eval, ↓reduceIte, Nat.sub_eq, Nat.mul_eq]
            have : adk * k ≤ ac := Nat.le_trans (Nat.mul_le_mul_left adk hk) hwA; omega
        have hOr := bv64_align16_or hAlign hEvMod (show (BitVec.ofNat 64 kv.c).toFin.val < 16 by
          change (BitVec.ofNat 64 kv.c).toNat < 16; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt16)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : kv.c < 2 ^ 64)] at hOr
        rw [show gBases ctx 0 = ctx.ab0 from rfl, hOr, BitVec.ofNat_add, ← hEqR]
  cases op with
  | const w v =>
    cases w with
    | w64 =>
      refine ⟨rfl, ?_, ?_⟩
      · simp only [PAff.const, PAff.maxVal, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.zero_mul, Nat.add_zero]; exact v.isLt
      · dsimp only [evalCorePureOp, PAff.const, PAff.eval]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    | w8 | w16 | w32 => rfl
  | constBool _ | const128 _ => rfl
  | tlsBase => exact ⟨rfl, by simp [PAff.maxVal, PAff.const], by simp [evalCorePureOp, PAff.const, PAff.eval]⟩
  | allocaAddr aid off =>
    cases aid with | succ _ => trivial | zero => cases off with | negSucc _ => trivial | ofNat n =>
    refine ⟨rfl, ?_⟩; dsimp only [evalCorePureOp, gBases, PAff.const, PAff.eval]
    rw [hAb0, show Int.ofNat n = (n : Int) from rfl, BitVec.ofInt_natCast]; simp
  | symAddr s off =>
    cases off with | negSucc _ => trivial | ofNat n =>
    dsimp only [pAffEvalPure, evalCorePureOp]
    match s with
    | 8 => refine ⟨rfl, ?_⟩; congr 1; rw [show (PAff.const (add64Mod 134 n)).eval k = add64Mod 134 n by simp [PAff.const, PAff.eval], kyberDecRoBaseOff_sound ctx.pl (s := 8) (s0 := 6) (baseOff := 134) rfl, hMod, show Int.ofNat n = (n : Int) from rfl, BitVec.ofInt_natCast, BitVec.add_assoc]
    | 10 => refine ⟨rfl, ?_⟩; congr 1; rw [show (PAff.const (add64Mod 248 n)).eval k = add64Mod 248 n by simp [PAff.const, PAff.eval], kyberDecRoBaseOff_sound ctx.pl (s := 10) (s0 := 6) (baseOff := 248) rfl, hMod, show Int.ofNat n = (n : Int) from rfl, BitVec.ofInt_natCast, BitVec.add_assoc]
    | 12 => refine ⟨rfl, ?_⟩; congr 1; rw [show (PAff.const (add64Mod 124 n)).eval k = add64Mod 124 n by simp [PAff.const, PAff.eval], kyberDecRoBaseOff_sound ctx.pl (s := 12) (s0 := 6) (baseOff := 124) rfl, hMod, show Int.ofNat n = (n : Int) from rfl, BitVec.ofInt_natCast, BitVec.add_assoc]
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 11 | _ + 13 =>
      refine ⟨rfl, ?_⟩; congr 1; rw [show (PAff.const (add64Mod 0 n)).eval k = add64Mod 0 n by simp [PAff.const, PAff.eval], hMod, show Int.ofNat n = (n : Int) from rfl, BitVec.ofInt_natCast]; simp
  | bin bop w =>
    rcases av with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩ <;> try trivial
    rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; dsimp only [pAffEvalPure] at *
    cases bop with
    | add =>
      cases w with | w8 | w16 | w32 => trivial | w64 =>
      dsimp only; generalize fe.get .any v1 = a1 at h1 ⊢; generalize fe.get .any v2 = a2 at h2 ⊢
      split
      · rename_i b a x; cases hr : a.addAff kMax x with | none => trivial | some r =>
        obtain ⟨hwR, hEqR⟩ := a.addAff_sound h1.1 h2.1 hk hr
        rw [h1.2, h2.2.2]; exact ⟨hwR, congrArg (Val.int .w64) (show (gBases ctx b + BitVec.ofNat 64 (a.eval k)) + BitVec.ofNat 64 (x.eval k) = gBases ctx b + BitVec.ofNat 64 (r.eval k) by rw [BitVec.add_assoc, ← hEqR])⟩
      · rename_i x b a; cases hr : a.addAff kMax x with | none => trivial | some r =>
        obtain ⟨hwR, hEqR⟩ := a.addAff_sound h2.1 h1.1 hk hr
        rw [h1.2.2, h2.2]; exact ⟨hwR, congrArg (Val.int .w64) (show BitVec.ofNat 64 (x.eval k) + (gBases ctx b + BitVec.ofNat 64 (a.eval k)) = gBases ctx b + BitVec.ofNat 64 (r.eval k) by rw [BitVec.add_comm, BitVec.add_assoc, ← hEqR])⟩
      · rename_i s a x; cases hr : a.addAff kMax x with | none => trivial | some r =>
        obtain ⟨hwR, hEqR⟩ := a.addAff_sound h1.1 h2.1 hk hr
        rw [h1.2, h2.2.2]; exact ⟨hwR, congrArg (Val.int .w64) (show (kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 (a.eval k)) + BitVec.ofNat 64 (x.eval k) = kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 (r.eval k) by rw [BitVec.add_assoc, ← hEqR])⟩
      · rename_i x s a; cases hr : a.addAff kMax x with | none => trivial | some r =>
        obtain ⟨hwR, hEqR⟩ := a.addAff_sound h2.1 h1.1 hk hr
        rw [h1.2.2, h2.2]; exact ⟨hwR, congrArg (Val.int .w64) (show BitVec.ofNat 64 (x.eval k) + (kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 (a.eval k)) = kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 (r.eval k) by rw [BitVec.add_comm, BitVec.add_assoc, ← hEqR])⟩
      · rename_i a b; cases hr : a.addAff kMax b with | none => trivial | some r =>
        obtain ⟨hwR, hEqR⟩ := a.addAff_sound h1.1 h2.1 hk hr
        rw [h1.2.2, h2.2.2]; exact ⟨hwR, a.addAff_maxVal_lt h1.2.1 h2.2.1 hr, congrArg (Val.int .w64) hEqR.symm⟩
      · rename_i s o s' o'; split; swap; · trivial
        rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc; rcases hc with ⟨rfl, rfl⟩
        rw [h1, h2]; exact ⟨rfl, congrArg (Val.int .w64) (show ((kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 o) &&& 0xfffffffffffff000#64) + ((kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 o) &&& 0xfff#64) = kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 ((PAff.const o).eval k) by simpa [PAff.const, PAff.eval] using bv64_page_add_off (kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 o))⟩
      · rename_i s' o' s o; split; swap; · trivial
        rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc; rcases hc with ⟨rfl, rfl⟩
        rw [h1, h2]; exact ⟨rfl, congrArg (Val.int .w64) (show ((kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 o) &&& 0xfff#64) + ((kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 o) &&& 0xfffffffffffff000#64) = kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 ((PAff.const o).eval k) by rw [BitVec.add_comm]; simpa [PAff.const, PAff.eval] using bv64_page_add_off (kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 o))⟩
      · trivial
    | sub =>
      cases w with
      | w8 | w16 => trivial
      | w32 =>
        dsimp only; generalize fe.get .any v1 = a1 at h1 ⊢; generalize fe.get .any v2 = a2 at h2 ⊢
        split
        · rename_i y; split; swap; · trivial
          rename_i h32; have hy : y = 32768#32 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.beq_eq.mp h32))
          rcases h1 with ⟨x, hx, _, hne⟩; rw [hx, h2, hy]
          refine ⟨x - 32768#32, rfl, fun h0 => hne ?_⟩
          have hxEq : x = 32768#32 := by rw [← BitVec.sub_add_cancel x 32768#32, h0, BitVec.zero_add]
          rw [hxEq]; rfl
        · rename_i x y; rw [h1, h2, bv32OfNatFast_eq]; exact congrArg (Val.int .w32) (bv_ofNat_subMod x y).symm
        · trivial
      | w64 =>
        dsimp only; generalize fe.get .any v1 = a1 at h1 ⊢; generalize fe.get .any v2 = a2 at h2 ⊢
        split
        · rename_i a b; split; swap; · trivial
          rename_i hbc; dsimp only [PAffVal.Matches] at h1 h2; rw [b.isConst_eval hbc] at h2
          split
          · rename_i hSub; simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hSub
            rw [h1.2.2, h2.2.2]; refine ⟨BitVec.ofNat 64 (a.eval k) - BitVec.ofNat 64 b.c, rfl, ?_⟩
            have hA : a.eval k < 2 ^ 64 := Nat.lt_of_le_of_lt (a.eval_le_maxVal hk) h1.2.1
            have hB : b.c < 2 ^ 64 := by rw [← b.isConst_eval hbc 0]; exact Nat.lt_of_le_of_lt (b.eval_le_maxVal (Nat.zero_le _)) h2.2.1
            have hEq0 : BitVec.ofNat 64 (a.eval k) - BitVec.ofNat 64 b.c = 0#64 ↔ a.eval k = b.c := by
              constructor
              · intro h0; have hbv : BitVec.ofNat 64 (a.eval k) = BitVec.ofNat 64 b.c := by rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 (a.eval k)) (BitVec.ofNat 64 b.c), h0, BitVec.zero_add]
                have ht := congrArg BitVec.toNat hbv; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at ht; exact ht
              · intro h0; rw [h0]; exact BitVec.sub_self _
            rw [hEq0, ← hSub.1.2, a.eval_eq_end_iff hSub.2 hSub.1.1 hk]
          · split
            · rename_i hac; rw [a.isConst_eval hac] at h1; rw [h1.2.2, h2.2.2]
              have hAlt : a.c < 2 ^ 64 := by rw [← a.isConst_eval hac 0]; exact Nat.lt_of_le_of_lt (a.eval_le_maxVal (Nat.zero_le _)) h1.2.1
              have hBlt : b.c < 2 ^ 64 := by rw [← b.isConst_eval hbc 0]; exact Nat.lt_of_le_of_lt (b.eval_le_maxVal (Nat.zero_le _)) h2.2.1
              have hSlt : subMod 18446744073709551616 a.c b.c < 2 ^ 64 := by
                dsimp only [subMod]; cases hle : Nat.ble b.c a.c
                · have hGt : a.c < b.c := by by_contra hc; have h1 := Nat.ble_eq.mpr (show b.c ≤ a.c by omega); rw [hle] at h1; cases h1
                  simp only [Nat.sub_eq, Nat.add_eq]; omega
                · have hLe := Nat.ble_eq.mp hle; simp only [Nat.sub_eq]; omega
              refine ⟨rfl, by simpa [PAff.const, PAff.maxVal] using hSlt, ?_⟩
              refine congrArg (Val.int .w64) (show BitVec.ofNat 64 a.c - BitVec.ofNat 64 b.c = BitVec.ofNat 64 ((PAff.const (subMod 18446744073709551616 a.c b.c)).eval k) by
                apply BitVec.eq_of_toNat_eq
                simp only [PAff.const, PAff.eval, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.zero_mul, Nat.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlt, Nat.mod_eq_of_lt hBlt]
                rw [Nat.mod_eq_of_lt hSlt]; dsimp only [subMod]; cases hle : Nat.ble b.c a.c
                · have hGt : a.c < b.c := by by_contra hc; have h1 := Nat.ble_eq.mpr (show b.c ≤ a.c by omega); rw [hle] at h1; cases h1
                  simp only [Nat.sub_eq, Nat.add_eq]; omega
                · have hLe := Nat.ble_eq.mp hle; simp only [Nat.sub_eq]; omega)
            · split; swap; · trivial
              rename_i hle; have hle' := Nat.ble_eq.mp hle; have hMin := a.minVal_le_eval hk
              have hWfR : (PAff.mk (Nat.sub a.c b.c) a.dk a.neg).wf kMax = true := by
                have hAwf := h1.1; rcases a with ⟨ac, adk, aneg⟩; cases aneg; · rfl
                · simp only [PAff.minVal, ↓reduceIte, Nat.sub_eq, Nat.mul_eq] at hle'
                  simp only [PAff.wf, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.mul_eq, Nat.sub_eq] at hAwf ⊢; omega
              have hMaxR : (PAff.mk (Nat.sub a.c b.c) a.dk a.neg).maxVal kMax < 2 ^ 64 := by
                have := h1.2.1; rcases a with ⟨ac, adk, aneg⟩; cases aneg <;> simp only [PAff.maxVal, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at this ⊢ <;> omega
              have hEv : (PAff.mk (Nat.sub a.c b.c) a.dk a.neg).eval k = a.eval k - b.c := by
                rcases a with ⟨ac, adk, aneg⟩; cases aneg
                · simp only [PAff.minVal, Bool.false_eq_true, ↓reduceIte] at hle'; simp only [PAff.eval, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]; omega
                · simp only [PAff.minVal, ↓reduceIte, Nat.sub_eq, Nat.mul_eq] at hle'; simp only [PAff.eval, ↓reduceIte, Nat.sub_eq, Nat.mul_eq]
                  have : adk * k ≤ adk * kMax := Nat.mul_le_mul_left adk hk; omega
              rw [h1.2.2, h2.2.2]; refine ⟨hWfR, hMaxR, congrArg (Val.int .w64) (show BitVec.ofNat 64 (a.eval k) - BitVec.ofNat 64 b.c = BitVec.ofNat 64 ((PAff.mk (Nat.sub a.c b.c) a.dk a.neg).eval k) by
                have hBv : BitVec.ofNat 64 (a.eval k - b.c) + BitVec.ofNat 64 b.c = BitVec.ofNat 64 (a.eval k) :=
                  BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.sub_add_cancel (by omega)])
                rw [hEv]; bv_omega)⟩
        · rename_i bx a b; split; swap; · trivial
          rename_i hc; simp only [Bool.and_eq_true, Nat.ble_eq] at hc
          have hMin := a.minVal_le_eval hk; dsimp only [PAffVal.Matches] at h1 h2; rw [b.isConst_eval hc.1] at h2
          have hWfR : (PAff.mk (Nat.sub a.c b.c) a.dk a.neg).wf kMax = true := by
            have hAwf := h1.1; rcases a with ⟨ac, adk, aneg⟩; cases aneg; · rfl
            · simp only [PAff.minVal, ↓reduceIte, Nat.sub_eq, Nat.mul_eq] at hc
              simp only [PAff.wf, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.mul_eq, Nat.sub_eq] at hAwf ⊢; omega
          have hEv : (PAff.mk (Nat.sub a.c b.c) a.dk a.neg).eval k = a.eval k - b.c := by
            rcases a with ⟨ac, adk, aneg⟩; cases aneg
            · simp only [PAff.minVal, Bool.false_eq_true, ↓reduceIte] at hc; simp only [PAff.eval, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]; omega
            · simp only [PAff.minVal, ↓reduceIte, Nat.sub_eq, Nat.mul_eq] at hc; simp only [PAff.eval, ↓reduceIte, Nat.sub_eq, Nat.mul_eq]
              have : adk * k ≤ adk * kMax := Nat.mul_le_mul_left adk hk; omega
          rw [h1.2, h2.2.2]; refine ⟨hWfR, congrArg (Val.int .w64) (show (gBases ctx bx + BitVec.ofNat 64 (a.eval k)) - BitVec.ofNat 64 b.c = gBases ctx bx + BitVec.ofNat 64 ((PAff.mk (Nat.sub a.c b.c) a.dk a.neg).eval k) by
            have hBv : BitVec.ofNat 64 (a.eval k - b.c) + BitVec.ofNat 64 b.c = BitVec.ofNat 64 (a.eval k) :=
              BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.sub_add_cancel (by omega)])
            rw [hEv]; bv_omega)⟩
        · trivial
    | or =>
      cases w with | w8 | w16 | w32 => trivial | w64 =>
      dsimp only; generalize fe.get .any v1 = a1 at h1 ⊢; generalize fe.get .any v2 = a2 at h2 ⊢
      split
      · rename_i b a kv; dsimp only [PAffVal.Matches] at h1 h2; rw [h1.2, h2.2.2]; exact hOrPtr b a kv _ _ h1 h2
      · rename_i kv b a; dsimp only [PAffVal.Matches] at h1 h2; rw [h1.2.2, h2.2]; change PAffVal.Matches ctx k kMax (if kv.isConst then _ else _) (.int .w64 (_ ||| _)); rw [BitVec.or_comm]; exact hOrPtr b a kv _ _ h2 h1
      · rename_i s a kv; split; swap; · trivial
        rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc; dsimp only [PAffVal.Matches] at h1 h2
        rw [kv.isConst_eval hc.1, hc.2] at h2; rw [h1.2, h2.2.2]; exact ⟨h1.1, congrArg (Val.int .w64) BitVec.or_zero⟩
      · rename_i kv s a; split; swap; · trivial
        rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc; dsimp only [PAffVal.Matches] at h1 h2
        rw [kv.isConst_eval hc.1, hc.2] at h1; rw [h1.2.2, h2.2]; exact ⟨h2.1, congrArg (Val.int .w64) BitVec.zero_or⟩
      · rename_i a b; dsimp only [PAffVal.Matches] at h1 h2
        split
        · rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc
          rw [a.isConst_eval hc.1, hc.2] at h1; rw [h1.2.2, h2.2.2]; exact ⟨h2.1, h2.2.1, congrArg (Val.int .w64) BitVec.zero_or⟩
        · split
          · rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc
            rw [b.isConst_eval hc.1, hc.2] at h2; rw [h1.2.2, h2.2.2]; exact ⟨h1.1, h1.2.1, congrArg (Val.int .w64) BitVec.or_zero⟩
          · split; swap; · trivial
            rename_i hc; simp only [Bool.and_eq_true] at hc
            have hAlt : a.c < 2 ^ 64 := by rw [← a.isConst_eval hc.1 0]; exact Nat.lt_of_le_of_lt (a.eval_le_maxVal (Nat.zero_le _)) h1.2.1
            have hBlt : b.c < 2 ^ 64 := by rw [← b.isConst_eval hc.2 0]; exact Nat.lt_of_le_of_lt (b.eval_le_maxVal (Nat.zero_le _)) h2.2.1
            rw [a.isConst_eval hc.1] at h1; rw [b.isConst_eval hc.2] at h2; rw [h1.2.2, h2.2.2]
            refine ⟨rfl, by simpa [PAff.const, PAff.maxVal] using Nat.or_lt_two_pow hAlt hBlt, congrArg (Val.int .w64) (show BitVec.ofNat 64 a.c ||| BitVec.ofNat 64 b.c = BitVec.ofNat 64 ((PAff.const (Nat.lor a.c b.c)).eval k) by
              apply BitVec.eq_of_toNat_eq; simp [PAff.const, PAff.eval, BitVec.toNat_ofNat, BitVec.toNat_or])⟩
      · trivial
    | and =>
      cases w with | w8 | w16 | w32 => trivial | w64 =>
      dsimp only; generalize fe.get .any v1 = a1 at h1 ⊢; generalize fe.get .any v2 = a2 at h2 ⊢
      split
      · rename_i s a kv; split; swap; · trivial
        rename_i hc; simp only [Bool.and_eq_true] at hc; dsimp only [PAffVal.Matches] at h1 h2
        rw [a.isConst_eval hc.1] at h1; rw [kv.isConst_eval hc.2] at h2; rw [h1.2, h2.2.2]
        split
        · rename_i h1k; rw [Nat.beq_eq.mp h1k]; rfl
        · split; swap; · trivial
          rename_i h2k; rw [Nat.beq_eq.mp h2k]; rfl
      · rename_i a b; split; swap; · trivial
        rename_i hc; simp only [Bool.and_eq_true] at hc; dsimp only [PAffVal.Matches] at h1 h2
        have hAlt : a.c < 2 ^ 64 := by rw [← a.isConst_eval hc.1 0]; exact Nat.lt_of_le_of_lt (a.eval_le_maxVal (Nat.zero_le _)) h1.2.1
        have hBlt : b.c < 2 ^ 64 := by rw [← b.isConst_eval hc.2 0]; exact Nat.lt_of_le_of_lt (b.eval_le_maxVal (Nat.zero_le _)) h2.2.1
        rw [a.isConst_eval hc.1] at h1; rw [b.isConst_eval hc.2] at h2; rw [h1.2.2, h2.2.2]
        refine ⟨rfl, by simpa [PAff.const, PAff.maxVal] using Nat.and_lt_two_pow a.c hBlt, congrArg (Val.int .w64) (show BitVec.ofNat 64 a.c &&& BitVec.ofNat 64 b.c = BitVec.ofNat 64 ((PAff.const (Nat.land a.c b.c)).eval k) by
          apply BitVec.eq_of_toNat_eq; simp [PAff.const, PAff.eval, BitVec.toNat_ofNat, BitVec.toNat_and])⟩
      · trivial
    | shl =>
      cases w with | w8 | w16 | w32 => trivial | w64 =>
      dsimp only; generalize fe.get .any v1 = a1 at h1 ⊢; generalize fe.get .any v2 = a2 at h2 ⊢
      split; swap; · trivial
      rename_i a s; split; swap; · trivial
      rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hc
      split; swap; · trivial
      rename_i hLt; dsimp only [PAffVal.Matches] at h1 h2
      rw [s.isConst_eval hc.1.1] at h2; rw [h1.2.2, h2.2.2]
      refine ⟨rfl, Nat.blt_eq.mp hLt, congrArg (Val.int .w64) (show BitVec.ofNat 64 (a.eval k) <<< ((BitVec.ofNat 64 s.c).toNat % 64) = BitVec.ofNat 64 ((PAff.mk (Nat.shiftLeft a.c s.c) (Nat.shiftLeft a.dk s.c) false).eval k) by
        apply BitVec.eq_of_toNat_eq
        have hAlt : a.eval k < 2 ^ 64 := Nat.lt_of_le_of_lt (a.eval_le_maxVal hk) h1.2.1
        have hEv : (PAff.mk (Nat.shiftLeft a.c s.c) (Nat.shiftLeft a.dk s.c) false).eval k = a.eval k * 2 ^ s.c := by
          rcases a with ⟨ac, adk, aneg⟩; dsimp only at hc; rcases hc with ⟨⟨_, _⟩, rfl⟩
          change (ac <<< s.c) + (adk <<< s.c) * k = (ac + adk * k) * 2 ^ s.c
          simp only [Nat.shiftLeft_eq]; rw [Nat.add_mul, Nat.mul_right_comm]
        have hRlt : a.eval k * 2 ^ s.c < 2 ^ 64 := by rw [← hEv]; exact Nat.lt_of_le_of_lt (PAff.eval_le_maxVal hk) (Nat.blt_eq.mp hLt)
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlt, Nat.mod_eq_of_lt (by omega : s.c < 2 ^ 64),
          Nat.mod_eq_of_lt hc.1.2, hEv, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hRlt])⟩
    | _ => trivial
  | zext w1 w2 =>
    cases w2 with | w8 | w16 | w32 => trivial | w64 =>
    rcases av with _ | ⟨v1, _ | _⟩ <;> try trivial
    rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [pAffEvalPure] at *
    generalize fe.get .any v1 = a1 at h1 ⊢
    split
    · rcases h1 with ⟨x, hx, hxlt, hxne⟩; rw [hx]
      refine ⟨x.zeroExtend 64, rfl, ?_, ?_⟩
      · simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)] using hxlt
      · simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)] using hxne
    · rename_i a; rcases h1 with ⟨hwA, hMax32, hEq⟩; rw [hEq]
      refine ⟨hwA, by omega, congrArg (Val.int .w64) (show (BitVec.ofNat 32 (a.eval k)).zeroExtend 64 = BitVec.ofNat 64 (a.eval k) by
        apply BitVec.eq_of_toNat_eq
        have hlt := Nat.lt_of_le_of_lt (a.eval_le_maxVal hk) hMax32
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)⟩
    · rename_i x; rw [h1]
      refine ⟨rfl, by simp only [PAff.const, PAff.maxVal, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.zero_mul, Nat.add_zero]; exact Nat.lt_trans x.isLt (by decide),
        congrArg (Val.int .w64) (show x.zeroExtend 64 = BitVec.ofNat 64 ((PAff.const x.toFin.val).eval k) by
          apply BitVec.eq_of_toNat_eq
          simp only [PAff.const, PAff.eval, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.zero_mul, Nat.add_zero, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          change x.toNat % 2 ^ 64 = x.toNat % 2 ^ 64; rfl)⟩
    · rename_i x; rw [h1]
      refine ⟨rfl, by simp only [PAff.const, PAff.maxVal, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.zero_mul, Nat.add_zero]; exact Nat.lt_trans x.isLt (by decide),
        congrArg (Val.int .w64) (show x.zeroExtend 64 = BitVec.ofNat 64 ((PAff.const x.toFin.val).eval k) by
          apply BitVec.eq_of_toNat_eq
          simp only [PAff.const, PAff.eval, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.zero_mul, Nat.add_zero, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          change x.toNat % 2 ^ 64 = x.toNat % 2 ^ 64; rfl)⟩
    · trivial
  | trunc w1 w2 =>
    cases w1 <;> cases w2 <;> try trivial
    rcases av with _ | ⟨v1, _ | _⟩ <;> try trivial
    rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [pAffEvalPure] at *
    generalize fe.get .any v1 = a1 at h1 ⊢
    split
    · rcases h1 with ⟨x, hx, hxlt, hxne⟩; rw [hx]
      refine ⟨x.truncate 32, rfl, ?_, ?_⟩
      · simpa [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)] using hxlt
      · simpa [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)] using hxne
    · rename_i a; dsimp only [PAffVal.Matches] at h1; split
      · rename_i hlt32; rw [h1.2.2]
        refine ⟨h1.1, Nat.blt_eq.mp hlt32, congrArg (Val.int .w32) (show (BitVec.ofNat 64 (a.eval k)).truncate 32 = BitVec.ofNat 32 (a.eval k) by
          apply BitVec.eq_of_toNat_eq
          have hlt := Nat.lt_of_le_of_lt (a.eval_le_maxVal hk) (Nat.blt_eq.mp hlt32)
          simp [BitVec.truncate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt])⟩
      · split; swap; · trivial
        rename_i hac; rw [a.isConst_eval hac] at h1; rw [h1.2.2, bv32OfNatFast_eq]
        refine congrArg (Val.int .w32) (show (BitVec.ofNat 64 a.c).truncate 32 = BitVec.ofNat 32 (Nat.land a.c 4294967295) by
          apply BitVec.eq_of_toNat_eq
          have hlt : a.c < 2 ^ 64 := by rw [← a.isConst_eval hac 0]; exact Nat.lt_of_le_of_lt (a.eval_le_maxVal (Nat.zero_le _)) h1.2.1
          simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show Nat.land a.c 4294967295 = a.c % 2 ^ 32 from Nat.and_two_pow_sub_one_eq_mod a.c 32, Nat.mod_mod])
    · trivial
  | cmp pred w =>
    cases pred <;> try trivial
    rcases av with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩ <;> try trivial
    rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; dsimp only [pAffEvalPure] at *
    generalize fe.get .any v1 = a1 at h1 ⊢; generalize fe.get .any v2 = a2 at h2 ⊢
    split
    · rename_i z; split; swap; · trivial
      rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc; dsimp only [PAffVal.Matches] at h1 h2
      rw [z.isConst_eval hc.1, hc.2] at h2; rcases h1 with ⟨x, hx, hiff⟩; rw [hx, h2.2.2]
      exact congrArg Val.bool (show (x == 0#64) = decide (k = kMax) by apply Bool.eq_iff_iff.mpr; simp [hiff])
    · rename_i z; split; swap; · trivial
      rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc; dsimp only [PAffVal.Matches] at h1 h2
      rw [z.isConst_eval hc.1, hc.2] at h1; rcases h2 with ⟨x, hx, hiff⟩; rw [h1.2.2, hx]
      exact congrArg Val.bool (show (0#64 == x) = decide (k = kMax) by apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]; rw [eq_comm]; exact hiff)
    · rename_i a b; dsimp only [PAffVal.Matches] at h1 h2
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        have hAlt : a.c < 2 ^ 64 := by rw [← a.isConst_eval hc.1 0]; exact Nat.lt_of_le_of_lt (a.eval_le_maxVal (Nat.zero_le _)) h1.2.1
        have hBlt : b.c < 2 ^ 64 := by rw [← b.isConst_eval hc.2 0]; exact Nat.lt_of_le_of_lt (b.eval_le_maxVal (Nat.zero_le _)) h2.2.1
        rw [a.isConst_eval hc.1] at h1; rw [b.isConst_eval hc.2] at h2; rw [h1.2.2, h2.2.2]
        exact congrArg Val.bool (show (BitVec.ofNat 64 a.c == BitVec.ofNat 64 b.c) = Nat.beq a.c b.c by
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, Nat.beq_eq]
          constructor
          · intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlt, Nat.mod_eq_of_lt hBlt] at ht; exact ht
          · intro h; rw [h])
      · split
        · rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hc
          rw [b.isConst_eval hc.1.1.1] at h2; rw [h1.2.2, h2.2.2]
          have hA := Nat.lt_of_le_of_lt (a.eval_le_maxVal hk) h1.2.1
          have hB : b.c < 2 ^ 64 := by rw [← b.isConst_eval hc.1.1.1 0]; exact Nat.lt_of_le_of_lt (b.eval_le_maxVal (Nat.zero_le _)) h2.2.1
          exact congrArg Val.bool (show (BitVec.ofNat 64 (a.eval k) == BitVec.ofNat 64 b.c) = decide (k = kMax) by
            apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
            rw [← a.eval_eq_end_iff hc.2 hc.1.1.2 hk, hc.1.2]
            constructor
            · intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at ht; exact ht
            · intro h; rw [h])
        · split; swap; · trivial
          rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hc
          rw [a.isConst_eval hc.1.1.1] at h1; rw [h1.2.2, h2.2.2]
          have hB := Nat.lt_of_le_of_lt (b.eval_le_maxVal hk) h2.2.1
          have hA : a.c < 2 ^ 64 := by rw [← a.isConst_eval hc.1.1.1 0]; exact Nat.lt_of_le_of_lt (a.eval_le_maxVal (Nat.zero_le _)) h1.2.1
          exact congrArg Val.bool (show (BitVec.ofNat 64 a.c == BitVec.ofNat 64 (b.eval k)) = decide (k = kMax) by
            apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
            rw [← b.eval_eq_end_iff hc.2 hc.1.1.2 hk, hc.1.2]
            constructor
            · intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at ht; exact ht.symm
            · intro h; rw [h])
    · rename_i z; split; swap; · trivial
      rename_i hz; have hz0 : z = 0#32 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.beq_eq.mp hz))
      rcases h1 with ⟨x, hx, hxne⟩; rw [hx, h2, hz0]
      exact congrArg Val.bool (beq_false_of_ne hxne)
    · rename_i z; split; swap; · trivial
      rename_i hz; have hz0 : z = 0#32 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.beq_eq.mp hz))
      rcases h2 with ⟨y, hy, hyne⟩; rw [h1, hy, hz0]
      exact congrArg Val.bool (beq_false_of_ne (Ne.symm hyne))
    · trivial
  | boolNot =>
    rcases av with _ | ⟨v1, _ | _⟩ <;> try trivial
    rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [pAffEvalPure] at *
    generalize fe.get .any v1 = a1 at h1 ⊢
    split
    · rename_i b; rw [h1]; cases b <;> simp [PAffVal.Matches, evalCorePureOp, ProofLib.V4.argAt, Val.asBool]
    · rename_i b; rw [h1]; rfl
    · trivial
  | _ => trivial

private inductive PAffCallOut | none | keep (sl : PSlots) | push1 (pv : PAffVal) (sl : PSlots)

private def pAffStepCall (kMax : Nat) (fe : CEnv PAffVal) (sym cc : Nat) (av : List VarId) (sl : PSlots) : PAffCallOut :=
  if Nat.beq sym 0 && Nat.beq cc 1 then
    match av with
    | [dv, _, lv] => match fe.get .any dv, fe.get .any lv with
      | .ptr 0 ad, .u64 al =>
        if al.isConst && Nat.ble (Nat.add (ad.maxVal kMax) al.c) 34800 then
          .push1 (.ptr 0 ad) (pSlotsDel (ad.minVal kMax) (Nat.add (ad.maxVal kMax) al.c) sl)
        else .none
      | _, _ => .none
    | _ => .none
  else if Nat.beq sym 2 && Nat.beq cc 1 then
    match av with
    | [dv, sv, lv] => match fe.get .any dv, fe.get .any sv, fe.get .any lv with
      | .ptr 0 ad, .ptr sb asrc, .u64 al =>
        if al.isConst && Nat.ble (Nat.add (ad.maxVal kMax) al.c) 34800 &&
           ((Nat.beq sb 0 && Nat.ble (Nat.add (asrc.maxVal kMax) al.c) 34800 &&
             (Nat.ble (Nat.add (ad.maxVal kMax) al.c) (asrc.minVal kMax) || Nat.ble (Nat.add (asrc.maxVal kMax) al.c) (ad.minVal kMax))) ||
            (Nat.beq sb 1 && Nat.ble (Nat.add (asrc.maxVal kMax) al.c) 3168) ||
            (Nat.beq sb 2 && Nat.ble (Nat.add (asrc.maxVal kMax) al.c) 1568)) then
          .push1 (.ptr 0 ad) (pSlotsDel (ad.minVal kMax) (Nat.add (ad.maxVal kMax) al.c) sl)
        else .none
      | _, _, _ => .none
    | _ => .none
  else if (Nat.beq sym 5 || Nat.beq sym 7) && Nat.beq cc 2 then
    let need := if Nat.beq sym 5 then 22 else 10
    match av with
    | [iv, lv, ov] => match fe.get .any iv, fe.get .any lv, fe.get .any ov with
      | .ptr ib ai, .u64 al, .ptr 0 ao =>
        if al.isConst && Nat.ble need al.c && Nat.ble (Nat.add (ao.maxVal kMax) 32) 34800 &&
           ((Nat.beq ib 0 && Nat.ble (Nat.add (ai.maxVal kMax) need) 34800 &&
             (Nat.ble (Nat.add (ao.maxVal kMax) 32) (ai.minVal kMax) || Nat.ble (Nat.add (ai.maxVal kMax) need) (ao.minVal kMax))) ||
            (Nat.beq ib 1 && Nat.ble (Nat.add (ai.maxVal kMax) need) 3168) ||
            (Nat.beq ib 2 && Nat.ble (Nat.add (ai.maxVal kMax) need) 1568)) then
          .keep (pSlotsDel (ao.minVal kMax) (Nat.add (ao.maxVal kMax) 32) sl)
        else .none
      | _, _, _ => .none
    | _ => .none
  else if Nat.beq sym 15 && Nat.beq cc 1 then
    match av with
    | [dv, o0v, o1v] => match fe.get .any dv, fe.get .any o0v, fe.get .any o1v with
      | .ptr 0 ad, .ptr 0 ao0, .ptr 0 ao1 =>
        if ad.isConst && ao0.isConst && ao1.isConst then
          match pSlotsFind ad.c sl, pSlotsFind (Nat.add ad.c 8) sl, pSlotsFind (Nat.add ad.c 16) sl, pSlotsFind (Nat.add ad.c 24) sl with
          | .ptr pBase pOff, .val (.int .w64 msgLen), .ptr pBase2 pOff2, .val (.int .w64 msgLen2) =>
            if Nat.beq pBase pBase2 && Nat.beq pOff pOff2 && Nat.beq msgLen.toNat msgLen2.toNat && Nat.blt msgLen.toNat 72 &&
               gCanKeccak ad.c ao0.c ao1.c 64 pBase pOff msgLen.toNat then
              .push1 .any (pSlotsDel ao1.c (Nat.add ao1.c 64) (pSlotsDel ao0.c (Nat.add ao0.c 64) sl))
            else .none
          | _, _, _, _ => .none
        else .none
      | _, _, _ => .none
    | _ => .none
  else if Nat.beq sym 16 && Nat.beq cc 3 then
    match av with
    | [dv, o0v, ol0v, o1v, ol1v] => match fe.get .any dv, fe.get .any o0v, fe.get .any ol0v, fe.get .any o1v, fe.get .any ol1v with
      | .ptr 0 ad, .ptr 0 ao0, .u64 al0, .ptr 0 ao1, .u64 al1 =>
        if ad.isConst && ao0.isConst && ao1.isConst && al0.isConst && al1.isConst &&
           Nat.beq al0.c al1.c && (Nat.beq al0.c 32 || Nat.beq al0.c 128) then
          match pSlotsFind ad.c sl, pSlotsFind (Nat.add ad.c 8) sl, pSlotsFind (Nat.add ad.c 16) sl, pSlotsFind (Nat.add ad.c 24) sl with
          | .ptr pBase pOff, .val (.int .w64 msgLen), .ptr pBase2 pOff2, .val (.int .w64 msgLen2) =>
            if Nat.beq pBase pBase2 && Nat.beq pOff pOff2 && Nat.beq msgLen.toNat msgLen2.toNat && Nat.blt msgLen.toNat (2 ^ 32) &&
               gCanKeccak ad.c ao0.c ao1.c al0.c pBase pOff msgLen.toNat then
              .push1 .any (pSlotsDel ao1.c (Nat.add ao1.c al0.c) (pSlotsDel ao0.c (Nat.add ao0.c al0.c) sl))
            else .none
          | _, _, _, _ => .none
        else .none
      | _, _, _, _, _ => .none
    | _ => .none
  else .none

private def forcePSlots {β : Type} (sl : PSlots) (k : PSlots → β) : β :=
  match sl with
  | [] => k []
  | (o, v) :: r => forceNat o fun o' => forcePSlots r fun r' => k ((o', v) :: r')

private theorem forcePSlots_eq {β : Type} (sl : PSlots) (k : PSlots → β) : forcePSlots sl k = k sl := by
  induction sl generalizing k with
  | nil => rfl
  | cons p r ih => rcases p with ⟨o, v⟩; simp only [forcePSlots, forceNat_eq, ih]

private def pAffStepOps (kMax : Nat) : List ProofLib.V4.Op → CEnv PAffVal → PSlots → Option (CEnv PAffVal × PSlots)
  | [], fe, sl => some (fe, sl)
  | op :: rest, fe, sl => match op with
    | .isaRaw _ _ | .undef _ => pAffPushAnyK fe fun fe' => pAffStepOps kMax rest fe' sl
    | .pure pop av => pAffPushK fe (pAffEvalPure kMax fe pop av) fun fe' => pAffStepOps kMax rest fe' sl
    | .load w av => match fe.get .any av with
      | .ptr 0 a => match Nat.ble (Nat.add (a.maxVal kMax) w.bytes) 34800 with
        | false => none
        | true => match w with
          | .w64 => if a.isConst then pAffPushK fe (PAffVal.ofPVal (pSlotsFind a.c sl)) fun fe' => pAffStepOps kMax rest fe' sl
                    else pAffPushAnyK fe fun fe' => pAffStepOps kMax rest fe' sl
          | _ => pAffPushAnyK fe fun fe' => pAffStepOps kMax rest fe' sl
      | .ptr 1 a => match Nat.ble (Nat.add (a.maxVal kMax) w.bytes) 3168 with | true => pAffPushAnyK fe fun fe' => pAffStepOps kMax rest fe' sl | false => none
      | .ptr 2 a => match Nat.ble (Nat.add (a.maxVal kMax) w.bytes) 1568 with | true => pAffPushAnyK fe fun fe' => pAffStepOps kMax rest fe' sl | false => none
      | .ro s a => match Nat.beq s 6 with
        | true => match Nat.ble (Nat.add (a.maxVal kMax) w.bytes) 256 with
          | false => none
          | true => match w with
            | .w16 => if Nat.beq (Nat.land a.c 1) 0 && Nat.beq (Nat.land a.dk 1) 0 then
                        pAffPushK fe (.ne32768 .w16) fun fe' => pAffStepOps kMax rest fe' sl
                      else pAffPushAnyK fe fun fe' => pAffStepOps kMax rest fe' sl
            | _ => pAffPushAnyK fe fun fe' => pAffStepOps kMax rest fe' sl
        | false => match kyberDecRoLen s with | some n => (match Nat.ble (Nat.add (a.maxVal kMax) w.bytes) n with | true => pAffPushAnyK fe fun fe' => pAffStepOps kMax rest fe' sl | false => none) | none => none
      | _ => none
    | .store w av vv => match fe.get .any av with
      | .ptr 0 a =>
        let lo := a.minVal kMax; let hi := Nat.add (a.maxVal kMax) w.bytes
        match Nat.ble hi 34800 with
        | false => none
        | true =>
          forcePSlots (pSlotsDel lo hi sl) fun sl1 =>
          match w with
          | .w64 =>
            if a.isConst then
              match fe.get .any vv with
              | .ptr b x => if x.isConst then pAffStepOps kMax rest fe ((a.c, .ptr b x.c) :: sl1) else pAffStepOps kMax rest fe sl1
              | .ro s x => if x.isConst then pAffStepOps kMax rest fe ((a.c, .ro s x.c) :: sl1) else pAffStepOps kMax rest fe sl1
              | .roPage s o => pAffStepOps kMax rest fe ((a.c, .roPage s o) :: sl1)
              | .roPageOff s o => pAffStepOps kMax rest fe ((a.c, .roPageOff s o) :: sl1)
              | .u64 x => if x.isConst then pAffStepOps kMax rest fe ((a.c, .val (.int .w64 (bv64OfNatFast x.c))) :: sl1) else pAffStepOps kMax rest fe sl1
              | _ => pAffStepOps kMax rest fe sl1
            else pAffStepOps kMax rest fe sl1
          | _ => pAffStepOps kMax rest fe sl1
      | _ => none
    | .call sym cc av => match pAffStepCall kMax fe sym cc av sl with
      | .none => none | .keep sl' => forcePSlots sl' fun slf => pAffStepOps kMax rest fe slf
      | .push1 pv sl' => forcePSlots sl' fun slf => pAffPushK fe pv fun fe' => pAffStepOps kMax rest fe' slf
    | _ => none

private theorem PAffVal.ofPVal_matches_any {ctx : GCtx} {k kMax : Nat} {pv : PVal} {v : Val}
    (h : pv.toGVal.Matches ctx v) : (PAffVal.ofPVal pv).Matches ctx k kMax v := by
  cases pv with
  | any => trivial
  | ptr _ _ | ro _ _ => exact ⟨rfl, by dsimp only [PVal.toGVal, GVal.Matches] at h; simpa [PAff.const, PAff.eval] using h⟩
  | roPage _ _ | roPageOff _ _ => exact h
  | val x =>
    cases x with
    | int w bv =>
      cases w with
      | w64 =>
        refine ⟨rfl, ?_, ?_⟩
        · simp only [PAff.const, PAff.maxVal, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.zero_mul, Nat.add_zero]; exact bv.isLt
        · dsimp only [PVal.toGVal, GVal.Matches] at h; subst h; congr 1
          apply BitVec.eq_of_toNat_eq; simp [PAff.const, PAff.eval]
      | w8 | w16 | w32 => exact h
    | bool _ | v128 _ => exact h

private theorem PAffVal.matches_ofPVal_toG {ctx : GCtx} {pv : PVal} {v : Val}
    (h : (PAffVal.ofPVal pv).Matches ctx 0 0 v) : pv.toGVal.Matches ctx v := by
  cases pv with
  | any => trivial
  | ptr _ _ | ro _ _ => dsimp only [PVal.toGVal, GVal.Matches]; simpa [PAff.const, PAff.eval] using h.2
  | roPage _ _ | roPageOff _ _ => exact h
  | val x =>
    cases x with
    | int w bv =>
      cases w with
      | w64 =>
        have hv := h.2.2; simp only [PAff.const, PAff.eval] at hv
        rw [hv]; dsimp only [PVal.toGVal, GVal.Matches]; congr 1
        apply BitVec.eq_of_toNat_eq; simp
      | w8 | w16 | w32 => exact h
    | bool _ | v128 _ => exact h

private theorem pAffListSub_sound {ctx : GCtx} {k kMax : Nat} :
    ∀ {xs ys : List PAffVal} {vs : List Val}, pAffListSub xs ys = true →
      List.Forall₂ (PAffVal.Matches ctx k kMax) xs vs → List.Forall₂ (PAffVal.Matches ctx k kMax) ys vs
  | [], [], [], _, .nil => .nil
  | _ :: _, _ :: _, _ :: _, h, .cons h1 ht => by
    simp only [pAffListSub, Bool.and_eq_true] at h
    exact .cons (PAffVal.sub_matches h.1 h1) (pAffListSub_sound h.2 ht)
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by cases h

private theorem pAffGetD_toG (k : Nat) : ∀ (l : List PAffVal) (n : Nat),
    (l.getD n .any).toGVal k = (l.map (PAffVal.toGVal k)).getD n .any
  | [], _ => rfl | _ :: _, 0 => rfl | _ :: rest, n + 1 => pAffGetD_toG k rest n

private theorem pAffEnvGet_matches {ctx : GCtx} {k kMax : Nat} {senv : List PAffVal} {env : List Val}
    (h : List.Forall₂ (PAffVal.Matches ctx k kMax) senv env) (i : Nat) :
    (senv.getD i .any).Matches ctx k kMax (ProofLib.V4.envGet env i) := by
  induction h generalizing i with
  | nil => trivial
  | cons hx _ ih => cases i with | zero => exact hx | succ j => exact ih j

private theorem pAffEnvGetList_matches {ctx : GCtx} {k kMax : Nat} {senv : List PAffVal} {env : List Val}
    (h : List.Forall₂ (PAffVal.Matches ctx k kMax) senv env) (av : List VarId) :
    List.Forall₂ (PAffVal.Matches ctx k kMax) (av.map fun v => senv.getD v .any) (ProofLib.V4.envGetList env av) := by
  induction av with
  | nil => exact .nil
  | cons v vs ih => exact .cons (pAffEnvGet_matches h v) ih

private theorem pAff_even_of_land {a : PAff} {k kMax : Nat} (hWf : a.wf kMax = true) (hk : k ≤ kMax)
    (hc : Nat.land a.c 1 = 0) (hd : Nat.land a.dk 1 = 0) : a.eval k % 2 = 0 := by
  have hMod : ∀ n, Nat.land n 1 = 0 → n % 2 = 0 := fun n h => by
    have h1 : n &&& 1 = 0 := h; have h2 : n &&& 1 = n % 2 := Nat.and_one_is_mod n; omega
  rcases a with ⟨c, dk, neg⟩
  have hcm := hMod c hc; have hdm := hMod dk hd
  have hdm2 : (dk * k) % 2 = 0 := by rw [Nat.mul_mod, hdm]; simp
  cases neg
  · dsimp only [PAff.eval]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq]; omega
  · simp only [PAff.wf, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.mul_eq] at hWf
    have h1 : dk * k ≤ dk * kMax := Nat.mul_le_mul_left dk hk
    dsimp only [PAff.eval]; simp only [↓reduceIte, Nat.sub_eq, Nat.mul_eq]; omega

private theorem pAffStepOps_sound {ctx : GCtx} {ab : AllocaId → BitVec 64} {dqSk dqCt : Dfrac} {skBs ctBs : List (BitVec 8)}
    {k kMax : Nat} (hk : k ≤ kMax)
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0) (hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : ctx.skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (hCtBound : ctx.ctPtr.toNat + 1568 ≤ 2 ^ 64) (hCtLen : ctBs.length = 1568) :
    ∀ (ops : List ProofLib.V4.Op) (contK : List Val → SepProp) (F : SepProp) (fe fe' : CEnv PAffVal) (sl sl' : PSlots),
      ops.all (fun | .isaRaw id _ => gRawIds.any (Nat.beq id) | _ => true) = true →
      pAffStepOps kMax ops fe sl = some (fe', sl') →
      (∀ (env' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
        List.Forall₂ (PAffVal.Matches ctx k kMax) fe'.toList env' → GSlotsMatches ctx stack' (pSlotsToG sl') →
        (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢
          wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) [] env' contK) →
      ∀ (env : List Val) (stack : List (BitVec 8)), stack.length = 34800 →
        List.Forall₂ (PAffVal.Matches ctx k kMax) fe.toList env → GSlotsMatches ctx stack (pSlotsToG sl) →
        (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢
          wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) ops env contK
  | [], contK, F, fe, fe', sl, sl', _, hStep, hCont, env, stack, hLen, hEnv, hSl => by
    cases hStep; exact hCont env stack hLen hEnv hSl
  | op :: rest, contK, F, fe, fe', sl, sl', hRaw, hStep, hCont, env, stack, hLen, hEnv, hSl => by
    have hRestRaw : rest.all (fun | .isaRaw id _ => gRawIds.any (Nat.beq id) | _ => true) = true := (by simpa [List.all_cons] using hRaw : _ ∧ _).2
    have hGetM : ∀ v, (fe.get .any v).Matches ctx k kMax (ProofLib.V4.envGet env v) := fun v => by
      rw [CEnv.get_eq]; exact pAffEnvGet_matches hEnv v
    have hEnvG : List.Forall₂ (GVal.Matches ctx) (fe.toList.map (PAffVal.toGVal k)) env := by
      have hGo : ∀ {s e}, List.Forall₂ (PAffVal.Matches ctx k kMax) s e → List.Forall₂ (GVal.Matches ctx) (s.map (PAffVal.toGVal k)) e := by
        intro s e h; induction h with | nil => exact .nil | cons h1 _ ih => exact .cons (PAffVal.toGVal_matches h1) ih
      exact hGo hEnv
    have hCallCont := fun fe1 sl1 (hP : pAffStepOps kMax rest fe1 sl1 = some (fe', sl')) =>
      pAffStepOps_sound hk hAb0 hAlign hAbBound hSkBound hSkLen hCtBound hCtLen rest contK F fe1 fe' sl1 sl' hRestRaw hP hCont
    have hDelSub : ∀ {lo hi off len : Nat} {s1 : List (BitVec 8)}, lo ≤ off → off + len ≤ hi →
        GSlotsMatches ctx s1 (gSlotsDel off (Nat.add off len) (pSlotsToG sl)) →
        GSlotsMatches ctx s1 (pSlotsToG (pSlotsDel lo hi sl)) := fun {lo hi off len _} hLo hHi hGs => by
      rw [pSlotsToG_del]; intro s hs; apply hGs s
      have hIn : ∀ {xs : GSlots}, s ∈ gSlotsDel lo hi xs → s ∈ gSlotsDel off (Nat.add off len) xs := by
        intro xs; induction xs with
        | nil => intro h; cases h
        | cons x xt ih =>
          rcases x with ⟨o, w0, gv⟩; dsimp only [gSlotsDel]
          cases hb1 : (Nat.ble (Nat.add o w0.bytes) lo || Nat.ble hi o) with
          | false => intro h; exact match Nat.ble (Nat.add o w0.bytes) off || Nat.ble (Nat.add off len) o with | true => List.mem_cons_of_mem _ (ih h) | false => ih h
          | true =>
            have hb2 : (Nat.ble (Nat.add o w0.bytes) off || Nat.ble (Nat.add off len) o) = true := by
              simp only [Bool.or_eq_true, Nat.ble_eq, Nat.add_eq] at hb1 ⊢; omega
            rw [hb2]; intro h; rcases List.mem_cons.mp h with rfl | ht; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (ih ht)
      exact hIn hs
    cases op with
    | pure pop av =>
      dsimp only [pAffStepOps] at hStep; rw [pAffPushK_eq] at hStep
      have hListM : List.Forall₂ (PAffVal.Matches ctx k kMax) (av.map fun v => fe.get .any v) (ProofLib.V4.envGetList env av) := by
        have hF : (fun v => fe.get .any v) = (fun v => fe.toList.getD v .any) := funext fun v => CEnv.get_eq .any fe v
        rw [hF]; exact pAffEnvGetList_matches hEnv av
      exact ProofLib.Arm64.V4.wpOps_cons_pure_erased (hCallCont _ sl hStep _ stack hLen (by rw [CEnv.toList_push]; exact .cons (pAffEvalPure_sound hAb0 hAlign hk fe pop av _ hListM) hEnv) hSl)
    | undef ty =>
      dsimp only [pAffStepOps] at hStep; rw [pAffPushAnyK_eq] at hStep
      dsimp only [wpOps, wpOp]
      exact sepForall_intro fun v => sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sep_elim_l fun _ => hCallCont (fe.push .any) sl hStep (v :: env) stack hLen (by rw [CEnv.toList_push]; exact .cons trivial hEnv) hSl))
    | isaRaw id av =>
      dsimp only [pAffStepOps] at hStep; rw [pAffPushAnyK_eq] at hStep
      have hId : gRawIds.any (Nat.beq id) = true := (by simpa [List.all_cons] using hRaw : _ ∧ _).1
      rcases List.any_eq_true.mp hId with ⟨x, hx, heq⟩; rw [Nat.beq_eq] at heq; subst heq
      have ⟨eff, timing, ty, hTab⟩ := gRawIds_table_ok id hx
      refine ProofLib.Arm64.V4.wpOps_cons_isaRaw_erased hTab fun outs _ hTys => ?_
      rcases outs with _ | ⟨v0, _ | _⟩ <;> simp at hTys
      exact hCallCont (fe.push .any) sl hStep (v0 :: env) stack hLen (by rw [CEnv.toList_push]; exact .cons trivial hEnv) hSl
    | load w av =>
      have hLoadBuf : ∀ (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (off : Nat) (pv : PAffVal) (R : SepProp),
          (ProofLib.V4.envGet env av).as64 = base + BitVec.ofNat 64 off → off + w.bytes ≤ bs.length → bs.length ≤ 2 ^ 64 →
          (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) = (ptsTo base dq bs ∗ R) →
          pAffStepOps kMax rest (fe.push pv) sl = some (fe', sl') →
          pv.Matches ctx k kMax (Val.decodeLE w ((bs.drop off).take w.bytes)) →
          (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢
            wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) (.load w av :: rest) env contK := by
        intro base dq bs off pv R hAddr hFit hBnd hSplit hRest hValM
        have hSp := ptsTo_split_slice (base := base) (dq := dq) (bs := bs) (off := off) (len := w.bytes) hFit hBnd
        refine Entails.trans (Entails.of_eq (by rw [hSplit, hSp]; sep_ac_rfl : _ = (ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take w.bytes) ∗ (ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + w.bytes)) dq (bs.drop (off + w.bytes)) ∗ R))))
          (ProofLib.Arm64.V4.wpOps_cons_load_erased hAddr (by simp; omega) (Entails.trans (Entails.of_eq (by rw [hSplit, hSp]; sep_ac_rfl))
            (hCallCont (fe.push pv) sl hRest _ stack hLen (by rw [CEnv.toList_push]; exact .cons hValM hEnv) hSl)))
      dsimp only [pAffStepOps] at hStep
      have hAM := hGetM av
      cases hA : fe.get .any av <;> rw [hA] at hStep hAM <;> try cases hStep
      · rename_i b a
        have hAddr : (ProofLib.V4.envGet env av).as64 = gBases ctx b + BitVec.ofNat 64 (a.eval k) := by rw [hAM.2]
        have hMax := a.eval_le_maxVal hk
        rcases b with _ | _ | _ | _
        · simp only at hStep; cases hB : Nat.ble (Nat.add (a.maxVal kMax) w.bytes) 34800 <;> rw [hB] at hStep
          · cases hStep
          · have hFit : a.eval k + w.bytes ≤ 34800 := by have := Nat.ble_eq.mp hB; simp only [Nat.add_eq] at this; omega
            cases w with
            | w64 =>
              simp only at hStep; split at hStep
              · rename_i hc; rw [pAffPushK_eq] at hStep
                refine hLoadBuf ctx.ab0 .full stack (a.eval k) _ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) hAddr (by omega) (by omega) (by sep_ac_rfl) hStep ?_
                rw [a.isConst_eval hc]
                exact PAffVal.ofPVal_matches_any (by rw [pSlotsFind_toG]; exact gSlotsLookupExact_sound hSl)
              · rw [pAffPushAnyK_eq] at hStep
                exact hLoadBuf ctx.ab0 .full stack (a.eval k) .any (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) hAddr (by omega) (by omega) (by sep_ac_rfl) hStep trivial
            | w8 | w16 | w32 | w128 =>
              rw [pAffPushAnyK_eq] at hStep
              exact hLoadBuf ctx.ab0 .full stack (a.eval k) .any (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) hAddr (by omega) (by omega) (by sep_ac_rfl) hStep trivial
        · simp only at hStep; cases hB : Nat.ble (Nat.add (a.maxVal kMax) w.bytes) 3168 <;> rw [hB] at hStep
          · cases hStep
          · rw [pAffPushAnyK_eq] at hStep; have hFit : a.eval k + w.bytes ≤ 3168 := by have := Nat.ble_eq.mp hB; simp only [Nat.add_eq] at this; omega
            exact hLoadBuf ctx.skPtr dqSk skBs (a.eval k) .any (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) hAddr (by omega) (by omega) (by sep_ac_rfl) hStep trivial
        · simp only at hStep; cases hB : Nat.ble (Nat.add (a.maxVal kMax) w.bytes) 1568 <;> rw [hB] at hStep
          · cases hStep
          · rw [pAffPushAnyK_eq] at hStep; have hFit : a.eval k + w.bytes ≤ 1568 := by have := Nat.ble_eq.mp hB; simp only [Nat.add_eq] at this; omega
            exact hLoadBuf ctx.ctPtr dqCt ctBs (a.eval k) .any (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ F) hAddr (by omega) (by omega) (by sep_ac_rfl) hStep trivial
        · cases hStep
      · rename_i s a
        have hAddr : (ProofLib.V4.envGet env av).as64 = kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 (a.eval k) := by rw [hAM.2]
        have hMax := a.eval_le_maxVal hk
        have hStepRo : ∀ (bs : List (BitVec 8)) (pv : PAffVal), kyberDecRoExactBytes s = some bs → a.eval k + w.bytes ≤ bs.length →
            pAffStepOps kMax rest (fe.push pv) sl = some (fe', sl') →
            pv.Matches ctx k kMax (Val.decodeLE w ((bs.drop (a.eval k)).take w.bytes)) →
            (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢
              wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) (.load w av :: rest) env contK := by
          intro bs pv hBs hFit hRest hValM
          have hDup : Kyber1024LoadedCtx ctx.pl ⊢ (ptsTo (kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 (a.eval k)) .discarded ((bs.drop (a.eval k)).take w.bytes) ∗ Kyber1024LoadedCtx ctx.pl) := by
            conv_lhs => rw [pers_dup (Kyber1024LoadedCtx ctx.pl)]
            exact sepConj_mono (kyberDecRoExact_ptsTo_slice ctx.pl s bs (a.eval k) w.bytes hBs hFit).2 (Entails.refl _)
          refine Entails.trans (sepConj_mono hDup (Entails.refl _)) (Entails.trans (Entails.of_eq (by sep_ac_rfl : _ = (ptsTo (kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 (a.eval k)) .discarded ((bs.drop (a.eval k)).take w.bytes) ∗ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F)))) (ProofLib.Arm64.V4.wpOps_cons_load_erased hAddr (by simp; omega) (Entails.trans (sepConj_mono (Entails.refl _) (sep_drop_all _)) (by rw [sepConj_emp]; exact hCallCont (fe.push pv) sl hRest _ stack hLen (by rw [CEnv.toList_push]; exact .cons hValM hEnv) hSl))))
        simp only at hStep; cases hs6 : Nat.beq s 6 <;> rw [hs6] at hStep <;> simp only at hStep
        · cases hRL : kyberDecRoLen s <;> rw [hRL] at hStep <;> simp only at hStep
          · cases hStep
          · rename_i n; cases hB : Nat.ble (Nat.add (a.maxVal kMax) w.bytes) n <;> rw [hB] at hStep
            · cases hStep
            · rw [pAffPushAnyK_eq] at hStep; have hFit : a.eval k + w.bytes ≤ n := by have := Nat.ble_eq.mp hB; simp only [Nat.add_eq] at this; omega
              have ⟨bs, hRo, hBLen⟩ := kyberDecRoLen_eq s hRL
              exact hStepRo bs .any hRo (by omega) hStep trivial
        · have hsEq : s = 6 := Nat.beq_eq.mp hs6; subst hsEq
          have ⟨bs6, hRo6, hZLen⟩ := kyberDecRoLen_eq 6 rfl; simp only [kyberDecRoExactBytes, Option.some.injEq] at hRo6; subst hRo6
          cases hB : Nat.ble (Nat.add (a.maxVal kMax) w.bytes) 256 <;> rw [hB] at hStep
          · cases hStep
          · have hFit : a.eval k + w.bytes ≤ 256 := by have := Nat.ble_eq.mp hB; simp only [Nat.add_eq] at this; omega
            cases w with
            | w16 =>
              simp only at hStep; split at hStep
              · rename_i hEv; rw [pAffPushK_eq] at hStep
                simp only [Bool.and_eq_true, Nat.beq_eq] at hEv
                refine hStepRo Ntt1024Rodata.zetaAtom.bytes (.ne32768 .w16) rfl (by omega) hStep ?_
                rw [← zetaDecodeW16_eq hFit]
                exact zetaDecodeW16_ne_32768 (pAff_even_of_land hAM.1 hk hEv.1 hEv.2) hFit
              · rw [pAffPushAnyK_eq] at hStep
                exact hStepRo Ntt1024Rodata.zetaAtom.bytes .any rfl (by omega) hStep trivial
            | w8 | w32 | w64 | w128 =>
              rw [pAffPushAnyK_eq] at hStep
              exact hStepRo Ntt1024Rodata.zetaAtom.bytes .any rfl (by omega) hStep trivial
    | store w av vv =>
      dsimp only [pAffStepOps] at hStep
      have hAM := hGetM av
      cases hA : fe.get .any av <;> rw [hA] at hStep hAM <;> try cases hStep
      rename_i b a; cases b with | succ _ => cases hStep | zero =>
      simp only at hStep; cases hB : Nat.ble (Nat.add (a.maxVal kMax) w.bytes) 34800 <;> rw [hB] at hStep
      · cases hStep
      · simp only at hStep; rw [forcePSlots_eq] at hStep
        have hLo := a.minVal_le_eval hk; have hMax := a.eval_le_maxVal hk
        have hFit : a.eval k + w.bytes ≤ 34800 := by have := Nat.ble_eq.mp hB; simp only [Nat.add_eq] at this; omega
        have hAddr : (ProofLib.V4.envGet env av).as64 = ctx.ab0 + BitVec.ofNat 64 (a.eval k) := by rw [hAM.2]; rfl
        have hSp := ptsTo_split_slice (base := ctx.ab0) (dq := .full) (bs := stack) (off := a.eval k) (len := w.bytes) (by omega) (by omega)
        refine Entails.trans (Entails.of_eq (by rw [hSp]; sep_ac_rfl : _ = (ptsTo (ctx.ab0 + BitVec.ofNat 64 (a.eval k)) .full ((stack.drop (a.eval k)).take w.bytes) ∗ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full (stack.take (a.eval k)) ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 (a.eval k + w.bytes)) .full (stack.drop (a.eval k + w.bytes)) ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F))))
          (ProofLib.Arm64.V4.wpOps_cons_store_full_erased hAddr (by simp; omega) ?_)
        set enc := Val.encodeLE w (ProofLib.V4.envGet env vv); have hEncLen : enc.length = w.bytes := Val.encodeLE_length w _
        have hM := ptsTo_merge_slice (base := ctx.ab0) (dq := .full) (bs := stack) (patch := enc) (off := a.eval k) (len := w.bytes) (by omega) (by omega) hEncLen
        have hSlAny : GSlotsMatches ctx (ProofLib.Core.V5.updateBytes stack (a.eval k) enc) (pSlotsToG (pSlotsDel (a.minVal kMax) (Nat.add (a.maxVal kMax) w.bytes) sl)) :=
          hDelSub hLo (by simp only [Nat.add_eq]; omega) (gSlotsWrite_any_sound hLen hFit hSl)
        refine Entails.trans (Q := Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full (ProofLib.Core.V5.updateBytes stack (a.eval k) enc) ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F)
          (Entails.of_eq (by rw [← hM]; sep_ac_rfl)) ?_
        have hLen1 : (ProofLib.Core.V5.updateBytes stack (a.eval k) enc).length = 34800 := by rw [updateBytes_length (by omega), hLen]
        cases w with
        | w8 | w16 | w32 | w128 => exact hCallCont fe _ hStep env _ hLen1 hEnv hSlAny
        | w64 =>
          dsimp only at hStep; split at hStep
          · rename_i hc
            have hEvA : a.eval k = a.c := a.isConst_eval hc k
            have hMinA : a.minVal kMax = a.c := by
              rcases a with ⟨c, dk, neg⟩; simp only [PAff.isConst, Nat.beq_eq] at hc; subst hc; cases neg <;> simp [PAff.minVal]
            have hMaxA : a.maxVal kMax = a.c := by
              rcases a with ⟨c, dk, neg⟩; simp only [PAff.isConst, Nat.beq_eq] at hc; subst hc; cases neg <;> simp [PAff.maxVal]
            have hSlWr : ∀ (pv : PVal), pv.toGVal.Matches ctx (ProofLib.V4.envGet env vv) →
                (ProofLib.V4.envGet env vv).ty = MemW.w64.toTy →
                GSlotsMatches ctx (ProofLib.Core.V5.updateBytes stack (a.eval k) enc) (pSlotsToG ((a.c, pv) :: pSlotsDel (a.minVal kMax) (Nat.add (a.maxVal kMax) 8) sl)) := fun pv hVM hTy => by
              rw [hEvA, hMinA, hMaxA]
              change GSlotsMatches ctx _ ((a.c, .w64, pv.toGVal) :: pSlotsToG (pSlotsDel a.c (Nat.add a.c 8) sl))
              rw [pSlotsToG_del]
              have hWr := gSlotsWrite_sound (off := a.c) (w := .w64) hLen (by omega) hSl hVM hTy
              cases pv with
              | any =>
                intro s hs; rcases List.mem_cons.mp hs with rfl | hm
                · exact ⟨by dsimp only [MemW.bytes] at hFit ⊢; omega, trivial⟩
                · exact hWr s hm
              | ptr _ _ | ro _ _ | roPage _ _ | roPageOff _ _ | val _ => exact hWr
            have hVM := hGetM vv
            cases hV : fe.get .any vv <;> rw [hV] at hStep hVM <;> dsimp only at hStep
            · exact hCallCont fe _ hStep env _ hLen1 hEnv hSlAny
            · rename_i bv x; split at hStep
              · rename_i hx; dsimp only [PAffVal.Matches] at hVM; rw [x.isConst_eval hx] at hVM
                exact hCallCont fe _ hStep env _ hLen1 hEnv (hSlWr (.ptr bv x.c) hVM.2 (by rw [hVM.2]))
              · exact hCallCont fe _ hStep env _ hLen1 hEnv hSlAny
            · rename_i sv x; split at hStep
              · rename_i hx; dsimp only [PAffVal.Matches] at hVM; rw [x.isConst_eval hx] at hVM
                exact hCallCont fe _ hStep env _ hLen1 hEnv (hSlWr (.ro sv x.c) hVM.2 (by rw [hVM.2]))
              · exact hCallCont fe _ hStep env _ hLen1 hEnv hSlAny
            · rename_i sv ov; exact hCallCont fe _ hStep env _ hLen1 hEnv (hSlWr (.roPage sv ov) hVM (by rw [hVM]))
            · rename_i sv ov; exact hCallCont fe _ hStep env _ hLen1 hEnv (hSlWr (.roPageOff sv ov) hVM (by rw [hVM]))
            · rename_i x; split at hStep
              · rename_i hx; dsimp only [PAffVal.Matches] at hVM; rw [x.isConst_eval hx] at hVM
                exact hCallCont fe _ hStep env _ hLen1 hEnv (hSlWr (.val (.int .w64 (bv64OfNatFast x.c))) (by rw [bv64OfNatFast_eq]; exact hVM.2.2) (by rw [hVM.2.2]))
              · exact hCallCont fe _ hStep env _ hLen1 hEnv hSlAny
            · exact hCallCont fe _ hStep env _ hLen1 hEnv hSlAny
            · exact hCallCont fe _ hStep env _ hLen1 hEnv hSlAny
            · exact hCallCont fe _ hStep env _ hLen1 hEnv hSlAny
            · exact hCallCont fe _ hStep env _ hLen1 hEnv hSlAny
            · exact hCallCont fe _ hStep env _ hLen1 hEnv hSlAny
            · exact hCallCont fe _ hStep env _ hLen1 hEnv hSlAny
          · exact hCallCont fe _ hStep env _ hLen1 hEnv hSlAny
    | call sym cc av =>
      dsimp only [pAffStepOps] at hStep
      cases hC : pAffStepCall kMax fe sym cc av sl <;> rw [hC] at hStep
      · cases hStep
      · dsimp only at hStep; rw [forcePSlots_eq] at hStep; dsimp only [pAffStepCall] at hC
        by_cases hC0 : (Nat.beq sym 0 && Nat.beq cc 1) = true
        · simp only [hC0, ↓reduceIte] at hC; rcases av with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try cases hC
          dsimp only at hC; split at hC
          · split at hC <;> cases hC
          · cases hC
        simp only [hC0, Bool.false_eq_true, ↓reduceIte] at hC
        by_cases hC2 : (Nat.beq sym 2 && Nat.beq cc 1) = true
        · simp only [hC2, ↓reduceIte] at hC; rcases av with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try cases hC
          dsimp only at hC; split at hC
          · split at hC <;> cases hC
          · cases hC
        simp only [hC2, Bool.false_eq_true, ↓reduceIte] at hC
        by_cases hSym57 : ((Nat.beq sym 5 || Nat.beq sym 7) && Nat.beq cc 2) = true
        swap
        · simp only [hSym57, Bool.false_eq_true, ↓reduceIte] at hC
          by_cases hC15 : (Nat.beq sym 15 && Nat.beq cc 1) = true
          · simp only [hC15, ↓reduceIte] at hC; rcases av with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try cases hC
            dsimp only at hC; split at hC
            · split at hC
              · split at hC
                · split at hC <;> cases hC
                · cases hC
              · cases hC
            · cases hC
          simp only [hC15, Bool.false_eq_true, ↓reduceIte] at hC
          by_cases hC16 : (Nat.beq sym 16 && Nat.beq cc 3) = true
          · simp only [hC16, ↓reduceIte] at hC; rcases av with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;> try cases hC
            dsimp only at hC; split at hC
            · split at hC
              · split at hC
                · split at hC <;> cases hC
                · cases hC
              · cases hC
            · cases hC
          simp only [hC16, Bool.false_eq_true, ↓reduceIte] at hC; cases hC
        simp only [hSym57, ↓reduceIte] at hC
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hSym57
        rcases hSym57 with ⟨hS57, rfl⟩
        have hSym' : (sym = 5 ∧ (if Nat.beq sym 5 then 22 else 10) = 22) ∨ (sym = 7 ∧ (if Nat.beq sym 5 then 22 else 10) = 10) := by
          rcases hS57 with rfl | rfl
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        generalize (if Nat.beq sym 5 then 22 else 10) = need at hC hSym'
        rcases av with _ | ⟨iv, _ | ⟨lv, _ | ⟨ov, _ | _⟩⟩⟩ <;> try cases hC
        dsimp only at hC
        have hIM := hGetM iv; have hLM := hGetM lv; have hOM := hGetM ov
        split at hC; swap; · cases hC
        rename_i ib ai al ao hI hL hO; rw [hI] at hIM; rw [hL] at hLM; rw [hO] at hOM
        split at hC; swap; · cases hC
        rename_i hCond; cases hC
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.add_eq] at hCond
        rcases hCond with ⟨⟨⟨hAlC, hMinC⟩, hAoMax⟩, hIb⟩
        have hAlEv := al.isConst_eval hAlC
        have hAlLt : al.c < 2 ^ 64 := by rw [← hAlEv]; exact Nat.lt_of_le_of_lt (al.eval_le_maxVal hk) hLM.2.1
        have hAiLo := ai.minVal_le_eval hk; have hAiHi := ai.eval_le_maxVal hk
        have hAoLo := ao.minVal_le_eval hk; have hAoHi := ao.eval_le_maxVal hk
        have hRW : gCanReadWrite ib (ai.eval k) need (ao.eval k) 32 = true := by
          rcases hIb with (⟨⟨rfl, h1⟩, h2⟩ | ⟨rfl, h1⟩) | ⟨rfl, h1⟩
          · simp only [gCanReadWrite, Bool.and_eq_true, Nat.ble_eq, disjointRange_iff]; exact ⟨⟨by omega, by omega⟩, by omega⟩
          · simp only [gCanReadWrite, Bool.and_eq_true, Nat.ble_eq]; exact ⟨by omega, by omega⟩
          · simp only [gCanReadWrite, Bool.and_eq_true, Nat.ble_eq]; exact ⟨by omega, by omega⟩
        have hIG : (fe.toList.map (PAffVal.toGVal k)).getD iv .any = .ptr ib (ai.eval k) := by rw [← pAffGetD_toG, ← CEnv.get_eq, hI]; rfl
        have hLG : (fe.toList.map (PAffVal.toGVal k)).getD lv .any = .val (.int .w64 (BitVec.ofNat 64 al.c)) := by rw [← pAffGetD_toG, ← CEnv.get_eq, hL]; dsimp only [PAffVal.toGVal]; rw [hAlEv]
        have hOG : (fe.toList.map (PAffVal.toGVal k)).getD ov .any = .ptr 0 (ao.eval k) := by rw [← pAffGetD_toG, ← CEnv.get_eq, hO]; rfl
        exact gStepCallDeser_sound hAbBound hSkLen hCtLen sym need hSym' hIG hLG hOG
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlLt]; exact hMinC) hRW hLen hEnvG hSl
          (fun s' hl hs => hCallCont fe _ hStep env s' hl hEnv (hDelSub (len := 32) hAoLo (by simp only [Nat.add_eq]; omega) hs))
      · dsimp only at hStep; rw [forcePSlots_eq, pAffPushK_eq] at hStep; dsimp only [pAffStepCall] at hC
        by_cases hC0 : (Nat.beq sym 0 && Nat.beq cc 1) = true
        · simp only [hC0, ↓reduceIte] at hC; simp only [Bool.and_eq_true, Nat.beq_eq] at hC0; rcases hC0 with ⟨rfl, rfl⟩
          rcases av with _ | ⟨dv, _ | ⟨cv, _ | ⟨lv, _ | _⟩⟩⟩ <;> try cases hC
          have hDM := hGetM dv; have hLM := hGetM lv
          dsimp only at hC; split at hC; swap; · cases hC
          rename_i ad al hD hL; rw [hD] at hDM; rw [hL] at hLM
          split at hC; swap; · cases hC
          rename_i hCond; cases hC; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hCond
          have hAlEv := al.isConst_eval hCond.1
          have hAdLo := ad.minVal_le_eval hk; have hAdHi := ad.eval_le_maxVal hk
          have hAlLt : al.c < 2 ^ 64 := by rw [← hAlEv]; exact Nat.lt_of_le_of_lt (al.eval_le_maxVal hk) hLM.2.1
          have hArgs : ProofLib.V4.envGetList env [dv, cv, lv] = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 (ad.eval k)), ProofLib.V4.envGet env cv, .int .w64 (BitVec.ofNat 64 al.c)] := by
            simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hDM.2, hLM.2.2, hAlEv]; rfl
          have hCv : ∃ cBv : BitVec 64, ProofLib.V4.envGet env cv = .int .w64 cBv ∨ True := ⟨0#64, Or.inr trivial⟩
          -- Use `wpOps_cons_call_arm64` via `memsetFullV4Spec` directly? Wait: `memsetFullV4Spec` only reads `(args.getD 1).as64`!
          have hSp0 := ptsTo_split_slice (base := ctx.ab0) (dq := .full) (bs := stack) (off := ad.eval k) (len := al.c) (by omega) (by omega)
          set cByte : BitVec 8 := (ProofLib.V4.envGet env cv).as64.truncate 8
          refine wpOps_cons_call_arm64 (F := Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full (stack.take (ad.eval k)) ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 (ad.eval k + al.c)) .full (stack.drop (ad.eval k + al.c)) ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F)
            (memsetFullV4Spec 1 ((stack.drop (ad.eval k)).take al.c)) (Or.inl ⟨rfl, rfl, Or.inr ⟨_, rfl⟩⟩) ?_ ?_
          · rw [hArgs]; dsimp only [memsetFullV4Spec, ProofLib.V4.Val.as64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; rw [hSp0]
            have hDL : ((stack.drop (ad.eval k)).take al.c).length = (BitVec.ofNat 64 al.c).toNat := by
              rw [List.length_take, List.length_drop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlLt]; omega
            have hDB : (ctx.ab0 + BitVec.ofNat 64 (ad.eval k)).toNat + (BitVec.ofNat 64 al.c).toNat ≤ 2 ^ 64 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlLt]; exact MlKemV5SymEngine.bv64_add_toNat_le hAbBound (by omega)
            exact Entails.trans (pure_sepConj_intro_left (And.intro hDL hDB) (Entails.refl _)) (by sep_cancel)
          · intro rets; rw [hArgs]; dsimp only [memsetFullV4Spec, ProofLib.V4.Val.as64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            refine Entails.trans (by sep_cancel : _ ⊢ (⌜rets = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 (ad.eval k))]⌝ ∗ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full (stack.take (ad.eval k)) ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 (ad.eval k + al.c)) .full (stack.drop (ad.eval k + al.c)) ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 (ad.eval k)) .full (List.replicate (BitVec.ofNat 64 al.c).toNat cByte)))) (pure_sep_elim_l fun hRet => ?_)
            subst hRet; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
            have hRepL : (List.replicate (BitVec.ofNat 64 al.c).toNat cByte).length = al.c := by
              rw [List.length_replicate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlLt]
            have hM0 := ptsTo_merge_slice (base := ctx.ab0) (dq := .full) (bs := stack) (patch := List.replicate (BitVec.ofNat 64 al.c).toNat cByte) (off := ad.eval k) (len := al.c) (by omega) (by omega) hRepL
            refine Entails.trans (Entails.of_eq (by rw [← hM0]; sep_ac_rfl))
              (hCallCont (fe.push (.ptr 0 ad)) _ hStep _ _ (by rw [updateBytes_length (by omega), hLen])
                (by rw [CEnv.toList_push]; exact .cons ⟨hDM.1, rfl⟩ hEnv)
                (hDelSub (len := al.c) hAdLo (by simp only [Nat.add_eq]; omega) (by
                  have hInv := gSlotsInvalidate_updateBytes_sound (off := ad.eval k) (val := List.replicate (BitVec.ofNat 64 al.c).toNat cByte) hLen (by omega) hSl
                  rw [gSlotsInvalidate, hRepL] at hInv; exact hInv)))
        · simp only [hC0, Bool.false_eq_true, ↓reduceIte] at hC
          by_cases hC2 : (Nat.beq sym 2 && Nat.beq cc 1) = true
          · simp only [hC2, ↓reduceIte] at hC; simp only [Bool.and_eq_true, Nat.beq_eq] at hC2; rcases hC2 with ⟨rfl, rfl⟩
            rcases av with _ | ⟨dv, _ | ⟨sv, _ | ⟨lv, _ | _⟩⟩⟩ <;> try cases hC
            have hDM := hGetM dv; have hSM := hGetM sv; have hLM := hGetM lv
            dsimp only at hC; split at hC; swap; · cases hC
            rename_i ad sb asrc al hD hS hL; rw [hD] at hDM; rw [hS] at hSM; rw [hL] at hLM
            split at hC; swap; · cases hC
            rename_i hCond; cases hC; simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.add_eq] at hCond
            rcases hCond with ⟨⟨hAlC, hAdMax⟩, hSb⟩
            have hAlEv := al.isConst_eval hAlC
            have hAdLo := ad.minVal_le_eval hk; have hAdHi := ad.eval_le_maxVal hk
            have hAsLo := asrc.minVal_le_eval hk; have hAsHi := asrc.eval_le_maxVal hk
            have hAlLt : al.c < 2 ^ 64 := by rw [← hAlEv]; exact Nat.lt_of_le_of_lt (al.eval_le_maxVal hk) hLM.2.1
            have hArgs : ProofLib.V4.envGetList env [dv, sv, lv] = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 (ad.eval k)), .int .w64 (gBases ctx sb + BitVec.ofNat 64 (asrc.eval k)), .int .w64 (BitVec.ofNat 64 al.c)] := by
              simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hDM.2, hSM.2, hLM.2.2, hAlEv]; rfl
            have hMemcpyBuf : ∀ (srcPtr : BitVec 64) (dqS : Dfrac) (buf : List (BitVec 8)) (R : SepProp),
                asrc.eval k + al.c ≤ buf.length → srcPtr.toNat + buf.length ≤ 2 ^ 64 → gBases ctx sb = srcPtr →
                (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) = (ptsTo ctx.ab0 .full stack ∗ ptsTo srcPtr dqS buf ∗ R) →
                (∀ s', (ptsTo ctx.ab0 .full s' ∗ ptsTo srcPtr dqS buf ∗ R) = (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full s' ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F)) →
                (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢
                  wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) (.call 2 1 [dv, sv, lv] :: rest) env contK := by
              intro srcPtr dqS buf R hS1 hSrcB hGb hSplit hRej
              have hSp0 := ptsTo_split_slice (base := ctx.ab0) (dq := .full) (bs := stack) (off := ad.eval k) (len := al.c) (by omega) (by omega)
              have ⟨R1, hSp1⟩ := ptsTo_borrow_one (base := srcPtr) (dq := dqS) (bs := buf) (o := asrc.eval k) (l := al.c) hS1 (by omega)
              set srcBs := (buf.drop (asrc.eval k)).take al.c; have hSrcL : srcBs.length = al.c := by simp [srcBs]; omega
              refine wpOps_cons_call_arm64 (F := ptsTo ctx.ab0 .full (stack.take (ad.eval k)) ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 (ad.eval k + al.c)) .full (stack.drop (ad.eval k + al.c)) ∗ R1 ∗ R) (memcpyFullV4Spec 1 dqS ((stack.drop (ad.eval k)).take al.c) srcBs) (Or.inr (Or.inl ⟨rfl, rfl, dqS, _, _, rfl⟩)) ?_ ?_
              · rw [hArgs, hGb]; dsimp only [memcpyFullV4Spec, ProofLib.V4.Val.as64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; rw [hSplit, hSp0, hSp1]
                have hDstL : ((stack.drop (ad.eval k)).take al.c).length = (BitVec.ofNat 64 al.c).toNat := by
                  rw [List.length_take, List.length_drop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlLt]; omega
                have hSrcL' : srcBs.length = (BitVec.ofNat 64 al.c).toNat := by
                  rw [hSrcL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlLt]
                have hDB : (ctx.ab0 + BitVec.ofNat 64 (ad.eval k)).toNat + (BitVec.ofNat 64 al.c).toNat ≤ 2 ^ 64 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlLt]; exact MlKemV5SymEngine.bv64_add_toNat_le hAbBound (by omega)
                have hSB : (srcPtr + BitVec.ofNat 64 (asrc.eval k)).toNat + (BitVec.ofNat 64 al.c).toNat ≤ 2 ^ 64 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlLt]; exact MlKemV5SymEngine.bv64_add_toNat_le hSrcB hS1
                exact Entails.trans (pure_sepConj_intro_left (And.intro hDstL (And.intro hSrcL' (And.intro hDB hSB))) (Entails.refl _)) (by sep_cancel)
              · intro rets; rw [hArgs, hGb]; dsimp only [memcpyFullV4Spec, ProofLib.V4.Val.as64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                refine Entails.trans (by sep_cancel : _ ⊢ (⌜rets = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 (ad.eval k))]⌝ ∗ (ptsTo ctx.ab0 .full (stack.take (ad.eval k)) ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 (ad.eval k + al.c)) .full (stack.drop (ad.eval k + al.c)) ∗ R1 ∗ R ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 (ad.eval k)) .full srcBs ∗ ptsTo (srcPtr + BitVec.ofNat 64 (asrc.eval k)) dqS srcBs))) (pure_sep_elim_l fun hRet => ?_)
                subst hRet; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
                have hM0 := ptsTo_merge_slice (base := ctx.ab0) (dq := .full) (bs := stack) (patch := srcBs) (off := ad.eval k) (len := al.c) (by omega) (by omega) hSrcL
                exact Entails.trans (Entails.of_eq (by rw [← hRej, ← hM0, hSp1]; sep_ac_rfl))
                  (hCallCont (fe.push (.ptr 0 ad)) _ hStep _ _ (by rw [updateBytes_length (by omega), hLen])
                    (by rw [CEnv.toList_push]; exact .cons ⟨hDM.1, rfl⟩ hEnv)
                    (hDelSub (len := al.c) hAdLo (by simp only [Nat.add_eq]; omega) (by simpa [gSlotsInvalidate, hSrcL] using gSlotsInvalidate_updateBytes_sound (off := ad.eval k) (val := srcBs) hLen (by omega) hSl)))
            rcases hSb with (⟨⟨rfl, hAsMax⟩, hDisj⟩ | ⟨rfl, hAsMax⟩) | ⟨rfl, hAsMax⟩
            · refine Entails.trans (by sep_cancel : _ ⊢ (ptsTo ctx.ab0 .full stack ∗ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F)))
                (wpOps_call_memcpy_stack (by simpa [gBases] using hArgs) (Or.inr (Or.inl ⟨rfl, rfl, .full, _, _, rfl⟩)) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (Entails.trans (by sep_cancel) (hCallCont (fe.push (.ptr 0 ad)) _ hStep _ _ (by rw [updateBytes_length (by simp; omega), hLen])
                    (by rw [CEnv.toList_push]; exact .cons ⟨hDM.1, rfl⟩ hEnv)
                    (hDelSub (len := al.c) hAdLo (by simp only [Nat.add_eq]; omega) (by simpa [gSlotsInvalidate, List.length_take, List.length_drop, hLen, Nat.min_eq_left (by omega : al.c ≤ 34800 - asrc.eval k)] using gSlotsInvalidate_updateBytes_sound (off := ad.eval k) (val := (stack.drop (asrc.eval k)).take al.c) hLen (by simp; omega) hSl)))))
            · exact hMemcpyBuf ctx.skPtr dqSk skBs (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) (by omega) (by omega) rfl (by sep_ac_rfl) (fun _ => by sep_ac_rfl)
            · exact hMemcpyBuf ctx.ctPtr dqCt ctBs (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ F) (by omega) (by omega) rfl (by sep_ac_rfl) (fun _ => by sep_ac_rfl)
          · simp only [hC2, Bool.false_eq_true, ↓reduceIte] at hC
            by_cases hSym57 : ((Nat.beq sym 5 || Nat.beq sym 7) && Nat.beq cc 2) = true
            · simp only [hSym57, ↓reduceIte] at hC; rcases av with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try cases hC
              dsimp only at hC; split at hC
              · by_cases h5 : Nat.beq sym 5 = true <;> simp only [h5, ↓reduceIte, Bool.false_eq_true] at hC <;> (split at hC <;> cases hC)
              · cases hC
            simp only [hSym57, Bool.false_eq_true, ↓reduceIte] at hC
            by_cases hC15 : (Nat.beq sym 15 && Nat.beq cc 1) = true
            · simp only [hC15, ↓reduceIte] at hC; simp only [Bool.and_eq_true, Nat.beq_eq] at hC15; rcases hC15 with ⟨rfl, rfl⟩
              rcases av with _ | ⟨dv, _ | ⟨o0v, _ | ⟨o1v, _ | _⟩⟩⟩ <;> try cases hC
              have hDM := hGetM dv; have hO0M := hGetM o0v; have hO1M := hGetM o1v
              dsimp only at hC; split at hC; swap; · cases hC
              rename_i ad ao0 ao1 hD hO0 hO1; rw [hD] at hDM; rw [hO0] at hO0M; rw [hO1] at hO1M
              split at hC; swap; · cases hC
              rename_i hConsts; simp only [Bool.and_eq_true] at hConsts
              split at hC; swap; · cases hC
              rename_i pBase pOff msgLen pBase2 pOff2 msgLen2 hL0 hL1 hL2 hL3
              split at hC; swap; · cases hC
              rename_i hCond; cases hC
              simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hCond
              rcases hCond with ⟨⟨⟨⟨rfl, rfl⟩, hML⟩, hMLt⟩, hK⟩
              have hMsgEq : msgLen2 = msgLen := BitVec.eq_of_toNat_eq hML.symm; subst hMsgEq
              have hArgs : ProofLib.V4.envGetList env [dv, o0v, o1v] = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 ad.c), .int .w64 (ctx.ab0 + BitVec.ofNat 64 ao0.c), .int .w64 (ctx.ab0 + BitVec.ofNat 64 ao1.c)] := by
                dsimp only [PAffVal.Matches] at hDM hO0M hO1M
                rw [ad.isConst_eval hConsts.1.1] at hDM; rw [ao0.isConst_eval hConsts.1.2] at hO0M; rw [ao1.isConst_eval hConsts.2] at hO1M
                simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hDM.2, hO0M.2, hO1M.2]; rfl
              exact gStepCallKeccak_sound hAbBound hSkBound hSkLen hCtBound hCtLen false 64 [dv, o0v, o1v] hArgs
                (by rw [← pSlotsFind_toG, hL0]; rfl) (by rw [← pSlotsFind_toG, hL1]; rfl)
                (by rw [← pSlotsFind_toG, hL2]; rfl) (by rw [← pSlotsFind_toG, hL3]; rfl)
                ⟨hMLt, rfl⟩ hK hLen hEnvG hSl
                (fun r0 s' hl hs => hCallCont (fe.push .any) _ hStep (r0 :: env) s' hl (by rw [CEnv.toList_push]; exact .cons trivial hEnv) (by rw [pSlotsToG_del, pSlotsToG_del]; exact hs))
            · simp only [hC15, Bool.false_eq_true, ↓reduceIte] at hC
              by_cases hC16 : (Nat.beq sym 16 && Nat.beq cc 3) = true
              · simp only [hC16, ↓reduceIte] at hC; simp only [Bool.and_eq_true, Nat.beq_eq] at hC16; rcases hC16 with ⟨rfl, rfl⟩
                rcases av with _ | ⟨dv, _ | ⟨o0v, _ | ⟨ol0v, _ | ⟨o1v, _ | ⟨ol1v, _ | _⟩⟩⟩⟩⟩ <;> try cases hC
                have hDM := hGetM dv; have hO0M := hGetM o0v; have hOL0M := hGetM ol0v; have hO1M := hGetM o1v; have hOL1M := hGetM ol1v
                dsimp only at hC; split at hC; swap; · cases hC
                rename_i ad ao0 al0 ao1 al1 hD hO0 hOL0 hO1 hOL1; rw [hD] at hDM; rw [hO0] at hO0M; rw [hOL0] at hOL0M; rw [hO1] at hO1M; rw [hOL1] at hOL1M
                split at hC; swap; · cases hC
                rename_i hConsts; simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hConsts
                rcases hConsts with ⟨⟨⟨⟨⟨⟨hAdC, hAo0C⟩, hAo1C⟩, hAl0C⟩, hAl1C⟩, hAlEq⟩, hAl32⟩
                split at hC; swap; · cases hC
                rename_i pBase pOff msgLen pBase2 pOff2 msgLen2 hL0 hL1 hL2 hL3
                split at hC; swap; · cases hC
                rename_i hCond; cases hC
                simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hCond
                rcases hCond with ⟨⟨⟨⟨rfl, rfl⟩, hML⟩, hMLt⟩, hK⟩
                have hMsgEq : msgLen2 = msgLen := BitVec.eq_of_toNat_eq hML.symm; subst hMsgEq
                have hArgs : ProofLib.V4.envGetList env [dv, o0v, ol0v, o1v, ol1v] = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 ad.c), .int .w64 (ctx.ab0 + BitVec.ofNat 64 ao0.c), .int .w64 (BitVec.ofNat 64 al0.c), .int .w64 (ctx.ab0 + BitVec.ofNat 64 ao1.c), .int .w64 (BitVec.ofNat 64 al0.c)] := by
                  dsimp only [PAffVal.Matches] at hDM hO0M hOL0M hO1M hOL1M
                  rw [ad.isConst_eval hAdC] at hDM; rw [ao0.isConst_eval hAo0C] at hO0M; rw [ao1.isConst_eval hAo1C] at hO1M
                  rw [al0.isConst_eval hAl0C] at hOL0M; rw [al1.isConst_eval hAl1C, ← hAlEq] at hOL1M
                  simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hDM.2, hO0M.2, hOL0M.2.2, hO1M.2, hOL1M.2.2]; rfl
                exact gStepCallKeccak_sound hAbBound hSkBound hSkLen hCtBound hCtLen true al0.c [dv, o0v, ol0v, o1v, ol1v] hArgs
                  (by rw [← pSlotsFind_toG, hL0]; rfl) (by rw [← pSlotsFind_toG, hL1]; rfl)
                  (by rw [← pSlotsFind_toG, hL2]; rfl) (by rw [← pSlotsFind_toG, hL3]; rfl)
                  ⟨hMLt, hAl32⟩ hK hLen hEnvG hSl
                  (fun r0 s' hl hs => hCallCont (fe.push .any) _ hStep (r0 :: env) s' hl (by rw [CEnv.toList_push]; exact .cons trivial hEnv) (by rw [pSlotsToG_del, pSlotsToG_del]; exact hs))
              · simp only [hC16, Bool.false_eq_true, ↓reduceIte] at hC; cases hC
    | _ => cases hStep

private inductive PAffBlkOut
  | br (tgt : BlockId) (args : List PAffVal) (sl : PSlots)
  | condK (tB : BlockId) (tA : List PAffVal) (fB : BlockId) (fA : List PAffVal) (sl : PSlots)

private def pAffStepTerm (fe : CEnv PAffVal) (tm : ProofLib.V4.Term) (sl : PSlots) : Option PAffBlkOut :=
  match tm with
  | .br tgt av => some (.br tgt (av.map (fe.get .any)) sl)
  | .condBr cv tb ta fb fa => match fe.get .any cv with
    | .val (.bool true) => some (.br tb (ta.map (fe.get .any)) sl)
    | .val (.bool false) => some (.br fb (fa.map (fe.get .any)) sl)
    | .boolK true => some (.condK tb (ta.map (fe.get .any)) fb (fa.map (fe.get .any)) sl)
    | _ => none
  | _ => none

private theorem pAffStepTerm_sl_eq {fe : CEnv PAffVal} {tm : ProofLib.V4.Term} {sl sl' : PSlots} {out : PAffBlkOut}
    (h : pAffStepTerm fe tm sl = some out) :
    (∀ tgt tA, out = .br tgt tA sl' → sl' = sl) ∧
    (∀ tB tA fB fA, out = .condK tB tA fB fA sl' → sl' = sl) := by
  cases tm with
  | br tgt av => cases h; exact ⟨fun _ _ hEq => by cases hEq; rfl, fun _ _ _ _ hEq => nomatch hEq⟩
  | condBr cv tb ta fb fa =>
    dsimp only [pAffStepTerm] at h; split at h <;> cases h
    · exact ⟨(fun _ _ hEq => by cases hEq; rfl), (fun _ _ _ _ hEq => nomatch hEq)⟩
    · exact ⟨(fun _ _ hEq => by cases hEq; rfl), (fun _ _ _ _ hEq => nomatch hEq)⟩
    · exact ⟨(fun _ _ hEq => nomatch hEq), (fun _ _ _ _ hEq => by cases hEq; rfl)⟩
  | _ => cases h

private theorem pAffStepTerm_sound {ctx : GCtx} {jump : BlockId → List Val → SepProp}
    {bid : BlockId} {k kMax : Nat} {tm : ProofLib.V4.Term} {fe : CEnv PAffVal} {env : List Val}
    {sl : PSlots} {out : PAffBlkOut} {P : SepProp}
    (hEnv : List.Forall₂ (PAffVal.Matches ctx k kMax) fe.toList env)
    (hTm : pAffStepTerm fe tm sl = some out)
    (hBr : ∀ tgt tA sl', out = .br tgt tA sl' → ∀ args, List.Forall₂ (PAffVal.Matches ctx k kMax) tA args → P ⊢ jump tgt args)
    (hCondT : ∀ tB tA fB fA sl', out = .condK tB tA fB fA sl' → k ≠ kMax → ∀ args, List.Forall₂ (PAffVal.Matches ctx k kMax) tA args → P ⊢ jump tB args)
    (hCondF : ∀ tB tA fB fA sl', out = .condK tB tA fB fA sl' → k = kMax → ∀ args, List.Forall₂ (PAffVal.Matches ctx k kMax) fA args → P ⊢ jump fB args) :
    P ⊢ ProofLib.V4.wpTerm arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) bid jump (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) tm env := by
  have hMapM : ∀ av, List.Forall₂ (PAffVal.Matches ctx k kMax) (av.map (fe.get .any)) (ProofLib.V4.envGetList env av) := fun av => by
    rw [show fe.get .any = fun v => fe.toList.getD v .any from funext (CEnv.get_eq .any fe)]
    exact pAffEnvGetList_matches hEnv av
  cases tm with
  | br tgt av =>
    cases hTm; exact hBr tgt _ sl rfl _ (hMapM av)
  | condBr cv tb ta fb fa =>
    dsimp only [pAffStepTerm] at hTm; dsimp only [ProofLib.V4.wpTerm]
    have hCM : (fe.get .any cv).Matches ctx k kMax (ProofLib.V4.envGet env cv) := by
      rw [CEnv.get_eq]; exact pAffEnvGet_matches hEnv cv
    split at hTm <;> cases hTm
    · rename_i hC; rw [hC] at hCM; change _ ⊢ emp ∗ _; rw [hCM, emp_sepConj]; simp only [ProofLib.V4.Val.asBool, ↓reduceIte]; exact hBr tb _ sl rfl _ (hMapM ta)
    · rename_i hC; rw [hC] at hCM; change _ ⊢ emp ∗ _; rw [hCM, emp_sepConj]; simp only [ProofLib.V4.Val.asBool, Bool.false_eq_true, ↓reduceIte]; exact hBr fb _ sl rfl _ (hMapM fa)
    · rename_i hC; rw [hC] at hCM; change _ ⊢ emp ∗ _; rw [hCM, emp_sepConj]; dsimp only [ProofLib.V4.Val.asBool, ↓reduceIte]
      by_cases hEq : k = kMax
      · have hCond : decide (k ≠ kMax) = false := by simp [hEq]
        rw [hCond]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact hCondF tb _ fb _ sl rfl hEq _ (hMapM fa)
      · have hCond : decide (k ≠ kMax) = true := by simp [hEq]
        rw [hCond]; simp only [↓reduceIte]
        exact hCondT tb _ fb _ sl rfl hEq _ (hMapM ta)
  | _ => cases hTm

private def pAffStepBlk (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) (kMax : Nat)
    (bid : BlockId) (args : List PAffVal) (sl : PSlots) : Option PAffBlkOut :=
  match Nat.blt bid 88 with
  | false => none
  | true => match blkTree.get? bid with
    | none => none
    | some blk => match Nat.beq args.length blk.params.length with
      | false => none
      | true => match pAffStepOps kMax blk.ops (pAffOfArgs args) sl with
        | none => none
        | some (fe', sl') => pAffStepTerm fe' blk.term sl'

private theorem pAffStepBlk_sound {ctx : GCtx} {ab : AllocaId → BitVec 64} {dqSk dqCt : Dfrac} {skBs ctBs : List (BitVec 8)}
    {jump : BlockId → List Val → SepProp} (hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx ctx.pl) ab jump b vs ⊢ jump b vs)
    {k kMax : Nat} (hk : k ≤ kMax)
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0) (hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : ctx.skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (hCtBound : ctx.ctPtr.toNat + 1568 ≤ 2 ^ 64) (hCtLen : ctBs.length = 1568)
    {bid : BlockId} {sargs : List PAffVal} {sl : PSlots} {out : PAffBlkOut} {F : SepProp}
    (hBlk : pAffStepBlk kyberDecBlocksTree kMax bid sargs sl = some out)
    (hBr : ∀ tgt tA sl', out = .br tgt tA sl' → ∀ (args' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
      List.Forall₂ (PAffVal.Matches ctx k kMax) tA args' → GSlotsMatches ctx stack' (pSlotsToG sl') →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢ jump tgt args')
    (hCondT : ∀ tB tA fB fA sl', out = .condK tB tA fB fA sl' → k ≠ kMax → ∀ (args' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
      List.Forall₂ (PAffVal.Matches ctx k kMax) tA args' → GSlotsMatches ctx stack' (pSlotsToG sl') →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢ jump tB args')
    (hCondF : ∀ tB tA fB fA sl', out = .condK tB tA fB fA sl' → k = kMax → ∀ (args' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
      List.Forall₂ (PAffVal.Matches ctx k kMax) fA args' → GSlotsMatches ctx stack' (pSlotsToG sl') →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢ jump fB args')
    (args : List Val) (stack : List (BitVec 8)) (hLen : stack.length = 34800)
    (hArgs : List.Forall₂ (PAffVal.Matches ctx k kMax) sargs args) (hSl : GSlotsMatches ctx stack (pSlotsToG sl)) :
    (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢ jump bid args := by
  dsimp only [pAffStepBlk] at hBlk
  cases hLt : Nat.blt bid 88 <;> rw [hLt] at hBlk; · cases hBlk
  rw [kyberDecBlocksTree, get?_idxTreeOfList] at hBlk; dsimp only at hBlk
  cases hB : mlkemV5KyberDec_l1.blocks[bid]? <;> rw [hB] at hBlk; · cases hBlk
  rename_i blk; dsimp only at hBlk
  cases hLE : Nat.beq sargs.length blk.params.length <;> rw [hLE] at hBlk; · cases hBlk
  dsimp only at hBlk
  cases hOps : pAffStepOps kMax blk.ops (pAffOfArgs sargs) sl <;> rw [hOps] at hBlk; · cases hBlk
  rename_i st'; rcases st' with ⟨fe', sl'⟩; dsimp only at hBlk
  have hRaw := prefixBlock_rawIds_ok (Nat.blt_eq.mp hLt) hB
  refine Entails.trans ?_ (hStepJ bid args)
  unfold wpPStep ProofLib.V4.wpBlockStep; rw [hB]
  change _ ⊢ emp ∗ wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) blk.ops args.reverse _
  rw [emp_sepConj]
  refine pAffStepOps_sound hk hAb0 hAlign hAbBound hSkBound hSkLen hCtBound hCtLen blk.ops _ F (pAffOfArgs sargs) fe' sl sl' hRaw hOps ?_ args.reverse stack hLen (by rw [pAffOfArgs_toList]; exact List.forall₂_reverse_iff.mpr hArgs) hSl
  intro env' stack' hLen' hEnv' hSl'
  refine ProofLib.Arm64.V4.wpOps_nil_erased ?_
  exact pAffStepTerm_sound hEnv' hBlk
    (fun tgt tA sl'' hEq a' hm' => by have hSlEq := (pAffStepTerm_sl_eq hBlk).1 tgt tA hEq; subst sl''; exact hBr tgt tA sl' hEq a' stack' hLen' hm' hSl')
    (fun tB tA fB fA sl'' hEq hNe a' hm' => by have hSlEq := (pAffStepTerm_sl_eq hBlk).2 tB tA fB fA hEq; subst sl''; exact hCondT tB tA fB fA sl' hEq hNe a' stack' hLen' hm' hSl')
    (fun tB tA fB fA sl'' hEq hKeq a' hm' => by have hSlEq := (pAffStepTerm_sl_eq hBlk).2 tB tA fB fA hEq; subst sl''; exact hCondF tB tA fB fA sl' hEq hKeq a' stack' hLen' hm' hSl')

private inductive PAffPlan
  | blocks (n : Nat)
  | loop (kMax : Nat) (strides : List (Nat × Nat × Bool)) (bodyLen : Nat)

private def pAffRunBlks (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) (kMax : Nat) :
    Nat → BlockId → List PAffVal → PSlots → Option (BlockId × List PAffVal × PSlots)
  | 0, b, a, sl => some (b, a, sl)
  | n + 1, b, a, sl => match pAffStepBlk blkTree kMax b a sl with
    | some (.br nb na nsl) => pAffRunBlks blkTree kMax n nb na nsl
    | _ => none

private theorem pAffRunBlks_sound {ctx : GCtx} {ab : AllocaId → BitVec 64} {dqSk dqCt : Dfrac} {skBs ctBs : List (BitVec 8)}
    {jump : BlockId → List Val → SepProp} (hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx ctx.pl) ab jump b vs ⊢ jump b vs)
    {k kMax : Nat} (hk : k ≤ kMax)
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0) (hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : ctx.skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (hCtBound : ctx.ctPtr.toNat + 1568 ≤ 2 ^ 64) (hCtLen : ctBs.length = 1568) :
    ∀ (n : Nat) (b eb : BlockId) (a ea : List PAffVal) (sl esl : PSlots) (F : SepProp),
      pAffRunBlks kyberDecBlocksTree kMax n b a sl = some (eb, ea, esl) →
      (∀ (args' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
        List.Forall₂ (PAffVal.Matches ctx k kMax) ea args' → GSlotsMatches ctx stack' (pSlotsToG esl) →
        (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢ jump eb args') →
      ∀ (args : List Val) (stack : List (BitVec 8)), stack.length = 34800 →
        List.Forall₂ (PAffVal.Matches ctx k kMax) a args → GSlotsMatches ctx stack (pSlotsToG sl) →
        (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢ jump b args
  | 0, b, eb, a, ea, sl, esl, F, hRun, hCont, args, stack, hLen, hArgs, hSl => by
    cases hRun; exact hCont args stack hLen hArgs hSl
  | n + 1, b, eb, a, ea, sl, esl, F, hRun, hCont, args, stack, hLen, hArgs, hSl => by
    dsimp only [pAffRunBlks] at hRun
    cases hSt : pAffStepBlk kyberDecBlocksTree kMax b a sl <;> rw [hSt] at hRun; · cases hRun
    rename_i out; cases out with
    | condK _ _ _ _ _ => cases hRun
    | br nb na nsl =>
      exact pAffStepBlk_sound hStepJ hk hAb0 hAlign hAbBound hSkBound hSkLen hCtBound hCtLen hSt
        (fun _ _ _ hEq a' s' hl hm hs => by cases hEq; exact pAffRunBlks_sound hStepJ hk hAb0 hAlign hAbBound hSkBound hSkLen hCtBound hCtLen n nb eb na ea nsl esl F hRun hCont a' s' hl hm hs)
        (fun _ _ _ _ _ hEq => nomatch hEq) (fun _ _ _ _ _ hEq => nomatch hEq) args stack hLen hArgs hSl

private def pAffRunPlan (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) :
    List PAffPlan → BlockId → List PAffVal → PSlots → Option (BlockId × List PAffVal × PSlots)
  | [], b, a, sl => some (b, a, sl)
  | .blocks n :: rest, b, a, sl => match pAffRunBlks blkTree 0 n b a sl with
    | some (b', a', sl') => pAffRunPlan blkTree rest b' a' sl'
    | none => none
  | .loop kMax strides bodyLen :: rest, b, a, sl =>
    if a.all PAffVal.noK then
      match attachStrides a strides with
      | none => none
      | some kArgs =>
        if kArgs.all (PAffVal.wf kMax) then
          match pAffRunBlks blkTree kMax (bodyLen - 1) b kArgs sl with
          | none => none
          | some (bTail, aTail, slTail) =>
            match pAffStepBlk blkTree kMax bTail aTail slTail with
            | some (.condK tB tA fB fA slEnd) =>
              if Nat.beq tB b && pAffListSub tA (kArgs.map PAffVal.shiftK) && pSlotsSub sl slEnd then
                pAffRunPlan blkTree rest fB (fA.map (PAffVal.substK kMax)) sl
              else none
            | _ => none
        else none
    else none

private theorem pAffRunPlan_sound {ctx : GCtx} {ab : AllocaId → BitVec 64} {dqSk dqCt : Dfrac} {skBs ctBs : List (BitVec 8)}
    {jump : BlockId → List Val → SepProp} (hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx ctx.pl) ab jump b vs ⊢ jump b vs)
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0) (hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : ctx.skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (hCtBound : ctx.ctPtr.toNat + 1568 ≤ 2 ^ 64) (hCtLen : ctBs.length = 1568) :
    ∀ (plan : List PAffPlan) (b eb : BlockId) (a ea : List PAffVal) (sl esl : PSlots) (F : SepProp),
      pAffRunPlan kyberDecBlocksTree plan b a sl = some (eb, ea, esl) →
      (∀ (args' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
        List.Forall₂ (PAffVal.Matches ctx 0 0) ea args' → GSlotsMatches ctx stack' (pSlotsToG esl) →
        (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢ jump eb args') →
      ∀ (args : List Val) (stack : List (BitVec 8)), stack.length = 34800 →
        List.Forall₂ (PAffVal.Matches ctx 0 0) a args → GSlotsMatches ctx stack (pSlotsToG sl) →
        (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢ jump b args
  | [], b, eb, a, ea, sl, esl, F, hRun, hCont, args, stack, hLen, hArgs, hSl => by
    cases hRun; exact hCont args stack hLen hArgs hSl
  | .blocks n :: rest, b, eb, a, ea, sl, esl, F, hRun, hCont, args, stack, hLen, hArgs, hSl => by
    dsimp only [pAffRunPlan] at hRun
    cases hB : pAffRunBlks kyberDecBlocksTree 0 n b a sl <;> rw [hB] at hRun; · cases hRun
    rename_i mid; rcases mid with ⟨b', a', sl'⟩
    exact pAffRunBlks_sound hStepJ (Nat.le_refl 0) hAb0 hAlign hAbBound hSkBound hSkLen hCtBound hCtLen n b b' a a' sl sl' F hB
      (pAffRunPlan_sound hStepJ hAb0 hAlign hAbBound hSkBound hSkLen hCtBound hCtLen rest b' eb a' ea sl' esl F hRun hCont)
      args stack hLen hArgs hSl
  | .loop kMax strides bodyLen :: rest, b, eb, a, ea, sl, esl, F, hRun, hCont, args, stack, hLen, hArgs, hSl => by
    dsimp only [pAffRunPlan] at hRun
    split at hRun; swap; · cases hRun
    rename_i hNoK
    cases hAt : attachStrides a strides <;> rw [hAt] at hRun; · cases hRun
    rename_i kArgs; dsimp only at hRun
    split at hRun; swap; · cases hRun
    rename_i hWf
    cases hBody : pAffRunBlks kyberDecBlocksTree kMax (bodyLen - 1) b kArgs sl <;> rw [hBody] at hRun; · cases hRun
    rename_i tail; rcases tail with ⟨bTail, aTail, slTail⟩; dsimp only at hRun
    cases hTail : pAffStepBlk kyberDecBlocksTree kMax bTail aTail slTail <;> rw [hTail] at hRun; · cases hRun
    rename_i out; cases out with
    | br _ _ _ => cases hRun
    | condK tB tA fB fA slEnd =>
      dsimp only at hRun; split at hRun; swap; · cases hRun
      rename_i hChk; simp only [Bool.and_eq_true, Nat.beq_eq] at hChk
      rcases hChk with ⟨⟨rfl, hSubA⟩, hSubSl⟩
      have hRest := pAffRunPlan_sound hStepJ hAb0 hAlign hAbBound hSkBound hSkLen hCtBound hCtLen rest fB eb (fA.map (PAffVal.substK kMax)) ea sl esl F hRun hCont
      have hLoop : ∀ (rem k : Nat), k + rem = kMax →
          ∀ (argsK : List Val) (stackK : List (BitVec 8)), stackK.length = 34800 →
            List.Forall₂ (PAffVal.Matches ctx k kMax) kArgs argsK → GSlotsMatches ctx stackK (pSlotsToG sl) →
            (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stackK ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) ⊢ jump tB argsK := by
        intro rem; induction rem with
        | zero =>
          intro k hk argsK stackK hLenK hArgsK hSlK
          have hkEq : k = kMax := by omega
          exact pAffRunBlks_sound hStepJ (by omega) hAb0 hAlign hAbBound hSkBound hSkLen hCtBound hCtLen (bodyLen - 1) tB bTail kArgs aTail sl slTail F hBody
            (fun aT sT hLT hAT hSlT => pAffStepBlk_sound hStepJ (by omega) hAb0 hAlign hAbBound hSkBound hSkLen hCtBound hCtLen hTail
              (fun _ _ _ hEq => nomatch hEq)
              (fun _ _ _ _ _ _ hNe => False.elim (hNe hkEq))
              (fun _ _ _ _ _ hEq _ aF sF hLF hAF hSlF => by
                cases hEq
                have hF0 : List.Forall₂ (PAffVal.Matches ctx 0 0) (fA.map (PAffVal.substK kMax)) aF := by
                  rw [← hkEq]; clear hRest hBody hTail hRun hCont hAt hWf hSubA hSubSl hNoK
                  induction hAF with | nil => exact .nil | cons h1 _ ih => exact .cons (PAffVal.substK_matches (by omega) h1) ih
                exact hRest aF sF hLF hF0 (pSlotsSub_sound hSubSl hSlF))
              aT sT hLT hAT hSlT) argsK stackK hLenK hArgsK hSlK
        | succ r ih =>
          intro k hk argsK stackK hLenK hArgsK hSlK
          have hkLt : k < kMax := by omega
          exact pAffRunBlks_sound hStepJ (by omega) hAb0 hAlign hAbBound hSkBound hSkLen hCtBound hCtLen (bodyLen - 1) tB bTail kArgs aTail sl slTail F hBody
            (fun aT sT hLT hAT hSlT => pAffStepBlk_sound hStepJ (by omega) hAb0 hAlign hAbBound hSkBound hSkLen hCtBound hCtLen hTail
              (fun _ _ _ hEq => nomatch hEq)
              (fun _ _ _ _ _ hEq _ aN sN hLN hAN hSlN => by
                cases hEq
                have hSh : List.Forall₂ (PAffVal.Matches ctx k kMax) (kArgs.map PAffVal.shiftK) aN := pAffListSub_sound hSubA hAN
                have hNextM : List.Forall₂ (PAffVal.Matches ctx (k + 1) kMax) kArgs aN := by
                  have hGo : ∀ {ks : List PAffVal} {vs : List Val}, ks.all (PAffVal.wf kMax) = true →
                      List.Forall₂ (PAffVal.Matches ctx k kMax) (ks.map PAffVal.shiftK) vs →
                      List.Forall₂ (PAffVal.Matches ctx (k + 1) kMax) ks vs := by
                    intro ks; induction ks with
                    | nil => intro vs _ h; cases h; exact .nil
                    | cons ka kat ihK =>
                      intro vs hw h; cases vs with
                      | nil => cases h
                      | cons vn vnt =>
                        simp only [List.all_cons, Bool.and_eq_true] at hw
                        cases h with | cons h1 ht => exact .cons (PAffVal.shiftK_matches hw.1 hkLt h1) (ihK hw.2 ht)
                  exact hGo hWf hSh
                exact ih (k + 1) (by omega) aN sN hLN hNextM (pSlotsSub_sound hSubSl hSlN))
              (fun _ _ _ _ _ _ hKeq => False.elim (by omega))
              aT sT hLT hAT hSlT) argsK stackK hLenK hArgsK hSlK
      exact hLoop kMax 0 (by omega) args stack hLen (attachStrides_matches0 hAt hWf hArgs hNoK) hSl

private def pAffPlanB1To12 : List PAffPlan := [
  .blocks 1, .loop 15 [(0, 32, false), (2, 24, false)] 1,
  .blocks 1, .loop 15 [(0, 32, false), (1, 24, false)] 1,
  .blocks 1, .loop 15 [(0, 32, false), (1, 24, false)] 1,
  .blocks 1, .loop 15 [(0, 32, false), (1, 24, false)] 1,
  .blocks 3
]

private def pAffOneIter12 : List PAffPlan := [
  .loop 15 [(0, 22, false), (6, 32, false)] 1, .blocks 14,
  .loop 15 [(0, 4, false), (1, 32, false)] 1, .blocks 1,
  .loop 15 [(0, 8, false), (1, 32, false)] 1, .blocks 4
]

private def pAffOneIter12Last : List PAffPlan := [
  .loop 15 [(0, 22, false), (6, 32, false)] 1, .blocks 14,
  .loop 15 [(0, 4, false), (1, 32, false)] 1, .blocks 1,
  .loop 15 [(0, 8, false), (1, 32, false)] 1, .blocks 3
]

private def pAffPlan12To33 : List PAffPlan :=
  pAffOneIter12 ++ pAffOneIter12 ++ pAffOneIter12 ++ pAffOneIter12Last

private def pAffOneIter38 : List PAffPlan := [.loop 15 [(31, 32, false), (32, 8, false)] 5, .blocks 3]
private def pAffOneIter38Last : List PAffPlan := [.loop 15 [(31, 32, false), (32, 8, false)] 5, .blocks 2]

private def pAffPlan33To45 : List PAffPlan :=
  [.blocks 1, .loop 15 [(0, 32, false), (6, 10, false)] 1, .blocks 3] ++
  pAffOneIter38 ++ pAffOneIter38 ++ pAffOneIter38 ++ pAffOneIter38Last

private def pAffPlan45To88 : List PAffPlan := [
  .blocks 1, .loop 15 [(0, 32, false), (1, 8, true)] 1,
  .blocks 1, .loop 15 [(0, 32, false), (1, 4, true)] 1,
  .blocks 25, .loop 15 [(0, 32, false)] 1,
  .blocks 1, .loop 15 [(0, 1, false), (1, 32, false)] 1,
  .blocks 4,
  .loop 15 [(0, 32, false), (1, 24, false)] 1, .blocks 1,
  .loop 15 [(0, 32, false), (8, 24, false)] 1, .blocks 1,
  .loop 15 [(0, 32, false), (1, 24, false)] 1, .blocks 1,
  .loop 15 [(0, 32, false), (7, 24, false)] 1
]

private def checkB0To12Aff (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) : Bool :=
  match blkTree.get? 0 with
  | some b0 => match b0.ops.drop 76 with
      | .load _ _ :: _ => match gStepPrefixOps (b0.ops.take 76) ([.ptr 2 0, .ptr 1 0, .any], [(false, 34800)], []) with
          | some (senv76, m76, slots76) => if gSlotsCovered m76 slots76 then
              match pAffStepOps 0 (b0.ops.drop 76) (pAffOfArgs (senv76.map (fun gv => PAffVal.ofPVal (pOfGVal gv))).reverse) (gSlotsToP slots76) with
              | some (feEnd, slotsEnd) => match pAffStepTerm feEnd b0.term slotsEnd with
                  | some (.br b1 a1 sl1) => match pAffRunPlan blkTree pAffPlanB1To12 b1 a1 sl1 with
                      | some (endBid, endArgs, endSlots) => Nat.beq endBid 12 && pAffListSub endArgs (pB12Args.map PAffVal.ofPVal) && pSlotsSub pMidSlots endSlots
                      | none => false
                  | _ => false
              | none => false
            else false
          | none => false
      | _ => false
  | none => false

private def checkPAffSeg (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) (plan : List PAffPlan)
    (fromBid toBid : BlockId) (inArgs outArgs : List PVal) (inSlots outSlots : PSlots) : Bool :=
  match pAffRunPlan blkTree plan fromBid (inArgs.map PAffVal.ofPVal) inSlots with
  | some (eb, ea, esl) => Nat.beq eb toBid && pAffListSub ea (outArgs.map PAffVal.ofPVal) && pSlotsSub outSlots esl
  | none => false

private theorem of_forceKyber {P : ProofLib.Arm64.V4.IdxTree V4Block → Bool}
    (h : forceIdxTree kyberDecBlocksTree P = true) : P kyberDecBlocksTree = true := by
  rw [forceIdxTree_eq] at h; exact h

private theorem gB0To12_ok : checkB0To12Aff kyberDecBlocksTree = true :=
  of_forceKyber (P := checkB0To12Aff) (by decide +kernel)
private theorem gB12To33_ok : checkPAffSeg kyberDecBlocksTree pAffPlan12To33 12 33 pB12Args pB88Args pMidSlots pMidSlots = true :=
  of_forceKyber (P := fun bt => checkPAffSeg bt pAffPlan12To33 12 33 pB12Args pB88Args pMidSlots pMidSlots) (by decide +kernel)
private theorem gB33To45_ok : checkPAffSeg kyberDecBlocksTree pAffPlan33To45 33 45 pB88Args pB45Args pMidSlots pMidSlots = true :=
  of_forceKyber (P := fun bt => checkPAffSeg bt pAffPlan33To45 33 45 pB88Args pB45Args pMidSlots pMidSlots) (by decide +kernel)
private theorem gB45To88_ok : checkPAffSeg kyberDecBlocksTree pAffPlan45To88 45 88 pB45Args pB88Args pMidSlots pB80Slots = true :=
  of_forceKyber (P := fun bt => checkPAffSeg bt pAffPlan45To88 45 88 pB45Args pB88Args pMidSlots pB80Slots) (by decide +kernel)

private theorem gValList_eq_of_beq {xs ys : List GVal} (h : (xs == ys) = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [BEq.beq] at h ⊢
  | cons x xt ih => cases ys with | nil => simp [BEq.beq] at h | cons y yt =>
      simp only [BEq.beq, List.beq, Bool.and_eq_true] at h; rw [gVal_eq_of_beq h.1, ih h.2]

private theorem checkB0To12Aff_spec (h : checkB0To12Aff kyberDecBlocksTree = true) :
    ∃ b0 w76 addr76 rest76 senv76 m76 slots76 feEnd slotsEnd b1 a1 mid1Args mid1Slots,
      mlkemV5KyberDec_l1.blocks[0]? = some b0 ∧ b0.ops.drop 76 = .load w76 addr76 :: rest76 ∧
      gStepPrefixOps (b0.ops.take 76) ([.ptr 2 0, .ptr 1 0, .any], [(false, 34800)], []) = some (senv76, m76, slots76) ∧
      gSlotsCovered m76 slots76 = true ∧
      pAffStepOps 0 (b0.ops.drop 76) (pAffOfArgs (senv76.map (fun gv => PAffVal.ofPVal (pOfGVal gv))).reverse) (gSlotsToP slots76) = some (feEnd, slotsEnd) ∧
      pAffStepTerm feEnd b0.term slotsEnd = some (.br b1 a1 slotsEnd) ∧
      pAffRunPlan kyberDecBlocksTree pAffPlanB1To12 b1 a1 slotsEnd = some (12, mid1Args, mid1Slots) ∧
      pAffListSub mid1Args (pB12Args.map PAffVal.ofPVal) = true ∧
      pSlotsSub pMidSlots mid1Slots = true := by
  dsimp only [checkB0To12Aff] at h; rw [show kyberDecBlocksTree.get? 0 = mlkemV5KyberDec_l1.blocks[0]? from get?_idxTreeOfList _ 0] at h
  cases hB0 : mlkemV5KyberDec_l1.blocks[0]? with | none => rw [hB0] at h; cases h | some b0 =>
  rw [hB0] at h; dsimp only at h
  cases hDr : b0.ops.drop 76 with | nil => rw [hDr] at h; cases h | cons op76 rest76 =>
  rw [hDr] at h; cases op76 with | load w76 addr76 => _ | _ => cases h
  dsimp only at h; cases hPre : gStepPrefixOps (b0.ops.take 76) ([.ptr 2 0, .ptr 1 0, .any], [(false, 34800)], []) with | none => rw [hPre] at h; cases h | some st76 =>
  rcases st76 with ⟨senv76, m76, slots76⟩; rw [hPre] at h; dsimp only at h; split at h; swap; · cases h
  rename_i hCov; cases hPost : pAffStepOps 0 (.load w76 addr76 :: rest76) (pAffOfArgs (senv76.map (fun gv => PAffVal.ofPVal (pOfGVal gv))).reverse) (gSlotsToP slots76) with | none => rw [hPost] at h; cases h | some stEnd =>
  rcases stEnd with ⟨feEnd, slotsEnd⟩; rw [hPost] at h; dsimp only at h; rw [← hDr] at hPost
  cases hTm : pAffStepTerm feEnd b0.term slotsEnd with | none => rw [hTm] at h; cases h | some nxt =>
  rw [hTm] at h; cases nxt with | condK _ _ _ _ _ => cases h | br b1 a1 sl1 =>
  have hSlEq : sl1 = slotsEnd := (pAffStepTerm_sl_eq hTm).1 b1 a1 rfl
  subst sl1; dsimp only at h
  cases hRun1 : pAffRunPlan kyberDecBlocksTree pAffPlanB1To12 b1 a1 slotsEnd with | none => rw [hRun1] at h; cases h | some out1 =>
  rcases out1 with ⟨mid1Bid, mid1Args, mid1Slots⟩; rw [hRun1] at h; simp only [Bool.and_eq_true] at h
  have hB := Nat.beq_eq.mp h.1.1; subst hB
  exact ⟨b0, w76, addr76, rest76, senv76, m76, slots76, feEnd, slotsEnd, b1, a1, mid1Args, mid1Slots, rfl, hDr, hPre, hCov, hPost, hTm, hRun1, h.1.2, h.2⟩


private theorem checkPAffSeg_spec {plan : List PAffPlan} {fromBid toBid : BlockId}
    {inArgs outArgs : List PVal} {inSlots outSlots : PSlots}
    (h : checkPAffSeg kyberDecBlocksTree plan fromBid toBid inArgs outArgs inSlots outSlots = true) :
    ∃ ea esl, pAffRunPlan kyberDecBlocksTree plan fromBid (inArgs.map PAffVal.ofPVal) inSlots = some (toBid, ea, esl) ∧
      pAffListSub ea (outArgs.map PAffVal.ofPVal) = true ∧ pSlotsSub outSlots esl = true := by
  dsimp only [checkPAffSeg] at h
  cases hR : pAffRunPlan kyberDecBlocksTree plan fromBid (inArgs.map PAffVal.ofPVal) inSlots with
  | none => rw [hR] at h; cases h
  | some p => rcases p with ⟨eb, ea, esl⟩; rw [hR] at h; simp only [Bool.and_eq_true] at h
              have hB := Nat.beq_eq.mp h.1.1; subst hB; exact ⟨ea, esl, rfl, h.1.2, h.2⟩

private theorem step_b0_to_b88 {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {sretPtr skPtr ctPtr : BitVec 64} {dqSk dqCt : Dfrac} {skBs ctBs : List (BitVec 8)}
    (hAb : FrameChunksAbLayout mlkemV5KyberDec_hints.frameSize mlkemV5KyberDec_hints.chunks ab)
    (hSkLen : skBs.length = 3168) (hCtLen : ctBs.length = 1568)
    (hCont : ∀ stack88 : List (BitVec 8), stack88.length = 34800 →
      Val.decodeLE .w64 ((stack88.drop 2192).take 8) = .int .w64 skPtr →
      Val.decodeLE .w64 ((stack88.drop 264).take 8) = .int .w64 (ab 0 + 30840#64) →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack88 ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs) ⊢
        wpP (kyberDecDivEnvCtx pl) ab 88 [.int .w64 (ab 0 + 28760#64), .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 34864#64)]) :
    (Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗ allocaRes mlkemV5KyberDec_l1.allocas ab) ⊢
      wpP (kyberDecDivEnvCtx pl) ab 0 [.int .w64 sretPtr, .int .w64 skPtr, .int .w64 ctPtr] := by
  have hAlign := ab0_mod16_of_frameChunks hAb
  have hAllocaEq : allocaRes mlkemV5KyberDec_l1.allocas ab = (⌜(ab 0).toNat + 34800 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 34800 ∗ emp) := ProofLib.Arm64.V4.allocaRes_singleton _ ab
  rw [hAllocaEq, sepConj_emp]
  have hLim : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
  have hVa : ∀ {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat},
      bs.length = n → 0 < n → ptsTo ptr dq bs ⊢ ⌜ptr.toNat + n ≤ 2 ^ 64⌝ ∗ ptsTo ptr dq bs := fun {ptr dq bs n} hL hPos => by
    have h1 := AtomSep.ptsTo_va_bound (addr := ptr) (dq := dq) (bs := bs) (by intro h; simp [h] at hL; omega)
    rw [hL] at h1; rw [← AtomSep.pers_and_eq_sepConj]
    exact AtomSep.sepAnd_intro (by rw [← sepConj_emp (ptsTo ptr dq bs), ← sepConj_emp ⌜_⌝]; exact Entails.trans (sepConj_mono h1 (Entails.refl _)) (pure_sep_elim_l fun h => pure_sepConj_intro_left (by omega) (Entails.refl _))) (Entails.refl _)
  refine Entails.trans (Q := ⌜(ab 0).toNat + 34800 ≤ 2 ^ 64⌝ ∗ ⌜skPtr.toNat + 3168 ≤ 2 ^ 64⌝ ∗ ⌜ctPtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
      (Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗ ptsToUninit (ab 0) 34800))
    (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (hVa hSkLen (by decide)) (sepConj_mono (hVa hCtLen (by decide)) (Entails.refl _)))) (by sep_cancel))
    (pure_sep_elim_l fun hAbBound => pure_sep_elim_l fun hSkBound => pure_sep_elim_l fun hCtBound => ?_)
  rcases checkB0To12Aff_spec gB0To12_ok with ⟨b0, w76, addr76, rest76, senv76, m76, slots76, feEnd, slotsEnd, b1, a1, mid1Args, mid1Slots, hB0, hDr, hPre, hCov, hPost, hTm, hRun1, hSubA1, hSub1⟩
  let ctx0 : GCtx := { pl := pl, ab0 := ab 0, skPtr := skPtr, ctPtr := ctPtr, rho := [], st := fun _ => Array.replicate 25 0#64, cnts := fun _ => 0 }
  refine Entails.trans ?_ (ProofLib.V4.wpBlockPartial_fold arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} mlkemV5KyberDec_l1 ab _ _ _ 0 _)
  unfold ProofLib.V4.wpBlockStep; rw [hB0]
  change _ ⊢ emp ∗ wpOps arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} ab (fun _ _ => False) b0.ops [.int .w64 ctPtr, .int .w64 skPtr, .int .w64 sretPtr] _
  rw [emp_sepConj, ← List.take_append_drop 76 b0.ops]
  have hSeg0 : ptsToUninit (ab 0) 34800 = interpStackSegs (ab 0) (segsOfMask (List.replicate 34800 0#8) 0 [(false, 34800)]) := by simp [segsOfMask, interpStackSegs, StackSeg.interp, sepConj_emp]
  refine Entails.trans (by rw [← hSeg0]; sep_cancel)
    (gStepPrefixOps_sound (ctx := ctx0) rfl hAlign hAbBound (fun _ _ => by dsimp only [ctx0]; omega)
      (b0.ops.take 76) (b0.ops.drop 76) _ (Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs)
      _ senv76 [(false, 34800)] m76 [] slots76 hPre (by simp [maskLen]) ?_
      _ (List.replicate 34800 0#8) List.length_replicate
      (.cons (by simp [GVal.Matches, gBases, ctx0]) (.cons (by simp [GVal.Matches, gBases, ctx0]) (.cons trivial .nil))) (fun _ h => nomatch h))
  intro env76 stack76 hLen76 hMLen76 hEnv76 hSl76; rw [hDr]
  have hContig := segsOfMask_contig stack76 0 m76 (by omega) (by omega); rw [Nat.zero_add, hMLen76] at hContig
  refine materializeStackSegs (ab 0) hContig (by decide) fun flat76 hFLen hMatch => ?_
  rw [Nat.sub_zero] at hFLen; rw [show ab 0 + BitVec.ofNat 64 0 = ab 0 by simp, ← hDr]
  have hRawDr : (b0.ops.drop 76).all (fun | .isaRaw id _ => gRawIds.any (Nat.beq id) | _ => true) = true :=
    List.all_eq_true.mpr fun op hm => (List.all_eq_true.mp (prefixBlock_rawIds_ok (by decide) hB0)) op (List.mem_of_mem_drop hm)
  have hEnv76P : List.Forall₂ (PAffVal.Matches ctx0 0 0) (senv76.map fun gv => PAffVal.ofPVal (pOfGVal gv)) env76 := by
    clear hPost hRawDr hContig hMatch hSl76 hPre hCov hTm hRun1 hSubA1 hSub1
    induction hEnv76 with | nil => exact .nil | cons h1 _ ih => exact .cons (PAffVal.ofPVal_matches (pOfGVal_sound h1)) ih
  refine Entails.trans (by simp [sepConj_emp]; sep_cancel : _ ⊢ (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full flat76 ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗ emp))
    (pAffStepOps_sound (ctx := ctx0) (Nat.le_refl 0) rfl hAlign hAbBound hSkBound hSkLen hCtBound hCtLen (b0.ops.drop 76) _ emp (pAffOfArgs (senv76.map fun gv => PAffVal.ofPVal (pOfGVal gv)).reverse) feEnd (gSlotsToP slots76) slotsEnd hRawDr hPost ?_
      env76 flat76 hFLen (by simpa only [pAffOfArgs_toList, List.reverse_reverse] using hEnv76P) (gSlotsToP_sound (gSlots_of_stackMatchesSegs hLen76 hFLen hMLen76 hMatch hCov hSl76)))
  intro envEnd stackEnd hLenEnd hEnvEnd hSlEnd
  refine ProofLib.Arm64.V4.wpOps_nil_erased ?_
  have hStepJ0 : ∀ b vs, wpPStep (kyberDecDivEnvCtx pl) ab (wpP (kyberDecDivEnvCtx pl) ab) b vs ⊢ wpP (kyberDecDivEnvCtx pl) ab b vs :=
    fun b vs => ProofLib.V4.wpBlockPartial_fold arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} mlkemV5KyberDec_l1 ab _ _ _ b vs
  have hChain : ∀ {plan fromBid toBid inArgs outArgs} {inSlots outSlots : PSlots},
      checkPAffSeg kyberDecBlocksTree plan fromBid toBid inArgs outArgs inSlots outSlots = true →
      (∀ (args' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
        List.Forall₂ (PAffVal.Matches ctx0 0 0) (outArgs.map PAffVal.ofPVal) args' → GSlotsMatches ctx0 stack' (pSlotsToG outSlots) →
        (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack' ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗ emp) ⊢ wpP (kyberDecDivEnvCtx pl) ab toBid args') →
      ∀ (args : List Val) (stack : List (BitVec 8)), stack.length = 34800 →
        List.Forall₂ (PAffVal.Matches ctx0 0 0) (inArgs.map PAffVal.ofPVal) args → GSlotsMatches ctx0 stack (pSlotsToG inSlots) →
        (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗ emp) ⊢ wpP (kyberDecDivEnvCtx pl) ab fromBid args := by
    intro _ _ _ _ _ _ _ hChk hC args stack hLen hArgs hSl
    rcases checkPAffSeg_spec hChk with ⟨ea, esl, hR, hSubA, hSubSl⟩
    exact pAffRunPlan_sound (ctx := ctx0) (jump := wpP (kyberDecDivEnvCtx pl) ab) hStepJ0 rfl hAlign hAbBound hSkBound hSkLen hCtBound hCtLen _ _ _ _ _ _ _ emp hR
      (fun a' s' hl ha hs => hC a' s' hl (pAffListSub_sound hSubA ha) (pSlotsSub_sound hSubSl hs)) args stack hLen hArgs hSl
  have hEnd88 : ∀ (args88 : List Val) (stack88 : List (BitVec 8)), stack88.length = 34800 →
      List.Forall₂ (PAffVal.Matches ctx0 0 0) (pB88Args.map PAffVal.ofPVal) args88 → GSlotsMatches ctx0 stack88 (pSlotsToG pB80Slots) →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack88 ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗ emp) ⊢ wpP (kyberDecDivEnvCtx pl) ab 88 args88 := by
    intro args88 stack88 hLen88 hArgs88 hSl88
    rcases hArgs88 with _ | ⟨ha0, _ | ⟨ha1, _ | ⟨ha2, _ | _⟩⟩⟩
    have ha0' := ha0.2; have ha1' := ha1.2; have ha2' := ha2.2
    dsimp only [PAffVal.ofPVal, PAff.const, PAff.eval, gBases, ctx0] at ha0' ha1' ha2'
    subst ha0'; subst ha1'; subst ha2'
    have hm2192 := (hSl88 (2192, .w64, .ptr 1 0) List.mem_cons_self).2
    have hm264 := (hSl88 (264, .w64, .ptr 0 30840) (List.mem_cons_of_mem _ List.mem_cons_self)).2
    exact Entails.trans (by simp [sepConj_emp]; exact Entails.refl _)
      (hCont stack88 hLen88 (by simpa [GVal.Matches, gBases, ctx0] using hm2192) (by simpa [GVal.Matches, gBases, ctx0] using hm264))
  have hFrom12 := hChain gB12To33_ok <| hChain gB33To45_ok <| hChain gB45To88_ok hEnd88
  have hRun0 := pAffRunPlan_sound (ctx := ctx0) (jump := wpP (kyberDecDivEnvCtx pl) ab) hStepJ0 rfl hAlign hAbBound hSkBound hSkLen hCtBound hCtLen pAffPlanB1To12 b1 12 a1 mid1Args slotsEnd mid1Slots emp hRun1
    (fun a12 s12 hl ha hs => hFrom12 a12 s12 hl (pAffListSub_sound hSubA1 ha) (pSlotsSub_sound hSub1 hs))
  exact pAffStepTerm_sound (ctx := ctx0) hEnvEnd hTm
    (fun _ _ _ hEq a' hm' => by cases hEq; exact hRun0 a' stackEnd hLenEnd hm' hSlEnd)
    (fun _ _ _ _ _ hEq => nomatch hEq) (fun _ _ _ _ _ hEq => nomatch hEq)

/-! ## Section 4e: Reflective Rejection-Sampling Loop Prover (`b128..b165 → b166` & `b187..b224 → b225`) -/

private theorem wpOps_flat_load {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {w : MemW} {addrVar : Nat} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {stack : List (BitVec 8)} {off : Nat} {F : SepProp}
    (hLen : stack.length = 34800) (_hBound : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hFit : off + w.bytes ≤ 34800)
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = ab 0 + BitVec.ofNat 64 off)
    (hCont : (ptsTo (ab 0) .full stack ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} ab (fun _ _ => False) rest
        (Val.decodeLE w ((stack.drop off).take w.bytes) :: env) k) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} ab (fun _ _ => False)
        (.load w addrVar :: rest) env k := by
  have hSp := ptsTo_split_slice (base := ab 0) (dq := .full) (bs := stack) (off := off) (len := w.bytes) (by omega) (by omega)
  refine Entails.trans (by rw [hSp]; exact Entails.of_eq (by sep_ac_rfl) :
      (ptsTo (ab 0) .full stack ∗ F) ⊢
        (ptsTo (ab 0 + BitVec.ofNat 64 off) .full ((stack.drop off).take w.bytes) ∗
         (ptsTo (ab 0) .full (stack.take off) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (off + w.bytes)) .full (stack.drop (off + w.bytes)) ∗ F)))
    (ProofLib.Arm64.V4.wpOps_cons_load_erased hAddr (by simp; omega) (Entails.trans (Entails.of_eq (by rw [hSp]; sep_ac_rfl)) hCont))

private theorem wpOps_flat_store {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {w : MemW} {addrVar valVar : Nat} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {stack : List (BitVec 8)} {off : Nat} {F : SepProp}
    (hLen : stack.length = 34800) (_hBound : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hFit : off + w.bytes ≤ 34800)
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = ab 0 + BitVec.ofNat 64 off)
    (hCont : ∀ stack1 : List (BitVec 8),
      stack1.length = 34800 →
      (stack1.drop off).take w.bytes = Val.encodeLE w (ProofLib.V4.envGet env valVar) →
      (∀ i < 34800, ¬ (off ≤ i ∧ i < off + w.bytes) → stack1[i]? = stack[i]?) →
      (ptsTo (ab 0) .full stack1 ∗ F) ⊢
        wpOps arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} ab (fun _ _ => False) rest env k) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} ab (fun _ _ => False)
        (.store w addrVar valVar :: rest) env k := by
  have hSp := ptsTo_split_slice (base := ab 0) (dq := .full) (bs := stack) (off := off) (len := w.bytes) (by omega) (by omega)
  refine Entails.trans (by rw [hSp]; exact Entails.of_eq (by sep_ac_rfl) :
      (ptsTo (ab 0) .full stack ∗ F) ⊢
        (ptsTo (ab 0 + BitVec.ofNat 64 off) .full ((stack.drop off).take w.bytes) ∗
         (ptsTo (ab 0) .full (stack.take off) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (off + w.bytes)) .full (stack.drop (off + w.bytes)) ∗ F)))
    (ProofLib.Arm64.V4.wpOps_cons_store_full_erased hAddr (by simp; omega) ?_)
  set enc := Val.encodeLE w (ProofLib.V4.envGet env valVar)
  have hEncLen : enc.length = w.bytes := Val.encodeLE_length w _
  have hM := ptsTo_merge_slice (base := ab 0) (dq := .full) (bs := stack) (patch := enc)
    (off := off) (len := w.bytes) (by omega) (by omega) hEncLen
  refine Entails.trans (Entails.of_eq (by rw [← hM]; sep_ac_rfl))
    (hCont (ProofLib.Core.V5.updateBytes stack off enc)
      (by rw [updateBytes_length (by omega), hLen])
      (by simpa [hEncLen] using updateBytes_slice_eq (bs := stack) (patch := enc) (off := off) (by omega))
      (fun i _ hOut => updateBytes_getElem?_outside (by omega) (by omega)))

private theorem exists_packHalfwordsLE : ∀ (n : Nat) (bs : List (BitVec 8)),
    bs.length = 2 * n →
    ∃ hws : List (BitVec 16), hws.length = n ∧
      bs = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws
  | 0, [], _ => ⟨[], rfl, rfl⟩
  | n + 1, b0 :: b1 :: rest, h => by
      have ⟨hws, hL, hE⟩ := exists_packHalfwordsLE n rest (by simp at h; omega)
      refine ⟨(b1 ++ b0) :: hws, by simp [hL], ?_⟩
      simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE_cons,
        List.cons_append, List.nil_append, ← hE]
      congr 1; · bv_solve
      congr 1; · bv_solve

private inductive RLVal where
  | pass (i : Nat)
  | j
  | jPlus1
  | jShl3
  | jMul544
  | laneBufPtr
  | chunkBufPtr
  | chunkBufPlus24
  | laneBufPlusStride
  | polyBase0
  | polyBase
  | stride544
  | cntBase
  | cntPtr
  | cnt
  | acc
  | cntPlusAcc
  | rem
  | remSub1
  | remEq0
  | cntGe256
  | jSub4
  | jEq4
  | const (w : ProofLib.V4.W) (v : BitVec w.bits)
  | junk
  deriving DecidableEq, Inhabited

private def RLVal.denote (ab0 : BitVec 64) (laneBufOff chunkBufOff j cnt acc rem laneStride : Nat)
    (passVals : List Val) : RLVal → Val
  | .pass i => passVals.getD i (.int .w64 0#64)
  | .j => .int .w64 (BitVec.ofNat 64 j)
  | .jPlus1 => .int .w64 (BitVec.ofNat 64 (j + 1))
  | .jShl3 => .int .w64 (BitVec.ofNat 64 (8 * j))
  | .jMul544 => .int .w64 (BitVec.ofNat 64 (544 * j))
  | .laneBufPtr => .int .w64 (ab0 + BitVec.ofNat 64 (laneBufOff + 11))
  | .chunkBufPtr => .int .w64 (ab0 + BitVec.ofNat 64 (chunkBufOff + 11))
  | .chunkBufPlus24 => .int .w64 (ab0 + BitVec.ofNat 64 (chunkBufOff + 24 + 11))
  | .laneBufPlusStride => .int .w64 (ab0 + BitVec.ofNat 64 (laneBufOff + laneStride + 11))
  | .polyBase0 => .int .w64 (ab0 + BitVec.ofNat 64 4288)
  | .polyBase => .int .w64 (ab0 + BitVec.ofNat 64 (4288 + 544 * j))
  | .stride544 => .int .w64 544#64
  | .cntBase => .int .w64 (ab0 + BitVec.ofNat 64 26448)
  | .cntPtr => .int .w64 (ab0 + BitVec.ofNat 64 (26448 + 8 * j))
  | .cnt => .int .w64 (BitVec.ofNat 64 cnt)
  | .acc => .int .w64 (BitVec.ofNat 64 acc)
  | .cntPlusAcc => .int .w64 (BitVec.ofNat 64 (cnt + acc))
  | .rem => .int .w64 (BitVec.ofNat 64 rem)
  | .remSub1 => .int .w64 (BitVec.ofNat 64 (rem - 1))
  | .remEq0 => .bool (decide (rem - 1 = 0))
  | .cntGe256 => .bool (decide (256 ≤ cnt))
  | .jSub4 => .int .w64 (BitVec.ofNat 64 (j + 1) - 4#64)
  | .jEq4 => .bool (decide (j + 1 = 4))
  | .const w v => .int w v
  | .junk => .int .w64 0#64

private def RLVal.Matches (ab0 : BitVec 64) (laneBufOff chunkBufOff j cnt acc rem laneStride : Nat)
    (passVals : List Val) (rv : RLVal) (v : Val) : Prop :=
  match rv with
  | .junk => True
  | _ => v = rv.denote ab0 laneBufOff chunkBufOff j cnt acc rem laneStride passVals

private def rlEnvGet (env : List RLVal) (i : Nat) : RLVal := env.getD i .junk

private theorem rlEnvGet_matches {ab0 : BitVec 64} {laneBufOff chunkBufOff j cnt acc rem laneStride : Nat}
    {passVals : List Val} {senv : List RLVal} {env : List Val}
    (h : List.Forall₂ (RLVal.Matches ab0 laneBufOff chunkBufOff j cnt acc rem laneStride passVals) senv env) (i : Nat) :
    (rlEnvGet senv i).Matches ab0 laneBufOff chunkBufOff j cnt acc rem laneStride passVals (ProofLib.V4.envGet env i) := by
  induction h generalizing i with
  | nil => simp [rlEnvGet, RLVal.Matches]
  | cons h1 _ ih =>
      cases i with
      | zero => exact h1
      | succ i' => exact ih i'

private theorem rlEnvGetList_matches {ab0 : BitVec 64} {laneBufOff chunkBufOff j cnt acc rem laneStride : Nat}
    {passVals : List Val} {senv : List RLVal} {env : List Val}
    (h : List.Forall₂ (RLVal.Matches ab0 laneBufOff chunkBufOff j cnt acc rem laneStride passVals) senv env) (idxs : List Nat) :
    List.Forall₂ (RLVal.Matches ab0 laneBufOff chunkBufOff j cnt acc rem laneStride passVals)
      (idxs.map (rlEnvGet senv)) (ProofLib.V4.envGetList env idxs) := by
  induction idxs with
  | nil => exact List.Forall₂.nil
  | cons i tl ih => exact List.Forall₂.cons (rlEnvGet_matches h i) ih

private def simRLPure (nChunks laneStride : Nat) (op : ProofLib.V4.CorePureOp) (args : List RLVal) : RLVal :=
  match op, args with
  | .const w v, [] => .const w v
  | .bin .mul .w64, [.j, .stride544] => .jMul544
  | .bin .mul .w64, [.stride544, .j] => .jMul544
  | .bin .add .w64, [.polyBase0, .jMul544] => .polyBase
  | .bin .add .w64, [.jMul544, .polyBase0] => .polyBase
  | .bin .shl .w64, [.j, .const .w64 3#64] => .jShl3
  | .bin .add .w64, [.cntBase, .jShl3] => .cntPtr
  | .bin .add .w64, [.jShl3, .cntBase] => .cntPtr
  | .bin .or .w64, [.const .w64 0#64, .laneBufPtr] => .chunkBufPtr
  | .bin .or .w64, [.laneBufPtr, .const .w64 0#64] => .chunkBufPtr
  | .bin .or .w64, [.const .w64 0#64, .j] => .j
  | .bin .or .w64, [.j, .const .w64 0#64] => .j
  | .bin .add .w64, [.j, .const .w64 1#64] => .jPlus1
  | .bin .add .w64, [.const .w64 1#64, .j] => .jPlus1
  | .zext .w32 .w64, [.const .w32 v] =>
      if v.toNat == nChunks then .rem else .junk
  | .cmp .uge .w64, [.cnt, .const .w64 256#64] => .cntGe256
  | .bin .add .w64, [.acc, .cnt] => .cntPlusAcc
  | .bin .add .w64, [.cnt, .acc] => .cntPlusAcc
  | .bin .sub .w64, [.rem, .const .w64 1#64] => .remSub1
  | .cmp .eq .w64, [.remSub1, .const .w64 0#64] => .remEq0
  | .cmp .eq .w64, [.const .w64 0#64, .remSub1] => .remEq0
  | .bin .add .w64, [.chunkBufPtr, .const .w64 24#64] => .chunkBufPlus24
  | .bin .add .w64, [.const .w64 24#64, .chunkBufPtr] => .chunkBufPlus24
  | .bin .add .w64, [.laneBufPtr, .const .w64 d] =>
      if d.toNat == laneStride then .laneBufPlusStride else .junk
  | .bin .add .w64, [.const .w64 d, .laneBufPtr] =>
      if d.toNat == laneStride then .laneBufPlusStride else .junk
  | .bin .sub .w64, [.jPlus1, .const .w64 4#64] => .jSub4
  | .cmp .eq .w64, [.jSub4, .const .w64 0#64] => .jEq4
  | .cmp .eq .w64, [.const .w64 0#64, .jSub4] => .jEq4
  | _, _ => .junk

private theorem simRLPure_sound (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    {nChunks laneStride laneBufOff chunkBufOff j cnt acc rem : Nat} {passVals : List Val}
    (hj : j < 4) (hCnt : cnt ≤ 272) (hRemPos : 1 ≤ rem) (hRemLe : rem ≤ nChunks)
    (hnChunks : nChunks ≤ 256) (_hStride : laneStride ≤ 1024)
    (_hBufEq : chunkBufOff = laneBufOff ∨ True) (op : ProofLib.V4.CorePureOp) (sargs : List RLVal) (args : List Val)
    (_hLaneEq : (∀ x ∈ sargs, x = .laneBufPtr → chunkBufOff = laneBufOff) ∨ True)
    (hUseInit : (op = .bin .or .w64 → chunkBufOff = laneBufOff) ∧ (op = .zext .w32 .w64 → rem = nChunks))
    (hm : List.Forall₂ (RLVal.Matches (ab 0) laneBufOff chunkBufOff j cnt acc rem laneStride passVals) sargs args) :
    (simRLPure nChunks laneStride op sargs).Matches (ab 0) laneBufOff chunkBufOff j cnt acc rem laneStride passVals
      (ProofLib.V4.evalCorePureOp envCtx.symAddr ab 0#64 op args) := by
  unfold simRLPure; split
  · cases hm; rfl
  all_goals try trivial
  all_goals first
    | (rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; dsimp [RLVal.Matches, RLVal.denote] at h1 h2; subst h1; subst h2)
    | (rcases hm with _ | ⟨h1, _ | _⟩; dsimp [RLVal.Matches, RLVal.denote] at h1; subst h1)
  all_goals try (split; swap; · trivial)
  all_goals (
    dsimp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.evalCmpPred,
      ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ProofLib.V4.W.bits, RLVal.Matches, RLVal.denote]
    simp only [eq_self, ↓reduceDIte]
    first
      | done
      | (apply congrArg (Val.int .w64); first
        | (rw [BitVec.add_assoc, ← BitVec.ofNat_add])
        | (rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add])
        | (rw [← BitVec.ofNat_add]; done)
        | (rw [BitVec.add_comm, ← BitVec.ofNat_add])
        | (rw [hUseInit.1 rfl]; simp)
        | (simp only [BitVec.zero_or, BitVec.or_zero])
        | (apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega)
        | (apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]; done)
        | (rename_i v hv; have hvn := beq_iff_eq.mp hv; have hrem := hUseInit.2 rfl; apply BitVec.eq_of_toNat_eq; simp [hvn, hrem])
        | (rename_i hd; have hdn := beq_iff_eq.mp hd; apply BitVec.eq_of_toNat_eq; simp [hdn]; omega))
      | (apply congrArg Val.bool; first
        | (rw [Bool.eq_iff_iff]; simp [BitVec.ule_iff_le, BitVec.le_def]; omega)
        | (rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, beq_iff_eq]; constructor
           · intro heq; have h2 := congrArg BitVec.toNat heq; simp at h2; omega
           · intro h0; simp [h0])))

private def simRLOps (nChunks laneStride : Nat) : List ProofLib.V4.Op → List RLVal → Bool → Option (List RLVal × Bool)
  | [], env, didStore => some (env, didStore)
  | .pure pOp idxs :: rest, env, didStore =>
      simRLOps nChunks laneStride rest (simRLPure nChunks laneStride pOp (idxs.map (rlEnvGet env)) :: env) didStore
  | .load .w64 aIdx :: rest, env, false => match rlEnvGet env aIdx with
      | .cntPtr => simRLOps nChunks laneStride rest (.cnt :: env) false | _ => none
  | .store .w64 aIdx vIdx :: rest, env, false => match rlEnvGet env aIdx, rlEnvGet env vIdx with
      | .cntPtr, .cnt => simRLOps nChunks laneStride rest env true | _, _ => none
  | _ :: _, _, _ => none

private theorem simRLOps_sound {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {nChunks laneStride laneBufOff chunkBufOff j cnt acc rem : Nat} {passVals : List Val}
    (hBound : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hj : j < 4) (hCnt : cnt ≤ 272) (hRemPos : 1 ≤ rem) (hRemLe : rem ≤ nChunks)
    (hnChunks : nChunks ≤ 256) (hStride : laneStride ≤ 1024)
    (ops : List ProofLib.V4.Op)
    (hInit : ∀ op ∈ ops, match op with | .pure (.bin .or .w64) _ => chunkBufOff = laneBufOff | .pure (.zext .w32 .w64) _ => rem = nChunks | _ => True)
    (senv senv' : List RLVal) (st0 st1 : Bool) (hSim : simRLOps nChunks laneStride ops senv st0 = some (senv', st1))
    (k : List Val → SepProp) (F : SepProp) :
    ∀ (env : List Val) (stack : List (BitVec 8)), stack.length = 34800 →
      (st0 = false → ∀ op ∈ ops, match op with
        | .load _ _ => Val.decodeLE .w64 ((stack.drop (26448 + 8 * j)).take 8) = .int .w64 (BitVec.ofNat 64 cnt) | _ => True) →
      List.Forall₂ (RLVal.Matches (ab 0) laneBufOff chunkBufOff j cnt acc rem laneStride passVals) senv env →
      (∀ (env' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 → (st1 = st0 → stack' = stack) →
        (st0 = false → st1 = true → (stack'.drop (26448 + 8 * j)).take 8 = leBytes64 (BitVec.ofNat 64 cnt) ∧
          (∀ i < 34800, ¬ (26448 + 8 * j ≤ i ∧ i < 26448 + 8 * j + 8) → stack'[i]? = stack[i]?)) →
        List.Forall₂ (RLVal.Matches (ab 0) laneBufOff chunkBufOff j cnt acc rem laneStride passVals) senv' env' →
        (ptsTo (ab 0) .full stack' ∗ F) ⊢ k env') →
      (ptsTo (ab 0) .full stack ∗ F) ⊢ wpOps arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} ab (fun _ _ => False) ops env k := by
  have hKeepTrue : ∀ ops' e1 e2 b, simRLOps nChunks laneStride ops' e1 true = some (e2, b) → b = true := by
    intro ops'; induction ops' with
    | nil => intro _ _ _ h; cases h; rfl
    | cons op' _ iht => intro e1 e2 b h; cases op' with | pure _ _ => exact iht _ _ _ h | _ => simp [simRLOps] at h
  induction ops generalizing senv st0 with
  | nil => intro env stack hLen _ hEnv hCont; cases hSim
           exact ProofLib.Arm64.V4.wpOps_nil_erased (hCont env stack hLen (fun _ => rfl) (fun h0 h1 => by rw [h0] at h1; cases h1) hEnv)
  | cons op rest ih =>
      intro env stack hLen hLoad hEnv hCont
      have hInitR : ∀ op' ∈ rest, match op' with | .pure (.bin .or .w64) _ => chunkBufOff = laneBufOff | .pure (.zext .w32 .w64) _ => rem = nChunks | _ => True :=
        fun op' ho => hInit op' (List.mem_cons_of_mem _ ho)
      cases op with
      | pure pOp idxs =>
          have hOpI := hInit (.pure pOp idxs) List.mem_cons_self
          have hRes := simRLPure_sound (kyberDecDivEnvCtx pl) ab hj hCnt hRemPos hRemLe hnChunks hStride (Or.inr trivial) pOp _ _ (Or.inr trivial)
            ⟨fun h => by subst h; exact hOpI, fun h => by subst h; exact hOpI⟩ (rlEnvGetList_matches hEnv idxs)
          exact ProofLib.Arm64.V4.wpOps_cons_pure_erased
            (ih hInitR _ st0 hSim _ stack hLen (fun h0 op' ho => hLoad h0 op' (List.mem_cons_of_mem _ ho)) (.cons hRes hEnv) hCont)
      | load w aIdx =>
          cases w <;> try (simp [simRLOps] at hSim)
          cases st0 with | true => simp [simRLOps] at hSim | false =>
          dsimp only [simRLOps] at hSim; cases hA : rlEnvGet senv aIdx <;> simp only [hA] at hSim <;> try cases hSim
          have hAM := rlEnvGet_matches hEnv aIdx; rw [hA] at hAM; dsimp only [RLVal.Matches, RLVal.denote] at hAM
          refine wpOps_flat_load (off := 26448 + 8 * j) hLen hBound (by dsimp only [MemW.bytes]; omega) (by rw [hAM]) ?_
          rw [hLoad rfl (.load .w64 aIdx) List.mem_cons_self]
          exact ih hInitR _ false hSim _ stack hLen (fun h0 op' ho => hLoad h0 op' (List.mem_cons_of_mem _ ho)) (.cons rfl hEnv) hCont
      | store w aIdx vIdx =>
          cases w <;> try (simp [simRLOps] at hSim)
          cases st0 with | true => simp [simRLOps] at hSim | false =>
          dsimp only [simRLOps] at hSim
          cases hA : rlEnvGet senv aIdx <;> simp only [hA] at hSim <;> try cases hSim
          cases hV : rlEnvGet senv vIdx <;> simp only [hV] at hSim <;> try cases hSim
          have hAM := rlEnvGet_matches hEnv aIdx; rw [hA] at hAM; have hVM := rlEnvGet_matches hEnv vIdx; rw [hV] at hVM
          dsimp only [RLVal.Matches, RLVal.denote] at hAM hVM
          have hSt1T := hKeepTrue rest senv senv' st1 hSim
          refine wpOps_flat_store (off := 26448 + 8 * j) hLen hBound (by dsimp only [MemW.bytes]; omega) (by rw [hAM]) fun stack1 hLen1 hMid1 hKeep1 => ?_
          rw [hVM] at hMid1; change (stack1.drop (26448 + 8 * j)).take 8 = leBytes64 (BitVec.ofNat 64 cnt) at hMid1
          exact ih hInitR _ true hSim env stack1 hLen1 (fun h => by cases h) hEnv fun env' stack' hLen' hEq1 _ hEnv' => by
            have hS := hEq1 hSt1T; subst stack'; exact hCont env' stack1 hLen' (fun h => by rw [hSt1T] at h; cases h) (fun _ _ => ⟨hMid1, hKeep1⟩) hEnv'
      | _ => simp [simRLOps] at hSim

private def stepRLBlk (fn : V4Fn) (nChunks laneStride : Nat) (bid : BlockId) (p : List RLVal) :
    Option (ProofLib.V4.Term × List RLVal × Bool) :=
  match fn.blocks[bid]? with | none => none | some blk => (simRLOps nChunks laneStride blk.ops p.reverse false).map fun (e, s) => (blk.term, e, s)

private def stepRLBlkBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (nChunks laneStride : Nat) (bid : BlockId) (p : List RLVal) :
    Option (ProofLib.V4.Term × List RLVal × Bool) :=
  match bt.get? bid with | none => none | some blk => (simRLOps nChunks laneStride blk.ops p.reverse false).map fun (e, s) => (blk.term, e, s)

private theorem stepRLBlkBt_eq (fn : V4Fn) (nChunks laneStride : Nat) (bid : BlockId) (p : List RLVal) :
    stepRLBlkBt (MlKemV5SymEngine.idxTreeOfList fn.blocks) nChunks laneStride bid p = stepRLBlk fn nChunks laneStride bid p := by
  simp only [stepRLBlkBt, stepRLBlk, MlKemV5SymEngine.get?_idxTreeOfList]

private def rlHasNoInitOps (ops : List ProofLib.V4.Op) : Bool :=
  ops.all fun | .pure (.bin .or .w64) _ | .pure (.zext .w32 .w64) _ => false | _ => true

private def rlHasNoLoadOps (ops : List ProofLib.V4.Op) : Bool := ops.all fun | .load _ _ => false | _ => true

private def rlValToRVal (idx : Nat) : RLVal → MlKemV5RejKeccak.RVal
  | .chunkBufPtr => .ldAddr 11 | .polyBase => .slotPtr | .cnt => .sampled | _ => .pass idx

private structure RejLoopCfg where
  entryBid : BlockId
  hdrBid : BlockId
  ladderBid : BlockId
  addBid : BlockId
  stepBid : BlockId
  outerBid : BlockId
  exitBid : BlockId
  nChunks : Nat
  laneStride : Nat
  bufBaseOff : Nat
  entryP : List RLVal
  hdrP : List RLVal
  outerP : List RLVal
  exitP : List RLVal

private def rejDfs (fn : V4Fn) (exitBid : BlockId) : Nat → List BlockId → List BlockId × List BlockId → List BlockId × List BlockId
  | 0, _, st | _, [], st => st
  | fuel + 1, b :: bs, (vis, acc) =>
      if b == exitBid || vis.contains b then rejDfs fn exitBid fuel bs (vis, acc)
      else let succs := match fn.blocks[b]? with
            | some blk => match blk.term with | .br t _ => [t] | .condBr _ t _ f _ => [t, f] | _ => []
            | none => []
           let (vis1, acc1) := rejDfs fn exitBid fuel succs (b :: vis, acc)
           rejDfs fn exitBid fuel bs (vis1, b :: acc1)

private def rejTopoBids (fn : V4Fn) (base exitBid : BlockId) : List BlockId := (rejDfs fn exitBid 64 [base] ([], [])).2

private def rejDfsBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (exitBid : BlockId) : Nat → List BlockId → List BlockId × List BlockId → List BlockId × List BlockId
  | 0, _, st | _, [], st => st
  | fuel + 1, b :: bs, (vis, acc) =>
      if b == exitBid || vis.contains b then rejDfsBt bt exitBid fuel bs (vis, acc)
      else let succs := match bt.get? b with
            | some blk => match blk.term with | .br t _ => [t] | .condBr _ t _ f _ => [t, f] | _ => []
            | none => []
           let (vis1, acc1) := rejDfsBt bt exitBid fuel succs (b :: vis, acc)
           rejDfsBt bt exitBid fuel bs (vis1, b :: acc1)

private theorem rejDfsBt_eq (fn : V4Fn) (exitBid : BlockId) :
    ∀ fuel bs st, rejDfsBt (MlKemV5SymEngine.idxTreeOfList fn.blocks) exitBid fuel bs st = rejDfs fn exitBid fuel bs st
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | fuel + 1, b :: bs, (vis, acc) => by
      dsimp only [rejDfsBt, rejDfs]
      split
      · exact rejDfsBt_eq fn exitBid fuel bs (vis, acc)
      · simp only [MlKemV5SymEngine.get?_idxTreeOfList, rejDfsBt_eq]

private def rejTopoBidsBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (base exitBid : BlockId) : List BlockId :=
  (rejDfsBt bt exitBid 64 [base] ([], [])).2

private theorem rejTopoBidsBt_eq (fn : V4Fn) (base exitBid : BlockId) :
    rejTopoBidsBt (MlKemV5SymEngine.idxTreeOfList fn.blocks) base exitBid = rejTopoBids fn base exitBid := by
  simp only [rejTopoBidsBt, rejTopoBids, rejDfsBt_eq]

private def checkRejLadderBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (base exitBid : BlockId)
    (initEnv exitEnv : List MlKemV5RejKeccak.RVal) (topoBids : List BlockId) : Bool :=
  if !exitEnv.all MlKemV5RejKeccak.RVal.isLive then false
  else
    match MlKemV5RejKeccak.buildRejRankTrie topoBids 0 .empty with
    | none => false
    | some rank =>
      MlKemV5RejKeccak.forceTrie rank fun rank' =>
        match rank'.get? base with
        | none => false
        | some _ =>
          let init : MlKemV5RejKeccak.RejNode := { bid := base, envIn := initEnv, stage := 0, pend := none, accIsZero := true }
          MlKemV5RejKeccak.checkRejTopoFast bt exitBid exitEnv rank' 0 (MlKemV5SymEngine.NatTrie.empty.set base (some init)) topoBids

private theorem checkRejLadderBt_eq (fn : V4Fn) (base exitBid : BlockId)
    (initEnv exitEnv : List MlKemV5RejKeccak.RVal) (topoBids : List BlockId) :
    checkRejLadderBt (MlKemV5SymEngine.idxTreeOfList fn.blocks) base exitBid initEnv exitEnv topoBids =
      MlKemV5RejKeccak.checkRejLadderWith fn base exitBid initEnv exitEnv topoBids := by
  unfold checkRejLadderBt MlKemV5RejKeccak.checkRejLadderWith
  split
  · rfl
  · cases MlKemV5RejKeccak.buildRejRankTrie topoBids 0 .empty with
    | none => rfl
    | some rank => simp only [forceTrie_eq]; rfl

private def forceRLVal {β : Type} (v : RLVal) (k : RLVal → β) : β :=
  match v with
  | .const w x => k (.const w x)
  | .pass i => forceNat i fun i' => k (.pass i')
  | v => k v

private theorem forceRLVal_eq {β : Type} (v : RLVal) (k : RLVal → β) : forceRLVal v k = k v := by
  cases v <;> simp only [forceRLVal, forceNat_eq]

private def forceRLList {β : Type} : List RLVal → (List RLVal → β) → β
  | [], k => k []
  | v :: vs, k => forceRLVal v fun v' => forceRLList vs fun vs' => k (v' :: vs')

private theorem forceRLList_eq {β : Type} : ∀ (l : List RLVal) (k : List RLVal → β), forceRLList l k = k l
  | [], _ => rfl
  | v :: vs, k => by simp only [forceRLList, forceRLVal_eq, forceRLList_eq]

private theorem jump_rejLadderWith_flat_of_check {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop} {jump : BlockId → List Val → SepProp}
    (hStep : ∀ b vs, wpBlockStep arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit jump b vs ⊢ jump b vs)
    {base exitBid : BlockId} {initEnv exitEnv : List MlKemV5RejKeccak.RVal} {topoBids : List BlockId}
    (hLadder : MlKemV5RejKeccak.checkRejLadderWith fn base exitBid initEnv exitEnv topoBids = true)
    {passVals : List Val} {sampled : Nat} (hSamp : sampled < 256)
    {stkBase : BitVec 64} {slotOff rateOff stkLen : Nat} {stkBs : List (BitVec 8)} {hws : List (BitVec 16)} {F : SepProp}
    (hSlotOff : slotOff + 544 ≤ stkLen) (hRateOff : rateOff + 24 ≤ stkLen)
    (hDisj : slotOff + 544 ≤ rateOff ∨ rateOff + 24 ≤ slotOff) (hStkLen : stkBs.length = stkLen) (hStkLen64 : stkLen ≤ 2 ^ 64)
    (hHwsLen : hws.length = 272) (hSlot : (stkBs.drop slotOff).take 544 = packHalfwordsLE hws)
    (hCont : ∀ stkBsFinal : List (BitVec 8), stkBsFinal.length = stkLen →
      (stkBsFinal.drop slotOff).take 544 = packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 ((stkBs.drop rateOff).take 24))) →
      (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → stkBsFinal[i]? = stkBs[i]?) →
      (ptsTo stkBase .full stkBsFinal ∗ F) ⊢ jump exitBid (exitEnv.map (MlKemV5RejKeccak.RVal.denote passVals sampled
        (stkBase + BitVec.ofNat 64 slotOff) (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24)
        (parseRej12Chunk24 ((stkBs.drop rateOff).take 24)).length))) :
    (ptsTo stkBase .full stkBs ∗ F) ⊢ jump base (initEnv.map (MlKemV5RejKeccak.RVal.denote passVals sampled
      (stkBase + BitVec.ofNat 64 slotOff) (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24) 0)) := by
  let Stop : ProofLib.Core.V5.StepOutcome → ProofLib.Core.V5.BufMem → Prop := fun out m' =>
    ∃ s', out = .jump exitBid (exitEnv.map (MlKemV5RejKeccak.RVal.denote passVals sampled
        (stkBase + BitVec.ofNat 64 slotOff) (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24)
        (parseRej12Chunk24 ((stkBs.drop rateOff).take 24)).length)) [] ∧
      m' = [.init stkBase .full s'] ∧ s'.length = stkLen ∧
      (s'.drop slotOff).take 544 = packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 ((stkBs.drop rateOff).take 24))) ∧
      (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → s'[i]? = stkBs[i]?)
  have hReach : BufReaches (promoteFn fn ProofLib.Core.V5.Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop base _ [] [.init stkBase .full stkBs] arm64BufRawSem :=
    MlKemV5RejKeccak.bufReaches_rejLadderWith_flat_of_check hLadder hSamp hSlotOff hRateOff hDisj hStkLen hStkLen64 hHwsLen hSlot (stkIdx := 0) rfl
      fun s' hl hs hk => .done _ _ _ _ ⟨s', rfl, rfl, hl, hs, hk⟩
  rw [← MlKemV5SymEngine.interpBufMem_singleton_init stkBase .full stkBs]
  exact MlKemV5RejKeccak.jump_of_bufReaches hStep hReach
    (fun _ _ _ m' ⟨s', hOut, hm', hl, hs, hk⟩ => by cases hOut; subst hm'; rw [MlKemV5SymEngine.interpBufMem_singleton_init]; exact hCont s' hl hs hk)
    (fun _ _ _ ⟨_, hOut, _⟩ => by cases hOut)

private def rlIsEntryOk : RLVal → Bool
  | .junk | .jPlus1 | .jShl3 | .jMul544 | .polyBase | .cntPtr | .laneBufPlusStride | .chunkBufPtr | .chunkBufPlus24
  | .cnt | .acc | .cntPlusAcc | .rem | .remSub1 | .remEq0 | .cntGe256 | .jSub4 | .jEq4 => false | _ => true

private def rlIsHdrOk : RLVal → Bool
  | .junk | .acc | .cntPlusAcc | .chunkBufPlus24 | .remSub1 | .laneBufPlusStride | .cntGe256 | .remEq0 => false | _ => true

private def rlIsOuterOk : RLVal → Bool
  | .junk | .chunkBufPtr | .chunkBufPlus24 | .acc | .cntPlusAcc | .rem | .remSub1 | .laneBufPlusStride => false | _ => true

private def rlIsExitOk : RLVal → Bool
  | .polyBase0 | .cntBase | .stride544 | .const _ _ | .pass _ => true | _ => false

private def checkRejLoopCfg (fn : V4Fn) (cfg : RejLoopCfg) : Bool :=
  let noInit (bid : BlockId) := match fn.blocks[bid]? with | some b => rlHasNoInitOps b.ops | none => false
  let noLoad (bid : BlockId) := match fn.blocks[bid]? with | some b => rlHasNoLoadOps b.ops | none => false
  let ok1 := match stepRLBlk fn cfg.nChunks cfg.laneStride cfg.entryBid cfg.entryP with
    | some (.br t idxs, e, false) => t == cfg.hdrBid && idxs.map (rlEnvGet e) == cfg.hdrP | _ => false
  let ok2 := noInit cfg.hdrBid && noLoad cfg.hdrBid &&
    match stepRLBlk fn cfg.nChunks cfg.laneStride cfg.hdrBid cfg.hdrP with
    | some (.condBr c t ta f fa, e, st) =>
        st == false && rlEnvGet e c == .cntGe256 && t == cfg.stepBid && f == cfg.ladderBid &&
        ta.map (rlEnvGet e) == cfg.hdrP && fa.map (rlEnvGet e) == cfg.hdrP | _ => false
  let ok3 := noInit cfg.addBid && noLoad cfg.addBid &&
    match stepRLBlk fn cfg.nChunks cfg.laneStride cfg.addBid (cfg.hdrP ++ [.acc]) with
    | some (.br t idxs, e, false) => t == cfg.stepBid && idxs.map (rlEnvGet e) == cfg.hdrP.map (fun | .cnt => .cntPlusAcc | x => x) | _ => false
  let ok4 := noInit cfg.stepBid && noLoad cfg.stepBid &&
    match stepRLBlk fn cfg.nChunks cfg.laneStride cfg.stepBid cfg.hdrP with
    | some (.condBr c t ta f fa, e, st) =>
        st == false && rlEnvGet e c == .remEq0 && t == cfg.outerBid && f == cfg.hdrBid &&
        ta.map (rlEnvGet e) == cfg.outerP && fa.map (rlEnvGet e) == cfg.hdrP.map (fun | .chunkBufPtr => .chunkBufPlus24 | .rem => .remSub1 | x => x)
    | _ => false
  let ok5 := noInit cfg.outerBid && noLoad cfg.outerBid &&
    match stepRLBlk fn cfg.nChunks cfg.laneStride cfg.outerBid cfg.outerP with
    | some (.condBr c t ta f fa, e, st) =>
        st == true && rlEnvGet e c == .jEq4 && t == cfg.exitBid && f == cfg.entryBid &&
        ta.map (rlEnvGet e) == cfg.exitP && fa.map (rlEnvGet e) == cfg.entryP.map (fun | .j => .jPlus1 | .laneBufPtr => .laneBufPlusStride | x => x)
    | _ => false
  let initR := cfg.hdrP.zipIdx.map fun p => rlValToRVal p.2 p.1
  ok1 && ok2 && ok3 && ok4 && ok5 &&
  MlKemV5RejKeccak.checkRejLadderWith fn cfg.ladderBid cfg.addBid initR (initR ++ [.acc 0]) (rejTopoBids fn cfg.ladderBid cfg.addBid) &&
  (cfg.entryP.all rlIsEntryOk && cfg.hdrP.all rlIsHdrOk && cfg.outerP.all rlIsOuterOk && cfg.exitP.all rlIsExitOk) &&
  (cfg.nChunks > 0) && (cfg.nChunks ≤ 256) && (cfg.laneStride == 24 * cfg.nChunks) && (cfg.laneStride ≤ 1024) &&
  (cfg.bufBaseOff + 4 * cfg.laneStride ≤ 34800) && (6464 ≤ cfg.bufBaseOff) &&
  (cfg.bufBaseOff + 4 * cfg.laneStride ≤ 26448 || 26480 ≤ cfg.bufBaseOff)

private def checkRejLoopCfgBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (cfg : RejLoopCfg) : Bool :=
  forceRLList cfg.hdrP fun hdrP =>
  forceRLList cfg.outerP fun outerP =>
  forceRLList cfg.entryP fun entryP =>
  forceRLList cfg.exitP fun exitP =>
  let noInit (bid : BlockId) := match bt.get? bid with | some b => rlHasNoInitOps b.ops | none => false
  let noLoad (bid : BlockId) := match bt.get? bid with | some b => rlHasNoLoadOps b.ops | none => false
  let ok1 := match stepRLBlkBt bt cfg.nChunks cfg.laneStride cfg.entryBid entryP with
    | some (.br t idxs, e, false) => t == cfg.hdrBid && idxs.map (rlEnvGet e) == hdrP | _ => false
  let ok2 := noInit cfg.hdrBid && noLoad cfg.hdrBid &&
    match stepRLBlkBt bt cfg.nChunks cfg.laneStride cfg.hdrBid hdrP with
    | some (.condBr c t ta f fa, e, st) =>
        st == false && rlEnvGet e c == .cntGe256 && t == cfg.stepBid && f == cfg.ladderBid &&
        ta.map (rlEnvGet e) == hdrP && fa.map (rlEnvGet e) == hdrP | _ => false
  let ok3 := noInit cfg.addBid && noLoad cfg.addBid &&
    match stepRLBlkBt bt cfg.nChunks cfg.laneStride cfg.addBid (hdrP ++ [.acc]) with
    | some (.br t idxs, e, false) => t == cfg.stepBid && idxs.map (rlEnvGet e) == hdrP.map (fun | .cnt => .cntPlusAcc | x => x) | _ => false
  let ok4 := noInit cfg.stepBid && noLoad cfg.stepBid &&
    match stepRLBlkBt bt cfg.nChunks cfg.laneStride cfg.stepBid hdrP with
    | some (.condBr c t ta f fa, e, st) =>
        st == false && rlEnvGet e c == .remEq0 && t == cfg.outerBid && f == cfg.hdrBid &&
        ta.map (rlEnvGet e) == outerP && fa.map (rlEnvGet e) == hdrP.map (fun | .chunkBufPtr => .chunkBufPlus24 | .rem => .remSub1 | x => x)
    | _ => false
  let ok5 := noInit cfg.outerBid && noLoad cfg.outerBid &&
    match stepRLBlkBt bt cfg.nChunks cfg.laneStride cfg.outerBid outerP with
    | some (.condBr c t ta f fa, e, st) =>
        st == true && rlEnvGet e c == .jEq4 && t == cfg.exitBid && f == cfg.entryBid &&
        ta.map (rlEnvGet e) == exitP && fa.map (rlEnvGet e) == entryP.map (fun | .j => .jPlus1 | .laneBufPtr => .laneBufPlusStride | x => x)
    | _ => false
  let initR := hdrP.zipIdx.map fun p => rlValToRVal p.2 p.1
  ok1 && ok2 && ok3 && ok4 && ok5 &&
  checkRejLadderBt bt cfg.ladderBid cfg.addBid initR (initR ++ [.acc 0]) (rejTopoBidsBt bt cfg.ladderBid cfg.addBid) &&
  (entryP.all rlIsEntryOk && hdrP.all rlIsHdrOk && outerP.all rlIsOuterOk && exitP.all rlIsExitOk) &&
  (cfg.nChunks > 0) && (cfg.nChunks ≤ 256) && (cfg.laneStride == 24 * cfg.nChunks) && (cfg.laneStride ≤ 1024) &&
  (cfg.bufBaseOff + 4 * cfg.laneStride ≤ 34800) && (6464 ≤ cfg.bufBaseOff) &&
  (cfg.bufBaseOff + 4 * cfg.laneStride ≤ 26448 || 26480 ≤ cfg.bufBaseOff)

private theorem checkRejLoopCfgBt_eq (fn : V4Fn) (cfg : RejLoopCfg) :
    checkRejLoopCfgBt (MlKemV5SymEngine.idxTreeOfList fn.blocks) cfg = checkRejLoopCfg fn cfg := by
  simp only [checkRejLoopCfgBt, checkRejLoopCfg, forceRLList_eq, stepRLBlkBt_eq, rejTopoBidsBt_eq,
    checkRejLadderBt_eq, MlKemV5SymEngine.get?_idxTreeOfList]

private theorem rlMatches_lift {f : RLVal → RLVal} {pred : RLVal → Bool} {R1 R2 : RLVal → Val → Prop}
    (hStep : ∀ p v, pred p = true → R1 (f p) v → R2 p v) :
    ∀ {ps vs}, ps.all pred = true → List.Forall₂ R1 (ps.map f) vs → List.Forall₂ R2 ps vs
  | [], _, _, .nil => .nil
  | p :: _, _ :: _, hN, .cons h1 htl => by
      simp only [List.all_cons, Bool.and_eq_true] at hN; exact .cons (hStep p _ hN.1 h1) (rlMatches_lift hStep hN.2 htl)

private theorem rlMatches_reparam_exit {ab0 : BitVec 64} {laneBufOff j cnt laneStride : Nat} {passVals : List Val} :
    ∀ {ps vs}, ps.all rlIsExitOk = true → List.Forall₂ (RLVal.Matches ab0 laneBufOff laneBufOff j cnt 0 1 laneStride passVals) ps vs →
      vs = ps.map (RLVal.denote ab0 0 0 0 0 0 0 0 passVals)
  | [], _, _, .nil => rfl
  | p :: _, _ :: _, hN, .cons h1 htl => by
      simp only [List.all_cons, Bool.and_eq_true] at hN
      rw [rlMatches_reparam_exit hN.2 htl]; congr 1; cases p <;> simp [rlIsExitOk] at hN <;> exact h1

private theorem rlMatches_to_rInit {ab0 : BitVec 64} {laneOff chunkOff j cnt rem laneStride : Nat}
    {chunk : List (BitVec 8)} {passVals passR : List Val}
    (k : Nat) (ps : List RLVal) (vs : List Val)
    (hm : List.Forall₂ (RLVal.Matches ab0 laneOff chunkOff j cnt 0 rem laneStride passVals) ps vs)
    (hPass : ∀ t < vs.length, some (passR.getD (k + t) (.int .w64 0#64)) = vs[t]?) :
    vs = ((ps.zipIdx k).map fun p => rlValToRVal p.2 p.1).map
      (MlKemV5RejKeccak.RVal.denote passR cnt (ab0 + BitVec.ofNat 64 (4288 + 544 * j)) (ab0 + BitVec.ofNat 64 chunkOff) chunk 0) := by
  induction hm generalizing k with
  | nil => rfl
  | @cons p v _ _ h1 _ iht =>
      simp only [List.zipIdx_cons, List.map_cons]; congr 1
      · cases p with
        | chunkBufPtr => dsimp only [RLVal.Matches, RLVal.denote, rlValToRVal, MlKemV5RejKeccak.RVal.denote] at h1 ⊢; rw [h1, MlKemV5SymEngine.bv64_add_ofNat_add]
        | polyBase | cnt => exact h1
        | _ => have h0 := hPass 0 (by simp); simp only [Nat.add_zero, List.getElem?_cons_zero, Option.some.injEq] at h0; exact h0.symm
      · exact iht (k + 1) fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1 t] using hPass (t + 1) (by simp; omega)

private theorem rAdd_to_rlAdd {ab0 : BitVec 64} {laneOff chunkOff j cnt accVal rem laneStride : Nat}
    {chunk : List (BitVec 8)} {passVals passR : List Val}
    (k : Nat) (ps : List RLVal) (vs1 : List Val) (hN : ps.all rlIsHdrOk = true)
    (hRL1 : List.Forall₂ (RLVal.Matches ab0 laneOff chunkOff j cnt 0 rem laneStride passVals) ps vs1)
    (hP1 : ∀ t < vs1.length, some (passR.getD (k + t) (.int .w64 0#64)) = vs1[t]?) :
    List.Forall₂ (RLVal.Matches ab0 laneOff chunkOff j cnt accVal rem laneStride passVals) (ps ++ [RLVal.acc])
      ((((ps.zipIdx k).map fun (p : RLVal × Nat) => rlValToRVal p.2 p.1) ++ [MlKemV5RejKeccak.RVal.acc 0]).map
        (MlKemV5RejKeccak.RVal.denote passR cnt (ab0 + BitVec.ofNat 64 (4288 + 544 * j)) (ab0 + BitVec.ofNat 64 chunkOff) chunk accVal)) := by
  induction hRL1 generalizing k with
  | nil => exact .cons (by simp [RLVal.Matches, RLVal.denote, MlKemV5RejKeccak.RVal.denote]) .nil
  | @cons p _ _ _ h1 _ iht =>
      simp only [List.all_cons, Bool.and_eq_true, List.zipIdx_cons, List.map_cons, List.cons_append] at hN ⊢
      refine .cons ?_ (iht (k + 1) hN.2 fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1 t] using hP1 (t + 1) (by simp; omega))
      cases p with
      | junk | acc | cntPlusAcc | chunkBufPlus24 | remSub1 | laneBufPlusStride | cntGe256 | remEq0 => cases hN.1
      | chunkBufPtr => simp only [RLVal.Matches, RLVal.denote, rlValToRVal, MlKemV5RejKeccak.RVal.denote, MlKemV5SymEngine.bv64_add_ofNat_add]
      | polyBase | cnt => rfl
      | _ => have h0 := hP1 0 (by simp); simp only [Nat.add_zero, List.getElem?_cons_zero, Option.some.injEq] at h0; dsimp only [rlValToRVal, MlKemV5RejKeccak.RVal.denote]; rw [h0]; exact h1

private theorem rlNoInit_sound {ops : List ProofLib.V4.Op} {chunkOff laneOff rem nChunks : Nat}
    (h : rlHasNoInitOps ops = true) : ∀ op ∈ ops, match op with
      | .pure (.bin .or .w64) _ => chunkOff = laneOff | .pure (.zext .w32 .w64) _ => rem = nChunks | _ => True := fun op ho => by
  have h1 := (List.all_eq_true.mp h) op ho
  cases op with
  | pure p _ => (cases p with | bin b w => cases b <;> cases w <;> simp at h1 <;> trivial | zext w1 w2 => cases w1 <;> cases w2 <;> simp at h1 <;> trivial | _ => trivial)
  | _ => trivial

private theorem rlNoLoad_sound {ops : List ProofLib.V4.Op} {P : Prop} (h : rlHasNoLoadOps ops = true) :
    ∀ op ∈ ops, match op with | .load _ _ => P | _ => True := fun op ho => by
  have h1 := (List.all_eq_true.mp h) op ho; cases op with | load _ _ => cases h1 | _ => trivial

private theorem stepRLBlk_br_sound {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {jump : BlockId → List Val → SepProp}
    (hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    {nChunks laneStride laneOff chunkOff j cnt acc rem : Nat} {passVals : List Val}
    (hBound : (ab 0).toNat + 34800 ≤ 2 ^ 64) (hj : j < 4) (hCnt : cnt ≤ 272) (hRemPos : 1 ≤ rem) (hRemLe : rem ≤ nChunks)
    (hNcLe : nChunks ≤ 256) (hStrideLe : laneStride ≤ 1024)
    {bid tgt : BlockId} {inP outP : List RLVal} {args : List Val} {stack : List (BitVec 8)} {F : SepProp}
    (hChk : (match stepRLBlk mlkemV5KyberDec_l1 nChunks laneStride bid inP with
      | some (.br t idxs, e, false) => t == tgt && idxs.map (rlEnvGet e) == outP | _ => false) = true)
    (hInit : ∀ blk, mlkemV5KyberDec_l1.blocks[bid]? = some blk → ∀ op ∈ blk.ops, match op with
      | .pure (.bin .or .w64) _ => chunkOff = laneOff | .pure (.zext .w32 .w64) _ => rem = nChunks | _ => True)
    (hLoad : ∀ blk, mlkemV5KyberDec_l1.blocks[bid]? = some blk → ∀ op ∈ blk.ops, match op with
      | .load _ _ => Val.decodeLE .w64 ((stack.drop (26448 + 8 * j)).take 8) = .int .w64 (BitVec.ofNat 64 cnt) | _ => True)
    (hLen : stack.length = 34800)
    (hArgs : List.Forall₂ (RLVal.Matches (ab 0) laneOff chunkOff j cnt acc rem laneStride passVals) inP args)
    (hCont : ∀ args', List.Forall₂ (RLVal.Matches (ab 0) laneOff chunkOff j cnt acc rem laneStride passVals) outP args' →
      (ptsTo (ab 0) .full stack ∗ F) ⊢ jump tgt args') :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ jump bid args := by
  dsimp only [stepRLBlk] at hChk
  cases hBlk : mlkemV5KyberDec_l1.blocks[bid]? with | none => simp [hBlk] at hChk | some blk =>
  simp only [hBlk] at hChk
  cases hOps : simRLOps nChunks laneStride blk.ops inP.reverse false with | none => simp [hOps] at hChk | some pr =>
  rcases pr with ⟨e, st⟩; simp only [hOps, Option.map_some] at hChk
  cases hT : blk.term <;> simp only [hT] at hChk <;> try cases hChk
  rename_i t idxs; cases st with | true => cases hChk | false =>
  simp only [Bool.and_eq_true, beq_iff_eq] at hChk; rcases hChk with ⟨rfl, hIdxs⟩
  refine Entails.trans ?_ (hStepJ bid args); dsimp only [wpPStep, ProofLib.V4.wpBlockStep]; rw [hBlk]
  change _ ⊢ emp ∗ wpOps arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} ab (fun _ _ => False) blk.ops args.reverse _; rw [emp_sepConj]
  exact simRLOps_sound hBound hj hCnt hRemPos hRemLe hNcLe hStrideLe blk.ops (hInit blk hBlk) inP.reverse e false false hOps _ F
    args.reverse stack hLen (fun _ => hLoad blk hBlk) (List.forall₂_reverse_iff.mpr hArgs) fun env1 stack1 _ hEq _ hEnv1 => by
      have hS := hEq rfl; subst hS; rw [hT]; exact hCont _ (by rw [← hIdxs]; exact rlEnvGetList_matches hEnv1 idxs)

private theorem stepRLBlk_condBr_sound {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {jump : BlockId → List Val → SepProp}
    (hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    {nChunks laneStride laneOff chunkOff j cnt acc rem : Nat} {passVals : List Val}
    (hBound : (ab 0).toNat + 34800 ≤ 2 ^ 64) (hj : j < 4) (hCnt : cnt ≤ 272) (hRemPos : 1 ≤ rem) (hRemLe : rem ≤ nChunks)
    (hNcLe : nChunks ≤ 256) (hStrideLe : laneStride ≤ 1024)
    {bid tTgt fTgt : BlockId} {inP tOut fOut : List RLVal} {condVal : RLVal} {didSt : Bool}
    {args : List Val} {stack : List (BitVec 8)} {F : SepProp}
    (hChk : (match stepRLBlk mlkemV5KyberDec_l1 nChunks laneStride bid inP with
      | some (.condBr c t ta f fa, e, st) => st == didSt && rlEnvGet e c == condVal && t == tTgt && f == fTgt &&
          ta.map (rlEnvGet e) == tOut && fa.map (rlEnvGet e) == fOut | _ => false) = true)
    (hNoInit : (match mlkemV5KyberDec_l1.blocks[bid]? with | some b => rlHasNoInitOps b.ops | none => false) = true)
    (hNoLoad : (match mlkemV5KyberDec_l1.blocks[bid]? with | some b => rlHasNoLoadOps b.ops | none => false) = true)
    (hLen : stack.length = 34800)
    (hArgs : List.Forall₂ (RLVal.Matches (ab 0) laneOff chunkOff j cnt acc rem laneStride passVals) inP args)
    {condB : Bool} (hCond : RLVal.denote (ab 0) laneOff chunkOff j cnt acc rem laneStride passVals condVal = .bool condB)
    (hCont : ∀ stack1 : List (BitVec 8), stack1.length = 34800 → (didSt = false → stack1 = stack) →
      (didSt = true → (stack1.drop (26448 + 8 * j)).take 8 = leBytes64 (BitVec.ofNat 64 cnt) ∧
        (∀ i < 34800, ¬ (26448 + 8 * j ≤ i ∧ i < 26448 + 8 * j + 8) → stack1[i]? = stack[i]?)) →
      if condB then ∀ args', List.Forall₂ (RLVal.Matches (ab 0) laneOff chunkOff j cnt acc rem laneStride passVals) tOut args' → (ptsTo (ab 0) .full stack1 ∗ F) ⊢ jump tTgt args'
      else ∀ args', List.Forall₂ (RLVal.Matches (ab 0) laneOff chunkOff j cnt acc rem laneStride passVals) fOut args' → (ptsTo (ab 0) .full stack1 ∗ F) ⊢ jump fTgt args') :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ jump bid args := by
  dsimp only [stepRLBlk] at hChk
  cases hBlk : mlkemV5KyberDec_l1.blocks[bid]? with | none => simp [hBlk] at hChk | some blk =>
  simp only [hBlk] at hChk hNoInit hNoLoad
  cases hOps : simRLOps nChunks laneStride blk.ops inP.reverse false with | none => simp [hOps] at hChk | some pr =>
  rcases pr with ⟨e, st⟩; simp only [hOps, Option.map_some] at hChk
  cases hT : blk.term <;> simp only [hT] at hChk <;> try cases hChk
  rename_i c t ta f fa; simp only [Bool.and_eq_true, beq_iff_eq] at hChk; rcases hChk with ⟨⟨⟨⟨⟨rfl, hC⟩, rfl⟩, rfl⟩, hTa⟩, hFa⟩
  refine Entails.trans ?_ (hStepJ bid args); dsimp only [wpPStep, ProofLib.V4.wpBlockStep]; rw [hBlk]
  change _ ⊢ emp ∗ wpOps arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} ab (fun _ _ => False) blk.ops args.reverse _; rw [emp_sepConj]
  exact simRLOps_sound hBound hj hCnt hRemPos hRemLe hNcLe hStrideLe blk.ops (rlNoInit_sound hNoInit) inP.reverse e false st hOps _ F
    args.reverse stack hLen (fun _ => rlNoLoad_sound hNoLoad) (List.forall₂_reverse_iff.mpr hArgs) fun env1 stack1 hLen1 hEqS hStS hEnv1 => by
      rw [hT]; dsimp only [ProofLib.V4.wpTerm]
      have hCM := rlEnvGet_matches hEnv1 c; rw [hC] at hCM
      have hCEq : ProofLib.V4.envGet env1 c = .bool condB := by
        cases condVal with
        | junk => cases hCond
        | _ => dsimp only [RLVal.Matches] at hCM; rw [hCM, hCond]
      rw [hCEq]; change _ ⊢ emp ∗ _; rw [emp_sepConj]
      have hC1 := hCont stack1 hLen1 hEqS (hStS rfl)
      cases condB <;> simp only [↓reduceIte, Bool.false_eq_true] at hC1 ⊢
      · exact hC1 _ (by rw [← hFa]; exact rlEnvGetList_matches hEnv1 fa)
      · exact hC1 _ (by rw [← hTa]; exact rlEnvGetList_matches hEnv1 ta)

private theorem wpJump_rejOuterLoop {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {jump : BlockId → List Val → SepProp}
    (hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    (cfg : RejLoopCfg) (hChk : checkRejLoopCfg mlkemV5KyberDec_l1 cfg = true) (hBound : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    {stack0 : List (BitVec 8)} (hLen0 : stack0.length = 34800)
    (cnts0 : Fin 4 → Nat) (hCnts0 : ∀ j : Fin 4, cnts0 j ≤ 272)
    (hCntSlots0 : ∀ j : Fin 4, Val.decodeLE .w64 ((stack0.drop (26448 + 8 * j.val)).take 8) = .int .w64 (BitVec.ofNat 64 (cnts0 j)))
    (passVals : List Val) (F : SepProp)
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 34800 →
      (∀ i < 34800, ¬ (4288 ≤ i ∧ i < 6464) → ¬ (26448 ≤ i ∧ i < 26480) → stack'[i]? = stack0[i]?) →
      (∀ j : Fin 4, Val.decodeLE .w64 ((stack'.drop (26448 + 8 * j.val)).take 8) =
        .int .w64 (BitVec.ofNat 64 (rejCountChunks ((stack0.drop (cfg.bufBaseOff + cfg.laneStride * j.val)).take cfg.laneStride) 0 cfg.nChunks (cnts0 j)))) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢ jump cfg.exitBid (cfg.exitP.map (RLVal.denote (ab 0) 0 0 0 0 0 0 0 passVals))) :
    (ptsTo (ab 0) .full stack0 ∗ F) ⊢
      jump cfg.entryBid (cfg.entryP.map (RLVal.denote (ab 0) cfg.bufBaseOff cfg.bufBaseOff 0 0 0 cfg.nChunks cfg.laneStride passVals)) := by
  unfold checkRejLoopCfg at hChk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ok1, ⟨⟨hNoInitH, hNoLoadH⟩, ok2⟩⟩, ⟨⟨hNoInitA, hNoLoadA⟩, ok3⟩⟩, ⟨⟨hNoInitS, hNoLoadS⟩, ok4⟩⟩,
    ⟨⟨hNoInitO, hNoLoadO⟩, ok5⟩⟩, hDagChk⟩, ⟨⟨⟨hNoJunkE, hNoJunkH⟩, hNoJunkO⟩, hNoJunkX⟩⟩,
    hNcPos⟩, hNcLe⟩, hStrideEq⟩, hStrideLe⟩, hBufFit⟩, hBufGePoly⟩, hBufDisjCnt⟩
  have hInner : ∀ (j : Fin 4) (rem : Nat), 1 ≤ rem → rem ≤ cfg.nChunks →
      ∀ (cnt : Nat) (argsH : List Val) (stack : List (BitVec 8)), cnt ≤ 272 → stack.length = 34800 →
        (∀ i < 34800, ¬ (4288 ≤ i ∧ i < 6464) → ¬ (26448 ≤ i ∧ i < 26480) → stack[i]? = stack0[i]?) →
        List.Forall₂ (RLVal.Matches (ab 0) (cfg.bufBaseOff + cfg.laneStride * j.val)
          (cfg.bufBaseOff + cfg.laneStride * j.val + 24 * (cfg.nChunks - rem)) j.val cnt 0 rem cfg.laneStride passVals) cfg.hdrP argsH →
        (∀ (argsO : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
          (∀ i < 34800, ¬ (4288 ≤ i ∧ i < 6464) → ¬ (26448 ≤ i ∧ i < 26480) → stack'[i]? = stack0[i]?) →
          (∀ i < 34800, 26448 ≤ i ∧ i < 26480 → stack'[i]? = stack[i]?) →
          List.Forall₂ (RLVal.Matches (ab 0) (cfg.bufBaseOff + cfg.laneStride * j.val)
            (cfg.bufBaseOff + cfg.laneStride * j.val + 24 * (cfg.nChunks - 1)) j.val
            (rejCountChunks ((stack0.drop (cfg.bufBaseOff + cfg.laneStride * j.val)).take cfg.laneStride) (24 * (cfg.nChunks - rem)) rem cnt) 0 1 cfg.laneStride passVals) cfg.outerP argsO →
          (ptsTo (ab 0) .full stack' ∗ F) ⊢ jump cfg.outerBid argsO) →
        (ptsTo (ab 0) .full stack ∗ F) ⊢ jump cfg.hdrBid argsH := by
    intro j rem; induction rem with | zero => intro h1; omega | succ rem' ih =>
    intro _ hRemLe cnt argsH stack hCntLe hLen hKeep0 hArgsH hContO
    let laneOff := cfg.bufBaseOff + cfg.laneStride * j.val
    let chunkIdx := cfg.nChunks - (rem' + 1); let chunkOff := laneOff + 24 * chunkIdx
    let laneBuf := (stack0.drop laneOff).take cfg.laneStride; let chunk := (laneBuf.drop (24 * chunkIdx)).take 24
    have hMul : cfg.laneStride * j.val + cfg.laneStride ≤ 4 * cfg.laneStride := by
      have := j.isLt; rw [Nat.mul_comm, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have hChunkEq : (stack.drop chunkOff).take 24 = chunk := by
      apply List.ext_getElem?; intro i; by_cases hi : i < 24
      · rw [List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_take_of_lt hi, List.getElem?_drop,
          List.getElem?_take_of_lt (by omega), List.getElem?_drop, show laneOff + (24 * chunkIdx + i) = chunkOff + i by omega]
        exact hKeep0 (chunkOff + i) (by dsimp [chunkOff, laneOff, chunkIdx]; omega) (by dsimp [chunkOff, laneOff, chunkIdx]; omega) (by dsimp [chunkOff, laneOff, chunkIdx]; omega)
      · rw [List.getElem?_take_eq_none (by omega), List.getElem?_take_eq_none (by omega)]
    have hStepBlock : ∀ (cnt' : Nat) (argsS : List Val) (stackS : List (BitVec 8)), cnt' = rejCountStep cnt chunk → cnt' ≤ 272 → stackS.length = 34800 →
        (∀ i < 34800, ¬ (4288 ≤ i ∧ i < 6464) → ¬ (26448 ≤ i ∧ i < 26480) → stackS[i]? = stack0[i]?) → (∀ i < 34800, 26448 ≤ i ∧ i < 26480 → stackS[i]? = stack[i]?) →
        List.Forall₂ (RLVal.Matches (ab 0) laneOff chunkOff j.val cnt' 0 (rem' + 1) cfg.laneStride passVals) cfg.hdrP argsS → (ptsTo (ab 0) .full stackS ∗ F) ⊢ jump cfg.stepBid argsS := by
      intro cnt' argsS stackS hCnt'Eq hCnt'Le hLenS hKeep0S hKeepCntS hArgsS
      refine stepRLBlk_condBr_sound hStepJ hBound j.isLt hCnt'Le (by omega) hRemLe hNcLe hStrideLe ok4 hNoInitS hNoLoadS hLenS hArgsS (condB := decide (rem' = 0)) rfl fun s1 _ hEq _ => ?_
      have hs1 := hEq rfl; subst s1
      cases rem' with
      | zero => simp only [decide_true, ↓reduceIte]; intro _ hTaM; rw [show rejCountChunks laneBuf (24 * chunkIdx) 1 cnt = cnt' by rw [hCnt'Eq]; rfl] at hContO; exact hContO _ stackS hLenS hKeep0S hKeepCntS hTaM
      | succ rem'' =>
          simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]; intro _ hFaM
          have hNextM := rlMatches_lift (R2 := RLVal.Matches (ab 0) laneOff (chunkOff + 24) j.val cnt' 0 (rem'' + 1) cfg.laneStride passVals) (fun p _ hp h => by cases p <;> simp [rlIsHdrOk] at hp <;> exact h) hNoJunkH hFaM
          rw [show chunkOff + 24 = laneOff + 24 * (cfg.nChunks - (rem'' + 1)) by dsimp [chunkOff, chunkIdx]; omega] at hNextM
          refine ih (by omega) (by omega) cnt' _ stackS hCnt'Le hLenS hKeep0S hNextM fun argsO stackO hLenO hK0O hKCO hArgsO => ?_
          rw [show rejCountChunks laneBuf (24 * chunkIdx) (rem'' + 2) cnt = rejCountChunks laneBuf (24 * (cfg.nChunks - (rem'' + 1))) (rem'' + 1) cnt' by rw [show rejCountChunks laneBuf (24 * chunkIdx) (rem'' + 2) cnt = rejCountChunks laneBuf (24 * chunkIdx + 24) (rem'' + 1) (rejCountStep cnt chunk) from rfl, hCnt'Eq, show 24 * chunkIdx + 24 = 24 * (cfg.nChunks - (rem'' + 1)) by dsimp [chunkIdx]; omega]] at hContO
          exact hContO argsO stackO hLenO hK0O (fun i hi hci => (hKCO i hi hci).trans (hKeepCntS i hi hci)) hArgsO
    refine stepRLBlk_condBr_sound hStepJ hBound j.isLt hCntLe (by omega) hRemLe hNcLe hStrideLe ok2 hNoInitH hNoLoadH hLen hArgsH (condB := decide (256 ≤ cnt)) rfl fun s1 _ hEq _ => ?_
    have hs1 := hEq rfl; subst s1
    by_cases hCntGe : 256 ≤ cnt
    · simp only [hCntGe, decide_true, ↓reduceIte]; intro _ hTaM; exact hStepBlock cnt _ stack (by simp [rejCountStep, show ¬(cnt < 256) by omega]) hCntLe hLen hKeep0 (fun _ _ _ => rfl) hTaM
    · simp only [hCntGe, decide_false, Bool.false_eq_true, ↓reduceIte]; intro argsL hFaM; have hCntLt : cnt < 256 := by omega
      have ⟨hws, hHwsLen, hHwsEq⟩ := exists_packHalfwordsLE 272 ((stack.drop (4288 + 544 * j.val)).take 544) (by simp; have := j.isLt; omega)
      rw [rlMatches_to_rInit (passR := argsL) (chunk := (stack.drop chunkOff).take 24) 0 cfg.hdrP argsL hFaM (fun t ht => by simp [List.getD_eq_getElem?_getD, ht])]
      refine jump_rejLadderWith_flat_of_check hStepJ hDagChk hCntLt (by have := j.isLt; omega) (by omega) (Or.inl (by have := j.isLt; omega)) hLen (by decide) hHwsLen hHwsEq fun stackAdd hLenAdd _ hKeepAdd => ?_
      let accVal := (parseRej12Chunk24 ((stack.drop chunkOff).take 24)).length; have hAccLe16 : accVal ≤ 16 := parseRej12Chunk24_length_le_16 _
      have hAddRL := rAdd_to_rlAdd (accVal := accVal) (chunk := (stack.drop chunkOff).take 24) (passR := argsL) 0 cfg.hdrP argsL hNoJunkH hFaM (fun t ht => by simp [List.getD_eq_getElem?_getD, ht])
      refine stepRLBlk_br_sound hStepJ hBound j.isLt hCntLe (by omega) hRemLe hNcLe hStrideLe ok3 (fun blk hB => by rw [hB] at hNoInitA; exact rlNoInit_sound hNoInitA) (fun blk hB => by rw [hB] at hNoLoadA; exact rlNoLoad_sound hNoLoadA) hLenAdd hAddRL fun _ hNextM =>
        hStepBlock (cnt + accVal) _ stackAdd (by simp [rejCountStep, hCntLt, accVal, hChunkEq]) (by omega) hLenAdd (fun i hi hnp hnc => (hKeepAdd i (by have := j.isLt; omega)).trans (hKeep0 i hi hnp hnc)) (fun i hi _ => hKeepAdd i (by have := j.isLt; omega))
          (rlMatches_lift (f := fun | .cnt => .cntPlusAcc | x => x) (R2 := RLVal.Matches (ab 0) laneOff chunkOff j.val (cnt + accVal) 0 (rem' + 1) cfg.laneStride passVals) (fun p _ hp h => by cases p <;> simp only [rlIsHdrOk, Bool.false_eq_true] at hp <;> (dsimp only [RLVal.Matches, RLVal.denote] at h ⊢; exact h)) hNoJunkH hNextM)
  have hOuter : ∀ (remLanes : Nat), 1 ≤ remLanes → remLanes ≤ 4 →
      ∀ (argsE : List Val) (stack : List (BitVec 8)), stack.length = 34800 →
        (∀ i < 34800, ¬ (4288 ≤ i ∧ i < 6464) → ¬ (26448 ≤ i ∧ i < 26480) → stack[i]? = stack0[i]?) →
        (∀ l : Fin 4, 4 - remLanes ≤ l.val → Val.decodeLE .w64 ((stack.drop (26448 + 8 * l.val)).take 8) = .int .w64 (BitVec.ofNat 64 (cnts0 l))) →
        (∀ l : Fin 4, l.val < 4 - remLanes → Val.decodeLE .w64 ((stack.drop (26448 + 8 * l.val)).take 8) = .int .w64 (BitVec.ofNat 64 (rejCountChunks ((stack0.drop (cfg.bufBaseOff + cfg.laneStride * l.val)).take cfg.laneStride) 0 cfg.nChunks (cnts0 l)))) →
        List.Forall₂ (RLVal.Matches (ab 0) (cfg.bufBaseOff + cfg.laneStride * (4 - remLanes)) (cfg.bufBaseOff + cfg.laneStride * (4 - remLanes)) (4 - remLanes) 0 0 cfg.nChunks cfg.laneStride passVals) cfg.entryP argsE →
        (ptsTo (ab 0) .full stack ∗ F) ⊢ jump cfg.entryBid argsE := by
    intro remLanes; induction remLanes with | zero => intro h1; omega | succ rl' ihL =>
    intro _ hRlLe argsE stack hLen hKeep0 hOldCnts hNewCnts hArgsE
    let j : Fin 4 := ⟨4 - (rl' + 1), by omega⟩; let laneOff := cfg.bufBaseOff + cfg.laneStride * j.val
    let cntJ := cnts0 j; let cntJ' := rejCountChunks ((stack0.drop laneOff).take cfg.laneStride) 0 cfg.nChunks cntJ
    have hCntJLe : cntJ ≤ 272 := hCnts0 j; have hCntJ'Le : cntJ' ≤ 272 := rejCountChunks_le_272 _ _ _ _ hCntJLe
    have hArgsECnt := rlMatches_lift (f := id) (R1 := RLVal.Matches (ab 0) laneOff laneOff j.val 0 0 cfg.nChunks cfg.laneStride passVals) (R2 := RLVal.Matches (ab 0) laneOff laneOff j.val cntJ 0 cfg.nChunks cfg.laneStride passVals) (fun p _ hp h => by cases p <;> simp only [rlIsEntryOk, Bool.false_eq_true] at hp <;> (dsimp only [id, RLVal.Matches, RLVal.denote] at h ⊢; exact h)) hNoJunkE (by simpa only [List.map_id] using hArgsE)
    refine stepRLBlk_br_sound hStepJ hBound j.isLt hCntJLe (by omega) (le_refl _) hNcLe hStrideLe ok1 (fun _ _ op _ => by cases op with | pure p _ => (cases p with | bin b w => (cases b <;> cases w <;> first | rfl | trivial) | zext w1 w2 => (cases w1 <;> cases w2 <;> first | rfl | trivial) | _ => trivial) | _ => trivial) (fun _ _ op _ => by cases op with | load _ _ => exact hOldCnts j (by dsimp [j]; omega) | _ => trivial) hLen hArgsECnt fun argsH hHdrM => ?_
    have hHdrM' : List.Forall₂ (RLVal.Matches (ab 0) laneOff (laneOff + 24 * (cfg.nChunks - cfg.nChunks)) j.val cntJ 0 cfg.nChunks cfg.laneStride passVals) cfg.hdrP argsH := by rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; exact hHdrM
    refine hInner j cfg.nChunks (by omega) (le_refl _) cntJ argsH stack hCntJLe hLen hKeep0 hHdrM' fun argsO stackO hLenO hKeep0O hKeepCntO hArgsO => ?_
    have hArgsO0 : List.Forall₂ (RLVal.Matches (ab 0) laneOff (laneOff + 24 * (cfg.nChunks - 1)) j.val cntJ' 0 1 cfg.laneStride passVals) cfg.outerP argsO := by rw [Nat.sub_self, Nat.mul_zero] at hArgsO; exact hArgsO
    have hArgsO' := rlMatches_lift (f := id) (R1 := RLVal.Matches (ab 0) laneOff (laneOff + 24 * (cfg.nChunks - 1)) j.val cntJ' 0 1 cfg.laneStride passVals) (R2 := RLVal.Matches (ab 0) laneOff laneOff j.val cntJ' 0 1 cfg.laneStride passVals) (fun p _ hp h => by cases p <;> simp only [rlIsOuterOk, Bool.false_eq_true] at hp <;> (dsimp only [id, RLVal.Matches, RLVal.denote] at h ⊢; exact h)) hNoJunkO (by simpa only [List.map_id] using hArgsO0)
    refine stepRLBlk_condBr_sound hStepJ hBound j.isLt hCntJ'Le (by omega) (by omega) hNcLe hStrideLe ok5 hNoInitO hNoLoadO hLenO hArgsO' (condB := decide (j.val + 1 = 4)) rfl fun stack1 hLen1 _ hSt1 => ?_
    rcases hSt1 rfl with ⟨hMid1, hKeep1⟩
    have hKeep01 : ∀ i < 34800, ¬ (4288 ≤ i ∧ i < 6464) → ¬ (26448 ≤ i ∧ i < 26480) → stack1[i]? = stack0[i]? := fun i hi hnp hnc => (hKeep1 i hi (by have := j.isLt; omega)).trans (hKeep0O i hi hnp hnc)
    have hCntSlice : ∀ l : Fin 4, l ≠ j → (stack1.drop (26448 + 8 * l.val)).take 8 = (stack.drop (26448 + 8 * l.val)).take 8 := fun l hne =>
      MlKemV5SymEngine.list_slice_eq_of_getElem? fun i hi1 hi2 => by have : l.val ≠ j.val := fun h => hne (Fin.ext h); exact (hKeep1 i (by omega) (by omega)).trans (hKeepCntO i (by omega) (by omega))
    cases rl' with
    | zero =>
        have hJ3 : j.val = 3 := rfl; simp only [hJ3, decide_true, ↓reduceIte]; intro _ hTaM; rw [rlMatches_reparam_exit hNoJunkX hTaM]
        refine hCont stack1 hLen1 hKeep01 fun l => ?_; by_cases hlj : l = j <;> [subst hlj; rw [hCntSlice l hlj]]
        · rw [hMid1]; exact ProofLib.Core.V5.val_decodeLE_leBytes64 _
        · exact hNewCnts l (by have : l.val ≠ j.val := fun h => hlj (Fin.ext h); omega)
    | succ rl'' =>
        have hNe4 : decide (j.val + 1 = 4) = false := by dsimp [j]; simp; omega
        simp only [hNe4, Bool.false_eq_true, ↓reduceIte]; intro _ hFaM
        have hNextE := rlMatches_lift (R2 := RLVal.Matches (ab 0) (laneOff + cfg.laneStride) (laneOff + cfg.laneStride) (j.val + 1) 0 0 cfg.nChunks cfg.laneStride passVals) (fun p _ hp h => by cases p <;> simp [rlIsEntryOk] at hp <;> exact h) hNoJunkE hFaM
        have hJNext : j.val + 1 = 4 - (rl'' + 1) := by dsimp [j]; omega
        rw [hJNext, show laneOff + cfg.laneStride = cfg.bufBaseOff + cfg.laneStride * (4 - (rl'' + 1)) by dsimp [laneOff]; rw [← hJNext, Nat.mul_add, Nat.mul_one, Nat.add_assoc]] at hNextE
        refine ihL (by omega) (by omega) _ stack1 hLen1 hKeep01 (fun l hl => by rw [hCntSlice l (fun h => by subst h; dsimp [j] at hl; omega)]; exact hOldCnts l (by omega)) (fun l hl => ?_) hNextE
        by_cases hlj : l = j <;> [subst hlj; rw [hCntSlice l hlj]]
        · rw [hMid1]; exact ProofLib.Core.V5.val_decodeLE_leBytes64 _
        · exact hNewCnts l (by have : l.val ≠ j.val := fun h => hlj (Fin.ext h); dsimp [j] at this; omega)
  have hInitM : List.Forall₂ (RLVal.Matches (ab 0) (cfg.bufBaseOff + cfg.laneStride * (4 - 4)) (cfg.bufBaseOff + cfg.laneStride * (4 - 4)) (4 - 4) 0 0 cfg.nChunks cfg.laneStride passVals)
      cfg.entryP (cfg.entryP.map (RLVal.denote (ab 0) cfg.bufBaseOff cfg.bufBaseOff 0 0 0 cfg.nChunks cfg.laneStride passVals)) := by
    simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    exact List.forall₂_iff_get.mpr ⟨by simp, fun i hi _ => by
      simp only [List.get_eq_getElem, List.getElem_map]
      have hp := (List.all_eq_true.mp hNoJunkE) _ (List.getElem_mem hi); cases hpi : cfg.entryP[i] <;> (rw [hpi] at hp; first | exact absurd hp (by decide) | rfl)⟩
  exact hOuter 4 (by omega) (le_refl 4) _ stack0 hLen0 (fun _ _ _ _ => rfl) (fun l _ => hCntSlots0 l) (fun _ hl => by omega) hInitM

private def initRejEntryP : List RLVal := (List.range 27).map fun i =>
  if i == 1 then .j else if i == 2 then .laneBufPtr
  else if i == 5 then .polyBase0 else if i == 12 then .cntBase
  else if i == 14 then .stride544 else .pass i
private def initRejHdrP : List RLVal :=
  match stepRLBlk mlkemV5KyberDec_l1 21 504 128 initRejEntryP with
  | some (.br _ idxs, e, _) => idxs.map (rlEnvGet e) | _ => []
private def initRejOuterP : List RLVal :=
  match stepRLBlk mlkemV5KyberDec_l1 21 504 130 initRejHdrP with
  | some (.condBr _ _ ta _ _, e, _) => ta.map (rlEnvGet e) | _ => []
private def initRejLoopCfg : RejLoopCfg :=
  { entryBid := 128, hdrBid := 131, ladderBid := 132, addBid := 129, stepBid := 130, outerBid := 127, exitBid := 166,
    nChunks := 21, laneStride := 504, bufBaseOff := 30576,
    entryP := initRejEntryP, hdrP := initRejHdrP, outerP := initRejOuterP,
    exitP := initRejEntryP.take 1 ++ initRejEntryP.drop 3 }

private def refillRejEntryP : List RLVal := (List.range 28).map fun i =>
  if i == 1 then .laneBufPtr else if i == 2 then .j
  else if i == 5 then .polyBase0 else if i == 11 then .cntBase
  else if i == 13 then .stride544 else .pass i
private def refillRejHdrP : List RLVal :=
  match stepRLBlk mlkemV5KyberDec_l1 7 168 187 refillRejEntryP with
  | some (.br _ idxs, e, _) => idxs.map (rlEnvGet e) | _ => []
private def refillRejOuterP : List RLVal :=
  match stepRLBlk mlkemV5KyberDec_l1 7 168 189 refillRejHdrP with
  | some (.condBr _ _ ta _ _, e, _) => ta.map (rlEnvGet e) | _ => []
private def refillRejLoopCfg : RejLoopCfg :=
  { entryBid := 187, hdrBid := 190, ladderBid := 191, addBid := 188, stepBid := 189, outerBid := 186, exitBid := 225,
    nChunks := 7, laneStride := 168, bufBaseOff := 28496,
    entryP := refillRejEntryP, hdrP := refillRejHdrP, outerP := refillRejOuterP,
    exitP := refillRejEntryP.take 1 ++ refillRejEntryP.drop 3 }

/-! ## Section 4f: Row & Refill Assembly Bridges (`K1..K8`, Rate Extraction, Rejection Loops) -/

private theorem keccakPermuteN_succ_eq (n : Nat) (s : CryptoGames.SHA3.KeccakState) :
    CryptoGames.SHA3.keccakPermuteN (n + 1) s =
      CryptoGames.SHA3.keccakF1600 (CryptoGames.SHA3.keccakPermuteN n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ m ih => exact ih (CryptoGames.SHA3.keccakF1600 s)

/-! ## Section 4f: `GVal` Bridges for Keccak-24 & Rejection-Sampling Loops -/

private def gValNoPair (p : Nat) : GVal → Bool
  | .lane q _ | .laneZip _ q _ _ | .lane64 _ q _ | .laneHiZext q _ => q != p | _ => true

private def gValNoLane : GVal → Bool
  | .lane _ _ | .laneZip _ _ _ _ | .lane64 _ _ _ | .laneHiZext _ _ => false | _ => true

private def gValNoCnt : GVal → Bool
  | .cnt _ | .cntSub255 _ | .cntEq255 _ | .cntNe255 _ | .cntGe255 _ | .cntGe256 _ | .cntLt256 _ | .cntClamped _ | .cntClampedSub256 _ => false | _ => true

private def gValKeepPair35 : GVal → Bool
  | .lane q _ | .laneZip _ q _ _ | .lane64 _ q _ | .laneHiZext q _ => q == 3 || q == 5 | _ => true

private def updatePair (st : Nat → KeccakState) (p : Nat) (s0 s1 : KeccakState) (i : Nat) : KeccakState :=
  if i == 2 * p then s0 else if i == 2 * p + 1 then s1 else st i

private theorem GVal.Matches_updatePair {ctx : GCtx} {p : Nat} {s0 s1 : KeccakState} {gv : GVal} {v : Val}
    (hNo : gValNoPair p gv = true) (hm : gv.Matches ctx v) : gv.Matches { ctx with st := updatePair ctx.st p s0 s1 } v := by
  have hUpd : ∀ q b, q ≠ p → b < 2 → updatePair ctx.st p s0 s1 (2 * q + b) = ctx.st (2 * q + b) := fun q b hne hb => by
    simp [updatePair, beq_false_of_ne (show 2 * q + b ≠ 2 * p by omega), beq_false_of_ne (show 2 * q + b ≠ 2 * p + 1 by omega)]
  cases gv with
  | lane q _ => simp only [gValNoPair, bne_iff_ne] at hNo; dsimp only [GVal.Matches] at hm ⊢
                rw [show updatePair ctx.st p s0 s1 (2 * q) = ctx.st (2 * q) by simpa using hUpd q 0 hNo (by omega), hUpd q 1 hNo (by omega)]; exact hm
  | laneZip hi q _ _ | lane64 hi q _ =>
      simp only [gValNoPair, bne_iff_ne] at hNo; dsimp only [GVal.Matches] at hm ⊢
      cases hi <;> (simp only [↓reduceIte, Bool.false_eq_true] at hm ⊢; (first | rw [hUpd q 0 hNo (by omega)] | rw [hUpd q 1 hNo (by omega)]); exact hm)
  | laneHiZext q _ => simp only [gValNoPair, bne_iff_ne] at hNo; dsimp only [GVal.Matches] at hm ⊢; rw [hUpd q 1 hNo (by omega)]; exact hm
  | _ => exact hm

private theorem GVal.Matches_updateCnts {ctx : GCtx} {cnts' : Nat → Nat} {gv : GVal} {v : Val}
    (hNo : gValNoCnt gv = true) (hm : gv.Matches ctx v) : gv.Matches { ctx with cnts := cnts' } v := by
  cases gv with
  | cnt _ | cntSub255 _ | cntEq255 _ | cntNe255 _ | cntGe255 _ | cntGe256 _ | cntLt256 _ | cntClamped _ | cntClampedSub256 _ =>
      exact Bool.noConfusion hNo
  | _ => exact hm

private def gValNoRow : GVal → Bool
  | .row | .rowNext => false
  | _ => true

private theorem GVal.Matches_updateStCnts {ctx : GCtx} {st' : Nat → KeccakState} {cnts' : Nat → Nat} {r' : Nat} {gv : GVal} {v : Val}
    (hNoL : gValNoLane gv = true) (hNoC : gValNoCnt gv = true) (hNoR : gValNoRow gv = true) (hm : gv.Matches ctx v) :
    gv.Matches { ctx with st := st', cnts := cnts', row := r' } v := by
  cases gv with
  | lane _ _ | laneZip _ _ _ _ | lane64 _ _ _ | laneHiZext _ _ => exact Bool.noConfusion hNoL
  | cnt _ | cntSub255 _ | cntEq255 _ | cntNe255 _ | cntGe255 _ | cntGe256 _ | cntLt256 _ | cntClamped _ | cntClampedSub256 _ =>
      exact Bool.noConfusion hNoC
  | row | rowNext => exact Bool.noConfusion hNoR
  | _ => exact hm

private def gInitLane4Const (r j0 j1 : Nat) : BitVec 128 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64 fun l =>
    (BitVec.ofNat 8 r).zeroExtend 64 ||| ((BitVec.ofNat 8 (if l.val = 0 then j0 else j1)).zeroExtend 64 <<< 8) ||| (0x1f#64 <<< 16)

private def gInitLane (r j0 j1 : Nat) : Nat → GVal
  | 0 => .rhoDup 0 | 1 => .rhoDup 1 | 2 => .rhoDup 2 | 3 => .rhoDup 3
  | 4 => .val (.v128 (gInitLane4Const r j0 j1)) | 20 => .val (.v128 0x80000000000000008000000000000000#128) | _ => .val (.v128 0#128)

private def gValIsInitLane (r j0 j1 k : Nat) (gv : GVal) : Bool := gv == gInitLane r j0 j1 k

private theorem gValIsInitLane_sound {ctx : GCtx} {r j0 j1 k : Nat} {gv : GVal} {v : Val}
    (hk : k < 25) (hChk : gValIsInitLane r j0 j1 k gv = true) (hm : gv.Matches ctx v) :
    v = .v128 (KeccakNeonDefs.dualLane (shake128InitState ctx.rho (BitVec.ofNat 8 r) (BitVec.ofNat 8 j0))
      (shake128InitState ctx.rho (BitVec.ofNat 8 r) (BitVec.ofNat 8 j1)) k) := by
  rw [gVal_eq_of_beq hChk] at hm; unfold KeccakNeonDefs.dualLane
  rw [SampleNttLoopDefs.shake128InitState_getD _ _ _ hk, SampleNttLoopDefs.shake128InitState_getD _ _ _ hk]
  match k with
  | 0 | 1 | 2 | 3 => dsimp only [gInitLane, GVal.Matches] at hm; rw [hm]; simp
  | 4 => dsimp only [gInitLane, GVal.Matches, gInitLane4Const] at hm; rw [hm]; congr 1
  | 20 => dsimp only [gInitLane, GVal.Matches] at hm; rw [hm]; congr 1; simp only [Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte]; decide +kernel
  | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 21 | 22 | 23 | 24 =>
      dsimp only [gInitLane, GVal.Matches] at hm; rw [hm]; congr 1; simp only [Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte]; decide +kernel
  | _ + 25 => omega

private def gCollectPassGVs (params : List KParamDesc) (args : List GVal) : List GVal :=
  (List.zip params args).foldl (fun acc pa => match pa.1 with | .pass idx => acc.set idx pa.2 | _ => acc) (List.replicate 16 GVal.any)

private def gCheckKeccakParam (checkLane : Nat → GVal → Bool) (outPair : Nat) (passGVs : List GVal) : KParamDesc → GVal → Bool
  | .rcOff, a => a == .val (.int .w64 0#64) | .rcBase, a => a == .ro 19 0 | .abOff off, a => a == .ptr 0 off.toNat
  | .lane k, a => k < 25 && checkLane k a | .pass idx, a => idx < passGVs.length && passGVs.getD idx .any == a && gValNoPair outPair a

private def gCheckKeccakArgs (checkLane : Nat → GVal → Bool) (outPair : Nat) (params : List KParamDesc) (args passGVs : List GVal) : Bool :=
  params.length == args.length && (List.zip params args).all fun pa => gCheckKeccakParam checkLane outPair passGVs pa.1 pa.2

private inductive BTrie (α : Type) where
  | empty
  | node (v : α) (lo hi : BTrie α)

private def BTrie.get {α : Type} (dflt : α) : BTrie α → Nat → α
  | .empty, _ => dflt
  | .node v _ _, 0 => v
  | .node _ lo hi, m + 1 =>
      match Nat.land m 1 with
      | 0 => lo.get dflt (Nat.shiftRight m 1)
      | _ + 1 => hi.get dflt (Nat.shiftRight m 1)

private def BTrie.setAux {α : Type} (dflt : α) : Nat → BTrie α → Nat → α → BTrie α
  | 0, t, _, _ => t
  | _ + 1, .empty, 0, v => .node v .empty .empty
  | _ + 1, .node _ lo hi, 0, v => .node v lo hi
  | fuel + 1, .empty, m + 1, v =>
      match Nat.land m 1 with
      | 0 => .node dflt (setAux dflt fuel .empty (Nat.shiftRight m 1) v) .empty
      | _ + 1 => .node dflt .empty (setAux dflt fuel .empty (Nat.shiftRight m 1) v)
  | fuel + 1, .node cur lo hi, m + 1, v =>
      match Nat.land m 1 with
      | 0 => .node cur (setAux dflt fuel lo (Nat.shiftRight m 1) v) hi
      | _ + 1 => .node cur lo (setAux dflt fuel hi (Nat.shiftRight m 1) v)

private def BTrie.set {α : Type} (dflt : α) (t : BTrie α) (k : Nat) (v : α) : BTrie α :=
  BTrie.setAux dflt (Nat.add k 1) t k v

private def BTrie.setAuxK {α β : Type} (dflt : α) : Nat → BTrie α → Nat → α → (BTrie α → β) → β
  | 0, t, _, _, cont => cont t
  | _ + 1, .empty, 0, v, cont => cont (.node v .empty .empty)
  | _ + 1, .node _ lo hi, 0, v, cont => cont (.node v lo hi)
  | fuel + 1, .empty, m + 1, v, cont =>
      match Nat.land m 1 with
      | 0 => setAuxK dflt fuel .empty (Nat.shiftRight m 1) v fun lo' => cont (.node dflt lo' .empty)
      | _ + 1 => setAuxK dflt fuel .empty (Nat.shiftRight m 1) v fun hi' => cont (.node dflt .empty hi')
  | fuel + 1, .node cur lo hi, m + 1, v, cont =>
      match Nat.land m 1 with
      | 0 => setAuxK dflt fuel lo (Nat.shiftRight m 1) v fun lo' => cont (.node cur lo' hi)
      | _ + 1 => setAuxK dflt fuel hi (Nat.shiftRight m 1) v fun hi' => cont (.node cur lo hi')

private theorem BTrie.setAuxK_eq {α β : Type} (dflt : α) : ∀ (fuel : Nat) (t : BTrie α) (k : Nat) (v : α) (cont : BTrie α → β),
    BTrie.setAuxK dflt fuel t k v cont = cont (BTrie.setAux dflt fuel t k v)
  | 0, _, _, _, _ => rfl
  | _ + 1, .empty, 0, _, _ => rfl
  | _ + 1, .node _ _ _, 0, _, _ => rfl
  | fuel + 1, .empty, m + 1, v, cont => by
      dsimp only [BTrie.setAuxK, BTrie.setAux]; cases Nat.land m 1 <;> exact setAuxK_eq dflt fuel .empty (Nat.shiftRight m 1) v _
  | fuel + 1, .node _ _ _, m + 1, v, cont => by
      dsimp only [BTrie.setAuxK, BTrie.setAux]; cases Nat.land m 1 <;> exact setAuxK_eq dflt fuel _ (Nat.shiftRight m 1) v _

private theorem nat_land1_eq' (n : Nat) : Nat.land n 1 = n % 2 := by simp
private theorem nat_shr1_eq' (n : Nat) : Nat.shiftRight n 1 = n / 2 := by simpa using Nat.shiftRight_eq_div_pow n 1
private theorem nat_shl1_eq' (n : Nat) : Nat.shiftLeft n 1 = 2 * n := by change n <<< 1 = 2 * n; rw [Nat.shiftLeft_eq]; omega
private theorem nat_shl3_eq (n : Nat) : Nat.shiftLeft n 3 = 8 * n := by change n <<< 3 = 8 * n; rw [Nat.shiftLeft_eq]; omega
private theorem nat_shr3_eq (n : Nat) : Nat.shiftRight n 3 = n / 8 := by simpa using Nat.shiftRight_eq_div_pow n 3
private theorem nat_land7_eq (n : Nat) : Nat.land n 7 = n % 8 := by simpa using Nat.and_two_pow_sub_one_eq_mod n 3

private theorem BTrie.get_setAux {α : Type} (dflt : α) : ∀ (fuel : Nat) (t : BTrie α) (k p : Nat) (v : α),
    k < fuel → (BTrie.setAux dflt fuel t k v).get dflt p = if p = k then v else t.get dflt p
  | 0, _, _, _, _, hk => by omega
  | _ + 1, .empty, 0, 0, _, _ => rfl
  | _ + 1, .empty, 0, p + 1, _, _ => by dsimp only [BTrie.setAux, BTrie.get]; simp only [Nat.succ_ne_zero, ↓reduceIte]; cases Nat.land p 1 <;> rfl
  | _ + 1, .node _ _ _, 0, 0, _, _ => rfl
  | _ + 1, .node _ _ _, 0, p + 1, _, _ => by dsimp only [BTrie.setAux, BTrie.get]; simp only [Nat.succ_ne_zero, ↓reduceIte]
  | fuel + 1, t, m + 1, 0, v, _ => by simp only [(Nat.succ_ne_zero m).symm, ↓reduceIte]; cases t <;> (dsimp only [BTrie.setAux]; cases Nat.land m 1 <;> rfl)
  | fuel + 1, t, m + 1, q + 1, v, hk => by
      have hmLt : Nat.shiftRight m 1 < fuel := by rw [nat_shr1_eq']; omega
      have hModM : Nat.land m 1 = m % 2 := nat_land1_eq' m
      have hModQ : Nat.land q 1 = q % 2 := nat_land1_eq' q
      have hDivM : Nat.shiftRight m 1 = m / 2 := nat_shr1_eq' m
      have hDivQ : Nat.shiftRight q 1 = q / 2 := nat_shr1_eq' q
      have hSame : ∀ (c : BTrie α), m % 2 = q % 2 →
          (setAux dflt fuel c (Nat.shiftRight m 1) v).get dflt (Nat.shiftRight q 1) =
            if q + 1 = m + 1 then v else c.get dflt (Nat.shiftRight q 1) := fun c hEq => by
        rw [BTrie.get_setAux dflt fuel c _ _ v hmLt]
        have hIff : Nat.shiftRight q 1 = Nat.shiftRight m 1 ↔ q + 1 = m + 1 := by rw [hDivQ, hDivM]; omega
        simp only [hIff]
      cases hM : Nat.land m 1 with
      | zero => cases hQ : Nat.land q 1 with
          | zero => cases t <;> (dsimp only [BTrie.setAux]; rw [hM]; dsimp only [BTrie.get]; rw [hQ]; exact hSame _ (by omega))
          | succ _ =>
              have hne : q + 1 ≠ m + 1 := by omega
              cases t <;> (dsimp only [BTrie.setAux]; rw [hM]; dsimp only [BTrie.get]; rw [hQ]; simp only [hne, ↓reduceIte])
      | succ _ => cases hQ : Nat.land q 1 with
          | zero =>
              have hne : q + 1 ≠ m + 1 := by omega
              cases t <;> (dsimp only [BTrie.setAux]; rw [hM]; dsimp only [BTrie.get]; rw [hQ]; simp only [hne, ↓reduceIte])
          | succ _ =>
              have hEqMod : m % 2 = q % 2 := by omega
              cases t <;> (dsimp only [BTrie.setAux]; rw [hM]; dsimp only [BTrie.get]; rw [hQ]; exact hSame _ hEqMod)

private theorem BTrie.get_set {α : Type} (dflt : α) (t : BTrie α) (k p : Nat) (v : α) :
    (t.set dflt k v).get dflt p = if p = k then v else t.get dflt p :=
  BTrie.get_setAux dflt (Nat.add k 1) t k p v (Nat.lt_succ_self k)

private inductive GSlotVal | none | w64 (v : GVal) | w128 (v : GVal)
private abbrev GSlotTrie := BTrie GSlotVal

private def forceBTrie {α β : Type} : BTrie α → (BTrie α → β) → β
  | .empty, k => k .empty
  | .node v lo hi, k => forceBTrie lo fun lo' => forceBTrie hi fun hi' => k (.node v lo' hi')

private theorem forceBTrie_eq {α β : Type} : ∀ (t : BTrie α) (k : BTrie α → β), forceBTrie t k = k t
  | .empty, _ => rfl
  | .node _ lo hi, k => by simp only [forceBTrie, forceBTrie_eq]

private def GSlotTrieMatches (ctx : GCtx) (stack : List (BitVec 8)) (t : GSlotTrie) : Prop :=
  ∀ q : Nat, match t.get .none q with
    | .none => True
    | .w64 v => 8 * q + 8 ≤ 34800 ∧ v.Matches ctx (Val.decodeLE .w64 ((stack.drop (8 * q)).take 8))
    | .w128 v => 8 * q + 16 ≤ 34800 ∧ v.Matches ctx (Val.decodeLE .w128 ((stack.drop (8 * q)).take 16))

private def gTrieFilterAux (pred : Nat → GSlotVal → Bool) (step base : Nat) : GSlotTrie → GSlotTrie
  | .empty => .empty
  | .node v lo hi =>
      let v' : GSlotVal := match v with | .none => .none | _ => match pred base v with | true => v | false => .none
      let step2 := Nat.shiftLeft step 1
      let lo' := gTrieFilterAux pred step2 (Nat.add base step) lo
      let hi' := gTrieFilterAux pred step2 (Nat.add base step2) hi
      match v', lo', hi' with
      | .none, .empty, .empty => .empty
      | _, _, _ => .node v' lo' hi'

private theorem gTrieFilterAux_get (pred : Nat → GSlotVal → Bool) :
    ∀ (t : GSlotTrie) (step base k : Nat),
      (gTrieFilterAux pred step base t).get .none k =
        match t.get .none k with | .none => .none | v => if pred (base + step * k) v then v else .none
  | .empty, _, _, _ => rfl
  | .node v lo hi, step, base, k => by
      dsimp only [gTrieFilterAux]
      have hPrune : ∀ (v' : GSlotVal) (l' h' : GSlotTrie),
          (match v', l', h' with | .none, .empty, .empty => BTrie.empty | _, _, _ => BTrie.node v' l' h').get GSlotVal.none k =
            (BTrie.node v' l' h').get GSlotVal.none k := fun v' l' h' => by
        cases v' <;> cases l' <;> cases h' <;> cases k <;> (try rfl); dsimp only [BTrie.get]; cases Nat.land _ 1 <;> rfl
      rw [hPrune]
      cases k with
      | zero => simp only [BTrie.get, Nat.mul_zero, Nat.add_zero]; cases v <;> (try rfl) <;> (dsimp only; cases pred base _ <;> simp)
      | succ m =>
          dsimp only [BTrie.get]
          have hMod := nat_land1_eq' m; have hDiv := nat_shr1_eq' m; have hShl := nat_shl1_eq' step
          cases hM : Nat.land m 1 with
          | zero =>
              rw [gTrieFilterAux_get pred lo (Nat.shiftLeft step 1) (Nat.add base step) (Nat.shiftRight m 1)]
              have hM2 : 2 * (m / 2) = m := by omega
              have hKey : Nat.add base step + Nat.shiftLeft step 1 * Nat.shiftRight m 1 = base + step * (m + 1) := by
                rw [hShl, hDiv]; change base + step + 2 * step * (m / 2) = _
                rw [show 2 * step * (m / 2) = step * (2 * (m / 2)) by rw [Nat.mul_comm 2 step, Nat.mul_assoc], hM2, Nat.mul_add, Nat.mul_one]; omega
              rw [hKey]
          | succ _ =>
              rw [gTrieFilterAux_get pred hi (Nat.shiftLeft step 1) (Nat.add base (Nat.shiftLeft step 1)) (Nat.shiftRight m 1)]
              have hM2 : 2 * (m / 2) + 1 = m := by omega
              have hKey : Nat.add base (Nat.shiftLeft step 1) + Nat.shiftLeft step 1 * Nat.shiftRight m 1 = base + step * (m + 1) := by
                rw [hShl, hDiv]; change base + 2 * step + 2 * step * (m / 2) = _
                rw [show 2 * step * (m / 2) = step * (2 * (m / 2)) by rw [Nat.mul_comm 2 step, Nat.mul_assoc], show m + 1 = 2 * (m / 2) + 2 by omega, Nat.mul_add]; omega
              rw [hKey]

private def gSlotsToBTrieAux : GSlots → GSlotTrie → GSlotTrie
  | [], acc => acc
  | (o, w, v) :: rest, acc =>
      let acc' := match Nat.land o 7 with
        | 0 => match w with
            | .w64 => BTrie.setAuxK .none (Nat.add (Nat.shiftRight o 3) 1) acc (Nat.shiftRight o 3) (.w64 v) id
            | .w128 => BTrie.setAuxK .none (Nat.add (Nat.shiftRight o 3) 1) acc (Nat.shiftRight o 3) (.w128 v) id
            | _ => acc
        | _ + 1 => acc
      gSlotsToBTrieAux rest acc'

private def gSlotsToBTrieK {β : Type} : GSlots → GSlotTrie → (GSlotTrie → β) → β
  | [], acc, cont => cont acc
  | (o, w, v) :: rest, acc, cont =>
      match Nat.land o 7 with
      | 0 => match w with
          | .w64 => forceNat (Nat.shiftRight o 3) fun q => BTrie.setAuxK GSlotVal.none (Nat.add q 1) acc q (.w64 v) fun acc' => gSlotsToBTrieK rest acc' cont
          | .w128 => forceNat (Nat.shiftRight o 3) fun q => BTrie.setAuxK GSlotVal.none (Nat.add q 1) acc q (.w128 v) fun acc' => gSlotsToBTrieK rest acc' cont
          | _ => gSlotsToBTrieK rest acc cont
      | _ + 1 => gSlotsToBTrieK rest acc cont

private theorem gSlotsToBTrieK_eq {β : Type} : ∀ (sl : GSlots) (acc : GSlotTrie) (cont : GSlotTrie → β),
    gSlotsToBTrieK sl acc cont = cont (gSlotsToBTrieAux sl acc)
  | [], _, _ => rfl
  | (o, w, v) :: rest, acc, cont => by
      dsimp only [gSlotsToBTrieK, gSlotsToBTrieAux]
      cases Nat.land o 7 with
      | succ _ => exact gSlotsToBTrieK_eq rest acc cont
      | zero => cases w <;> simp only [forceNat_eq, BTrie.setAuxK_eq, id_eq, gSlotsToBTrieK_eq]

private def gSlotsToBTrie (sl : GSlots) : GSlotTrie := gSlotsToBTrieAux sl .empty

private theorem GSlotTrieMatches_of_gSlotsToBTrieAux {ctx : GCtx} {stack : List (BitVec 8)} :
    ∀ {sl : GSlots} {acc : GSlotTrie}, GSlotTrieMatches ctx stack acc → GSlotsMatches ctx stack sl →
      GSlotTrieMatches ctx stack (gSlotsToBTrieAux sl acc)
  | [], _, hAcc, _ => hAcc
  | (o, w, v) :: rest, acc, hAcc, hSl => by
      have hHead := hSl (o, w, v) List.mem_cons_self
      have hRest : GSlotsMatches ctx stack rest := fun s hs => hSl s (List.mem_cons_of_mem _ hs)
      dsimp only [gSlotsToBTrieAux]
      refine GSlotTrieMatches_of_gSlotsToBTrieAux ?_ hRest
      cases hMod : Nat.land o 7 with
      | succ _ => exact hAcc
      | zero =>
          have ho : 8 * (Nat.shiftRight o 3) = o := by rw [nat_shr3_eq]; have := nat_land7_eq o; omega
          cases w with
          | w64 =>
              intro q; dsimp only; rw [BTrie.setAuxK_eq, id_eq, BTrie.get_setAux GSlotVal.none (Nat.add (Nat.shiftRight o 3) 1) acc (Nat.shiftRight o 3) q (.w64 v) (Nat.lt_succ_self _)]
              by_cases hq : q = Nat.shiftRight o 3
              · subst hq; simp only [↓reduceIte, ho]; exact hHead
              · simp only [hq, ↓reduceIte]; exact hAcc q
          | w128 =>
              intro q; dsimp only; rw [BTrie.setAuxK_eq, id_eq, BTrie.get_setAux GSlotVal.none (Nat.add (Nat.shiftRight o 3) 1) acc (Nat.shiftRight o 3) q (.w128 v) (Nat.lt_succ_self _)]
              by_cases hq : q = Nat.shiftRight o 3
              · subst hq; simp only [↓reduceIte, ho]; exact hHead
              · simp only [hq, ↓reduceIte]; exact hAcc q
          | w8 | w16 | w32 => exact hAcc

private theorem GSlotTrieMatches_of_gSlotsMatches {ctx : GCtx} {stack : List (BitVec 8)} {sl : GSlots}
    (h : GSlotsMatches ctx stack sl) : GSlotTrieMatches ctx stack (gSlotsToBTrie sl) :=
  GSlotTrieMatches_of_gSlotsToBTrieAux (fun _ => trivial) h

private def gTrieSub (sub : GSlots) (sup : GSlotTrie) : Bool :=
  sub.all fun sl => match Nat.land sl.1 7 with
    | 0 => match sl.2.1, sup.get .none (Nat.shiftRight sl.1 3) with
        | .w64, .w64 v => sl.2.2 == v
        | .w128, .w128 v => sl.2.2 == v
        | _, _ => false
    | _ + 1 => false

private theorem GSlotsMatches_of_trieSub {ctx : GCtx} {stack : List (BitVec 8)} {sub : GSlots} {sup : GSlotTrie}
    (hSub : gTrieSub sub sup = true) (hSup : GSlotTrieMatches ctx stack sup) : GSlotsMatches ctx stack sub := fun sl hMem => by
  have h1 := (List.all_eq_true.mp hSub) sl hMem
  cases hMod : Nat.land sl.1 7 with
  | succ _ => rw [hMod] at h1; cases h1
  | zero =>
      rw [hMod] at h1; dsimp only at h1
      have ho : 8 * Nat.shiftRight sl.1 3 = sl.1 := by rw [nat_shr3_eq]; have := nat_land7_eq sl.1; omega
      have hQ := hSup (Nat.shiftRight sl.1 3)
      cases hw : sl.2.1 <;> rw [hw] at h1 <;> cases hg : sup.get .none (Nat.shiftRight sl.1 3) <;> rw [hg] at h1 hQ <;> try cases h1
      · rw [gVal_eq_of_beq h1, ← ho]; exact hQ
      · rw [gVal_eq_of_beq h1, ← ho]; exact hQ

private def gTrieLookup (t : GSlotTrie) (off : Nat) (w : MemW) : GVal :=
  match Nat.land off 7 with
  | 0 =>
      let q := Nat.shiftRight off 3
      match w with
      | .w128 => match t.get .none q with | .w128 v => v | _ => .any
      | .w64 => match t.get .none q with
          | .w64 v => v
          | .w128 (.val (.v128 bv)) => .val (.int .w64 (bv.truncate 64))
          | _ => match q with
              | 0 => .any
              | q' + 1 => match t.get .none q' with
                  | .w128 (.val (.v128 bv)) => .val (.int .w64 ((bv >>> 64).truncate 64))
                  | _ => .any
      | _ => .any
  | _ + 1 => .any

private theorem gTrieLookup_sound {ctx : GCtx} {stack : List (BitVec 8)} {t : GSlotTrie}
    {off : Nat} {w : MemW} (hSl : GSlotTrieMatches ctx stack t) :
    (gTrieLookup t off w).Matches ctx (Val.decodeLE w ((stack.drop off).take w.bytes)) := by
  have hLane : ∀ {baseOff o : Nat} {i : Fin 2} {bv : BitVec 128},
      GVal.Matches ctx (.val (.v128 bv)) (Val.decodeLE .w128 ((stack.drop baseOff).take 16)) → baseOff + 8 * i.val = o →
      Val.decodeLE .w64 ((stack.drop o).take 8) = .int .w64 (AtomSep.Pure.lane64 bv i) := by
    intro baseOff o i bv hM hOff
    dsimp only [GVal.Matches] at hM; rw [ProofLib.Core.V5.val_decodeLE_w128_slice] at hM; cases hM
    rw [ProofLib.Core.V5.val_decodeLE_w64_slice, ← hOff]; congr 1
    exact (AtomSep.Pure.lane64_word128OfBytesLE stack baseOff i.isLt).symm
  dsimp only [gTrieLookup]
  cases hMod : Nat.land off 7 with
  | succ _ => trivial
  | zero =>
      have ho : 8 * Nat.shiftRight off 3 = off := by rw [nat_shr3_eq]; have := nat_land7_eq off; omega
      have hHi : (match Nat.shiftRight off 3 with | 0 => GVal.any | q' + 1 => match t.get GSlotVal.none q' with | .w128 (.val (.v128 bv)) => .val (.int .w64 ((bv >>> 64).truncate 64)) | _ => .any).Matches ctx (Val.decodeLE .w64 ((stack.drop off).take 8)) := by
        cases hq : Nat.shiftRight off 3 with
        | zero => trivial
        | succ q' =>
            dsimp only
            have hQ' := hSl q'
            cases hg' : t.get GSlotVal.none q' with
            | w128 gv => rw [hg'] at hQ'; cases gv with
                | val v0 => cases v0 with
                    | v128 bv => simpa [GVal.Matches, AtomSep.Pure.lane64] using hLane (i := ⟨1, by decide⟩) hQ'.2 (by rw [hq] at ho; omega)
                    | _ => trivial
                | _ => trivial
            | _ => trivial
      cases w with
      | w128 =>
          have hQ := hSl (Nat.shiftRight off 3)
          cases hg : t.get GSlotVal.none (Nat.shiftRight off 3) with
          | w128 v => rw [hg] at hQ; rw [← ho]; exact hQ.2
          | _ => trivial
      | w64 =>
          have hQ := hSl (Nat.shiftRight off 3)
          cases hg : t.get GSlotVal.none (Nat.shiftRight off 3) with
          | w64 v => rw [hg] at hQ; rw [← ho]; exact hQ.2
          | w128 gv =>
              rw [hg] at hQ; cases gv with
              | val v0 => cases v0 with
                  | v128 bv => simpa [GVal.Matches, lane64_0_eq_truncate] using hLane (i := ⟨0, by decide⟩) hQ.2 (by simpa using ho)
                  | _ => exact hHi
              | _ => exact hHi
          | none => exact hHi
      | w8 | w16 | w32 => trivial

private def gForceK {β : Type} (v : GVal) (cont : GVal → β) : β :=
  match v with
  | .any => cont .any
  | .ptr b o => forceNat o fun o' => cont (.ptr b o')
  | .ro s o => forceNat o fun o' => cont (.ro s o')
  | .roPage s o => cont (.roPage s o)
  | .roPageOff s o => cont (.roPageOff s o)
  | .val x => cont (.val x)
  | .rhoVec h => cont (.rhoVec h)
  | .rhoDup k => cont (.rhoDup k)
  | .lane p k => cont (.lane p k)
  | .laneZip h p k1 k2 => cont (.laneZip h p k1 k2)
  | .lane64 h p k => cont (.lane64 h p k)
  | .laneHiZext p k => cont (.laneHiZext p k)
  | .cnt j => cont (.cnt j)
  | .cntSub255 j => cont (.cntSub255 j)
  | .cntEq255 j => cont (.cntEq255 j)
  | .cntNe255 j => cont (.cntNe255 j)
  | .cntGe255 j => cont (.cntGe255 j)
  | .cntGe256 j => cont (.cntGe256 j)
  | .cntLt256 j => cont (.cntLt256 j)
  | .cntClamped j => cont (.cntClamped j)
  | .cntClampedSub256 j => cont (.cntClampedSub256 j)
  | .row => cont .row
  | .rowNext => cont .rowNext

private theorem gForceK_eq {β : Type} (v : GVal) (cont : GVal → β) : gForceK v cont = cont v := by
  cases v <;> simp only [gForceK, forceNat_eq]

private def gSlotValOf (w : MemW) (gv : GVal) : GSlotVal :=
  match gv with
  | .any => .none
  | _ => match w with | .w64 => .w64 gv | .w128 => .w128 gv | _ => .none

private def gTrieClearPrev128 (t : GSlotTrie) (q0 : Nat) : GSlotTrie :=
  match q0 with | 0 => t | q' + 1 => match t.get .none q' with | .w128 _ => t.set .none q' .none | _ => t

private def gTrieClearPrev128K {β : Type} (t : GSlotTrie) (q0 : Nat) (cont : GSlotTrie → β) : β :=
  match q0 with | 0 => cont t | q' + 1 => match t.get .none q' with | .w128 _ => BTrie.setAuxK .none (Nat.add q' 1) t q' .none cont | _ => cont t

private theorem gTrieClearPrev128K_eq {β : Type} (t : GSlotTrie) (q0 : Nat) (cont : GSlotTrie → β) :
    gTrieClearPrev128K t q0 cont = cont (gTrieClearPrev128 t q0) := by
  cases q0 with | zero => rfl | succ q' => dsimp only [gTrieClearPrev128K, gTrieClearPrev128]; cases t.get .none q' <;> simp only [BTrie.setAuxK_eq, BTrie.set]

private def gTrieClearIfSome (t : GSlotTrie) (q : Nat) : GSlotTrie :=
  match t.get .none q with | .none => t | _ => t.set .none q .none

private def gTrieClearIfSomeK {β : Type} (t : GSlotTrie) (q : Nat) (cont : GSlotTrie → β) : β :=
  match t.get .none q with | .none => cont t | _ => BTrie.setAuxK .none (Nat.add q 1) t q .none cont

private theorem gTrieClearIfSomeK_eq {β : Type} (t : GSlotTrie) (q : Nat) (cont : GSlotTrie → β) :
    gTrieClearIfSomeK t q cont = cont (gTrieClearIfSome t q) := by
  dsimp only [gTrieClearIfSomeK, gTrieClearIfSome]; cases t.get .none q <;> simp only [BTrie.setAuxK_eq, BTrie.set]

private def gTrieWrite (t : GSlotTrie) (off : Nat) (w : MemW) (gv : GVal) : GSlotTrie :=
  let q0 := Nat.shiftRight off 3
  let t1 := gTrieClearPrev128 t q0
  match Nat.land off 7 with
  | 0 => match w with
      | .w64 => t1.set .none q0 (gSlotValOf .w64 gv)
      | .w128 => (gTrieClearIfSome t1 (Nat.add q0 1)).set .none q0 (gSlotValOf .w128 gv)
      | _ => gTrieClearIfSome t1 q0
  | _ + 1 => gTrieClearIfSome (gTrieClearIfSome (gTrieClearIfSome t1 q0) (Nat.add q0 1)) (Nat.add q0 2)

private def gTrieWriteK {β : Type} (t : GSlotTrie) (off : Nat) (w : MemW) (gv : GVal) (cont : GSlotTrie → β) : β :=
  forceNat (Nat.shiftRight off 3) fun q0 =>
    gTrieClearPrev128K t q0 fun t1 =>
      match Nat.land off 7 with
      | 0 => match w with
          | .w64 => gForceK gv fun gv' => BTrie.setAuxK .none (Nat.add q0 1) t1 q0 (gSlotValOf .w64 gv') cont
          | .w128 => gForceK gv fun gv' => gTrieClearIfSomeK t1 (Nat.add q0 1) fun t2 =>
              BTrie.setAuxK .none (Nat.add q0 1) t2 q0 (gSlotValOf .w128 gv') cont
          | _ => gTrieClearIfSomeK t1 q0 cont
      | _ + 1 => gTrieClearIfSomeK t1 q0 fun t2 => gTrieClearIfSomeK t2 (Nat.add q0 1) fun t3 => gTrieClearIfSomeK t3 (Nat.add q0 2) cont

private theorem gTrieWriteK_eq {β : Type} (t : GSlotTrie) (off : Nat) (w : MemW) (gv : GVal) (cont : GSlotTrie → β) :
    gTrieWriteK t off w gv cont = cont (gTrieWrite t off w gv) := by
  dsimp only [gTrieWriteK, gTrieWrite]; rw [forceNat_eq, gTrieClearPrev128K_eq]
  cases Nat.land off 7 with
  | succ _ => simp only [gTrieClearIfSomeK_eq]
  | zero => cases w <;> simp only [gForceK_eq, gTrieClearIfSomeK_eq, BTrie.setAuxK_eq, BTrie.set]

private theorem gTrieClearPrev128_get (t : GSlotTrie) (q0 q : Nat) :
    (gTrieClearPrev128 t q0).get .none q =
      if q + 1 = q0 then (match t.get .none q with | .w128 _ => .none | x => x) else t.get .none q := by
  cases q0 with
  | zero => simp [gTrieClearPrev128]
  | succ q' =>
      dsimp only [gTrieClearPrev128]
      cases hg : t.get .none q' with
      | w128 v => rw [BTrie.get_set]; by_cases hq : q = q' <;> simp [hq, hg]
      | _ => by_cases hq : q = q' <;> simp [hq, hg]

private theorem gTrieClearIfSome_get (t : GSlotTrie) (k q : Nat) :
    (gTrieClearIfSome t k).get .none q = if q = k then .none else t.get .none q := by
  dsimp only [gTrieClearIfSome]; cases hg : t.get .none k <;> [ (by_cases hq : q = k <;> simp [hq, hg]); (rw [BTrie.get_set]); (rw [BTrie.get_set]) ]

private theorem gTrieWrite_sound {ctx : GCtx} {stack stack1 : List (BitVec 8)} {t : GSlotTrie}
    {off : Nat} {w : MemW} {gv : GVal} {val : Val}
    (_hLen : stack.length = 34800) (_hLen1 : stack1.length = 34800) (hFit : off + w.bytes ≤ 34800)
    (hNew : (stack1.drop off).take w.bytes = Val.encodeLE w val)
    (hPres : ∀ i < 34800, ¬ (off ≤ i ∧ i < off + w.bytes) → stack1[i]? = stack[i]?)
    (hSl : GSlotTrieMatches ctx stack t)
    (hVal : gv.Matches ctx val) (hTy : gv ≠ .any → val.ty = w.toTy) :
    GSlotTrieMatches ctx stack1 (gTrieWrite t off w gv) := by
  have hKeep : ∀ (q : Nat) (sz : Nat), 8 * q + sz ≤ 34800 → (8 * q + sz ≤ off ∨ off + w.bytes ≤ 8 * q) →
      (stack1.drop (8 * q)).take sz = (stack.drop (8 * q)).take sz := fun q sz hB hD =>
    MlKemV5SymEngine.list_slice_eq_of_getElem? fun i hi1 hi2 => hPres i (by omega) (by omega)
  have hModEq := nat_land7_eq off; have hDivEq := nat_shr3_eq off
  have hWBytes : w.bytes ≤ 16 := by cases w <;> decide
  intro q
  have hPrev : (8 * q + 8 ≤ off ∨ off + w.bytes ≤ 8 * q) →
      (q + 1 ≠ Nat.shiftRight off 3 → 8 * q + 16 ≤ off ∨ off + w.bytes ≤ 8 * q) →
      match (gTrieClearPrev128 t (Nat.shiftRight off 3)).get GSlotVal.none q with
      | .none => True
      | .w64 v => 8 * q + 8 ≤ 34800 ∧ v.Matches ctx (Val.decodeLE .w64 ((stack1.drop (8 * q)).take 8))
      | .w128 v => 8 * q + 16 ≤ 34800 ∧ v.Matches ctx (Val.decodeLE .w128 ((stack1.drop (8 * q)).take 16)) := fun hD8 hD16 => by
    rw [gTrieClearPrev128_get]; have hQ := hSl q
    by_cases hp : q + 1 = Nat.shiftRight off 3
    · simp only [hp, ↓reduceIte]; cases hg : t.get GSlotVal.none q with
      | none | w128 _ => trivial
      | w64 v => rw [hg] at hQ; refine ⟨hQ.1, ?_⟩; rw [hKeep q 8 hQ.1 hD8]; exact hQ.2
    · simp only [hp, ↓reduceIte]; cases hg : t.get GSlotVal.none q with
      | none => trivial
      | w64 v => rw [hg] at hQ; refine ⟨hQ.1, ?_⟩; rw [hKeep q 8 hQ.1 hD8]; exact hQ.2
      | w128 v => rw [hg] at hQ; refine ⟨hQ.1, ?_⟩; rw [hKeep q 16 hQ.1 (hD16 hp)]; exact hQ.2
  dsimp only [gTrieWrite]
  cases hMod : Nat.land off 7 with
  | zero =>
      have ho : 8 * Nat.shiftRight off 3 = off := by rw [hDivEq]; omega
      cases w with
      | w64 =>
          rw [BTrie.get_set]; by_cases hq : q = Nat.shiftRight off 3
          · simp only [hq, ↓reduceIte]; cases gv with
            | any => trivial
            | _ => dsimp only [gSlotValOf]; rw [ho, hNew, Val.decodeLE_encodeLE .w64 (hTy (by intro h; cases h))]; exact ⟨hFit, hVal⟩
          · simp only [hq, ↓reduceIte]; exact hPrev (by dsimp [MemW.bytes]; omega) (fun _ => by dsimp [MemW.bytes]; omega)
      | w128 =>
          rw [BTrie.get_set]; by_cases hq : q = Nat.shiftRight off 3
          · simp only [hq, ↓reduceIte]; cases gv with
            | any => trivial
            | _ => dsimp only [gSlotValOf]; rw [ho, hNew, Val.decodeLE_encodeLE .w128 (hTy (by intro h; cases h))]; exact ⟨hFit, hVal⟩
          · simp only [hq, ↓reduceIte]; rw [gTrieClearIfSome_get]; by_cases hq1 : q = Nat.add (Nat.shiftRight off 3) 1
            · simp only [hq1, ↓reduceIte]
            · simp only [hq1, ↓reduceIte]; exact hPrev (by dsimp [MemW.bytes]; change q ≠ Nat.shiftRight off 3 + 1 at hq1; omega) (fun _ => by dsimp [MemW.bytes]; change q ≠ Nat.shiftRight off 3 + 1 at hq1; omega)
      | w8 | w16 | w32 =>
          rw [gTrieClearIfSome_get]; by_cases hq : q = Nat.shiftRight off 3
          · simp only [hq, ↓reduceIte]
          · simp only [hq, ↓reduceIte]; exact hPrev (by dsimp [MemW.bytes]; omega) (fun _ => by dsimp [MemW.bytes]; omega)
  | succ _ =>
      rw [gTrieClearIfSome_get]; by_cases hq2 : q = Nat.add (Nat.shiftRight off 3) 2; · simp only [hq2, ↓reduceIte]
      simp only [hq2, ↓reduceIte]; rw [gTrieClearIfSome_get]; by_cases hq1 : q = Nat.add (Nat.shiftRight off 3) 1; · simp only [hq1, ↓reduceIte]
      simp only [hq1, ↓reduceIte]; rw [gTrieClearIfSome_get]; by_cases hq0 : q = Nat.shiftRight off 3; · simp only [hq0, ↓reduceIte]
      simp only [hq0, ↓reduceIte]
      change q ≠ Nat.shiftRight off 3 + 2 at hq2; change q ≠ Nat.shiftRight off 3 + 1 at hq1
      exact hPrev (by omega) (fun _ => by omega)

private def gTrieInvKeep (off endOff q : Nat) : GSlotVal → Bool
  | .w64 _ => let o := Nat.shiftLeft q 3; Nat.ble (o + 8) off || Nat.ble endOff o
  | .w128 _ => let o := Nat.shiftLeft q 3; Nat.ble (o + 16) off || Nat.ble endOff o
  | .none => false

private def gTrieInvalidate (t : GSlotTrie) (off len : Nat) : GSlotTrie :=
  gTrieFilterAux (gTrieInvKeep off (Nat.add off len)) 1 0 t

private theorem gTrieInvalidate_updateBytes_sound {ctx : GCtx} {stack val : List (BitVec 8)}
    {t : GSlotTrie} {off : Nat} (hLen : stack.length = 34800) (hEnd : off + val.length ≤ 34800)
    (hSl : GSlotTrieMatches ctx stack t) :
    GSlotTrieMatches ctx (ProofLib.Core.V5.updateBytes stack off val) (gTrieInvalidate t off val.length) := fun q => by
  dsimp only [gTrieInvalidate]; rw [gTrieFilterAux_get]
  have hQ := hSl q
  cases hg : t.get GSlotVal.none q with
  | none => trivial
  | w64 v =>
      rw [hg] at hQ; simp only [Nat.one_mul, Nat.zero_add]
      cases hc : gTrieInvKeep off (Nat.add off val.length) q (.w64 v) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]
      | true =>
          simp only [↓reduceIte]; simp only [gTrieInvKeep, nat_shl3_eq, Bool.or_eq_true, Nat.ble_eq] at hc
          refine ⟨hQ.1, ?_⟩; rw [updateBytes_slice_disjoint (by omega) (by change 8 * q + 8 ≤ off ∨ off + val.length ≤ 8 * q at hc; omega)]; exact hQ.2
  | w128 v =>
      rw [hg] at hQ; simp only [Nat.one_mul, Nat.zero_add]
      cases hc : gTrieInvKeep off (Nat.add off val.length) q (.w128 v) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]
      | true =>
          simp only [↓reduceIte]; simp only [gTrieInvKeep, nat_shl3_eq, Bool.or_eq_true, Nat.ble_eq] at hc
          refine ⟨hQ.1, ?_⟩; rw [updateBytes_slice_disjoint (by omega) (by change 8 * q + 16 ≤ off ∨ off + val.length ≤ 8 * q at hc; omega)]; exact hQ.2

private def gPushK {β : Type} (fe : CEnv GVal) (v : GVal) (cont : CEnv GVal → β) : β :=
  gForceK v fun v' =>
    match fe with
    | .e0 r => cont (.e1 v' r) | .e1 a r => cont (.e2 v' a r) | .e2 a b r => cont (.e3 v' a b r)
    | .e3 a b c r => cont (.e4 v' a b c r) | .e4 a b c d r => cont (.e5 v' a b c d r)
    | .e5 a b c d e r => cont (.e6 v' a b c d e r) | .e6 a b c d e f r => cont (.e7 v' a b c d e f r)
    | .e7 a b c d e f g r => cont (.e0 (.mk v' a b c d e f g :: r))

private theorem gPushK_eq {β : Type} (fe : CEnv GVal) (v : GVal) (cont : CEnv GVal → β) :
    gPushK fe v cont = cont (fe.push v) := by
  dsimp only [gPushK]; rw [gForceK_eq]; cases fe <;> rfl

private def gPushList (fe : CEnv GVal) : List GVal → CEnv GVal
  | [] => fe | v :: vs => gPushList (fe.push v) vs

private def gPushListK {β : Type} (fe : CEnv GVal) : List GVal → (CEnv GVal → β) → β
  | [], cont => cont fe | v :: vs, cont => gPushK fe v fun fe' => gPushListK fe' vs cont

private theorem gPushListK_eq {β : Type} : ∀ (fe : CEnv GVal) (vs : List GVal) (cont : CEnv GVal → β),
    gPushListK fe vs cont = cont (gPushList fe vs)
  | _, [], _ => rfl | fe, v :: vs, cont => by simp only [gPushListK, gPushK_eq, gPushList, gPushListK_eq]

private theorem CEnv.toList_gPushList : ∀ (fe : CEnv GVal) (vs : List GVal),
    (gPushList fe vs).toList = vs.reverse ++ fe.toList
  | _, [] => rfl | fe, v :: vs => by simp [gPushList, CEnv.toList_gPushList, CEnv.toList_push]

private def gOfArgsAux : List GVal → List (Chunk8 GVal) → CEnv GVal
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, acc =>
      gForceK a0 fun b0 => gForceK a1 fun b1 => gForceK a2 fun b2 => gForceK a3 fun b3 =>
      gForceK a4 fun b4 => gForceK a5 fun b5 => gForceK a6 fun b6 => gForceK a7 fun b7 =>
      gOfArgsAux rest (.mk b7 b6 b5 b4 b3 b2 b1 b0 :: acc)
  | [a0, a1, a2, a3, a4, a5, a6], acc =>
      gForceK a0 fun b0 => gForceK a1 fun b1 => gForceK a2 fun b2 => gForceK a3 fun b3 =>
      gForceK a4 fun b4 => gForceK a5 fun b5 => gForceK a6 fun b6 => .e7 b6 b5 b4 b3 b2 b1 b0 acc
  | [a0, a1, a2, a3, a4, a5], acc =>
      gForceK a0 fun b0 => gForceK a1 fun b1 => gForceK a2 fun b2 => gForceK a3 fun b3 =>
      gForceK a4 fun b4 => gForceK a5 fun b5 => .e6 b5 b4 b3 b2 b1 b0 acc
  | [a0, a1, a2, a3, a4], acc =>
      gForceK a0 fun b0 => gForceK a1 fun b1 => gForceK a2 fun b2 => gForceK a3 fun b3 =>
      gForceK a4 fun b4 => .e5 b4 b3 b2 b1 b0 acc
  | [a0, a1, a2, a3], acc => gForceK a0 fun b0 => gForceK a1 fun b1 => gForceK a2 fun b2 => gForceK a3 fun b3 => .e4 b3 b2 b1 b0 acc
  | [a0, a1, a2], acc => gForceK a0 fun b0 => gForceK a1 fun b1 => gForceK a2 fun b2 => .e3 b2 b1 b0 acc
  | [a0, a1], acc => gForceK a0 fun b0 => gForceK a1 fun b1 => .e2 b1 b0 acc
  | [a0], acc => gForceK a0 fun b0 => .e1 b0 acc
  | [], acc => .e0 acc

private theorem gOfArgsAux_toList : ∀ (args : List GVal) (acc : List (Chunk8 GVal)),
    (gOfArgsAux args acc).toList = args.reverse ++ chunkListToList acc
  | [], _ => rfl
  | [_], _ => by simp [gOfArgsAux, gForceK_eq, CEnv.toList]
  | [_, _], _ => by simp [gOfArgsAux, gForceK_eq, CEnv.toList]
  | [_, _, _], _ => by simp [gOfArgsAux, gForceK_eq, CEnv.toList]
  | [_, _, _, _], _ => by simp [gOfArgsAux, gForceK_eq, CEnv.toList]
  | [_, _, _, _, _], _ => by simp [gOfArgsAux, gForceK_eq, CEnv.toList]
  | [_, _, _, _, _, _], _ => by simp [gOfArgsAux, gForceK_eq, CEnv.toList]
  | [_, _, _, _, _, _, _], _ => by simp [gOfArgsAux, gForceK_eq, CEnv.toList]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest, acc => by
      simp only [gOfArgsAux, gForceK_eq, gOfArgsAux_toList, chunkListToList, Chunk8.toList, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

private def gOfArgs (args : List GVal) : CEnv GVal := gOfArgsAux args []
private theorem gOfArgs_toList (args : List GVal) : (gOfArgs args).toList = args.reverse := by
  simp [gOfArgs, gOfArgsAux_toList, chunkListToList]

private def tEvalPure (fe : CEnv GVal) (op : ProofLib.V4.CorePureOp) (av : List VarId) : GVal :=
  match op with
  | .allocaAddr 0 (.ofNat n) => .ptr 0 n
  | .const w v => .val (.int w v)
  | .constBool b => .val (.bool b)
  | .const128 v => .val (.v128 v)
  | .ovf _ _ => .any
  | _ => evalGPureFallback op (av.map fun v => fe.get .any v)

private theorem tEvalPure_eq (fe : CEnv GVal) (op : ProofLib.V4.CorePureOp) (av : List VarId) :
    tEvalPure fe op av = evalGPure false fe.toList op av := by
  have hFn : (fun v => fe.get .any v) = gGetD4 fe.toList := funext fun v => by rw [CEnv.get_eq, gGetD4_eq]
  cases op with
  | allocaAddr aid off => cases aid <;> cases off <;> simp only [tEvalPure, evalGPure, hFn]
  | const _ _ | constBool _ | const128 _ | ovf _ _ => rfl
  | _ => simp only [tEvalPure, evalGPure, hFn]

private def tStepOps : List ProofLib.V4.Op → CEnv GVal → GSlotTrie → Option (CEnv GVal × GSlotTrie)
  | [], fe, sl => some (fe, sl)
  | op :: rest, fe, sl => match op with
      | .pure pop av => gPushK fe (tEvalPure fe pop av) fun fe' => tStepOps rest fe' sl
      | .isaRaw id av => match evalGIsaRaw id (av.map fun v => fe.get .any v) with
          | some outs => gPushListK fe outs fun fe' => tStepOps rest fe' sl
          | none => none
      | .load w av => match fe.get .any av with
          | .ptr 0 off => match Nat.ble (Nat.add off w.bytes) 34800 with
              | true => gPushK fe (gTrieLookup sl off w) fun fe' => tStepOps rest fe' sl
              | false => none
          | .ptr 1 off => match Nat.ble (Nat.add off w.bytes) 3168 with
              | true =>
                  let gv := if memWBeq w .w128 && Nat.beq off 3072 then .rhoVec false
                    else if memWBeq w .w128 && Nat.beq off 3088 then .rhoVec true else .any
                  gPushK fe gv fun fe' => tStepOps rest fe' sl
              | false => none
          | .ro s off => match kyberDecRoExactBytes s with
              | some bs => match Nat.ble (Nat.add off w.bytes) bs.length with
                  | true => gPushK fe (.val (Val.decodeLE w ((bs.drop off).take w.bytes))) fun fe' => tStepOps rest fe' sl
                  | false => none
              | none => none
          | _ => none
      | .store w av vv => match fe.get .any av with
          | .ptr 0 off => match Nat.ble (Nat.add off w.bytes) 34800 with
              | true =>
                  let gv := fe.get .any vv
                  gTrieWriteK sl off w (if gValTyOk w gv then gv else .any) fun sl' => tStepOps rest fe sl'
              | false => none
          | _ => none
      | .call sym cc av =>
          if Nat.beq sym 0 && Nat.beq cc 1 then
            match av with
            | [dstVar, cVar, lenVar] =>
                match fe.get .any dstVar, fe.get .any cVar, fe.get .any lenVar with
                | .ptr 0 off, .val (.int .w64 _), .val (.int .w64 lenBv) =>
                    match Nat.ble (Nat.add off lenBv.toNat) 34800 with
                    | true => gPushK fe (.ptr 0 off) fun fe' => forceBTrie (gTrieInvalidate sl off lenBv.toNat) fun sl' => tStepOps rest fe' sl'
                    | false => none
                | _, _, _ => none
            | _ => none
          else if Nat.beq sym 2 && Nat.beq cc 1 then
            match av with
            | [dstVar, srcVar, lenVar] =>
                match fe.get .any dstVar, fe.get .any srcVar, fe.get .any lenVar with
                | .ptr 0 dOff, .ptr 0 sOff, .val (.int .w64 lenBv) =>
                    match gCanReadWrite 0 sOff lenBv.toNat dOff lenBv.toNat with
                    | true => gPushK fe (.ptr 0 dOff) fun fe' => forceBTrie (gTrieInvalidate sl dOff lenBv.toNat) fun sl' => tStepOps rest fe' sl'
                    | false => none
                | _, _, _ => none
            | _ => none
          else none
      | _ => none

private theorem tStepOps_sound {ctx : GCtx} {ab : AllocaId → BitVec 64} {dqSk : Dfrac} {skBs : List (BitVec 8)}
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0) (hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : ctx.skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (hRhoEq : ctx.rho = (skBs.drop 3072).take 32) (hCnts : ∀ j < 4, ctx.cnts j ≤ 272) :
    ∀ (ops : List ProofLib.V4.Op) (k : List Val → SepProp) (F : SepProp) (fe fe' : CEnv GVal) (sl sl' : GSlotTrie),
      tStepOps ops fe sl = some (fe', sl') →
      (∀ (env' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
        List.Forall₂ (GVal.Matches ctx) fe'.toList env' → GSlotTrieMatches ctx stack' sl' →
        (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗ F) ⊢
          wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) [] env' k) →
      ∀ (env : List Val) (stack : List (BitVec 8)), stack.length = 34800 →
        List.Forall₂ (GVal.Matches ctx) fe.toList env → GSlotTrieMatches ctx stack sl →
        (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ F) ⊢
          wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) ops env k
  | [], _, _, _, _, _, _, hStep, hCont, env, stack, hLen, hEnv, hSl => by cases hStep; exact hCont env stack hLen hEnv hSl
  | op :: rest, k, F, fe, fe', sl, sl', hStep, hCont, env, stack, hLen, hEnv, hSl => by
      have hGetFn : (fun v => fe.get .any v) = gGetD4 fe.toList := funext fun v => by rw [CEnv.get_eq, gGetD4_eq]
      have hCallCont := fun fe1 sl1 (hP : tStepOps rest fe1 sl1 = some (fe', sl')) =>
        tStepOps_sound hAb0 hAlign hAbBound hSkBound hSkLen hRhoEq hCnts rest k F fe1 fe' sl1 sl' hP hCont
      cases op with
      | pure pop av =>
          dsimp only [tStepOps] at hStep; rw [gPushK_eq] at hStep
          have hListM : List.Forall₂ (GVal.Matches ctx) (av.map (gGetD4 fe.toList)) (ProofLib.V4.envGetList env av) := by
            rw [show gGetD4 fe.toList = fun v => fe.toList.getD v .any from funext (gGetD4_eq fe.toList)]; exact gEnvGetList_matches hEnv av
          exact ProofLib.Arm64.V4.wpOps_cons_pure_erased
            (hCallCont _ sl hStep _ stack hLen (by rw [CEnv.toList_push, tEvalPure_eq]; exact .cons (evalGPure_sound false hAb0 hAlign hCnts fe.toList pop av _ hListM) hEnv) hSl)
      | isaRaw id av =>
          dsimp only [tStepOps] at hStep
          cases hEv : evalGIsaRaw id (av.map fun v => fe.get .any v) with
          | none => rw [hEv] at hStep; cases hStep
          | some outs =>
              rw [hEv] at hStep; dsimp only at hStep; rw [gPushListK_eq] at hStep
              have hEv' : evalGIsaRaw id (av.map (gGetD4 fe.toList)) = some outs := by rwa [← hGetFn]
              have hListM : List.Forall₂ (GVal.Matches ctx) (av.map (gGetD4 fe.toList)) (ProofLib.V4.envGetList env av) := by
                rw [show gGetD4 fe.toList = fun v => fe.toList.getD v .any from funext (gGetD4_eq fe.toList)]; exact gEnvGetList_matches hEnv av
              have ⟨⟨eff, timing, retTys, hTab, hLenR⟩, hRel⟩ := evalGIsaRaw_sound (cfg := {}) hListM hEv'
              have hAppM : ∀ {a b c d}, List.Forall₂ (GVal.Matches ctx) a b → List.Forall₂ (GVal.Matches ctx) c d → List.Forall₂ (GVal.Matches ctx) (a ++ c) (b ++ d) := fun h1 h2 => by induction h1 with | nil => exact h2 | cons h _ ih => exact .cons h ih
              exact ProofLib.Arm64.V4.wpOps_cons_isaRaw_erased hTab fun outsV hR hOL =>
                hCallCont _ sl hStep _ stack hLen (by rw [CEnv.toList_gPushList]; exact hAppM (List.forall₂_reverse_iff.mpr (hRel outsV hR (by omega))) hEnv) hSl
      | load w av =>
          dsimp only [tStepOps] at hStep
          cases hA : fe.get .any av with
          | ptr b off =>
              have hG : gGetD4 fe.toList av = .ptr b off := by rw [← hGetFn]; exact hA
              cases b with
              | zero =>
                  simp only [hA] at hStep
                  cases hFit : Nat.ble (Nat.add off w.bytes) 34800 with | false => rw [hFit] at hStep; cases hStep | true =>
                  rw [hFit] at hStep; dsimp only at hStep; rw [gPushK_eq] at hStep
                  have hFit' : off + w.bytes ≤ 34800 := Nat.ble_eq.mp hFit
                  have hAM := gEnvGet_matches hEnv av; rw [← gGetD4_eq, hG] at hAM; dsimp only [GVal.Matches, gBases] at hAM
                  refine Entails.trans (by rw [hAb0]; sep_cancel : _ ⊢ (ptsTo (ab 0) .full stack ∗ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ F))) ?_
                  refine wpOps_flat_load hLen (hAb0 ▸ hAbBound) hFit' (by rw [hAM, hAb0]; rfl) ?_
                  exact Entails.trans (by rw [hAb0]; sep_cancel) (hCallCont _ sl hStep _ stack hLen (by rw [CEnv.toList_push]; exact .cons (gTrieLookup_sound hSl) hEnv) hSl)
              | succ b' => cases b' with
                  | zero =>
                      simp only [hA] at hStep
                      cases hFit : Nat.ble (Nat.add off w.bytes) 3168 with | false => rw [hFit] at hStep; cases hStep | true =>
                      rw [hFit] at hStep; dsimp only at hStep; rw [gPushK_eq] at hStep
                      have hFit' : off + w.bytes ≤ 3168 := Nat.ble_eq.mp hFit
                      have hAM := gEnvGet_matches hEnv av; rw [← CEnv.get_eq, hA] at hAM
                      have hAddr : (ProofLib.V4.envGet env av).as64 = ctx.skPtr + BitVec.ofNat 64 off := by dsimp only [GVal.Matches, gBases] at hAM; rw [hAM]; rfl
                      have hSp := ptsTo_split_slice (base := ctx.skPtr) (dq := dqSk) (bs := skBs) (off := off) (len := w.bytes) (by omega) (by omega)
                      refine Entails.trans (Entails.of_eq (by rw [hSp]; sep_ac_rfl : _ = (ptsTo (ctx.skPtr + BitVec.ofNat 64 off) dqSk ((skBs.drop off).take w.bytes) ∗ (ptsTo ctx.skPtr dqSk (skBs.take off) ∗ ptsTo (ctx.skPtr + BitVec.ofNat 64 (off + w.bytes)) dqSk (skBs.drop (off + w.bytes)) ∗ Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ F))))
                        (ProofLib.Arm64.V4.wpOps_cons_load_erased hAddr (by simp; omega)
                          (Entails.trans (Entails.of_eq (by rw [hSp]; sep_ac_rfl))
                            (hCallCont _ sl hStep _ stack hLen (by
                              rw [CEnv.toList_push]; refine .cons ?_ hEnv; split
                              · rename_i hc; simp only [Bool.and_eq_true, memWBeq_eq_beq, Nat.beq_eq, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩
                                dsimp only [GVal.Matches, Val.decodeLE, MemW.bytes]; simp only [Bool.false_eq_true, ↓reduceIte, List.drop_zero]; rw [hRhoEq, List.take_take, Nat.min_eq_left (by decide)]
                              · split
                                · rename_i hc; simp only [Bool.and_eq_true, memWBeq_eq_beq, Nat.beq_eq, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩
                                  dsimp only [GVal.Matches, Val.decodeLE, MemW.bytes]; simp only [↓reduceIte]; rw [hRhoEq, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by decide)]
                                · trivial) hSl)))
                  | succ _ => simp only [hA] at hStep; cases hStep
          | ro s off =>
              rw [hA] at hStep; dsimp only at hStep
              cases hBS : kyberDecRoExactBytes s with | none => rw [hBS] at hStep; cases hStep | some bs =>
              rw [hBS] at hStep; dsimp only at hStep
              cases hFit : Nat.ble (Nat.add off w.bytes) bs.length with | false => rw [hFit] at hStep; cases hStep | true =>
              rw [hFit] at hStep; dsimp only at hStep; rw [gPushK_eq] at hStep
              have hFit' : off + w.bytes ≤ bs.length := Nat.ble_eq.mp hFit
              have hAM := gEnvGet_matches hEnv av; rw [← CEnv.get_eq, hA] at hAM
              have hAddr : (ProofLib.V4.envGet env av).as64 = kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 off := by dsimp only [GVal.Matches] at hAM; rw [hAM]
              have hDup : Kyber1024LoadedCtx ctx.pl ⊢ (ptsTo (kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 off) .discarded ((bs.drop off).take w.bytes) ∗ Kyber1024LoadedCtx ctx.pl) := by
                conv_lhs => rw [pers_dup (Kyber1024LoadedCtx ctx.pl)]
                exact sepConj_mono (kyberDecRoExact_ptsTo_slice ctx.pl s bs off w.bytes hBS hFit').2 (Entails.refl _)
              refine Entails.trans (sepConj_mono hDup (Entails.refl _))
                (Entails.trans (Entails.of_eq (by sep_ac_rfl : _ = (ptsTo (kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 off) .discarded ((bs.drop off).take w.bytes) ∗ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ F))))
                  (ProofLib.Arm64.V4.wpOps_cons_load_erased hAddr (by simp; omega)
                    (Entails.trans (sepConj_mono (Entails.refl _) (sep_drop_all _)) (by rw [sepConj_emp]; exact hCallCont _ sl hStep _ stack hLen (by rw [CEnv.toList_push]; exact .cons rfl hEnv) hSl))))
          | _ => rw [hA] at hStep; cases hStep
      | store w av vv =>
          dsimp only [tStepOps] at hStep
          cases hA : fe.get .any av with
          | ptr b off =>
              cases b with | succ _ => simp only [hA] at hStep; cases hStep | zero =>
              simp only [hA] at hStep
              cases hFit : Nat.ble (Nat.add off w.bytes) 34800 with | false => rw [hFit] at hStep; cases hStep | true =>
              rw [hFit] at hStep; dsimp only at hStep; rw [gTrieWriteK_eq] at hStep
              have hFit' : off + w.bytes ≤ 34800 := Nat.ble_eq.mp hFit
              have hAM := gEnvGet_matches hEnv av; rw [← CEnv.get_eq, hA] at hAM; dsimp only [GVal.Matches, gBases] at hAM
              have hVM := gEnvGet_matches hEnv vv; rw [← CEnv.get_eq] at hVM
              refine Entails.trans (by rw [hAb0]; sep_cancel : _ ⊢ (ptsTo (ab 0) .full stack ∗ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ F))) ?_
              refine wpOps_flat_store hLen (hAb0 ▸ hAbBound) hFit' (by rw [hAM, hAb0]; rfl) fun stack1 hLen1 hNew hPres => ?_
              refine Entails.trans (by rw [hAb0]; sep_cancel) (hCallCont fe _ hStep env stack1 hLen1 hEnv ?_)
              by_cases hTy : gValTyOk w (fe.get .any vv) = true
              · simp only [hTy, ↓reduceIte]; exact gTrieWrite_sound hLen hLen1 hFit' hNew hPres hSl hVM (fun _ => gValTyOk_sound hVM hTy)
              · simp only [hTy, Bool.false_eq_true, ↓reduceIte]; exact gTrieWrite_sound hLen hLen1 hFit' hNew hPres hSl trivial (fun h => absurd rfl h)
          | _ => rw [hA] at hStep; cases hStep
      | call sym cc av =>
          dsimp only [tStepOps] at hStep
          by_cases hC0 : (Nat.beq sym 0 && Nat.beq cc 1) = true
          · simp only [hC0, ↓reduceIte] at hStep; simp only [Bool.and_eq_true, Nat.beq_eq] at hC0; rcases hC0 with ⟨rfl, rfl⟩
            rcases av with _ | ⟨dstVar, _ | ⟨cVar, _ | ⟨lenVar, _ | _⟩⟩⟩ <;> try cases hStep
            dsimp only at hStep; split at hStep; swap; · cases hStep
            rename_i off cBv lenBv hD hC hL; cases hFit : Nat.ble (Nat.add off lenBv.toNat) 34800 with | false => rw [hFit] at hStep; cases hStep | true =>
            rw [hFit] at hStep; dsimp only at hStep; rw [gPushK_eq, forceBTrie_eq] at hStep
            have hFit' : off + lenBv.toNat ≤ 34800 := Nat.ble_eq.mp hFit
            have hDM := gEnvGet_matches hEnv dstVar; rw [← CEnv.get_eq, hD] at hDM
            have hCM := gEnvGet_matches hEnv cVar; rw [← CEnv.get_eq, hC] at hCM
            have hLM := gEnvGet_matches hEnv lenVar; rw [← CEnv.get_eq, hL] at hLM
            dsimp only [GVal.Matches, gBases] at hDM hCM hLM
            have hArgs : ProofLib.V4.envGetList env [dstVar, cVar, lenVar] = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 off), .int .w64 cBv, .int .w64 (BitVec.ofNat 64 lenBv.toNat)] := by
              simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hDM, hCM, hLM, BitVec.ofNat_toNat, BitVec.setWidth_eq]
            refine Entails.trans (by sep_cancel : _ ⊢ (ptsTo ctx.ab0 .full stack ∗ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ F)))
              (wpOps_call_memset_stack hArgs (Or.inl ⟨rfl, rfl, Or.inr ⟨_, rfl⟩⟩) (by omega) (by omega) (by omega)
                (Entails.trans (by sep_cancel) (hCallCont _ _ hStep _ _ (by rw [updateBytes_length (by simp; omega), hLen])
                  (by rw [CEnv.toList_push]; exact .cons rfl hEnv)
                  (by simpa using gTrieInvalidate_updateBytes_sound (off := off) (val := List.replicate lenBv.toNat (cBv.truncate 8)) hLen (by simp; omega) hSl))))
          · simp only [hC0, Bool.false_eq_true, ↓reduceIte] at hStep
            by_cases hC2 : (Nat.beq sym 2 && Nat.beq cc 1) = true
            · simp only [hC2, ↓reduceIte] at hStep; simp only [Bool.and_eq_true, Nat.beq_eq] at hC2; rcases hC2 with ⟨rfl, rfl⟩
              rcases av with _ | ⟨dstVar, _ | ⟨srcVar, _ | ⟨lenVar, _ | _⟩⟩⟩ <;> try cases hStep
              dsimp only at hStep; split at hStep; swap; · cases hStep
              rename_i dOff sOff lenBv hD hS hL; cases hRW : gCanReadWrite 0 sOff lenBv.toNat dOff lenBv.toNat with | false => rw [hRW] at hStep; cases hStep | true =>
              rw [hRW] at hStep; dsimp only at hStep; rw [gPushK_eq, forceBTrie_eq] at hStep
              simp only [gCanReadWrite, Bool.and_eq_true, Nat.ble_eq, disjointRange_iff] at hRW; rcases hRW with ⟨⟨hS0, hD0⟩, hDisj⟩
              have hDM := gEnvGet_matches hEnv dstVar; rw [← CEnv.get_eq, hD] at hDM
              have hSM := gEnvGet_matches hEnv srcVar; rw [← CEnv.get_eq, hS] at hSM
              have hLM := gEnvGet_matches hEnv lenVar; rw [← CEnv.get_eq, hL] at hLM
              dsimp only [GVal.Matches, gBases] at hDM hSM hLM
              have hArgs : ProofLib.V4.envGetList env [dstVar, srcVar, lenVar] = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 dOff), .int .w64 (ctx.ab0 + BitVec.ofNat 64 sOff), .int .w64 (BitVec.ofNat 64 lenBv.toNat)] := by
                simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hDM, hSM, hLM, BitVec.ofNat_toNat, BitVec.setWidth_eq]
              refine Entails.trans (by sep_cancel : _ ⊢ (ptsTo ctx.ab0 .full stack ∗ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ F)))
                (wpOps_call_memcpy_stack hArgs (Or.inr (Or.inl ⟨rfl, rfl, .full, _, _, rfl⟩)) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (Entails.trans (by sep_cancel) (hCallCont _ _ hStep _ _ (by rw [updateBytes_length (by simp; omega), hLen])
                    (by rw [CEnv.toList_push]; exact .cons rfl hEnv)
                    (by simpa [List.length_take, List.length_drop, hLen, Nat.min_eq_left (by omega : lenBv.toNat ≤ 34800 - sOff)] using gTrieInvalidate_updateBytes_sound (off := dOff) (val := (stack.drop sOff).take lenBv.toNat) hLen (by simp; omega) hSl))))
            · simp only [hC2, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
      | _ => dsimp only [tStepOps] at hStep; cases hStep

private def tRunBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (doneFlags : Option (Nat → Bool)) :
    Nat → BlockId → BlockId → List GVal → GSlotTrie → Option (BlockId × List GVal × GSlotTrie)
  | 0, stopBlk, bid, sargs, sl => match Nat.beq bid stopBlk with | true => some (bid, sargs, sl) | false => none
  | fuel + 1, stopBlk, bid, sargs, sl =>
      match Nat.beq bid stopBlk with
      | true => some (bid, sargs, sl)
      | false => match bt.get? bid with
          | none => none
          | some blk => match Nat.beq sargs.length blk.params.length with
              | false => none
              | true => match tStepOps blk.ops (gOfArgs sargs) sl with
                  | none => none
                  | some (fe', sl') => match gStepTermCore doneFlags (fun v => fe'.get .any v) blk.term with
                      | none => none
                      | some (nb, na) => tRunBt bt doneFlags fuel stopBlk nb na sl'

private def tRun (doneFlags : Option (Nat → Bool)) :
    Nat → BlockId → BlockId → List GVal → GSlotTrie → Option (BlockId × List GVal × GSlotTrie) :=
  tRunBt kyberDecBlocksTree doneFlags

private theorem tRunBt_eq (doneFlags : Option (Nat → Bool)) :
    tRunBt kyberDecBlocksTree doneFlags = tRun doneFlags := rfl

private theorem tRun_sound {ctx : GCtx} {ab : AllocaId → BitVec 64} {dqSk : Dfrac} {skBs : List (BitVec 8)}
    {jump : BlockId → List Val → SepProp} (hStepJ : ∀ bid args, wpPStep (kyberDecDivEnvCtx ctx.pl) ab jump bid args ⊢ jump bid args)
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0) (hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : ctx.skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (hRhoEq : ctx.rho = (skBs.drop 3072).take 32) (hCnts : ∀ j < 4, ctx.cnts j ≤ 272)
    (doneFlags : Option (Nat → Bool)) (hDone : ∀ df, doneFlags = some df → ∀ j < 4, df j = decide (256 ≤ ctx.cnts j)) :
    ∀ (fuel : Nat) (stopBlk bid endBid : BlockId) (sargs endArgs : List GVal) (sl endSl : GSlotTrie) (F : SepProp),
      tRun doneFlags fuel stopBlk bid sargs sl = some (endBid, endArgs, endSl) →
      (∀ (args' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
        List.Forall₂ (GVal.Matches ctx) endArgs args' → GSlotTrieMatches ctx stack' endSl →
        (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗ F) ⊢ jump endBid args') →
      ∀ (args : List Val) (stack : List (BitVec 8)), stack.length = 34800 →
        List.Forall₂ (GVal.Matches ctx) sargs args → GSlotTrieMatches ctx stack sl →
        (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ F) ⊢ jump bid args
  | 0, stopBlk, bid, endBid, sargs, endArgs, sl, endSl, _, hRun, hCont, args, stack, hLen, hArgs, hSl => by
      dsimp only [tRun, tRunBt] at hRun
      cases hEq : Nat.beq bid stopBlk <;> rw [hEq] at hRun
      · cases hRun
      · cases hRun; exact hCont args stack hLen hArgs hSl
  | fuel + 1, stopBlk, bid, endBid, sargs, endArgs, sl, endSl, F, hRun, hCont, args, stack, hLen, hArgs, hSl => by
      dsimp only [tRun, tRunBt] at hRun
      cases hStop : Nat.beq bid stopBlk with
      | true => rw [hStop] at hRun; cases hRun; exact hCont args stack hLen hArgs hSl
      | false =>
          rw [hStop] at hRun; dsimp only at hRun; rw [kyberDecBlocksTree, get?_idxTreeOfList] at hRun
          cases hBlk : mlkemV5KyberDec_l1.blocks[bid]? with | none => rw [hBlk] at hRun; cases hRun | some blk =>
          rw [hBlk] at hRun; dsimp only at hRun
          cases hLenP : Nat.beq sargs.length blk.params.length with | false => rw [hLenP] at hRun; cases hRun | true =>
          rw [hLenP] at hRun; dsimp only at hRun
          cases hOps : tStepOps blk.ops (gOfArgs sargs) sl with | none => rw [hOps] at hRun; cases hRun | some st1 =>
          rcases st1 with ⟨fe', sl'⟩; rw [hOps] at hRun; dsimp only at hRun
          have hFn : (fun v => fe'.get .any v) = (fun v => fe'.toList.getD v .any) := funext fun v => CEnv.get_eq .any fe' v
          rw [hFn] at hRun
          cases hTm : gStepTerm doneFlags blk.term fe'.toList with | none => dsimp only [gStepTerm] at hTm; rw [hTm] at hRun; cases hRun | some nxt =>
          rcases nxt with ⟨nb, na⟩; dsimp only [gStepTerm] at hTm; rw [hTm] at hRun; dsimp only at hRun
          refine Entails.trans ?_ (hStepJ bid args)
          unfold wpPStep ProofLib.V4.wpBlockStep; rw [hBlk]
          change _ ⊢ emp ∗ wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) blk.ops args.reverse _
          rw [emp_sepConj]
          refine tStepOps_sound hAb0 hAlign hAbBound hSkBound hSkLen hRhoEq hCnts blk.ops _ F (gOfArgs sargs) fe' sl sl' hOps ?_
            args.reverse stack hLen (by rw [gOfArgs_toList]; exact List.forall₂_reverse_iff.mpr hArgs) hSl
          intro env' stack' hLen' hEnv' hSl'
          refine ProofLib.Arm64.V4.wpOps_nil_erased ?_
          exact gStepTerm_sound hDone hEnv' hTm fun naV hNaM =>
            tRun_sound hStepJ hAb0 hAlign hAbBound hSkBound hSkLen hRhoEq hCnts doneFlags hDone fuel stopBlk nb endBid na endArgs sl' endSl F hRun hCont naV stack' hLen' hNaM hSl'

private def gCheckKeccakSlots (checkLane : Nat → GVal → Bool) (entrySlots : List (BitVec 64 × Option Nat)) (slots : GSlotTrie) : Bool :=
  entrySlots.all fun p => match p.2 with | none => true | some k => Nat.ble (Nat.add p.1.toNat 16) 34800 && Nat.blt k 25 && checkLane k (gTrieLookup slots p.1.toNat .w128)

private def gKeccakKeepSlot (outPair : Nat) (offs : List Nat) (q : Nat) : GSlotVal → Bool
  | .w64 v => let o := Nat.shiftLeft q 3; gValNoPair outPair v && offs.all fun ko => Nat.ble (o + 8) ko || Nat.ble (ko + 16) o
  | .w128 v => let o := Nat.shiftLeft q 3; gValNoPair outPair v && offs.all fun ko => Nat.ble (o + 16) ko || Nat.ble (ko + 16) o
  | .none => false

private def gApplyKeccakSlots (outPair : Nat) (kSlots : List (BitVec 64 × Option Nat)) (slots : GSlotTrie) : GSlotTrie :=
  let offs := kSlots.map fun p => p.1.toNat
  let t1 := gTrieFilterAux (gKeccakKeepSlot outPair offs) 1 0 slots
  kSlots.foldl (fun acc p => match p.2 with
    | some k => match Nat.land p.1.toNat 7 with
        | 0 => BTrie.setAuxK .none (Nat.add (Nat.shiftRight p.1.toNat 3) 1) acc (Nat.shiftRight p.1.toNat 3) (.w128 (.lane outPair k)) id
        | _ + 1 => acc
    | none => acc) t1

private def gKeccakExitArgs (outPair : Nat) (exitDesc : List KExitDesc) (passGVs : List GVal) : List GVal :=
  exitDesc.map fun | .rcBase => .ro 19 0 | .lane k => .lane outPair k | .pass idx => passGVs.getD idx .any | .abOff off => .ptr 0 off.toNat

private def gCheckKeccakExitPass (outPair : Nat) (exitDesc : List KExitDesc) (passGVs : List GVal) : Bool :=
  exitDesc.all fun | .pass idx => idx < passGVs.length && gValNoPair outPair (passGVs.getD idx .any) | _ => true

private def gExtractPassVals (params : List KParamDesc) (args : List Val) : List Val :=
  (List.zip params args).foldl (fun acc pa => match pa.1 with | .pass idx => acc.set idx pa.2 | _ => acc) (List.replicate 16 (.int .w64 0#64))

private def gPassIndicesNodup : List KParamDesc → List Nat → Bool
  | [], _ => true
  | .pass idx :: rest, seen => idx < 16 && !seen.contains idx && gPassIndicesNodup rest (idx :: seen)
  | _ :: rest, seen => gPassIndicesNodup rest seen

private theorem k1_nd_ok : gPassIndicesNodup k1Cfg.params [] = true := by decide +kernel
private theorem k2_nd_ok : gPassIndicesNodup k2Cfg.params [] = true := by decide +kernel
private theorem k3_nd_ok : gPassIndicesNodup k3Cfg.params [] = true := by decide +kernel
private theorem k4_nd_ok : gPassIndicesNodup k4Cfg.params [] = true := by decide +kernel
private theorem k5_nd_ok : gPassIndicesNodup k5Cfg.params [] = true := by decide +kernel
private theorem k6_nd_ok : gPassIndicesNodup k6Cfg.params [] = true := by decide +kernel
private theorem k7_nd_ok : gPassIndicesNodup k7Cfg.params [] = true := by decide +kernel
private theorem k8_nd_ok : gPassIndicesNodup k8Cfg.params [] = true := by decide +kernel

private theorem list_forall₂_set {α β : Type _} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (i : Nat) {a : α} {b : β} (hab : R a b) : List.Forall₂ R (xs.set i a) (ys.set i b) := by
  induction h generalizing i with
  | nil => simp
  | cons h0 htl ih => cases i with | zero => exact .cons hab htl | succ j => exact .cons h0 (ih j)

private theorem gKeccak_foldl_pass_props {ctx : GCtx} :
    ∀ (ps : List KParamDesc) (gs : List GVal) (vs : List Val) (accG : List GVal) (accV : List Val) (seen : List Nat),
      ps.length = gs.length → List.Forall₂ (GVal.Matches ctx) gs vs → accG.length = 16 → accV.length = 16 →
      List.Forall₂ (GVal.Matches ctx) accG accV → gPassIndicesNodup ps seen = true →
      let resG := (List.zip ps gs).foldl (fun acc pa => match pa.1 with | .pass idx => acc.set idx pa.2 | _ => acc) accG
      let resV := (List.zip ps vs).foldl (fun acc pa => match pa.1 with | .pass idx => acc.set idx pa.2 | _ => acc) accV
      List.Forall₂ (GVal.Matches ctx) resG resV ∧
      (∀ idx ∈ seen, resV.getD idx (.int .w64 0#64) = accV.getD idx (.int .w64 0#64)) ∧
      (∀ k < ps.length, match ps[k]? with | some (.pass idx) => resV.getD idx (.int .w64 0#64) = vs.getD k (.int .w64 0#64) | _ => True)
  | [], _, _, _, _, _, hL, .nil, _, _, hAcc, _ => ⟨hAcc, fun _ _ => rfl, fun _ hk => by simp at hk⟩
  | [], _, _, _, _, _, hL, .cons _ _, _, _, _, _ => by simp at hL
  | _ :: _, _, _, _, _, _, hL, .nil, _, _, _, _ => by simp at hL
  | p :: ps', _ :: gs', _ :: vs', accG, accV, seen, hL, .cons hm0 hmt, hLG, hLV, hAcc, hNd => by
      simp only [List.length_cons, Nat.succ.injEq] at hL
      cases p with
      | pass idx =>
          simp only [gPassIndicesNodup, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hNd
          have ⟨hRM, hPres, hGet⟩ := gKeccak_foldl_pass_props ps' gs' vs' (accG.set idx _) (accV.set idx _) (idx :: seen)
            hL hmt (by simp [hLG]) (by simp [hLV]) (list_forall₂_set hAcc idx hm0) hNd.2
          refine ⟨hRM, fun j hj => ?_, fun k hk => ?_⟩
          · dsimp only [List.zip_cons_cons, List.foldl_cons]; rw [hPres j (List.mem_cons_of_mem idx hj)]
            have hNe : idx ≠ j := fun h => by subst h; rw [List.contains_iff_mem.mpr hj] at hNd; cases hNd.1.2
            simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hNe]
          · cases k with
            | zero => dsimp only [List.getElem?_cons_zero, List.zip_cons_cons, List.foldl_cons]; rw [hPres idx List.mem_cons_self]
                      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega : idx < accV.length), List.getElem?_cons_zero, Option.getD_some]
            | succ k' => simpa using hGet k' (by simp only [List.length_cons] at hk; omega)
      | _ =>
          have ⟨hRM, hPres, hGet⟩ := gKeccak_foldl_pass_props ps' gs' vs' accG accV seen hL hmt hLG hLV hAcc hNd
          exact ⟨hRM, hPres, fun k hk => by cases k with | zero => trivial | succ k' => simpa using hGet k' (by simp only [List.length_cons] at hk; omega)⟩

private theorem gKeccak_extract_passVals {ctx : GCtx} {checkLane : Nat → GVal → Bool} {outPair : Nat} {s0 s1 : KeccakState}
    (hLane : ∀ k gv v, k < 25 → checkLane k gv = true → gv.Matches ctx v → v = .v128 (KeccakNeonDefs.dualLane s0 s1 k))
    {params : List KParamDesc} {sargs : List GVal} {args : List Val}
    (hNd : gPassIndicesNodup params [] = true)
    (hChk : gCheckKeccakArgs checkLane outPair params sargs (gCollectPassGVs params sargs) = true)
    (hArgs : List.Forall₂ (GVal.Matches ctx) sargs args) :
    List.Forall₂ (GVal.Matches ctx) (gCollectPassGVs params sargs) (gExtractPassVals params args) ∧
    args = evalLoopParams ctx.ab0 s0 s1 (ctx.pl.atomAddr keccakRcAtom.id) 0#64 (gExtractPassVals params args) params := by
  simp only [gCheckKeccakArgs, Bool.and_eq_true, beq_iff_eq] at hChk; rcases hChk with ⟨hLenPS, hAllP⟩
  have ⟨hPM, _, hGetP⟩ := gKeccak_foldl_pass_props params sargs args (List.replicate 16 GVal.any) (List.replicate 16 (.int .w64 0#64)) []
    hLenPS hArgs (by simp) (by simp) (List.forall₂_iff_get.mpr ⟨by simp, fun _ _ _ => by simp only [List.get_eq_getElem, List.getElem_replicate]; trivial⟩) hNd
  refine ⟨hPM, ?_⟩
  have hEvalLen : ∀ ps, (evalLoopParams ctx.ab0 s0 s1 (ctx.pl.atomAddr keccakRcAtom.id) 0#64 (gExtractPassVals params args) ps).length = ps.length :=
    fun ps => by induction ps with | nil => rfl | cons p _ ih => cases p <;> simp [evalLoopParams, ih]
  have hEvalGet : ∀ (ps : List KParamDesc) k (hk : k < ps.length),
      (evalLoopParams ctx.ab0 s0 s1 (ctx.pl.atomAddr keccakRcAtom.id) 0#64 (gExtractPassVals params args) ps)[k]'(by rw [hEvalLen]; exact hk) =
      (match ps[k] with
        | .lane l => .v128 (KeccakNeonDefs.dualLane s0 s1 l)
        | .rcBase => .int .w64 (ctx.pl.atomAddr keccakRcAtom.id)
        | .rcOff => .int .w64 0#64
        | .abOff off => .int .w64 (ctx.ab0 + off)
        | .pass idx => (gExtractPassVals params args).getD idx (.int .w64 0#64)) :=
    fun ps => by induction ps with | nil => intro _ hk; simp at hk | cons p _ ih => intro k hk; cases k with | zero => cases p <;> rfl | succ k' => cases p <;> exact ih k' (by simp at hk; omega)
  apply List.ext_getElem (by rw [← hArgs.length_eq, ← hLenPS, hEvalLen])
  intro k hk1 _; have hkP : k < params.length := by have := hArgs.length_eq; omega
  have hZipMem : (params[k], sargs[k]'(by omega)) ∈ List.zip params sargs := List.mem_iff_getElem.mpr ⟨k, by simp [hkP, ← hLenPS], by simp⟩
  have hPOk := (List.all_eq_true.mp hAllP) _ hZipMem
  have hM_k := (List.forall₂_iff_get.mp hArgs).2 k (by omega) hk1
  simp only [List.get_eq_getElem] at hM_k
  rw [hEvalGet params k hkP]
  cases hp : params[k] with
  | rcOff => rw [hp] at hPOk; dsimp only [gCheckKeccakParam] at hPOk; rw [gVal_eq_of_beq hPOk] at hM_k; exact hM_k
  | rcBase => rw [hp] at hPOk; dsimp only [gCheckKeccakParam] at hPOk; rw [gVal_eq_of_beq hPOk] at hM_k; dsimp only [GVal.Matches] at hM_k; rw [hM_k, kyberDecDivSymAddr_19]; simp
  | abOff off => rw [hp] at hPOk; dsimp only [gCheckKeccakParam] at hPOk; rw [gVal_eq_of_beq hPOk] at hM_k; dsimp only [GVal.Matches, gBases] at hM_k; rw [hM_k, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  | lane l => rw [hp] at hPOk; simp only [gCheckKeccakParam, Bool.and_eq_true, decide_eq_true_eq] at hPOk; exact hLane l _ _ hPOk.1 hPOk.2 hM_k
  | pass idx => have hGp := hGetP k hkP; rw [List.getElem?_eq_getElem hkP, hp] at hGp; dsimp only [gExtractPassVals] at hGp ⊢
                rw [hGp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some]

private theorem gKeccak_slots_match {ctx : GCtx} {checkLane : Nat → GVal → Bool} {s0 s1 : KeccakState}
    (hLane : ∀ k gv v, k < 25 → checkLane k gv = true → gv.Matches ctx v → v = .v128 (KeccakNeonDefs.dualLane s0 s1 k))
    {entrySlots : List (BitVec 64 × Option Nat)} {stack : List (BitVec 8)} {slots : GSlotTrie}
    (hLen : stack.length = 34800) (hSl : GSlotTrieMatches ctx stack slots) (hChk : gCheckKeccakSlots checkLane entrySlots slots = true) :
    ∀ off k, (off, some k) ∈ entrySlots → (stack.drop off.toNat).take 16 = leBytes128 (KeccakNeonDefs.dualLane s0 s1 k) := fun off k hMem => by
  have hOk := (List.all_eq_true.mp hChk) (off, some k) hMem; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hOk
  have hOff : off.toNat + 16 ≤ 34800 := hOk.1.1
  have hEq := hLane k _ _ hOk.1.2 hOk.2 (gTrieLookup_sound (off := off.toNat) (w := .w128) hSl)
  dsimp only [Val.decodeLE, MemW.bytes] at hEq; injection hEq with hBv
  rw [← hBv, leBytes128_word128OfBytesLE (by rw [List.length_take, List.length_drop]; omega)]

private theorem gKeccak_exit_matches {ctx : GCtx} {outPair : Nat} {s0' s1' : KeccakState} {passGVs : List GVal} {passVals : List Val}
    (hPM : List.Forall₂ (GVal.Matches ctx) passGVs passVals) (exitDesc : List KExitDesc)
    (hExitPass : gCheckKeccakExitPass outPair exitDesc passGVs = true) :
    List.Forall₂ (GVal.Matches { ctx with st := updatePair ctx.st outPair s0' s1' })
      (gKeccakExitArgs outPair exitDesc passGVs) (evalLoopExitArgs ctx.ab0 s0' s1' (ctx.pl.atomAddr keccakRcAtom.id) passVals exitDesc) := by
  induction exitDesc with
  | nil => exact .nil
  | cons d _ ih =>
      simp only [gCheckKeccakExitPass, List.all_cons, Bool.and_eq_true, gKeccakExitArgs, List.map_cons] at hExitPass ⊢
      cases d with
      | rcBase => exact .cons (by simp only [GVal.Matches, kyberDecDivSymAddr_19, BitVec.add_zero]) (ih hExitPass.2)
      | lane k => exact .cons (by simp only [GVal.Matches, updatePair, beq_self_eq_true, ↓reduceIte, beq_false_of_ne (show 2 * outPair + 1 ≠ 2 * outPair by omega), Bool.false_eq_true]) (ih hExitPass.2)
      | abOff off => exact .cons (by simp only [GVal.Matches, gBases, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (ih hExitPass.2)
      | pass idx =>
          dsimp only [evalLoopExitArgs]
          refine .cons ?_ (ih hExitPass.2)
          have hP := hExitPass.1; simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
          have hLenV := hPM.length_eq.symm; have hM := (List.forall₂_iff_get.mp hPM).2 idx hP.1 (by omega)
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hP.1, List.getElem?_eq_getElem (by omega : idx < passVals.length), Option.getD_some] at hP ⊢
          exact GVal.Matches_updatePair hP.2 hM

private theorem gKeccak_exit_slots_matches {ctx : GCtx} {outPair : Nat} {s0' s1' : KeccakState}
    {kSlots : List (BitVec 64 × Option Nat)} {stack stack' : List (BitVec 8)} {slots : GSlotTrie}
    (_hLen : stack.length = 34800) (_hLen' : stack'.length = 34800) (hSl : GSlotTrieMatches ctx stack slots)
    (hSlotsBound : kSlots.all (fun p => decide (p.1.toNat + 16 ≤ 34800)) = true)
    (hPres : ∀ i < 34800, (∀ p ∈ kSlots, ¬ (p.1.toNat ≤ i ∧ i < p.1.toNat + 16)) → stack'[i]? = stack[i]?)
    (hNew : ∀ off k, (off, some k) ∈ kSlots → (stack'.drop off.toNat).take 16 = leBytes128 (KeccakNeonDefs.dualLane s0' s1' k)) :
    GSlotTrieMatches { ctx with st := updatePair ctx.st outPair s0' s1' } stack' (gApplyKeccakSlots outPair kSlots slots) := by
  let ctx' := { ctx with st := updatePair ctx.st outPair s0' s1' }
  have hBase : GSlotTrieMatches ctx' stack' (gTrieFilterAux (gKeccakKeepSlot outPair (kSlots.map fun p => p.1.toNat)) 1 0 slots) := fun q => by
    rw [gTrieFilterAux_get]; have hQ := hSl q
    cases hg : slots.get GSlotVal.none q with
    | none => trivial
    | w64 v =>
        rw [hg] at hQ; simp only [Nat.one_mul, Nat.zero_add]
        cases hF : gKeccakKeepSlot outPair (kSlots.map fun p => p.1.toNat) q (.w64 v) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]
        | true =>
            simp only [↓reduceIte]; simp only [gKeccakKeepSlot, nat_shl3_eq, Bool.and_eq_true] at hF
            refine ⟨hQ.1, ?_⟩
            rw [MlKemV5SymEngine.list_slice_eq_of_getElem? fun i hi1 hi2 => hPres i (by omega) fun p hp => by
              have hP := (List.all_eq_true.mp hF.2) p.1.toNat (List.mem_map.mpr ⟨p, hp, rfl⟩)
              simp only [Bool.or_eq_true, Nat.ble_eq] at hP; omega]
            exact GVal.Matches_updatePair hF.1 hQ.2
    | w128 v =>
        rw [hg] at hQ; simp only [Nat.one_mul, Nat.zero_add]
        cases hF : gKeccakKeepSlot outPair (kSlots.map fun p => p.1.toNat) q (.w128 v) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]
        | true =>
            simp only [↓reduceIte]; simp only [gKeccakKeepSlot, nat_shl3_eq, Bool.and_eq_true] at hF
            refine ⟨hQ.1, ?_⟩
            rw [MlKemV5SymEngine.list_slice_eq_of_getElem? fun i hi1 hi2 => hPres i (by omega) fun p hp => by
              have hP := (List.all_eq_true.mp hF.2) p.1.toNat (List.mem_map.mpr ⟨p, hp, rfl⟩)
              simp only [Bool.or_eq_true, Nat.ble_eq] at hP; omega]
            exact GVal.Matches_updatePair hF.1 hQ.2
  have hFold : ∀ (ps : List (BitVec 64 × Option Nat)) (acc : GSlotTrie),
      (∀ p ∈ ps, p ∈ kSlots) → GSlotTrieMatches ctx' stack' acc →
      GSlotTrieMatches ctx' stack' (ps.foldl (fun acc p => match p.2 with
        | some k => match Nat.land p.1.toNat 7 with
            | 0 => BTrie.setAuxK .none (Nat.add (Nat.shiftRight p.1.toNat 3) 1) acc (Nat.shiftRight p.1.toNat 3) (.w128 (.lane outPair k)) id
            | _ + 1 => acc
        | none => acc) acc) := by
    intro ps; induction ps with
    | nil => intro acc _ hA; exact hA
    | cons p rest ih =>
        intro acc hSub hA; dsimp only [List.foldl]
        refine ih _ (fun x hx => hSub x (List.mem_cons_of_mem _ hx)) ?_
        cases hp2 : p.2 with
        | none => exact hA
        | some k =>
            cases hMod : Nat.land p.1.toNat 7 with
            | succ _ => exact hA
            | zero =>
                have ho : 8 * Nat.shiftRight p.1.toNat 3 = p.1.toNat := by rw [nat_shr3_eq]; have := nat_land7_eq p.1.toNat; omega
                have hIn : (p.1, some k) ∈ kSlots := by rw [← hp2]; exact hSub p List.mem_cons_self
                have hB := (List.all_eq_true.mp hSlotsBound) (p.1, some k) hIn; simp only [decide_eq_true_eq] at hB
                intro q; dsimp only; rw [BTrie.setAuxK_eq, id_eq, BTrie.get_setAux GSlotVal.none (Nat.add (Nat.shiftRight p.1.toNat 3) 1) acc (Nat.shiftRight p.1.toNat 3) q (.w128 (.lane outPair k)) (Nat.lt_succ_self _)]
                by_cases hq : q = Nat.shiftRight p.1.toNat 3
                · subst hq; simp only [↓reduceIte, ho]; refine ⟨hB, ?_⟩
                  dsimp only [GVal.Matches, ctx']; rw [hNew p.1 k hIn]
                  simp only [updatePair, beq_self_eq_true, ↓reduceIte, beq_false_of_ne (show 2 * outPair + 1 ≠ 2 * outPair by omega), Bool.false_eq_true]
                  exact Val.decodeLE_encodeLE (v := .v128 (KeccakNeonDefs.dualLane s0' s1' k)) .w128 rfl
                · simp only [hq, ↓reduceIte]; exact hA q
  exact hFold kSlots _ (fun _ h => h) hBase

private theorem slotsDisjointIn_le {stkLen : Nat} : ∀ {offs : List Nat},
    KeccakLoopCfg.slotsDisjointIn stkLen offs = true → ∀ o ∈ offs, o + 16 ≤ stkLen
  | [], _ => fun _ h => nomatch h
  | _ :: _, h => fun _ hm => by
      simp only [KeccakLoopCfg.slotsDisjointIn, Bool.and_eq_true, Nat.ble_eq] at h
      cases List.mem_cons.mp hm with
      | inl h1 => subst h1; exact h.1.1
      | inr hR => exact slotsDisjointIn_le h.2 _ hR

private theorem gKeccak_sound {ctx : GCtx} {ab : AllocaId → BitVec 64} {jump : BlockId → List Val → SepProp}
    (hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx ctx.pl) ab jump b vs ⊢ jump b vs) (hAb0 : ab 0 = ctx.ab0)
    {bid exitBid : BlockId} {fuel : Nat} (kcfg : KeccakLoopCfg)
    (hchk : checkKeccak24Flat mlkemV5KyberDec_l1 bid exitBid 34800 kcfg fuel = true)
    (hNd : gPassIndicesNodup kcfg.params [] = true) (checkLane : Nat → GVal → Bool) (outPair : Nat) (s0 s1 : KeccakState)
    (hLane : ∀ k gv v, k < 25 → checkLane k gv = true → gv.Matches ctx v → v = .v128 (KeccakNeonDefs.dualLane s0 s1 k))
    (sargs : List GVal) (slots : GSlotTrie) (F : SepProp)
    (hArgsChk : gCheckKeccakArgs checkLane outPair kcfg.params sargs (gCollectPassGVs kcfg.params sargs) = true)
    (hSlotsChk : gCheckKeccakSlots checkLane kcfg.inSlots slots = true)
    (hExitPass : gCheckKeccakExitPass outPair kcfg.exitArgs (gCollectPassGVs kcfg.params sargs) = true)
    (hCont : ∀ (args' : List Val) (stack' : List (BitVec 8)),
      let ctx' := { ctx with st := updatePair ctx.st outPair (keccakF1600 s0) (keccakF1600 s1) }
      stack'.length = 34800 → List.Forall₂ (GVal.Matches ctx') (gKeccakExitArgs outPair kcfg.exitArgs (gCollectPassGVs kcfg.params sargs)) args' →
      GSlotTrieMatches ctx' stack' (gApplyKeccakSlots outPair kcfg.outSlots slots) →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ F) ⊢ jump exitBid args') :
    ∀ (args : List Val) (stack : List (BitVec 8)), stack.length = 34800 →
      List.Forall₂ (GVal.Matches ctx) sargs args → GSlotTrieMatches ctx stack slots →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ F) ⊢ jump bid args := by
  intro args stack hLen hArgs hSl
  have ⟨hPM, hArgsEq⟩ := gKeccak_extract_passVals hLane hNd hArgsChk hArgs
  have hSlMatch := gKeccak_slots_match hLane hLen hSl hSlotsChk
  have hOffLe : ∀ o ∈ kcfg.slots.map Prod.fst, o + 16 ≤ 34800 :=
    slotsDisjointIn_le (by simp only [checkKeccak24Flat, KeccakLoopCfg.flatValid, Bool.and_eq_true] at hchk; exact hchk.1.2)
  have hSlotsBound : kcfg.outSlots.all (fun p => decide (p.1.toNat + 16 ≤ 34800)) = true :=
    List.all_eq_true.mpr fun p hp => by
      rcases List.mem_map.mp hp with ⟨⟨o, inL, outL⟩, hMem, rfl⟩
      have ho := hOffLe o (List.mem_map.mpr ⟨(o, inL, outL), hMem, rfl⟩)
      simp only [decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o < 2 ^ 64)]; exact ho
  have hDup : Kyber1024LoadedCtx ctx.pl ⊢ (ptsTo (ctx.pl.atomAddr keccakRcAtom.id) .discarded keccakRcAtom.bytes ∗ Kyber1024LoadedCtx ctx.pl) := by
    conv_lhs => rw [pers_dup (Kyber1024LoadedCtx ctx.pl)]
    exact sepConj_mono (Entails.trans (kyberCtx_keccakRc ctx.pl) (AtomSep.ObjLink.roDataAtomLoaded_noRelocs rfl rfl)) (Entails.refl _)
  rw [hArgsEq, ← hAb0]
  refine Entails.trans (sepConj_mono hDup (Entails.refl _))
    (Entails.trans (by sep_cancel : ((ptsTo _ .discarded _ ∗ Kyber1024LoadedCtx ctx.pl) ∗ ptsTo (ab 0) .full stack ∗ F) ⊢
        (ptsTo (ab 0) .full stack ∗ ptsTo _ .discarded _ ∗ (Kyber1024LoadedCtx ctx.pl ∗ F)))
      (jump_keccak24_flat_of_check hStepJ kcfg hchk (by decide) hLen
        (fun p hp k hk => by cases p; dsimp at hk; subst hk; exact hSlMatch _ k hp) fun stack' hLen' hOut hPres => ?_))
  refine Entails.trans (by sep_cancel : (ptsTo (ab 0) .full stack' ∗ ptsTo _ .discarded _ ∗ (Kyber1024LoadedCtx ctx.pl ∗ F)) ⊢
      (ptsTo _ .discarded _ ∗ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo (ab 0) .full stack' ∗ F)))
    (Entails.trans (sepConj_mono (sep_drop_all _) (Entails.refl _)) ?_)
  rw [emp_sepConj, hAb0]
  exact hCont _ stack' hLen' (hAb0 ▸ gKeccak_exit_matches hPM kcfg.exitArgs hExitPass)
    (gKeccak_exit_slots_matches hLen hLen' hSl hSlotsBound
      (fun i _ hNotIn => hPres i fun o ho => by
        rcases List.mem_map.mp ho with ⟨⟨o', inL, outL⟩, hMem, rfl⟩
        have hoLe := hOffLe o' (List.mem_map.mpr ⟨(o', inL, outL), hMem, rfl⟩)
        have hN := hNotIn (BitVec.ofNat 64 o', outL) (List.mem_map.mpr ⟨(o', inL, outL), hMem, rfl⟩)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o' < 2 ^ 64)] at hN; omega)
      (fun off k hk => hOut (off, some k) hk k rfl))

private def gCheckRate21 (pair : Nat) (hi : Bool) (baseOff : Nat) (slots : GSlotTrie) : Bool :=
  Nat.ble (Nat.add baseOff 168) 34800 &&
  (List.range 10).all (fun m => gTrieLookup slots (Nat.add baseOff (Nat.mul 16 m)) .w128 == .laneZip hi pair (Nat.mul 2 m) (Nat.add (Nat.mul 2 m) 1)) &&
  (gTrieLookup slots (Nat.add baseOff 160) .w64 == .lane64 hi pair 20)

private theorem gCheckRate21_sound {ctx : GCtx} {stack : List (BitVec 8)} {slots : GSlotTrie} {pair : Nat} {hi : Bool} {baseOff : Nat}
    (hLen : stack.length = 34800) (hSl : GSlotTrieMatches ctx stack slots) (hChk : gCheckRate21 pair hi baseOff slots = true) :
    (stack.drop baseOff).take 168 = CryptoGames.SHA3.keccakExtractRate 21 (ctx.st (2 * pair + if hi then 1 else 0)) := by
  simp only [gCheckRate21, Bool.and_eq_true, Nat.ble_eq] at hChk; rcases hChk with ⟨⟨hB, h10⟩, h20⟩
  have hB' : baseOff + 168 ≤ 34800 := hB
  apply keccakExtractRate_21_eq_of_slices (by rw [List.length_take, List.length_drop]; omega)
  · intro m hm
    have hLk := gTrieLookup_sound (off := baseOff + 16 * m) (w := .w128) hSl
    have hEqM : gTrieLookup slots (baseOff + 16 * m) .w128 = .laneZip hi pair (2 * m) (2 * m + 1) :=
      gVal_eq_of_beq ((List.all_eq_true.mp h10) m (List.mem_range.mpr hm))
    rw [hEqM] at hLk
    dsimp only [GVal.Matches, Val.decodeLE, MemW.bytes] at hLk; injection hLk with hBv
    rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega), ← hBv,
      leBytes128_word128OfBytesLE (by rw [List.length_take, List.length_drop]; omega)]
  · have hLk := gTrieLookup_sound (off := baseOff + 160) (w := .w64) hSl
    have hEq20 : gTrieLookup slots (baseOff + 160) .w64 = .lane64 hi pair 20 := gVal_eq_of_beq h20
    rw [hEq20] at hLk; dsimp only [GVal.Matches, Val.decodeLE, MemW.bytes] at hLk; injection hLk with _ hBv
    rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega), ← hBv]
    have h := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := (stack.drop (baseOff + 160)).take 8) (off := 0) (by simp; omega)
    simpa [List.take_of_length_le (show ((stack.drop (baseOff + 160)).take 8).length ≤ 8 by simp)] using h.symm

private theorem stack_slice_504_eq {stack : List (BitVec 8)} {base : Nat} {s0 s1 s2 : KeccakState}
    (h0 : (stack.drop base).take 168 = CryptoGames.SHA3.keccakExtractRate 21 s0)
    (h1 : (stack.drop (base + 168)).take 168 = CryptoGames.SHA3.keccakExtractRate 21 s1)
    (h2 : (stack.drop (base + 336)).take 168 = CryptoGames.SHA3.keccakExtractRate 21 s2) :
    (stack.drop base).take 504 = CryptoGames.SHA3.keccakExtractRate 21 s0 ++ CryptoGames.SHA3.keccakExtractRate 21 s1 ++ CryptoGames.SHA3.keccakExtractRate 21 s2 := by
  rw [show (504 : Nat) = 168 + (168 + 168) by rfl, List.take_add, List.drop_drop, Nat.add_comm, List.take_add, List.drop_drop,
    show base + 168 + 168 = base + 336 by omega, ← List.append_assoc, h0, h1, h2]

private def gCheckRejEntryParam (bufBaseOff : Nat) : RLVal → GVal → Bool
  | .j, a => a == .val (.int .w64 0#64) | .laneBufPtr, a => a == .ptr 0 (bufBaseOff + 11)
  | .polyBase0, a => a == .ptr 0 4288 | .cntBase, a => a == .ptr 0 26448
  | .stride544, a => a == .val (.int .w64 544#64) | .pass _, a => gValNoCnt a | _, _ => false

private def gCheckRejEntry (cfg : RejLoopCfg) (isInit : Bool) (aEntry : List GVal) (slots : GSlotTrie) : Bool :=
  aEntry.length == cfg.entryP.length &&
  (List.zip cfg.entryP aEntry).all (fun pa => gCheckRejEntryParam cfg.bufBaseOff pa.1 pa.2) &&
  (List.zip (List.range cfg.entryP.length) cfg.entryP).all (fun ip =>
    match ip.2 with | .pass idx => idx == ip.1 | .laneBufPtr => ip.1 == 1 || ip.1 == 2 | _ => true) &&
  (cfg.exitP == cfg.entryP.take 1 ++ cfg.entryP.drop 3) &&
  (List.range 4).all fun j => gTrieLookup slots (26448 + 8 * j) .w64 == (if isInit then .val (.int .w64 0#64) else .cntClamped j)

private def gRejKeepSlot (q : Nat) : GSlotVal → Bool
  | .w64 v =>
      let o := Nat.shiftLeft q 3
      Nat.ble (o + 8) 28496 && (Nat.ble (o + 8) 4288 || Nat.ble 6464 o) &&
        (Nat.ble (o + 8) 26448 || Nat.ble 26480 o) && gValNoCnt v && gValKeepPair35 v
  | .w128 v =>
      let o := Nat.shiftLeft q 3
      Nat.ble (o + 16) 28496 && (Nat.ble (o + 16) 4288 || Nat.ble 6464 o) &&
        (Nat.ble (o + 16) 26448 || Nat.ble 26480 o) && gValNoCnt v && gValKeepPair35 v
  | .none => false

private def gRejExitSlots (slots : GSlotTrie) : GSlotTrie :=
  let t1 := gTrieFilterAux gRejKeepSlot 1 0 slots
  let t2 := BTrie.setAuxK .none 3307 t1 3306 (.w64 (.cnt 0)) id
  let t3 := BTrie.setAuxK .none 3308 t2 3307 (.w64 (.cnt 1)) id
  let t4 := BTrie.setAuxK .none 3309 t3 3308 (.w64 (.cnt 2)) id
  BTrie.setAuxK .none 3310 t4 3309 (.w64 (.cnt 3)) id

private theorem gRejLoop_sound {ctx : GCtx} {ab : AllocaId → BitVec 64} {jump : BlockId → List Val → SepProp}
    (hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx ctx.pl) ab jump b vs ⊢ jump b vs)
    (hAb0 : ab 0 = ctx.ab0) (hBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (cfg : RejLoopCfg) (hDag : checkRejLoopCfg mlkemV5KyberDec_l1 cfg = true) (isInit : Bool)
    (hCnts0 : ∀ j < 4, (if isInit then 0 else min 256 (ctx.cnts j)) ≤ 272)
    (aEntry : List GVal) (slots : GSlotTrie) (F : SepProp) (hChk : gCheckRejEntry cfg isInit aEntry slots = true)
    (args : List Val) (stack0 : List (BitVec 8)) (hLen0 : stack0.length = 34800)
    (hArgs : List.Forall₂ (GVal.Matches ctx) aEntry args) (hSl0 : GSlotTrieMatches ctx stack0 slots)
    (hCont : ∀ (args' : List Val) (stack' : List (BitVec 8)),
      let cnts' : Nat → Nat := fun j =>
        if j < 4 then rejCountChunks ((stack0.drop (cfg.bufBaseOff + cfg.laneStride * j)).take cfg.laneStride)
          0 cfg.nChunks (if isInit then 0 else min 256 (ctx.cnts j)) else ctx.cnts j
      let ctx' := { ctx with cnts := cnts' }
      stack'.length = 34800 → (∀ j < 4, cnts' j ≤ 272) →
      List.Forall₂ (GVal.Matches ctx') (aEntry.take 1 ++ aEntry.drop 3) args' → GSlotTrieMatches ctx' stack' (gRejExitSlots slots) →
      (ptsTo ctx.ab0 .full stack' ∗ F) ⊢ jump cfg.exitBid args') :
    (ptsTo ctx.ab0 .full stack0 ∗ F) ⊢ jump cfg.entryBid args := by
  simp only [gCheckRejEntry, Bool.and_eq_true, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨hLenAE, hAllP⟩, hPassIdx⟩, hExitPEq⟩, hCntsChk⟩
  have hArgsLen : args.length = cfg.entryP.length := by rw [← hArgs.length_eq, hLenAE]
  have hAt : ∀ k (hkP : k < cfg.entryP.length),
      gCheckRejEntryParam cfg.bufBaseOff cfg.entryP[k] (aEntry[k]'(by omega)) = true ∧
      (match cfg.entryP[k] with | .pass idx => idx == k | .laneBufPtr => k == 1 || k == 2 | _ => true) = true ∧
      (aEntry[k]'(by omega)).Matches ctx (args[k]'(by omega)) := fun k hkP =>
    ⟨(List.all_eq_true.mp hAllP) (cfg.entryP[k], aEntry[k]'(by omega)) (List.mem_iff_getElem.mpr ⟨k, by simp [hkP, hLenAE], by simp⟩),
     (List.all_eq_true.mp hPassIdx) (k, cfg.entryP[k]) (List.mem_iff_getElem.mpr ⟨k, by simp [hkP], by simp⟩),
     (List.forall₂_iff_get.mp hArgs).2 k (by omega) (by omega)⟩
  have hEntryEq : args = cfg.entryP.map (RLVal.denote ctx.ab0 cfg.bufBaseOff cfg.bufBaseOff 0 0 0 cfg.nChunks cfg.laneStride args) := by
    apply List.ext_getElem (by simp [hArgsLen]); intro k hk1 _
    have ⟨hPOk, hIdxEq, hM⟩ := hAt k (by omega); simp only [List.getElem_map]
    cases hp : cfg.entryP[k] with
    | j | laneBufPtr | polyBase0 | cntBase | stride544 => rw [hp] at hPOk; dsimp only [gCheckRejEntryParam] at hPOk; rw [gVal_eq_of_beq hPOk] at hM; exact hM
    | pass idx => rw [hp] at hIdxEq; simp only [beq_iff_eq] at hIdxEq; simp [RLVal.denote, hIdxEq, List.getD_eq_getElem?_getD, hk1]
    | _ => rw [hp] at hPOk; simp [gCheckRejEntryParam] at hPOk
  have hCntSlots0 : ∀ j : Fin 4, Val.decodeLE .w64 ((stack0.drop (26448 + 8 * j.val)).take 8) =
      .int .w64 (BitVec.ofNat 64 (if isInit then 0 else min 256 (ctx.cnts j.val))) := fun j => by
    have hLk := gTrieLookup_sound (off := 26448 + 8 * j.val) (w := .w64) hSl0
    rw [gVal_eq_of_beq ((List.all_eq_true.mp hCntsChk) j.val (List.mem_range.mpr j.isLt))] at hLk
    cases isInit <;> simpa [GVal.Matches] using hLk
  rw [hEntryEq, ← hAb0]
  refine wpJump_rejOuterLoop hStepJ cfg hDag (hAb0.symm ▸ hBound) hLen0
    (fun j : Fin 4 => if isInit then 0 else min 256 (ctx.cnts j.val)) (fun j => hCnts0 j.val j.isLt) hCntSlots0 args F fun stack' hLen' hPres hNewCnts => ?_
  rw [hAb0]
  let cnts' : Nat → Nat := fun j =>
    if j < 4 then rejCountChunks ((stack0.drop (cfg.bufBaseOff + cfg.laneStride * j)).take cfg.laneStride) 0 cfg.nChunks (if isInit then 0 else min 256 (ctx.cnts j)) else ctx.cnts j
  let ctx' := { ctx with cnts := cnts' }
  have hExitArgsM : List.Forall₂ (GVal.Matches ctx') (aEntry.take 1 ++ aEntry.drop 3) (cfg.exitP.map (RLVal.denote ctx.ab0 0 0 0 0 0 0 0 args)) := by
    rw [hExitPEq]
    have hMI : ∀ k (hkP : k < cfg.entryP.length), k ≠ 1 → k ≠ 2 → (aEntry[k]'(by omega)).Matches ctx' (RLVal.denote ctx.ab0 0 0 0 0 0 0 0 args cfg.entryP[k]) := by
      intro k hkP hne1 hne2; have ⟨hPOk, hIdxEq, hM⟩ := hAt k hkP
      cases hp : cfg.entryP[k] with
      | j | stride544 => rw [hp] at hPOk; dsimp only [gCheckRejEntryParam] at hPOk; rw [gVal_eq_of_beq hPOk]; simp [GVal.Matches, RLVal.denote]
      | laneBufPtr => rw [hp] at hIdxEq; simp only [Bool.or_eq_true, beq_iff_eq] at hIdxEq; omega
      | polyBase0 | cntBase => rw [hp] at hPOk; dsimp only [gCheckRejEntryParam] at hPOk; rw [gVal_eq_of_beq hPOk]; simp [GVal.Matches, RLVal.denote, gBases, ctx']
      | pass idx => rw [hp] at hPOk hIdxEq; dsimp only [gCheckRejEntryParam] at hPOk; simp only [beq_iff_eq] at hIdxEq
                    simp only [RLVal.denote, hIdxEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < args.length), Option.getD_some]
                    exact GVal.Matches_updateCnts hPOk hM
      | _ => rw [hp] at hPOk; simp [gCheckRejEntryParam] at hPOk
    refine List.forall₂_iff_get.mpr ⟨by simp [hLenAE], fun i h1 _ => ?_⟩
    simp only [List.get_eq_getElem, List.map_append, List.getElem_append, List.length_take, List.length_map]
    split
    · rename_i hi1
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [show 0 < min 1 cfg.entryP.length by omega, ↓reduceDIte]
      simpa [List.getElem_take, List.getElem_map] using hMI 0 (by omega) (by omega) (by omega)
    · have hIdx : 3 + (i - min 1 cfg.entryP.length) < cfg.entryP.length := by simp [List.length_append, List.length_take, List.length_drop, hLenAE] at h1; omega
      simp only [show ¬ i < min 1 cfg.entryP.length by omega, ↓reduceDIte]
      simpa [List.getElem_drop, List.getElem_map, hLenAE] using hMI (3 + (i - min 1 cfg.entryP.length)) hIdx (by omega) (by omega)
  have hExitSlM : GSlotTrieMatches ctx' stack' (gRejExitSlots slots) := fun q => by
    dsimp only [gRejExitSlots]
    simp only [BTrie.setAuxK_eq, id_eq]
    rw [BTrie.get_setAux GSlotVal.none 3310 _ 3309 q _ (by decide)]; by_cases hq3 : q = 3309; · subst hq3; exact ⟨by decide, by simpa [GVal.Matches, ctx', cnts'] using hNewCnts ⟨3, by decide⟩⟩
    simp only [hq3, ↓reduceIte]; rw [BTrie.get_setAux GSlotVal.none 3309 _ 3308 q _ (by decide)]; by_cases hq2 : q = 3308; · subst hq2; exact ⟨by decide, by simpa [GVal.Matches, ctx', cnts'] using hNewCnts ⟨2, by decide⟩⟩
    simp only [hq2, ↓reduceIte]; rw [BTrie.get_setAux GSlotVal.none 3308 _ 3307 q _ (by decide)]; by_cases hq1 : q = 3307; · subst hq1; exact ⟨by decide, by simpa [GVal.Matches, ctx', cnts'] using hNewCnts ⟨1, by decide⟩⟩
    simp only [hq1, ↓reduceIte]; rw [BTrie.get_setAux GSlotVal.none 3307 _ 3306 q _ (by decide)]; by_cases hq0 : q = 3306; · subst hq0; exact ⟨by decide, by simpa [GVal.Matches, ctx', cnts'] using hNewCnts ⟨0, by decide⟩⟩
    simp only [hq0, ↓reduceIte]; rw [gTrieFilterAux_get]; have hQ := hSl0 q
    cases hg : slots.get .none q with
    | none => trivial
    | w64 v =>
        rw [hg] at hQ; simp only [Nat.one_mul, Nat.zero_add]
        cases hK : gRejKeepSlot q (.w64 v) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]
        | true =>
            simp only [↓reduceIte]
            simp only [gRejKeepSlot, nat_shl3_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hK
            refine ⟨hQ.1, ?_⟩
            rw [MlKemV5SymEngine.list_slice_eq_of_getElem? fun i hi1 hi2 => hPres i (by omega) (by omega) (by omega)]
            exact GVal.Matches_updateCnts hK.1.2 hQ.2
    | w128 v =>
        rw [hg] at hQ; simp only [Nat.one_mul, Nat.zero_add]
        cases hK : gRejKeepSlot q (.w128 v) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]
        | true =>
            simp only [↓reduceIte]
            simp only [gRejKeepSlot, nat_shl3_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hK
            refine ⟨hQ.1, ?_⟩
            rw [MlKemV5SymEngine.list_slice_eq_of_getElem? fun i hi1 hi2 => hPres i (by omega) (by omega) (by omega)]
            exact GVal.Matches_updateCnts hK.1.2 hQ.2
  exact hCont _ stack' hLen' (fun j hj => by simp only [hj, ↓reduceIte]; exact rejCountChunks_le_272 _ cfg.nChunks 0 _ (hCnts0 j hj)) hExitArgsM hExitSlM

/-! ## Section 4g: Reflective Row/Refill Traces & `kyberDecDiv_wp_main` -/

private def maskFn (m j : Nat) : Bool := (m >>> j) % 2 == 1
private def cntsMask (cnts : Nat → Nat) : Nat :=
  (if 256 ≤ cnts 0 then 1 else 0) + (if 256 ≤ cnts 1 then 2 else 0) + (if 256 ≤ cnts 2 then 4 else 0) + (if 256 ≤ cnts 3 then 8 else 0)

private theorem maskFn_cntsMask (cnts : Nat → Nat) : ∀ j < 4, maskFn (cntsMask cnts) j = decide (256 ≤ cnts j) := fun j hj => by
  dsimp only [maskFn, cntsMask]
  by_cases h0 : 256 ≤ cnts 0 <;> by_cases h1 : 256 ≤ cnts 1 <;> by_cases h2 : 256 ≤ cnts 2 <;> by_cases h3 : 256 ≤ cnts 3 <;>
    (match j with | 0 | 1 | 2 | 3 => simp [h0, h1, h2, h3] | _ + 4 => omega)

private theorem cntsMask_lt_15 {cnts : Nat → Nat} (h : ∃ j < 4, cnts j < 256) : cntsMask cnts < 15 := by
  rcases h with ⟨j, hj, hlt⟩; dsimp only [cntsMask]
  by_cases h0 : 256 ≤ cnts 0 <;> by_cases h1 : 256 ≤ cnts 1 <;> by_cases h2 : 256 ≤ cnts 2 <;> by_cases h3 : 256 ≤ cnts 3 <;>
    simp only [h0, h1, h2, h3, ↓reduceIte] <;> (try omega)
  match j with | 0 | 1 | 2 | 3 => omega | _ + 4 => omega

private def rowAbsSt (rho : List (BitVec 8)) (r j : Nat) : KeccakState := CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (seed34 rho r j)

private def rowRefillSt (rho : List (BitVec 8)) (r extra : Nat) : Nat → KeccakState
  | 6 => CryptoGames.SHA3.keccakPermuteN (extra + 2) (rowAbsSt rho r 0)
  | 7 => CryptoGames.SHA3.keccakPermuteN (extra + 2) (rowAbsSt rho r 1)
  | 10 => CryptoGames.SHA3.keccakPermuteN (extra + 2) (rowAbsSt rho r 2)
  | 11 => CryptoGames.SHA3.keccakPermuteN (extra + 2) (rowAbsSt rho r 3)
  | _ => Array.replicate 25 0#64

private theorem GVal.Matches_st_agree_35 {ctx ctx' : GCtx}
    (hPl : ctx'.pl = ctx.pl) (hAb : ctx'.ab0 = ctx.ab0) (hSk : ctx'.skPtr = ctx.skPtr) (hCt : ctx'.ctPtr = ctx.ctPtr)
    (hRho : ctx'.rho = ctx.rho) (hCnts : ctx'.cnts = ctx.cnts) (hRow : ctx'.row = ctx.row)
    (h6 : ctx'.st 6 = ctx.st 6) (h7 : ctx'.st 7 = ctx.st 7) (h10 : ctx'.st 10 = ctx.st 10) (h11 : ctx'.st 11 = ctx.st 11)
    {gv : GVal} {v : Val} (hK : gValKeepPair35 gv = true) (hm : gv.Matches ctx v) : gv.Matches ctx' v := by
  rcases ctx with ⟨pl0, ab0, sk0, ct0, rho0, st0, cnts0, row0⟩; rcases ctx' with ⟨pl1, ab1, sk1, ct1, rho1, st1, cnts1, row1⟩
  dsimp only at hPl hAb hSk hCt hRho hCnts hRow h6 h7 h10 h11
  subst hPl; subst hAb; subst hSk; subst hCt; subst hRho; subst hCnts; subst hRow
  cases gv with
  | lane q _ =>
      simp only [gValKeepPair35, Bool.or_eq_true, beq_iff_eq] at hK
      rcases hK with rfl | rfl <;> dsimp only [GVal.Matches] at hm ⊢
      · rw [show st1 (2 * 3) = st0 (2 * 3) from h6, show st1 (2 * 3 + 1) = st0 (2 * 3 + 1) from h7]; exact hm
      · rw [show st1 (2 * 5) = st0 (2 * 5) from h10, show st1 (2 * 5 + 1) = st0 (2 * 5 + 1) from h11]; exact hm
  | laneHiZext q _ =>
      simp only [gValKeepPair35, Bool.or_eq_true, beq_iff_eq] at hK
      rcases hK with rfl | rfl <;> dsimp only [GVal.Matches] at hm ⊢
      · rw [show st1 (2 * 3 + 1) = st0 (2 * 3 + 1) from h7]; exact hm
      · rw [show st1 (2 * 5 + 1) = st0 (2 * 5 + 1) from h11]; exact hm
  | laneZip hi q _ _ | lane64 hi q _ =>
      simp only [gValKeepPair35, Bool.or_eq_true, beq_iff_eq] at hK
      rcases hK with rfl | rfl
      · cases hi <;> dsimp only [GVal.Matches] at hm ⊢
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢; rw [show st1 (2 * 3) = st0 (2 * 3) from h6]; exact hm
        · simp only [↓reduceIte] at hm ⊢; rw [show st1 (2 * 3 + 1) = st0 (2 * 3 + 1) from h7]; exact hm
      · cases hi <;> dsimp only [GVal.Matches] at hm ⊢
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢; rw [show st1 (2 * 5) = st0 (2 * 5) from h10]; exact hm
        · simp only [↓reduceIte] at hm ⊢; rw [show st1 (2 * 5 + 1) = st0 (2 * 5 + 1) from h11]; exact hm
  | _ => exact hm

private theorem GSlotTrieMatches_st_agree_35 {ctx ctx' : GCtx}
    (hPl : ctx'.pl = ctx.pl) (hAb : ctx'.ab0 = ctx.ab0) (hSk : ctx'.skPtr = ctx.skPtr) (hCt : ctx'.ctPtr = ctx.ctPtr)
    (hRho : ctx'.rho = ctx.rho) (hCnts : ctx'.cnts = ctx.cnts) (hRow : ctx'.row = ctx.row)
    (h6 : ctx'.st 6 = ctx.st 6) (h7 : ctx'.st 7 = ctx.st 7) (h10 : ctx'.st 10 = ctx.st 10) (h11 : ctx'.st 11 = ctx.st 11)
    {stack : List (BitVec 8)} {slots : GSlotTrie}
    (hK : ∀ q, match slots.get .none q with | .none => True | .w64 v | .w128 v => gValKeepPair35 v = true)
    (hSl : GSlotTrieMatches ctx stack slots) : GSlotTrieMatches ctx' stack slots := fun q => by
  have hQ := hSl q; have hKq := hK q
  cases hg : slots.get .none q with
  | none => trivial
  | w64 v => rw [hg] at hQ hKq; exact ⟨hQ.1, GVal.Matches_st_agree_35 hPl hAb hSk hCt hRho hCnts hRow h6 h7 h10 h11 hKq hQ.2⟩
  | w128 v => rw [hg] at hQ hKq; exact ⟨hQ.1, GVal.Matches_st_agree_35 hPl hAb hSk hCt hRho hCnts hRow h6 h7 h10 h11 hKq hQ.2⟩

private theorem gRejExitSlots_keepPair35 (slots : GSlotTrie) :
    ∀ q, match (gRejExitSlots slots).get .none q with | .none => True | .w64 v | .w128 v => gValKeepPair35 v = true := fun q => by
  dsimp only [gRejExitSlots]; simp only [BTrie.setAuxK_eq, id_eq]
  rw [BTrie.get_setAux GSlotVal.none 3310 _ 3309 q _ (by decide)]; by_cases hq3 : q = 3309; · subst hq3; rfl
  simp only [hq3, ↓reduceIte]; rw [BTrie.get_setAux GSlotVal.none 3309 _ 3308 q _ (by decide)]; by_cases hq2 : q = 3308; · subst hq2; rfl
  simp only [hq2, ↓reduceIte]; rw [BTrie.get_setAux GSlotVal.none 3308 _ 3307 q _ (by decide)]; by_cases hq1 : q = 3307; · subst hq1; rfl
  simp only [hq1, ↓reduceIte]; rw [BTrie.get_setAux GSlotVal.none 3307 _ 3306 q _ (by decide)]; by_cases hq0 : q = 3306; · subst hq0; rfl
  simp only [hq0, ↓reduceIte]; rw [gTrieFilterAux_get]
  cases slots.get .none q with
  | none => trivial
  | w64 v =>
      simp only [Nat.one_mul, Nat.zero_add]
      cases hK : gRejKeepSlot q (.w64 v) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]
      | true => simp only [↓reduceIte]; simp only [gRejKeepSlot, Bool.and_eq_true] at hK; exact hK.2
  | w128 v =>
      simp only [Nat.one_mul, Nat.zero_add]
      cases hK : gRejKeepSlot q (.w128 v) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]
      | true => simp only [↓reduceIte]; simp only [gRejKeepSlot, Bool.and_eq_true] at hK; exact hK.2

private def gStepKeccak (checkLane : Nat → GVal → Bool) (outPair : Nat) (kcfg : KeccakLoopCfg) (a : List GVal) (sl : GSlotTrie) : Option (List GVal × GSlotTrie) :=
  let passGVs := gCollectPassGVs kcfg.params a
  if gCheckKeccakArgs checkLane outPair kcfg.params a passGVs && gCheckKeccakSlots checkLane kcfg.inSlots sl &&
     gCheckKeccakExitPass outPair kcfg.exitArgs passGVs
  then some (gKeccakExitArgs outPair kcfg.exitArgs passGVs, gApplyKeccakSlots outPair kcfg.outSlots sl) else none

private def gCheckInit12Blocks (sl128 : GSlotTrie) : Bool :=
  gCheckRate21 0 false 30576 sl128 && gCheckRate21 0 true 31080 sl128 && gCheckRate21 1 false 31584 sl128 && gCheckRate21 1 true 32088 sl128 &&
  gCheckRate21 2 false 30744 sl128 && gCheckRate21 2 true 31248 sl128 && gCheckRate21 3 false 30912 sl128 && gCheckRate21 3 true 31416 sl128 &&
  gCheckRate21 4 false 31752 sl128 && gCheckRate21 4 true 32256 sl128 && gCheckRate21 5 false 31920 sl128 && gCheckRate21 5 true 32424 sl128

private def gCheckRefill4Blocks (sl187 : GSlotTrie) : Bool :=
  gCheckRate21 3 false 28496 sl187 && gCheckRate21 3 true 28664 sl187 && gCheckRate21 5 false 28832 sl187 && gCheckRate21 5 true 29000 sl187

private def gRunExpect (df : Option (Nat → Bool)) (fuel : Nat) (stopBlk bid : BlockId) (a : List GVal) (sl : GSlotTrie) : Option (List GVal × GSlotTrie) :=
  match tRun df fuel stopBlk bid a sl with | some (b, a', sl') => if Nat.beq b stopBlk then some (a', sl') else none | none => none

private theorem gRunExpect_to_tRun {df : Option (Nat → Bool)} {fuel : Nat} {stopBlk bid : BlockId} {a a' : List GVal} {sl sl' : GSlotTrie}
    (h : gRunExpect df fuel stopBlk bid a sl = some (a', sl')) : tRun df fuel stopBlk bid a sl = some (stopBlk, a', sl') := by
  unfold gRunExpect at h
  cases hr : tRun df fuel stopBlk bid a sl with | none => simp [hr] at h | some r =>
  rcases r with ⟨b, a1, sl1⟩; simp only [hr] at h; split at h; swap; · cases h
  rename_i hEq; simp only [Nat.beq_eq] at hEq; subst hEq; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl

private abbrev mkGCtx (pl : LinkPlacement) (ab0 skPtr : BitVec 64) (skBs : List (BitVec 8)) (st : Nat → KeccakState) (cnts : Nat → Nat) (r : Nat := 0) : GCtx :=
  { pl := pl, ab0 := ab0, skPtr := skPtr, rho := (skBs.drop 3072).take 32, st := st, cnts := cnts, row := r }

private def gRunRowPre (r : Nat) (a90 : List GVal) (sl90 : GSlotTrie) : Option (List GVal × GSlotTrie) := do
  let (a91, sl91) ← gRunExpect none 20 91 90 a90 sl90
  let (a95, sl95) ← gStepKeccak (gValIsInitLane r 0 1) 0 k1Cfg a91 sl91
  let (a96, sl96) ← gRunExpect none 20 96 95 a95 sl95
  gStepKeccak (gValIsInitLane r 2 3) 1 k2Cfg a96 sl96

private def gRunRowPost1 (a99 : List GVal) (sl99 : GSlotTrie) : Option (List GVal × GSlotTrie) := do
  let (a100, sl100) ← gRunExpect none 20 100 99 a99 sl99
  let (a104, sl104) ← gStepKeccak (fun k gv => gv == .lane 0 k) 2 k3Cfg a100 sl100
  let (a105, sl105) ← gRunExpect none 20 105 104 a104 sl104
  gStepKeccak (fun k gv => gv == .lane 2 k) 3 k4Cfg a105 sl105

private def gRunRowPost2 (a109 : List GVal) (sl109 : GSlotTrie) : Option (List GVal × GSlotTrie) := do
  let (a110, sl110) ← gRunExpect none 20 110 109 a109 sl109
  let (a114, sl114) ← gStepKeccak (fun k gv => gv == .lane 1 k) 4 k5Cfg a110 sl110
  let (a115, sl115) ← gRunExpect none 20 115 114 a114 sl114
  gStepKeccak (fun k gv => gv == .lane 4 k) 5 k6Cfg a115 sl115

private def gRunRowPost3 (a119 : List GVal) (sl119 : GSlotTrie) : Option (List GVal × GSlotTrie) := do
  let (a128, sl128) ← gRunExpect none 30 128 119 a119 sl119
  if gCheckInit12Blocks sl128 && gCheckRejEntry initRejLoopCfg true a128 sl128 && (a128.take 1 ++ a128.drop 3).all gValKeepPair35
  then some (a128.take 1 ++ a128.drop 3, gRejExitSlots sl128) else none

private def gRunRefillBody (a173 : List GVal) (sl173 : GSlotTrie) : Option (List GVal × GSlotTrie) := do
  let (a174, sl174) ← gRunExpect none 20 174 173 a173 sl173
  let (a178, sl178) ← gStepKeccak (fun k gv => gv == .lane 3 k) 3 k7Cfg a174 sl174
  let (a180, sl180) ← gRunExpect none 20 180 178 a178 sl178
  let (a184, sl184) ← gStepKeccak (fun k gv => gv == .lane 5 k) 5 k8Cfg a180 sl180
  let (a187, sl187) ← gRunExpect none 20 187 184 a184 sl184
  if gCheckRefill4Blocks sl187 && gCheckRejEntry refillRejLoopCfg false a187 sl187 && (a187.take 1 ++ a187.drop 3).all gValKeepPair35
  then some (a187.take 1 ++ a187.drop 3, gRejExitSlots sl187) else none

private def gCheckAll15To173 (fromBid : BlockId) (aFrom : List GVal) (slFrom : GSlotTrie) (a173 : List GVal) (sl173 : List GSlot) : Bool :=
  (List.range 15).all fun m => match gRunExpect (some (maskFn m)) 20 173 fromBid aFrom slFrom with
    | some (aM, slM) => (a173 == aM) && gTrieSub sl173 slM | none => false

private def gCheckDoneSeg (toBid fromBid : BlockId) (aFrom : List GVal) (slFrom : GSlots) (aTo : List GVal) (slTo : List GSlot) : Bool :=
  match gRunExpect (some fun _ => true) 30 toBid fromBid aFrom (gSlotsToBTrie slFrom) with
  | some (aN, slN) => (aTo == aN) && gTrieSub slTo slN | none => false

private theorem gCheckDoneSeg_spec {toBid fromBid : BlockId} {aFrom aTo : List GVal} {slFrom : GSlots} {slTo : List GSlot}
    (h : gCheckDoneSeg toBid fromBid aFrom slFrom aTo slTo = true) :
    ∃ slN, gRunExpect (some fun _ => true) 30 toBid fromBid aFrom (gSlotsToBTrie slFrom) = some (aTo, slN) ∧ gTrieSub slTo slN = true := by
  dsimp only [gCheckDoneSeg] at h
  cases hR : gRunExpect (some fun _ => true) 30 toBid fromBid aFrom (gSlotsToBTrie slFrom) with
  | none => rw [hR] at h; cases h
  | some res =>
      rcases res with ⟨aN, slN⟩; rw [hR] at h; simp only [Bool.and_eq_true] at h
      have hEq := gValList_eq_of_beq h.1; subst hEq; exact ⟨slN, rfl, h.2⟩

private def rowA90 (r : Nat) : List GVal :=
  [.val (.int .w64 (BitVec.ofNat 64 r)), .ro 19 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 28507, .ptr 0 28496,
   .ptr 0 34864, .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64)]

private def rowSl90 : List GSlot :=
  [(176, .w128, .val (.v128 73786976294838206464#128)), (192, .w128, .val (.v128 2032384#128)),
   (208, .w128, .val (.v128 2032128#128)), (224, .w128, .val (.v128 2031872#128)),
   (304, .w128, .val (.v128 340282366920938463463374607431751434495#128)),
   (336, .w128, .rhoDup 2), (320, .w128, .rhoDup 3), (368, .w128, .rhoDup 0), (352, .w128, .rhoDup 1),
   (256, .w64, .ptr 0 30587), (248, .w64, .ptr 0 28507), (264, .w64, .ptr 0 30840)]

private def rowA99Sym : List GVal :=
  [.ro 19 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 28507, .ptr 0 28496, .ptr 0 34864, .row, .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64),
   .lane 1 3, .lane 1 17, .lane 1 0, .lane 1 18, .lane 1 14, .lane 1 20, .lane 1 19, .lane 1 23, .lane 1 6, .lane 1 15, .lane 1 13,
   .lane 1 16, .lane 1 5, .lane 1 8, .lane 1 24, .lane 1 21, .lane 1 2, .lane 1 12, .lane 1 22, .lane 1 11, .lane 1 10]

private def rowSl99 : List GSlot :=
  [(1568, .w128, .lane 1 7), (1600, .w128, .lane 1 9), (1984, .w128, .lane 1 4), (1552, .w128, .lane 1 1),
   (1776, .w128, .lane 0 19), (1056, .w128, .lane 0 10), (1040, .w128, .lane 0 15), (2320, .w128, .lane 0 22), (1328, .w128, .lane 0 21),
   (1136, .w128, .lane 0 6), (2160, .w128, .lane 0 23), (2480, .w128, .lane 0 24), (896, .w128, .lane 0 20), (1792, .w128, .lane 0 4),
   (1664, .w128, .lane 0 9), (1168, .w128, .lane 0 14), (1648, .w128, .lane 0 8), (1760, .w128, .lane 0 13), (1152, .w128, .lane 0 12),
   (1104, .w128, .lane 0 17), (1088, .w128, .lane 0 5), (1072, .w128, .lane 0 16), (1120, .w128, .lane 0 11), (880, .w128, .lane 0 18),
   (864, .w128, .lane 0 0), (1744, .w128, .lane 0 7), (2176, .w128, .lane 0 3), (1616, .w128, .lane 0 1), (1632, .w128, .lane 0 2),
   (26448, .w128, .val (.v128 0#128)), (26464, .w128, .val (.v128 0#128))] ++ rowSl90

private def rowA166Sym : List GVal :=
  [.rowNext, .ro 19 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 28507, .ptr 0 28496, .ptr 0 34864, .lane 3 22, .lane 3 0, .row,
   .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64), .lane 3 1, .lane 5 12, .lane 3 20, .lane 3 17, .lane 3 16,
   .lane 5 20, .lane 3 12, .lane 5 13, .lane 5 19, .lane 3 18, .lane 5 6, .lane 3 2]

private def rowSlDone : GSlots :=
  [(26472, .w64, .cnt 3), (26464, .w64, .cnt 2), (26456, .w64, .cnt 1), (26448, .w64, .cnt 0)] ++ rowSl90

private def rowSlPair0Rate : GSlots :=
  [(864, .w128, .lane 0 0), (1616, .w128, .lane 0 1), (1632, .w128, .lane 0 2), (2176, .w128, .lane 0 3), (1792, .w128, .lane 0 4),
   (1088, .w128, .lane 0 5), (1136, .w128, .lane 0 6), (1744, .w128, .lane 0 7), (1648, .w128, .lane 0 8), (1664, .w128, .lane 0 9),
   (1056, .w128, .lane 0 10), (1120, .w128, .lane 0 11), (1152, .w128, .lane 0 12), (1760, .w128, .lane 0 13), (1168, .w128, .lane 0 14),
   (1040, .w128, .lane 0 15), (1072, .w128, .lane 0 16), (1104, .w128, .lane 0 17), (880, .w128, .lane 0 18), (1776, .w128, .lane 0 19), (896, .w128, .lane 0 20)]

private def rowSlPair1Rate : GSlots :=
  [(768, .w128, .lane 1 0), (1552, .w128, .lane 1 1), (816, .w128, .lane 1 2), (848, .w128, .lane 1 3), (1984, .w128, .lane 1 4),
   (800, .w128, .lane 1 5), (832, .w128, .lane 1 6), (1568, .w128, .lane 1 7), (1584, .w128, .lane 1 8), (1600, .w128, .lane 1 9),
   (928, .w128, .lane 1 10), (976, .w128, .lane 1 11), (992, .w128, .lane 1 12), (1024, .w128, .lane 1 13), (1728, .w128, .lane 1 14),
   (912, .w128, .lane 1 15), (944, .w128, .lane 1 16), (960, .w128, .lane 1 17), (1008, .w128, .lane 1 18), (1712, .w128, .lane 1 19), (784, .w128, .lane 1 20)]

private def rowSlPair2Rate : GSlots :=
  [(576, .w128, .lane 2 0), (1360, .w128, .lane 2 1), (1376, .w128, .lane 2 2), (1392, .w128, .lane 2 3), (1696, .w128, .lane 2 4),
   (608, .w128, .lane 2 5), (656, .w128, .lane 2 6), (704, .w128, .lane 2 7), (1408, .w128, .lane 2 8), (1424, .w128, .lane 2 9),
   (592, .w128, .lane 2 10), (672, .w128, .lane 2 11), (688, .w128, .lane 2 12), (736, .w128, .lane 2 13), (752, .w128, .lane 2 14),
   (624, .w128, .lane 2 15), (640, .w128, .lane 2 16), (1520, .w128, .lane 2 17), (720, .w128, .lane 2 18), (1536, .w128, .lane 2 19), (288, .w128, .lane 2 20)]

private def rowSlPair3 : GSlots :=
  [(2320, .w128, .lane 3 22), (1920, .w128, .lane 3 12), (2224, .w128, .lane 3 1), (1216, .w128, .lane 3 0), (2160, .w128, .lane 3 23),
   (2480, .w128, .lane 3 24), (2432, .w128, .lane 3 9), (2272, .w128, .lane 3 19), (2304, .w128, .lane 3 13), (1936, .w128, .lane 3 18),
   (1280, .w128, .lane 3 11), (1264, .w128, .lane 3 10), (1328, .w128, .lane 3 21), (1952, .w128, .lane 3 14), (1296, .w128, .lane 3 8),
   (2288, .w128, .lane 3 7), (1888, .w128, .lane 3 17), (1232, .w128, .lane 3 16), (2208, .w128, .lane 3 15), (1200, .w128, .lane 3 20),
   (2464, .w128, .lane 3 3), (2528, .w128, .lane 3 2), (1824, .w128, .lane 3 5), (2544, .w128, .lane 3 4), (1904, .w128, .lane 3 6)]

private def rowSlPair4Rate : GSlots :=
  [(416, .w128, .lane 4 0), (1344, .w128, .lane 4 1), (528, .w128, .lane 4 2), (1680, .w128, .lane 4 3), (2096, .w128, .lane 4 4),
   (448, .w128, .lane 4 5), (496, .w128, .lane 4 6), (544, .w128, .lane 4 7), (1968, .w128, .lane 4 8), (2064, .w128, .lane 4 9),
   (432, .w128, .lane 4 10), (512, .w128, .lane 4 11), (1456, .w128, .lane 4 12), (560, .w128, .lane 4 13), (1504, .w128, .lane 4 14),
   (464, .w128, .lane 4 15), (480, .w128, .lane 4 16), (1440, .w128, .lane 4 17), (1472, .w128, .lane 4 18), (1488, .w128, .lane 4 19), (272, .w128, .lane 4 20)]

private def rowA109Sym : List GVal :=
  [.ro 19 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 28507, .ptr 0 28496, .ptr 0 34864, .row, .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64),
   .lane 3 1, .lane 3 0, .lane 3 11, .lane 3 10, .lane 3 14, .lane 3 23, .lane 3 24, .lane 3 7, .lane 3 12, .lane 3 16,
   .lane 3 19, .lane 3 8, .lane 3 18, .lane 3 9, .lane 3 22, .lane 3 21, .lane 3 20, .lane 3 15, .lane 3 17, .lane 3 13]

private def rowSl109 : GSlots :=
  [(26448, .w128, .val (.v128 0#128)), (26464, .w128, .val (.v128 0#128)),
   (1312, .w128, .lane 1 21), (1808, .w128, .lane 1 22), (2128, .w128, .lane 1 23), (2448, .w128, .lane 1 24),
   (1824, .w128, .lane 3 5), (1904, .w128, .lane 3 6), (2464, .w128, .lane 3 3), (2528, .w128, .lane 3 2), (2544, .w128, .lane 3 4)] ++
  rowSlPair0Rate ++ rowSlPair1Rate ++ rowSlPair2Rate ++ rowSl90

private def rowA119Sym : List GVal :=
  [.ro 19 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 28507, .ptr 0 28496, .ptr 0 34864, .lane 5 9, .lane 5 16,
   .row, .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64),
   .lane 5 8, .lane 5 0, .lane 5 22, .lane 5 1, .lane 5 17, .lane 5 14, .lane 5 2, .lane 5 10,
   .lane 5 24, .lane 5 18, .lane 5 23, .lane 5 19, .lane 5 20, .lane 5 11, .lane 5 21]

private def rowSl119 : GSlots :=
  [(26448, .w128, .val (.v128 0#128)), (26464, .w128, .val (.v128 0#128)),
   (2400, .w128, .lane 5 6), (2032, .w128, .lane 5 7), (1856, .w128, .lane 5 12), (2336, .w128, .lane 5 3),
   (2368, .w128, .lane 5 13), (2512, .w128, .lane 5 4), (2000, .w128, .lane 5 15), (2352, .w128, .lane 5 5)] ++
  rowSlPair0Rate ++ rowSlPair1Rate ++ rowSlPair2Rate ++ rowSlPair3 ++ rowSlPair4Rate ++ rowSl90

private def rowSl166 : GSlots :=
  [(26472, .w64, .cnt 3), (26464, .w64, .cnt 2), (26456, .w64, .cnt 1), (26448, .w64, .cnt 0),
   (2096, .w128, .lane 5 11), (2192, .w128, .lane 5 2), (1184, .w128, .lane 5 20), (2416, .w128, .lane 5 14), (2048, .w128, .lane 5 8),
   (2448, .w128, .lane 5 24), (2256, .w128, .lane 5 1), (1872, .w128, .lane 5 18), (2384, .w128, .lane 5 19), (2016, .w128, .lane 5 16),
   (2128, .w128, .lane 5 23), (2240, .w128, .lane 5 10), (1312, .w128, .lane 5 21), (2496, .w128, .lane 5 9), (1840, .w128, .lane 5 17),
   (1248, .w128, .lane 5 0), (1808, .w128, .lane 5 22), (2400, .w128, .lane 5 6), (2032, .w128, .lane 5 7), (1856, .w128, .lane 5 12),
   (2336, .w128, .lane 5 3), (2368, .w128, .lane 5 13), (2512, .w128, .lane 5 4), (2000, .w128, .lane 5 15), (2352, .w128, .lane 5 5)] ++
  rowSlPair3 ++ rowSl90
private def rowA173Sym : List GVal :=
  [.rowNext, .ro 19 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 28507, .ptr 0 28496, .ptr 0 34864,
   .lane 3 22, .lane 3 0, .lane 3 4, .row, .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64),
   .lane 3 1, .lane 5 12, .lane 3 10, .lane 3 20, .lane 3 23, .lane 3 9, .lane 5 14, .lane 3 17, .lane 3 16, .lane 5 20, .lane 3 7,
   .lane 5 22, .lane 3 11, .lane 3 12, .lane 3 21, .lane 5 13, .lane 5 19, .lane 3 8, .lane 3 18, .lane 5 6, .lane 5 21, .lane 3 24, .lane 3 13, .lane 3 2]

private def rowA225Sym : List GVal :=
  [.rowNext, .ro 19 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 28507, .ptr 0 28496, .ptr 0 34864, .lane 5 15, .row,
   .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64), .lane 5 12, .lane 5 8, .lane 5 14, .lane 5 23, .lane 5 18,
   .lane 5 20, .lane 5 21, .lane 5 16, .lane 5 13, .lane 5 0, .lane 5 19, .lane 5 11, .lane 5 6, .lane 5 24]

private def rowSl173 : List GSlot :=
  [(26472, .w64, .cntClamped 3), (26464, .w64, .cntClamped 2), (26456, .w64, .cntClamped 1), (26448, .w64, .cntClamped 0),
   (2096, .w128, .lane 5 11), (2192, .w128, .lane 5 2), (2048, .w128, .lane 5 8), (2448, .w128, .lane 5 24), (2256, .w128, .lane 5 1),
   (1872, .w128, .lane 5 18), (2016, .w128, .lane 5 16), (2128, .w128, .lane 5 23), (2240, .w128, .lane 5 10), (2496, .w128, .lane 5 9),
   (1840, .w128, .lane 5 17), (1248, .w128, .lane 5 0), (1808, .w128, .lane 5 22), (2032, .w128, .lane 5 7), (2336, .w128, .lane 5 3),
   (2512, .w128, .lane 5 4), (2000, .w128, .lane 5 15), (2352, .w128, .lane 5 5), (2320, .w128, .lane 3 22), (1920, .w128, .lane 3 12),
   (2224, .w128, .lane 3 1), (1216, .w128, .lane 3 0), (2160, .w128, .lane 3 23), (2480, .w128, .lane 3 24), (2432, .w128, .lane 3 9),
   (2272, .w128, .lane 3 19), (2304, .w128, .lane 3 13), (1936, .w128, .lane 3 18), (1280, .w128, .lane 3 11), (1264, .w128, .lane 3 10),
   (1328, .w128, .lane 3 21), (1952, .w128, .lane 3 14), (1296, .w128, .lane 3 8), (2288, .w128, .lane 3 7), (1888, .w128, .lane 3 17),
   (1232, .w128, .lane 3 16), (2208, .w128, .lane 3 15), (1200, .w128, .lane 3 20), (2464, .w128, .lane 3 3), (2528, .w128, .lane 3 2),
   (1824, .w128, .lane 3 5), (2544, .w128, .lane 3 4), (1904, .w128, .lane 3 6)] ++ rowSl90
private def rowA229Sym : List GVal :=
  [.rowNext, .ro 19 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 34864, .row, .ptr 0 26448, .val (.int .w64 544#64)]

private def rowA233Sym : List GVal :=
  [.rowNext, .ro 19 0, .ptr 0 28760, .ptr 0 4288, .val (.int .w64 0#64), .ptr 0 34864, .any, .any, .row,
   .ptr 0 26448, .val (.int .w64 4#64), .val (.int .w64 544#64), .any, .val (.bool false)]

private theorem rowA90_clean (r : Nat) : (rowA90 r).all (fun g => gValNoLane g && gValNoCnt g && gValNoRow g) = true := rfl
private theorem rowSl90_clean : rowSl90.all (fun s => gValNoLane s.2.2 && gValNoCnt s.2.2 && gValNoRow s.2.2) = true := by decide

private def checkRowPre (r : Nat) : Bool :=
  match gRunRowPre r (rowA90 r) (gSlotsToBTrie rowSl90) with
  | some (a99, sl99) => (rowA99Sym.map (GVal.instRow r) == a99) && gTrieSub rowSl99 sl99
  | none => false

private def checkRowPost1 (a99 : List GVal) (sl99 : GSlots) : Bool :=
  gSlotsToBTrieK sl99 .empty fun t99 =>
  match gRunRowPost1 a99 t99 with
  | some (a109, sl109) => (rowA109Sym == a109) && gTrieSub rowSl109 sl109
  | none => false

private def checkRowPost2 (a109 : List GVal) (sl109 : GSlots) : Bool :=
  gSlotsToBTrieK sl109 .empty fun t109 =>
  match gRunRowPost2 a109 t109 with
  | some (a119, sl119) => (rowA119Sym == a119) && gTrieSub rowSl119 sl119
  | none => false

private def checkRowPost3 (a119 : List GVal) (sl119 : GSlots) : Bool :=
  gSlotsToBTrieK sl119 .empty fun t119 =>
  match gRunRowPost3 a119 t119 with
  | some (a166, sl166) => (rowA166Sym == a166) && gTrieSub rowSl166 sl166 && gTrieSub rowSlDone sl166
  | none => false

private theorem checkRowPost1_spec {a99 : List GVal} {sl99 : GSlots} (h : checkRowPost1 a99 sl99 = true) :
    ∃ sl109, gRunRowPost1 a99 (gSlotsToBTrie sl99) = some (rowA109Sym, sl109) ∧ gTrieSub rowSl109 sl109 = true := by
  dsimp only [checkRowPost1] at h; rw [gSlotsToBTrieK_eq] at h
  cases hP : gRunRowPost1 a99 (gSlotsToBTrie sl99) with
  | none => rw [gSlotsToBTrie] at hP; rw [hP] at h; cases h
  | some r109 => rcases r109 with ⟨a109, sl109⟩; rw [gSlotsToBTrie] at hP; rw [hP] at h; simp only [Bool.and_eq_true] at h; have hEq := gValList_eq_of_beq h.1; subst hEq; exact ⟨sl109, rfl, h.2⟩

private theorem checkRowPost2_spec {a109 : List GVal} {sl109 : GSlots} (h : checkRowPost2 a109 sl109 = true) :
    ∃ sl119, gRunRowPost2 a109 (gSlotsToBTrie sl109) = some (rowA119Sym, sl119) ∧ gTrieSub rowSl119 sl119 = true := by
  dsimp only [checkRowPost2] at h; rw [gSlotsToBTrieK_eq] at h
  cases hP : gRunRowPost2 a109 (gSlotsToBTrie sl109) with
  | none => rw [gSlotsToBTrie] at hP; rw [hP] at h; cases h
  | some r119 => rcases r119 with ⟨a119, sl119⟩; rw [gSlotsToBTrie] at hP; rw [hP] at h; simp only [Bool.and_eq_true] at h; have hEq := gValList_eq_of_beq h.1; subst hEq; exact ⟨sl119, rfl, h.2⟩

private theorem checkRowPost3_spec {a119 : List GVal} {sl119 : GSlots} (h : checkRowPost3 a119 sl119 = true) :
    ∃ sl166, gRunRowPost3 a119 (gSlotsToBTrie sl119) = some (rowA166Sym, sl166) ∧ gTrieSub rowSl166 sl166 = true ∧ gTrieSub rowSlDone sl166 = true := by
  dsimp only [checkRowPost3] at h; rw [gSlotsToBTrieK_eq] at h
  cases hP : gRunRowPost3 a119 (gSlotsToBTrie sl119) with
  | none => rw [gSlotsToBTrie] at hP; rw [hP] at h; cases h
  | some r166 =>
      rcases r166 with ⟨a166, sl166⟩; rw [gSlotsToBTrie] at hP; rw [hP] at h; simp only [Bool.and_eq_true] at h
      have hEq := gValList_eq_of_beq h.1.1; subst hEq; exact ⟨sl166, rfl, h.1.2, h.2⟩

private def checkRowRefillSym (a173 : List GVal) (sl173 : GSlots) : Bool :=
  match gRunRefillBody a173 (gSlotsToBTrie sl173) with
  | some (a225, sl225) => (rowA225Sym == a225) && gTrieSub rowSlDone sl225 && gCheckAll15To173 225 a225 sl225 rowA173Sym rowSl173
  | none => false

private theorem checkRowRefillSym_spec {a173 : List GVal} {sl173 : GSlots} (h : checkRowRefillSym a173 sl173 = true) :
    ∃ sl225, gRunRefillBody a173 (gSlotsToBTrie sl173) = some (rowA225Sym, sl225) ∧ gTrieSub rowSlDone sl225 = true ∧ gCheckAll15To173 225 rowA225Sym sl225 rowA173Sym rowSl173 = true := by
  dsimp only [checkRowRefillSym] at h
  cases hB : gRunRefillBody a173 (gSlotsToBTrie sl173) with
  | none => rw [hB] at h; cases h
  | some r225 =>
      rcases r225 with ⟨a225, sl225⟩; rw [hB] at h; simp only [Bool.and_eq_true] at h
      have hEq := gValList_eq_of_beq h.1.1; subst hEq; exact ⟨sl225, rfl, h.1.2, h.2⟩

private def b88InitArgs : List GVal := [.ptr 0 28760, .ptr 0 28496, .ptr 0 34864]
private def b88InitSlots : GSlots := [(2192, .w64, .ptr 1 0), (264, .w64, .ptr 0 30840)]
private def checkB88To90 : Bool :=
  match gRunExpect none 20 90 88 b88InitArgs (gSlotsToBTrie b88InitSlots) with | some (a90, sl90) => (rowA90 0 == a90) && gTrieSub rowSl90 sl90 | none => false

private def gRunExpectBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (df : Option (Nat → Bool)) (fuel : Nat) (stopBlk bid : BlockId) (a : List GVal) (sl : GSlotTrie) : Option (List GVal × GSlotTrie) :=
  forceBTrie sl fun slF =>
    match tRunBt bt df fuel stopBlk bid a slF with | some (b, a', sl') => if Nat.beq b stopBlk then some (a', sl') else none | none => none

private theorem gRunExpectBt_eq (df : Option (Nat → Bool)) (fuel : Nat) (stopBlk bid : BlockId) (a : List GVal) (sl : GSlotTrie) :
    gRunExpectBt kyberDecBlocksTree df fuel stopBlk bid a sl = gRunExpect df fuel stopBlk bid a sl := by
  simp only [gRunExpectBt, gRunExpect, forceBTrie_eq, tRunBt_eq]

private def gStepKeccakF (checkLane : Nat → GVal → Bool) (outPair : Nat) (kcfg : KeccakLoopCfg) (a : List GVal) (sl : GSlotTrie) : Option (List GVal × GSlotTrie) :=
  match gStepKeccak checkLane outPair kcfg a sl with
  | some (a', sl') => forceBTrie sl' fun slF => some (a', slF)
  | none => none

private theorem gStepKeccakF_eq (checkLane : Nat → GVal → Bool) (outPair : Nat) (kcfg : KeccakLoopCfg) (a : List GVal) (sl : GSlotTrie) :
    gStepKeccakF checkLane outPair kcfg a sl = gStepKeccak checkLane outPair kcfg a sl := by
  unfold gStepKeccakF; cases gStepKeccak checkLane outPair kcfg a sl with | none => rfl | some p => simp only [forceBTrie_eq]

private def gRunRowPreBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (r : Nat) (a90 : List GVal) (sl90 : GSlotTrie) : Option (List GVal × GSlotTrie) := do
  let (a91, sl91) ← gRunExpectBt bt none 20 91 90 a90 sl90
  let (a95, sl95) ← gStepKeccakF (gValIsInitLane r 0 1) 0 k1Cfg a91 sl91
  let (a96, sl96) ← gRunExpectBt bt none 20 96 95 a95 sl95
  gStepKeccakF (gValIsInitLane r 2 3) 1 k2Cfg a96 sl96

private def gRunRowPost1Bt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (a99 : List GVal) (sl99 : GSlotTrie) : Option (List GVal × GSlotTrie) := do
  let (a100, sl100) ← gRunExpectBt bt none 20 100 99 a99 sl99
  let (a104, sl104) ← gStepKeccakF (fun k gv => gv == .lane 0 k) 2 k3Cfg a100 sl100
  let (a105, sl105) ← gRunExpectBt bt none 20 105 104 a104 sl104
  gStepKeccakF (fun k gv => gv == .lane 2 k) 3 k4Cfg a105 sl105

private def gRunRowPost2Bt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (a109 : List GVal) (sl109 : GSlotTrie) : Option (List GVal × GSlotTrie) := do
  let (a110, sl110) ← gRunExpectBt bt none 20 110 109 a109 sl109
  let (a114, sl114) ← gStepKeccakF (fun k gv => gv == .lane 1 k) 4 k5Cfg a110 sl110
  let (a115, sl115) ← gRunExpectBt bt none 20 115 114 a114 sl114
  gStepKeccakF (fun k gv => gv == .lane 4 k) 5 k6Cfg a115 sl115

private def gRunRowPost3Bt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (a119 : List GVal) (sl119 : GSlotTrie) : Option (List GVal × GSlotTrie) := do
  let (a128, sl128) ← gRunExpectBt bt none 30 128 119 a119 sl119
  if gCheckInit12Blocks sl128 && gCheckRejEntry initRejLoopCfg true a128 sl128 && (a128.take 1 ++ a128.drop 3).all gValKeepPair35
  then forceBTrie (gRejExitSlots sl128) fun slF => some (a128.take 1 ++ a128.drop 3, slF) else none

private def gRunRefillBodyBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (a173 : List GVal) (sl173 : GSlotTrie) : Option (List GVal × GSlotTrie) := do
  let (a174, sl174) ← gRunExpectBt bt none 20 174 173 a173 sl173
  let (a178, sl178) ← gStepKeccakF (fun k gv => gv == .lane 3 k) 3 k7Cfg a174 sl174
  let (a180, sl180) ← gRunExpectBt bt none 20 180 178 a178 sl178
  let (a184, sl184) ← gStepKeccakF (fun k gv => gv == .lane 5 k) 5 k8Cfg a180 sl180
  let (a187, sl187) ← gRunExpectBt bt none 20 187 184 a184 sl184
  if gCheckRefill4Blocks sl187 && gCheckRejEntry refillRejLoopCfg false a187 sl187 && (a187.take 1 ++ a187.drop 3).all gValKeepPair35
  then forceBTrie (gRejExitSlots sl187) fun slF => some (a187.take 1 ++ a187.drop 3, slF) else none

private def gCheckAll15To173Bt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (fromBid : BlockId) (aFrom : List GVal) (slFrom : GSlotTrie) (a173 : List GVal) (sl173 : List GSlot) : Bool :=
  forceBTrie slFrom fun slF =>
    (List.range 15).all fun m => match gRunExpectBt bt (some (maskFn m)) 20 173 fromBid aFrom slF with
      | some (aM, slM) => (a173 == aM) && gTrieSub sl173 slM | none => false

private def gCheckDoneSegBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (toBid fromBid : BlockId) (aFrom : List GVal) (slFrom : GSlots) (aTo : List GVal) (slTo : List GSlot) : Bool :=
  gSlotsToBTrieK slFrom .empty fun tFrom =>
    match gRunExpectBt bt (some fun _ => true) 30 toBid fromBid aFrom tFrom with
    | some (aN, slN) => (aTo == aN) && gTrieSub slTo slN | none => false

private def checkRowPreBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (r : Nat) : Bool :=
  gSlotsToBTrieK rowSl90 .empty fun t90 =>
    match gRunRowPreBt bt r (rowA90 r) t90 with
    | some (a99, sl99) => (rowA99Sym.map (GVal.instRow r) == a99) && gTrieSub rowSl99 sl99
    | none => false

private def checkRowPost1Bt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (a99 : List GVal) (sl99 : GSlots) : Bool :=
  gSlotsToBTrieK sl99 .empty fun t99 =>
    match gRunRowPost1Bt bt a99 t99 with
    | some (a109, sl109) => (rowA109Sym == a109) && gTrieSub rowSl109 sl109
    | none => false

private def checkRowPost2Bt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (a109 : List GVal) (sl109 : GSlots) : Bool :=
  gSlotsToBTrieK sl109 .empty fun t109 =>
    match gRunRowPost2Bt bt a109 t109 with
    | some (a119, sl119) => (rowA119Sym == a119) && gTrieSub rowSl119 sl119
    | none => false

private def checkRowPost3Bt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (a119 : List GVal) (sl119 : GSlots) : Bool :=
  gSlotsToBTrieK sl119 .empty fun t119 =>
    match gRunRowPost3Bt bt a119 t119 with
    | some (a166, sl166) => (rowA166Sym == a166) && gTrieSub rowSl166 sl166 && gTrieSub rowSlDone sl166
    | none => false

private def checkRowRefillSymBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (a173 : List GVal) (sl173 : GSlots) : Bool :=
  gSlotsToBTrieK sl173 .empty fun t173 =>
    match gRunRefillBodyBt bt a173 t173 with
    | some (a225, sl225) => (rowA225Sym == a225) && gTrieSub rowSlDone sl225 && gCheckAll15To173Bt bt 225 a225 sl225 rowA173Sym rowSl173
    | none => false

private def checkB88To90Bt (bt : ProofLib.Arm64.V4.IdxTree V4Block) : Bool :=
  gSlotsToBTrieK b88InitSlots .empty fun t88 =>
    match gRunExpectBt bt none 20 90 88 b88InitArgs t88 with | some (a90, sl90) => (rowA90 0 == a90) && gTrieSub rowSl90 sl90 | none => false

private theorem checkRejLoopCfgBt_kyber (cfg : RejLoopCfg) :
    checkRejLoopCfgBt kyberDecBlocksTree cfg = checkRejLoopCfg mlkemV5KyberDec_l1 cfg :=
  checkRejLoopCfgBt_eq mlkemV5KyberDec_l1 cfg

private theorem checkB88To90Bt_eq : checkB88To90Bt kyberDecBlocksTree = checkB88To90 := by
  unfold checkB88To90Bt checkB88To90; rw [gSlotsToBTrieK_eq, ← gSlotsToBTrie, gRunExpectBt_eq]
private theorem checkRowPreBt_eq (r : Nat) : checkRowPreBt kyberDecBlocksTree r = checkRowPre r := by
  unfold checkRowPreBt checkRowPre gRunRowPreBt gRunRowPre
  simp only [gSlotsToBTrieK_eq, gRunExpectBt_eq, gStepKeccakF_eq]
  rw [← gSlotsToBTrie]
private theorem checkRowPost1Bt_eq (a : List GVal) (sl : GSlots) : checkRowPost1Bt kyberDecBlocksTree a sl = checkRowPost1 a sl := by
  unfold checkRowPost1Bt checkRowPost1 gRunRowPost1Bt gRunRowPost1; simp only [gRunExpectBt_eq, gStepKeccakF_eq]
private theorem checkRowPost2Bt_eq (a : List GVal) (sl : GSlots) : checkRowPost2Bt kyberDecBlocksTree a sl = checkRowPost2 a sl := by
  unfold checkRowPost2Bt checkRowPost2 gRunRowPost2Bt gRunRowPost2; simp only [gRunExpectBt_eq, gStepKeccakF_eq]
private theorem checkRowPost3Bt_eq (a : List GVal) (sl : GSlots) : checkRowPost3Bt kyberDecBlocksTree a sl = checkRowPost3 a sl := by
  unfold checkRowPost3Bt checkRowPost3 gRunRowPost3Bt gRunRowPost3; simp only [gRunExpectBt_eq, forceBTrie_eq]
private theorem gCheckAll15To173Bt_eq (fromBid : BlockId) (aFrom : List GVal) (slFrom : GSlotTrie) (a173 : List GVal) (sl173 : List GSlot) :
    gCheckAll15To173Bt kyberDecBlocksTree fromBid aFrom slFrom a173 sl173 = gCheckAll15To173 fromBid aFrom slFrom a173 sl173 := by
  unfold gCheckAll15To173Bt gCheckAll15To173; simp only [forceBTrie_eq, gRunExpectBt_eq]
private theorem checkRowRefillSymBt_eq (a : List GVal) (sl : GSlots) : checkRowRefillSymBt kyberDecBlocksTree a sl = checkRowRefillSym a sl := by
  unfold checkRowRefillSymBt checkRowRefillSym gRunRefillBodyBt gRunRefillBody
  simp only [gSlotsToBTrieK_eq, gRunExpectBt_eq, gStepKeccakF_eq, forceBTrie_eq, gCheckAll15To173Bt_eq]
  rw [← gSlotsToBTrie]
private theorem gCheckDoneSegBt_eq (toBid fromBid : BlockId) (aFrom : List GVal) (slFrom : GSlots) (aTo : List GVal) (slTo : List GSlot) :
    gCheckDoneSegBt kyberDecBlocksTree toBid fromBid aFrom slFrom aTo slTo = gCheckDoneSeg toBid fromBid aFrom slFrom aTo slTo := by
  unfold gCheckDoneSegBt gCheckDoneSeg; rw [gSlotsToBTrieK_eq, ← gSlotsToBTrie, gRunExpectBt_eq]

private theorem initRejLoopCfg_ok : checkRejLoopCfg mlkemV5KyberDec_l1 initRejLoopCfg = true := by
  rw [← checkRejLoopCfgBt_kyber]; exact of_forceKyber (P := fun bt => checkRejLoopCfgBt bt initRejLoopCfg) (by decide +kernel)
private theorem refillRejLoopCfg_ok : checkRejLoopCfg mlkemV5KyberDec_l1 refillRejLoopCfg = true := by
  rw [← checkRejLoopCfgBt_kyber]; exact of_forceKyber (P := fun bt => checkRejLoopCfgBt bt refillRejLoopCfg) (by decide +kernel)
private theorem b88_to_90_ok : checkB88To90 = true := by
  rw [← checkB88To90Bt_eq]; exact of_forceKyber (P := fun bt => checkB88To90Bt bt) (by decide +kernel)
private theorem row0_pre_ok : checkRowPre 0 = true := by
  rw [← checkRowPreBt_eq]; exact of_forceKyber (P := fun bt => checkRowPreBt bt 0) (by decide +kernel)
private theorem row1_pre_ok : checkRowPre 1 = true := by
  rw [← checkRowPreBt_eq]; exact of_forceKyber (P := fun bt => checkRowPreBt bt 1) (by decide +kernel)
private theorem row2_pre_ok : checkRowPre 2 = true := by
  rw [← checkRowPreBt_eq]; exact of_forceKyber (P := fun bt => checkRowPreBt bt 2) (by decide +kernel)
private theorem row3_pre_ok : checkRowPre 3 = true := by
  rw [← checkRowPreBt_eq]; exact of_forceKyber (P := fun bt => checkRowPreBt bt 3) (by decide +kernel)
private theorem row_99_to_109_ok : checkRowPost1 rowA99Sym rowSl99 = true := by
  rw [← checkRowPost1Bt_eq]; exact of_forceKyber (P := fun bt => checkRowPost1Bt bt rowA99Sym rowSl99) (by decide +kernel)
private theorem row_109_to_119_ok : checkRowPost2 rowA109Sym rowSl109 = true := by
  rw [← checkRowPost2Bt_eq]; exact of_forceKyber (P := fun bt => checkRowPost2Bt bt rowA109Sym rowSl109) (by decide +kernel)
private theorem row_119_to_166_ok : checkRowPost3 rowA119Sym rowSl119 = true := by
  rw [← checkRowPost3Bt_eq]; exact of_forceKyber (P := fun bt => checkRowPost3Bt bt rowA119Sym rowSl119) (by decide +kernel)
private theorem row_166_to_173_ok : gCheckAll15To173 166 rowA166Sym (gSlotsToBTrie rowSl166) rowA173Sym rowSl173 = true := by
  rw [← gCheckAll15To173Bt_eq]
  have h := of_forceKyber (P := fun bt => gSlotsToBTrieK rowSl166 .empty fun t166 => gCheckAll15To173Bt bt 166 rowA166Sym t166 rowA173Sym rowSl173) (by decide +kernel)
  rwa [gSlotsToBTrieK_eq, ← gSlotsToBTrie] at h
private theorem row_refill_sym_ok : checkRowRefillSym rowA173Sym rowSl173 = true := by
  rw [← checkRowRefillSymBt_eq]; exact of_forceKyber (P := fun bt => checkRowRefillSymBt bt rowA173Sym rowSl173) (by decide +kernel)
private theorem row_166_to_229_ok : gCheckDoneSeg 229 166 rowA166Sym rowSlDone rowA229Sym rowSl90 = true := by
  rw [← gCheckDoneSegBt_eq]; exact of_forceKyber (P := fun bt => gCheckDoneSegBt bt 229 166 rowA166Sym rowSlDone rowA229Sym rowSl90) (by decide +kernel)
private theorem row_225_to_229_ok : gCheckDoneSeg 229 225 rowA225Sym rowSlDone rowA229Sym rowSl90 = true := by
  rw [← gCheckDoneSegBt_eq]; exact of_forceKyber (P := fun bt => gCheckDoneSegBt bt 229 225 rowA225Sym rowSlDone rowA229Sym rowSl90) (by decide +kernel)
private theorem row_229_to_233_ok : gCheckDoneSeg 233 229 rowA229Sym rowSl90 rowA233Sym rowSl90 = true := by
  rw [← gCheckDoneSegBt_eq]; exact of_forceKyber (P := fun bt => gCheckDoneSegBt bt 233 229 rowA229Sym rowSl90 rowA233Sym rowSl90) (by decide +kernel)
private theorem row_233_to_90_ok : (List.range 3).all (fun r => gCheckDoneSeg 90 233 (rowA233Sym.map (GVal.instRow r)) rowSl90 (rowA90 (r + 1)) rowSl90) = true := by
  have h := of_forceKyber (P := fun bt => (List.range 3).all fun r => gCheckDoneSegBt bt 90 233 (rowA233Sym.map (GVal.instRow r)) rowSl90 (rowA90 (r + 1)) rowSl90) (by decide +kernel)
  simpa only [gCheckDoneSegBt_eq] using h

private theorem gStepRunKeccak_sound {ctx : GCtx} {ab : AllocaId → BitVec 64} {dqSk : Dfrac} {skBs : List (BitVec 8)}
    {jump : BlockId → List Val → SepProp} (hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx ctx.pl) ab jump b vs ⊢ jump b vs)
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0) (hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : ctx.skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (hRho : ctx.rho = (skBs.drop 3072).take 32) (hCnts : ∀ j < 4, ctx.cnts j ≤ 272)
    {bid kBid exitBid : BlockId} (kcfg : KeccakLoopCfg)
    (hchk : checkKeccak24Flat mlkemV5KyberDec_l1 kBid exitBid 34800 kcfg 8 = true) (hNd : gPassIndicesNodup kcfg.params [] = true)
    (checkLane : Nat → GVal → Bool) (outPair : Nat) (s0 s1 : KeccakState)
    (hLane : ∀ k gv v, k < 25 → checkLane k gv = true → gv.Matches ctx v → v = .v128 (KeccakNeonDefs.dualLane s0 s1 k))
    {a0 a1 a2 : List GVal} {sl0 sl1 sl2 : GSlotTrie} (F : SepProp)
    (hRun : gRunExpect none 20 kBid bid a0 sl0 = some (a1, sl1)) (hK : gStepKeccak checkLane outPair kcfg a1 sl1 = some (a2, sl2))
    (hCont : ∀ (args' : List Val) (stack' : List (BitVec 8)),
      let ctx' := { ctx with st := updatePair ctx.st outPair (keccakF1600 s0) (keccakF1600 s1) }
      stack'.length = 34800 → List.Forall₂ (GVal.Matches ctx') a2 args' → GSlotTrieMatches ctx' stack' sl2 →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗ F) ⊢ jump exitBid args')
    {args0 : List Val} {stack0 : List (BitVec 8)} (hLen0 : stack0.length = 34800)
    (hArgs0 : List.Forall₂ (GVal.Matches ctx) a0 args0) (hSl0 : GSlotTrieMatches ctx stack0 sl0) :
    (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack0 ∗ ptsTo ctx.skPtr dqSk skBs ∗ F) ⊢ jump bid args0 := by
  unfold gStepKeccak at hK; dsimp only at hK; split at hK; swap; · cases hK
  rename_i hC; simp only [Option.some.injEq, Prod.mk.injEq] at hK; rcases hK with ⟨rfl, rfl⟩; simp only [Bool.and_eq_true] at hC
  exact tRun_sound (ctx := ctx) hStepJ hAb0 hAlign hAbBound hSkBound hSkLen hRho hCnts none (fun _ h => nomatch h)
    20 kBid bid kBid a0 a1 sl0 sl1 F (gRunExpect_to_tRun hRun)
    (fun args1 stack1 hLen1 hArgs1 hSl1 => gKeccak_sound (ctx := ctx) hStepJ hAb0 kcfg hchk hNd checkLane outPair s0 s1 hLane
      a1 sl1 (ptsTo ctx.skPtr dqSk skBs ∗ F) hC.1.1 hC.1.2 hC.2 hCont args1 stack1 hLen1 hArgs1 hSl1)
    args0 stack0 hLen0 hArgs0 hSl0

private theorem step_row_to_b166 {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {skPtr : BitVec 64} {dqSk : Dfrac} {skBs : List (BitVec 8)}
    {jump : BlockId → List Val → SepProp} (hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    (hAlign : (ab 0).toNat % 16 = 0) (hAbBound : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (r : Nat) (hPreOk : checkRowPre r = true) {a166 : List GVal} {sl166 : GSlotTrie}
    (hPost3 : gRunRowPost3 rowA119Sym (gSlotsToBTrie rowSl119) = some (a166, sl166)) (F : SepProp)
    (hCont : ∀ (cnts : Nat → Nat) (args166 : List Val) (stack166 : List (BitVec 8)),
      stack166.length = 34800 → (∀ j < 4, cnts j ≤ 272) →
      (∀ j < 4, min 256 (cnts j) = min 256 (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed34 ((skBs.drop 3072).take 32) r j) 3)).length) →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r 0) cnts r)) a166 args166 →
      GSlotTrieMatches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r 0) cnts r) stack166 sl166 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack166 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ jump 166 args166) :
    ∀ (args90 : List Val) (stack90 : List (BitVec 8)) (st0 : Nat → KeccakState) (cnts0 : Nat → Nat),
      stack90.length = 34800 → (∀ j < 4, cnts0 j = 0) →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs st0 cnts0 r)) (rowA90 r) args90 →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs st0 cnts0 r) stack90 rowSl90 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack90 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ jump 90 args90 := by
  intro args90 stack90 st0 cnts0 hLen90 hCnt0 hArgs90 hSl90
  let rho := (skBs.drop 3072).take 32; let ctx0 := mkGCtx pl (ab 0) skPtr skBs st0 cnts0 r
  have hRhoLen : rho.length = 32 := by simp [rho, hSkLen]
  have hCntLe0 : ∀ j < 4, cnts0 j ≤ 272 := fun j hj => by rw [hCnt0 j hj]; omega
  unfold checkRowPre at hPreOk
  cases hPre : gRunRowPre r (rowA90 r) (gSlotsToBTrie rowSl90) with | none => simp [hPre] at hPreOk | some r99 =>
  rcases r99 with ⟨a99, sl99⟩; simp only [hPre, Bool.and_eq_true] at hPreOk; have hA99Eq := gValList_eq_of_beq hPreOk.1; subst hA99Eq
  unfold gRunRowPre at hPre; simp only [bind] at hPre
  rcases Option.bind_eq_some_iff.mp hPre with ⟨⟨a91, sl91⟩, h90, hPre⟩; rcases Option.bind_eq_some_iff.mp hPre with ⟨⟨a95, sl95⟩, hk1, hPre⟩; rcases Option.bind_eq_some_iff.mp hPre with ⟨⟨a96, sl96⟩, h95, hk2⟩
  rcases checkRowPost1_spec row_99_to_109_ok with ⟨sl109, hPost1, hSub109⟩
  rcases checkRowPost2_spec row_109_to_119_ok with ⟨sl119, hPost2, hSub119⟩
  unfold gRunRowPost1 at hPost1; simp only [bind] at hPost1
  rcases Option.bind_eq_some_iff.mp hPost1 with ⟨⟨a100, sl100⟩, h99, hPost1⟩; rcases Option.bind_eq_some_iff.mp hPost1 with ⟨⟨a104, sl104⟩, hk3, hPost1⟩
  rcases Option.bind_eq_some_iff.mp hPost1 with ⟨⟨a105, sl105⟩, h104, hk4⟩
  unfold gRunRowPost2 at hPost2; simp only [bind] at hPost2
  rcases Option.bind_eq_some_iff.mp hPost2 with ⟨⟨a110, sl110⟩, h109, hPost2⟩; rcases Option.bind_eq_some_iff.mp hPost2 with ⟨⟨a114, sl114⟩, hk5, hPost2⟩
  rcases Option.bind_eq_some_iff.mp hPost2 with ⟨⟨a115, sl115⟩, h114, hk6⟩
  unfold gRunRowPost3 at hPost3; simp only [bind] at hPost3
  rcases Option.bind_eq_some_iff.mp hPost3 with ⟨⟨a128, sl128⟩, h119, hEnd⟩
  split at hEnd; swap; · cases hEnd
  rename_i hEndC; simp only [Option.some.injEq, Prod.mk.injEq] at hEnd; rcases hEnd with ⟨rfl, rfl⟩
  simp only [Bool.and_eq_true] at hEndC; rcases hEndC with ⟨⟨hBlk12, hRejEntry⟩, hKeepA166⟩
  have hAbs : ∀ j, keccakF1600 (shake128InitState rho (BitVec.ofNat 8 r) (BitVec.ofNat 8 j)) = rowAbsSt rho r j := fun j => (keccakAbsorb_shake128InitState hRhoLen _ _).symm
  have hLM : ∀ {ctx : GCtx} {s0 s1 : KeccakState} (p : Nat), ctx.st (2 * p) = s0 → ctx.st (2 * p + 1) = s1 →
      ∀ (k : Nat) (gv : GVal) (v : Val), k < 25 → (gv == .lane p k) = true → gv.Matches ctx v →
      v = .v128 (KeccakNeonDefs.dualLane s0 s1 k) := fun _ h0 h1 _ _ _ _ hC hM => by rw [gVal_eq_of_beq hC] at hM; rw [← h0, ← h1]; exact hM
  have hRho0 : ctx0.rho = rho := rfl
  refine gStepRunKeccak_sound (ctx := ctx0) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe0 k1Cfg k1_check k1_nd_ok _ 0 (shake128InitState rho (BitVec.ofNat 8 r) (BitVec.ofNat 8 0)) (shake128InitState rho (BitVec.ofNat 8 r) (BitVec.ofNat 8 1)) (fun _ _ _ hk hC hM => by have h := gValIsInitLane_sound hk hC hM; rw [hRho0] at h; exact h) F h90 hk1 ?_ hLen90 hArgs90 (GSlotTrieMatches_of_gSlotsMatches hSl90)
  intro args95 stack95 ctx1 hLen95 hArgs95 hSl95; have hRho1 : ctx1.rho = rho := rfl
  refine gStepRunKeccak_sound (ctx := ctx1) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe0 k2Cfg k2_check k2_nd_ok _ 1 (shake128InitState rho (BitVec.ofNat 8 r) (BitVec.ofNat 8 2)) (shake128InitState rho (BitVec.ofNat 8 r) (BitVec.ofNat 8 3)) (fun _ _ _ hk hC hM => by have h := gValIsInitLane_sound hk hC hM; rw [hRho1] at h; exact h) F h95 hk2 ?_ hLen95 hArgs95 hSl95
  intro args99 stack99 ctx2 hLen99 hArgs99 hSl99
  refine gStepRunKeccak_sound (ctx := ctx2) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe0 k3Cfg k3_check k3_nd_ok _ 2 (rowAbsSt rho r 0) (rowAbsSt rho r 1) (hLM 0 (hAbs 0) (hAbs 1)) F h99 hk3 ?_ hLen99 (GVal.Matches_instRow_list.mp hArgs99) (GSlotTrieMatches_of_gSlotsMatches (GSlotsMatches_of_trieSub hPreOk.2 hSl99))
  intro args104 stack104 ctx3 hLen104 hArgs104 hSl104
  refine gStepRunKeccak_sound (ctx := ctx3) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe0 k4Cfg k4_check k4_nd_ok _ 3 (keccakF1600 (rowAbsSt rho r 0)) (keccakF1600 (rowAbsSt rho r 1)) (hLM 2 rfl rfl) F h104 hk4 ?_ hLen104 hArgs104 hSl104
  intro args109 stack109 ctx4 hLen109 hArgs109 hSl109
  refine gStepRunKeccak_sound (ctx := ctx4) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe0 k5Cfg k5_check k5_nd_ok _ 4 (rowAbsSt rho r 2) (rowAbsSt rho r 3) (hLM 1 (hAbs 2) (hAbs 3)) F h109 hk5 ?_ hLen109 hArgs109 (GSlotTrieMatches_of_gSlotsMatches (GSlotsMatches_of_trieSub hSub109 hSl109))
  intro args114 stack114 ctx5 hLen114 hArgs114 hSl114
  refine gStepRunKeccak_sound (ctx := ctx5) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe0 k6Cfg k6_check k6_nd_ok _ 5 (keccakF1600 (rowAbsSt rho r 2)) (keccakF1600 (rowAbsSt rho r 3)) (hLM 4 rfl rfl) F h114 hk6 ?_ hLen114 hArgs114 hSl114
  intro args119 stack119 ctx6 hLen119 hArgs119 hSl119
  refine tRun_sound (ctx := ctx6) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe0 none (fun _ h => nomatch h) 30 128 119 128 rowA119Sym a128 (gSlotsToBTrie rowSl119) sl128 F (gRunExpect_to_tRun h119) (fun args128 stack128 hLen128 hArgs128 hSl128 => ?_) args119 stack119 hLen119 hArgs119 (GSlotTrieMatches_of_gSlotsMatches (GSlotsMatches_of_trieSub hSub119 hSl119))
  unfold gCheckInit12Blocks at hBlk12; simp only [Bool.and_eq_true] at hBlk12
  rcases hBlk12 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB00, hB01⟩, hB02⟩, hB10⟩, hB11⟩, hB12⟩, hB20⟩, hB21⟩, hB22⟩, hB30⟩, hB31⟩, hB32⟩
  have hSt0 : ctx6.st 0 = rowAbsSt rho r 0 := hAbs 0; have hSt1 : ctx6.st 1 = rowAbsSt rho r 1 := hAbs 1; have hSt2 : ctx6.st 2 = rowAbsSt rho r 2 := hAbs 2; have hSt3 : ctx6.st 3 = rowAbsSt rho r 3 := hAbs 3
  have hSt4 : ctx6.st 4 = keccakF1600 (rowAbsSt rho r 0) := rfl; have hSt5 : ctx6.st 5 = keccakF1600 (rowAbsSt rho r 1) := rfl; have hSt6 : ctx6.st 6 = keccakF1600 (keccakF1600 (rowAbsSt rho r 0)) := rfl; have hSt7 : ctx6.st 7 = keccakF1600 (keccakF1600 (rowAbsSt rho r 1)) := rfl
  have hSt8 : ctx6.st 8 = keccakF1600 (rowAbsSt rho r 2) := rfl; have hSt9 : ctx6.st 9 = keccakF1600 (rowAbsSt rho r 3) := rfl; have hSt10 : ctx6.st 10 = keccakF1600 (keccakF1600 (rowAbsSt rho r 2)) := rfl; have hSt11 : ctx6.st 11 = keccakF1600 (keccakF1600 (rowAbsSt rho r 3)) := rfl
  have h504 : ∀ j < 4, (stack128.drop (30576 + 504 * j)).take 504 = CryptoGames.MLKEM.shake128FirstBlocks (seed34 rho r j) 3 := by
    have hFB : ∀ j : Nat, CryptoGames.SHA3.keccakExtractRate 21 (rowAbsSt rho r j) ++ CryptoGames.SHA3.keccakExtractRate 21 (keccakF1600 (rowAbsSt rho r j)) ++ CryptoGames.SHA3.keccakExtractRate 21 (keccakF1600 (keccakF1600 (rowAbsSt rho r j))) = CryptoGames.MLKEM.shake128FirstBlocks (seed34 rho r j) 3 := fun j => by
      simp [CryptoGames.MLKEM.shake128FirstBlocks, CryptoGames.SHA3.keccakSqueezeBlocks, rowAbsSt, List.append_assoc]
    intro j hj; match j, hj with
    | 0, _ => rw [stack_slice_504_eq (gCheckRate21_sound hLen128 hSl128 hB00) (gCheckRate21_sound hLen128 hSl128 hB11) (gCheckRate21_sound hLen128 hSl128 hB20)]; simp only [↓reduceIte, Bool.false_eq_true, hSt0, hSt4, hSt6]; exact hFB 0
    | 1, _ => rw [stack_slice_504_eq (gCheckRate21_sound hLen128 hSl128 hB01) (gCheckRate21_sound hLen128 hSl128 hB12) (gCheckRate21_sound hLen128 hSl128 hB21)]; simp only [↓reduceIte, hSt1, hSt5, hSt7]; exact hFB 1
    | 2, _ => rw [stack_slice_504_eq (gCheckRate21_sound hLen128 hSl128 hB02) (gCheckRate21_sound hLen128 hSl128 hB22) (gCheckRate21_sound hLen128 hSl128 hB31)]; simp only [↓reduceIte, Bool.false_eq_true, hSt2, hSt8, hSt10]; exact hFB 2
    | 3, _ => rw [stack_slice_504_eq (gCheckRate21_sound hLen128 hSl128 hB10) (gCheckRate21_sound hLen128 hSl128 hB30) (gCheckRate21_sound hLen128 hSl128 hB32)]; simp only [↓reduceIte, hSt3, hSt9, hSt11]; exact hFB 3
  refine Entails.trans (by sep_cancel : _ ⊢ (ptsTo (ab 0) .full stack128 ∗ Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk skBs ∗ F)) ?_
  refine gRejLoop_sound (ctx := ctx6) hStepJ rfl hAbBound initRejLoopCfg initRejLoopCfg_ok true (fun _ _ => Nat.zero_le 272) a128 sl128 (Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk skBs ∗ F) hRejEntry args128 stack128 hLen128 hArgs128 hSl128 ?_
  intro args166 stack166 cnts166 ctx166 hLen166 hCntsLe166 hArgs166 hSl166
  have hB : initRejLoopCfg.bufBaseOff = 30576 := rfl; have hS : initRejLoopCfg.laneStride = 504 := rfl; have hN : initRejLoopCfg.nChunks = 21 := rfl
  have hMin166 : ∀ j < 4, min 256 (cnts166 j) = min 256 (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed34 rho r j) 3)).length := fun j hj => by
    have hLen504 : 24 * 21 + 0 ≤ ((stack128.drop (30576 + 504 * j)).take 504).length := by rw [List.length_take, List.length_drop]; exact (show ∀ l, l = 34800 → j < 4 → 24 * 21 + 0 ≤ min 504 (l - (30576 + 504 * j)) from fun _ _ _ => by omega) _ hLen128 hj
    dsimp only [cnts166]; simp only [hj, ↓reduceIte, hB, hS, hN]; rw [min256_rejCountChunks _ _ _ _ hLen504]
    simp only [Nat.min_zero, Nat.zero_add, List.drop_zero, show (24 * 21 : Nat) = 504 by rfl, h504 j hj]
    rw [List.take_of_length_le (by rw [shake128FirstBlocks_length])]
  have hA6 : rowRefillSt rho r 0 6 = ctx6.st 6 := by rw [hSt6]; simp only [rowRefillSt, CryptoGames.SHA3.keccakPermuteN]
  have hA7 : rowRefillSt rho r 0 7 = ctx6.st 7 := by rw [hSt7]; simp only [rowRefillSt, CryptoGames.SHA3.keccakPermuteN]
  have hA10 : rowRefillSt rho r 0 10 = ctx6.st 10 := by rw [hSt10]; simp only [rowRefillSt, CryptoGames.SHA3.keccakPermuteN]
  have hA11 : rowRefillSt rho r 0 11 = ctx6.st 11 := by rw [hSt11]; simp only [rowRefillSt, CryptoGames.SHA3.keccakPermuteN]
  have hStEq166 : ctx166.st = ctx6.st := rfl; dsimp only [rho] at hA6 hA7 hA10 hA11 hMin166; rw [← hStEq166] at hA6 hA7 hA10 hA11
  have hArgs166' : List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r 0) cnts166 r)) (a128.take 1 ++ a128.drop 3) args166 :=
    List.forall₂_iff_get.mpr ⟨hArgs166.length_eq, fun i h1 h2 => GVal.Matches_st_agree_35 (ctx := ctx166) (ctx' := mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r 0) cnts166 r) rfl rfl rfl rfl rfl rfl rfl hA6 hA7 hA10 hA11 ((List.all_eq_true.mp hKeepA166) _ (List.getElem_mem h1)) ((List.forall₂_iff_get.mp hArgs166).2 i h1 h2)⟩
  have hSl166' : GSlotTrieMatches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r 0) cnts166 r) stack166 (gRejExitSlots sl128) :=
    GSlotTrieMatches_st_agree_35 (ctx := ctx166) (ctx' := mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r 0) cnts166 r) rfl rfl rfl rfl rfl rfl rfl hA6 hA7 hA10 hA11 (gRejExitSlots_keepPair35 sl128) hSl166
  have hAb6 : ctx6.ab0 = ab 0 := rfl; have hEx166 : initRejLoopCfg.exitBid = 166 := rfl; rw [hAb6, hEx166]
  exact Entails.trans (by sep_cancel) (hCont cnts166 args166 stack166 hLen166 hCntsLe166 hMin166 hArgs166' hSl166')

private theorem step_refill_iter {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {skPtr : BitVec 64} {dqSk : Dfrac} {skBs : List (BitVec 8)}
    {jump : BlockId → List Val → SepProp} (hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    (hAlign : (ab 0).toNat % 16 = 0) (hAbBound : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (r extra : Nat) (a173 a225 : List GVal) (sl173 : GSlots) (sl225 : GSlotTrie) (F : SepProp) (hBody : gRunRefillBody a173 (gSlotsToBTrie sl173) = some (a225, sl225))
    (hCont : ∀ (cnts' : Nat → Nat) (args225 : List Val) (stack225 : List (BitVec 8)),
      stack225.length = 34800 → (∀ j < 4, cnts' j ≤ 272) →
      (∀ j < 4, min 256 (cnts' j) = min 256 (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed34 ((skBs.drop 3072).take 32) r j) (extra + 1 + 3))).length) →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r (extra + 1)) cnts' r)) a225 args225 →
      GSlotTrieMatches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r (extra + 1)) cnts' r) stack225 sl225 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack225 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ jump 225 args225) :
    ∀ (cnts : Nat → Nat) (args173 : List Val) (stack173 : List (BitVec 8)),
      stack173.length = 34800 → (∀ j < 4, cnts j ≤ 272) →
      (∀ j < 4, min 256 (cnts j) = min 256 (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed34 ((skBs.drop 3072).take 32) r j) (extra + 3))).length) →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r extra) cnts r)) a173 args173 →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r extra) cnts r) stack173 sl173 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack173 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ jump 173 args173 := by
  intro cnts args173 stack173 hLen173 hCntLe hMin hArgs173 hSl173
  let rho := (skBs.drop 3072).take 32; let ctx0 := mkGCtx pl (ab 0) skPtr skBs (rowRefillSt rho r extra) cnts r
  unfold gRunRefillBody at hBody; simp only [bind] at hBody
  rcases Option.bind_eq_some_iff.mp hBody with ⟨⟨a174, sl174⟩, h173, hBody⟩; rcases Option.bind_eq_some_iff.mp hBody with ⟨⟨a178, sl178⟩, hk7, hBody⟩
  rcases Option.bind_eq_some_iff.mp hBody with ⟨⟨a180, sl180⟩, h178, hBody⟩; rcases Option.bind_eq_some_iff.mp hBody with ⟨⟨a184, sl184⟩, hk8, hBody⟩
  rcases Option.bind_eq_some_iff.mp hBody with ⟨⟨a187, sl187⟩, h184, hEnd⟩
  split at hEnd; swap; · cases hEnd
  rename_i hEndC; simp only [Option.some.injEq, Prod.mk.injEq] at hEnd; rcases hEnd with ⟨rfl, rfl⟩
  simp only [Bool.and_eq_true] at hEndC; rcases hEndC with ⟨⟨hBlk4, hRejEntry⟩, hKeepA225⟩
  have hLM : ∀ {ctx : GCtx} {s0 s1 : KeccakState} (p : Nat), ctx.st (2 * p) = s0 → ctx.st (2 * p + 1) = s1 →
      ∀ (k : Nat) (gv : GVal) (v : Val), k < 25 → (gv == .lane p k) = true → gv.Matches ctx v →
      v = .v128 (KeccakNeonDefs.dualLane s0 s1 k) := fun _ h0 h1 _ _ _ _ hC hM => by rw [gVal_eq_of_beq hC] at hM; rw [← h0, ← h1]; exact hM
  refine gStepRunKeccak_sound (ctx := ctx0) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe k7Cfg k7_check k7_nd_ok _ 3 (rowRefillSt rho r extra 6) (rowRefillSt rho r extra 7) (hLM 3 rfl rfl) F h173 hk7 ?_ hLen173 hArgs173 (GSlotTrieMatches_of_gSlotsMatches hSl173)
  intro args178 stack178 ctx1 hLen178 hArgs178 hSl178
  refine gStepRunKeccak_sound (ctx := ctx1) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe k8Cfg k8_check k8_nd_ok _ 5 (rowRefillSt rho r extra 10) (rowRefillSt rho r extra 11) (hLM 5 (by simp only [ctx1, ctx0, updatePair]; rfl) (by simp only [ctx1, ctx0, updatePair]; rfl)) F h178 hk8 ?_ hLen178 hArgs178 hSl178
  intro args184 stack184 ctx2 hLen184 hArgs184 hSl184
  refine tRun_sound (ctx := ctx2) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe none (fun _ h => nomatch h) 20 187 184 187 a184 a187 sl184 sl187 F (gRunExpect_to_tRun h184) (fun args187 stack187 hLen187 hArgs187 hSl187 => ?_) args184 stack184 hLen184 hArgs184 hSl184
  have hE : extra + 1 + 2 = (extra + 2) + 1 := Nat.add_right_comm extra 1 2
  have hSt6 : rowRefillSt rho r (extra + 1) 6 = ctx2.st 6 := by simp only [ctx2, ctx1, updatePair, Nat.reduceMul, Nat.reduceAdd, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, rowRefillSt, hE, keccakPermuteN_succ_eq]
  have hSt7 : rowRefillSt rho r (extra + 1) 7 = ctx2.st 7 := by simp only [ctx2, ctx1, updatePair, Nat.reduceMul, Nat.reduceAdd, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, rowRefillSt, hE, keccakPermuteN_succ_eq]
  have hSt10 : rowRefillSt rho r (extra + 1) 10 = ctx2.st 10 := by simp only [ctx2, updatePair, Nat.reduceMul, beq_self_eq_true, ↓reduceIte, rowRefillSt, hE, keccakPermuteN_succ_eq]
  have hSt11 : rowRefillSt rho r (extra + 1) 11 = ctx2.st 11 := by simp only [ctx2, updatePair, Nat.reduceMul, Nat.reduceAdd, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, rowRefillSt, hE, keccakPermuteN_succ_eq]
  unfold gCheckRefill4Blocks at hBlk4; simp only [Bool.and_eq_true] at hBlk4; rcases hBlk4 with ⟨⟨⟨hB0, hB1⟩, hB2⟩, hB3⟩
  have h168 : ∀ j < 4, (stack187.drop (28496 + 168 * j)).take 168 = CryptoGames.SHA3.shake128BlockAt (seed34 rho r j) (extra + 3) := fun j hj => by
    have hE3 : extra + 1 + 2 = extra + 3 := Nat.add_assoc extra 1 2
    match j, hj with
    | 0, _ => rw [gCheckRate21_sound hLen187 hSl187 hB0]; simp only [Bool.false_eq_true, ↓reduceIte, ← hSt6, rowRefillSt, CryptoGames.SHA3.shake128BlockAt, rowAbsSt, hE3]
    | 1, _ => rw [gCheckRate21_sound hLen187 hSl187 hB1]; simp only [↓reduceIte, ← hSt7, rowRefillSt, CryptoGames.SHA3.shake128BlockAt, rowAbsSt, hE3]
    | 2, _ => rw [gCheckRate21_sound hLen187 hSl187 hB2]; simp only [Bool.false_eq_true, ↓reduceIte, ← hSt10, rowRefillSt, CryptoGames.SHA3.shake128BlockAt, rowAbsSt, hE3]
    | 3, _ => rw [gCheckRate21_sound hLen187 hSl187 hB3]; simp only [↓reduceIte, ← hSt11, rowRefillSt, CryptoGames.SHA3.shake128BlockAt, rowAbsSt, hE3]
  refine Entails.trans (by sep_cancel : _ ⊢ (ptsTo (ab 0) .full stack187 ∗ Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk skBs ∗ F)) ?_
  refine gRejLoop_sound (ctx := ctx2) hStepJ rfl hAbBound refillRejLoopCfg refillRejLoopCfg_ok false (fun _ _ => Nat.le_trans (Nat.min_le_left 256 _) (by decide)) a187 sl187 (Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk skBs ∗ F) hRejEntry args187 stack187 hLen187 hArgs187 hSl187 ?_
  intro args225 stack225 cnts225 ctx225 hLen225 hCntsLe225 hArgs225 hSl225
  have hB : refillRejLoopCfg.bufBaseOff = 28496 := rfl; have hS : refillRejLoopCfg.laneStride = 168 := rfl; have hN : refillRejLoopCfg.nChunks = 7 := rfl
  have hMin225 : ∀ j < 4, min 256 (cnts225 j) = min 256 (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed34 ((skBs.drop 3072).take 32) r j) (extra + 1 + 3))).length := fun j hj => by
    have hLen168 : 24 * 7 + 0 ≤ ((stack187.drop (28496 + 168 * j)).take 168).length := by rw [List.length_take, List.length_drop]; exact (show ∀ l, l = 34800 → j < 4 → 24 * 7 + 0 ≤ min 168 (l - (28496 + 168 * j)) from fun _ _ _ => by omega) _ hLen187 hj
    dsimp only [cnts225]; simp only [hj, Bool.false_eq_true, ↓reduceIte, hB, hS, hN, ctx2, ctx1, ctx0]; rw [min256_rejCountChunks _ _ _ _ hLen168]
    simp only [List.drop_zero, show (24 * 7 : Nat) = 168 by rfl, h168 j hj, hMin j hj]
    have hT : (CryptoGames.SHA3.shake128BlockAt (seed34 rho r j) (extra + 3)).take 168 = CryptoGames.SHA3.shake128BlockAt (seed34 rho r j) (extra + 3) := List.take_of_length_le (by rw [shake128BlockAt_length])
    rw [hT, Nat.add_right_comm extra 1 3, parseRej12Candidates_shake128FirstBlocks_succ (seed34 ((skBs.drop 3072).take 32) r j) (extra + 3), List.length_append]
    dsimp only [rho]; exact (show ∀ a b : Nat, min 256 (min 256 (min 256 a) + b) = min 256 (a + b) from fun _ _ => by omega) _ _
  have hStEq225 : ctx225.st = ctx2.st := rfl; dsimp only [rho] at hSt6 hSt7 hSt10 hSt11; rw [← hStEq225] at hSt6 hSt7 hSt10 hSt11
  have hArgs225' : List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r (extra + 1)) cnts225 r)) (a187.take 1 ++ a187.drop 3) args225 :=
    List.forall₂_iff_get.mpr ⟨hArgs225.length_eq, fun i h1 h2 => GVal.Matches_st_agree_35 (ctx := ctx225) (ctx' := mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r (extra + 1)) cnts225 r) rfl rfl rfl rfl rfl rfl rfl hSt6 hSt7 hSt10 hSt11 ((List.all_eq_true.mp hKeepA225) _ (List.getElem_mem h1)) ((List.forall₂_iff_get.mp hArgs225).2 i h1 h2)⟩
  have hSl225' : GSlotTrieMatches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r (extra + 1)) cnts225 r) stack225 (gRejExitSlots sl187) :=
    GSlotTrieMatches_st_agree_35 (ctx := ctx225) (ctx' := mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r (extra + 1)) cnts225 r) rfl rfl rfl rfl rfl rfl rfl hSt6 hSt7 hSt10 hSt11 (gRejExitSlots_keepPair35 sl187) hSl225
  have hAb2 : ctx2.ab0 = ab 0 := rfl; have hEx225 : refillRejLoopCfg.exitBid = 225 := rfl; rw [hAb2, hEx225]
  exact Entails.trans (by sep_cancel) (hCont cnts225 args225 stack225 hLen225 hCntsLe225 hMin225 hArgs225' hSl225')

private theorem step_to_173_of_check {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {skPtr : BitVec 64} {dqSk : Dfrac} {skBs : List (BitVec 8)}
    {jump : BlockId → List Val → SepProp} (hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    (hAlign : (ab 0).toNat % 16 = 0) (hAbBound : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    {ctx : GCtx} (hPl : ctx.pl = pl) (hAb0 : ab 0 = ctx.ab0) (hSk : ctx.skPtr = skPtr) (hRho : ctx.rho = (skBs.drop 3072).take 32)
    (hCnts : ∀ j < 4, ctx.cnts j ≤ 272) (hNotAll : ∃ j < 4, ctx.cnts j < 256)
    (fromBid : BlockId) (aFrom a173 : List GVal) (slFrom : GSlotTrie) (sl173 : List GSlot) (F : SepProp)
    (hChk : gCheckAll15To173 fromBid aFrom slFrom a173 sl173 = true)
    (hCont : ∀ (args173 : List Val) (stack173 : List (BitVec 8)), stack173.length = 34800 →
      List.Forall₂ (GVal.Matches ctx) a173 args173 → GSlotsMatches ctx stack173 sl173 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack173 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ jump 173 args173) :
    ∀ (argsFrom : List Val) (stackFrom : List (BitVec 8)), stackFrom.length = 34800 →
      List.Forall₂ (GVal.Matches ctx) aFrom argsFrom → GSlotTrieMatches ctx stackFrom slFrom →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stackFrom ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ jump fromBid argsFrom := by
  intro argsFrom stackFrom hLen hArgs hSl
  have hM := (List.all_eq_true.mp hChk) (cntsMask ctx.cnts) (List.mem_range.mpr (cntsMask_lt_15 hNotAll))
  cases hRun : gRunExpect (some (maskFn (cntsMask ctx.cnts))) 20 173 fromBid aFrom slFrom with | none => simp [hRun] at hM | some res =>
  rcases res with ⟨aM, slM⟩; simp only [hRun, Bool.and_eq_true] at hM
  have hAEq := gValList_eq_of_beq hM.1; subst hAEq; subst hPl; subst hSk; rw [hAb0]
  exact tRun_sound hStepJ hAb0 (hAb0 ▸ hAlign) (hAb0 ▸ hAbBound) hSkBound hSkLen hRho hCnts (some (maskFn (cntsMask ctx.cnts)))
    (fun _ h => by cases h; exact maskFn_cntsMask ctx.cnts) 20 173 fromBid 173 aFrom a173 slFrom slM F (gRunExpect_to_tRun hRun)
    (fun args173 stack173 hLen173 hArgs173 hSlM => by rw [← hAb0]; exact hCont args173 stack173 hLen173 hArgs173 (GSlotsMatches_of_trieSub hM.2 hSlM))
    argsFrom stackFrom hLen hArgs hSl

private theorem diverge_from_b173 {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {skPtr : BitVec 64} {dqSk : Dfrac} {skBs : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (hAbBound : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (i₀ : Nat) (hDiv : ¬ RowTerm4 ((skBs.drop 3072).take 32) i₀) (F : SepProp) :
    ∀ (extra : Nat) (cnts : Nat → Nat) (args173 : List Val) (stack173 : List (BitVec 8)),
      stack173.length = 34800 → (∀ j < 4, cnts j ≤ 272) →
      (∀ j < 4, min 256 (cnts j) = min 256 (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed34 ((skBs.drop 3072).take 32) i₀ j) (extra + 3))).length) →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) i₀ extra) cnts i₀)) rowA173Sym args173 →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) i₀ extra) cnts i₀) stack173 rowSl173 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack173 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ wpP (kyberDecDivEnvCtx pl) ab 173 args173 := by
  let rho := (skBs.drop 3072).take 32
  rcases checkRowRefillSym_spec row_refill_sym_ok with ⟨sl225, hBody, _, h225To173⟩
  let Inv : List Val → SepProp := fun args =>
    AtomSep.sepExists fun extra : Nat => AtomSep.sepExists fun cnts : Nat → Nat => AtomSep.sepExists fun stack : List (BitVec 8) =>
      ⌜stack.length = 34800 ∧ (∀ j < 4, cnts j ≤ 272) ∧
       (∀ j < 4, min 256 (cnts j) = min 256 (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed34 rho i₀ j) (extra + 3))).length) ∧
       List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt rho i₀ extra) cnts i₀)) rowA173Sym args ∧
       GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt rho i₀ extra) cnts i₀) stack rowSl173⌝ ∗
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack ∗ ptsTo skPtr dqSk skBs ∗ F)
  have hPack : ∀ extra cnts args stack, stack.length = 34800 → (∀ j < 4, cnts j ≤ 272) →
      (∀ j < 4, min 256 (cnts j) = min 256 (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed34 rho i₀ j) (extra + 3))).length) →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt rho i₀ extra) cnts i₀)) rowA173Sym args →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt rho i₀ extra) cnts i₀) stack rowSl173 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ Inv args := fun extra cnts _ stack h1 h2 h3 h4 h5 => by
    dsimp only [Inv]; refine Entails.trans ?_ (sepExists_intro _ extra); refine Entails.trans ?_ (sepExists_intro _ cnts); refine Entails.trans ?_ (sepExists_intro _ stack); exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5⟩ (Entails.refl _)
  have hLoop : ∀ args, Inv args ⊢ wpP (kyberDecDivEnvCtx pl) ab 173 args :=
    ProofLib.V4.wpBlockPartial_loop arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} mlkemV5KyberDec_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) 173 Inv
      fun jump hBack _ hStepJ vs => sepExists_elim fun extra => sepExists_elim fun cnts => sepExists_elim fun stack =>
        pure_sep_elim_l fun ⟨hLen, hCnts, hMin, hArgs, hSl⟩ =>
          let jump1 : BlockId → List Val → SepProp := fun b ws => if b = 173 then wpPStep (kyberDecDivEnvCtx pl) ab jump 173 ws else jump b ws
          have hJ1ToJ : ∀ b ws, jump1 b ws ⊢ jump b ws := fun b ws =>
            if hEq : b = 173 then by dsimp only [jump1]; simp only [hEq, ↓reduceIte]; exact hStepJ 173 ws
            else by dsimp only [jump1]; simp only [hEq, ↓reduceIte]; exact Entails.refl _
          have hStepJ1 : ∀ b ws, wpPStep (kyberDecDivEnvCtx pl) ab jump1 b ws ⊢ jump1 b ws := fun b ws =>
            Entails.trans (ProofLib.V4.wpBlockStep_mono arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} mlkemV5KyberDec_l1 ab hJ1ToJ (fun _ => Entails.refl _) (fun _ => Entails.refl _) (fun _ _ h => h) b ws)
              (if hEq : b = 173 then by dsimp only [jump1]; simp only [hEq, ↓reduceIte]; exact Entails.refl _
               else by dsimp only [jump1]; simp only [hEq, ↓reduceIte]; exact hStepJ b ws)
          step_refill_iter (jump := jump1) hStepJ1 hAlign hAbBound hSkBound hSkLen i₀ extra rowA173Sym rowA225Sym rowSl173 sl225 F hBody
            (fun cnts' args225 stack225 hLen225 hCnts' hMin' hArgs225 hSl225 =>
              have hNotAll : ∃ j < 4, cnts' j < 256 := by rcases not_rowTerm4_some_lt256 hDiv (extra + 1) with ⟨j, hj, hlt⟩; have := hMin' j hj; exact ⟨j, hj, by omega⟩
              step_to_173_of_check hStepJ hAlign hAbBound hSkBound hSkLen rfl rfl rfl rfl hCnts' hNotAll 225 rowA225Sym rowA173Sym sl225 rowSl173 F h225To173
                (fun args173' stack173' hLen173' hArgs173' hSl173' => Entails.trans (hPack (extra + 1) cnts' args173' stack173' hLen173' hCnts' hMin' hArgs173' hSl173') (hBack args173')) args225 stack225 hLen225 hArgs225 hSl225)
            cnts vs stack hLen hCnts hMin hArgs hSl
  exact fun extra cnts args173 stack173 h1 h2 h3 h4 h5 => Entails.trans (hPack extra cnts args173 stack173 h1 h2 h3 h4 h5) (hLoop args173)

private theorem step_term_row {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {skPtr : BitVec 64} {dqSk : Dfrac} {skBs : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (hAbBound : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (r : Nat) (hr3 : r < 3) (hTerm : RowTerm4 ((skBs.drop 3072).take 32) r)
    (hPreOk : checkRowPre r = true) (F : SepProp)
    (hCont : ∀ (argsNext : List Val) (stackNext : List (BitVec 8)), stackNext.length = 34800 →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (fun _ => Array.replicate 25 0#64) (fun _ => 0) (r + 1))) (rowA90 (r + 1)) argsNext →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (fun _ => Array.replicate 25 0#64) (fun _ => 0) (r + 1)) stackNext rowSl90 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stackNext ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ wpP (kyberDecDivEnvCtx pl) ab 90 argsNext) :
    ∀ (args90 : List Val) (stack90 : List (BitVec 8)), stack90.length = 34800 →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (fun _ => Array.replicate 25 0#64) (fun _ => 0) r)) (rowA90 r) args90 →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (fun _ => Array.replicate 25 0#64) (fun _ => 0) r) stack90 rowSl90 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack90 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ wpP (kyberDecDivEnvCtx pl) ab 90 args90 := by
  let rho := (skBs.drop 3072).take 32
  have hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx pl) ab (wpP (kyberDecDivEnvCtx pl) ab) b vs ⊢ wpP (kyberDecDivEnvCtx pl) ab b vs :=
    fun b vs => ProofLib.V4.wpBlockPartial_fold arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} mlkemV5KyberDec_l1 ab _ _ _ b vs
  rcases checkRowPost3_spec row_119_to_166_ok with ⟨sl166, hPost, hSl166Sub, hSl166Done⟩
  rcases checkRowRefillSym_spec row_refill_sym_ok with ⟨sl225, hBody, hSl225Done, h225To173⟩
  have h233To90 := (List.all_eq_true.mp row_233_to_90_ok) r (List.mem_range.mpr hr3)
  have hExit90 : ∀ fromBid aFrom slFrom stX cntsX argsFrom stackFrom, (∀ j < 4, cntsX j ≤ 272) → (∀ j < 4, 256 ≤ cntsX j) →
      gCheckDoneSeg 229 fromBid aFrom rowSlDone rowA229Sym rowSl90 = true →
      gTrieSub rowSlDone slFrom = true → stackFrom.length = 34800 →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs stX cntsX r)) aFrom argsFrom →
      GSlotTrieMatches (mkGCtx pl (ab 0) skPtr skBs stX cntsX r) stackFrom slFrom →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stackFrom ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ wpP (kyberDecDivEnvCtx pl) ab fromBid argsFrom := by
    intro fromBid aFrom slFrom stX cntsX argsFrom stackFrom hCnts hAllDone hDChk hSlD hLen hArgs hSl
    have hDoneFn : ∀ df, some (fun _ : Nat => true) = some df → ∀ j < 4, df j = decide (256 ≤ cntsX j) :=
      fun _ h j hj => by cases h; simp [hAllDone j hj]
    rcases gCheckDoneSeg_spec hDChk with ⟨sl229, hR1, hSub229⟩
    rcases gCheckDoneSeg_spec row_229_to_233_ok with ⟨sl233, hR2, hSub233⟩
    rcases gCheckDoneSeg_spec h233To90 with ⟨slN, hR3, hSubN⟩
    refine tRun_sound (ctx := mkGCtx pl (ab 0) skPtr skBs stX cntsX r) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCnts (some fun _ => true)
      hDoneFn 30 229 fromBid 229 aFrom rowA229Sym (gSlotsToBTrie rowSlDone) sl229 F (gRunExpect_to_tRun hR1)
      (fun args229 stack229 hLen229 hArgs229 hSl229 =>
        tRun_sound (ctx := mkGCtx pl (ab 0) skPtr skBs stX cntsX r) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCnts (some fun _ => true)
          hDoneFn 30 233 229 233 rowA229Sym rowA233Sym (gSlotsToBTrie rowSl90) sl233 F (gRunExpect_to_tRun hR2)
          (fun args233 stack233 hLen233 hArgs233 hSl233 =>
            tRun_sound (ctx := mkGCtx pl (ab 0) skPtr skBs stX cntsX r) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCnts (some fun _ => true)
              hDoneFn 30 90 233 90 (rowA233Sym.map (GVal.instRow r)) (rowA90 (r + 1)) (gSlotsToBTrie rowSl90) slN F (gRunExpect_to_tRun hR3)
              (fun argsN stackN hLenN hArgsN hSlN => by
                have hSlSub := GSlotsMatches_of_trieSub hSubN hSlN
                exact hCont argsN stackN hLenN
                  (List.forall₂_iff_get.mpr ⟨hArgsN.length_eq, fun i h1 h2 => by
                    have hC := (List.all_eq_true.mp (rowA90_clean (r + 1))) _ (List.getElem_mem h1); simp only [Bool.and_eq_true] at hC
                    exact GVal.Matches_updateStCnts hC.1.1 hC.1.2 hC.2 ((List.forall₂_iff_get.mp hArgsN).2 i h1 h2)⟩)
                  (fun sl hMem => by
                    have hC := (List.all_eq_true.mp rowSl90_clean) sl hMem; simp only [Bool.and_eq_true] at hC
                    have ⟨h1, h2⟩ := hSlSub sl hMem; exact ⟨h1, GVal.Matches_updateStCnts hC.1.1 hC.1.2 hC.2 h2⟩))
              args233 stack233 hLen233 (GVal.Matches_instRow_list.mpr hArgs233) (GSlotTrieMatches_of_gSlotsMatches (GSlotsMatches_of_trieSub hSub233 hSl233)))
          args229 stack229 hLen229 hArgs229 (GSlotTrieMatches_of_gSlotsMatches (GSlotsMatches_of_trieSub hSub229 hSl229)))
      argsFrom stackFrom hLen hArgs (GSlotTrieMatches_of_gSlotsMatches (GSlotsMatches_of_trieSub hSlD hSl))
  rcases rowTerm4_witness hTerm with ⟨W, hW⟩
  have hFrom173 : ∀ rem extra, extra + rem = W → ∀ cnts args173 stack173, stack173.length = 34800 → (∀ j < 4, cnts j ≤ 272) →
      (∀ j < 4, min 256 (cnts j) = min 256 (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed34 rho r j) (extra + 3))).length) →
      (∃ j < 4, cnts j < 256) →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt rho r extra) cnts r)) rowA173Sym args173 →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt rho r extra) cnts r) stack173 rowSl173 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack173 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ wpP (kyberDecDivEnvCtx pl) ab 173 args173 := by
    intro rem; induction rem with
    | zero => intro extra hEq cnts _ _ _ _ hMin ⟨j, hj, hlt⟩ _ _; have := hMin j hj; have := hW j hj; dsimp only [rho] at *; rw [show extra = W by omega] at *; omega
    | succ rem' ih =>
        intro extra hEq cnts args173 stack173 hLen173 hCnts hMin _ hArgs173 hSl173
        refine Entails.trans (step_refill_iter hStepJ hAlign hAbBound hSkBound hSkLen r extra rowA173Sym rowA225Sym rowSl173 sl225 F hBody
          (fun cnts' args225 stack225 hLen225 hCnts' hMin' hArgs225 hSl225 => by
            by_cases hAll : ∀ j < 4, 256 ≤ cnts' j
            · exact hExit90 225 rowA225Sym sl225 _ cnts' args225 stack225 hCnts' hAll row_225_to_229_ok hSl225Done hLen225 hArgs225 hSl225
            · have hNotAll : ∃ j < 4, cnts' j < 256 := by by_contra hNo; exact hAll fun j hj => by by_contra hlt; exact hNo ⟨j, hj, Nat.lt_of_not_le hlt⟩
              exact step_to_173_of_check hStepJ hAlign hAbBound hSkBound hSkLen rfl rfl rfl rfl hCnts' hNotAll 225 rowA225Sym rowA173Sym sl225 rowSl173 F h225To173
                (fun args173' stack173' hLen173' hArgs173' hSl173' => ih (extra + 1) (by omega) cnts' args173' stack173' hLen173' hCnts' hMin' hNotAll hArgs173' hSl173')
                args225 stack225 hLen225 hArgs225 hSl225)
          cnts args173 stack173 hLen173 hCnts hMin hArgs173 hSl173) (Entails.refl _)
  intro args90 stack90 hLen90 hArgs90 hSl90
  refine step_row_to_b166 hStepJ hAlign hAbBound hSkBound hSkLen r hPreOk hPost F
    (fun cnts args166 stack166 hLen166 hCnts hMin hArgs166 hSl166 => by
      by_cases hAll : ∀ j < 4, 256 ≤ cnts j
      · exact hExit90 166 rowA166Sym sl166 _ cnts args166 stack166 hCnts hAll row_166_to_229_ok hSl166Done hLen166 hArgs166 hSl166
      · have hNotAll : ∃ j < 4, cnts j < 256 := by by_contra hNo; exact hAll fun j hj => by by_contra hlt; exact hNo ⟨j, hj, Nat.lt_of_not_le hlt⟩
        exact step_to_173_of_check hStepJ hAlign hAbBound hSkBound hSkLen rfl rfl rfl rfl hCnts hNotAll 166 rowA166Sym rowA173Sym (gSlotsToBTrie rowSl166) rowSl173 F row_166_to_173_ok
          (fun args173 stack173 hLen173 hArgs173 hSl173 => hFrom173 W 0 (by omega) cnts args173 stack173 hLen173 hCnts hMin hNotAll hArgs173 hSl173)
          args166 stack166 hLen166 hArgs166 (GSlotTrieMatches_of_gSlotsMatches (GSlotsMatches_of_trieSub hSl166Sub hSl166)))
    args90 stack90 _ _ hLen90 (fun _ _ => rfl) hArgs90 hSl90

private theorem diverge_row {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {skPtr : BitVec 64} {dqSk : Dfrac} {skBs : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (hAbBound : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (i₀ : Nat) (hDiv : ¬ RowTerm4 ((skBs.drop 3072).take 32) i₀)
    (hPreOk : checkRowPre i₀ = true) (F : SepProp) :
    ∀ (args90 : List Val) (stack90 : List (BitVec 8)), stack90.length = 34800 →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (fun _ => Array.replicate 25 0#64) (fun _ => 0) i₀)) (rowA90 i₀) args90 →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (fun _ => Array.replicate 25 0#64) (fun _ => 0) i₀) stack90 rowSl90 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack90 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ wpP (kyberDecDivEnvCtx pl) ab 90 args90 := by
  have hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx pl) ab (wpP (kyberDecDivEnvCtx pl) ab) b vs ⊢ wpP (kyberDecDivEnvCtx pl) ab b vs :=
    fun b vs => ProofLib.V4.wpBlockPartial_fold arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} mlkemV5KyberDec_l1 ab _ _ _ b vs
  rcases checkRowPost3_spec row_119_to_166_ok with ⟨sl166, hPost, hSl166Sub, _⟩
  exact fun args90 stack90 hLen90 hArgs90 hSl90 =>
    step_row_to_b166 hStepJ hAlign hAbBound hSkBound hSkLen i₀ hPreOk hPost F
      (fun cnts args166 stack166 hLen166 hCnts hMin hArgs166 hSl166 =>
        have hNotAll : ∃ j < 4, cnts j < 256 := by rcases not_rowTerm4_some_lt256 hDiv 0 with ⟨j, hj, hlt⟩; have := hMin j hj; simp only [Nat.zero_add] at hlt; exact ⟨j, hj, by omega⟩
        step_to_173_of_check hStepJ hAlign hAbBound hSkBound hSkLen rfl rfl rfl rfl hCnts hNotAll 166 rowA166Sym rowA173Sym (gSlotsToBTrie rowSl166) rowSl173 F row_166_to_173_ok
          (fun args173 stack173 hLen173 hArgs173 hSl173 => diverge_from_b173 hAlign hAbBound hSkBound hSkLen i₀ hDiv F 0 cnts args173 stack173 hLen173 hCnts hMin hArgs173 hSl173)
          args166 stack166 hLen166 hArgs166 (GSlotTrieMatches_of_gSlotsMatches (GSlotsMatches_of_trieSub hSl166Sub hSl166)))
      args90 stack90 _ _ hLen90 (fun _ _ => rfl) hArgs90 hSl90

private theorem kyberDecDiv_wp_main {pl : LinkPlacement} (_hpl : Kyber1024Placement pl) (_hk : KeccakNeonContracts pl)
    {sretPtr skPtr ctPtr : BitVec 64} {dqSk dqCt : Dfrac} {skBs ctBs : List (BitVec 8)}
    (hsk_len : skBs.length = 3168) (hct_len : ctBs.length = 1568) (hdiv : ¬ Kyber1024DecapsTerminates skBs)
    (ab : AllocaId → BitVec 64) (hAb : FrameChunksAbLayout mlkemV5KyberDec_hints.frameSize mlkemV5KyberDec_hints.chunks ab) :
    (Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗ allocaRes mlkemV5KyberDec_l1.allocas ab) ⊢
    wpP (kyberDecDivEnvCtx pl) ab 0 [.int .w64 sretPtr, .int .w64 skPtr, .int .w64 ctPtr] := by
  have hAlign := ab0_mod16_of_frameChunks hAb
  have hAllocaEq : allocaRes mlkemV5KyberDec_l1.allocas ab = (⌜(ab 0).toNat + 34800 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 34800 ∗ emp) :=
    ProofLib.Arm64.V4.allocaRes_singleton _ ab
  have hLim : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
  have hSkVa : ptsTo skPtr dqSk skBs ⊢ ⌜skPtr.toNat + 3168 ≤ Arm64.USER_VA_LIMIT⌝ ∗ ptsTo skPtr dqSk skBs := by
    have h1 := AtomSep.ptsTo_va_bound (addr := skPtr) (dq := dqSk) (bs := skBs) (by intro h; simp [h] at hsk_len)
    rw [hsk_len] at h1; rw [← AtomSep.pers_and_eq_sepConj]; exact AtomSep.sepAnd_intro h1 (Entails.refl _)
  have hAbPure : allocaRes mlkemV5KyberDec_l1.allocas ab ⊢ ⌜(ab 0).toNat + 34800 ≤ 2 ^ 64⌝ ∗ allocaRes mlkemV5KyberDec_l1.allocas ab := by
    rw [hAllocaEq]; exact pure_sep_elim_l fun h => pure_sepConj_intro_left h (pure_sepConj_intro_left h (Entails.refl _))
  refine Entails.trans (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hSkVa (sepConj_mono (Entails.refl _) hAbPure)))
    (by sep_cancel : _ ⊢ (⌜(ab 0).toNat + 34800 ≤ 2 ^ 64⌝ ∗ ⌜skPtr.toNat + 3168 ≤ Arm64.USER_VA_LIMIT⌝ ∗
      (Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗ allocaRes mlkemV5KyberDec_l1.allocas ab))))
    (pure_sep_elim_l fun hAbBound => pure_sep_elim_l fun hSkVaB => ?_)
  have hSkBound : skPtr.toNat + 3168 ≤ 2 ^ 64 := by omega
  have hB88 := b88_to_90_ok; unfold checkB88To90 at hB88
  cases h88 : gRunExpect none 20 90 88 b88InitArgs (gSlotsToBTrie b88InitSlots) with | none => simp [h88] at hB88 | some r90 =>
  rcases r90 with ⟨a90_0, sl90_0⟩; simp only [h88, Bool.and_eq_true] at hB88
  have hA90Eq := gValList_eq_of_beq hB88.1; subst hA90Eq
  refine step_b0_to_b88 hAb hsk_len hct_len fun stack88 hLen88 h2192 h264 => ?_
  let ctx0 := mkGCtx pl (ab 0) skPtr skBs (fun _ => Array.replicate 25 0#64) (fun _ => 0)
  have hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx pl) ab (wpP (kyberDecDivEnvCtx pl) ab) b vs ⊢ wpP (kyberDecDivEnvCtx pl) ab b vs :=
    fun b vs => ProofLib.V4.wpBlockPartial_fold arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} mlkemV5KyberDec_l1 ab _ _ _ b vs
  have hSl88 : GSlotsMatches ctx0 stack88 b88InitSlots := fun sl hMem => by
    simp only [b88InitSlots, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact ⟨by decide, by simpa [GVal.Matches, gBases, ctx0] using h2192⟩
    · exact ⟨by decide, by simpa [GVal.Matches, gBases, ctx0] using h264⟩
  refine tRun_sound (ctx := ctx0) hStepJ rfl hAlign hAbBound hSkBound hsk_len rfl (fun _ _ => Nat.zero_le _) none (fun _ h => nomatch h)
    20 90 88 90 b88InitArgs (rowA90 0) (gSlotsToBTrie b88InitSlots) sl90_0 (ptsTo ctPtr dqCt ctBs) (gRunExpect_to_tRun h88)
    (fun args90_0 stack90_0 hLen90_0 hArgs90_0 hSl90_0' => ?_) _ stack88 hLen88 (.cons rfl (.cons rfl (.cons rfl .nil))) (GSlotTrieMatches_of_gSlotsMatches hSl88)
  rcases exists_first_div_row hsk_len hdiv with ⟨i₀, hi₀, hPrev, hNot⟩
  have hRowPreOk : ∀ r < 4, checkRowPre r = true := fun r hr => by
    match r, hr with | 0, _ => exact row0_pre_ok | 1, _ => exact row1_pre_ok | 2, _ => exact row2_pre_ok | 3, _ => exact row3_pre_ok
  have hGo : ∀ rem r, r + rem = i₀ → ∀ args stack, stack.length = 34800 →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (fun _ => Array.replicate 25 0#64) (fun _ => 0) r)) (rowA90 r) args →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (fun _ => Array.replicate 25 0#64) (fun _ => 0) r) stack rowSl90 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs) ⊢ wpP (kyberDecDivEnvCtx pl) ab 90 args := by
    intro rem; induction rem with
    | zero => intro r hEq args stack hl ha hs; subst hEq
              exact diverge_row hAlign hAbBound hSkBound hsk_len r hNot (hRowPreOk r hi₀) (ptsTo ctPtr dqCt ctBs) args stack hl ha hs
    | succ rem' ih => intro r hEq args stack hl ha hs
                      exact step_term_row hAlign hAbBound hSkBound hsk_len r (by omega) (hPrev r (by omega)) (hRowPreOk r (by omega))
                        (ptsTo ctPtr dqCt ctBs) (ih (r + 1) (by omega)) args stack hl ha hs
  exact hGo i₀ 0 (by omega) args90_0 stack90_0 hLen90_0 hArgs90_0 (GSlotsMatches_of_trieSub hB88.2 hSl90_0')

/-! ## Section 5: 4-Instruction Wrapper, `stop_of_partial_false`, & Public Exports -/

private theorem kyber1024_decaps_partial_execAt {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqDk dqCt : Dfrac} {dkBs ctBs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 36096 ≤ stackNeed)
    (hdk_len : dkBs.length = 3168) (hct_len : ctBs.length = 1568) (hdiv : ¬ Kyber1024DecapsTerminates dkBs) :
    (stopAllowedMon (partialStopMon (fun _ => False)) ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32)) ⊢
    ExecAt (fun _ => False) (pl.symAddr kyberDecapsSym) := by
  have hk := keccak_neon_holds hkeccak
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args => match args with
        | [.int .w64 sretPtr, .int .w64 skPtr, .int .w64 ctPtr] =>
            ⌜sretPtr = rb.x8 ∧ skPtr = rb.x0 ∧ ctPtr = rb.x1⌝ ∗ Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqDk dkBs ∗ ptsTo ctPtr dqCt ctBs ∗ ptsToUninit sretPtr 32
        | _ => ⌜False⌝
      post := fun _ _ => ⌜False⌝ }
  have hNeonAbi : AbiCallOk (fun _ => False) (pl.atomAddr kyberDecapsNeonAtom.id)
      (stopAllowedMon (partialStopMon (fun _ => False)) ∗ Kyber1024LoadedCtx pl)
      (V4CallSpec.toAbiSpec mlkemV5KyberDec_cc (mlkemV5KyberDec_hints.frameSize + 1136) v4Spec) := by
    refine abiCallOk_of_abiLowerSoundPartialMonNoTpidrWith (kyberDecDiv_lowerSoundPartial hpl hk) fun args ab hAb => ?_
    have hFalse : ∀ P Q : SepProp, (stopAllowedMon (partialStopMon (fun _ => False)) ∗ ⌜False⌝ ∗ P) ⊢ Q := fun _ _ =>
      Entails.trans (by sep_cancel : _ ⊢ (⌜False⌝ ∗ emp)) (pure_sepConj_elim_left False.elim)
    by_cases hA : ∃ v0 v1 v2, args = [.int .w64 v0, .int .w64 v1, .int .w64 v2]
    · rcases hA with ⟨v0, v1, v2, rfl⟩
      unfold wpFnPartial; rw [show mlkemV5KyberDec_l1.entry = 0 from rfl]
      refine Entails.trans (Entails.trans (by dsimp only [v4Spec]; sep_cancel)
        (kyberDecDiv_wp_main hpl hk (sretPtr := v0) (skPtr := v1) (ctPtr := v2) (dqSk := dqDk) (dqCt := dqCt) hdk_len hct_len hdiv ab hAb))
        (ProofLib.V4.wpBlockPartial_mono arm64V4Arch .erased (kyberDecDivEnvCtx pl) { tlsBase := 0#64 } mlkemV5KyberDec_l1 ab
          (fun _ => Entails.trans (by rw [sepConj_emp]; exact Entails.refl _) (pure_sepConj_elim_left False.elim))
          (fun _ => Entails.trans (by rw [sepConj_emp]; exact Entails.refl _) (pure_sepConj_elim_left False.elim)) (fun _ _ h => h) 0 _)
    · have hPre : v4Spec.pre args = ⌜False⌝ := by
        dsimp only [v4Spec]
        split
        · rename_i sretPtr skPtr ctPtr; exact False.elim (hA ⟨sretPtr, skPtr, ctPtr, rfl⟩)
        · rfl
      rw [hPre]; exact hFalse _ _
  rw [hpl.sym_kyber_decaps]
  have hReach : Reaches (fun _ => False) (pl.atomAddr kyberDecapsAtom.id)
      (stopAllowedMon (partialStopMon (fun _ => False)) ∗ (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32)) (fun _ => ⌜False⌝) := by
    have hDup3 : Kyber1024LoadedCtx pl ⊢ (CodeAtomLoaded kyberDecapsAtom pl ∗ Kyber1024LoadedCtx pl ∗ Kyber1024LoadedCtx pl) := by
      conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]
      refine sepConj_mono (kyberCtx_decaps_code pl) ?_
      conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]
      exact Entails.refl _
    refine AtomSep.Reaches.mono_pre (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hDup3 (Entails.refl _)))
      (by sep_cancel : _ ⊢ (CodeAtomLoaded kyberDecapsAtom pl ∗ regsOwn rb ∗
        ((stopAllowedMon (partialStopMon (fun _ => False)) ∗ Kyber1024LoadedCtx pl) ∗
          Kyber1024LoadedCtx pl ∗ StackBelow rb.sp stackNeed ∗
          ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32)))) ?_
    sym_steps 3
    refine AtomSep.step_atom_jump26 (ctx := CodeAtomLoaded kyberDecapsAtom pl) (atom := kyberDecapsAtom) (pl := pl) (off := 12)
      (r := { offset := 12, kind := .jump26, target := .atom kyberDecapsNeonAtom.id 0, addend := 0 })
      (Entails.refl _) (by decide) (by decide) (by decide) rfl (by decide) (by decide) ?_
    rw [show pl.callTarget kyberDecapsAtom.id 12 (.atom kyberDecapsNeonAtom.id 0) = pl.atomAddr kyberDecapsNeonAtom.id by simp [AtomSep.ObjLink.LinkPlacement.callTarget, hpl.ven_decaps_wrap]]
    let rb1 : MachineRegs := { rb with x0 := rb.x8, x1 := rb.x0, x2 := rb.x1 }
    have hPost : ∀ pc', ((⌜pc' = rb1.x30⌝ ∗ AtomSep.sepExists fun rb' => ⌜AtomSep.CalleeSavedPreserved rb1 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb1.sp stackNeed ∗
        (V4CallSpec.toAbiSpec mlkemV5KyberDec_cc (mlkemV5KyberDec_hints.frameSize + 1136) v4Spec).post rb1 rb') ∗ CodeAtomLoaded kyberDecapsAtom pl) ⊢ ⌜False⌝ := fun _ => by
      dsimp only [V4CallSpec.toAbiSpec, v4Spec]
      refine Entails.trans (by rw [sepConj_assoc]; exact Entails.refl _) (pure_sepConj_elim_left fun _ => ?_)
      rw [AtomSep.sepExists_sepConj_left]
      exact sepExists_elim fun _ => Entails.trans (by sep_cancel : _ ⊢ (⌜False⌝ ∗ emp)) (pure_sepConj_elim_left False.elim)
    refine AtomSep.Reaches.mono_pre ?_ (AtomSep.Reaches.mono_post hPost
      (AtomSep.Reaches.frame (CodeAtomLoaded kyberDecapsAtom pl) (hNeonAbi rb1 stackNeed hsp (by dsimp [V4CallSpec.toAbiSpec, mlkemV5KyberDec_hints]; omega))))
    dsimp [V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs, mlkemV5KyberDec_cc, rb1]
    exact Entails.trans (by sep_cancel : _ ⊢ (((stopAllowedMon (partialStopMon (fun _ => False)) ∗ Kyber1024LoadedCtx pl) ∗ regsOwn rb1 ∗ StackBelow rb.sp stackNeed ∗
        (Kyber1024LoadedCtx pl ∗ ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32)) ∗ CodeAtomLoaded kyberDecapsAtom pl))
      (sepConj_mono (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ (Entails.refl _))))) (Entails.refl _))
  exact AtomSep.Reaches.to_execAt hReach fun _ => Entails.trans (by rw [sepConj_emp]; exact Entails.refl _) (pure_sepConj_elim_left False.elim)

public section

theorem kyber1024_decaps_execAt_of_stop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqDk dqCt : Dfrac} {dkBs ctBs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 36096 ≤ stackNeed)
    (hdk_len : dkBs.length = 3168) (hct_len : ctBs.length = 1568)
    (hdiv : ¬ Kyber1024DecapsTerminates dkBs) :
    (stopAllowed (SampleNttDivergesAtPl pl) ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32)) ⊢
    ExecAt onExit (pl.symAddr kyberDecapsSym) := by
  refine AtomSep.ExecAt.stop_of_partial_false_mt
    (rb := rb) (ptr := rb.x0) (dq := dqDk) (bs := dkBs)
    ?_ (kyber1024_decaps_partial_execAt hpl hkeccak hsp hstack hdk_len hct_len hdiv) ?_
  · sep_cancel
  · intro u hstat hpc hrb hmem hrun
    refine ⟨hstat, Or.inr (Or.inl ⟨hpc, ?_⟩), hrun⟩
    have hx0 : u.readReg64 .x0 = rb.x0 := by
      rw [← hrb]; rfl
    rw [hx0, ← hdk_len, hmem]
    exact hdiv

theorem kyber1024_decaps_sampleNttStuckPost {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqDk dqCt : Dfrac} {dkBs ctBs : List (BitVec 8)}
    (Frame : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 36096 ≤ stackNeed)
    (hdk_len : dkBs.length = 3168) (hct_len : ctBs.length = 1568)
    (hdiv : ¬ Kyber1024DecapsTerminates dkBs) :
    ((Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32) ∗ Frame) ⊢
    SampleNttStuckPost pl (pl.symAddr kyberDecapsSym) := by
  have hBase : (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32) ⊢
      SampleNttStuckPost pl (pl.symAddr kyberDecapsSym) := by
    unfold SampleNttStuckPost
    refine Entails.trans ?_
      (AtomSep.sepExists_intro
        (fun P_entry =>
          ⌜∀ onExit : ProcessOutcome → Prop,
            (stopAllowed (SampleNttDivergesAtPl pl) ∗ P_entry) ⊢ ExecAt onExit (pl.symAddr kyberDecapsSym)⌝ ∗
          P_entry)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
          ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32))
    exact pure_sepConj_intro_left
      (fun _ => kyber1024_decaps_execAt_of_stop hpl hkeccak hsp hstack hdk_len hct_len hdiv)
      (Entails.refl _)
  exact Entails.trans (sepConj_mono hBase (Entails.refl _)) (sampleNttStuckPost_absorb pl _ Frame)

theorem kyber1024_decaps_stuck_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Frame : SepProp}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hctx : ctx ⊢ Kyber1024LoadedCtx pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqDk dqCt : Dfrac} {dkBs ctBs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 36096 ≤ stackNeed)
    (hdk_len : dkBs.length = 3168) (hct_len : ctBs.length = 1568)
    (hdiv : ¬ Kyber1024DecapsTerminates dkBs) :
    Reaches onExit (pl.symAddr kyberDecapsSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32 ∗ Frame)
      (SampleNttStuckPost pl) := by
  refine AtomSep.Reaches.mono_pre ?_
    (AtomSep.Reaches.refl_post onExit (pl.symAddr kyberDecapsSym) (SampleNttStuckPost pl))
  refine Entails.trans (sepConj_mono hctx (Entails.refl _)) ?_
  refine Entails.trans (by sep_cancel :
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32 ∗ Frame) ⊢
      ((Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32) ∗ Frame)) ?_
  exact kyber1024_decaps_sampleNttStuckPost hpl hkeccak Frame hsp hstack hdk_len hct_len hdiv

/-- `AbiSpec` for the non-terminating branch of Kyber-1024 `kyber_decapsulate`
(`¬ Kyber1024DecapsTerminates dk`). -/
@[expose] def kyber1024DecapsulateStuckSpec (stackNeed : Nat)
    (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac) (dk ct : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dkPtr ∧ rb.x1 = ctPtr ∧ rb.x8 = sretPtr ∧
      dk.length = 3168 ∧ ct.length = 1568 ∧ ¬ Kyber1024DecapsTerminates dk⌝ ∗
    ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32
  post := fun _ _ => ⌜False⌝

theorem kyber1024_decaps_diverge_stuck_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hctx : ctx ⊢ Kyber1024LoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    (stackNeed : Nat) (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac)
    (dk ct : List (BitVec 8)) (hstack : 36096 ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr kyberDecapsSym) ctx
      (kyber1024DecapsulateStuckSpec stackNeed dkPtr ctPtr sretPtr dqDk dqCt dk ct) := by
  intro rb cap hsp hcap
  dsimp only [kyber1024DecapsulateStuckSpec] at hcap ⊢
  apply AtomSep.Reaches.mono_pre (P' :=
    ⌜rb.x0 = dkPtr ∧ rb.x1 = ctPtr ∧ rb.x8 = sretPtr ∧
      dk.length = 3168 ∧ ct.length = 1568 ∧ ¬ Kyber1024DecapsTerminates dk⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsTo dkPtr dqDk dk ∗ ptsTo ctPtr dqCt ct ∗ ptsToUninit sretPtr 32))
  · sep_cancel
  refine AtomSep.Reaches.pure_left fun ⟨hx0, hx1, hx8, hdk_len, hct_len, hdiv⟩ => ?_
  subst hx0; subst hx1; subst hx8
  refine reaches_of_sampleNttStuck (pl := pl) (R := emp) ?_
  have hst := kyber1024_decaps_sampleNttStuckPost hpl hkeccak (dqDk := dqDk) (dqCt := dqCt) emp hsp
    (Nat.le_trans hstack hcap) hdk_len hct_len hdiv
  have hDupCtx : ctx ⊢ (SampleNttExcuseCtx onExit pl ∗ Kyber1024LoadedCtx pl) := by
    conv_lhs => rw [pers_dup ctx]
    exact sepConj_mono hexc hctx
  refine Entails.trans (sepConj_mono hDupCtx (Entails.refl _)) ?_
  refine Entails.trans (by sep_cancel :
      ((SampleNttExcuseCtx onExit pl ∗ Kyber1024LoadedCtx pl) ∗
        regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 dqDk dk ∗ ptsTo rb.x1 dqCt ct ∗ ptsToUninit rb.x8 32) ⊢
      ((SampleNttExcuseCtx onExit pl ∗
        ((Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsTo rb.x0 dqDk dk ∗ ptsTo rb.x1 dqCt ct ∗ ptsToUninit rb.x8 32) ∗ emp)) ∗ emp)) ?_
  exact sepConj_mono (sepConj_mono (Entails.refl _) hst) (Entails.refl _)

end

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyberV5Decaps
