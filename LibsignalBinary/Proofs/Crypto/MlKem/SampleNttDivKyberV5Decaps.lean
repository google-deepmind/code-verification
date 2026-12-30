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

/-!
# ProofLib V5 Partial-Correctness `SampleNTT` Divergence for Kyber-1024 Decapsulation

Proves that `kyber_decapsulate` (`mlkemV5KyberDec_l1`) never terminates (runs forever safely in
user space) when `¬ Kyber1024DecapsTerminates dkBs`, using PR #2448's
`ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundPartialNoTpidrWith_liveVeneers` and
`AtomSep.ExecAt.stop_of_partial_false`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyberV5Decaps

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent SepNoStop Entails ExecAt Reaches AbiSpec AbiCallOk Dfrac MachineRegs StackBelow
  emp regsOwn ptsTo ptsToUninit stopAllowed partialStop sepConj_assoc sepConj_comm emp_sepConj sepConj_emp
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
  V4CallSpec.toCallSpec V4CallSpec.toAbiSpec Arm64AbiLowerSoundPartialNoTpidrWith
  arm64AtomBridge_abiLowerSoundPartialNoTpidrWith_liveVeneers abiCallOk_of_abiLowerSoundPartialNoTpidrWith)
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
    Arm64AbiLowerSoundPartialNoTpidrWith (fun _ => False) (pl.atomAddr kyberDecapsNeonAtom.id)
      (Kyber1024LoadedCtx pl) (kyberDecDivEnvCtx pl) mlkemV5KyberDec_cc
      (mlkemV5KyberDec_hints.frameSize + 1136) .sysv
      (FrameChunksAbLayout mlkemV5KyberDec_hints.frameSize mlkemV5KyberDec_hints.chunks)
      mlkemV5KyberDec_l1 := by
  refine arm64AtomBridge_abiLowerSoundPartialNoTpidrWith_liveVeneers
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
    rw [hf desc hmem] at hsig
    unfold ProofLib.Arm64.V4.callConvToCallSig? ProofLib.Arm64.V4.callConvToCallSigAux at hsig
    cases h1 : List.mapM ProofLib.Arm64.V4.arm64LocToRegLoc? calleeCc.argLocs <;> rw [h1] at hsig
    · cases hsig
    · cases h2 : List.mapM ProofLib.Arm64.V4.arm64LocToRegLoc? calleeCc.retLocs <;> rw [h2] at hsig
      · cases hsig
      · cases hsig; rfl
  have hDrop : (stopAllowed (partialStop (fun _ => False)) ∗ Kyber1024LoadedCtx pl) ⊢ Kyber1024LoadedCtx pl := by sep_cancel
  have hVacAbi : ∀ addr, AbiCallOk (fun _ => False) addr (Kyber1024LoadedCtx pl)
      { stackNeed := 16, pre := fun _ => ⌜False⌝, post := fun _ _ => ⌜False⌝ } := fun addr rb _ _ _ => by
    refine AtomSep.Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) ?_ (AtomSep.Reaches.pure_left False.elim)
    dsimp only; exact Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (pure_sepConj_elim_left False.elim)
  have hUninit2 : ∀ {a b : BitVec 64} {n : Nat} {x y : List (BitVec 8)}, x.length = n → y.length = n →
      (ptsTo a .full x ∗ ptsTo b .full y) ⊢ |==> (ptsToUninit a n ∗ ptsToUninit b n) := fun hx hy =>
    Entails.trans (sepConj_mono (stackFrame_ptsTo_to_uninit_len hx) (stackFrame_ptsTo_to_uninit_len hy)) (AtomSep.bupd_sepConj ..)
  have hExLen : ∀ {p : BitVec 64} {n : Nat} {bs : List (BitVec 8)}, bs.length = n →
      ptsTo p .full bs ⊢ (∃ₛ out : List (BitVec 8), ⌜out.length = n⌝ ∗ ptsTo p .full out) := fun {p n bs} h =>
    Entails.trans (pure_sepConj_intro_left h (Entails.refl _)) (sepExists_intro (fun out => ⌜out.length = n⌝ ∗ ptsTo p .full out) bs)
  fin_cases hmem <;> dsimp only at hcc hsig hcall ⊢
  · rcases hcall with ⟨_, _, hms⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try contradiction
    dsimp [mlkemV5KyberDec_ccTable, CallConvTable.lookup] at hcc; cases hcc
    refine ⟨rfl, Entails.trans hDrop ?_⟩; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
    rcases hms with rfl | ⟨oldBs, rfl⟩
    · refine fnSpecAt_of_abiCallOk_bupd (hOk := KyberEncapsCtx.kyberCtx_memset_uninit_ok hpl) hsig hflavor
        (by simp [VerifiedLibraries.MuslRust.memsetUninitSpec, kyberDecDivCalleeStack])
        (fun rb => by dsimp [msMemsetUninitV4Spec, VerifiedLibraries.MuslRust.memsetUninitSpec, readCallConvArgs, Arm64Loc.readMachineRegs]; exact AtomSep.bupd_frame_l _ _)
        (fun rb rb' => by dsimp [msMemsetUninitV4Spec, VerifiedLibraries.MuslRust.memsetUninitSpec, readCallConvArgs, readCallConvRets, Arm64Loc.readMachineRegs, BitVec.truncate]; rw [sepConj_comm]; exact Entails.refl _)
    · refine fnSpecAt_of_abiCallOk_v4_cc (hOk := kyberCtx_memset_ok hpl oldBs) hsig hflavor
        (by simp [memsetSpec, kyberDecDivCalleeStack])
        (fun rb => by dsimp [memsetFullV4Spec, memsetSpec, readCallConvArgs, Arm64Loc.readMachineRegs, ProofLib.V4.Val.as64]; exact Entails.refl _)
        (fun rb rb' => by dsimp [memsetFullV4Spec, memsetSpec, readCallConvArgs, readCallConvRets, Arm64Loc.readMachineRegs, ProofLib.V4.Val.as64, BitVec.truncate, List.map, List.getD, MachineRegs.readGpr]; simp only [List.cons.injEq, and_true, Val.int.injEq, heq_eq_eq, true_and]; exact Entails.refl _)
  · rcases hcall with ⟨h, _⟩ | ⟨_, _, dq, dstBs, srcBs, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try contradiction
    dsimp [mlkemV5KyberDec_ccTable, CallConvTable.lookup] at hcc; cases hcc
    refine ⟨rfl, Entails.trans hDrop ?_⟩; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
    refine fnSpecAt_of_abiCallOk_v4_cc (hOk := kyberCtx_memcpy_ok hpl dq dstBs srcBs) hsig hflavor
      (by simp [memcpySpec, kyberDecDivCalleeStack])
      (fun rb => by dsimp [memcpyFullV4Spec, memcpySpec, readCallConvArgs, Arm64Loc.readMachineRegs, ProofLib.V4.Val.as64]; exact Entails.refl _)
      (fun rb rb' => by dsimp [memcpyFullV4Spec, memcpySpec, readCallConvArgs, readCallConvRets, Arm64Loc.readMachineRegs, ProofLib.V4.Val.as64, List.map, List.getD, MachineRegs.readGpr]; simp only [List.cons.injEq, and_true, Val.int.injEq, heq_eq_eq, true_and]; exact Entails.refl _)
  · rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, dq, inBs, oldOut, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try contradiction
    dsimp [mlkemV5KyberDec_ccTable, CallConvTable.lookup] at hcc; cases hcc
    refine ⟨rfl, Entails.trans hDrop ?_⟩
    by_cases hlen : inBs.length = 22
    · have hEq := list_eq_22 hlen; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
      refine fnSpecAt_of_abiCallOk_bupd
        (hOk := kyberCtx_deserialize11_ok hpl dq inBs[0]! inBs[1]! inBs[2]! inBs[3]! inBs[4]! inBs[5]! inBs[6]! inBs[7]! inBs[8]! inBs[9]! inBs[10]! inBs[11]! inBs[12]! inBs[13]! inBs[14]! inBs[15]! inBs[16]! inBs[17]! inBs[18]! inBs[19]! inBs[20]! inBs[21]!)
        hsig hflavor (by simp [deserialize11Spec, kyberDecDivCalleeStack])
        (fun rb => by
          dsimp [msDeserV4Spec, deserialize11Spec, readCallConvArgs]
          refine pure_sepConj_elim_left fun ⟨h22, _, hold⟩ =>
            Entails.trans (sepConj_mono (Entails.refl _) (stackFrame_ptsTo_to_uninit_len hold))
              (Entails.trans (AtomSep.bupd_frame_l ..) (AtomSep.bupd_mono (by rw [← hEq]; exact pure_sepConj_intro_left h22 (Entails.refl _)))))
        (fun rb rb' => by
          dsimp [msDeserV4Spec, deserialize11Spec, readCallConvArgs, readCallConvRets]; rw [← hEq]
          exact sepConj_mono (Entails.refl _) (hExLen (deserialize11Out_len ..)))
    · refine fnSpecAt_of_abiCallOk_v4_cc (hOk := hVacAbi _) hsig hflavor (by simp [kyberDecDivCalleeStack])
        (fun rb => by dsimp [msDeserV4Spec, readCallConvArgs]; exact pure_sepConj_elim_left fun hp => False.elim (hlen hp.2.1))
        (fun _ _ => Entails.trans (by rw [sepConj_emp]; exact Entails.refl _) (pure_sepConj_elim_left False.elim))
  · rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, dq, inBs, oldOut, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try contradiction
    dsimp [mlkemV5KyberDec_ccTable, CallConvTable.lookup] at hcc; cases hcc
    refine ⟨rfl, Entails.trans hDrop ?_⟩
    by_cases hlen : inBs.length = 10
    · have hEq := list_eq_10 hlen; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
      refine fnSpecAt_of_abiCallOk_bupd
        (hOk := kyberCtx_deserialize5_ok hpl dq inBs[0]! inBs[1]! inBs[2]! inBs[3]! inBs[4]! inBs[5]! inBs[6]! inBs[7]! inBs[8]! inBs[9]!)
        hsig hflavor (by simp [deserialize5Spec, kyberDecDivCalleeStack])
        (fun rb => by
          dsimp [msDeserV4Spec, deserialize5Spec, readCallConvArgs]
          refine pure_sepConj_elim_left fun ⟨h10, _, hold⟩ =>
            Entails.trans (sepConj_mono (Entails.refl _) (stackFrame_ptsTo_to_uninit_len hold))
              (Entails.trans (AtomSep.bupd_frame_l ..) (AtomSep.bupd_mono (by rw [← hEq]; exact pure_sepConj_intro_left h10 (Entails.refl _)))))
        (fun rb rb' => by
          dsimp [msDeserV4Spec, deserialize5Spec, readCallConvArgs, readCallConvRets]; rw [← hEq]
          exact sepConj_mono (Entails.refl _) (hExLen (deserialize5Out_len ..)))
    · refine fnSpecAt_of_abiCallOk_v4_cc (hOk := hVacAbi _) hsig hflavor (by simp [kyberDecDivCalleeStack])
        (fun rb => by dsimp [msDeserV4Spec, readCallConvArgs]; exact pure_sepConj_elim_left fun hp => False.elim (hlen hp.2.1))
        (fun _ _ => Entails.trans (by rw [sepConj_emp]; exact Entails.refl _) (pure_sepConj_elim_left False.elim))
  · rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, dqDesc, dq, p, msg, old0, old1, rfl⟩ | ⟨h, _⟩ <;> try contradiction
    dsimp [mlkemV5KyberDec_ccTable, CallConvTable.lookup] at hcc; cases hcc
    refine ⟨rfl, Entails.trans hDrop ?_⟩; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
    refine fnSpecAt_of_abiCallOk_bupd (hOk := kyberCtx_keccak2_72_06_single_ok hk dqDesc dq p msg) hsig hflavor
      (by simp [keccak2_72_06SingleSpec, kyberDecDivCalleeStack])
      (fun rb => by
        dsimp [msKeccak72V4Spec, keccak2_72_06SingleSpec, readCallConvArgs]
        refine pure_sepConj_elim_left fun ⟨hml, hp64, h0, h1⟩ =>
          Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (hUninit2 h0 h1)))
            (Entails.trans (Entails.trans (sepConj_mono (Entails.refl _) (AtomSep.bupd_frame_l ..)) (AtomSep.bupd_frame_l ..))
              (AtomSep.bupd_mono (pure_sepConj_intro_left ⟨hml, hp64⟩ (Entails.refl _)))))
      (fun rb rb' => by
        dsimp [msKeccak72V4Spec, keccak2_72_06SingleSpec, readCallConvArgs, readCallConvRets]
        exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (hExLen (CryptoGames.SHA3.sha3_512 msg).2) (hExLen (CryptoGames.SHA3.sha3_512 msg).2))))
  · rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, outLen, dqDesc, dq, p, msg, old0, old1, rfl⟩ <;> try contradiction
    dsimp [mlkemV5KyberDec_ccTable, CallConvTable.lookup] at hcc; cases hcc
    refine ⟨rfl, Entails.trans hDrop ?_⟩; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]
    refine fnSpecAt_of_abiCallOk_bupd (hOk := kyberCtx_keccak2_136_1f_single_ok hk outLen dqDesc dq p msg) hsig hflavor
      (by simp [keccak2_136_1fSingleSpec, kyberDecDivCalleeStack])
      (fun rb => by
        dsimp [msKeccak136V4Spec, keccak2_136_1fSingleSpec, readCallConvArgs]
        refine pure_sepConj_elim_left fun ⟨hol, hx2, hx4, hml, hp64, h0, h1⟩ =>
          Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (hUninit2 h0 h1)))
            (Entails.trans (Entails.trans (sepConj_mono (Entails.refl _) (AtomSep.bupd_frame_l ..)) (AtomSep.bupd_frame_l ..))
              (AtomSep.bupd_mono (pure_sepConj_intro_left ⟨hol, hx2, hx4, hml, hp64⟩ (Entails.refl _)))))
      (fun rb rb' => by
        dsimp [msKeccak136V4Spec, keccak2_136_1fSingleSpec, readCallConvArgs, readCallConvRets]
        exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (hExLen (CryptoGames.SHA3.shake256 outLen msg).2) (hExLen (CryptoGames.SHA3.shake256 outLen msg).2))))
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
  have hOrdered : ∀ (a b : Nat), a + outLen ≤ b → a + outLen ≤ 34800 → b + outLen ≤ 34800 →
      (dOff + 32 ≤ a ∨ a + outLen ≤ dOff) → (dOff + 32 ≤ b ∨ b + outLen ≤ dOff) →
      (pBase = 0 → pOff + msgLen ≤ a ∨ a + outLen ≤ pOff) → (pBase = 0 → pOff + msgLen ≤ b ∨ b + outLen ≤ pOff) →
      ∃ R : SepProp,
        ((ptsTo ab0 .full stack ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs) =
          (ptsTo (ab0 + BitVec.ofNat 64 dOff) .full ((stack.drop dOff).take 32) ∗
           ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen) ∗
           ptsTo (ab0 + BitVec.ofNat 64 a) .full ((stack.drop a).take outLen) ∗
           ptsTo (ab0 + BitVec.ofNat 64 b) .full ((stack.drop b).take outLen) ∗ R)) ∧
        (∀ na nb : List (BitVec 8), na.length = outLen → nb.length = outLen →
          (ptsTo (ab0 + BitVec.ofNat 64 dOff) .full ((stack.drop dOff).take 32) ∗
           ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen) ∗
           ptsTo (ab0 + BitVec.ofNat 64 a) .full na ∗ ptsTo (ab0 + BitVec.ofNat 64 b) .full nb ∗ R) =
          (ptsTo ab0 .full (ProofLib.Core.V5.updateBytes (ProofLib.Core.V5.updateBytes stack a na) b nb) ∗
           ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs)) := by
    intro a b hOrd hA hB hDA hDB hPA hPB
    have ⟨hSp, hRej⟩ := ptsTo_split_two_ordered_upd2 (base := ab0) (bs := stack) (o1 := a) (l1 := outLen) (o2 := b) (l2 := outLen) hOrd (by omega) (by omega)
    let gaps := ptsTo ab0 .full (stack.take a) ∗ ptsTo (ab0 + BitVec.ofNat 64 (a + outLen)) .full ((stack.drop (a + outLen)).take (b - (a + outLen))) ∗ ptsTo (ab0 + BitVec.ofNat 64 (b + outLen)) .full (stack.drop (b + outLen))
    have hLift : ∀ (R : SepProp),
        (gaps ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs) =
          (ptsTo (ab0 + BitVec.ofNat 64 dOff) .full ((stack.drop dOff).take 32) ∗ ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen) ∗ R) →
        ((ptsTo ab0 .full stack ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs) =
          (ptsTo (ab0 + BitVec.ofNat 64 dOff) .full ((stack.drop dOff).take 32) ∗ ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen) ∗
           ptsTo (ab0 + BitVec.ofNat 64 a) .full ((stack.drop a).take outLen) ∗ ptsTo (ab0 + BitVec.ofNat 64 b) .full ((stack.drop b).take outLen) ∗ R)) ∧
        (∀ na nb : List (BitVec 8), na.length = outLen → nb.length = outLen →
          (ptsTo (ab0 + BitVec.ofNat 64 dOff) .full ((stack.drop dOff).take 32) ∗ ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen) ∗
           ptsTo (ab0 + BitVec.ofNat 64 a) .full na ∗ ptsTo (ab0 + BitVec.ofNat 64 b) .full nb ∗ R) =
          (ptsTo ab0 .full (ProofLib.Core.V5.updateBytes (ProofLib.Core.V5.updateBytes stack a na) b nb) ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs)) := by
      intro R hEq
      refine ⟨by rw [hSp]; calc _ = ((gaps ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs) ∗
            ptsTo (ab0 + BitVec.ofNat 64 a) .full ((stack.drop a).take outLen) ∗ ptsTo (ab0 + BitVec.ofNat 64 b) .full ((stack.drop b).take outLen)) := by dsimp only [gaps]; sep_ac_rfl
        _ = _ := by rw [hEq]; sep_ac_rfl, fun na nb hna hnb => by
        rw [← hRej na nb hna hnb]; calc _ = ((ptsTo (ab0 + BitVec.ofNat 64 dOff) .full ((stack.drop dOff).take 32) ∗ ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen) ∗ R) ∗
            ptsTo (ab0 + BitVec.ofNat 64 a) .full na ∗ ptsTo (ab0 + BitVec.ofNat 64 b) .full nb) := by sep_ac_rfl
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
  · have ⟨R, hSp, hRej⟩ := hOrdered o0 o1 hOrd hO0 hO1 hDO0 hDO1
      (fun h => by rcases hP with ⟨_, _, _, h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact h0; omega; omega])
      (fun h => by rcases hP with ⟨_, _, _, _, h1⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact h1; omega; omega])
    rcases hP with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨R, by simpa [pAddr, dqP, pBs] using hSp, fun na nb hna hnb => by simpa [pAddr, dqP, pBs] using hRej na nb hna hnb⟩
  · have ⟨R, hSp, hRej⟩ := hOrdered o1 o0 hOrd hO1 hO0 hDO1 hDO0
      (fun h => by rcases hP with ⟨_, _, _, _, h1⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact h1; omega; omega])
      (fun h => by rcases hP with ⟨_, _, _, h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact h0; omega; omega])
    rcases hP with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      exact ⟨R, by dsimp only [pAddr, dqP, pBs] at hSp ⊢; rw [hSp]; sep_ac_rfl,
        fun new0 new1 hn0 hn1 => by dsimp only [pAddr, dqP, pBs] at hRej ⊢; rw [← hCommUpd new0 new1 hn0 hn1, ← hRej new1 new0 hn1 hn0]; sep_ac_rfl⟩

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

private theorem k1_check : checkKeccak24Flat mlkemV5KyberDec_l1 91 95 34800 k1Cfg 8 = true := by decide +kernel
private theorem k2_check : checkKeccak24Flat mlkemV5KyberDec_l1 96 99 34800 k2Cfg 8 = true := by decide +kernel
private theorem k3_check : checkKeccak24Flat mlkemV5KyberDec_l1 100 104 34800 k3Cfg 8 = true := by decide +kernel
private theorem k4_check : checkKeccak24Flat mlkemV5KyberDec_l1 105 109 34800 k4Cfg 8 = true := by decide +kernel
private theorem k5_check : checkKeccak24Flat mlkemV5KyberDec_l1 110 114 34800 k5Cfg 8 = true := by decide +kernel
private theorem k6_check : checkKeccak24Flat mlkemV5KyberDec_l1 115 119 34800 k6Cfg 8 = true := by decide +kernel
private theorem k7_check : checkKeccak24Flat mlkemV5KyberDec_l1 174 178 34800 k7Cfg 8 = true := by decide +kernel
private theorem k8_check : checkKeccak24Flat mlkemV5KyberDec_l1 180 184 34800 k8Cfg 8 = true := by decide +kernel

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

private abbrev GSlot := Nat × MemW × GVal
private abbrev GSlots := List GSlot

private def GSlotsMatches (ctx : GCtx) (stack : List (BitVec 8)) (slots : GSlots) : Prop :=
  ∀ sl ∈ slots, sl.1 + sl.2.1.bytes ≤ 34800 ∧
    sl.2.2.Matches ctx (Val.decodeLE sl.2.1 ((stack.drop sl.1).take sl.2.1.bytes))

private def gSlotsWrite (slots : GSlots) (off : Nat) (w : MemW) (gv : GVal) : GSlots :=
  let kept := slots.filter fun sl => disjointRange sl.1 sl.2.1.bytes off w.bytes
  match gv with
  | .any => kept
  | _ => (off, w, gv) :: kept

private def gSlotsInvalidate (slots : GSlots) (off len : Nat) : GSlots :=
  slots.filter fun sl => disjointRange sl.1 sl.2.1.bytes off len

private def gSlotsLookupHi64 (slots : GSlots) (off : Nat) : GVal :=
  if 8 ≤ off then
    match slots.find? fun sl => sl.1 == off - 8 && sl.2.1 == .w128 with
    | some (_, _, .val (.v128 bv)) => .val (.int .w64 ((bv >>> 64).truncate 64))
    | _ => .any
  else .any

private theorem gSlotsLookup_w128_lane {ctx : GCtx} {stack : List (BitVec 8)} {slots : GSlots}
    {baseOff off : Nat} {i : Fin 2} {bv : BitVec 128}
    (hSl : GSlotsMatches ctx stack slots) (hMem : (baseOff, .w128, .val (.v128 bv)) ∈ slots)
    (hOff : baseOff + 8 * i.val = off) :
    Val.decodeLE .w64 ((stack.drop off).take 8) = .int .w64 (AtomSep.Pure.lane64 bv i) := by
  have hM := (hSl _ hMem).2; dsimp only [GVal.Matches] at hM; rw [ProofLib.Core.V5.val_decodeLE_w128_slice] at hM; cases hM
  rw [ProofLib.Core.V5.val_decodeLE_w64_slice, ← hOff]; congr 1
  exact (AtomSep.Pure.lane64_word128OfBytesLE stack baseOff i.isLt).symm

private theorem gSlotsLookupHi64_sound {ctx : GCtx} {stack : List (BitVec 8)} {slots : GSlots}
    {off : Nat} (hSl : GSlotsMatches ctx stack slots) :
    (gSlotsLookupHi64 slots off).Matches ctx (Val.decodeLE .w64 ((stack.drop off).take 8)) := by
  dsimp only [gSlotsLookupHi64]
  by_cases h8 : 8 ≤ off
  · simp only [h8, ↓reduceIte]
    cases hf : slots.find? (fun sl => sl.1 == off - 8 && sl.2.1 == .w128) with | none => trivial | some sl =>
    have hMem := List.mem_of_find?_eq_some hf; have hP := List.find?_some hf
    rcases sl with ⟨so, sw, sgv⟩; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hP; rcases hP with ⟨rfl, rfl⟩
    cases sgv with
    | val v0 => (cases v0 with | v128 bv => exact gSlotsLookup_w128_lane (off := off) (i := ⟨1, by decide⟩) hSl hMem (by dsimp only; omega) | _ => trivial)
    | _ => trivial
  · simp only [h8, ↓reduceIte]; trivial

private def gSlotsLookupExact (slots : GSlots) (off : Nat) (w : MemW) : GVal :=
  match slots.find? fun sl => Nat.beq sl.1 off && sl.2.1 == w with | some sl => sl.2.2 | none => .any

private theorem gSlotsLookupExact_sound {ctx : GCtx} {stack : List (BitVec 8)} {slots : GSlots}
    {off : Nat} {w : MemW} (hSl : GSlotsMatches ctx stack slots) :
    (gSlotsLookupExact slots off w).Matches ctx (Val.decodeLE w ((stack.drop off).take w.bytes)) := by
  dsimp only [gSlotsLookupExact]
  cases hf : slots.find? (fun sl => Nat.beq sl.1 off && sl.2.1 == w) with | none => trivial | some sl =>
  have hP := List.find?_some hf; rcases sl with ⟨so, sw, sgv⟩
  rw [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hP; rcases hP with ⟨rfl, rfl⟩; exact (hSl _ (List.mem_of_find?_eq_some hf)).2

private def gSlotsLookup (slots : GSlots) (off : Nat) (w : MemW) : GVal :=
  match slots.find? fun sl => sl.1 == off && sl.2.1 == w with
  | some sl => sl.2.2
  | none => if w == .w64 then
      match slots.find? fun sl => sl.1 == off && sl.2.1 == .w128 with
      | some (_, _, .val (.v128 bv)) => .val (.int .w64 (bv.truncate 64))
      | _ => gSlotsLookupHi64 slots off
    else .any

private theorem gSlotsLookup_sound {ctx : GCtx} {stack : List (BitVec 8)} {slots : GSlots}
    {off : Nat} {w : MemW} (hSl : GSlotsMatches ctx stack slots) :
    (gSlotsLookup slots off w).Matches ctx (Val.decodeLE w ((stack.drop off).take w.bytes)) := by
  dsimp only [gSlotsLookup]
  cases hf : slots.find? (fun sl => sl.1 == off && sl.2.1 == w) with
  | some sl =>
      have hP := List.find?_some hf; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hP; rcases hP with ⟨rfl, rfl⟩
      exact (hSl sl (List.mem_of_find?_eq_some hf)).2
  | none =>
      cases w <;> try trivial
      simp only [beq_self_eq_true, ↓reduceIte]
      cases hf16 : slots.find? (fun sl => sl.1 == off && sl.2.1 == .w128) with
      | none => exact gSlotsLookupHi64_sound hSl
      | some sl =>
          have hMem := List.mem_of_find?_eq_some hf16; have hP := List.find?_some hf16
          rcases sl with ⟨so, sw, sgv⟩; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hP; rcases hP with ⟨rfl, rfl⟩
          cases sgv with
          | val v0 => cases v0 with
            | v128 bv => simpa [GVal.Matches, lane64_0_eq_truncate] using gSlotsLookup_w128_lane (i := ⟨0, by decide⟩) hSl hMem (by simp)
            | _ => exact gSlotsLookupHi64_sound hSl
          | _ => exact gSlotsLookupHi64_sound hSl

private theorem gSlotsInvalidate_updateBytes_sound {ctx : GCtx} {stack val : List (BitVec 8)}
    {slots : GSlots} {off : Nat} (hLen : stack.length = 34800) (hEnd : off + val.length ≤ 34800)
    (hSl : GSlotsMatches ctx stack slots) :
    GSlotsMatches ctx (ProofLib.Core.V5.updateBytes stack off val) (gSlotsInvalidate slots off val.length) := fun sl hMem => by
  simp only [gSlotsInvalidate, List.mem_filter, disjointRange_iff] at hMem
  have ⟨hB, hM⟩ := hSl sl hMem.1; exact ⟨hB, by rw [updateBytes_slice_disjoint (by omega) hMem.2]; exact hM⟩

private theorem gSlotsWrite_sound {ctx : GCtx} {stack : List (BitVec 8)} {slots : GSlots}
    {off : Nat} {w : MemW} {gv : GVal} {v : Val}
    (hLen : stack.length = 34800) (hEnd : off + w.bytes ≤ 34800)
    (hSl : GSlotsMatches ctx stack slots) (hM : gv.Matches ctx v) (hTy : v.ty = w.toTy) :
    GSlotsMatches ctx (ProofLib.Core.V5.updateBytes stack off (Val.encodeLE w v)) (gSlotsWrite slots off w gv) := by
  have hEncLen := Val.encodeLE_length w v
  have hKept : GSlotsMatches ctx (ProofLib.Core.V5.updateBytes stack off (Val.encodeLE w v)) (gSlotsInvalidate slots off w.bytes) := by
    simpa [hEncLen] using gSlotsInvalidate_updateBytes_sound (off := off) (val := Val.encodeLE w v) hLen (by omega) hSl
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

private def gIsRawIdQ0 (id : Nat) : Bool := (if Nat.blt id 771 then (if Nat.blt id 272 then (if Nat.blt id 259 then Nat.beq id 258 else Nat.beq id 259 || Nat.beq id 263) else (if Nat.blt id 275 then Nat.beq id 272 || Nat.beq id 273 else Nat.beq id 275 || Nat.beq id 280)) else (if Nat.blt id 819 then (if Nat.blt id 816 then Nat.beq id 771 else Nat.beq id 816 || Nat.beq id 818) else (if Nat.blt id 835 then Nat.beq id 819 || Nat.beq id 822 else Nat.beq id 835 || Nat.beq id 899)))
private def gIsRawIdQ1 (id : Nat) : Bool := (if Nat.blt id 1344 then (if Nat.blt id 944 then (if Nat.blt id 935 then Nat.beq id 931 else Nat.beq id 935 || Nat.beq id 936) else (if Nat.blt id 1074 then Nat.beq id 944 || Nat.beq id 963 else Nat.beq id 1074 || Nat.beq id 1322)) else (if Nat.blt id 2090 then (if Nat.blt id 1519 then Nat.beq id 1344 else Nat.beq id 1519 || Nat.beq id 1851) else (if Nat.blt id 2097 then Nat.beq id 2090 || Nat.beq id 2094 else Nat.beq id 2097 || Nat.beq id 2098)))
private def gIsRawIdQ2 (id : Nat) : Bool := (if Nat.blt id 2332 then (if Nat.blt id 2136 then (if Nat.blt id 2107 then Nat.beq id 2102 else Nat.beq id 2107 || Nat.beq id 2111) else (if Nat.blt id 2232 then Nat.beq id 2136 || Nat.beq id 2184 else Nat.beq id 2232 || Nat.beq id 2328)) else (if Nat.blt id 2460 then (if Nat.blt id 2392 then Nat.beq id 2332 else Nat.beq id 2392 || Nat.beq id 2456) else (if Nat.blt id 4129 then Nat.beq id 2460 || Nat.beq id 2594 else Nat.beq id 4129 || Nat.beq id 5139)))
private def gIsRawIdQ3 (id : Nat) : Bool := (if Nat.blt id 16912 then (if Nat.blt id 5283 then (if Nat.blt id 5219 then Nat.beq id 5153 else Nat.beq id 5219 || Nat.beq id 5248) else (if Nat.blt id 5504 then Nat.beq id 5283 || Nat.beq id 5347 else Nat.beq id 5504 || Nat.beq id 5511)) else (if Nat.blt id 30368 then (if Nat.blt id 25248 then Nat.beq id 16912 else Nat.beq id 25248 || Nat.beq id 25568) else (if Nat.blt id 47885 then Nat.beq id 30368 || Nat.beq id 30560 else Nat.beq id 47885 || Nat.beq id 48112)))

private def gIsRawId (id : Nat) : Bool :=
  if Nat.blt id 2102 then (if Nat.blt id 931 then gIsRawIdQ0 id else gIsRawIdQ1 id)
  else (if Nat.blt id 5153 then gIsRawIdQ2 id else gIsRawIdQ3 id)

private theorem gIsRawIdQ0_mem (id : Nat) (h : gIsRawIdQ0 id = true) : id ∈ gRawIds := by
  unfold gIsRawIdQ0 at h; split_ifs at h <;> simp only [Bool.or_eq_true, Nat.beq_eq] at h <;>
    first | (subst h; decide) | (rcases h with rfl | rfl <;> decide)
private theorem gIsRawIdQ1_mem (id : Nat) (h : gIsRawIdQ1 id = true) : id ∈ gRawIds := by
  unfold gIsRawIdQ1 at h; split_ifs at h <;> simp only [Bool.or_eq_true, Nat.beq_eq] at h <;>
    first | (subst h; decide) | (rcases h with rfl | rfl <;> decide)
private theorem gIsRawIdQ2_mem (id : Nat) (h : gIsRawIdQ2 id = true) : id ∈ gRawIds := by
  unfold gIsRawIdQ2 at h; split_ifs at h <;> simp only [Bool.or_eq_true, Nat.beq_eq] at h <;>
    first | (subst h; decide) | (rcases h with rfl | rfl <;> decide)
private theorem gIsRawIdQ3_mem (id : Nat) (h : gIsRawIdQ3 id = true) : id ∈ gRawIds := by
  unfold gIsRawIdQ3 at h; split_ifs at h <;> simp only [Bool.or_eq_true, Nat.beq_eq] at h <;>
    first | (subst h; decide) | (rcases h with rfl | rfl <;> decide)

private theorem gIsRawId_mem (id : Nat) (h : gIsRawId id = true) : id ∈ gRawIds := by
  unfold gIsRawId at h; split_ifs at h
  · exact gIsRawIdQ0_mem id h
  · exact gIsRawIdQ1_mem id h
  · exact gIsRawIdQ2_mem id h
  · exact gIsRawIdQ3_mem id h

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
  | .lane64 _ _ _ | .cnt _ | .cntSub255 _ | .cntClamped _ | .cntClampedSub256 _ => ty == .int .w64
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
  | lane64 _ _ _ | cnt _ | cntSub255 _ | cntClamped _ | cntClampedSub256 _ =>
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

private def gAsW64 : GVal → Option (BitVec 64)
  | .val (.int .w64 k) => some k
  | _ => none

private theorem gAsW64_sound {ctx : GCtx} {gv : GVal} {v : Val} {k : BitVec 64}
    (hm : gv.Matches ctx v) (h : gAsW64 gv = some k) : v = .int .w64 k := by
  cases gv with
  | val v0 =>
      cases v0 with
      | int w k0 => cases w <;> cases h; exact hm
      | _ => cases h
  | _ => cases h

private def evalGPureSpecial (op : ProofLib.V4.CorePureOp) (sargs : List GVal) : Option GVal :=
  match op with
  | .allocaAddr slot off =>
      if Nat.beq slot 0 then
        match off with
        | .ofNat n => match sargs with | [] => some (.ptr 0 n) | _ => none
        | .negSucc _ => none
      else none
  | .symAddr s addend =>
      match addend with
      | .ofNat n =>
          match sargs with
          | [] =>
              match kyberDecRoBaseOff s with
              | some (s0, baseOff) => some (.ro s0 ((baseOff + n) % 18446744073709551616))
              | none => some (.ro s (n % 18446744073709551616))
          | _ => none
      | .negSucc _ => none
  | .tlsBase =>
      match sargs with
      | [] => some (.val (.int .w64 0#64))
      | _ => none
  | .bin bop w =>
      match w with
      | .w64 =>
          match sargs with
          | [a, b] =>
              match bop with
              | .add =>
                  match a with
                  | .ptr base o =>
                      match gAsW64 b with | some k => some (.ptr base ((o + k.toNat) % 18446744073709551616)) | none => none
                  | .ro s o =>
                      match gAsW64 b with | some k => some (.ro s ((o + k.toNat) % 18446744073709551616)) | none => none
                  | .roPage s o =>
                      match b with | .roPageOff s' o' => if Nat.beq s s' && Nat.beq o o' then some (.ro s o) else none | _ => none
                  | .roPageOff s' o' =>
                      match b with | .roPage s o => if Nat.beq s s' && Nat.beq o o' then some (.ro s o) else none | _ => none
                  | _ =>
                      match gAsW64 a with
                      | some k =>
                          match b with
                          | .ptr base o => some (.ptr base ((o + k.toNat) % 18446744073709551616))
                          | .ro s o => some (.ro s ((o + k.toNat) % 18446744073709551616))
                          | _ => none
                      | none => none
              | .sub =>
                  match gAsW64 b with
                  | some k =>
                      match a with
                      | .ptr base o => if Nat.ble k.toNat o then some (.ptr base (o - k.toNat)) else none
                      | .cnt j => if Nat.beq k.toNat 255 && Nat.blt j 4 then some (.cntSub255 j) else none
                      | .cntClamped j => if Nat.beq k.toNat 256 && Nat.blt j 4 then some (.cntClampedSub256 j) else none
                      | _ => none
                  | none => none
              | .or =>
                  match gAsW64 a with
                  | some k =>
                      if Nat.beq k.toNat 0 then
                        if gValHasTy (.int .w64) b then some b else none
                      else
                        match b with
                        | .ptr base o => if Nat.beq base 0 && Nat.beq (o % 16) 0 && Nat.blt k.toNat 16 then some (.ptr 0 (o + k.toNat)) else none
                        | _ => match gAsW64 b with | some k2 => if Nat.beq k2.toNat 0 then some a else none | none => none
                  | none =>
                      match gAsW64 b with
                      | some k =>
                          if Nat.beq k.toNat 0 then
                            if gValHasTy (.int .w64) a then some a else none
                          else
                            match a with
                            | .ptr base o => if Nat.beq base 0 && Nat.beq (o % 16) 0 && Nat.blt k.toNat 16 then some (.ptr 0 (o + k.toNat)) else none
                            | _ => none
                      | none => none
              | .and =>
                  match a with
                  | .ro s o =>
                      match gAsW64 b with
                      | some k =>
                          if Nat.beq k.toNat 0xfffffffffffff000 then some (.roPage s o)
                          else if Nat.beq k.toNat 0xfff then some (.roPageOff s o)
                          else none
                      | none => none
                  | _ => none
              | _ => none
          | _ => none
      | _ => none
  | .cmp pred w =>
      match w with
      | .w64 =>
          match sargs with
          | [a, b] =>
              match pred with
              | .eq =>
                  match a with
                  | .ptr b1 o1 =>
                      match b with
                      | .ptr b2 o2 =>
                          if Nat.beq b1 b2 && Nat.blt o1 18446744073709551616 && Nat.blt o2 18446744073709551616
                          then some (.val (.bool (Nat.beq o1 o2))) else none
                      | _ => none
                  | .cntSub255 j =>
                      match gAsW64 b with | some k => if Nat.beq k.toNat 0 && Nat.blt j 4 then some (.cntEq255 j) else none | none => none
                  | .cntClampedSub256 j =>
                      match gAsW64 b with | some k => if Nat.beq k.toNat 0 && Nat.blt j 4 then some (.cntGe256 j) else none | none => none
                  | _ =>
                      match gAsW64 a with
                      | some k =>
                          if Nat.beq k.toNat 0 then
                            match b with
                            | .cntSub255 j => if Nat.blt j 4 then some (.cntEq255 j) else none
                            | .cntClampedSub256 j => if Nat.blt j 4 then some (.cntGe256 j) else none
                            | _ => none
                          else none
                      | none => none
              | .ne =>
                  match a with
                  | .ptr b1 o1 =>
                      match b with
                      | .ptr b2 o2 =>
                          if Nat.beq b1 b2 && Nat.blt o1 18446744073709551616 && Nat.blt o2 18446744073709551616
                          then some (.val (.bool (!Nat.beq o1 o2))) else none
                      | _ => none
                  | _ => none
              | .uge =>
                  match gAsW64 b with
                  | some k =>
                      match a with
                      | .cnt j =>
                          if Nat.beq k.toNat 255 && Nat.blt j 4 then some (.cntGe255 j)
                          else if Nat.beq k.toNat 256 && Nat.blt j 4 then some (.cntGe256 j)
                          else none
                      | .cntClamped j =>
                          if Nat.beq k.toNat 256 && Nat.blt j 4 then some (.cntGe256 j) else none
                      | _ => none
                  | none => none
              | _ => none
          | _ => none
      | _ => none
  | .boolNot =>
      match sargs with
      | [a] =>
          match a with
          | .cntEq255 j => if Nat.blt j 4 then some (.cntNe255 j) else none
          | .cntGe256 j => if Nat.blt j 4 then some (.cntLt256 j) else none
          | .cntLt256 j => if Nat.blt j 4 then some (.cntGe256 j) else none
          | _ => none
      | _ => none
  | .boolAnd =>
      match sargs with
      | [a, b] =>
          match a with
          | .cntGe255 j1 =>
              match b with
              | .cntNe255 j2 => if Nat.beq j1 j2 && Nat.blt j1 4 then some (.cntGe256 j1) else none
              | _ => none
          | .cntNe255 j2 =>
              match b with
              | .cntGe255 j1 => if Nat.beq j1 j2 && Nat.blt j1 4 then some (.cntGe256 j1) else none
              | _ => none
          | _ => none
      | _ => none
  | .select ty =>
      match sargs with
      | [c, x, y] =>
          match c with
          | .val (.bool b) =>
              let res := if b then x else y
              if gValHasTy ty res then some res else none
          | .cntGe256 j1 =>
              match ty with
              | .int .w64 =>
                  match gAsW64 x with
                  | some k =>
                      if Nat.beq k.toNat 256 then
                        match y with
                        | .cnt j2 => if Nat.beq j1 j2 && Nat.blt j1 4 then some (.cntClamped j1) else none
                        | _ => none
                      else none
                  | none => none
              | _ => none
          | _ => none
      | _ => none
  | _ => none

private def evalGPure (op : ProofLib.V4.CorePureOp) (sargs : List GVal) : GVal :=
  match evalGPureSpecial op sargs with
  | some gv => gv
  | none =>
      match op with
      | .allocaAddr _ _ | .symAddr _ _ | .tlsBase => .any
      | _ =>
          match extractGVals sargs with
          | some vs => .val (ProofLib.V4.evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 op vs)
          | none => .any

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
  have hBvEq : ∀ (k : BitVec 64) (n : Nat), Nat.beq k.toNat n = true → k = BitVec.ofNat 64 n := by
    intro k n h; rw [Nat.beq_eq] at h; rw [← h]; simp [BitVec.ofNat_toNat]
  have hNone : ∀ {P : Prop}, (none : Option GVal) = some res → P := fun h => by cases h
  cases op with
  | allocaAddr slot off =>
      dsimp only [evalGPureSpecial] at hs
      split at hs; swap; · exact hNone hs
      rename_i hSlot; rw [Nat.beq_eq] at hSlot; subst hSlot
      cases off with
      | negSucc _ => exact hNone hs
      | ofNat n =>
          cases sargs with
          | cons _ _ => exact hNone hs
          | nil =>
              cases hm; cases hs; dsimp only [GVal.Matches, ProofLib.V4.evalCorePureOp, gBases]
              simp [hAb0, BitVec.ofInt_natCast]
  | symAddr s addend =>
      dsimp only [evalGPureSpecial] at hs
      cases addend with
      | negSucc _ => exact hNone hs
      | ofNat n =>
          cases sargs with
          | cons _ _ => exact hNone hs
          | nil =>
              cases hm; dsimp only at hs
              cases hB : kyberDecRoBaseOff s with
              | none =>
                  simp only [hB] at hs; cases hs; dsimp only [GVal.Matches, ProofLib.V4.evalCorePureOp]
                  congr 1; congr 1; simp [BitVec.ofInt_natCast]; bv_omega
              | some p =>
                  rcases p with ⟨s0, baseOff⟩; simp only [hB] at hs; cases hs
                  dsimp only [GVal.Matches, ProofLib.V4.evalCorePureOp]; congr 1
                  rw [kyberDecRoBaseOff_sound ctx.pl hB]; simp [BitVec.ofInt_natCast]; bv_omega
  | tlsBase =>
      dsimp only [evalGPureSpecial] at hs
      cases sargs with | cons _ _ => exact hNone hs | nil => cases hm; cases hs; rfl
  | bin bop w =>
      cases w <;> try (dsimp only [evalGPureSpecial] at hs; exact hNone hs)
      rcases sargs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (dsimp only [evalGPureSpecial] at hs; exact hNone hs)
      rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
      cases bop <;> try (dsimp only [evalGPureSpecial] at hs; exact hNone hs)
      · dsimp only [evalGPureSpecial] at hs
        have hAddPtr : ∀ (isL : Bool) (base o : Nat) (k : BitVec 64),
            (GVal.ptr base ((o + k.toNat) % 18446744073709551616)).Matches ctx
              (ProofLib.V4.evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 (.bin .add .w64)
                (if isL then [.int .w64 k, .int .w64 (gBases ctx base + BitVec.ofNat 64 o)]
                 else [.int .w64 (gBases ctx base + BitVec.ofNat 64 o), .int .w64 k])) := fun isL base o k => by
          cases isL <;> (dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD, ProofLib.V4.W.bits]; congr 1; bv_omega)
        have hAddRo : ∀ (isL : Bool) (s o : Nat) (k : BitVec 64),
            (GVal.ro s ((o + k.toNat) % 18446744073709551616)).Matches ctx
              (ProofLib.V4.evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 (.bin .add .w64)
                (if isL then [.int .w64 k, .int .w64 (kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 o)]
                 else [.int .w64 (kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 o), .int .w64 k])) := fun isL s o k => by
          cases isL <;> (dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD, ProofLib.V4.W.bits]; congr 1; bv_omega)
        cases a with
        | ptr base o =>
            cases hB : gAsW64 b with | none => simp only [hB] at hs; exact hNone hs | some k =>
            simp only [hB] at hs; cases hs; dsimp only [GVal.Matches] at h1; rw [h1, gAsW64_sound h2 hB]; exact hAddPtr false base o k
        | ro s o =>
            cases hB : gAsW64 b with | none => simp only [hB] at hs; exact hNone hs | some k =>
            simp only [hB] at hs; cases hs; dsimp only [GVal.Matches] at h1; rw [h1, gAsW64_sound h2 hB]; exact hAddRo false s o k
        | roPage s o =>
            cases b <;> try exact hNone hs
            dsimp only at hs; split at hs <;> try exact hNone hs
            cases hs; rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc; rcases hc with ⟨rfl, rfl⟩
            dsimp only [GVal.Matches] at h1 h2; rw [h1, h2]
            dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD, ProofLib.V4.W.bits]; congr 1; exact bv64_page_add_off _
        | roPageOff s' o' =>
            cases b <;> try exact hNone hs
            dsimp only at hs; split at hs <;> try exact hNone hs
            cases hs; rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc; rcases hc with ⟨rfl, rfl⟩
            dsimp only [GVal.Matches] at h1 h2; rw [h1, h2]
            dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD, ProofLib.V4.W.bits]; congr 1; rw [BitVec.add_comm]; exact bv64_page_add_off _
        | val v =>
            cases hA : gAsW64 (.val v) with | none => simp only [hA] at hs; exact hNone hs | some k =>
            simp only [hA] at hs; cases b with
            | ptr base o => cases hs; dsimp only [GVal.Matches] at h2; rw [gAsW64_sound h1 hA, h2]; exact hAddPtr true base o k
            | ro s o => cases hs; dsimp only [GVal.Matches] at h2; rw [gAsW64_sound h1 hA, h2]; exact hAddRo true s o k
            | _ => exact hNone hs
        | _ => exact hNone hs
      · dsimp only [evalGPureSpecial] at hs
        cases hB : gAsW64 b with | none => simp only [hB] at hs; exact hNone hs | some k =>
        simp only [hB] at hs; have hkVal := gAsW64_sound h2 hB
        cases a with
        | ptr base o =>
            dsimp only at hs; split at hs <;> try exact hNone hs
            cases hs; rename_i hle; rw [Nat.ble_eq] at hle; dsimp only [GVal.Matches] at h1; rw [h1, hkVal]
            dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD, ProofLib.V4.W.bits]; congr 1
            have hkLt : k.toNat < 2 ^ 64 := k.isLt
            have hBv : BitVec.ofNat 64 (o - k.toNat) + k = BitVec.ofNat 64 o := by
              have h := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel hle); rwa [BitVec.ofNat_add, BitVec.ofNat_toNat] at h
            bv_omega
        | cnt j =>
            dsimp only at hs; split at hs <;> try exact hNone hs
            cases hs; rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
            have hk : k = 255#64 := hBvEq k 255 (Nat.beq_eq.mpr hc.1); subst hk
            dsimp only [GVal.Matches] at h1; rw [h1, hkVal]; rfl
        | cntClamped j =>
            dsimp only at hs; split at hs <;> try exact hNone hs
            cases hs; rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
            have hk : k = 256#64 := hBvEq k 256 (Nat.beq_eq.mpr hc.1); subst hk
            dsimp only [GVal.Matches] at h1; rw [h1, hkVal]; rfl
        | _ => exact hNone hs
      · dsimp only [evalGPureSpecial] at hs
        cases a <;> try exact hNone hs
        rename_i s o
        cases hB : gAsW64 b with | none => simp only [hB] at hs; exact hNone hs | some k =>
        simp only [hB] at hs; have hkVal := gAsW64_sound h2 hB; dsimp only [GVal.Matches] at h1
        split at hs
        · cases hs; rename_i hk; have hk' : k = 0xfffffffffffff000#64 := hBvEq k 0xfffffffffffff000 hk; subst hk'; rw [h1, hkVal]; rfl
        · split at hs <;> try exact hNone hs
          cases hs; rename_i hk; have hk' : k = 0xfff#64 := hBvEq k 0xfff hk; subst hk'; rw [h1, hkVal]; rfl
      · dsimp only [evalGPureSpecial] at hs
        have hOrPtr : ∀ (isL : Bool) (base o : Nat) (k : BitVec 64),
            (Nat.beq base 0 && Nat.beq (o % 16) 0 && Nat.blt k.toNat 16) = true →
            (GVal.ptr 0 (o + k.toNat)).Matches ctx
              (ProofLib.V4.evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 (.bin .or .w64)
                (if isL then [.int .w64 k, .int .w64 (gBases ctx base + BitVec.ofNat 64 o)]
                 else [.int .w64 (gBases ctx base + BitVec.ofNat 64 o), .int .w64 k])) := by
          intro isL base o k hc; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc; rcases hc with ⟨⟨rfl, ho⟩, hk⟩
          cases isL <;> (dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD, ProofLib.V4.W.bits, gBases]; congr 1)
          · exact bv64_align16_or hAlign ho hk
          · rw [BitVec.or_comm]; exact bv64_align16_or hAlign ho hk
        cases hA : gAsW64 a with
        | some k =>
            simp only [hA] at hs; have hkVal := gAsW64_sound h1 hA
            split at hs
            · rename_i hk; split at hs <;> try exact hNone hs
              cases hs; rename_i ht; have hk' : k = 0#64 := hBvEq k 0 hk; subst hk'; rw [hkVal]; exact hOr0 true res _ h2 ht
            · cases b with
              | ptr base o =>
                  dsimp only at hs; split at hs <;> try exact hNone hs
                  cases hs; rename_i hc; dsimp only [GVal.Matches] at h2; rw [hkVal, h2]; exact hOrPtr true base o k hc
              | val v2 =>
                  cases hB : gAsW64 (.val v2) with | none => simp only [hB] at hs; exact hNone hs | some k2 =>
                  simp only [hB] at hs; split at hs <;> try exact hNone hs
                  cases hs; rename_i hk2; have hk2' : k2 = 0#64 := hBvEq k2 0 hk2; subst hk2'
                  have hk2Val := gAsW64_sound h2 hB; rw [hk2Val]
                  have htA : gValHasTy (.int .w64) res = true := by
                    cases res with
                    | val v0 => cases v0 with | int w0 _ => cases w0 <;> cases hA; rfl | _ => cases hA
                    | _ => cases hA
                  exact hOr0 false res _ h1 htA
              | _ => exact hNone hs
        | none =>
            simp only [hA] at hs
            cases hB : gAsW64 b with | none => simp only [hB] at hs; exact hNone hs | some k =>
            simp only [hB] at hs; have hkVal := gAsW64_sound h2 hB
            split at hs
            · rename_i hk; split at hs <;> try exact hNone hs
              cases hs; rename_i ht; have hk' : k = 0#64 := hBvEq k 0 hk; subst hk'; rw [hkVal]; exact hOr0 false res _ h1 ht
            · cases a with
              | ptr base o =>
                  dsimp only at hs; split at hs <;> try exact hNone hs
                  cases hs; rename_i hc; dsimp only [GVal.Matches] at h1; rw [h1, hkVal]; exact hOrPtr false base o k hc
              | _ => exact hNone hs
  | cmp pred w =>
      cases w <;> try (dsimp only [evalGPureSpecial] at hs; exact hNone hs)
      rcases sargs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (dsimp only [evalGPureSpecial] at hs; exact hNone hs)
      rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
      cases pred <;> try (dsimp only [evalGPureSpecial] at hs; exact hNone hs)
      · dsimp only [evalGPureSpecial] at hs
        have hCnt255 : ∀ (isL : Bool) (j : Nat), j < 4 →
            (GVal.cntEq255 j).Matches ctx
              (ProofLib.V4.evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 (.cmp .eq .w64)
                (if isL then [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 (ctx.cnts j) - 255#64)]
                 else [.int .w64 (BitVec.ofNat 64 (ctx.cnts j) - 255#64), .int .w64 0#64])) := fun isL j hj => by
          have hB := hCnts j hj
          cases isL <;> (dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD]; congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; bv_omega)
        have hCnt256 : ∀ (isL : Bool) (j : Nat),
            (GVal.cntGe256 j).Matches ctx
              (ProofLib.V4.evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 (.cmp .eq .w64)
                (if isL then [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 (min 256 (ctx.cnts j)) - 256#64)]
                 else [.int .w64 (BitVec.ofNat 64 (min 256 (ctx.cnts j)) - 256#64), .int .w64 0#64])) := fun isL j => by
          have hLe : min 256 (ctx.cnts j) ≤ 256 := Nat.min_le_left _ _
          cases isL <;> (
            dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD]; congr 1
            rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
            exact ⟨fun heq => by have : min 256 (ctx.cnts j) = 256 := (by bv_omega); omega, fun hge => by rw [Nat.min_eq_left hge]; decide⟩)
        cases a with
        | ptr b1 o1 =>
            cases b <;> try exact hNone hs
            rename_i b2 o2; dsimp only at hs; split at hs <;> try exact hNone hs
            cases hs; rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc; rcases hc with ⟨⟨rfl, ho1⟩, ho2⟩
            dsimp only [GVal.Matches] at h1 h2; rw [h1, h2]
            dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD]
            congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq]; exact hPtrEq _ o1 o2 ho1 ho2
        | cntSub255 j =>
            cases hB : gAsW64 b with | none => simp only [hB] at hs; exact hNone hs | some k =>
            simp only [hB] at hs; split at hs <;> try exact hNone hs
            cases hs; rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
            have hk' : k = 0#64 := hBvEq k 0 (Nat.beq_eq.mpr hc.1); subst hk'
            dsimp only [GVal.Matches] at h1; rw [h1, gAsW64_sound h2 hB]; exact hCnt255 false j hc.2
        | cntClampedSub256 j =>
            cases hB : gAsW64 b with | none => simp only [hB] at hs; exact hNone hs | some k =>
            simp only [hB] at hs; split at hs <;> try exact hNone hs
            cases hs; rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
            have hk' : k = 0#64 := hBvEq k 0 (Nat.beq_eq.mpr hc.1); subst hk'
            dsimp only [GVal.Matches] at h1; rw [h1, gAsW64_sound h2 hB]; exact hCnt256 false j
        | val v =>
            cases hA : gAsW64 (.val v) with | none => simp only [hA] at hs; exact hNone hs | some k =>
            simp only [hA] at hs; split at hs; swap; · exact hNone hs
            rename_i hk; have hk' : k = 0#64 := hBvEq k 0 hk; subst hk'
            have hkVal := gAsW64_sound h1 hA
            cases b with
            | cntSub255 j =>
                dsimp only at hs; split at hs <;> try exact hNone hs
                cases hs; rename_i hj; rw [Nat.blt_eq] at hj
                dsimp only [GVal.Matches] at h2; rw [hkVal, h2]; exact hCnt255 true j hj
            | cntClampedSub256 j =>
                dsimp only at hs; split at hs <;> try exact hNone hs
                cases hs; dsimp only [GVal.Matches] at h2; rw [hkVal, h2]; exact hCnt256 true j
            | _ => exact hNone hs
        | _ => exact hNone hs
      · dsimp only [evalGPureSpecial] at hs
        cases a <;> try exact hNone hs
        cases b <;> try exact hNone hs
        rename_i b1 o1 b2 o2; dsimp only at hs; split at hs <;> try exact hNone hs
        cases hs; rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc; rcases hc with ⟨⟨rfl, ho1⟩, ho2⟩
        dsimp only [GVal.Matches] at h1 h2; rw [h1, h2]
        dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD]
        congr 1; rw [Bool.eq_iff_iff, bne_iff_ne]; simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact not_congr (hPtrEq _ o1 o2 ho1 ho2)
      · dsimp only [evalGPureSpecial] at hs
        cases hB : gAsW64 b with | none => simp only [hB] at hs; exact hNone hs | some k =>
        simp only [hB] at hs; have hkVal := gAsW64_sound h2 hB
        cases a with
        | cnt j =>
            dsimp only at hs; split at hs
            · cases hs; rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
              have hB' := hCnts j hc.2; have hk' : k = 255#64 := hBvEq k 255 (Nat.beq_eq.mpr hc.1); subst hk'
              dsimp only [GVal.Matches] at h1; rw [h1, hkVal]
              dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD]; congr 1; rw [Bool.eq_iff_iff, BitVec.ule_iff_toNat_le, decide_eq_true_eq]; simp only [BitVec.toNat_ofNat, ProofLib.V4.W.bits]; omega
            · split at hs <;> try exact hNone hs
              cases hs; rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
              have hB' := hCnts j hc.2; have hk' : k = 256#64 := hBvEq k 256 (Nat.beq_eq.mpr hc.1); subst hk'
              dsimp only [GVal.Matches] at h1; rw [h1, hkVal]
              dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD]; congr 1; rw [Bool.eq_iff_iff, BitVec.ule_iff_toNat_le, decide_eq_true_eq]; simp only [BitVec.toNat_ofNat, ProofLib.V4.W.bits]; omega
        | cntClamped j =>
            dsimp only at hs; split at hs <;> try exact hNone hs
            cases hs; rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
            have hB' := hCnts j hc.2; have hk' : k = 256#64 := hBvEq k 256 (Nat.beq_eq.mpr hc.1); subst hk'
            dsimp only [GVal.Matches] at h1; rw [h1, hkVal]
            dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.getD]; congr 1; rw [Bool.eq_iff_iff, BitVec.ule_iff_toNat_le, decide_eq_true_eq]; simp only [BitVec.toNat_ofNat, ProofLib.V4.W.bits]; omega
        | _ => exact hNone hs
  | boolNot =>
      dsimp only [evalGPureSpecial] at hs
      rcases sargs with _ | ⟨a, _ | _⟩ <;> try exact hNone hs
      rcases hm with _ | ⟨h1, _ | _⟩
      cases a with
      | cntEq255 j =>
          dsimp only at hs; split at hs <;> try exact hNone hs
          cases hs; dsimp only [GVal.Matches] at h1; rw [h1]
          dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asBool, List.getD]; congr 1
      | cntGe256 j =>
          dsimp only at hs; split at hs <;> try exact hNone hs
          cases hs; dsimp only [GVal.Matches] at h1; rw [h1]
          dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asBool, List.getD]; congr 1; rw [Bool.eq_iff_iff]; simp
      | cntLt256 j =>
          dsimp only at hs; split at hs <;> try exact hNone hs
          cases hs; dsimp only [GVal.Matches] at h1; rw [h1]
          dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asBool, List.getD]; congr 1; rw [Bool.eq_iff_iff]; simp
      | _ => exact hNone hs
  | boolAnd =>
      dsimp only [evalGPureSpecial] at hs
      rcases sargs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try exact hNone hs
      rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
      cases a with
      | cntGe255 j1 =>
          cases b <;> try exact hNone hs
          dsimp only at hs; split at hs <;> try exact hNone hs
          cases hs; rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc; rcases hc with ⟨rfl, _⟩
          dsimp only [GVal.Matches] at h1 h2; rw [h1, h2]
          dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asBool, List.getD]; congr 1; rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]; omega
      | cntNe255 j2 =>
          cases b <;> try exact hNone hs
          dsimp only at hs; split at hs <;> try exact hNone hs
          cases hs; rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc; rcases hc with ⟨rfl, _⟩
          dsimp only [GVal.Matches] at h1 h2; rw [h1, h2]
          dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asBool, List.getD]; congr 1; rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]; omega
      | _ => exact hNone hs
  | select ty =>
      dsimp only [evalGPureSpecial] at hs
      rcases sargs with _ | ⟨c, _ | ⟨x, _ | ⟨y, _ | _⟩⟩⟩ <;> try exact hNone hs
      rcases hm with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩
      cases c with
      | val v =>
          cases v <;> try exact hNone hs
          rename_i b; dsimp only [GVal.Matches] at h1; rw [h1]; cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hs; split at hs <;> try exact hNone hs
            cases hs; rename_i ht
            have hty := gValHasTy_sound h3 ht; simpa [ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asBool, List.getD, hty] using h3
          · simp only [↓reduceIte] at hs; split at hs <;> try exact hNone hs
            cases hs; rename_i ht
            have hty := gValHasTy_sound h2 ht; simpa [ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asBool, List.getD, hty] using h2
      | cntGe256 j1 =>
          cases ty <;> try exact hNone hs
          rename_i w'; cases w' <;> try exact hNone hs
          cases hX : gAsW64 x with | none => simp only [hX] at hs; exact hNone hs | some k =>
          simp only [hX] at hs; split at hs; swap; · exact hNone hs
          rename_i hk; have hk' : k = 256#64 := hBvEq k 256 hk; subst hk'
          cases y <;> try exact hNone hs
          rename_i j2; dsimp only at hs; split at hs <;> try exact hNone hs
          cases hs; rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc; rcases hc with ⟨rfl, _⟩
          dsimp only [GVal.Matches] at h1 h3; rw [h1, gAsW64_sound h2 hX, h3]
          dsimp [GVal.Matches, ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asBool, List.getD]
          by_cases hge : 256 ≤ ctx.cnts j1
          · simp only [hge, decide_true, ↓reduceIte, Val.ty]; rw [Nat.min_eq_left hge]
          · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, Val.ty]; rw [Nat.min_eq_right (by omega)]
      | _ => exact hNone hs
  | const _ _ | const128 _ | constBool _ | un _ _ | ovf _ _ | adc _ | adcCarry _ | adcOvf _
  | sbb _ | sbbBorrow _ | sbbOvf _ | zext _ _ | sext _ _ | trunc _ _
  | insertBits _ _ _ | insertLane128 _ _ | parity8 | boolOr | boolXor =>
      dsimp only [evalGPureSpecial] at hs; exact hNone hs

private theorem evalGPure_sound {ctx : GCtx} {ab : AllocaId → BitVec 64}
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0)
    (hCnts : ∀ j < 4, ctx.cnts j ≤ 272)
    (op : ProofLib.V4.CorePureOp) (sargs : List GVal) (args : List Val)
    (hm : List.Forall₂ (GVal.Matches ctx) sargs args) :
    (evalGPure op sargs).Matches ctx
      (ProofLib.V4.evalCorePureOp (kyberDecDivSymAddr ctx.pl) ab 0#64 op args) := by
  unfold evalGPure
  cases hSp : evalGPureSpecial op sargs with
  | some gv => exact evalGPureSpecial_sound hAb0 hAlign hCnts op sargs args gv hm hSp
  | none =>
      cases op with
      | allocaAddr _ _ | symAddr _ _ | tlsBase => trivial
      | const _ _ | const128 _ | constBool _ | bin _ _ | un _ _ | cmp _ _ | ovf _ _
      | adc _ | adcCarry _ | adcOvf _ | sbb _ | sbbBorrow _ | sbbOvf _
      | zext _ _ | sext _ _ | trunc _ _ | select _
      | insertBits _ _ _ | insertLane128 _ _ | parity8
      | boolNot | boolAnd | boolOr | boolXor =>
          cases hEx : extractGVals sargs with
          | none => trivial
          | some vs =>
              have hEq := extractGVals_sound hm hEx
              subst hEq; rfl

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
    | none => simp only [hEx] at hf; split at hf <;> cases hf; rename_i hc; exact hAny (List.contains_iff_mem.mp hc)
    | some vs =>
        simp only [hEx] at hf; split at hf
        · rename_i hSimd; cases hEv : ProofLib.Arm64.V4.arm64RawSimdEval id vs with
          | none => simp only [hEv] at hf; split at hf <;> cases hf; rename_i hc; exact hAny (List.contains_iff_mem.mp hc)
          | some outs0 =>
              cases outs0 with
              | cons out0 rest0 =>
                  cases rest0 with
                  | nil =>
                      simp only [hEv, Option.some.injEq] at hf; subst hf
                      have hEqArgs := extractGVals_sound hm hEx; subst hEqArgs
                      have ⟨hIsS, hDet, eff, timing, ty, hTab⟩ := gSimdEvalIds_ok id (List.contains_iff_mem.mp hSimd)
                      refine ⟨⟨eff, timing, [ty], hTab, rfl⟩, fun outs hRel _ => ?_⟩
                      have hEv' := (ProofLib.Arm64.V4.arm64RawRel_simd_iff_eval cfg hIsS hDet args outs).mp hRel
                      rw [hEv] at hEv'; rw [(Option.some.inj hEv').symm]; exact .cons rfl .nil
                  | cons _ _ => simp only [hEv] at hf; split at hf <;> cases hf; rename_i hc; exact hAny (List.contains_iff_mem.mp hc)
              | nil => simp only [hEv] at hf; split at hf <;> cases hf; rename_i hc; exact hAny (List.contains_iff_mem.mp hc)
        · split at hf <;> cases hf; rename_i hc; exact hAny (List.contains_iff_mem.mp hc)
  unfold evalGIsaRaw at he; split at he
  · rename_i vn; cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1
    exact hOne 0x05ef _ _ rfl (by decide) rfl (rawRel_fneg2d cfg vn) rfl
  · rename_i half; cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1
    exact hOne 0x1480 _ _ rfl (by decide) rfl (rawRel_dup2d cfg ⟨0, by decide⟩ _) (by dsimp [GVal.Matches]; congr 2; funext _; rw [lane64_word128_rho ctx.rho half ⟨0, by decide⟩]; simp)
  · rename_i vn; cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1
    exact hOne 0x1480 _ _ rfl (by decide) rfl (rawRel_dup2d cfg ⟨0, by decide⟩ vn) (by dsimp [GVal.Matches]; rw [pack2x64_const_eq, lane64_0_eq_truncate])
  · rename_i half; cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1
    exact hOne 0x1580 _ _ rfl (by decide) rfl (rawRel_dup2d cfg ⟨1, by decide⟩ _) (by dsimp [GVal.Matches]; congr 2; funext _; rw [lane64_word128_rho ctx.rho half ⟨1, by decide⟩]; cases half <;> rfl)
  · rename_i vn; cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1
    exact hOne 0x1580 _ _ rfl (by decide) rfl (rawRel_dup2d cfg ⟨1, by decide⟩ vn) (by dsimp [GVal.Matches]; rw [pack2x64_const_eq]; simp [AtomSep.Pure.lane64])
  · rename_i x y; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
    split at he
    · rename_i hc; cases he; simp only [Bool.and_eq_true] at hc
      have hxy := gVal_eq_of_beq hc.1; subst hxy; have hty := gValHasTy_sound h1 hc.2
      rename_i v1 v2; cases v1 with | int _ _ | bool _ => cases hty | v128 bv1 =>
      have hveq : v2 = .v128 bv1 := by cases x <;> dsimp only [GVal.Matches] at h1 h2 <;> simp_all [gValHasTy]
      subst hveq; exact hOne 0x0343 _ _ rfl (by decide) rfl (rawRel_orr16b cfg bv1) h1
    · split at he <;> cases he; exact hAny (by decide)
  · rename_i p1 k1 p2 k2; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
    split at he
    · rename_i hp; cases he; rw [beq_iff_eq] at hp; subst hp; dsimp only [GVal.Matches] at h1 h2; subst h1; subst h2
      exact hOne 0x083b _ _ rfl (by decide) rfl (rawRel_zip_2d cfg false _ _) (by dsimp [GVal.Matches]; simp [pure_lane64_dualLane_0])
    · cases he; exact hAny (by decide)
  · rename_i p1 k1 p2 k2; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
    split at he
    · rename_i hp; cases he; rw [beq_iff_eq] at hp; subst hp; dsimp only [GVal.Matches] at h1 h2; subst h1; subst h2
      exact hOne 0x083f _ _ rfl (by decide) rfl (rawRel_zip_2d cfg true _ _) (by dsimp [GVal.Matches]; simp [pure_lane64_dualLane_1])
    · cases he; exact hAny (by decide)
  · rename_i p k; cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1
    exact hOne 0x08b8 _ _ rfl (by decide) rfl (rawRel_dupScalar_d1 cfg _) (by dsimp [GVal.Matches]; simp [pure_lane64_dualLane_1])
  · rename_i p k; cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1
    exact hOne 0x1587 _ _ rfl (by decide) rfl (rawRel_umov64_1 cfg _) (by dsimp [GVal.Matches]; simp [pure_lane64_dualLane_1])
  · rename_i p k; cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1
    exact hOne 0x0107 _ _ rfl (by decide) rfl (rawRel_v128ToScalar_w64 cfg _) (by dsimp only [GVal.Matches]; rw [← lane64_0_eq_truncate]; simp [pure_lane64_dualLane_0])
  · rename_i p k; cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1
    exact hOne 0x0107 _ _ rfl (by decide) rfl (rawRel_v128ToScalar_w64 cfg _) (by dsimp only [GVal.Matches]; simp only [↓reduceIte]; congr 1; bv_omega)
  · rename_i hi p k1 k2; cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1
    exact hOne 0x0107 _ _ rfl (by decide) rfl (rawRel_v128ToScalar_w64 cfg _) (by dsimp only [GVal.Matches]; rw [lane64_pack2x64_0]; rfl)
  · rename_i p k; cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1
    exact hOne 0x0111 _ _ rfl (by decide) rfl (rawRel_fmovXFromD cfg _) (by dsimp only [GVal.Matches]; rw [← lane64_0_eq_truncate]; simp [pure_lane64_dualLane_0])
  · rename_i p k; cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1
    exact hOne 0x0111 _ _ rfl (by decide) rfl (rawRel_fmovXFromD cfg _) (by dsimp only [GVal.Matches]; simp only [↓reduceIte]; congr 1; bv_omega)
  · rename_i hi p k1 k2; cases he; rcases hm with _ | ⟨h1, _ | _⟩; dsimp only [GVal.Matches] at h1; subst h1
    exact hOne 0x0111 _ _ rfl (by decide) rfl (rawRel_fmovXFromD cfg _) (by dsimp only [GVal.Matches]; rw [lane64_pack2x64_0]; rfl)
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

private def gStepOp (extCalls : Bool) (op : ProofLib.V4.Op) (st : List GVal × GSlots) : Option (List GVal × GSlots) :=
  let (senv, slots) := st
  match op with
  | .pure pop argVars =>
      some (evalGPure pop (argVars.map fun v => senv.getD v .any) :: senv, slots)
  | .undef _ =>
      if extCalls then some (.any :: senv, slots) else none
  | .isaRaw id argVars =>
      if extCalls then
        if gIsRawId id then some (.any :: senv, slots) else none
      else
        match evalGIsaRaw id (argVars.map fun v => senv.getD v .any) with
        | some outs => some (outs.reverse ++ senv, slots)
        | none => none
  | .load w addrVar =>
      match senv.getD addrVar .any with
      | .ptr 0 off =>
          if Nat.ble (off + w.bytes) 34800 then
            some ((if extCalls then gSlotsLookupExact slots off w else gSlotsLookup slots off w) :: senv, slots)
          else none
      | .ptr 1 off =>
          if Nat.ble (off + w.bytes) 3168 then
            let gv :=
              if extCalls then .any
              else if w == .w128 && off == 3072 then .rhoVec false
              else if w == .w128 && off == 3088 then .rhoVec true
              else .any
            some (gv :: senv, slots)
          else none
      | .ptr 2 off =>
          if extCalls && Nat.ble (off + w.bytes) 1568 then some (.any :: senv, slots) else none
      | .ro s off =>
          if extCalls then
            if Nat.beq s 6 then
              if Nat.ble (off + w.bytes) 256 then
                some (.val (Val.decodeLE w ((Ntt1024Rodata.zetaAtom.bytes.drop off).take w.bytes)) :: senv, slots)
              else none
            else
              match kyberDecRoLen s with
              | some n => if Nat.ble (off + w.bytes) n then some (.any :: senv, slots) else none
              | none => none
          else
            match kyberDecRoExactBytes s with
            | some bs =>
                if Nat.ble (off + w.bytes) bs.length then
                  some (.val (Val.decodeLE w ((bs.drop off).take w.bytes)) :: senv, slots)
                else none
            | none => none
      | _ => none
  | .store w addrVar valVar =>
      match senv.getD addrVar .any with
      | .ptr 0 off =>
          if Nat.ble (off + w.bytes) 34800 then
            let gv := senv.getD valVar .any
            let gvStore := if (extCalls && w != .w64) || !gValTyOk w gv then .any else gv
            some (senv, gSlotsWrite slots off w gvStore)
          else none
      | _ => none
  | .call sym cc argVars =>
      if Nat.beq sym 0 && Nat.beq cc 1 then
        match argVars with
        | [dstVar, cVar, lenVar] =>
            match senv.getD dstVar .any, senv.getD cVar .any, senv.getD lenVar .any with
            | .ptr 0 off, .val (.int .w64 _), .val (.int .w64 lenBv) =>
                if Nat.ble (off + lenBv.toNat) 34800 then
                  some (.ptr 0 off :: senv, gSlotsInvalidate slots off lenBv.toNat)
                else none
            | _, _, _ => none
        | _ => none
      else if Nat.beq sym 2 && Nat.beq cc 1 then
        match argVars with
        | [dstVar, srcVar, lenVar] =>
            match senv.getD dstVar .any, senv.getD srcVar .any, senv.getD lenVar .any with
            | .ptr 0 dOff, .ptr sBase sOff, .val (.int .w64 lenBv) =>
                if (extCalls || Nat.beq sBase 0) && gCanReadWrite sBase sOff lenBv.toNat dOff lenBv.toNat then
                  some (.ptr 0 dOff :: senv, gSlotsInvalidate slots dOff lenBv.toNat)
                else none
            | _, _, _ => none
        | _ => none
      else if !extCalls then none
      else if Nat.beq sym 5 && Nat.beq cc 2 then
        match argVars with
        | [inVar, lenVar, outVar] =>
            match senv.getD inVar .any, senv.getD lenVar .any, senv.getD outVar .any with
            | .ptr iBase iOff, .val (.int .w64 inLen), .ptr 0 oOff =>
                if Nat.ble 22 inLen.toNat && gCanReadWrite iBase iOff 22 oOff 32 then
                  some (senv, gSlotsInvalidate slots oOff 32)
                else none
            | _, _, _ => none
        | _ => none
      else if Nat.beq sym 7 && Nat.beq cc 2 then
        match argVars with
        | [inVar, lenVar, outVar] =>
            match senv.getD inVar .any, senv.getD lenVar .any, senv.getD outVar .any with
            | .ptr iBase iOff, .val (.int .w64 inLen), .ptr 0 oOff =>
                if Nat.ble 10 inLen.toNat && gCanReadWrite iBase iOff 10 oOff 32 then
                  some (senv, gSlotsInvalidate slots oOff 32)
                else none
            | _, _, _ => none
        | _ => none
      else if Nat.beq sym 15 && Nat.beq cc 1 then
        match argVars with
        | [descVar, out0Var, out1Var] =>
            match senv.getD descVar .any, senv.getD out0Var .any, senv.getD out1Var .any with
            | .ptr 0 dOff, .ptr 0 o0, .ptr 0 o1 =>
                match gSlotsLookupExact slots dOff .w64, gSlotsLookupExact slots (dOff + 8) .w64,
                      gSlotsLookupExact slots (dOff + 16) .w64, gSlotsLookupExact slots (dOff + 24) .w64 with
                | .ptr pBase pOff, .val (.int .w64 msgLen), .ptr pBase2 pOff2, .val (.int .w64 msgLen2) =>
                    if Nat.beq pBase pBase2 && Nat.beq pOff pOff2 && msgLen == msgLen2 && Nat.blt msgLen.toNat 72 &&
                        gCanKeccak dOff o0 o1 64 pBase pOff msgLen.toNat then
                      some (.any :: senv, gSlotsInvalidate (gSlotsInvalidate slots o0 64) o1 64)
                    else none
                | _, _, _, _ => none
            | _, _, _ => none
        | _ => none
      else if Nat.beq sym 16 && Nat.beq cc 3 then
        match argVars with
        | [descVar, out0Var, out0LenVar, out1Var, out1LenVar] =>
            match senv.getD descVar .any, senv.getD out0Var .any, senv.getD out0LenVar .any,
                  senv.getD out1Var .any, senv.getD out1LenVar .any with
            | .ptr 0 dOff, .ptr 0 o0, .val (.int .w64 ol0), .ptr 0 o1, .val (.int .w64 ol1) =>
                if ol0 == ol1 && (Nat.beq ol0.toNat 32 || Nat.beq ol0.toNat 128) then
                  let outLen := ol0.toNat
                  match gSlotsLookupExact slots dOff .w64, gSlotsLookupExact slots (dOff + 8) .w64,
                        gSlotsLookupExact slots (dOff + 16) .w64, gSlotsLookupExact slots (dOff + 24) .w64 with
                  | .ptr pBase pOff, .val (.int .w64 msgLen), .ptr pBase2 pOff2, .val (.int .w64 msgLen2) =>
                      if Nat.beq pBase pBase2 && Nat.beq pOff pOff2 && msgLen == msgLen2 && Nat.blt msgLen.toNat (2 ^ 32) &&
                          gCanKeccak dOff o0 o1 outLen pBase pOff msgLen.toNat then
                        some (.any :: senv, gSlotsInvalidate (gSlotsInvalidate slots o0 outLen) o1 outLen)
                      else none
                  | _, _, _, _ => none
                else none
            | _, _, _, _, _ => none
        | _ => none
      else none
  | _ => none

private def strictGVal {β : Type} (gv : GVal) (k : GVal → β) : β :=
  match gv with
  | .any => k .any | .val v => k (.val v) | .ptr b o => k (.ptr b o) | .ro s o => k (.ro s o)
  | .roPage s o => k (.roPage s o) | .roPageOff s o => k (.roPageOff s o) | .rhoVec hi => k (.rhoVec hi)
  | .rhoDup x => k (.rhoDup x) | .lane p l => k (.lane p l) | .laneZip hi p k1 k2 => k (.laneZip hi p k1 k2)
  | .lane64 hi p l => k (.lane64 hi p l) | .laneHiZext p l => k (.laneHiZext p l) | .cnt j => k (.cnt j)
  | .cntClamped j => k (.cntClamped j) | .cntSub255 j => k (.cntSub255 j)
  | .cntClampedSub256 j => k (.cntClampedSub256 j) | .cntEq255 j => k (.cntEq255 j)
  | .cntNe255 j => k (.cntNe255 j) | .cntGe255 j => k (.cntGe255 j) | .cntGe256 j => k (.cntGe256 j)
  | .cntLt256 j => k (.cntLt256 j)

private theorem strictGVal_eq {β : Type} (gv : GVal) (k : GVal → β) : strictGVal gv k = k gv := by
  cases gv <;> rfl

private def strictGHead {β : Type} (senv : List GVal) (k : List GVal → β) : β :=
  match senv with | [] => k [] | gv :: rest => strictGVal gv fun gv' => k (gv' :: rest)

private theorem strictGHead_eq {β : Type} (senv : List GVal) (k : List GVal → β) :
    strictGHead senv k = k senv := by
  cases senv with | nil => rfl | cons gv rest => dsimp only [strictGHead]; exact strictGVal_eq gv _

private def strictGValList {β : Type} : List GVal → (List GVal → β) → β
  | [], k => k [] | gv :: rest, k => strictGVal gv fun gv' => strictGValList rest fun rest' => k (gv' :: rest')

private theorem strictGValList_eq {β : Type} : ∀ (l : List GVal) (k : List GVal → β),
    strictGValList l k = k l
  | [], _ => rfl
  | gv :: rest, k => by dsimp only [strictGValList]; rw [strictGVal_eq, strictGValList_eq]

private def gStepOps (extCalls : Bool) : List ProofLib.V4.Op → List GVal × GSlots → Option (List GVal × GSlots)
  | [], st => some st
  | op :: rest, st =>
      match gStepOp extCalls op st with
      | some st' => gStepOps extCalls rest st'
      | none => none

private def gStepOpsFast (extCalls : Bool) : List ProofLib.V4.Op → List GVal × GSlots → Option (List GVal × GSlots)
  | [], st => some st
  | op :: rest, st =>
      match gStepOp extCalls op st with
      | none => none
      | some (senv', slots') =>
          match op with
          | .store _ _ _ | .call _ _ _ =>
              strictGHead senv' fun senv'' =>
                MlKemV5SymEngine.strictExtList slots' fun slots'' =>
                  gStepOpsFast extCalls rest (senv'', slots'')
          | _ =>
              strictGHead senv' fun senv'' =>
                gStepOpsFast extCalls rest (senv'', slots')

private theorem gStepOpsFast_eq (extCalls : Bool) : ∀ (ops : List ProofLib.V4.Op) (st : List GVal × GSlots),
    gStepOpsFast extCalls ops st = gStepOps extCalls ops st
  | [], _ => rfl
  | op :: rest, st => by
      dsimp only [gStepOpsFast, gStepOps]
      cases gStepOp extCalls op st with
      | none => rfl
      | some p =>
          cases op <;> simp only [strictGHead_eq, MlKemV5SymEngine.strictExtList_eq] <;>
            exact gStepOpsFast_eq extCalls rest p

private def gStepTerm (doneFlags : Option (Nat → Bool)) (tm : ProofLib.V4.Term) (senv : List GVal) :
    Option (BlockId × List GVal) :=
  match tm with
  | .br tgt argVars => some (tgt, argVars.map fun v => senv.getD v .any)
  | .condBr condVar tBlk tArgs fBlk fArgs =>
      match senv.getD condVar .any with
      | .val (.bool true) => some (tBlk, tArgs.map fun v => senv.getD v .any)
      | .val (.bool false) => some (fBlk, fArgs.map fun v => senv.getD v .any)
      | .cntGe256 j => match doneFlags with
        | some df => if j < 4 then some (if df j then (tBlk, tArgs.map fun v => senv.getD v .any) else (fBlk, fArgs.map fun v => senv.getD v .any)) else none
        | none => none
      | .cntLt256 j => match doneFlags with
        | some df => if j < 4 then some (if !(df j) then (tBlk, tArgs.map fun v => senv.getD v .any) else (fBlk, fArgs.map fun v => senv.getD v .any)) else none
        | none => none
      | _ => none
  | _ => none

private def gRunExt (extCalls : Bool) (doneFlags : Option (Nat → Bool)) :
    Nat → BlockId → BlockId → List GVal → GSlots → Option (BlockId × List GVal × GSlots)
  | 0, stopBlk, bid, sargs, slots => if bid == stopBlk then some (bid, sargs, slots) else none
  | fuel + 1, stopBlk, bid, sargs, slots =>
      if bid == stopBlk then some (bid, sargs, slots)
      else match mlkemV5KyberDec_l1.blocks[bid]? with
        | none => none
        | some blk => if sargs.length == blk.params.length then
            match gStepOps extCalls blk.ops (sargs.reverse, slots) with
            | none => none
            | some (senv', slots') => match gStepTerm doneFlags blk.term senv' with
                | none => none | some (nextBid, nextArgs) => gRunExt extCalls doneFlags fuel stopBlk nextBid nextArgs slots'
          else none

private def gRunExtFast (extCalls : Bool) (doneFlags : Option (Nat → Bool)) :
    Nat → BlockId → BlockId → List GVal → GSlots → Option (BlockId × List GVal × GSlots)
  | 0, stopBlk, bid, sargs, slots => if bid == stopBlk then some (bid, sargs, slots) else none
  | fuel + 1, stopBlk, bid, sargs, slots =>
      if bid == stopBlk then some (bid, sargs, slots)
      else match mlkemV5KyberDec_l1.blocks[bid]? with
        | none => none
        | some blk => if sargs.length == blk.params.length then
            match gStepOpsFast extCalls blk.ops (sargs.reverse, slots) with
            | none => none
            | some (senv', slots') => match gStepTerm doneFlags blk.term senv' with
                | none => none | some (nextBid, nextArgs) =>
                    strictGValList nextArgs fun nextArgs' => gRunExtFast extCalls doneFlags fuel stopBlk nextBid nextArgs' slots'
          else none

private theorem gRunExtFast_eq (extCalls : Bool) (doneFlags : Option (Nat → Bool)) :
    ∀ fuel stopBlk bid sargs slots,
      gRunExtFast extCalls doneFlags fuel stopBlk bid sargs slots = gRunExt extCalls doneFlags fuel stopBlk bid sargs slots
  | 0, _, _, _, _ => rfl
  | fuel + 1, stopBlk, bid, sargs, slots => by
      dsimp only [gRunExtFast, gRunExt]
      split_ifs; · rfl
      cases mlkemV5KyberDec_l1.blocks[bid]? with | none => rfl | some blk =>
      dsimp only
      split_ifs; swap; · rfl
      rw [gStepOpsFast_eq]
      cases gStepOps extCalls blk.ops (sargs.reverse, slots) with | none => rfl | some p =>
      dsimp only
      cases gStepTerm doneFlags blk.term p.1 with | none => rfl | some nxt =>
      dsimp only; rw [strictGValList_eq]; exact gRunExtFast_eq extCalls doneFlags fuel stopBlk nxt.1 nxt.2 p.2

private abbrev gRun (doneFlags : Option (Nat → Bool)) := gRunExt false doneFlags

private def gRunExtN (extCalls : Bool) (doneFlags : Option (Nat → Bool)) :
    Nat → BlockId → List GVal → GSlots → Option (BlockId × List GVal × GSlots)
  | 0, bid, sargs, slots => some (bid, sargs, slots)
  | n + 1, bid, sargs, slots =>
      match mlkemV5KyberDec_l1.blocks[bid]? with
      | none => none
      | some blk => if sargs.length == blk.params.length then
          match gStepOps extCalls blk.ops (sargs.reverse, slots) with
          | none => none
          | some (senv', slots') => match gStepTerm doneFlags blk.term senv' with
              | none => none | some (nextBid, nextArgs) => gRunExtN extCalls doneFlags n nextBid nextArgs slots'
        else none

private def gRunExtNFast (extCalls : Bool) (doneFlags : Option (Nat → Bool)) :
    Nat → BlockId → List GVal → GSlots → Option (BlockId × List GVal × GSlots)
  | 0, bid, sargs, slots => some (bid, sargs, slots)
  | n + 1, bid, sargs, slots =>
      match mlkemV5KyberDec_l1.blocks[bid]? with
      | none => none
      | some blk => if sargs.length == blk.params.length then
          match gStepOpsFast extCalls blk.ops (sargs.reverse, slots) with
          | none => none
          | some (senv', slots') => match gStepTerm doneFlags blk.term senv' with
              | none => none | some (nextBid, nextArgs) =>
                  strictGValList nextArgs fun nextArgs' => gRunExtNFast extCalls doneFlags n nextBid nextArgs' slots'
        else none

private theorem gRunExtNFast_eq (extCalls : Bool) (doneFlags : Option (Nat → Bool)) :
    ∀ n bid sargs slots,
      gRunExtNFast extCalls doneFlags n bid sargs slots = gRunExtN extCalls doneFlags n bid sargs slots
  | 0, _, _, _ => rfl
  | n + 1, bid, sargs, slots => by
      dsimp only [gRunExtNFast, gRunExtN]
      cases mlkemV5KyberDec_l1.blocks[bid]? with | none => rfl | some blk =>
      dsimp only; split_ifs; swap; · rfl
      rw [gStepOpsFast_eq]
      cases gStepOps extCalls blk.ops (sargs.reverse, slots) with | none => rfl | some p =>
      dsimp only
      cases gStepTerm doneFlags blk.term p.1 with | none => rfl | some nxt =>
      dsimp only; rw [strictGValList_eq]; exact gRunExtNFast_eq extCalls doneFlags n nxt.1 nxt.2 p.2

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
    refine Entails.trans (Entails.of_eq (by sep_ac_rfl :
      ((Kyber1024LoadedCtx ctx.pl ∗ R ∗ F) ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 dOff) .full (keccakSlicePairBytes (pAddr + BitVec.ofNat 64 pOff) ((pBs.drop pOff).take msgLen.toNat).length (pAddr + BitVec.ofNat 64 pOff) ((pBs.drop pOff).take msgLen.toNat).length) ∗
        ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen.toNat) ∗
        (∃ₛ o0', ⌜o0'.length = outLen⌝ ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 o0) .full o0') ∗
        (∃ₛ o1', ⌜o1'.length = outLen⌝ ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 o1) .full o1')) =
      ((∃ₛ o0', ⌜o0'.length = outLen⌝ ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 o0) .full o0') ∗
        ((∃ₛ o1', ⌜o1'.length = outLen⌝ ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 o1) .full o1') ∗
          (ptsTo (ctx.ab0 + BitVec.ofNat 64 dOff) .full (keccakSlicePairBytes (pAddr + BitVec.ofNat 64 pOff) ((pBs.drop pOff).take msgLen.toNat).length (pAddr + BitVec.ofNat 64 pOff) ((pBs.drop pOff).take msgLen.toNat).length) ∗
           ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen.toNat) ∗ R ∗ Kyber1024LoadedCtx ctx.pl ∗ F))))) ?_
    refine sepExists_elim_l fun new0 => Entails.trans (Entails.of_eq (sepConj_assoc ..)) (pure_sep_elim_l fun hn0 => ?_)
    refine Entails.trans (Entails.of_eq (by sep_ac_rfl : _ = ((∃ₛ o1', ⌜o1'.length = outLen⌝ ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 o1) .full o1') ∗ (ptsTo (ctx.ab0 + BitVec.ofNat 64 o0) .full new0 ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 dOff) .full (keccakSlicePairBytes (pAddr + BitVec.ofNat 64 pOff) ((pBs.drop pOff).take msgLen.toNat).length (pAddr + BitVec.ofNat 64 pOff) ((pBs.drop pOff).take msgLen.toNat).length) ∗ ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen.toNat) ∗ R ∗ Kyber1024LoadedCtx ctx.pl ∗ F)))) ?_
    refine sepExists_elim_l fun new1 => Entails.trans (Entails.of_eq (sepConj_assoc ..)) (pure_sep_elim_l fun hn1 => ?_)
    rw [← hDescEq]
    have hL1 : (ProofLib.Core.V5.updateBytes stack o0 new0).length = 34800 := by rw [updateBytes_length (by omega), hLen]
    have hL2 : (ProofLib.Core.V5.updateBytes (ProofLib.Core.V5.updateBytes stack o0 new0) o1 new1).length = 34800 := by rw [updateBytes_length (by omega), hL1]
    have hSl2 : GSlotsMatches ctx (ProofLib.Core.V5.updateBytes (ProofLib.Core.V5.updateBytes stack o0 new0) o1 new1)
        (gSlotsInvalidate (gSlotsInvalidate slots o0 outLen) o1 outLen) := by
      simpa [hn1] using gSlotsInvalidate_updateBytes_sound (off := o1) (val := new1) hL1 (by omega)
        (by simpa [hn0] using gSlotsInvalidate_updateBytes_sound (off := o0) (val := new0) hLen (by omega) hSl)
    have hRej' := hRej new0 new1 hn0 hn1
    exact Entails.trans (by
      calc _ = (Kyber1024LoadedCtx ctx.pl ∗ (ptsTo (ctx.ab0 + BitVec.ofNat 64 dOff) .full ((stack.drop dOff).take 32) ∗
            ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen.toNat) ∗
            ptsTo (ctx.ab0 + BitVec.ofNat 64 o0) .full new0 ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 o1) .full new1 ∗ R) ∗ F) := by sep_ac_rfl
        _ ⊢ _ := by rcases hP with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (simp only [pAddr, dqP, pBs] at hRej' ⊢; rw [hRej']; sep_cancel)) (hCont (.int .w64 rv) _ hL2 hSl2)
  have hSpF : (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs ∗ F) =
      (Kyber1024LoadedCtx ctx.pl ∗ (ptsTo (ctx.ab0 + BitVec.ofNat 64 dOff) .full ((stack.drop dOff).take 32) ∗
       ptsTo (pAddr + BitVec.ofNat 64 pOff) dqP ((pBs.drop pOff).take msgLen.toNat) ∗
       ptsTo (ctx.ab0 + BitVec.ofNat 64 o0) .full ((stack.drop o0).take outLen) ∗
       ptsTo (ctx.ab0 + BitVec.ofNat 64 o1) .full ((stack.drop o1).take outLen) ∗ R) ∗ F) := by
    calc _ = (Kyber1024LoadedCtx ctx.pl ∗ (ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ptsTo ctx.ctPtr dqCt ctBs) ∗ F) := by sep_ac_rfl
      _ = _ := by dsimp only [pAddr, dqP, pBs]; rw [hSp]; rcases hP with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have hOld0 : ((stack.drop o0).take outLen).length = outLen := by simp; omega
  have hOld1 : ((stack.drop o1).take outLen).length = outLen := by simp; omega
  cases is136 with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hArgs hMsg ⊢; rcases hMsg with ⟨hMLt, rfl⟩
      have hM72 : ((pBs.drop pOff).take msgLen.toNat).length < 72 := by omega
      refine wpOps_cons_call_arm64 (F := Kyber1024LoadedCtx ctx.pl ∗ R ∗ F) (msKeccak72V4Spec 1 .full dqP (pAddr + BitVec.ofNat 64 pOff)
          ((pBs.drop pOff).take msgLen.toNat) ((stack.drop o0).take 64) ((stack.drop o1).take 64))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, .full, dqP, _, _, _, _, rfl⟩)))))
        (by rw [hArgs]; dsimp only [msKeccak72V4Spec]; rw [hSpF, hDescEq]; exact Entails.trans (pure_sepConj_intro_left (And.intro hM72 (And.intro hPBnd (And.intro hOld0 hOld1))) (Entails.refl _)) (by sep_cancel))
        (fun rets => by
          rw [hArgs]; dsimp only [msKeccak72V4Spec]
          rcases rets with _ | ⟨r0, _ | _⟩
          · exact sep_false_r
          · cases r0 with | int wr rv => (cases wr <;> first | exact sep_false_r | (simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]; exact hPost rv)) | _ => exact sep_false_r
          · cases r0 with | int wr _ => (cases wr <;> exact sep_false_r) | _ => exact sep_false_r)
  | true =>
      simp only [↓reduceIte] at hArgs hMsg ⊢; rcases hMsg with ⟨hMLt, hOL⟩
      have hM32 : ((pBs.drop pOff).take msgLen.toNat).length < 2 ^ 32 := by omega
      refine wpOps_cons_call_arm64 (F := Kyber1024LoadedCtx ctx.pl ∗ R ∗ F) (msKeccak136V4Spec 3 outLen .full dqP (pAddr + BitVec.ofNat 64 pOff)
          ((pBs.drop pOff).take msgLen.toNat) ((stack.drop o0).take outLen) ((stack.drop o1).take outLen))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, outLen, .full, dqP, _, _, _, _, rfl⟩)))))
        (by rw [hArgs]; dsimp only [msKeccak136V4Spec]; rw [hSpF, hDescEq]; exact Entails.trans (pure_sepConj_intro_left (And.intro hOL (And.intro (Eq.refl (BitVec.ofNat 64 outLen)) (And.intro (Eq.refl (BitVec.ofNat 64 outLen)) (And.intro hM32 (And.intro hPBnd (And.intro hOld0 hOld1)))))) (Entails.refl _)) (by sep_cancel))
        (fun rets => by
          rw [hArgs]; dsimp only [msKeccak136V4Spec]
          rcases rets with _ | ⟨r0, _ | _⟩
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
      simp only [gStepOp, Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
      exact ProofLib.Arm64.V4.wpOps_cons_pure_erased (hCont _ stack hLen
        (.cons (evalGPure_sound hAb0 hAlign hCnts pop _ _ (gEnvGetList_matches hEnv argVars)) hEnv) hSl)
  | undef ty =>
      simp only [gStepOp] at hOp; cases extCalls with | false => simp at hOp | true =>
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
      dsimp only [wpOps, wpOp]
      exact sepForall_intro fun v => sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sep_elim_l fun _ => hCont (v :: env) stack hLen (.cons trivial hEnv) hSl))
  | isaRaw id argVars =>
      simp only [gStepOp] at hOp; cases extCalls with
      | true =>
          simp only [↓reduceIte] at hOp; split at hOp; swap; · cases hOp
          rename_i hMem
          simp only [Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
          have ⟨eff, timing, ty, hTab⟩ := gRawIds_table_ok id (gIsRawId_mem id hMem)
          refine ProofLib.Arm64.V4.wpOps_cons_isaRaw_erased hTab fun outs _ hTys => ?_
          rcases outs with _ | ⟨v0, _ | _⟩ <;> simp at hTys
          exact hCont _ stack hLen (.cons trivial hEnv) hSl
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hOp
          cases hRaw : evalGIsaRaw id (argVars.map fun v => senv.getD v .any) with
          | none => rw [hRaw] at hOp; cases hOp
          | some outs =>
              rw [hRaw] at hOp; simp only [Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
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
        refine Entails.trans (Entails.of_eq (by rw [hSplit, hSp]; sep_ac_rfl :
            (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F) =
              (ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take w.bytes) ∗ (ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + w.bytes)) dq (bs.drop (off + w.bytes)) ∗ R))))
          (ProofLib.Arm64.V4.wpOps_cons_load_erased hAddr (by simp; omega)
            (Entails.trans (Entails.of_eq (by dsimp only [ctRes] at hSplit ⊢; rw [hSplit, hSp]; sep_ac_rfl)) (hCont _ stack hLen (.cons hValM hEnv) hSl)))
      cases hA : senv.getD addrVar .any <;> simp only [gStepOp, hA] at hOp <;> try cases hOp
      · rename_i b off; have hAM := gEnvGet_matches hEnv addrVar; rw [hA] at hAM
        have hAddr : (ProofLib.V4.envGet env addrVar).as64 = gBases ctx b + BitVec.ofNat 64 off := by dsimp only [GVal.Matches] at hAM; rw [hAM]
        cases b with
        | zero =>
            simp only at hOp; split at hOp; swap; · cases hOp
            rename_i hFit; rw [Nat.ble_eq] at hFit; simp only [Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
            exact hLoadBuf ctx.ab0 .full stack off _ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F) hAddr (by omega) (by omega) (by sep_ac_rfl) rfl rfl
              (by cases extCalls <;> [exact gSlotsLookup_sound hSl; exact gSlotsLookupExact_sound hSl])
        | succ b' =>
          cases b' with
          | zero =>
              simp only at hOp; split at hOp; swap; · cases hOp
              rename_i hFit; rw [Nat.ble_eq] at hFit; simp only [Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
              refine hLoadBuf ctx.skPtr dqSk skBs off _ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ctRes ∗ F) hAddr (by omega) (by omega) (by sep_ac_rfl) rfl rfl ?_
              cases extCalls with | true => trivial | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              split
              · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩
                dsimp only [GVal.Matches, Val.decodeLE, MemW.bytes]; simp only [Bool.false_eq_true, ↓reduceIte, List.drop_zero]
                rw [hRhoEq rfl, List.take_take, Nat.min_eq_left (by decide)]
              · split
                · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩
                  dsimp only [GVal.Matches, Val.decodeLE, MemW.bytes]; simp only [↓reduceIte]
                  rw [hRhoEq rfl, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by decide)]
                · trivial
          | succ b'' =>
            cases b'' with
            | zero =>
                simp only at hOp; split at hOp; swap; · cases hOp
                rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq] at hCond; rcases hCond with ⟨hExt, hFit⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
                have hCtL := hCtLen hExt; subst hExt
                exact hLoadBuf ctx.ctPtr dqCt ctBs off .any (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ F) hAddr (by omega) (by omega) (by dsimp only [ctRes]; simp only [↓reduceIte]; sep_ac_rfl) rfl rfl trivial
            | succ _ => cases hOp
      · rename_i s off; have hAM := gEnvGet_matches hEnv addrVar; rw [hA] at hAM
        have hAddr : (ProofLib.V4.envGet env addrVar).as64 = kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 off := by dsimp only [GVal.Matches] at hAM; rw [hAM]
        have hStepRo : ∀ (bs : List (BitVec 8)) (gv : GVal),
            kyberDecRoExactBytes s = some bs → off + w.bytes ≤ bs.length → senv' = gv :: senv → slots' = slots →
            gv.Matches ctx (Val.decodeLE w ((bs.drop off).take w.bytes)) →
            (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F) ⊢
              wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) (.load w addrVar :: rest) env k := by
          intro bs gv hBs hFit hSe hSlEq hValM; subst hSe; subst hSlEq
          have hDup : Kyber1024LoadedCtx ctx.pl ⊢ (ptsTo (kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 off) .discarded ((bs.drop off).take w.bytes) ∗ Kyber1024LoadedCtx ctx.pl) := by
            conv_lhs => rw [pers_dup (Kyber1024LoadedCtx ctx.pl)]
            exact sepConj_mono (kyberDecRoExact_ptsTo_slice ctx.pl s bs off w.bytes hBs hFit).2 (Entails.refl _)
          refine Entails.trans (sepConj_mono hDup (Entails.refl _))
            (Entails.trans (Entails.of_eq (by sep_ac_rfl :
              ((ptsTo (kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 off) .discarded ((bs.drop off).take w.bytes) ∗ Kyber1024LoadedCtx ctx.pl) ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F) =
              (ptsTo (kyberDecDivSymAddr ctx.pl s + BitVec.ofNat 64 off) .discarded ((bs.drop off).take w.bytes) ∗ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F))))
              (ProofLib.Arm64.V4.wpOps_cons_load_erased hAddr (by simp; omega)
                (Entails.trans (sepConj_mono (Entails.refl _) (sep_drop_all _)) (by rw [sepConj_emp]; dsimp only [ctRes]; exact hCont _ stack hLen (.cons hValM hEnv) hSl))))
        cases extCalls with
        | true =>
            simp only [↓reduceIte] at hOp
            by_cases hs6 : Nat.beq s 6 = true
            · simp only [hs6, ↓reduceIte] at hOp; split at hOp; swap; · cases hOp
              rename_i hFit; rw [Nat.ble_eq] at hFit; simp only [Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
              have hsEq : s = 6 := Nat.beq_eq.mp hs6; subst hsEq; have ⟨bs6, hRo6, hZLen⟩ := kyberDecRoLen_eq 6 rfl; simp only [kyberDecRoExactBytes, Option.some.injEq] at hRo6; subst hRo6
              exact hStepRo Ntt1024Rodata.zetaAtom.bytes _ rfl (by omega) rfl rfl rfl
            · simp only [hs6, Bool.false_eq_true, ↓reduceIte] at hOp
              cases hRL : kyberDecRoLen s with | none => simp [hRL] at hOp | some n =>
              simp only [hRL] at hOp; split at hOp; swap; · cases hOp
              rename_i hFit; rw [Nat.ble_eq] at hFit; simp only [Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
              have ⟨bs, hRo, hBLen⟩ := kyberDecRoLen_eq s hRL; exact hStepRo bs .any hRo (by omega) rfl rfl trivial
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hOp
            cases hRo : kyberDecRoExactBytes s with | none => simp [hRo] at hOp | some bs =>
            simp only [hRo] at hOp; split at hOp; swap; · cases hOp
            rename_i hFit; rw [Nat.ble_eq] at hFit; simp only [Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
            exact hStepRo bs _ hRo hFit rfl rfl rfl
  | store w addrVar valVar =>
      cases hA : senv.getD addrVar .any <;> simp only [gStepOp, hA] at hOp <;> try cases hOp
      rename_i b off; cases b with | succ _ => cases hOp | zero =>
      simp only at hOp; split at hOp; swap; · cases hOp
      rename_i hFit; rw [Nat.ble_eq] at hFit; simp only [Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
      have hAM := gEnvGet_matches hEnv addrVar; rw [hA] at hAM
      have hAddr : (ProofLib.V4.envGet env addrVar).as64 = ctx.ab0 + BitVec.ofNat 64 off := by dsimp only [GVal.Matches, gBases] at hAM; rw [hAM]; rfl
      have hSp := ptsTo_split_slice (base := ctx.ab0) (dq := .full) (bs := stack) (off := off) (len := w.bytes) (by omega) (by omega)
      refine Entails.trans (Entails.of_eq (by rw [hSp]; sep_ac_rfl :
          (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F) =
            (ptsTo (ctx.ab0 + BitVec.ofNat 64 off) .full ((stack.drop off).take w.bytes) ∗
              (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full (stack.take off) ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 (off + w.bytes)) .full (stack.drop (off + w.bytes)) ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F))))
        (ProofLib.Arm64.V4.wpOps_cons_store_full_erased hAddr (by simp; omega) ?_)
      set enc := Val.encodeLE w (ProofLib.V4.envGet env valVar)
      have hEncLen : enc.length = w.bytes := Val.encodeLE_length w _
      have hM := ptsTo_merge_slice (base := ctx.ab0) (dq := .full) (bs := stack) (patch := enc) (off := off) (len := w.bytes) (by omega) (by omega) hEncLen
      have hSl1 : GSlotsMatches ctx (ProofLib.Core.V5.updateBytes stack off enc)
          (gSlotsWrite slots off w (if (extCalls && w != .w64) || !gValTyOk w (senv.getD valVar .any) then .any else senv.getD valVar .any)) := by
        by_cases hDrop : ((extCalls && w != .w64) || !gValTyOk w (senv.getD valVar .any)) = true
        · simp only [hDrop, ↓reduceIte, gSlotsWrite]; simpa [gSlotsInvalidate, hEncLen] using gSlotsInvalidate_updateBytes_sound (off := off) (val := enc) hLen (by omega) hSl
        · simp only [hDrop, Bool.false_eq_true, ↓reduceIte]
          exact gSlotsWrite_sound hLen hFit hSl (gEnvGet_matches hEnv valVar) (gValTyOk_sound (gEnvGet_matches hEnv valVar) (by cases hG : gValTyOk w (senv.getD valVar .any) <;> simp_all))
      exact Entails.trans (Entails.of_eq (by dsimp only [ctRes]; rw [← hM]; sep_ac_rfl))
        (hCont env _ (by rw [updateBytes_length (by omega), hLen]) hEnv hSl1)
  | call sym cc argVars =>
      simp only [gStepOp] at hOp
      by_cases hC0 : (Nat.beq sym 0 && Nat.beq cc 1) = true
      · simp only [hC0, ↓reduceIte] at hOp; simp only [Bool.and_eq_true, Nat.beq_eq] at hC0; rcases hC0 with ⟨rfl, rfl⟩
        rcases argVars with _ | ⟨dstVar, _ | ⟨cVar, _ | ⟨lenVar, _ | _⟩⟩⟩ <;> try cases hOp
        dsimp only at hOp; split at hOp; swap; · cases hOp
        rename_i off cBv lenBv hD hC hL; split at hOp; swap; · cases hOp
        rename_i hFit; rw [Nat.ble_eq] at hFit; simp only [Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
        have hDM := gEnvGet_matches hEnv dstVar; rw [hD] at hDM; have hCM := gEnvGet_matches hEnv cVar; rw [hC] at hCM
        have hLM := gEnvGet_matches hEnv lenVar; rw [hL] at hLM; dsimp only [GVal.Matches, gBases] at hDM hCM hLM
        have hArgs : ProofLib.V4.envGetList env [dstVar, cVar, lenVar] = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 off), .int .w64 cBv, .int .w64 (BitVec.ofNat 64 lenBv.toNat)] := by
          simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hDM, hCM, hLM, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        refine Entails.trans (by sep_cancel : _ ⊢ (ptsTo ctx.ab0 .full stack ∗ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F)))
          (wpOps_call_memset_stack hArgs (Or.inl ⟨rfl, rfl, Or.inr ⟨_, rfl⟩⟩) (by omega) (by omega) (by omega)
            (Entails.trans (by sep_cancel) (hCont _ _ (by rw [updateBytes_length (by simp; omega), hLen]) (.cons rfl hEnv)
              (by simpa using gSlotsInvalidate_updateBytes_sound (off := off) (val := List.replicate lenBv.toNat (cBv.truncate 8)) hLen (by simp; omega) hSl))))
      · simp only [hC0, Bool.false_eq_true, ↓reduceIte] at hOp
        by_cases hC2 : (Nat.beq sym 2 && Nat.beq cc 1) = true
        · simp only [hC2, ↓reduceIte] at hOp; simp only [Bool.and_eq_true, Nat.beq_eq] at hC2; rcases hC2 with ⟨rfl, rfl⟩
          rcases argVars with _ | ⟨dstVar, _ | ⟨srcVar, _ | ⟨lenVar, _ | _⟩⟩⟩ <;> try cases hOp
          dsimp only at hOp; split at hOp; swap; · cases hOp
          rename_i dOff sBase sOff lenBv hD hS hL; split at hOp; swap; · cases hOp
          rename_i hCond; simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hCond; rcases hCond with ⟨hExtOr0, hRW⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
          have hDM := gEnvGet_matches hEnv dstVar; rw [hD] at hDM; have hSM := gEnvGet_matches hEnv srcVar; rw [hS] at hSM
          have hLM := gEnvGet_matches hEnv lenVar; rw [hL] at hLM; dsimp only [GVal.Matches, gBases] at hDM hSM hLM
          have hMemcpyBuf : ∀ (srcPtr : BitVec 64) (dqS : Dfrac) (buf : List (BitVec 8)) (R : SepProp),
              sOff + lenBv.toNat ≤ buf.length → dOff + lenBv.toNat ≤ 34800 → srcPtr.toNat + buf.length ≤ 2 ^ 64 →
              ProofLib.V4.envGetList env [dstVar, srcVar, lenVar] = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 dOff), .int .w64 (srcPtr + BitVec.ofNat 64 sOff), .int .w64 (BitVec.ofNat 64 lenBv.toNat)] →
              (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F) =
                (ptsTo ctx.ab0 .full stack ∗ ptsTo srcPtr dqS buf ∗ R) →
              (∀ s', (ptsTo ctx.ab0 .full s' ∗ ptsTo srcPtr dqS buf ∗ R) =
                (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full s' ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F)) →
              (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F) ⊢
                wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) (.call 2 1 [dstVar, srcVar, lenVar] :: rest) env k := by
            intro srcPtr dqS buf R hS1 hD0 hSrcB hArgs hSplit hRej
            have hSp0 := ptsTo_split_slice (base := ctx.ab0) (dq := .full) (bs := stack) (off := dOff) (len := lenBv.toNat) (by omega) (by omega)
            have ⟨R1, hSp1⟩ := ptsTo_borrow_one (base := srcPtr) (dq := dqS) (bs := buf) (o := sOff) (l := lenBv.toNat) hS1 (by omega)
            set srcBs := (buf.drop sOff).take lenBv.toNat; have hSrcL : srcBs.length = lenBv.toNat := by simp [srcBs]; omega
            refine wpOps_cons_call_arm64 (F := ptsTo ctx.ab0 .full (stack.take dOff) ∗ ptsTo (ctx.ab0 + BitVec.ofNat 64 (dOff + lenBv.toNat)) .full (stack.drop (dOff + lenBv.toNat)) ∗ R1 ∗ R)
              (memcpyFullV4Spec 1 dqS ((stack.drop dOff).take lenBv.toNat) srcBs) (Or.inr (Or.inl ⟨rfl, rfl, dqS, _, _, rfl⟩)) ?_ ?_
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
              have hSl1 : GSlotsMatches ctx (ProofLib.Core.V5.updateBytes stack dOff srcBs) (gSlotsInvalidate slots dOff lenBv.toNat) := by
                simpa [hSrcL] using gSlotsInvalidate_updateBytes_sound (off := dOff) (val := srcBs) hLen (by omega) hSl
              exact Entails.trans (Entails.of_eq (by rw [← hRej, ← hM0, hSp1]; sep_ac_rfl))
                (hCont _ _ (by rw [updateBytes_length (by omega), hLen]) (.cons rfl hEnv) hSl1)
          match sBase, hRW with
          | 0, hRW =>
              simp only [gCanReadWrite, Bool.and_eq_true, Nat.ble_eq, disjointRange_iff] at hRW; rcases hRW with ⟨⟨hS0, hD0⟩, hDisj⟩
              have hArgs : ProofLib.V4.envGetList env [dstVar, srcVar, lenVar] = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 dOff), .int .w64 (ctx.ab0 + BitVec.ofNat 64 sOff), .int .w64 (BitVec.ofNat 64 lenBv.toNat)] := by
                simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hDM, hSM, hLM, BitVec.ofNat_toNat, BitVec.setWidth_eq]
              refine Entails.trans (by sep_cancel : _ ⊢ (ptsTo ctx.ab0 .full stack ∗ (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ ctRes ∗ F)))
                (wpOps_call_memcpy_stack hArgs (Or.inr (Or.inl ⟨rfl, rfl, .full, _, _, rfl⟩)) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (Entails.trans (by sep_cancel) (hCont _ _ (by rw [updateBytes_length (by simp; omega), hLen]) (.cons rfl hEnv)
                    (by simpa [List.length_take, List.length_drop, hLen, Nat.min_eq_left (by omega : lenBv.toNat ≤ 34800 - sOff)] using
                      gSlotsInvalidate_updateBytes_sound (off := dOff) (val := (stack.drop sOff).take lenBv.toNat) hLen (by simp; omega) hSl))))
          | 1, hRW =>
              simp only [gCanReadWrite, Bool.and_eq_true, Nat.ble_eq] at hRW
              exact hMemcpyBuf ctx.skPtr dqSk skBs (Kyber1024LoadedCtx ctx.pl ∗ ctRes ∗ F) (by omega) hRW.2 (by omega)
                (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hDM, hSM, hLM, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by sep_ac_rfl) (fun _ => by sep_ac_rfl)
          | 2, hRW =>
              have hExt : extCalls = true := by rcases hExtOr0 with h | h; exact h; cases h
              simp only [gCanReadWrite, Bool.and_eq_true, Nat.ble_eq] at hRW
              have hCtL := hCtLen hExt; have hCtB := hCtBound hExt; subst hExt
              exact hMemcpyBuf ctx.ctPtr dqCt ctBs (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.skPtr dqSk skBs ∗ F) (by omega) hRW.2 (by omega)
                (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hDM, hSM, hLM, BitVec.ofNat_toNat, BitVec.setWidth_eq])
                (by dsimp only [ctRes]; simp only [↓reduceIte]; sep_ac_rfl) (fun _ => by dsimp only [ctRes]; simp only [↓reduceIte]; sep_ac_rfl)
        · simp only [hC2, Bool.false_eq_true, ↓reduceIte] at hOp; cases extCalls with | false => simp at hOp | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOp
          by_cases hC5 : (Nat.beq sym 5 && Nat.beq cc 2) = true
          · simp only [hC5, ↓reduceIte] at hOp; simp only [Bool.and_eq_true, Nat.beq_eq] at hC5; rcases hC5 with ⟨rfl, rfl⟩
            rcases argVars with _ | ⟨inVar, _ | ⟨lenVar, _ | ⟨outVar, _ | _⟩⟩⟩ <;> try cases hOp
            dsimp only at hOp; split at hOp; swap; · cases hOp
            rename_i iBase iOff inLen oOff hI hL hO
            split at hOp; swap; · cases hOp
            rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq] at hCond
            simp only [Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
            exact gStepCallDeser_sound hAbBound hSkLen (hCtLen rfl) 5 22 (Or.inl ⟨rfl, rfl⟩) hI hL hO hCond.1 hCond.2 hLen hEnv hSl (fun s' hl hs => hCont env s' hl hEnv hs)
          · simp only [hC5, Bool.false_eq_true, ↓reduceIte] at hOp
            by_cases hC7 : (Nat.beq sym 7 && Nat.beq cc 2) = true
            · simp only [hC7, ↓reduceIte] at hOp; simp only [Bool.and_eq_true, Nat.beq_eq] at hC7; rcases hC7 with ⟨rfl, rfl⟩
              rcases argVars with _ | ⟨inVar, _ | ⟨lenVar, _ | ⟨outVar, _ | _⟩⟩⟩ <;> try cases hOp
              dsimp only at hOp; split at hOp; swap; · cases hOp
              rename_i iBase iOff inLen oOff hI hL hO
              split at hOp; swap; · cases hOp
              rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq] at hCond
              simp only [Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
              exact gStepCallDeser_sound hAbBound hSkLen (hCtLen rfl) 7 10 (Or.inr ⟨rfl, rfl⟩) hI hL hO hCond.1 hCond.2 hLen hEnv hSl (fun s' hl hs => hCont env s' hl hEnv hs)
            · simp only [hC7, Bool.false_eq_true, ↓reduceIte] at hOp
              by_cases hC15 : (Nat.beq sym 15 && Nat.beq cc 1) = true
              · simp only [hC15, ↓reduceIte] at hOp; simp only [Bool.and_eq_true, Nat.beq_eq] at hC15; rcases hC15 with ⟨rfl, rfl⟩
                rcases argVars with _ | ⟨descVar, _ | ⟨out0Var, _ | ⟨out1Var, _ | _⟩⟩⟩ <;> try cases hOp
                dsimp only at hOp; split at hOp; swap; · cases hOp
                rename_i dOff o0 o1 hD hO0 hO1
                split at hOp; swap; · cases hOp
                rename_i pBase pOff msgLen pBase2 pOff2 msgLen2 hL0 hL1 hL2 hL3
                split at hOp; swap; · cases hOp
                rename_i hCond; simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, Nat.blt_eq] at hCond
                rcases hCond with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hMLt⟩, hK⟩; simp only [Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
                have hArgs : ProofLib.V4.envGetList env [descVar, out0Var, out1Var] = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 dOff), .int .w64 (ctx.ab0 + BitVec.ofNat 64 o0), .int .w64 (ctx.ab0 + BitVec.ofNat 64 o1)] := by
                  have h1 := gEnvGet_matches hEnv descVar; rw [hD] at h1; have h2 := gEnvGet_matches hEnv out0Var; rw [hO0] at h2; have h3 := gEnvGet_matches hEnv out1Var; rw [hO1] at h3
                  dsimp only [GVal.Matches, gBases] at h1 h2 h3; simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h1, h2, h3]
                exact gStepCallKeccak_sound hAbBound hSkBound hSkLen (hCtBound rfl) (hCtLen rfl) false 64 [descVar, out0Var, out1Var] hArgs hL0 hL1 hL2 hL3 ⟨hMLt, rfl⟩ hK hLen hEnv hSl (fun r0 s' hl hs => hCont (r0 :: env) s' hl (.cons trivial hEnv) hs)
              · simp only [hC15, Bool.false_eq_true, ↓reduceIte] at hOp
                by_cases hC16 : (Nat.beq sym 16 && Nat.beq cc 3) = true
                · simp only [hC16, ↓reduceIte] at hOp; simp only [Bool.and_eq_true, Nat.beq_eq] at hC16; rcases hC16 with ⟨rfl, rfl⟩
                  rcases argVars with _ | ⟨descVar, _ | ⟨out0Var, _ | ⟨out0LenVar, _ | ⟨out1Var, _ | ⟨out1LenVar, _ | _⟩⟩⟩⟩⟩ <;> try cases hOp
                  dsimp only at hOp; split at hOp; swap; · cases hOp
                  rename_i dOff o0 ol0 o1 ol1 hD hO0 hOL0 hO1 hOL1
                  split at hOp; swap; · cases hOp
                  rename_i hOlCond; simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, beq_iff_eq] at hOlCond; rcases hOlCond with ⟨rfl, hOL⟩
                  split at hOp; swap; · cases hOp
                  rename_i pBase pOff msgLen pBase2 pOff2 msgLen2 hL0 hL1 hL2 hL3
                  split at hOp; swap; · cases hOp
                  rename_i hCond; simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, Nat.blt_eq] at hCond
                  rcases hCond with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hMLt⟩, hK⟩; simp only [Option.some.injEq, Prod.mk.injEq] at hOp; rcases hOp with ⟨rfl, rfl⟩
                  have hArgs : ProofLib.V4.envGetList env [descVar, out0Var, out0LenVar, out1Var, out1LenVar] = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 dOff), .int .w64 (ctx.ab0 + BitVec.ofNat 64 o0), .int .w64 (BitVec.ofNat 64 ol0.toNat), .int .w64 (ctx.ab0 + BitVec.ofNat 64 o1), .int .w64 (BitVec.ofNat 64 ol0.toNat)] := by
                    have h1 := gEnvGet_matches hEnv descVar; rw [hD] at h1; have h2 := gEnvGet_matches hEnv out0Var; rw [hO0] at h2; have h3 := gEnvGet_matches hEnv out0LenVar; rw [hOL0] at h3; have h4 := gEnvGet_matches hEnv out1Var; rw [hO1] at h4; have h5 := gEnvGet_matches hEnv out1LenVar; rw [hOL1] at h5
                    dsimp only [GVal.Matches, gBases] at h1 h2 h3 h4 h5; simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h1, h2, h3, h4, h5, BitVec.ofNat_toNat, BitVec.setWidth_eq]
                  exact gStepCallKeccak_sound hAbBound hSkBound hSkLen (hCtBound rfl) (hCtLen rfl) true ol0.toNat [descVar, out0Var, out0LenVar, out1Var, out1LenVar] hArgs hL0 hL1 hL2 hL3 ⟨hMLt, hOL⟩ hK hLen hEnv hSl (fun r0 s' hl hs => hCont (r0 :: env) s' hl (.cons trivial hEnv) hs)
                · simp [hC16] at hOp
  | _ => simp [gStepOp] at hOp

private theorem gStepOps_sound {ctx : GCtx} {ab : AllocaId → BitVec 64}
    {dqSk dqCt : Dfrac} {skBs ctBs : List (BitVec 8)} (extCalls : Bool)
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0)
    (hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : ctx.skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (hCtBound : extCalls = true → ctx.ctPtr.toNat + 1568 ≤ 2 ^ 64)
    (hCtLen : extCalls = true → ctBs.length = 1568)
    (hRhoEq : extCalls = false → ctx.rho = (skBs.drop 3072).take 32)
    (hCnts : ∀ j < 4, ctx.cnts j ≤ 272)
    (ops rest : List ProofLib.V4.Op) (k : List Val → SepProp) (F : SepProp) :
    ∀ (senv senv' : List GVal) (slots slots' : GSlots),
      gStepOps extCalls ops (senv, slots) = some (senv', slots') →
      (∀ (env' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
        List.Forall₂ (GVal.Matches ctx) senv' env' → GSlotsMatches ctx stack' slots' →
        (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗
          (if extCalls then ptsTo ctx.ctPtr dqCt ctBs else emp) ∗ F) ⊢
          wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) rest env' k) →
      ∀ (env : List Val) (stack : List (BitVec 8)), stack.length = 34800 →
        List.Forall₂ (GVal.Matches ctx) senv env → GSlotsMatches ctx stack slots →
        (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗
          (if extCalls then ptsTo ctx.ctPtr dqCt ctBs else emp) ∗ F) ⊢
          wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) (ops ++ rest) env k := by
  induction ops with
  | nil => intro _ _ _ _ h hC _ _ hL hE hS; cases h; exact hC _ _ hL hE hS
  | cons op tl ih =>
      intro senv senv' slots slots' hOps hCont env stack hLen hEnv hSl
      dsimp only [gStepOps] at hOps
      cases h1 : gStepOp extCalls op (senv, slots) with
      | none => rw [h1] at hOps; cases hOps
      | some st1 =>
          rcases st1 with ⟨s1, sl1⟩; rw [h1] at hOps
          exact gStepOp_sound extCalls hAb0 hAlign hAbBound hSkBound hSkLen hCtBound hCtLen hRhoEq hCnts
            op (tl ++ rest) k F senv s1 slots sl1 h1
            (fun env1 stack1 hLen1 hEnv1 hSl1 => ih s1 senv' sl1 slots' hOps hCont env1 stack1 hLen1 hEnv1 hSl1)
            env stack hLen hEnv hSl

private theorem gStepTerm_sound {ctx : GCtx} {jump : BlockId → List Val → SepProp}
    {bid : BlockId} {doneFlags : Option (Nat → Bool)}
    (hDone : ∀ df, doneFlags = some df → ∀ j < 4, df j = decide (256 ≤ ctx.cnts j))
    {tm : ProofLib.V4.Term} {senv : List GVal} {env : List Val} {nextBid : BlockId} {nextArgs : List GVal} {P : SepProp}
    (hEnv : List.Forall₂ (GVal.Matches ctx) senv env) (hTm : gStepTerm doneFlags tm senv = some (nextBid, nextArgs))
    (hNext : ∀ args, List.Forall₂ (GVal.Matches ctx) nextArgs args → P ⊢ jump nextBid args) :
    P ⊢ ProofLib.V4.wpTerm arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) bid jump (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) tm env := by
  cases tm with
  | br tgt argVars =>
      simp only [gStepTerm, Option.some.injEq, Prod.mk.injEq] at hTm; rcases hTm with ⟨rfl, rfl⟩
      exact hNext _ (gEnvGetList_matches hEnv argVars)
  | condBr condVar tBlk tArgs fBlk fArgs =>
      simp only [gStepTerm] at hTm; dsimp only [ProofLib.V4.wpTerm]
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
          simp only [hC, hDF] at hTm; split at hTm; swap; · cases hTm
          rename_i hj; have hCM := gEnvGet_matches hEnv condVar; rw [hC] at hCM; dsimp only [GVal.Matches] at hCM
          rw [← hDone df hDF j hj] at hCM; exact hBr (df j) hCM hTm
      | cntLt256 j =>
          cases hDF : doneFlags with | none => simp only [hC, hDF] at hTm; cases hTm | some df =>
          simp only [hC, hDF] at hTm; split at hTm; swap; · cases hTm
          rename_i hj; have hCM := gEnvGet_matches hEnv condVar; rw [hC] at hCM; dsimp only [GVal.Matches] at hCM
          have hLt : decide (ctx.cnts j < 256) = !(df j) := by rw [hDone df hDF j hj, Bool.eq_iff_iff]; simp
          rw [hLt] at hCM; exact hBr (!(df j)) hCM hTm
      | _ => simp only [hC] at hTm; cases hTm
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable | switch _ _ _ => simp [gStepTerm] at hTm

private theorem gRunExt_oneStep_sound {ctx : GCtx} {ab : AllocaId → BitVec 64}
    {dqSk dqCt : Dfrac} {skBs ctBs : List (BitVec 8)} {jump : BlockId → List Val → SepProp}
    (extCalls : Bool) (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0)
    (hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : ctx.skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (hCtBound : extCalls = true → ctx.ctPtr.toNat + 1568 ≤ 2 ^ 64)
    (hCtLen : extCalls = true → ctBs.length = 1568)
    (hRhoEq : extCalls = false → ctx.rho = (skBs.drop 3072).take 32)
    (hCnts : ∀ j < 4, ctx.cnts j ≤ 272)
    (doneFlags : Option (Nat → Bool)) (hDone : ∀ df, doneFlags = some df → ∀ j < 4, df j = decide (256 ≤ ctx.cnts j))
    (bid nextBid : BlockId) (sargs nextArgs : List GVal) (slots slots' : GSlots) (F : SepProp)
    {blk : V4Block} (hBlk : mlkemV5KyberDec_l1.blocks[bid]? = some blk)
    {senv' : List GVal} (hOps : gStepOps extCalls blk.ops (sargs.reverse, slots) = some (senv', slots'))
    (hTm : gStepTerm doneFlags blk.term senv' = some (nextBid, nextArgs))
    (hNext : ∀ (args' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
      List.Forall₂ (GVal.Matches ctx) nextArgs args' → GSlotsMatches ctx stack' slots' →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗
        (if extCalls then ptsTo ctx.ctPtr dqCt ctBs else emp) ∗ F) ⊢ jump nextBid args')
    (args : List Val) (stack : List (BitVec 8)) (hLen : stack.length = 34800)
    (hArgs : List.Forall₂ (GVal.Matches ctx) sargs args) (hSl : GSlotsMatches ctx stack slots) :
    (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗
      (if extCalls then ptsTo ctx.ctPtr dqCt ctBs else emp) ∗ F) ⊢ wpPStep (kyberDecDivEnvCtx ctx.pl) ab jump bid args := by
  dsimp only [wpPStep, ProofLib.V4.wpBlockStep]; rw [hBlk]
  change _ ⊢ emp ∗ wpOps arm64V4Arch .erased (kyberDecDivEnvCtx ctx.pl) {} ab (fun _ _ => False) blk.ops args.reverse _
  rw [emp_sepConj, show blk.ops = blk.ops ++ [] from (List.append_nil _).symm]
  exact gStepOps_sound extCalls hAb0 hAlign hAbBound hSkBound hSkLen hCtBound hCtLen hRhoEq hCnts
    blk.ops [] _ F sargs.reverse senv' slots slots' hOps
    (fun env' stack' hLen' hEnv' hSl' => ProofLib.Arm64.V4.wpOps_nil_erased
      (gStepTerm_sound hDone hEnv' hTm fun a' hm' => hNext a' stack' hLen' hm' hSl'))
    args.reverse stack hLen (List.forall₂_reverse_iff.mpr hArgs) hSl

private theorem gRunExt_sound {ctx : GCtx} {ab : AllocaId → BitVec 64}
    {dqSk dqCt : Dfrac} {skBs ctBs : List (BitVec 8)} {jump : BlockId → List Val → SepProp}
    (extCalls : Bool) (hStepJ : ∀ bid args, wpPStep (kyberDecDivEnvCtx ctx.pl) ab jump bid args ⊢ jump bid args)
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0) (hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : ctx.skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (hCtBound : extCalls = true → ctx.ctPtr.toNat + 1568 ≤ 2 ^ 64) (hCtLen : extCalls = true → ctBs.length = 1568)
    (hRhoEq : extCalls = false → ctx.rho = (skBs.drop 3072).take 32) (hCnts : ∀ j < 4, ctx.cnts j ≤ 272)
    (doneFlags : Option (Nat → Bool)) (hDone : ∀ df, doneFlags = some df → ∀ j < 4, df j = decide (256 ≤ ctx.cnts j))
    (fuel : Nat) (stopBlk bid endBid : BlockId) (sargs endArgs : List GVal) (slots endSlots : GSlots) (F : SepProp)
    (hRun : gRunExt extCalls doneFlags fuel stopBlk bid sargs slots = some (endBid, endArgs, endSlots))
    (hCont : ∀ (args' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
      List.Forall₂ (GVal.Matches ctx) endArgs args' → GSlotsMatches ctx stack' endSlots →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗
        (if extCalls then ptsTo ctx.ctPtr dqCt ctBs else emp) ∗ F) ⊢ jump endBid args') :
    ∀ (args : List Val) (stack : List (BitVec 8)), stack.length = 34800 →
      List.Forall₂ (GVal.Matches ctx) sargs args → GSlotsMatches ctx stack slots →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗
        (if extCalls then ptsTo ctx.ctPtr dqCt ctBs else emp) ∗ F) ⊢ jump bid args := by
  induction fuel generalizing bid sargs slots with
  | zero =>
      intro args stack hLen hArgs hSl; unfold gRunExt at hRun; split at hRun; swap; · cases hRun
      simp only [Option.some.injEq, Prod.mk.injEq] at hRun; rcases hRun with ⟨rfl, rfl, rfl⟩; exact hCont args stack hLen hArgs hSl
  | succ fuel' ih =>
      intro args stack hLen hArgs hSl; unfold gRunExt at hRun
      split at hRun
      · simp only [Option.some.injEq, Prod.mk.injEq] at hRun; rcases hRun with ⟨rfl, rfl, rfl⟩; exact hCont args stack hLen hArgs hSl
      · cases hBlk : mlkemV5KyberDec_l1.blocks[bid]? with | none => simp [hBlk] at hRun | some blk =>
        simp only [hBlk] at hRun; split at hRun; swap; · cases hRun
        cases hOps : gStepOps extCalls blk.ops (sargs.reverse, slots) with | none => simp [hOps] at hRun | some st1 =>
        rcases st1 with ⟨senv', slots'⟩; simp only [hOps] at hRun
        cases hTm : gStepTerm doneFlags blk.term senv' with | none => simp [hTm] at hRun | some nxt =>
        rcases nxt with ⟨nextBid, nextArgs⟩; simp only [hTm] at hRun
        exact Entails.trans (gRunExt_oneStep_sound extCalls hAb0 hAlign hAbBound hSkBound hSkLen hCtBound hCtLen hRhoEq hCnts
          doneFlags hDone bid nextBid sargs nextArgs slots slots' F hBlk hOps hTm (ih nextBid nextArgs slots' hRun) args stack hLen hArgs hSl) (hStepJ bid args)

private theorem gRunExtN_sound {ctx : GCtx} {ab : AllocaId → BitVec 64}
    {dqSk dqCt : Dfrac} {skBs ctBs : List (BitVec 8)} {jump : BlockId → List Val → SepProp}
    (extCalls : Bool) (hStepJ : ∀ bid args, wpPStep (kyberDecDivEnvCtx ctx.pl) ab jump bid args ⊢ jump bid args)
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0) (hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : ctx.skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (hCtBound : extCalls = true → ctx.ctPtr.toNat + 1568 ≤ 2 ^ 64) (hCtLen : extCalls = true → ctBs.length = 1568)
    (hRhoEq : extCalls = false → ctx.rho = (skBs.drop 3072).take 32) (hCnts : ∀ j < 4, ctx.cnts j ≤ 272)
    (doneFlags : Option (Nat → Bool)) (hDone : ∀ df, doneFlags = some df → ∀ j < 4, df j = decide (256 ≤ ctx.cnts j))
    (n : Nat) (bid endBid : BlockId) (sargs endArgs : List GVal) (slots endSlots : GSlots) (F : SepProp)
    (hRun : gRunExtN extCalls doneFlags n bid sargs slots = some (endBid, endArgs, endSlots))
    (hCont : ∀ (args' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
      List.Forall₂ (GVal.Matches ctx) endArgs args' → GSlotsMatches ctx stack' endSlots →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗
        (if extCalls then ptsTo ctx.ctPtr dqCt ctBs else emp) ∗ F) ⊢ jump endBid args') :
    ∀ (args : List Val) (stack : List (BitVec 8)), stack.length = 34800 →
      List.Forall₂ (GVal.Matches ctx) sargs args → GSlotsMatches ctx stack slots →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗
        (if extCalls then ptsTo ctx.ctPtr dqCt ctBs else emp) ∗ F) ⊢ jump bid args := by
  induction n generalizing bid sargs slots with
  | zero =>
      intro args stack hLen hArgs hSl; unfold gRunExtN at hRun
      simp only [Option.some.injEq, Prod.mk.injEq] at hRun; rcases hRun with ⟨rfl, rfl, rfl⟩; exact hCont args stack hLen hArgs hSl
  | succ n' ih =>
      intro args stack hLen hArgs hSl; unfold gRunExtN at hRun
      cases hBlk : mlkemV5KyberDec_l1.blocks[bid]? with | none => simp [hBlk] at hRun | some blk =>
      simp only [hBlk] at hRun; split at hRun; swap; · cases hRun
      cases hOps : gStepOps extCalls blk.ops (sargs.reverse, slots) with | none => simp [hOps] at hRun | some st1 =>
      rcases st1 with ⟨senv', slots'⟩; simp only [hOps] at hRun
      cases hTm : gStepTerm doneFlags blk.term senv' with | none => simp [hTm] at hRun | some nxt =>
      rcases nxt with ⟨nextBid, nextArgs⟩; simp only [hTm] at hRun
      exact Entails.trans (gRunExt_oneStep_sound extCalls hAb0 hAlign hAbBound hSkBound hSkLen hCtBound hCtLen hRhoEq hCnts
        doneFlags hDone bid nextBid sargs nextArgs slots slots' F hBlk hOps hTm (ih nextBid nextArgs slots' hRun) args stack hLen hArgs hSl) (hStepJ bid args)

private theorem gRun_sound {ctx : GCtx} {ab : AllocaId → BitVec 64} {dqSk : Dfrac} {skBs : List (BitVec 8)}
    {jump : BlockId → List Val → SepProp} (hStepJ : ∀ bid args, wpPStep (kyberDecDivEnvCtx ctx.pl) ab jump bid args ⊢ jump bid args)
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0) (hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : ctx.skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (hRhoEq : ctx.rho = (skBs.drop 3072).take 32) (hCnts : ∀ j < 4, ctx.cnts j ≤ 272)
    (doneFlags : Option (Nat → Bool)) (hDone : ∀ df, doneFlags = some df → ∀ j < 4, df j = decide (256 ≤ ctx.cnts j))
    (fuel : Nat) (stopBlk bid endBid : BlockId) (sargs endArgs : List GVal) (slots endSlots : GSlots) (F : SepProp)
    (hRun : gRun doneFlags fuel stopBlk bid sargs slots = some (endBid, endArgs, endSlots))
    (hCont : ∀ (args' : List Val) (stack' : List (BitVec 8)), stack'.length = 34800 →
      List.Forall₂ (GVal.Matches ctx) endArgs args' → GSlotsMatches ctx stack' endSlots →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗ F) ⊢ jump endBid args') :
    ∀ (args : List Val) (stack : List (BitVec 8)), stack.length = 34800 →
      List.Forall₂ (GVal.Matches ctx) sargs args → GSlotsMatches ctx stack slots →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack ∗ ptsTo ctx.skPtr dqSk skBs ∗ F) ⊢ jump bid args := fun args stack hLen hArgs hSl =>
  Entails.trans (by simp [emp_sepConj]; exact Entails.refl _)
    (gRunExt_sound (dqCt := .full) (ctBs := []) false hStepJ hAb0 hAlign hAbBound hSkBound hSkLen
      (fun h => nomatch h) (fun h => nomatch h) (fun _ => hRhoEq) hCnts doneFlags hDone
      fuel stopBlk bid endBid sargs endArgs slots endSlots F hRun
      (fun a' s' hl ha hs => Entails.trans (by simp [emp_sepConj]; exact Entails.refl _) (hCont a' s' hl ha hs))
      args stack hLen hArgs hSl)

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

private def gSlotCovered (m : List (Bool × Nat)) (s : GSlot) : Bool :=
  (List.range s.2.1.bytes).all (fun i => maskInitAt 0 m (s.1 + i))

private theorem gSlots_of_stackMatchesSegs {ctx : GCtx} {stack flat : List (BitVec 8)} {m : List (Bool × Nat)} {slots : GSlots}
    (hSLen : stack.length = 34800) (_hFLen : flat.length = 34800) (hMLen : maskLen m = 34800)
    (hM : stackMatchesSegs 0 flat (segsOfMask stack 0 m)) (hCov : slots.all (gSlotCovered m) = true)
    (hSl : GSlotsMatches ctx stack slots) : GSlotsMatches ctx flat slots := fun s hs => by
  have ⟨hB, hMatch⟩ := hSl s hs; refine ⟨hB, ?_⟩
  have hSC := (List.all_eq_true.mp hCov) s hs
  have hSlEq : (flat.drop s.1).take s.2.1.bytes = (stack.drop s.1).take s.2.1.bytes :=
    MlKemV5SymEngine.list_slice_eq_of_getElem? fun j hj1 hj2 =>
      stackMatchesSegs_getElem?_of_maskInitAt (off := 0) (by omega) (by omega) hM
        (by simpa [show s.1 + (j - s.1) = j by omega] using (List.all_eq_true.mp hSC) (j - s.1) (List.mem_range.mpr (by omega)))
  rwa [hSlEq]

private def gStepPrefixOp (op : ProofLib.V4.Op) (st : List GVal × List (Bool × Nat) × GSlots) :
    Option (List GVal × List (Bool × Nat) × GSlots) :=
  let (senv, m, slots) := st
  match op with
  | .pure pop argVars => some (evalGPure pop (argVars.map fun v => senv.getD v .any) :: senv, m, slots)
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
          exact ProofLib.Arm64.V4.wpOps_cons_pure_erased
            (ih _ senv' m m' slots slots' hOps hMLen hCont _ stack hLen (.cons (evalGPure_sound hAb0 hAlign hCnts pop _ _ (gEnvGetList_matches hEnv argVars)) hEnv) hSl)
      | store w addrVar valVar =>
          cases w <;> simp only [gStepPrefixOp] at h1 <;> try cases h1
          split at h1; swap; · cases h1
          rename_i off hA; split at h1; swap; · cases h1
          rename_i hFit; simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl, rfl⟩
          have hAM := gEnvGet_matches hEnv addrVar; rw [hA] at hAM
          have hAddr : (ProofLib.V4.envGet env addrVar).as64 = ctx.ab0 + BitVec.ofNat 64 off := by dsimp only [GVal.Matches, gBases] at hAM; rw [hAM]; rfl
          have ⟨hSp, hToU, hMerge⟩ := hSplit3 off 8 hFit
          refine ProofLib.Arm64.V4.wpOps_cons_store_bupd_uninit_erased hAddr
            (Entails.trans (by rw [hSp]; sep_cancel :
                (interpStackSegs ctx.ab0 (segsOfMask stack 0 m) ∗ F) ⊢
                (interpStackSegs ctx.ab0 (segsOfMask stack off (splitMask 8 (splitMask off m).2).1) ∗
                  (interpStackSegs ctx.ab0 (segsOfMask stack 0 (splitMask off m).1) ∗
                   interpStackSegs ctx.ab0 (segsOfMask stack (off + 8) (splitMask 8 (splitMask off m).2).2) ∗ F)))
              (Entails.trans (sepConj_mono hToU (Entails.refl _)) (AtomSep.bupd_frame_r ..))) ?_
          set enc := Val.encodeLE .w64 (ProofLib.V4.envGet env valVar); have hEncL : enc.length = 8 := Val.encodeLE_length .w64 _
          have hSl1 : GSlotsMatches ctx (ProofLib.Core.V5.updateBytes stack off enc)
              (gSlotsWrite slots off .w64 (if gValTyOk .w64 (senv.getD valVar .any) then senv.getD valVar .any else .any)) := by
            by_cases hTyOk : gValTyOk .w64 (senv.getD valVar .any) = true
            · simp only [hTyOk, ↓reduceIte]; exact gSlotsWrite_sound hLen hFit hSl (gEnvGet_matches hEnv valVar) (gValTyOk_sound (gEnvGet_matches hEnv valVar) hTyOk)
            · simp only [hTyOk, Bool.false_eq_true, ↓reduceIte, gSlotsWrite]
              have hSlInv := gSlotsInvalidate_updateBytes_sound (off := off) (val := enc) hLen (by omega) hSl
              rw [hEncL] at hSlInv; exact hSlInv
          exact Entails.trans (by rw [← hMerge enc hEncL]; sep_cancel)
            (ih senv senv' _ m' _ slots' hOps (by rw [writeMask_len (by omega), hMLen]) hCont env _ (by rw [updateBytes_length (by omega), hLen]) hEnv hSl1)
      | call sym cc argVars =>
          cases sym <;> try (simp only [gStepPrefixOp] at h1; cases h1)
          cases cc <;> try (simp only [gStepPrefixOp] at h1; cases h1)
          rename_i cc'; cases cc' <;> try (simp only [gStepPrefixOp] at h1; cases h1)
          rcases argVars with _ | ⟨dstVar, _ | ⟨cVar, _ | ⟨lenVar, _ | _⟩⟩⟩ <;> try (simp only [gStepPrefixOp] at h1; cases h1)
          simp only [gStepPrefixOp] at h1; split at h1; swap; · cases h1
          rename_i off cBv lenBv hD hC hL; split at h1; swap; · cases h1
          rename_i hFit; simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl, rfl⟩
          have hDM := gEnvGet_matches hEnv dstVar; rw [hD] at hDM; have hCM := gEnvGet_matches hEnv cVar; rw [hC] at hCM
          have hLM := gEnvGet_matches hEnv lenVar; rw [hL] at hLM; dsimp only [GVal.Matches, gBases] at hDM hCM hLM
          have hArgs : ProofLib.V4.envGetList env [dstVar, cVar, lenVar] = [.int .w64 (ctx.ab0 + BitVec.ofNat 64 off), .int .w64 cBv, .int .w64 lenBv] := by
            simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hDM, hCM, hLM]
          have ⟨hSp, hToU, hMerge⟩ := hSplit3 off lenBv.toNat hFit
          refine wpOps_cons_call_arm64
            (F := interpStackSegs ctx.ab0 (segsOfMask stack 0 (splitMask off m).1) ∗
              interpStackSegs ctx.ab0 (segsOfMask stack (off + lenBv.toNat) (splitMask lenBv.toNat (splitMask off m).2).2) ∗ F)
            (msMemsetUninitV4Spec 1) (Or.inl ⟨rfl, rfl, Or.inl rfl⟩) ?_ ?_
          · rw [hArgs]; dsimp only [msMemsetUninitV4Spec]; rw [hSp]
            refine Entails.trans (pure_sepConj_intro_left (MlKemV5SymEngine.bv64_add_toNat_le hAbBound hFit) (Entails.refl _))
              (Entails.trans (by sep_cancel :
                (⌜_⌝ ∗ (interpStackSegs ctx.ab0 _ ∗ interpStackSegs ctx.ab0 _ ∗ interpStackSegs ctx.ab0 _) ∗ F) ⊢
                ((⌜_⌝ ∗ interpStackSegs ctx.ab0 _) ∗ (interpStackSegs ctx.ab0 _ ∗ interpStackSegs ctx.ab0 _ ∗ F)))
                (sepConj_mono (sepConj_mono (Entails.refl _) hToU) (Entails.refl _)))
          · intro rets; rw [hArgs]; dsimp only [msMemsetUninitV4Spec]
            rcases rets with _ | ⟨r0, _ | _⟩; · exact sep_false_r
            · cases r0 with
              | int wr rv =>
                  cases wr with
                  | w8 | w16 | w32 => exact sep_false_r
                  | w64 =>
                      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
                      rw [sepConj_comm, sepConj_assoc]; refine pure_sep_elim_l fun hRet => ?_; subst hRet
                      set fill := List.replicate lenBv.toNat (cBv.truncate 8); have hFL : fill.length = lenBv.toNat := List.length_replicate
                      exact Entails.trans (by rw [← hMerge fill hFL]; sep_cancel)
                        (ih _ senv' _ m' _ slots' hOps (by rw [writeMask_len (by omega), hMLen]) hCont _ _
                          (by rw [updateBytes_length (by omega), hLen]) (.cons rfl hEnv)
                          (by simpa [hFL] using gSlotsInvalidate_updateBytes_sound (off := off) (val := fill) hLen (by omega) hSl))
              | _ => exact sep_false_r
            · cases r0 with | int wr _ => cases wr <;> exact sep_false_r | _ => exact sep_false_r
      | _ => simp [gStepPrefixOp] at h1

private def gB88Args : List GVal := [.ptr 0 28760, .ptr 0 28496, .ptr 0 34864]
private def gB45Args : List GVal := [.ptr 0 28760, .ptr 2 0, .ptr 0 28496, .ptr 0 34864]
private def gMidSlots : GSlots :=
  [(136, .w64, .ptr 2 0), (2176, .w64, .ptr 1 384), (2192, .w64, .ptr 1 0),
   (2160, .w64, .ptr 1 3136), (2128, .w64, .ptr 1 3104), (264, .w64, .ptr 0 30840)]

private def gSlotsSub6 (sub sup : GSlots) : Bool := sub.all fun sl => gSlotsLookupExact sup sl.1 sl.2.1 == sl.2.2

private theorem GSlotsMatches_of_sub6 {ctx : GCtx} {stack : List (BitVec 8)} {sub sup : GSlots}
    (_hLen : stack.length = 34800) (hB : ∀ sl ∈ sub, sl.1 + sl.2.1.bytes ≤ 34800)
    (hSub : gSlotsSub6 sub sup = true) (hSup : GSlotsMatches ctx stack sup) : GSlotsMatches ctx stack sub := fun sl hMem =>
  ⟨hB sl hMem, by have hM := gSlotsLookupExact_sound (off := sl.1) (w := sl.2.1) hSup; rwa [gVal_eq_of_beq ((List.all_eq_true.mp hSub) sl hMem)] at hM⟩

private def gB11Args (i : Nat) : List GVal :=
  [.ptr 2 (352 * i), .ptr 0 28760, .val (.int .w64 (BitVec.ofNat 64 i)), .ptr 0 28496,
   .ptr 0 34864, .ptr 0 (14576 + 512 * i), .val (.int .w64 62209#64), .ptr 0 4288, .any]

private def gB37Args (i : Nat) : List GVal :=
  [.val (.int .w64 (BitVec.ofNat 64 i)), .ptr 0 (30576 + 512 * i), .ro 6 134, .ptr 0 28760,
   .ptr 2 0, .ptr 0 28496, .ptr 0 34864, .val (.v128 0#128), .any, .any, .ptr 0 (4288 + 512 * i),
   .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any,
   .val (.int .w64 62209#64), .val (.int .w64 3329#64), .ptr 0 14560, .any, .any, .any]

private def gB55Args : List GVal :=
  [.ptr 0 28760, .ptr 2 0, .ptr 0 28496, .ptr 0 34864, .any, .any, .any, .ptr 1 384, .any, .any, .any,
   .any, .any, .any, .any, .any, .any, .any, .any, .any, .val (.v128 5316993114016037027336470557871834112#128),
   .any, .any, .any, .any, .any, .any, .val (.v128 323002139300386343124531078118684750591#128), .any]

private def gB76Args : List GVal :=
  [.val (.int .w64 4#64), .ptr 0 14704, .ptr 0 28496, .ptr 0 28760, .ptr 2 0, .ptr 0 28496,
   .ptr 0 34864, .any, .any, .any, .ptr 1 384, .any]

private def gB83Args : List GVal :=
  [.val (.int .w64 224#64), .ptr 1 2304, .ptr 0 28760, .ptr 0 4288, .ptr 0 28496, .ptr 0 34864,
   .val (.v128 340261597812727650982291982701393870848#128), .any, .ptr 1 2088, .ptr 1 384, .any]

private def checkB0To11 : Option ProofLib.V4.V4Block → Bool
  | some b0 => match b0.ops.drop 76 with
      | .load _ _ :: _ => match gStepPrefixOps (b0.ops.take 76) ([.ptr 2 0, .ptr 1 0, .any], [(false, 34800)], []) with
          | some (senv76, m76, slots76) => if slots76.all (gSlotCovered m76) then
              match gStepOpsFast true (b0.ops.drop 76) (senv76, slots76) with
              | some (senvEnd, slotsEnd) => match gStepTerm none b0.term senvEnd with
                  | some (b1, a1) => match gRunExtFast true none 80 11 b1 a1 slotsEnd with
                      | some (endBid, endArgs, endSlots) => endBid == 11 && endArgs == gB11Args 0 && gSlotsSub6 gMidSlots endSlots | none => false
                  | none => false
              | none => false
            else false
          | none => false
      | _ => false
  | none => false

private def checkMidStep (expBid : BlockId) (expArgs : List GVal) : Option (BlockId × List GVal × GSlots) → Bool
  | some (endBid, endArgs, endSlots) => endBid == expBid && endArgs == expArgs && gSlotsSub6 gMidSlots endSlots
  | none => false

private def checkB45To88 : Option (BlockId × List GVal × GSlots) → Bool
  | some (endBid, endArgs, endSlots) => endBid == 88 && endArgs == gB88Args &&
      gSlotsLookupExact endSlots 2192 .w64 == .ptr 1 0 && gSlotsLookupExact endSlots 264 .w64 == .ptr 0 30840
  | none => false

private def gB11MidArgs (i : Nat) : List GVal :=
  [.val (.int .w64 12#64), .ptr 0 (14672 + 512 * i), .ptr 2 (352 * (i + 1)), .ptr 0 28760,
   .ptr 0 (14560 + 512 * i), .ptr 0 28496, .ptr 0 34864, .ptr 0 (14576 + 512 * i),
   .val (.int .w64 62209#64), .ptr 0 4288, .any, .val (.int .w64 (BitVec.ofNat 64 (i + 1))), .ro 6 0, .any, .any]

private def gB37Mid1Args (i : Nat) : List GVal :=
  [.val (.int .w64 (BitVec.ofNat 64 (i + 1))), .ptr 0 (30576 + 512 * i), .ro 6 134, .ptr 0 28760,
   .ptr 2 0, .ptr 0 28496, .ptr 0 34864, .val (.v128 0#128), .any, .any, .ptr 0 (4288 + 512 * i),
   .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any,
   .val (.int .w64 62209#64), .val (.int .w64 3329#64), .ptr 0 14560, .any, .any, .any,
   .val (.int .w64 160#64), .ro 6 174, .val (.int .w64 64759#64), .val (.int .w64 64934#64)]

private def gB37Mid2Args (i : Nat) : List GVal :=
  [.val (.int .w64 (BitVec.ofNat 64 (i + 1))), .ptr 0 (30576 + 512 * i), .ro 6 134, .ptr 0 28760,
   .ptr 2 0, .ptr 0 28496, .ptr 0 34864, .val (.v128 0#128), .any, .any, .ptr 0 (4288 + 512 * i),
   .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any,
   .val (.int .w64 62209#64), .val (.int .w64 3329#64), .ptr 0 14560, .any, .any, .any,
   .val (.int .w64 352#64), .ro 6 222]

private theorem gB0To11_ok : checkB0To11 mlkemV5KyberDec_l1.blocks[0]? = true := by decide +kernel
private theorem gB11_0a_ok : checkMidStep 27 (gB11MidArgs 0) (gRunExtNFast true none 34 11 (gB11Args 0) gMidSlots) = true := by decide +kernel
private theorem gB11_0b_ok : checkMidStep 11 (gB11Args 1) (gRunExtNFast true none 33 27 (gB11MidArgs 0) gMidSlots) = true := by decide +kernel
private theorem gB11_1a_ok : checkMidStep 27 (gB11MidArgs 1) (gRunExtNFast true none 34 11 (gB11Args 1) gMidSlots) = true := by decide +kernel
private theorem gB11_1b_ok : checkMidStep 11 (gB11Args 2) (gRunExtNFast true none 33 27 (gB11MidArgs 1) gMidSlots) = true := by decide +kernel
private theorem gB11_2a_ok : checkMidStep 27 (gB11MidArgs 2) (gRunExtNFast true none 34 11 (gB11Args 2) gMidSlots) = true := by decide +kernel
private theorem gB11_2b_ok : checkMidStep 11 (gB11Args 3) (gRunExtNFast true none 33 27 (gB11MidArgs 2) gMidSlots) = true := by decide +kernel
private theorem gB11_3a_ok : checkMidStep 27 (gB11MidArgs 3) (gRunExtNFast true none 34 11 (gB11Args 3) gMidSlots) = true := by decide +kernel
private theorem gB11_3b_ok : checkMidStep 33 gB88Args (gRunExtNFast true none 33 27 (gB11MidArgs 3) gMidSlots) = true := by decide +kernel
private theorem gB33To37_ok : checkMidStep 37 (gB37Args 0) (gRunExtFast true none 25 37 33 gB88Args gMidSlots) = true := by decide +kernel
private theorem gB37_0a_ok : checkMidStep 40 (gB37Mid1Args 0) (gRunExtNFast true none 28 37 (gB37Args 0) gMidSlots) = true := by decide +kernel
private theorem gB37_0b_ok : checkMidStep 38 (gB37Mid2Args 0) (gRunExtNFast true none 28 40 (gB37Mid1Args 0) gMidSlots) = true := by decide +kernel
private theorem gB37_0c_ok : checkMidStep 37 (gB37Args 1) (gRunExtNFast true none 27 38 (gB37Mid2Args 0) gMidSlots) = true := by decide +kernel
private theorem gB37_1a_ok : checkMidStep 40 (gB37Mid1Args 1) (gRunExtNFast true none 28 37 (gB37Args 1) gMidSlots) = true := by decide +kernel
private theorem gB37_1b_ok : checkMidStep 38 (gB37Mid2Args 1) (gRunExtNFast true none 28 40 (gB37Mid1Args 1) gMidSlots) = true := by decide +kernel
private theorem gB37_1c_ok : checkMidStep 37 (gB37Args 2) (gRunExtNFast true none 27 38 (gB37Mid2Args 1) gMidSlots) = true := by decide +kernel
private theorem gB37_2a_ok : checkMidStep 40 (gB37Mid1Args 2) (gRunExtNFast true none 28 37 (gB37Args 2) gMidSlots) = true := by decide +kernel
private theorem gB37_2b_ok : checkMidStep 38 (gB37Mid2Args 2) (gRunExtNFast true none 28 40 (gB37Mid1Args 2) gMidSlots) = true := by decide +kernel
private theorem gB37_2c_ok : checkMidStep 37 (gB37Args 3) (gRunExtNFast true none 27 38 (gB37Mid2Args 2) gMidSlots) = true := by decide +kernel
private theorem gB37_3a_ok : checkMidStep 40 (gB37Mid1Args 3) (gRunExtNFast true none 28 37 (gB37Args 3) gMidSlots) = true := by decide +kernel
private theorem gB37_3b_ok : checkMidStep 38 (gB37Mid2Args 3) (gRunExtNFast true none 28 40 (gB37Mid1Args 3) gMidSlots) = true := by decide +kernel
private theorem gB37_3c_ok : checkMidStep 45 gB45Args (gRunExtNFast true none 27 38 (gB37Mid2Args 3) gMidSlots) = true := by decide +kernel
private theorem gB45To55_ok : checkMidStep 55 gB55Args (gRunExtNFast true none 40 45 gB45Args gMidSlots) = true := by decide +kernel
private theorem gB55To76_ok : checkMidStep 76 gB76Args (gRunExtNFast true none 40 55 gB55Args gMidSlots) = true := by decide +kernel
private theorem gB76To83_ok : checkMidStep 83 gB83Args (gRunExtNFast true none 40 76 gB76Args gMidSlots) = true := by decide +kernel
private theorem gB83To88_ok : checkB45To88 (gRunExtNFast true none 43 83 gB83Args gMidSlots) = true := by decide +kernel

private theorem gValList_eq_of_beq {xs ys : List GVal} (h : (xs == ys) = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [BEq.beq] at h ⊢
  | cons x xt ih => cases ys with | nil => simp [BEq.beq] at h | cons y yt =>
      simp only [BEq.beq, List.beq, Bool.and_eq_true] at h; rw [gVal_eq_of_beq h.1, ih h.2]

private theorem checkB0To11_spec {optB0 : Option ProofLib.V4.V4Block} (h : checkB0To11 optB0 = true) :
    ∃ b0 w76 addr76 rest76 senv76 m76 slots76 senvEnd slotsEnd b1 a1 mid1Slots,
      optB0 = some b0 ∧ b0.ops.drop 76 = .load w76 addr76 :: rest76 ∧
      gStepPrefixOps (b0.ops.take 76) ([.ptr 2 0, .ptr 1 0, .any], [(false, 34800)], []) = some (senv76, m76, slots76) ∧
      slots76.all (gSlotCovered m76) = true ∧
      gStepOps true (b0.ops.drop 76) (senv76, slots76) = some (senvEnd, slotsEnd) ∧
      gStepTerm none b0.term senvEnd = some (b1, a1) ∧
      gRunExt true none 80 11 b1 a1 slotsEnd = some (11, gB11Args 0, mid1Slots) ∧
      gSlotsSub6 gMidSlots mid1Slots = true := by
  cases optB0 with | none => cases h | some b0 =>
  dsimp only [checkB0To11] at h
  cases hDr : b0.ops.drop 76 with | nil => rw [hDr] at h; cases h | cons op76 rest76 =>
  rw [hDr] at h
  cases op76 with | load w76 addr76 => _ | _ => cases h
  dsimp only at h
  cases hPre : gStepPrefixOps (b0.ops.take 76) ([.ptr 2 0, .ptr 1 0, .any], [(false, 34800)], []) with
  | none => rw [hPre] at h; cases h
  | some st76 =>
      rcases st76 with ⟨senv76, m76, slots76⟩; rw [hPre] at h; dsimp only at h
      split at h; swap; · cases h
      rename_i hCov
      cases hPostF : gStepOpsFast true (.load w76 addr76 :: rest76) (senv76, slots76) with
      | none => rw [hPostF] at h; cases h
      | some stEnd =>
          rcases stEnd with ⟨senvEnd, slotsEnd⟩; rw [hPostF] at h; dsimp only at h
          rw [← hDr] at hPostF
          cases hTm : gStepTerm none b0.term senvEnd with
          | none => rw [hTm] at h; cases h
          | some nxt =>
              rcases nxt with ⟨b1, a1⟩; rw [hTm] at h; dsimp only at h
              cases hRun1F : gRunExtFast true none 80 11 b1 a1 slotsEnd with
              | none => rw [hRun1F] at h; cases h
              | some out1 =>
                  rcases out1 with ⟨mid1Bid, mid1Args, mid1Slots⟩; rw [hRun1F] at h; dsimp only at h
                  simp only [Bool.and_eq_true] at h
                  have hB := beq_iff_eq.mp h.1.1; have hA := gValList_eq_of_beq h.1.2; subst hB; subst hA
                  exact ⟨b0, w76, addr76, rest76, senv76, m76, slots76, senvEnd, slotsEnd, b1, a1, mid1Slots,
                    rfl, hDr, hPre, hCov, (gStepOpsFast_eq ..).symm.trans hPostF, hTm, (gRunExtFast_eq ..).symm.trans hRun1F, h.2⟩

private theorem checkMidStep_spec {expBid : BlockId} {expArgs : List GVal} {o : Option (BlockId × List GVal × GSlots)}
    (h : checkMidStep expBid expArgs o = true) :
    ∃ midSlots, o = some (expBid, expArgs, midSlots) ∧ gSlotsSub6 gMidSlots midSlots = true := by
  cases o with | none => cases h | some p =>
  rcases p with ⟨b, a, sl⟩; simp only [checkMidStep, Bool.and_eq_true] at h
  have hB := beq_iff_eq.mp h.1.1; have hA := gValList_eq_of_beq h.1.2; subst hB; subst hA
  exact ⟨sl, rfl, h.2⟩

private theorem checkB45To88_spec {o : Option (BlockId × List GVal × GSlots)} (h : checkB45To88 o = true) :
    ∃ endSlots, o = some (88, gB88Args, endSlots) ∧
      (gSlotsLookupExact endSlots 2192 .w64 == .ptr 1 0) = true ∧
      (gSlotsLookupExact endSlots 264 .w64 == .ptr 0 30840) = true := by
  cases o with | none => cases h | some p =>
  rcases p with ⟨b, a, sl⟩; simp only [checkB45To88, Bool.and_eq_true] at h
  have hB := beq_iff_eq.mp h.1.1.1; have hA := gValList_eq_of_beq h.1.1.2; subst hB; subst hA
  exact ⟨sl, rfl, h.1.2, h.2⟩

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
  rcases checkB0To11_spec gB0To11_ok with ⟨b0, w76, addr76, rest76, senv76, m76, slots76, senvEnd, slotsEnd, b1, a1, mid0Slots, hB0, hDr, hPre, hCov, hPost, hTm, hRun0, hSub0⟩
  rcases checkB45To88_spec gB83To88_ok with ⟨endSlots, hRun83F, h2192B, h264B⟩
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
  rw [Nat.sub_zero] at hFLen; rw [show ab 0 + BitVec.ofNat 64 0 = ab 0 by simp, ← hDr, show b0.ops.drop 76 = b0.ops.drop 76 ++ [] from (List.append_nil _).symm]
  refine Entails.trans (by simp [sepConj_emp]; sep_cancel : _ ⊢ (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full flat76 ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗ emp))
    (gStepOps_sound (ctx := ctx0) true rfl hAlign hAbBound hSkBound hSkLen (fun _ => hCtBound) (fun _ => hCtLen) (fun h => nomatch h)
      (fun _ _ => by dsimp only [ctx0]; omega) (b0.ops.drop 76) [] _ emp senv76 senvEnd slots76 slotsEnd hPost ?_
      env76 flat76 hFLen hEnv76 (gSlots_of_stackMatchesSegs hLen76 hFLen hMLen76 hMatch hCov hSl76))
  intro envEnd stackEnd hLenEnd hEnvEnd hSlEnd
  refine ProofLib.Arm64.V4.wpOps_nil_erased ?_
  have hMidB : ∀ sl ∈ gMidSlots, sl.1 + sl.2.1.bytes ≤ 34800 := by decide
  have hStepJ0 : ∀ b vs, wpPStep (kyberDecDivEnvCtx pl) ab (wpP (kyberDecDivEnvCtx pl) ab) b vs ⊢ wpP (kyberDecDivEnvCtx pl) ab b vs :=
    fun b vs => ProofLib.V4.wpBlockPartial_fold arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} mlkemV5KyberDec_l1 ab _ _ _ b vs
  have hChainN : ∀ {n bid endBid sargs endArgs}
      (_hChk : checkMidStep endBid endArgs (gRunExtNFast true none n bid sargs gMidSlots) = true)
      (_hNext : ∀ a' s', s'.length = 34800 → List.Forall₂ (GVal.Matches ctx0) endArgs a' → GSlotsMatches ctx0 s' gMidSlots →
        (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full s' ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗ emp) ⊢ wpP (kyberDecDivEnvCtx pl) ab endBid a'),
      ∀ a s, s.length = 34800 → List.Forall₂ (GVal.Matches ctx0) sargs a → GSlotsMatches ctx0 s gMidSlots →
        (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full s ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs ∗ emp) ⊢ wpP (kyberDecDivEnvCtx pl) ab bid a := by
    intro n bid endBid sargs endArgs hChk hNext
    rcases checkMidStep_spec hChk with ⟨sl', hRF, hSub⟩
    exact gRunExtN_sound (ctx := ctx0) (jump := wpP (kyberDecDivEnvCtx pl) ab) true hStepJ0
      rfl hAlign hAbBound hSkBound hSkLen (fun _ => hCtBound) (fun _ => hCtLen) (fun h => nomatch h)
      (fun _ _ => by dsimp only [ctx0]; omega) none (fun _ h => nomatch h) n bid endBid sargs endArgs gMidSlots sl' emp
      ((gRunExtNFast_eq ..).symm.trans hRF) fun a' s' hl ha hs => hNext a' s' hl ha (GSlotsMatches_of_sub6 hl hMidB hSub hs)
  have hFrom83 := gRunExtN_sound (ctx := ctx0) (jump := wpP (kyberDecDivEnvCtx pl) ab) true hStepJ0
    rfl hAlign hAbBound hSkBound hSkLen (fun _ => hCtBound) (fun _ => hCtLen) (fun h => nomatch h)
    (fun _ _ => by dsimp only [ctx0]; omega) none (fun _ h => nomatch h) 43 83 88 gB83Args gB88Args gMidSlots endSlots emp
    ((gRunExtNFast_eq ..).symm.trans hRun83F)
    (fun args88 stack88 hLen88 hArgs88 hSl88 => by
      rcases hArgs88 with _ | ⟨ha0, _ | ⟨ha1, _ | ⟨ha2, _ | _⟩⟩⟩
      dsimp only [GVal.Matches, gBases, ctx0] at ha0 ha1 ha2; subst ha0; subst ha1; subst ha2
      have hm2192 := gSlotsLookupExact_sound (off := 2192) (w := .w64) hSl88; rw [gVal_eq_of_beq h2192B] at hm2192
      have hm264 := gSlotsLookupExact_sound (off := 264) (w := .w64) hSl88; rw [gVal_eq_of_beq h264B] at hm264
      exact Entails.trans (by simp [sepConj_emp]; exact Entails.refl _)
        (hCont stack88 hLen88 (by simpa [GVal.Matches, gBases, ctx0] using hm2192) (by simpa [GVal.Matches, gBases, ctx0] using hm264)))
  have hFrom76 := hChainN gB76To83_ok hFrom83
  have hFrom55 := hChainN gB55To76_ok hFrom76
  have hFrom45 := hChainN gB45To55_ok hFrom55
  have hFrom37_3 := hChainN gB37_3a_ok (hChainN gB37_3b_ok (hChainN gB37_3c_ok hFrom45))
  have hFrom37_2 := hChainN gB37_2a_ok (hChainN gB37_2b_ok (hChainN gB37_2c_ok hFrom37_3))
  have hFrom37_1 := hChainN gB37_1a_ok (hChainN gB37_1b_ok (hChainN gB37_1c_ok hFrom37_2))
  have hFrom37_0 := hChainN gB37_0a_ok (hChainN gB37_0b_ok (hChainN gB37_0c_ok hFrom37_1))
  rcases checkMidStep_spec gB33To37_ok with ⟨sl37, hR33F, hSub33⟩
  have hFrom33 := gRunExt_sound (ctx := ctx0) (jump := wpP (kyberDecDivEnvCtx pl) ab) true hStepJ0
    rfl hAlign hAbBound hSkBound hSkLen (fun _ => hCtBound) (fun _ => hCtLen) (fun h => nomatch h)
    (fun _ _ => by dsimp only [ctx0]; omega) none (fun _ h => nomatch h) 25 37 33 37 gB88Args (gB37Args 0) gMidSlots sl37 emp
    ((gRunExtFast_eq ..).symm.trans hR33F) fun a' s' hl ha hs => hFrom37_0 a' s' hl ha (GSlotsMatches_of_sub6 hl hMidB hSub33 hs)
  have hFrom11_3 := hChainN gB11_3a_ok (hChainN gB11_3b_ok hFrom33)
  have hFrom11_2 := hChainN gB11_2a_ok (hChainN gB11_2b_ok hFrom11_3)
  have hFrom11_1 := hChainN gB11_1a_ok (hChainN gB11_1b_ok hFrom11_2)
  have hFrom11_0 := hChainN gB11_0a_ok (hChainN gB11_0b_ok hFrom11_1)
  have hRun88 := gRunExt_sound (ctx := ctx0) (jump := wpP (kyberDecDivEnvCtx pl) ab) true hStepJ0
    rfl hAlign hAbBound hSkBound hSkLen (fun _ => hCtBound) (fun _ => hCtLen) (fun h => nomatch h)
    (fun _ _ => by dsimp only [ctx0]; omega) none (fun _ h => nomatch h) 80 11 b1 11 a1 (gB11Args 0) slotsEnd mid0Slots emp hRun0
    (fun a11 s11 hl ha hs => hFrom11_0 a11 s11 hl ha (GSlotsMatches_of_sub6 hl hMidB hSub0 hs))
  exact gStepTerm_sound (ctx := ctx0) (doneFlags := none) (fun _ h => nomatch h) hEnvEnd hTm (fun a' hm' => hRun88 a' stackEnd hLenEnd hm' hSlEnd)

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
    have hStepBlock : ∀ (cnt' : Nat) (argsS : List Val) (stackS : List (BitVec 8)),
        cnt' = rejCountStep cnt chunk → cnt' ≤ 272 → stackS.length = 34800 →
        (∀ i < 34800, ¬ (4288 ≤ i ∧ i < 6464) → ¬ (26448 ≤ i ∧ i < 26480) → stackS[i]? = stack0[i]?) →
        (∀ i < 34800, 26448 ≤ i ∧ i < 26480 → stackS[i]? = stack[i]?) →
        List.Forall₂ (RLVal.Matches (ab 0) laneOff chunkOff j.val cnt' 0 (rem' + 1) cfg.laneStride passVals) cfg.hdrP argsS →
        (ptsTo (ab 0) .full stackS ∗ F) ⊢ jump cfg.stepBid argsS := by
      intro cnt' argsS stackS hCnt'Eq hCnt'Le hLenS hKeep0S hKeepCntS hArgsS
      refine stepRLBlk_condBr_sound hStepJ hBound j.isLt hCnt'Le (by omega) hRemLe hNcLe hStrideLe ok4 hNoInitS hNoLoadS hLenS hArgsS (condB := decide (rem' = 0)) rfl fun s1 _ hEq _ => ?_
      have hs1 := hEq rfl; subst s1
      cases rem' with
      | zero =>
          simp only [decide_true, ↓reduceIte]; intro _ hTaM
          rw [show rejCountChunks laneBuf (24 * chunkIdx) 1 cnt = cnt' by rw [hCnt'Eq]; rfl] at hContO
          exact hContO _ stackS hLenS hKeep0S hKeepCntS hTaM
      | succ rem'' =>
          simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]; intro _ hFaM
          have hNextM := rlMatches_lift (R2 := RLVal.Matches (ab 0) laneOff (chunkOff + 24) j.val cnt' 0 (rem'' + 1) cfg.laneStride passVals)
            (fun p _ hp h => by cases p <;> simp [rlIsHdrOk] at hp <;> exact h) hNoJunkH hFaM
          rw [show chunkOff + 24 = laneOff + 24 * (cfg.nChunks - (rem'' + 1)) by dsimp [chunkOff, chunkIdx]; omega] at hNextM
          refine ih (by omega) (by omega) cnt' _ stackS hCnt'Le hLenS hKeep0S hNextM fun argsO stackO hLenO hK0O hKCO hArgsO => ?_
          rw [show rejCountChunks laneBuf (24 * chunkIdx) (rem'' + 2) cnt = rejCountChunks laneBuf (24 * (cfg.nChunks - (rem'' + 1))) (rem'' + 1) cnt' by
            rw [show rejCountChunks laneBuf (24 * chunkIdx) (rem'' + 2) cnt = rejCountChunks laneBuf (24 * chunkIdx + 24) (rem'' + 1) (rejCountStep cnt chunk) from rfl,
              hCnt'Eq, show 24 * chunkIdx + 24 = 24 * (cfg.nChunks - (rem'' + 1)) by dsimp [chunkIdx]; omega]] at hContO
          exact hContO argsO stackO hLenO hK0O (fun i hi hci => (hKCO i hi hci).trans (hKeepCntS i hi hci)) hArgsO
    refine stepRLBlk_condBr_sound hStepJ hBound j.isLt hCntLe (by omega) hRemLe hNcLe hStrideLe ok2 hNoInitH hNoLoadH hLen hArgsH (condB := decide (256 ≤ cnt)) rfl fun s1 _ hEq _ => ?_
    have hs1 := hEq rfl; subst s1
    by_cases hCntGe : 256 ≤ cnt
    · simp only [hCntGe, decide_true, ↓reduceIte]; intro _ hTaM
      exact hStepBlock cnt _ stack (by simp [rejCountStep, show ¬(cnt < 256) by omega]) hCntLe hLen hKeep0 (fun _ _ _ => rfl) hTaM
    · simp only [hCntGe, decide_false, Bool.false_eq_true, ↓reduceIte]; intro argsL hFaM
      have hCntLt : cnt < 256 := by omega
      have ⟨hws, hHwsLen, hHwsEq⟩ := exists_packHalfwordsLE 272 ((stack.drop (4288 + 544 * j.val)).take 544) (by simp; have := j.isLt; omega)
      rw [rlMatches_to_rInit (passR := argsL) (chunk := (stack.drop chunkOff).take 24) 0 cfg.hdrP argsL hFaM (fun t ht => by simp [List.getD_eq_getElem?_getD, ht])]
      refine jump_rejLadderWith_flat_of_check hStepJ hDagChk hCntLt (by have := j.isLt; omega) (by omega) (Or.inl (by have := j.isLt; omega))
        hLen (by decide) hHwsLen hHwsEq fun stackAdd hLenAdd _ hKeepAdd => ?_
      let accVal := (parseRej12Chunk24 ((stack.drop chunkOff).take 24)).length
      have hAccLe16 : accVal ≤ 16 := parseRej12Chunk24_length_le_16 _
      have hAddRL := rAdd_to_rlAdd (accVal := accVal) (chunk := (stack.drop chunkOff).take 24) (passR := argsL) 0 cfg.hdrP argsL hNoJunkH hFaM
        (fun t ht => by simp [List.getD_eq_getElem?_getD, ht])
      refine stepRLBlk_br_sound hStepJ hBound j.isLt hCntLe (by omega) hRemLe hNcLe hStrideLe ok3
        (fun blk hB => by rw [hB] at hNoInitA; exact rlNoInit_sound hNoInitA)
        (fun blk hB => by rw [hB] at hNoLoadA; exact rlNoLoad_sound hNoLoadA) hLenAdd hAddRL fun _ hNextM =>
        hStepBlock (cnt + accVal) _ stackAdd (by simp [rejCountStep, hCntLt, accVal, hChunkEq]) (by omega) hLenAdd
          (fun i hi hnp hnc => (hKeepAdd i (by have := j.isLt; omega)).trans (hKeep0 i hi hnp hnc))
          (fun i hi _ => hKeepAdd i (by have := j.isLt; omega))
          (rlMatches_lift (f := fun | .cnt => .cntPlusAcc | x => x)
            (R2 := RLVal.Matches (ab 0) laneOff chunkOff j.val (cnt + accVal) 0 (rem' + 1) cfg.laneStride passVals)
            (fun p _ hp h => by
              cases p <;> simp only [rlIsHdrOk, Bool.false_eq_true] at hp <;>
                (dsimp only [RLVal.Matches, RLVal.denote] at h ⊢; exact h)) hNoJunkH hNextM)
  have hOuter : ∀ (remLanes : Nat), 1 ≤ remLanes → remLanes ≤ 4 →
      ∀ (argsE : List Val) (stack : List (BitVec 8)), stack.length = 34800 →
        (∀ i < 34800, ¬ (4288 ≤ i ∧ i < 6464) → ¬ (26448 ≤ i ∧ i < 26480) → stack[i]? = stack0[i]?) →
        (∀ l : Fin 4, 4 - remLanes ≤ l.val → Val.decodeLE .w64 ((stack.drop (26448 + 8 * l.val)).take 8) = .int .w64 (BitVec.ofNat 64 (cnts0 l))) →
        (∀ l : Fin 4, l.val < 4 - remLanes → Val.decodeLE .w64 ((stack.drop (26448 + 8 * l.val)).take 8) =
          .int .w64 (BitVec.ofNat 64 (rejCountChunks ((stack0.drop (cfg.bufBaseOff + cfg.laneStride * l.val)).take cfg.laneStride) 0 cfg.nChunks (cnts0 l)))) →
        List.Forall₂ (RLVal.Matches (ab 0) (cfg.bufBaseOff + cfg.laneStride * (4 - remLanes))
          (cfg.bufBaseOff + cfg.laneStride * (4 - remLanes)) (4 - remLanes) 0 0 cfg.nChunks cfg.laneStride passVals) cfg.entryP argsE →
        (ptsTo (ab 0) .full stack ∗ F) ⊢ jump cfg.entryBid argsE := by
    intro remLanes; induction remLanes with | zero => intro h1; omega | succ rl' ihL =>
    intro _ hRlLe argsE stack hLen hKeep0 hOldCnts hNewCnts hArgsE
    let j : Fin 4 := ⟨4 - (rl' + 1), by omega⟩; let laneOff := cfg.bufBaseOff + cfg.laneStride * j.val
    let cntJ := cnts0 j; let cntJ' := rejCountChunks ((stack0.drop laneOff).take cfg.laneStride) 0 cfg.nChunks cntJ
    have hCntJLe : cntJ ≤ 272 := hCnts0 j; have hCntJ'Le : cntJ' ≤ 272 := rejCountChunks_le_272 _ _ _ _ hCntJLe
    have hArgsECnt := rlMatches_lift (f := id)
      (R1 := RLVal.Matches (ab 0) laneOff laneOff j.val 0 0 cfg.nChunks cfg.laneStride passVals)
      (R2 := RLVal.Matches (ab 0) laneOff laneOff j.val cntJ 0 cfg.nChunks cfg.laneStride passVals)
      (fun p _ hp h => by cases p <;> simp only [rlIsEntryOk, Bool.false_eq_true] at hp <;> (dsimp only [id, RLVal.Matches, RLVal.denote] at h ⊢; exact h)) hNoJunkE (by simpa only [List.map_id] using hArgsE)
    refine stepRLBlk_br_sound hStepJ hBound j.isLt hCntJLe (by omega) (le_refl _) hNcLe hStrideLe ok1
      (fun _ _ op _ => by cases op with | pure p _ => (cases p with | bin b w => (cases b <;> cases w <;> first | rfl | trivial) | zext w1 w2 => (cases w1 <;> cases w2 <;> first | rfl | trivial) | _ => trivial) | _ => trivial)
      (fun _ _ op _ => by cases op with | load _ _ => exact hOldCnts j (by dsimp [j]; omega) | _ => trivial) hLen hArgsECnt fun argsH hHdrM => ?_
    have hHdrM' : List.Forall₂ (RLVal.Matches (ab 0) laneOff (laneOff + 24 * (cfg.nChunks - cfg.nChunks)) j.val cntJ 0 cfg.nChunks cfg.laneStride passVals) cfg.hdrP argsH := by
      rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; exact hHdrM
    refine hInner j cfg.nChunks (by omega) (le_refl _) cntJ argsH stack hCntJLe hLen hKeep0 hHdrM' fun argsO stackO hLenO hKeep0O hKeepCntO hArgsO => ?_
    have hArgsO0 : List.Forall₂ (RLVal.Matches (ab 0) laneOff (laneOff + 24 * (cfg.nChunks - 1)) j.val cntJ' 0 1 cfg.laneStride passVals) cfg.outerP argsO := by
      rw [Nat.sub_self, Nat.mul_zero] at hArgsO; exact hArgsO
    have hArgsO' := rlMatches_lift (f := id)
      (R1 := RLVal.Matches (ab 0) laneOff (laneOff + 24 * (cfg.nChunks - 1)) j.val cntJ' 0 1 cfg.laneStride passVals)
      (R2 := RLVal.Matches (ab 0) laneOff laneOff j.val cntJ' 0 1 cfg.laneStride passVals)
      (fun p _ hp h => by cases p <;> simp only [rlIsOuterOk, Bool.false_eq_true] at hp <;> (dsimp only [id, RLVal.Matches, RLVal.denote] at h ⊢; exact h)) hNoJunkO (by simpa only [List.map_id] using hArgsO0)
    refine stepRLBlk_condBr_sound hStepJ hBound j.isLt hCntJ'Le (by omega) (by omega) hNcLe hStrideLe ok5 hNoInitO hNoLoadO hLenO hArgsO' (condB := decide (j.val + 1 = 4)) rfl fun stack1 hLen1 _ hSt1 => ?_
    rcases hSt1 rfl with ⟨hMid1, hKeep1⟩
    have hKeep01 : ∀ i < 34800, ¬ (4288 ≤ i ∧ i < 6464) → ¬ (26448 ≤ i ∧ i < 26480) → stack1[i]? = stack0[i]? :=
      fun i hi hnp hnc => (hKeep1 i hi (by have := j.isLt; omega)).trans (hKeep0O i hi hnp hnc)
    have hCntSlice : ∀ l : Fin 4, l ≠ j → (stack1.drop (26448 + 8 * l.val)).take 8 = (stack.drop (26448 + 8 * l.val)).take 8 := fun l hne =>
      MlKemV5SymEngine.list_slice_eq_of_getElem? fun i hi1 hi2 => by
        have : l.val ≠ j.val := fun h => hne (Fin.ext h)
        exact (hKeep1 i (by omega) (by omega)).trans (hKeepCntO i (by omega) (by omega))
    cases rl' with
    | zero =>
        have hJ3 : j.val = 3 := rfl; simp only [hJ3, decide_true, ↓reduceIte]; intro _ hTaM
        rw [rlMatches_reparam_exit hNoJunkX hTaM]
        refine hCont stack1 hLen1 hKeep01 fun l => ?_
        by_cases hlj : l = j
        · subst hlj; rw [hMid1]; exact ProofLib.Core.V5.val_decodeLE_leBytes64 _
        · rw [hCntSlice l hlj]; exact hNewCnts l (by have : l.val ≠ j.val := fun h => hlj (Fin.ext h); omega)
    | succ rl'' =>
        have hNe4 : decide (j.val + 1 = 4) = false := by dsimp [j]; simp; omega
        simp only [hNe4, Bool.false_eq_true, ↓reduceIte]; intro _ hFaM
        have hNextE := rlMatches_lift (R2 := RLVal.Matches (ab 0) (laneOff + cfg.laneStride) (laneOff + cfg.laneStride) (j.val + 1) 0 0 cfg.nChunks cfg.laneStride passVals)
          (fun p _ hp h => by cases p <;> simp [rlIsEntryOk] at hp <;> exact h) hNoJunkE hFaM
        have hJNext : j.val + 1 = 4 - (rl'' + 1) := by dsimp [j]; omega
        rw [hJNext, show laneOff + cfg.laneStride = cfg.bufBaseOff + cfg.laneStride * (4 - (rl'' + 1)) by dsimp [laneOff]; rw [← hJNext, Nat.mul_add, Nat.mul_one, Nat.add_assoc]] at hNextE
        refine ihL (by omega) (by omega) _ stack1 hLen1 hKeep01
          (fun l hl => by rw [hCntSlice l (fun h => by subst h; dsimp [j] at hl; omega)]; exact hOldCnts l (by omega)) ?_ hNextE
        intro l hl; by_cases hlj : l = j
        · subst hlj; rw [hMid1]; exact ProofLib.Core.V5.val_decodeLE_leBytes64 _
        · rw [hCntSlice l hlj]; exact hNewCnts l (by have : l.val ≠ j.val := fun h => hlj (Fin.ext h); dsimp [j] at this; omega)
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

private theorem initRejLoopCfg_ok :
    checkRejLoopCfg mlkemV5KyberDec_l1 initRejLoopCfg = true := by decide +kernel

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

private theorem refillRejLoopCfg_ok :
    checkRejLoopCfg mlkemV5KyberDec_l1 refillRejLoopCfg = true := by decide +kernel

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

private theorem GVal.Matches_updateStCnts {ctx : GCtx} {st' : Nat → KeccakState} {cnts' : Nat → Nat} {gv : GVal} {v : Val}
    (hNoL : gValNoLane gv = true) (hNoC : gValNoCnt gv = true) (hm : gv.Matches ctx v) :
    gv.Matches { ctx with st := st', cnts := cnts' } v := by
  cases gv with
  | lane _ _ | laneZip _ _ _ _ | lane64 _ _ _ | laneHiZext _ _ => exact Bool.noConfusion hNoL
  | cnt _ | cntSub255 _ | cntEq255 _ | cntNe255 _ | cntGe255 _ | cntGe256 _ | cntLt256 _ | cntClamped _ | cntClampedSub256 _ =>
      exact Bool.noConfusion hNoC
  | _ => exact hm

private def gSlotEq (a b : GSlot) : Bool := a.1 == b.1 && a.2.1 == b.2.1 && a.2.2 == b.2.2
private def gSlotsSub (sub sup : GSlots) : Bool := sub.all fun a => sup.any (gSlotEq a)

private theorem GSlotsMatches_of_sub {ctx : GCtx} {stack : List (BitVec 8)} {sub sup : GSlots}
    (hSub : gSlotsSub sub sup = true) (hSup : GSlotsMatches ctx stack sup) : GSlotsMatches ctx stack sub := fun sl hMem => by
  rcases List.any_eq_true.mp ((List.all_eq_true.mp hSub) sl hMem) with ⟨⟨o2, w2, g2⟩, hMem2, hEq⟩
  rcases sl with ⟨o1, w1, g1⟩; simp only [gSlotEq, Bool.and_eq_true, beq_iff_eq] at hEq
  rcases hEq with ⟨⟨rfl, rfl⟩, hg⟩; rw [gVal_eq_of_beq hg]; exact hSup _ hMem2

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

private def gCheckKeccakSlots (checkLane : Nat → GVal → Bool) (entrySlots : List (BitVec 64 × Option Nat)) (slots : GSlots) : Bool :=
  entrySlots.all fun p => match p.2 with | none => true | some k => decide (p.1.toNat + 16 ≤ 34800) && k < 25 && checkLane k (gSlotsLookup slots p.1.toNat .w128)

private def gApplyKeccakSlots (outPair : Nat) (kSlots : List (BitVec 64 × Option Nat)) (slots : GSlots) : GSlots :=
  (kSlots.filterMap fun p => p.2.map fun k => (p.1.toNat, .w128, .lane outPair k)) ++
  slots.filter fun sl => kSlots.all (fun p => decide (sl.1 + sl.2.1.bytes ≤ p.1.toNat) || decide (p.1.toNat + 16 ≤ sl.1)) && gValNoPair outPair sl.2.2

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
    {entrySlots : List (BitVec 64 × Option Nat)} {stack : List (BitVec 8)} {slots : GSlots}
    (hLen : stack.length = 34800) (hSl : GSlotsMatches ctx stack slots) (hChk : gCheckKeccakSlots checkLane entrySlots slots = true) :
    ∀ off k, (off, some k) ∈ entrySlots → (stack.drop off.toNat).take 16 = leBytes128 (KeccakNeonDefs.dualLane s0 s1 k) := fun off k hMem => by
  have hOk := (List.all_eq_true.mp hChk) (off, some k) hMem; simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
  have hEq := hLane k _ _ hOk.1.2 hOk.2 (gSlotsLookup_sound (off := off.toNat) (w := .w128) hSl)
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
    {kSlots : List (BitVec 64 × Option Nat)} {stack stack' : List (BitVec 8)} {slots : GSlots}
    (_hLen : stack.length = 34800) (_hLen' : stack'.length = 34800) (hSl : GSlotsMatches ctx stack slots)
    (hSlotsBound : kSlots.all (fun p => decide (p.1.toNat + 16 ≤ 34800)) = true)
    (hPres : ∀ i < 34800, (∀ p ∈ kSlots, ¬ (p.1.toNat ≤ i ∧ i < p.1.toNat + 16)) → stack'[i]? = stack[i]?)
    (hNew : ∀ off k, (off, some k) ∈ kSlots → (stack'.drop off.toNat).take 16 = leBytes128 (KeccakNeonDefs.dualLane s0' s1' k)) :
    GSlotsMatches { ctx with st := updatePair ctx.st outPair s0' s1' } stack' (gApplyKeccakSlots outPair kSlots slots) := fun sl hMem => by
  simp only [gApplyKeccakSlots, List.mem_append, List.mem_filterMap, List.mem_filter] at hMem
  rcases hMem with ⟨⟨off, okK⟩, hInK, hSome⟩ | ⟨hInS, hKeep⟩
  · cases okK with | none => simp at hSome | some k =>
    simp only [Option.map_some, Option.some.injEq] at hSome; subst hSome
    refine ⟨by have hB := (List.all_eq_true.mp hSlotsBound) (off, some k) hInK; simp only [decide_eq_true_eq] at hB; exact hB, ?_⟩
    dsimp only [GVal.Matches]; rw [hNew off k hInK]
    simp only [updatePair, beq_self_eq_true, ↓reduceIte, beq_false_of_ne (show 2 * outPair + 1 ≠ 2 * outPair by omega), Bool.false_eq_true]
    exact Val.decodeLE_encodeLE (v := .v128 (KeccakNeonDefs.dualLane s0' s1' k)) .w128 rfl
  · simp only [Bool.and_eq_true] at hKeep; have ⟨hB, hM⟩ := hSl sl hInS; refine ⟨hB, ?_⟩
    rw [MlKemV5SymEngine.list_slice_eq_of_getElem? fun i hi1 hi2 => hPres i (by omega) fun p hp => by
      have hP := (List.all_eq_true.mp hKeep.1) p hp; simp only [Bool.or_eq_true, decide_eq_true_eq] at hP; omega]
    exact GVal.Matches_updatePair hKeep.2 hM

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
    (sargs : List GVal) (slots : GSlots) (F : SepProp)
    (hArgsChk : gCheckKeccakArgs checkLane outPair kcfg.params sargs (gCollectPassGVs kcfg.params sargs) = true)
    (hSlotsChk : gCheckKeccakSlots checkLane kcfg.inSlots slots = true)
    (hExitPass : gCheckKeccakExitPass outPair kcfg.exitArgs (gCollectPassGVs kcfg.params sargs) = true)
    (hCont : ∀ (args' : List Val) (stack' : List (BitVec 8)),
      let ctx' := { ctx with st := updatePair ctx.st outPair (keccakF1600 s0) (keccakF1600 s1) }
      stack'.length = 34800 → List.Forall₂ (GVal.Matches ctx') (gKeccakExitArgs outPair kcfg.exitArgs (gCollectPassGVs kcfg.params sargs)) args' →
      GSlotsMatches ctx' stack' (gApplyKeccakSlots outPair kcfg.outSlots slots) →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ F) ⊢ jump exitBid args') :
    ∀ (args : List Val) (stack : List (BitVec 8)), stack.length = 34800 →
      List.Forall₂ (GVal.Matches ctx) sargs args → GSlotsMatches ctx stack slots →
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

private def gCheckRate21 (pair : Nat) (hi : Bool) (baseOff : Nat) (slots : GSlots) : Bool :=
  decide (baseOff + 168 ≤ 34800) &&
  (List.range 10).all (fun m => gSlotsLookup slots (baseOff + 16 * m) .w128 == .laneZip hi pair (2 * m) (2 * m + 1)) &&
  (gSlotsLookup slots (baseOff + 160) .w64 == .lane64 hi pair 20)

private theorem gCheckRate21_sound {ctx : GCtx} {stack : List (BitVec 8)} {slots : GSlots} {pair : Nat} {hi : Bool} {baseOff : Nat}
    (hLen : stack.length = 34800) (hSl : GSlotsMatches ctx stack slots) (hChk : gCheckRate21 pair hi baseOff slots = true) :
    (stack.drop baseOff).take 168 = CryptoGames.SHA3.keccakExtractRate 21 (ctx.st (2 * pair + if hi then 1 else 0)) := by
  simp only [gCheckRate21, Bool.and_eq_true, decide_eq_true_eq] at hChk; rcases hChk with ⟨⟨hB, h10⟩, h20⟩
  apply keccakExtractRate_21_eq_of_slices (by rw [List.length_take, List.length_drop]; omega)
  · intro m hm
    have hLk := gSlotsLookup_sound (off := baseOff + 16 * m) (w := .w128) hSl
    rw [gVal_eq_of_beq ((List.all_eq_true.mp h10) m (List.mem_range.mpr hm))] at hLk
    dsimp only [GVal.Matches, Val.decodeLE, MemW.bytes] at hLk; injection hLk with hBv
    rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega), ← hBv,
      leBytes128_word128OfBytesLE (by rw [List.length_take, List.length_drop]; omega)]
  · have hLk := gSlotsLookup_sound (off := baseOff + 160) (w := .w64) hSl
    rw [gVal_eq_of_beq h20] at hLk; dsimp only [GVal.Matches, Val.decodeLE, MemW.bytes] at hLk; injection hLk with _ hBv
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

private def gCheckRejEntry (cfg : RejLoopCfg) (isInit : Bool) (aEntry : List GVal) (slots : GSlots) : Bool :=
  aEntry.length == cfg.entryP.length &&
  (List.zip cfg.entryP aEntry).all (fun pa => gCheckRejEntryParam cfg.bufBaseOff pa.1 pa.2) &&
  (List.zip (List.range cfg.entryP.length) cfg.entryP).all (fun ip =>
    match ip.2 with | .pass idx => idx == ip.1 | .laneBufPtr => ip.1 == 1 || ip.1 == 2 | _ => true) &&
  (cfg.exitP == cfg.entryP.take 1 ++ cfg.entryP.drop 3) &&
  (List.range 4).all fun j => gSlotsLookup slots (26448 + 8 * j) .w64 == (if isInit then .val (.int .w64 0#64) else .cntClamped j)

private def gRejExitSlots (slots : GSlots) : GSlots :=
  let base := gSlotsInvalidate (slots.filter fun sl => sl.1 < 28496 && gValNoCnt sl.2.2 && gValKeepPair35 sl.2.2) 4288 2176
  gSlotsWrite (gSlotsWrite (gSlotsWrite (gSlotsWrite base 26448 .w64 (.cnt 0)) 26456 .w64 (.cnt 1)) 26464 .w64 (.cnt 2)) 26472 .w64 (.cnt 3)

private theorem gRejLoop_sound {ctx : GCtx} {ab : AllocaId → BitVec 64} {jump : BlockId → List Val → SepProp}
    (hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx ctx.pl) ab jump b vs ⊢ jump b vs)
    (hAb0 : ab 0 = ctx.ab0) (hBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (cfg : RejLoopCfg) (hDag : checkRejLoopCfg mlkemV5KyberDec_l1 cfg = true) (isInit : Bool)
    (hCnts0 : ∀ j < 4, (if isInit then 0 else min 256 (ctx.cnts j)) ≤ 272)
    (aEntry : List GVal) (slots : GSlots) (F : SepProp) (hChk : gCheckRejEntry cfg isInit aEntry slots = true)
    (args : List Val) (stack0 : List (BitVec 8)) (hLen0 : stack0.length = 34800)
    (hArgs : List.Forall₂ (GVal.Matches ctx) aEntry args) (hSl0 : GSlotsMatches ctx stack0 slots)
    (hCont : ∀ (args' : List Val) (stack' : List (BitVec 8)),
      let cnts' : Nat → Nat := fun j =>
        if j < 4 then rejCountChunks ((stack0.drop (cfg.bufBaseOff + cfg.laneStride * j)).take cfg.laneStride)
          0 cfg.nChunks (if isInit then 0 else min 256 (ctx.cnts j)) else ctx.cnts j
      let ctx' := { ctx with cnts := cnts' }
      stack'.length = 34800 → (∀ j < 4, cnts' j ≤ 272) →
      List.Forall₂ (GVal.Matches ctx') (aEntry.take 1 ++ aEntry.drop 3) args' → GSlotsMatches ctx' stack' (gRejExitSlots slots) →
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
    have hLk := gSlotsLookup_sound (off := 26448 + 8 * j.val) (w := .w64) hSl0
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
  have hExitSlM : GSlotsMatches ctx' stack' (gRejExitSlots slots) := fun sl hMem => by
    dsimp only [gRejExitSlots] at hMem; simp only [gSlotsWrite, List.mem_cons, List.mem_filter] at hMem
    rcases hMem with rfl | ⟨rfl | ⟨rfl | ⟨rfl | ⟨hInInv, hD0⟩, hD1⟩, hD2⟩, hD3⟩
    · exact ⟨by decide, by simpa [GVal.Matches, ctx', cnts'] using hNewCnts ⟨3, by decide⟩⟩
    · exact ⟨by decide, by simpa [GVal.Matches, ctx', cnts'] using hNewCnts ⟨2, by decide⟩⟩
    · exact ⟨by decide, by simpa [GVal.Matches, ctx', cnts'] using hNewCnts ⟨1, by decide⟩⟩
    · exact ⟨by decide, by simpa [GVal.Matches, ctx', cnts'] using hNewCnts ⟨0, by decide⟩⟩
    · have hW64 : MemW.w64.bytes = 8 := rfl
      simp only [gSlotsInvalidate, List.mem_filter, Bool.and_eq_true, disjointRange_iff, hW64] at hInInv hD0 hD1 hD2 hD3
      have ⟨hB, hM⟩ := hSl0 sl hInInv.1.1; refine ⟨hB, ?_⟩
      rw [MlKemV5SymEngine.list_slice_eq_of_getElem? fun i hi1 hi2 => hPres i (by omega) (by omega) (by omega)]
      exact GVal.Matches_updateCnts hInInv.1.2.1.2 hM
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
    (hRho : ctx'.rho = ctx.rho) (hCnts : ctx'.cnts = ctx.cnts)
    (h6 : ctx'.st 6 = ctx.st 6) (h7 : ctx'.st 7 = ctx.st 7) (h10 : ctx'.st 10 = ctx.st 10) (h11 : ctx'.st 11 = ctx.st 11)
    {gv : GVal} {v : Val} (hK : gValKeepPair35 gv = true) (hm : gv.Matches ctx v) : gv.Matches ctx' v := by
  rcases ctx with ⟨pl0, ab0, sk0, ct0, rho0, st0, cnts0⟩; rcases ctx' with ⟨pl1, ab1, sk1, ct1, rho1, st1, cnts1⟩
  dsimp only at hPl hAb hSk hCt hRho hCnts h6 h7 h10 h11
  subst hPl; subst hAb; subst hSk; subst hCt; subst hRho; subst hCnts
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

private theorem GSlotsMatches_st_agree_35 {ctx ctx' : GCtx}
    (hPl : ctx'.pl = ctx.pl) (hAb : ctx'.ab0 = ctx.ab0) (hSk : ctx'.skPtr = ctx.skPtr) (hCt : ctx'.ctPtr = ctx.ctPtr)
    (hRho : ctx'.rho = ctx.rho) (hCnts : ctx'.cnts = ctx.cnts)
    (h6 : ctx'.st 6 = ctx.st 6) (h7 : ctx'.st 7 = ctx.st 7) (h10 : ctx'.st 10 = ctx.st 10) (h11 : ctx'.st 11 = ctx.st 11)
    {stack : List (BitVec 8)} {slots : GSlots} (hK : slots.all (fun sl => gValKeepPair35 sl.2.2) = true)
    (hSl : GSlotsMatches ctx stack slots) : GSlotsMatches ctx' stack slots := fun sl hMem =>
  ⟨(hSl sl hMem).1, GVal.Matches_st_agree_35 hPl hAb hSk hCt hRho hCnts h6 h7 h10 h11 ((List.all_eq_true.mp hK) sl hMem) (hSl sl hMem).2⟩

private theorem gRejExitSlots_keepPair35 (slots : GSlots) : (gRejExitSlots slots).all (fun sl => gValKeepPair35 sl.2.2) = true :=
  List.all_eq_true.mpr fun sl hMem => by
    dsimp only [gRejExitSlots] at hMem; simp only [gSlotsWrite, gSlotsInvalidate, List.mem_cons, List.mem_filter] at hMem
    rcases hMem with rfl | ⟨rfl | ⟨rfl | ⟨rfl | ⟨⟨⟨_, hF⟩, _⟩, _⟩, _⟩, _⟩, _⟩ <;> first | rfl | exact (Bool.and_eq_true _ _ |>.mp hF).2

private def gStepKeccak (checkLane : Nat → GVal → Bool) (outPair : Nat) (kcfg : KeccakLoopCfg) (a : List GVal) (sl : GSlots) : Option (List GVal × GSlots) :=
  let passGVs := gCollectPassGVs kcfg.params a
  if gCheckKeccakArgs checkLane outPair kcfg.params a passGVs && gCheckKeccakSlots checkLane kcfg.inSlots sl && gCheckKeccakExitPass outPair kcfg.exitArgs passGVs
  then some (gKeccakExitArgs outPair kcfg.exitArgs passGVs, gApplyKeccakSlots outPair kcfg.outSlots sl) else none

private def gCheckInit12Blocks (sl128 : GSlots) : Bool :=
  gCheckRate21 0 false 30576 sl128 && gCheckRate21 0 true 31080 sl128 && gCheckRate21 1 false 31584 sl128 && gCheckRate21 1 true 32088 sl128 &&
  gCheckRate21 2 false 30744 sl128 && gCheckRate21 2 true 31248 sl128 && gCheckRate21 3 false 30912 sl128 && gCheckRate21 3 true 31416 sl128 &&
  gCheckRate21 4 false 31752 sl128 && gCheckRate21 4 true 32256 sl128 && gCheckRate21 5 false 31920 sl128 && gCheckRate21 5 true 32424 sl128

private def gCheckRefill4Blocks (sl187 : GSlots) : Bool :=
  gCheckRate21 3 false 28496 sl187 && gCheckRate21 3 true 28664 sl187 && gCheckRate21 5 false 28832 sl187 && gCheckRate21 5 true 29000 sl187

private def gRunExpect (df : Option (Nat → Bool)) (fuel : Nat) (stopBlk bid : BlockId) (a : List GVal) (sl : GSlots) : Option (List GVal × GSlots) :=
  match gRunExtFast false df fuel stopBlk bid a sl with | some (b, a', sl') => if b == stopBlk then some (a', sl') else none | none => none

private theorem gRunExpect_to_gRun {df : Option (Nat → Bool)} {fuel : Nat} {stopBlk bid : BlockId} {a a' : List GVal} {sl sl' : GSlots}
    (h : gRunExpect df fuel stopBlk bid a sl = some (a', sl')) : gRun df fuel stopBlk bid a sl = some (stopBlk, a', sl') := by
  unfold gRunExpect at h; rw [gRunExtFast_eq] at h
  cases hr : gRun df fuel stopBlk bid a sl with | none => simp [hr] at h | some r =>
  rcases r with ⟨b, a1, sl1⟩; simp only [hr] at h; split at h; swap; · cases h
  rename_i hEq; simp only [beq_iff_eq] at hEq; subst hEq; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl

private abbrev mkGCtx (pl : LinkPlacement) (ab0 skPtr : BitVec 64) (skBs : List (BitVec 8)) (st : Nat → KeccakState) (cnts : Nat → Nat) : GCtx :=
  { pl := pl, ab0 := ab0, skPtr := skPtr, rho := (skBs.drop 3072).take 32, st := st, cnts := cnts }

private def gRunRowMainP0 (r : Nat) (a90 : List GVal) (sl90 : GSlots) : Option (List GVal × GSlots) := do
  let (a91, sl91) ← gRunExpect none 20 91 90 a90 sl90
  let (a95, sl95) ← gStepKeccak (gValIsInitLane r 0 1) 0 k1Cfg a91 sl91
  let (a96, sl96) ← gRunExpect none 20 96 95 a95 sl95
  let (a99, sl99) ← gStepKeccak (gValIsInitLane r 2 3) 1 k2Cfg a96 sl96
  let (a100, sl100) ← gRunExpect none 20 100 99 a99 sl99
  let (a104, sl104) ← gStepKeccak (fun k gv => gv == .lane 0 k) 2 k3Cfg a100 sl100
  let (a105, sl105) ← gRunExpect none 20 105 104 a104 sl104
  gStepKeccak (fun k gv => gv == .lane 2 k) 3 k4Cfg a105 sl105

private def gRunRowMainP1 (a109 : List GVal) (sl109 : GSlots) : Option (List GVal × GSlots) := do
  let (a110, sl110) ← gRunExpect none 20 110 109 a109 sl109
  let (a114, sl114) ← gStepKeccak (fun k gv => gv == .lane 1 k) 4 k5Cfg a110 sl110
  let (a115, sl115) ← gRunExpect none 20 115 114 a114 sl114
  gStepKeccak (fun k gv => gv == .lane 4 k) 5 k6Cfg a115 sl115

private def gRunRowMainP3 (a123 : List GVal) (sl123 : GSlots) : Option (List GVal × GSlots) := do
  let (a128, sl128) ← gRunExpect none 20 128 123 a123 sl123
  if gCheckInit12Blocks sl128 && gCheckRejEntry initRejLoopCfg true a128 sl128 && (a128.take 1 ++ a128.drop 3).all gValKeepPair35
  then some (a128.take 1 ++ a128.drop 3, gRejExitSlots sl128) else none

private def gRunRowMain (r : Nat) (a90 : List GVal) (sl90 : GSlots) : Option (List GVal × GSlots) := do
  let (a109, sl109) ← gRunRowMainP0 r a90 sl90
  let (a119, sl119) ← gRunRowMainP1 a109 sl109
  let (a123, sl123) ← gRunExpect none 10 123 119 a119 sl119
  gRunRowMainP3 a123 sl123

private def gRunRefillBody (a173 : List GVal) (sl173 : GSlots) : Option (List GVal × GSlots) := do
  let (a174, sl174) ← gRunExpect none 20 174 173 a173 sl173
  let (a178, sl178) ← gStepKeccak (fun k gv => gv == .lane 3 k) 3 k7Cfg a174 sl174
  let (a180, sl180) ← gRunExpect none 20 180 178 a178 sl178
  let (a184, sl184) ← gStepKeccak (fun k gv => gv == .lane 5 k) 5 k8Cfg a180 sl180
  let (a187, sl187) ← gRunExpect none 20 187 184 a184 sl184
  if gCheckRefill4Blocks sl187 && gCheckRejEntry refillRejLoopCfg false a187 sl187 && (a187.take 1 ++ a187.drop 3).all gValKeepPair35
  then some (a187.take 1 ++ a187.drop 3, gRejExitSlots sl187) else none

private def gCheckAll15To173 (fromBid : BlockId) (aFrom : List GVal) (slFrom : GSlots) (a173 : List GVal) (sl173 : GSlots) : Bool :=
  (List.range 15).all fun m => match gRunExpect (some (maskFn m)) 20 173 fromBid aFrom slFrom with
    | some (aM, slM) => (a173 == aM) && gSlotsSub sl173 slM | none => false

private def gCheckDoneTo90 (fromBid : BlockId) (aFrom : List GVal) (slFrom : GSlots) (nextA90 : List GVal) (nextSl90 : GSlots) : Bool :=
  match gRunExpect (some fun _ => true) 30 90 fromBid aFrom slFrom with
  | some (aN, slN) => (nextA90 == aN) && gSlotsSub nextSl90 slN | none => false

private def rowA90 (r : Nat) : List GVal :=
  [.val (.int .w64 (BitVec.ofNat 64 r)), .ro 19 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 28507, .ptr 0 28496,
   .ptr 0 34864, .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64)]

private def rowSl90 : GSlots :=
  [(176, .w128, .val (.v128 73786976294838206464#128)), (192, .w128, .val (.v128 2032384#128)),
   (208, .w128, .val (.v128 2032128#128)), (224, .w128, .val (.v128 2031872#128)),
   (304, .w128, .val (.v128 340282366920938463463374607431751434495#128)),
   (336, .w128, .rhoDup 2), (320, .w128, .rhoDup 3), (368, .w128, .rhoDup 0), (352, .w128, .rhoDup 1),
   (256, .w64, .ptr 0 30587), (248, .w64, .ptr 0 28507), (264, .w64, .ptr 0 30840)]

private def rowA173 (r : Nat) : List GVal :=
  [.val (.int .w64 (BitVec.ofNat 64 (r + 1))), .ro 19 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 28507, .ptr 0 28496, .ptr 0 34864,
   .lane 3 22, .lane 3 0, .lane 3 4, .val (.int .w64 (BitVec.ofNat 64 r)), .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64),
   .lane 3 1, .lane 5 12, .lane 3 10, .lane 3 20, .lane 3 23, .lane 3 9, .lane 5 14, .lane 3 17, .lane 3 16, .lane 5 20, .lane 3 7,
   .lane 5 22, .lane 3 11, .lane 3 12, .lane 3 21, .lane 5 13, .lane 5 19, .lane 3 8, .lane 3 18, .lane 5 6, .lane 5 21, .lane 3 24, .lane 3 13, .lane 3 2]

private def rowSl173 : GSlots :=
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

private theorem rowA90_clean (r : Nat) : (rowA90 r).all (fun g => gValNoLane g && gValNoCnt g) = true := rfl
private theorem rowSl90_clean : rowSl90.all (fun s => gValNoLane s.2.2 && gValNoCnt s.2.2) = true := by decide

private def checkRowMain (r : Nat) : Bool :=
  match gRunRowMain r (rowA90 r) rowSl90 with
  | some (a166, sl166) => gCheckAll15To173 166 a166 sl166 (rowA173 r) rowSl173 && (if r < 3 then gCheckDoneTo90 166 a166 sl166 (rowA90 (r + 1)) rowSl90 else true)
  | none => false

private def checkRowRefill (r : Nat) : Bool :=
  match gRunRefillBody (rowA173 r) rowSl173 with
  | some (a225, sl225) => gCheckAll15To173 225 a225 sl225 (rowA173 r) rowSl173 && (if r < 3 then gCheckDoneTo90 225 a225 sl225 (rowA90 (r + 1)) rowSl90 else true)
  | none => false

private def b88InitArgs : List GVal := [.ptr 0 28760, .ptr 0 28496, .ptr 0 34864]
private def b88InitSlots : GSlots := [(2192, .w64, .ptr 1 0), (264, .w64, .ptr 0 30840)]
private def checkB88To90 : Bool :=
  match gRunExpect none 20 90 88 b88InitArgs b88InitSlots with | some (a90, sl90) => (rowA90 0 == a90) && gSlotsSub rowSl90 sl90 | none => false

private def rowA166 (r : Nat) : List GVal :=
  [.val (.int .w64 (BitVec.ofNat 64 (r + 1))), .ro 19 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 28507, .ptr 0 28496, .ptr 0 34864,
   .lane 3 22, .lane 3 0, .val (.int .w64 (BitVec.ofNat 64 r)), .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64),
   .lane 3 1, .lane 5 12, .lane 3 20, .lane 3 17, .lane 3 16, .lane 5 20, .lane 3 12, .lane 5 13, .lane 5 19, .lane 3 18, .lane 5 6, .lane 3 2]

private def rowSl166 : GSlots :=
  [(26472, .w64, .cnt 3), (26464, .w64, .cnt 2), (26456, .w64, .cnt 1), (26448, .w64, .cnt 0),
   (2096, .w128, .lane 5 11), (2192, .w128, .lane 5 2), (1184, .w128, .lane 5 20), (2416, .w128, .lane 5 14),
   (2048, .w128, .lane 5 8), (2448, .w128, .lane 5 24), (2256, .w128, .lane 5 1), (1872, .w128, .lane 5 18),
   (2384, .w128, .lane 5 19), (2016, .w128, .lane 5 16), (2128, .w128, .lane 5 23), (2240, .w128, .lane 5 10),
   (1312, .w128, .lane 5 21), (2496, .w128, .lane 5 9), (1840, .w128, .lane 5 17), (1248, .w128, .lane 5 0),
   (1808, .w128, .lane 5 22), (2400, .w128, .lane 5 6), (2032, .w128, .lane 5 7), (1856, .w128, .lane 5 12),
   (2336, .w128, .lane 5 3), (2368, .w128, .lane 5 13), (2512, .w128, .lane 5 4), (2000, .w128, .lane 5 15),
   (2352, .w128, .lane 5 5), (2320, .w128, .lane 3 22), (1920, .w128, .lane 3 12), (2224, .w128, .lane 3 1),
   (1216, .w128, .lane 3 0), (2160, .w128, .lane 3 23), (2480, .w128, .lane 3 24), (2432, .w128, .lane 3 9),
   (2272, .w128, .lane 3 19), (2304, .w128, .lane 3 13), (1936, .w128, .lane 3 18), (1280, .w128, .lane 3 11),
   (1264, .w128, .lane 3 10), (1328, .w128, .lane 3 21), (1952, .w128, .lane 3 14), (1296, .w128, .lane 3 8),
   (2288, .w128, .lane 3 7), (1888, .w128, .lane 3 17), (1232, .w128, .lane 3 16), (2208, .w128, .lane 3 15),
   (1200, .w128, .lane 3 20), (2464, .w128, .lane 3 3), (2528, .w128, .lane 3 2), (1824, .w128, .lane 3 5),
   (2544, .w128, .lane 3 4), (1904, .w128, .lane 3 6)] ++ rowSl90

private def rowA225 (r : Nat) : List GVal :=
  [.val (.int .w64 (BitVec.ofNat 64 (r + 1))), .ro 19 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 28507, .ptr 0 28496, .ptr 0 34864,
   .lane 5 15, .val (.int .w64 (BitVec.ofNat 64 r)), .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64),
   .lane 5 12, .lane 5 8, .lane 5 14, .lane 5 23, .lane 5 18, .lane 5 20, .lane 5 21, .lane 5 16, .lane 5 13, .lane 5 0, .lane 5 19, .lane 5 11, .lane 5 6, .lane 5 24]

private def rowSl225 : GSlots :=
  [(26472, .w64, .cnt 3), (26464, .w64, .cnt 2), (26456, .w64, .cnt 1), (26448, .w64, .cnt 0),
   (2032, .w128, .lane 5 7), (1840, .w128, .lane 5 17), (1808, .w128, .lane 5 22), (2256, .w128, .lane 5 1),
   (2192, .w128, .lane 5 2), (2336, .w128, .lane 5 3), (2496, .w128, .lane 5 9), (2352, .w128, .lane 5 5),
   (2240, .w128, .lane 5 10), (2512, .w128, .lane 5 4), (1696, .w128, .laneZip true 3 18 19), (1536, .w128, .laneZip false 3 18 19),
   (1712, .w128, .laneZip true 3 16 17), (1552, .w128, .laneZip false 3 16 17), (1728, .w128, .laneZip true 3 14 15), (1568, .w128, .laneZip false 3 14 15),
   (1744, .w128, .laneZip true 3 12 13), (1584, .w128, .laneZip false 3 12 13), (1760, .w128, .laneZip true 3 10 11), (1600, .w128, .laneZip false 3 10 11),
   (1776, .w128, .laneZip true 3 8 9), (1616, .w128, .laneZip false 3 8 9), (1792, .w128, .laneZip true 3 6 7), (1632, .w128, .laneZip false 3 6 7),
   (1232, .w128, .lane 3 16), (1264, .w128, .lane 3 10), (1968, .w128, .laneZip true 3 4 5), (2432, .w128, .lane 3 9),
   (1824, .w128, .lane 3 5), (2464, .w128, .lane 3 3), (1648, .w128, .laneZip false 3 4 5), (2160, .w128, .lane 3 23),
   (2480, .w128, .lane 3 24), (1328, .w128, .lane 3 21), (1984, .w128, .laneZip true 3 2 3), (1200, .w128, .lane 3 20),
   (1936, .w128, .lane 3 18), (2272, .w128, .lane 3 19), (1664, .w128, .laneZip false 3 2 3), (1888, .w128, .lane 3 17),
   (1952, .w128, .lane 3 14), (1920, .w128, .lane 3 12), (2064, .w128, .laneZip true 3 0 1), (2304, .w128, .lane 3 13),
   (1280, .w128, .lane 3 11), (1296, .w128, .lane 3 8), (1680, .w128, .laneZip false 3 0 1), (1904, .w128, .lane 3 6),
   (2288, .w128, .lane 3 7), (2320, .w128, .lane 3 22), (1216, .w128, .lane 3 0), (2208, .w128, .lane 3 15),
   (2528, .w128, .lane 3 2), (2544, .w128, .lane 3 4), (2224, .w128, .lane 3 1)] ++ rowSl90

private def gSlotsListEq : GSlots → GSlots → Bool
  | [], [] => true
  | (o1, w1, v1) :: r1, (o2, w2, v2) :: r2 => Nat.beq o1 o2 && w1 == w2 && v1 == v2 && gSlotsListEq r1 r2
  | _, _ => false

private theorem gSlotsListEq_sound : ∀ xs ys : GSlots, gSlotsListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (o1, w1, v1) :: r1, (o2, w2, v2) :: r2, h => by
      simp only [gSlotsListEq, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, hv⟩, hr⟩
      rw [gVal_eq_of_beq hv, gSlotsListEq_sound r1 r2 hr]

private def gCheckMasksTo173 (masks : List Nat) (fromBid : BlockId) (aFrom : List GVal) (slFrom : GSlots) (a173 : List GVal) (sl173 : GSlots) : Bool :=
  masks.all fun m => match gRunExpect (some (maskFn m)) 20 173 fromBid aFrom slFrom with
    | some (aM, slM) => (a173 == aM) && gSlotsSub sl173 slM | none => false

private theorem gCheckAll15To173_of_chunks {fromBid aFrom slFrom a173 sl173}
    (h0 : gCheckMasksTo173 [0, 1, 2, 3, 4] fromBid aFrom slFrom a173 sl173 = true)
    (h1 : gCheckMasksTo173 [5, 6, 7, 8, 9] fromBid aFrom slFrom a173 sl173 = true)
    (h2 : gCheckMasksTo173 [10, 11, 12, 13, 14] fromBid aFrom slFrom a173 sl173 = true) :
    gCheckAll15To173 fromBid aFrom slFrom a173 sl173 = true := by
  unfold gCheckAll15To173
  rw [show List.range 15 = [0, 1, 2, 3, 4] ++ ([5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14]) by rfl]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨h0, h1, h2⟩

private def rowA109 (r : Nat) : List GVal :=
  [.ro 19 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 28507, .ptr 0 28496, .ptr 0 34864, .val (.int .w64 (BitVec.ofNat 64 r)),
   .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64), .lane 3 1, .lane 3 0, .lane 3 11, .lane 3 10, .lane 3 14,
   .lane 3 23, .lane 3 24, .lane 3 7, .lane 3 12, .lane 3 16, .lane 3 19, .lane 3 8, .lane 3 18, .lane 3 9, .lane 3 22,
   .lane 3 21, .lane 3 20, .lane 3 15, .lane 3 17, .lane 3 13]

private def rowA119 (r : Nat) : List GVal :=
  [.ro 19 0, .ptr 0 28760, .ptr 0 4288, .ptr 0 28507, .ptr 0 28496, .ptr 0 34864, .lane 5 9, .lane 5 16,
   .val (.int .w64 (BitVec.ofNat 64 r)), .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64), .lane 5 8, .lane 5 0,
   .lane 5 22, .lane 5 1, .lane 5 17, .lane 5 14, .lane 5 2, .lane 5 10, .lane 5 24, .lane 5 18, .lane 5 23, .lane 5 19,
   .lane 5 20, .lane 5 11, .lane 5 21]

private def rowAMid (r : Nat) : List GVal :=
  [.val (.int .w64 (BitVec.ofNat 64 (r + 1))), .val (.int .w64 0#64), .ptr 0 30840, .ro 19 0, .ptr 0 28760, .ptr 0 4288,
   .ptr 0 28507, .ptr 0 28496, .ptr 0 34864, .lane 1 11, .lane 3 0, .lane 1 2, .val (.int .w64 (BitVec.ofNat 64 r)),
   .ptr 0 26448, .val (.int .w64 256#64), .val (.int .w64 544#64), .lane 3 1, .lane 1 9, .lane 1 10, .lane 3 20, .lane 1 6,
   .lane 1 3, .lane 5 18, .lane 5 2, .lane 5 11, .lane 3 17, .lane 3 16, .laneZip false 1 4 5, .lane 4 8, .lane 1 8,
   .lane 5 14, .lane 5 19, .lane 3 12, .laneZip false 1 6 7, .laneZip true 1 0 1, .lane 5 3, .laneZip false 1 8 9, .lane 1 5,
   .lane 3 18, .lane 1 4, .lane 5 17, .lane 1 7, .lane 5 11, .lane 3 2]

private def rowSl109 : GSlots := [(2464, .w128, .lane 3 3), (2528, .w128, .lane 3 2), (1824, .w128, .lane 3 5), (2544, .w128, .lane 3 4), (1904, .w128, .lane 3 6), (576, .w128, .lane 2 0), (704, .w128, .lane 2 7), (1424, .w128, .lane 2 9), (688, .w128, .lane 2 12), (672, .w128, .lane 2 11), (752, .w128, .lane 2 14), (1520, .w128, .lane 2 17), (656, .w128, .lane 2 6), (640, .w128, .lane 2 16), (624, .w128, .lane 2 15), (608, .w128, .lane 2 5), (592, .w128, .lane 2 10), (1408, .w128, .lane 2 8), (736, .w128, .lane 2 13), (720, .w128, .lane 2 18), (1536, .w128, .lane 2 19), (288, .w128, .lane 2 20), (1696, .w128, .lane 2 4), (1376, .w128, .lane 2 2), (1392, .w128, .lane 2 3), (1360, .w128, .lane 2 1), (2128, .w128, .lane 1 23), (2448, .w128, .lane 1 24), (1808, .w128, .lane 1 22), (1312, .w128, .lane 1 21), (1728, .w128, .lane 1 14), (1584, .w128, .lane 1 8), (1712, .w128, .lane 1 19), (1024, .w128, .lane 1 13), (1008, .w128, .lane 1 18), (992, .w128, .lane 1 12), (976, .w128, .lane 1 11), (960, .w128, .lane 1 17), (944, .w128, .lane 1 16), (928, .w128, .lane 1 10), (912, .w128, .lane 1 15), (848, .w128, .lane 1 3), (832, .w128, .lane 1 6), (816, .w128, .lane 1 2), (800, .w128, .lane 1 5), (784, .w128, .lane 1 20), (768, .w128, .lane 1 0), (1568, .w128, .lane 1 7), (1600, .w128, .lane 1 9), (1984, .w128, .lane 1 4), (1552, .w128, .lane 1 1), (1776, .w128, .lane 0 19), (1056, .w128, .lane 0 10), (1040, .w128, .lane 0 15), (2320, .w128, .lane 0 22), (1328, .w128, .lane 0 21), (1136, .w128, .lane 0 6), (896, .w128, .lane 0 20), (1792, .w128, .lane 0 4), (1664, .w128, .lane 0 9), (1168, .w128, .lane 0 14), (1648, .w128, .lane 0 8), (1760, .w128, .lane 0 13), (1152, .w128, .lane 0 12), (1104, .w128, .lane 0 17), (1088, .w128, .lane 0 5), (1072, .w128, .lane 0 16), (1120, .w128, .lane 0 11), (880, .w128, .lane 0 18), (864, .w128, .lane 0 0), (1744, .w128, .lane 0 7), (2176, .w128, .lane 0 3), (1616, .w128, .lane 0 1), (1632, .w128, .lane 0 2), (26448, .w128, .val (.v128 0#128)), (26464, .w128, .val (.v128 0#128)), (176, .w128, .val (.v128 73786976294838206464#128)), (192, .w128, .val (.v128 2032384#128)), (208, .w128, .val (.v128 2032128#128)), (224, .w128, .val (.v128 2031872#128)), (304, .w128, .val (.v128 340282366920938463463374607431751434495#128)), (336, .w128, .rhoDup 2), (320, .w128, .rhoDup 3), (368, .w128, .rhoDup 0), (352, .w128, .rhoDup 1), (256, .w64, .ptr 0 30587), (248, .w64, .ptr 0 28507), (264, .w64, .ptr 0 30840)]

private def rowSl119 : GSlots := [(2400, .w128, .lane 5 6), (2032, .w128, .lane 5 7), (1856, .w128, .lane 5 12), (2336, .w128, .lane 5 3), (2368, .w128, .lane 5 13), (2512, .w128, .lane 5 4), (2000, .w128, .lane 5 15), (2352, .w128, .lane 5 5), (416, .w128, .lane 4 0), (528, .w128, .lane 4 2), (1504, .w128, .lane 4 14), (1456, .w128, .lane 4 12), (560, .w128, .lane 4 13), (544, .w128, .lane 4 7), (512, .w128, .lane 4 11), (496, .w128, .lane 4 6), (1440, .w128, .lane 4 17), (1472, .w128, .lane 4 18), (1488, .w128, .lane 4 19), (272, .w128, .lane 4 20), (480, .w128, .lane 4 16), (464, .w128, .lane 4 15), (448, .w128, .lane 4 5), (432, .w128, .lane 4 10), (2064, .w128, .lane 4 9), (1680, .w128, .lane 4 3), (1968, .w128, .lane 4 8), (2096, .w128, .lane 4 4), (1344, .w128, .lane 4 1), (2320, .w128, .lane 3 22), (1920, .w128, .lane 3 12), (2224, .w128, .lane 3 1), (1216, .w128, .lane 3 0), (2160, .w128, .lane 3 23), (2480, .w128, .lane 3 24), (2432, .w128, .lane 3 9), (2272, .w128, .lane 3 19), (2304, .w128, .lane 3 13), (1936, .w128, .lane 3 18), (1280, .w128, .lane 3 11), (1264, .w128, .lane 3 10), (1328, .w128, .lane 3 21), (1952, .w128, .lane 3 14), (1296, .w128, .lane 3 8), (2288, .w128, .lane 3 7), (1888, .w128, .lane 3 17), (1232, .w128, .lane 3 16), (2208, .w128, .lane 3 15), (1200, .w128, .lane 3 20), (2464, .w128, .lane 3 3), (2528, .w128, .lane 3 2), (1824, .w128, .lane 3 5), (2544, .w128, .lane 3 4), (1904, .w128, .lane 3 6), (576, .w128, .lane 2 0), (704, .w128, .lane 2 7), (1424, .w128, .lane 2 9), (688, .w128, .lane 2 12), (672, .w128, .lane 2 11), (752, .w128, .lane 2 14), (1520, .w128, .lane 2 17), (656, .w128, .lane 2 6), (640, .w128, .lane 2 16), (624, .w128, .lane 2 15), (608, .w128, .lane 2 5), (592, .w128, .lane 2 10), (1408, .w128, .lane 2 8), (736, .w128, .lane 2 13), (720, .w128, .lane 2 18), (1536, .w128, .lane 2 19), (288, .w128, .lane 2 20), (1696, .w128, .lane 2 4), (1376, .w128, .lane 2 2), (1392, .w128, .lane 2 3), (1360, .w128, .lane 2 1), (1808, .w128, .lane 1 22), (1312, .w128, .lane 1 21), (1728, .w128, .lane 1 14), (1584, .w128, .lane 1 8), (1712, .w128, .lane 1 19), (1024, .w128, .lane 1 13), (1008, .w128, .lane 1 18), (992, .w128, .lane 1 12), (976, .w128, .lane 1 11), (960, .w128, .lane 1 17), (944, .w128, .lane 1 16), (928, .w128, .lane 1 10), (912, .w128, .lane 1 15), (848, .w128, .lane 1 3), (832, .w128, .lane 1 6), (816, .w128, .lane 1 2), (800, .w128, .lane 1 5), (784, .w128, .lane 1 20), (768, .w128, .lane 1 0), (1568, .w128, .lane 1 7), (1600, .w128, .lane 1 9), (1984, .w128, .lane 1 4), (1552, .w128, .lane 1 1), (1776, .w128, .lane 0 19), (1056, .w128, .lane 0 10), (1040, .w128, .lane 0 15), (1136, .w128, .lane 0 6), (896, .w128, .lane 0 20), (1792, .w128, .lane 0 4), (1664, .w128, .lane 0 9), (1168, .w128, .lane 0 14), (1648, .w128, .lane 0 8), (1760, .w128, .lane 0 13), (1152, .w128, .lane 0 12), (1104, .w128, .lane 0 17), (1088, .w128, .lane 0 5), (1072, .w128, .lane 0 16), (1120, .w128, .lane 0 11), (880, .w128, .lane 0 18), (864, .w128, .lane 0 0), (1744, .w128, .lane 0 7), (2176, .w128, .lane 0 3), (1616, .w128, .lane 0 1), (1632, .w128, .lane 0 2), (26448, .w128, .val (.v128 0#128)), (26464, .w128, .val (.v128 0#128)), (176, .w128, .val (.v128 73786976294838206464#128)), (192, .w128, .val (.v128 2032384#128)), (208, .w128, .val (.v128 2032128#128)), (224, .w128, .val (.v128 2031872#128)), (304, .w128, .val (.v128 340282366920938463463374607431751434495#128)), (336, .w128, .rhoDup 2), (320, .w128, .rhoDup 3), (368, .w128, .rhoDup 0), (352, .w128, .rhoDup 1), (256, .w64, .ptr 0 30587), (248, .w64, .ptr 0 28507), (264, .w64, .ptr 0 30840)]

private def rowSlMid : GSlots := [(31584, .w128, .laneZip false 1 0 1), (31600, .w128, .laneZip false 1 2 3), (31576, .w64, .lane64 true 3 20), (31560, .w128, .laneZip true 3 18 19), (31544, .w128, .laneZip true 3 16 17), (31528, .w128, .laneZip true 3 14 15), (31512, .w128, .laneZip true 3 12 13), (31072, .w64, .lane64 false 3 20), (31496, .w128, .laneZip true 3 10 11), (31480, .w128, .laneZip true 3 8 9), (31464, .w128, .laneZip true 3 6 7), (31448, .w128, .laneZip true 3 4 5), (31432, .w128, .laneZip true 3 2 3), (31416, .w128, .laneZip true 3 0 1), (31408, .w64, .lane64 true 2 20), (31392, .w128, .laneZip true 2 18 19), (30904, .w64, .lane64 false 2 20), (31376, .w128, .laneZip true 2 16 17), (31360, .w128, .laneZip true 2 14 15), (31344, .w128, .laneZip true 2 12 13), (31328, .w128, .laneZip true 2 10 11), (31296, .w128, .laneZip true 2 6 7), (31280, .w128, .laneZip true 2 4 5), (31312, .w128, .laneZip true 2 8 9), (31264, .w128, .laneZip true 2 2 3), (31248, .w128, .laneZip true 2 0 1), (31224, .w128, .laneZip true 0 18 19), (31208, .w128, .laneZip true 0 16 17), (31192, .w128, .laneZip true 0 14 15), (31176, .w128, .laneZip true 0 12 13), (31160, .w128, .laneZip true 0 10 11), (31144, .w128, .laneZip true 0 8 9), (31128, .w128, .laneZip true 0 6 7), (31112, .w128, .laneZip true 0 4 5), (31096, .w128, .laneZip true 0 2 3), (31080, .w128, .laneZip true 0 0 1), (31056, .w128, .laneZip false 3 18 19), (31040, .w128, .laneZip false 3 16 17), (31024, .w128, .laneZip false 3 14 15), (31008, .w128, .laneZip false 3 12 13), (30992, .w128, .laneZip false 3 10 11), (30976, .w128, .laneZip false 3 8 9), (30960, .w128, .laneZip false 3 6 7), (30944, .w128, .laneZip false 3 4 5), (2192, .w128, .lane 5 2), (30928, .w128, .laneZip false 3 2 3), (30912, .w128, .laneZip false 3 0 1), (30888, .w128, .laneZip false 2 18 19), (30872, .w128, .laneZip false 2 16 17), (1184, .w128, .lane 5 20), (2416, .w128, .lane 5 14), (30856, .w128, .laneZip false 2 14 15), (30840, .w128, .laneZip false 2 12 13), (2048, .w128, .lane 5 8), (30824, .w128, .laneZip false 2 10 11), (30808, .w128, .laneZip false 2 8 9), (2448, .w128, .lane 5 24), (30792, .w128, .laneZip false 2 6 7), (30776, .w128, .laneZip false 2 4 5), (2256, .w128, .lane 5 1), (1872, .w128, .lane 5 18), (2384, .w128, .lane 5 19), (30760, .w128, .laneZip false 2 2 3), (2016, .w128, .lane 5 16), (30744, .w128, .laneZip false 2 0 1), (2128, .w128, .lane 5 23), (30720, .w128, .laneZip false 0 18 19), (30704, .w128, .laneZip false 0 16 17), (2240, .w128, .lane 5 10), (30688, .w128, .laneZip false 0 14 15), (1312, .w128, .lane 5 21), (2496, .w128, .lane 5 9), (30672, .w128, .laneZip false 0 12 13), (30656, .w128, .laneZip false 0 10 11), (30640, .w128, .laneZip false 0 8 9), (30624, .w128, .laneZip false 0 6 7), (30608, .w128, .laneZip false 0 4 5), (30592, .w128, .laneZip false 0 2 3), (30576, .w128, .laneZip false 0 0 1), (1840, .w128, .lane 5 17), (1248, .w128, .lane 5 0), (1808, .w128, .lane 5 22), (2400, .w128, .lane 5 6), (2032, .w128, .lane 5 7), (1856, .w128, .lane 5 12), (2336, .w128, .lane 5 3), (2368, .w128, .lane 5 13), (2512, .w128, .lane 5 4), (2000, .w128, .lane 5 15), (2352, .w128, .lane 5 5), (416, .w128, .lane 4 0), (528, .w128, .lane 4 2), (1504, .w128, .lane 4 14), (1456, .w128, .lane 4 12), (560, .w128, .lane 4 13), (544, .w128, .lane 4 7), (512, .w128, .lane 4 11), (496, .w128, .lane 4 6), (1440, .w128, .lane 4 17), (1472, .w128, .lane 4 18), (1488, .w128, .lane 4 19), (272, .w128, .lane 4 20), (480, .w128, .lane 4 16), (464, .w128, .lane 4 15), (448, .w128, .lane 4 5), (432, .w128, .lane 4 10), (2064, .w128, .lane 4 9), (1680, .w128, .lane 4 3), (1968, .w128, .lane 4 8), (2096, .w128, .lane 4 4), (1344, .w128, .lane 4 1), (2320, .w128, .lane 3 22), (1920, .w128, .lane 3 12), (2224, .w128, .lane 3 1), (1216, .w128, .lane 3 0), (2160, .w128, .lane 3 23), (2480, .w128, .lane 3 24), (2432, .w128, .lane 3 9), (2272, .w128, .lane 3 19), (2304, .w128, .lane 3 13), (1936, .w128, .lane 3 18), (1280, .w128, .lane 3 11), (1264, .w128, .lane 3 10), (1328, .w128, .lane 3 21), (1952, .w128, .lane 3 14), (1296, .w128, .lane 3 8), (2288, .w128, .lane 3 7), (1888, .w128, .lane 3 17), (1232, .w128, .lane 3 16), (2208, .w128, .lane 3 15), (1200, .w128, .lane 3 20), (2464, .w128, .lane 3 3), (2528, .w128, .lane 3 2), (1824, .w128, .lane 3 5), (2544, .w128, .lane 3 4), (1904, .w128, .lane 3 6), (576, .w128, .lane 2 0), (704, .w128, .lane 2 7), (1424, .w128, .lane 2 9), (688, .w128, .lane 2 12), (672, .w128, .lane 2 11), (752, .w128, .lane 2 14), (1520, .w128, .lane 2 17), (656, .w128, .lane 2 6), (640, .w128, .lane 2 16), (624, .w128, .lane 2 15), (608, .w128, .lane 2 5), (592, .w128, .lane 2 10), (1408, .w128, .lane 2 8), (736, .w128, .lane 2 13), (720, .w128, .lane 2 18), (1536, .w128, .lane 2 19), (288, .w128, .lane 2 20), (1696, .w128, .lane 2 4), (1376, .w128, .lane 2 2), (1392, .w128, .lane 2 3), (1360, .w128, .lane 2 1), (1728, .w128, .lane 1 14), (1584, .w128, .lane 1 8), (1712, .w128, .lane 1 19), (1024, .w128, .lane 1 13), (1008, .w128, .lane 1 18), (992, .w128, .lane 1 12), (976, .w128, .lane 1 11), (960, .w128, .lane 1 17), (944, .w128, .lane 1 16), (928, .w128, .lane 1 10), (912, .w128, .lane 1 15), (848, .w128, .lane 1 3), (832, .w128, .lane 1 6), (816, .w128, .lane 1 2), (800, .w128, .lane 1 5), (784, .w128, .lane 1 20), (768, .w128, .lane 1 0), (1568, .w128, .lane 1 7), (1600, .w128, .lane 1 9), (1984, .w128, .lane 1 4), (1552, .w128, .lane 1 1), (1776, .w128, .lane 0 19), (1056, .w128, .lane 0 10), (1040, .w128, .lane 0 15), (1136, .w128, .lane 0 6), (896, .w128, .lane 0 20), (1792, .w128, .lane 0 4), (1664, .w128, .lane 0 9), (1168, .w128, .lane 0 14), (1648, .w128, .lane 0 8), (1760, .w128, .lane 0 13), (1152, .w128, .lane 0 12), (1104, .w128, .lane 0 17), (1088, .w128, .lane 0 5), (1072, .w128, .lane 0 16), (1120, .w128, .lane 0 11), (880, .w128, .lane 0 18), (864, .w128, .lane 0 0), (1744, .w128, .lane 0 7), (2176, .w128, .lane 0 3), (1616, .w128, .lane 0 1), (1632, .w128, .lane 0 2), (26448, .w128, .val (.v128 0#128)), (26464, .w128, .val (.v128 0#128)), (176, .w128, .val (.v128 73786976294838206464#128)), (192, .w128, .val (.v128 2032384#128)), (208, .w128, .val (.v128 2032128#128)), (224, .w128, .val (.v128 2031872#128)), (304, .w128, .val (.v128 340282366920938463463374607431751434495#128)), (336, .w128, .rhoDup 2), (320, .w128, .rhoDup 3), (368, .w128, .rhoDup 0), (352, .w128, .rhoDup 1), (256, .w64, .ptr 0 30587), (248, .w64, .ptr 0 28507), (264, .w64, .ptr 0 30840)]

private def gCheckOptEq (o : Option (List GVal × GSlots)) (expA : List GVal) (expSl : GSlots) : Bool :=
  match o with | some (a, sl) => (a == expA) && gSlotsListEq sl expSl | none => false

private theorem gCheckOptEq_spec {o : Option (List GVal × GSlots)} {expA : List GVal} {expSl : GSlots}
    (h : gCheckOptEq o expA expSl = true) : o = some (expA, expSl) := by
  cases o with
  | none => cases h
  | some p =>
      rcases p with ⟨a, sl⟩; simp only [gCheckOptEq, Bool.and_eq_true] at h
      rw [gValList_eq_of_beq h.1, gSlotsListEq_sound sl expSl h.2]

private def checkRowMainBody (r : Nat) : Bool :=
  gCheckOptEq (gRunRowMain r (rowA90 r) rowSl90) (rowA166 r) rowSl166

private theorem checkRowMainBody_of_4 (r : Nat)
    (h0 : gCheckOptEq (gRunRowMainP0 r (rowA90 r) rowSl90) (rowA109 r) rowSl109 = true)
    (h1 : gCheckOptEq (gRunRowMainP1 (rowA109 r) rowSl109) (rowA119 r) rowSl119 = true)
    (h2 : gCheckOptEq (gRunExpect none 10 123 119 (rowA119 r) rowSl119) (rowAMid r) rowSlMid = true)
    (h3 : gCheckOptEq (gRunRowMainP3 (rowAMid r) rowSlMid) (rowA166 r) rowSl166 = true) :
    checkRowMainBody r = true := by
  unfold checkRowMainBody gRunRowMain
  simp only [bind, Option.bind, gCheckOptEq_spec h0, gCheckOptEq_spec h1, gCheckOptEq_spec h2]
  exact h3

private def checkRowRefillBody (r : Nat) : Bool :=
  gCheckOptEq (gRunRefillBody (rowA173 r) rowSl173) (rowA225 r) rowSl225

private theorem checkRowMain_of_parts (r : Nat)
    (hB : checkRowMainBody r = true)
    (h0 : gCheckMasksTo173 [0, 1, 2, 3, 4] 166 (rowA166 r) rowSl166 (rowA173 r) rowSl173 = true)
    (h1 : gCheckMasksTo173 [5, 6, 7, 8, 9] 166 (rowA166 r) rowSl166 (rowA173 r) rowSl173 = true)
    (h2 : gCheckMasksTo173 [10, 11, 12, 13, 14] 166 (rowA166 r) rowSl166 (rowA173 r) rowSl173 = true)
    (hD : (if r < 3 then gCheckDoneTo90 166 (rowA166 r) rowSl166 (rowA90 (r + 1)) rowSl90 else true) = true) :
    checkRowMain r = true := by
  unfold checkRowMain; rw [gCheckOptEq_spec hB]
  simp [gCheckAll15To173_of_chunks h0 h1 h2, hD]

private theorem checkRowRefill_of_parts (r : Nat)
    (hB : checkRowRefillBody r = true)
    (h0 : gCheckMasksTo173 [0, 1, 2, 3, 4] 225 (rowA225 r) rowSl225 (rowA173 r) rowSl173 = true)
    (h1 : gCheckMasksTo173 [5, 6, 7, 8, 9] 225 (rowA225 r) rowSl225 (rowA173 r) rowSl173 = true)
    (h2 : gCheckMasksTo173 [10, 11, 12, 13, 14] 225 (rowA225 r) rowSl225 (rowA173 r) rowSl173 = true)
    (hD : (if r < 3 then gCheckDoneTo90 225 (rowA225 r) rowSl225 (rowA90 (r + 1)) rowSl90 else true) = true) :
    checkRowRefill r = true := by
  unfold checkRowRefill; rw [gCheckOptEq_spec hB]
  simp [gCheckAll15To173_of_chunks h0 h1 h2, hD]

private theorem b88_to_90_ok : checkB88To90 = true := by decide +kernel
private theorem row0_main_p0_ok : gCheckOptEq (gRunRowMainP0 0 (rowA90 0) rowSl90) (rowA109 0) rowSl109 = true := by decide +kernel
private theorem row0_main_p1_ok : gCheckOptEq (gRunRowMainP1 (rowA109 0) rowSl109) (rowA119 0) rowSl119 = true := by decide +kernel
private theorem row0_main_p2_ok : gCheckOptEq (gRunExpect none 10 123 119 (rowA119 0) rowSl119) (rowAMid 0) rowSlMid = true := by decide +kernel
private theorem row0_main_p3_ok : gCheckOptEq (gRunRowMainP3 (rowAMid 0) rowSlMid) (rowA166 0) rowSl166 = true := by decide +kernel
private theorem row0_main_body_ok : checkRowMainBody 0 = true := checkRowMainBody_of_4 0 row0_main_p0_ok row0_main_p1_ok row0_main_p2_ok row0_main_p3_ok
private theorem row0_main_m0_ok : gCheckMasksTo173 [0, 1, 2, 3, 4] 166 (rowA166 0) rowSl166 (rowA173 0) rowSl173 = true := by decide +kernel
private theorem row0_main_m1_ok : gCheckMasksTo173 [5, 6, 7, 8, 9] 166 (rowA166 0) rowSl166 (rowA173 0) rowSl173 = true := by decide +kernel
private theorem row0_main_m2_ok : gCheckMasksTo173 [10, 11, 12, 13, 14] 166 (rowA166 0) rowSl166 (rowA173 0) rowSl173 = true := by decide +kernel
private theorem row0_main_done_ok : gCheckDoneTo90 166 (rowA166 0) rowSl166 (rowA90 1) rowSl90 = true := by decide +kernel
private theorem row0_main_ok : checkRowMain 0 = true := checkRowMain_of_parts 0 row0_main_body_ok row0_main_m0_ok row0_main_m1_ok row0_main_m2_ok (by simp only [show (0 : Nat) < 3 by decide, ↓reduceIte]; exact row0_main_done_ok)

private theorem row1_main_p0_ok : gCheckOptEq (gRunRowMainP0 1 (rowA90 1) rowSl90) (rowA109 1) rowSl109 = true := by decide +kernel
private theorem row1_main_p1_ok : gCheckOptEq (gRunRowMainP1 (rowA109 1) rowSl109) (rowA119 1) rowSl119 = true := by decide +kernel
private theorem row1_main_p2_ok : gCheckOptEq (gRunExpect none 10 123 119 (rowA119 1) rowSl119) (rowAMid 1) rowSlMid = true := by decide +kernel
private theorem row1_main_p3_ok : gCheckOptEq (gRunRowMainP3 (rowAMid 1) rowSlMid) (rowA166 1) rowSl166 = true := by decide +kernel
private theorem row1_main_body_ok : checkRowMainBody 1 = true := checkRowMainBody_of_4 1 row1_main_p0_ok row1_main_p1_ok row1_main_p2_ok row1_main_p3_ok
private theorem row1_main_m0_ok : gCheckMasksTo173 [0, 1, 2, 3, 4] 166 (rowA166 1) rowSl166 (rowA173 1) rowSl173 = true := by decide +kernel
private theorem row1_main_m1_ok : gCheckMasksTo173 [5, 6, 7, 8, 9] 166 (rowA166 1) rowSl166 (rowA173 1) rowSl173 = true := by decide +kernel
private theorem row1_main_m2_ok : gCheckMasksTo173 [10, 11, 12, 13, 14] 166 (rowA166 1) rowSl166 (rowA173 1) rowSl173 = true := by decide +kernel
private theorem row1_main_done_ok : gCheckDoneTo90 166 (rowA166 1) rowSl166 (rowA90 2) rowSl90 = true := by decide +kernel
private theorem row1_main_ok : checkRowMain 1 = true := checkRowMain_of_parts 1 row1_main_body_ok row1_main_m0_ok row1_main_m1_ok row1_main_m2_ok (by simp only [show (1 : Nat) < 3 by decide, ↓reduceIte]; exact row1_main_done_ok)

private theorem row2_main_p0_ok : gCheckOptEq (gRunRowMainP0 2 (rowA90 2) rowSl90) (rowA109 2) rowSl109 = true := by decide +kernel
private theorem row2_main_p1_ok : gCheckOptEq (gRunRowMainP1 (rowA109 2) rowSl109) (rowA119 2) rowSl119 = true := by decide +kernel
private theorem row2_main_p2_ok : gCheckOptEq (gRunExpect none 10 123 119 (rowA119 2) rowSl119) (rowAMid 2) rowSlMid = true := by decide +kernel
private theorem row2_main_p3_ok : gCheckOptEq (gRunRowMainP3 (rowAMid 2) rowSlMid) (rowA166 2) rowSl166 = true := by decide +kernel
private theorem row2_main_body_ok : checkRowMainBody 2 = true := checkRowMainBody_of_4 2 row2_main_p0_ok row2_main_p1_ok row2_main_p2_ok row2_main_p3_ok
private theorem row2_main_m0_ok : gCheckMasksTo173 [0, 1, 2, 3, 4] 166 (rowA166 2) rowSl166 (rowA173 2) rowSl173 = true := by decide +kernel
private theorem row2_main_m1_ok : gCheckMasksTo173 [5, 6, 7, 8, 9] 166 (rowA166 2) rowSl166 (rowA173 2) rowSl173 = true := by decide +kernel
private theorem row2_main_m2_ok : gCheckMasksTo173 [10, 11, 12, 13, 14] 166 (rowA166 2) rowSl166 (rowA173 2) rowSl173 = true := by decide +kernel
private theorem row2_main_done_ok : gCheckDoneTo90 166 (rowA166 2) rowSl166 (rowA90 3) rowSl90 = true := by decide +kernel
private theorem row2_main_ok : checkRowMain 2 = true := checkRowMain_of_parts 2 row2_main_body_ok row2_main_m0_ok row2_main_m1_ok row2_main_m2_ok (by simp only [show (2 : Nat) < 3 by decide, ↓reduceIte]; exact row2_main_done_ok)

private theorem row3_main_p0_ok : gCheckOptEq (gRunRowMainP0 3 (rowA90 3) rowSl90) (rowA109 3) rowSl109 = true := by decide +kernel
private theorem row3_main_p1_ok : gCheckOptEq (gRunRowMainP1 (rowA109 3) rowSl109) (rowA119 3) rowSl119 = true := by decide +kernel
private theorem row3_main_p2_ok : gCheckOptEq (gRunExpect none 10 123 119 (rowA119 3) rowSl119) (rowAMid 3) rowSlMid = true := by decide +kernel
private theorem row3_main_p3_ok : gCheckOptEq (gRunRowMainP3 (rowAMid 3) rowSlMid) (rowA166 3) rowSl166 = true := by decide +kernel
private theorem row3_main_body_ok : checkRowMainBody 3 = true := checkRowMainBody_of_4 3 row3_main_p0_ok row3_main_p1_ok row3_main_p2_ok row3_main_p3_ok
private theorem row3_main_m0_ok : gCheckMasksTo173 [0, 1, 2, 3, 4] 166 (rowA166 3) rowSl166 (rowA173 3) rowSl173 = true := by decide +kernel
private theorem row3_main_m1_ok : gCheckMasksTo173 [5, 6, 7, 8, 9] 166 (rowA166 3) rowSl166 (rowA173 3) rowSl173 = true := by decide +kernel
private theorem row3_main_m2_ok : gCheckMasksTo173 [10, 11, 12, 13, 14] 166 (rowA166 3) rowSl166 (rowA173 3) rowSl173 = true := by decide +kernel
private theorem row3_main_ok : checkRowMain 3 = true := checkRowMain_of_parts 3 row3_main_body_ok row3_main_m0_ok row3_main_m1_ok row3_main_m2_ok rfl

private theorem row0_refill_body_ok : checkRowRefillBody 0 = true := by decide +kernel
private theorem row0_refill_m0_ok : gCheckMasksTo173 [0, 1, 2, 3, 4] 225 (rowA225 0) rowSl225 (rowA173 0) rowSl173 = true := by decide +kernel
private theorem row0_refill_m1_ok : gCheckMasksTo173 [5, 6, 7, 8, 9] 225 (rowA225 0) rowSl225 (rowA173 0) rowSl173 = true := by decide +kernel
private theorem row0_refill_m2_ok : gCheckMasksTo173 [10, 11, 12, 13, 14] 225 (rowA225 0) rowSl225 (rowA173 0) rowSl173 = true := by decide +kernel
private theorem row0_refill_done_ok : gCheckDoneTo90 225 (rowA225 0) rowSl225 (rowA90 1) rowSl90 = true := by decide +kernel
private theorem row0_refill_ok : checkRowRefill 0 = true := checkRowRefill_of_parts 0 row0_refill_body_ok row0_refill_m0_ok row0_refill_m1_ok row0_refill_m2_ok (by simp only [show (0 : Nat) < 3 by decide, ↓reduceIte]; exact row0_refill_done_ok)

private theorem row1_refill_body_ok : checkRowRefillBody 1 = true := by decide +kernel
private theorem row1_refill_m0_ok : gCheckMasksTo173 [0, 1, 2, 3, 4] 225 (rowA225 1) rowSl225 (rowA173 1) rowSl173 = true := by decide +kernel
private theorem row1_refill_m1_ok : gCheckMasksTo173 [5, 6, 7, 8, 9] 225 (rowA225 1) rowSl225 (rowA173 1) rowSl173 = true := by decide +kernel
private theorem row1_refill_m2_ok : gCheckMasksTo173 [10, 11, 12, 13, 14] 225 (rowA225 1) rowSl225 (rowA173 1) rowSl173 = true := by decide +kernel
private theorem row1_refill_done_ok : gCheckDoneTo90 225 (rowA225 1) rowSl225 (rowA90 2) rowSl90 = true := by decide +kernel
private theorem row1_refill_ok : checkRowRefill 1 = true := checkRowRefill_of_parts 1 row1_refill_body_ok row1_refill_m0_ok row1_refill_m1_ok row1_refill_m2_ok (by simp only [show (1 : Nat) < 3 by decide, ↓reduceIte]; exact row1_refill_done_ok)

private theorem row2_refill_body_ok : checkRowRefillBody 2 = true := by decide +kernel
private theorem row2_refill_m0_ok : gCheckMasksTo173 [0, 1, 2, 3, 4] 225 (rowA225 2) rowSl225 (rowA173 2) rowSl173 = true := by decide +kernel
private theorem row2_refill_m1_ok : gCheckMasksTo173 [5, 6, 7, 8, 9] 225 (rowA225 2) rowSl225 (rowA173 2) rowSl173 = true := by decide +kernel
private theorem row2_refill_m2_ok : gCheckMasksTo173 [10, 11, 12, 13, 14] 225 (rowA225 2) rowSl225 (rowA173 2) rowSl173 = true := by decide +kernel
private theorem row2_refill_done_ok : gCheckDoneTo90 225 (rowA225 2) rowSl225 (rowA90 3) rowSl90 = true := by decide +kernel
private theorem row2_refill_ok : checkRowRefill 2 = true := checkRowRefill_of_parts 2 row2_refill_body_ok row2_refill_m0_ok row2_refill_m1_ok row2_refill_m2_ok (by simp only [show (2 : Nat) < 3 by decide, ↓reduceIte]; exact row2_refill_done_ok)

private theorem row3_refill_body_ok : checkRowRefillBody 3 = true := by decide +kernel
private theorem row3_refill_m0_ok : gCheckMasksTo173 [0, 1, 2, 3, 4] 225 (rowA225 3) rowSl225 (rowA173 3) rowSl173 = true := by decide +kernel
private theorem row3_refill_m1_ok : gCheckMasksTo173 [5, 6, 7, 8, 9] 225 (rowA225 3) rowSl225 (rowA173 3) rowSl173 = true := by decide +kernel
private theorem row3_refill_m2_ok : gCheckMasksTo173 [10, 11, 12, 13, 14] 225 (rowA225 3) rowSl225 (rowA173 3) rowSl173 = true := by decide +kernel
private theorem row3_refill_ok : checkRowRefill 3 = true := checkRowRefill_of_parts 3 row3_refill_body_ok row3_refill_m0_ok row3_refill_m1_ok row3_refill_m2_ok rfl

private theorem gStepRunKeccak_sound {ctx : GCtx} {ab : AllocaId → BitVec 64} {dqSk : Dfrac} {skBs : List (BitVec 8)}
    {jump : BlockId → List Val → SepProp} (hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx ctx.pl) ab jump b vs ⊢ jump b vs)
    (hAb0 : ab 0 = ctx.ab0) (hAlign : ctx.ab0.toNat % 16 = 0) (hAbBound : ctx.ab0.toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : ctx.skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (hRho : ctx.rho = (skBs.drop 3072).take 32) (hCnts : ∀ j < 4, ctx.cnts j ≤ 272)
    {bid kBid exitBid : BlockId} (kcfg : KeccakLoopCfg)
    (hchk : checkKeccak24Flat mlkemV5KyberDec_l1 kBid exitBid 34800 kcfg 8 = true) (hNd : gPassIndicesNodup kcfg.params [] = true)
    (checkLane : Nat → GVal → Bool) (outPair : Nat) (s0 s1 : KeccakState)
    (hLane : ∀ k gv v, k < 25 → checkLane k gv = true → gv.Matches ctx v → v = .v128 (KeccakNeonDefs.dualLane s0 s1 k))
    {a0 a1 a2 : List GVal} {sl0 sl1 sl2 : GSlots} (F : SepProp)
    (hRun : gRunExpect none 20 kBid bid a0 sl0 = some (a1, sl1)) (hK : gStepKeccak checkLane outPair kcfg a1 sl1 = some (a2, sl2))
    (hCont : ∀ (args' : List Val) (stack' : List (BitVec 8)),
      let ctx' := { ctx with st := updatePair ctx.st outPair (keccakF1600 s0) (keccakF1600 s1) }
      stack'.length = 34800 → List.Forall₂ (GVal.Matches ctx') a2 args' → GSlotsMatches ctx' stack' sl2 →
      (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack' ∗ ptsTo ctx.skPtr dqSk skBs ∗ F) ⊢ jump exitBid args')
    {args0 : List Val} {stack0 : List (BitVec 8)} (hLen0 : stack0.length = 34800)
    (hArgs0 : List.Forall₂ (GVal.Matches ctx) a0 args0) (hSl0 : GSlotsMatches ctx stack0 sl0) :
    (Kyber1024LoadedCtx ctx.pl ∗ ptsTo ctx.ab0 .full stack0 ∗ ptsTo ctx.skPtr dqSk skBs ∗ F) ⊢ jump bid args0 := by
  unfold gStepKeccak at hK; dsimp only at hK; split at hK; swap; · cases hK
  rename_i hC; simp only [Option.some.injEq, Prod.mk.injEq] at hK; rcases hK with ⟨rfl, rfl⟩; simp only [Bool.and_eq_true] at hC
  exact gRun_sound (ctx := ctx) hStepJ hAb0 hAlign hAbBound hSkBound hSkLen hRho hCnts none (fun _ h => nomatch h)
    20 kBid bid kBid a0 a1 sl0 sl1 F (gRunExpect_to_gRun hRun)
    (fun args1 stack1 hLen1 hArgs1 hSl1 => gKeccak_sound (ctx := ctx) hStepJ hAb0 kcfg hchk hNd checkLane outPair s0 s1 hLane
      a1 sl1 (ptsTo ctx.skPtr dqSk skBs ∗ F) hC.1.1 hC.1.2 hC.2 hCont args1 stack1 hLen1 hArgs1 hSl1)
    args0 stack0 hLen0 hArgs0 hSl0

private theorem step_row_to_b166 {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {skPtr : BitVec 64} {dqSk : Dfrac} {skBs : List (BitVec 8)}
    {jump : BlockId → List Val → SepProp} (hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    (hAlign : (ab 0).toNat % 16 = 0) (hAbBound : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (r : Nat) (a90 a166 : List GVal) (sl90 sl166 : GSlots) (F : SepProp) (hMain : gRunRowMain r a90 sl90 = some (a166, sl166))
    (hCont : ∀ (cnts : Nat → Nat) (args166 : List Val) (stack166 : List (BitVec 8)),
      stack166.length = 34800 → (∀ j < 4, cnts j ≤ 272) →
      (∀ j < 4, min 256 (cnts j) = min 256 (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed34 ((skBs.drop 3072).take 32) r j) 3)).length) →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r 0) cnts)) a166 args166 →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r 0) cnts) stack166 sl166 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack166 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ jump 166 args166) :
    ∀ (args90 : List Val) (stack90 : List (BitVec 8)) (st0 : Nat → KeccakState) (cnts0 : Nat → Nat),
      stack90.length = 34800 → (∀ j < 4, cnts0 j = 0) →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs st0 cnts0)) a90 args90 →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs st0 cnts0) stack90 sl90 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack90 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ jump 90 args90 := by
  intro args90 stack90 st0 cnts0 hLen90 hCnt0 hArgs90 hSl90
  let rho := (skBs.drop 3072).take 32; let ctx0 := mkGCtx pl (ab 0) skPtr skBs st0 cnts0
  have hRhoLen : rho.length = 32 := by simp [rho, hSkLen]
  have hCntLe0 : ∀ j < 4, cnts0 j ≤ 272 := fun j hj => by rw [hCnt0 j hj]; omega
  unfold gRunRowMain at hMain; simp only [bind] at hMain
  rcases Option.bind_eq_some_iff.mp hMain with ⟨⟨a109, sl109⟩, hP0, hMain⟩
  rcases Option.bind_eq_some_iff.mp hMain with ⟨⟨a119, sl119⟩, hP1, hMain⟩
  rcases Option.bind_eq_some_iff.mp hMain with ⟨⟨a123, sl123⟩, h119, hP3⟩
  unfold gRunRowMainP0 at hP0; simp only [bind] at hP0
  rcases Option.bind_eq_some_iff.mp hP0 with ⟨⟨a91, sl91⟩, h90, hP0⟩
  rcases Option.bind_eq_some_iff.mp hP0 with ⟨⟨a95, sl95⟩, hk1, hP0⟩
  rcases Option.bind_eq_some_iff.mp hP0 with ⟨⟨a96, sl96⟩, h95, hP0⟩
  rcases Option.bind_eq_some_iff.mp hP0 with ⟨⟨a99, sl99⟩, hk2, hP0⟩
  rcases Option.bind_eq_some_iff.mp hP0 with ⟨⟨a100, sl100⟩, h99, hP0⟩
  rcases Option.bind_eq_some_iff.mp hP0 with ⟨⟨a104, sl104⟩, hk3, hP0⟩
  rcases Option.bind_eq_some_iff.mp hP0 with ⟨⟨a105, sl105⟩, h104, hk4⟩
  unfold gRunRowMainP1 at hP1; simp only [bind] at hP1
  rcases Option.bind_eq_some_iff.mp hP1 with ⟨⟨a110, sl110⟩, h109, hP1⟩
  rcases Option.bind_eq_some_iff.mp hP1 with ⟨⟨a114, sl114⟩, hk5, hP1⟩
  rcases Option.bind_eq_some_iff.mp hP1 with ⟨⟨a115, sl115⟩, h114, hk6⟩
  unfold gRunRowMainP3 at hP3; simp only [bind] at hP3
  rcases Option.bind_eq_some_iff.mp hP3 with ⟨⟨a128, sl128⟩, h123, hEnd⟩
  split at hEnd; swap; · cases hEnd
  rename_i hEndC; simp only [Option.some.injEq, Prod.mk.injEq] at hEnd; rcases hEnd with ⟨rfl, rfl⟩
  simp only [Bool.and_eq_true] at hEndC; rcases hEndC with ⟨⟨hBlk12, hRejEntry⟩, hKeepA166⟩
  have hAbs : ∀ j, keccakF1600 (shake128InitState rho (BitVec.ofNat 8 r) (BitVec.ofNat 8 j)) = rowAbsSt rho r j := fun j =>
    (keccakAbsorb_shake128InitState hRhoLen _ _).symm
  have hLM : ∀ {ctx : GCtx} {s0 s1 : KeccakState} (p : Nat), ctx.st (2 * p) = s0 → ctx.st (2 * p + 1) = s1 →
      ∀ (k : Nat) (gv : GVal) (v : Val), k < 25 → (gv == .lane p k) = true → gv.Matches ctx v →
      v = .v128 (KeccakNeonDefs.dualLane s0 s1 k) := fun _ h0 h1 _ _ _ _ hC hM => by rw [gVal_eq_of_beq hC] at hM; rw [← h0, ← h1]; exact hM
  have hRho0 : ctx0.rho = rho := rfl
  refine gStepRunKeccak_sound (ctx := ctx0) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe0 k1Cfg k1_check k1_nd_ok _ 0
    (shake128InitState rho (BitVec.ofNat 8 r) (BitVec.ofNat 8 0)) (shake128InitState rho (BitVec.ofNat 8 r) (BitVec.ofNat 8 1))
    (fun _ _ _ hk hC hM => by have h := gValIsInitLane_sound hk hC hM; rw [hRho0] at h; exact h) F h90 hk1 ?_ hLen90 hArgs90 hSl90
  intro args95 stack95 ctx1 hLen95 hArgs95 hSl95
  have hRho1 : ctx1.rho = rho := rfl
  refine gStepRunKeccak_sound (ctx := ctx1) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe0 k2Cfg k2_check k2_nd_ok _ 1
    (shake128InitState rho (BitVec.ofNat 8 r) (BitVec.ofNat 8 2)) (shake128InitState rho (BitVec.ofNat 8 r) (BitVec.ofNat 8 3))
    (fun _ _ _ hk hC hM => by have h := gValIsInitLane_sound hk hC hM; rw [hRho1] at h; exact h) F h95 hk2 ?_ hLen95 hArgs95 hSl95
  intro args99 stack99 ctx2 hLen99 hArgs99 hSl99
  refine gStepRunKeccak_sound (ctx := ctx2) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe0 k3Cfg k3_check k3_nd_ok _ 2
    (rowAbsSt rho r 0) (rowAbsSt rho r 1) (hLM 0 (hAbs 0) (hAbs 1)) F h99 hk3 ?_ hLen99 hArgs99 hSl99
  intro args104 stack104 ctx3 hLen104 hArgs104 hSl104
  refine gStepRunKeccak_sound (ctx := ctx3) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe0 k4Cfg k4_check k4_nd_ok _ 3
    (keccakF1600 (rowAbsSt rho r 0)) (keccakF1600 (rowAbsSt rho r 1)) (hLM 2 rfl rfl) F h104 hk4 ?_ hLen104 hArgs104 hSl104
  intro args109 stack109 ctx4 hLen109 hArgs109 hSl109
  refine gStepRunKeccak_sound (ctx := ctx4) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe0 k5Cfg k5_check k5_nd_ok _ 4
    (rowAbsSt rho r 2) (rowAbsSt rho r 3) (hLM 1 (hAbs 2) (hAbs 3)) F h109 hk5 ?_ hLen109 hArgs109 hSl109
  intro args114 stack114 ctx5 hLen114 hArgs114 hSl114
  refine gStepRunKeccak_sound (ctx := ctx5) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe0 k6Cfg k6_check k6_nd_ok _ 5
    (keccakF1600 (rowAbsSt rho r 2)) (keccakF1600 (rowAbsSt rho r 3)) (hLM 4 rfl rfl) F h114 hk6 ?_ hLen114 hArgs114 hSl114
  intro args119 stack119 ctx6 hLen119 hArgs119 hSl119
  refine gRun_sound (ctx := ctx6) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe0 none (fun _ h => nomatch h)
    10 123 119 123 a119 a123 sl119 sl123 F (gRunExpect_to_gRun h119) (fun args123 stack123 hLen123 hArgs123 hSl123 => ?_) args119 stack119 hLen119 hArgs119 hSl119
  refine gRun_sound (ctx := ctx6) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe0 none (fun _ h => nomatch h)
    20 128 123 128 a123 a128 sl123 sl128 F (gRunExpect_to_gRun h123) (fun args128 stack128 hLen128 hArgs128 hSl128 => ?_) args123 stack123 hLen123 hArgs123 hSl123
  unfold gCheckInit12Blocks at hBlk12; simp only [Bool.and_eq_true] at hBlk12
  rcases hBlk12 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB00, hB01⟩, hB02⟩, hB10⟩, hB11⟩, hB12⟩, hB20⟩, hB21⟩, hB22⟩, hB30⟩, hB31⟩, hB32⟩
  have hSt0 : ctx6.st 0 = rowAbsSt rho r 0 := hAbs 0
  have hSt1 : ctx6.st 1 = rowAbsSt rho r 1 := hAbs 1
  have hSt2 : ctx6.st 2 = rowAbsSt rho r 2 := hAbs 2
  have hSt3 : ctx6.st 3 = rowAbsSt rho r 3 := hAbs 3
  have hSt4 : ctx6.st 4 = keccakF1600 (rowAbsSt rho r 0) := rfl
  have hSt5 : ctx6.st 5 = keccakF1600 (rowAbsSt rho r 1) := rfl
  have hSt6 : ctx6.st 6 = keccakF1600 (keccakF1600 (rowAbsSt rho r 0)) := rfl
  have hSt7 : ctx6.st 7 = keccakF1600 (keccakF1600 (rowAbsSt rho r 1)) := rfl
  have hSt8 : ctx6.st 8 = keccakF1600 (rowAbsSt rho r 2) := rfl
  have hSt9 : ctx6.st 9 = keccakF1600 (rowAbsSt rho r 3) := rfl
  have hSt10 : ctx6.st 10 = keccakF1600 (keccakF1600 (rowAbsSt rho r 2)) := rfl
  have hSt11 : ctx6.st 11 = keccakF1600 (keccakF1600 (rowAbsSt rho r 3)) := rfl
  have h504 : ∀ j < 4, (stack128.drop (30576 + 504 * j)).take 504 = CryptoGames.MLKEM.shake128FirstBlocks (seed34 rho r j) 3 := by
    have hFB : ∀ j : Nat,
        CryptoGames.SHA3.keccakExtractRate 21 (rowAbsSt rho r j) ++
        CryptoGames.SHA3.keccakExtractRate 21 (keccakF1600 (rowAbsSt rho r j)) ++
        CryptoGames.SHA3.keccakExtractRate 21 (keccakF1600 (keccakF1600 (rowAbsSt rho r j))) =
        CryptoGames.MLKEM.shake128FirstBlocks (seed34 rho r j) 3 := fun j => by
      simp [CryptoGames.MLKEM.shake128FirstBlocks, CryptoGames.SHA3.keccakSqueezeBlocks, rowAbsSt, List.append_assoc]
    intro j hj; match j, hj with
    | 0, _ => rw [stack_slice_504_eq (gCheckRate21_sound hLen128 hSl128 hB00) (gCheckRate21_sound hLen128 hSl128 hB11) (gCheckRate21_sound hLen128 hSl128 hB20)]; simp only [↓reduceIte, Bool.false_eq_true, hSt0, hSt4, hSt6]; exact hFB 0
    | 1, _ => rw [stack_slice_504_eq (gCheckRate21_sound hLen128 hSl128 hB01) (gCheckRate21_sound hLen128 hSl128 hB12) (gCheckRate21_sound hLen128 hSl128 hB21)]; simp only [↓reduceIte, hSt1, hSt5, hSt7]; exact hFB 1
    | 2, _ => rw [stack_slice_504_eq (gCheckRate21_sound hLen128 hSl128 hB02) (gCheckRate21_sound hLen128 hSl128 hB22) (gCheckRate21_sound hLen128 hSl128 hB31)]; simp only [↓reduceIte, Bool.false_eq_true, hSt2, hSt8, hSt10]; exact hFB 2
    | 3, _ => rw [stack_slice_504_eq (gCheckRate21_sound hLen128 hSl128 hB10) (gCheckRate21_sound hLen128 hSl128 hB30) (gCheckRate21_sound hLen128 hSl128 hB32)]; simp only [↓reduceIte, hSt3, hSt9, hSt11]; exact hFB 3
  refine Entails.trans (by sep_cancel : (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack128 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ (ptsTo (ab 0) .full stack128 ∗ Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk skBs ∗ F)) ?_
  refine gRejLoop_sound (ctx := ctx6) hStepJ rfl hAbBound initRejLoopCfg initRejLoopCfg_ok true (fun _ _ => Nat.zero_le 272) a128 sl128 (Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk skBs ∗ F) hRejEntry args128 stack128 hLen128 hArgs128 hSl128 ?_
  intro args166 stack166 cnts166 ctx166 hLen166 hCntsLe166 hArgs166 hSl166
  have hB : initRejLoopCfg.bufBaseOff = 30576 := rfl
  have hS : initRejLoopCfg.laneStride = 504 := rfl
  have hN : initRejLoopCfg.nChunks = 21 := rfl
  have hMin166 : ∀ j < 4, min 256 (cnts166 j) =
      min 256 (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed34 rho r j) 3)).length := fun j hj => by
    have hLen504 : 24 * 21 + 0 ≤ ((stack128.drop (30576 + 504 * j)).take 504).length := by
      rw [List.length_take, List.length_drop]
      exact (show ∀ l, l = 34800 → j < 4 → 24 * 21 + 0 ≤ min 504 (l - (30576 + 504 * j)) from fun _ _ _ => by omega) _ hLen128 hj
    dsimp only [cnts166]
    simp only [hj, ↓reduceIte, hB, hS, hN]
    rw [min256_rejCountChunks _ _ _ _ hLen504]
    simp only [Nat.min_zero, Nat.zero_add, List.drop_zero, show (24 * 21 : Nat) = 504 by rfl, h504 j hj]
    have hT : (CryptoGames.MLKEM.shake128FirstBlocks (seed34 rho r j) 3).take 504 =
        CryptoGames.MLKEM.shake128FirstBlocks (seed34 rho r j) 3 :=
      List.take_of_length_le (by rw [shake128FirstBlocks_length])
    rw [hT]
  have hA6 : rowRefillSt rho r 0 6 = ctx6.st 6 := by rw [hSt6]; simp only [rowRefillSt, CryptoGames.SHA3.keccakPermuteN]
  have hA7 : rowRefillSt rho r 0 7 = ctx6.st 7 := by rw [hSt7]; simp only [rowRefillSt, CryptoGames.SHA3.keccakPermuteN]
  have hA10 : rowRefillSt rho r 0 10 = ctx6.st 10 := by rw [hSt10]; simp only [rowRefillSt, CryptoGames.SHA3.keccakPermuteN]
  have hA11 : rowRefillSt rho r 0 11 = ctx6.st 11 := by rw [hSt11]; simp only [rowRefillSt, CryptoGames.SHA3.keccakPermuteN]
  have hStEq166 : ctx166.st = ctx6.st := rfl
  dsimp only [rho] at hA6 hA7 hA10 hA11 hMin166
  rw [← hStEq166] at hA6 hA7 hA10 hA11
  have hArgs166' : List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r 0) cnts166)) (a128.take 1 ++ a128.drop 3) args166 :=
    List.forall₂_iff_get.mpr ⟨hArgs166.length_eq, fun i h1 h2 =>
      GVal.Matches_st_agree_35 (ctx := ctx166) (ctx' := mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r 0) cnts166)
        rfl rfl rfl rfl rfl rfl hA6 hA7 hA10 hA11 ((List.all_eq_true.mp hKeepA166) _ (List.getElem_mem h1)) ((List.forall₂_iff_get.mp hArgs166).2 i h1 h2)⟩
  have hSl166' : GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r 0) cnts166) stack166 (gRejExitSlots sl128) :=
    GSlotsMatches_st_agree_35 (ctx := ctx166) (ctx' := mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r 0) cnts166)
      rfl rfl rfl rfl rfl rfl hA6 hA7 hA10 hA11 (gRejExitSlots_keepPair35 sl128) hSl166
  have hAb6 : ctx6.ab0 = ab 0 := rfl
  have hEx166 : initRejLoopCfg.exitBid = 166 := rfl
  rw [hAb6, hEx166]
  have hSwap : (ptsTo (ab 0) .full stack166 ∗ Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack166 ∗ ptsTo skPtr dqSk skBs ∗ F) := by sep_cancel
  exact Entails.trans hSwap (hCont cnts166 args166 stack166 hLen166 hCntsLe166 hMin166 hArgs166' hSl166')

private theorem step_refill_iter {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {skPtr : BitVec 64} {dqSk : Dfrac} {skBs : List (BitVec 8)}
    {jump : BlockId → List Val → SepProp} (hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    (hAlign : (ab 0).toNat % 16 = 0) (hAbBound : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (r extra : Nat) (a173 a225 : List GVal) (sl173 sl225 : GSlots) (F : SepProp) (hBody : gRunRefillBody a173 sl173 = some (a225, sl225))
    (hCont : ∀ (cnts' : Nat → Nat) (args225 : List Val) (stack225 : List (BitVec 8)),
      stack225.length = 34800 → (∀ j < 4, cnts' j ≤ 272) →
      (∀ j < 4, min 256 (cnts' j) = min 256 (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed34 ((skBs.drop 3072).take 32) r j) (extra + 1 + 3))).length) →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r (extra + 1)) cnts')) a225 args225 →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r (extra + 1)) cnts') stack225 sl225 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack225 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ jump 225 args225) :
    ∀ (cnts : Nat → Nat) (args173 : List Val) (stack173 : List (BitVec 8)),
      stack173.length = 34800 → (∀ j < 4, cnts j ≤ 272) →
      (∀ j < 4, min 256 (cnts j) = min 256 (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed34 ((skBs.drop 3072).take 32) r j) (extra + 3))).length) →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r extra) cnts)) a173 args173 →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r extra) cnts) stack173 sl173 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack173 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ jump 173 args173 := by
  intro cnts args173 stack173 hLen173 hCntLe hMin hArgs173 hSl173
  let rho := (skBs.drop 3072).take 32; let ctx0 := mkGCtx pl (ab 0) skPtr skBs (rowRefillSt rho r extra) cnts
  unfold gRunRefillBody at hBody; simp only [bind] at hBody
  rcases Option.bind_eq_some_iff.mp hBody with ⟨⟨a174, sl174⟩, h173, hBody⟩
  rcases Option.bind_eq_some_iff.mp hBody with ⟨⟨a178, sl178⟩, hk7, hBody⟩
  rcases Option.bind_eq_some_iff.mp hBody with ⟨⟨a180, sl180⟩, h178, hBody⟩
  rcases Option.bind_eq_some_iff.mp hBody with ⟨⟨a184, sl184⟩, hk8, hBody⟩
  rcases Option.bind_eq_some_iff.mp hBody with ⟨⟨a187, sl187⟩, h184, hEnd⟩
  split at hEnd; swap; · cases hEnd
  rename_i hEndC; simp only [Option.some.injEq, Prod.mk.injEq] at hEnd; rcases hEnd with ⟨rfl, rfl⟩
  simp only [Bool.and_eq_true] at hEndC; rcases hEndC with ⟨⟨hBlk4, hRejEntry⟩, hKeepA225⟩
  have hLM : ∀ {ctx : GCtx} {s0 s1 : KeccakState} (p : Nat), ctx.st (2 * p) = s0 → ctx.st (2 * p + 1) = s1 →
      ∀ (k : Nat) (gv : GVal) (v : Val), k < 25 → (gv == .lane p k) = true → gv.Matches ctx v →
      v = .v128 (KeccakNeonDefs.dualLane s0 s1 k) := fun _ h0 h1 _ _ _ _ hC hM => by rw [gVal_eq_of_beq hC] at hM; rw [← h0, ← h1]; exact hM
  refine gStepRunKeccak_sound (ctx := ctx0) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe k7Cfg k7_check k7_nd_ok _ 3
    (rowRefillSt rho r extra 6) (rowRefillSt rho r extra 7) (hLM 3 rfl rfl) F h173 hk7 ?_ hLen173 hArgs173 hSl173
  intro args178 stack178 ctx1 hLen178 hArgs178 hSl178
  refine gStepRunKeccak_sound (ctx := ctx1) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe k8Cfg k8_check k8_nd_ok _ 5
    (rowRefillSt rho r extra 10) (rowRefillSt rho r extra 11)
    (hLM 5 (by simp only [ctx1, ctx0, updatePair]; rfl)
           (by simp only [ctx1, ctx0, updatePair]; rfl))
    F h178 hk8 ?_ hLen178 hArgs178 hSl178
  intro args184 stack184 ctx2 hLen184 hArgs184 hSl184
  refine gRun_sound (ctx := ctx2) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCntLe none (fun _ h => nomatch h)
    20 187 184 187 a184 a187 sl184 sl187 F (gRunExpect_to_gRun h184) (fun args187 stack187 hLen187 hArgs187 hSl187 => ?_) args184 stack184 hLen184 hArgs184 hSl184
  have hSt6 : rowRefillSt rho r (extra + 1) 6 = ctx2.st 6 := by
    have hE : extra + 1 + 2 = (extra + 2) + 1 := Nat.add_right_comm extra 1 2
    simp only [ctx2, ctx1, updatePair, Nat.reduceMul, Nat.reduceAdd, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, rowRefillSt, hE, keccakPermuteN_succ_eq]
  have hSt7 : rowRefillSt rho r (extra + 1) 7 = ctx2.st 7 := by
    have hE : extra + 1 + 2 = (extra + 2) + 1 := Nat.add_right_comm extra 1 2
    simp only [ctx2, ctx1, updatePair, Nat.reduceMul, Nat.reduceAdd, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, rowRefillSt, hE, keccakPermuteN_succ_eq]
  have hSt10 : rowRefillSt rho r (extra + 1) 10 = ctx2.st 10 := by
    have hE : extra + 1 + 2 = (extra + 2) + 1 := Nat.add_right_comm extra 1 2
    simp only [ctx2, updatePair, Nat.reduceMul, beq_self_eq_true, ↓reduceIte, rowRefillSt, hE, keccakPermuteN_succ_eq]
  have hSt11 : rowRefillSt rho r (extra + 1) 11 = ctx2.st 11 := by
    have hE : extra + 1 + 2 = (extra + 2) + 1 := Nat.add_right_comm extra 1 2
    simp only [ctx2, updatePair, Nat.reduceMul, Nat.reduceAdd, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, rowRefillSt, hE, keccakPermuteN_succ_eq]
  unfold gCheckRefill4Blocks at hBlk4; simp only [Bool.and_eq_true] at hBlk4; rcases hBlk4 with ⟨⟨⟨hB0, hB1⟩, hB2⟩, hB3⟩
  have h168 : ∀ j < 4, (stack187.drop (28496 + 168 * j)).take 168 = CryptoGames.SHA3.shake128BlockAt (seed34 rho r j) (extra + 3) := fun j hj => by
    have hE3 : extra + 1 + 2 = extra + 3 := Nat.add_assoc extra 1 2
    match j, hj with
    | 0, _ => rw [gCheckRate21_sound hLen187 hSl187 hB0]; simp only [Bool.false_eq_true, ↓reduceIte, ← hSt6, rowRefillSt, CryptoGames.SHA3.shake128BlockAt, rowAbsSt, hE3]
    | 1, _ => rw [gCheckRate21_sound hLen187 hSl187 hB1]; simp only [↓reduceIte, ← hSt7, rowRefillSt, CryptoGames.SHA3.shake128BlockAt, rowAbsSt, hE3]
    | 2, _ => rw [gCheckRate21_sound hLen187 hSl187 hB2]; simp only [Bool.false_eq_true, ↓reduceIte, ← hSt10, rowRefillSt, CryptoGames.SHA3.shake128BlockAt, rowAbsSt, hE3]
    | 3, _ => rw [gCheckRate21_sound hLen187 hSl187 hB3]; simp only [↓reduceIte, ← hSt11, rowRefillSt, CryptoGames.SHA3.shake128BlockAt, rowAbsSt, hE3]
  refine Entails.trans (by sep_cancel : (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack187 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ (ptsTo (ab 0) .full stack187 ∗ Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk skBs ∗ F)) ?_
  refine gRejLoop_sound (ctx := ctx2) hStepJ rfl hAbBound refillRejLoopCfg refillRejLoopCfg_ok false
      (fun _ _ => Nat.le_trans (Nat.min_le_left 256 _) (by decide))
      a187 sl187 (Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk skBs ∗ F) hRejEntry args187 stack187 hLen187 hArgs187 hSl187 ?_
  intro args225 stack225 cnts225 ctx225 hLen225 hCntsLe225 hArgs225 hSl225
  have hB : refillRejLoopCfg.bufBaseOff = 28496 := rfl
  have hS : refillRejLoopCfg.laneStride = 168 := rfl
  have hN : refillRejLoopCfg.nChunks = 7 := rfl
  have hMin225 : ∀ j < 4, min 256 (cnts225 j) =
      min 256 (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed34 ((skBs.drop 3072).take 32) r j) (extra + 1 + 3))).length := fun j hj => by
    have hLen168 : 24 * 7 + 0 ≤ ((stack187.drop (28496 + 168 * j)).take 168).length := by
      rw [List.length_take, List.length_drop]
      exact (show ∀ l, l = 34800 → j < 4 → 24 * 7 + 0 ≤ min 168 (l - (28496 + 168 * j)) from fun _ _ _ => by omega) _ hLen187 hj
    dsimp only [cnts225]
    simp only [hj, Bool.false_eq_true, ↓reduceIte, hB, hS, hN, ctx2, ctx1, ctx0]
    rw [min256_rejCountChunks _ _ _ _ hLen168]
    simp only [List.drop_zero, show (24 * 7 : Nat) = 168 by rfl, h168 j hj, hMin j hj]
    have hT : (CryptoGames.SHA3.shake128BlockAt (seed34 rho r j) (extra + 3)).take 168 =
        CryptoGames.SHA3.shake128BlockAt (seed34 rho r j) (extra + 3) :=
      List.take_of_length_le (by rw [shake128BlockAt_length])
    rw [hT, Nat.add_right_comm extra 1 3, parseRej12Candidates_shake128FirstBlocks_succ (seed34 ((skBs.drop 3072).take 32) r j) (extra + 3), List.length_append]
    dsimp only [rho]
    exact (show ∀ a b : Nat, min 256 (min 256 (min 256 a) + b) = min 256 (a + b) from fun _ _ => by omega) _ _
  have hStEq225 : ctx225.st = ctx2.st := rfl
  dsimp only [rho] at hSt6 hSt7 hSt10 hSt11
  rw [← hStEq225] at hSt6 hSt7 hSt10 hSt11
  have hArgs225' : List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r (extra + 1)) cnts225)) (a187.take 1 ++ a187.drop 3) args225 :=
    List.forall₂_iff_get.mpr ⟨hArgs225.length_eq, fun i h1 h2 =>
      GVal.Matches_st_agree_35 (ctx := ctx225) (ctx' := mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r (extra + 1)) cnts225)
        rfl rfl rfl rfl rfl rfl hSt6 hSt7 hSt10 hSt11 ((List.all_eq_true.mp hKeepA225) _ (List.getElem_mem h1)) ((List.forall₂_iff_get.mp hArgs225).2 i h1 h2)⟩
  have hSl225' : GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r (extra + 1)) cnts225) stack225 (gRejExitSlots sl187) :=
    GSlotsMatches_st_agree_35 (ctx := ctx225) (ctx' := mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) r (extra + 1)) cnts225)
      rfl rfl rfl rfl rfl rfl hSt6 hSt7 hSt10 hSt11 (gRejExitSlots_keepPair35 sl187) hSl225
  have hAb2 : ctx2.ab0 = ab 0 := rfl
  have hEx225 : refillRejLoopCfg.exitBid = 225 := rfl
  rw [hAb2, hEx225]
  have hSwap : (ptsTo (ab 0) .full stack225 ∗ Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack225 ∗ ptsTo skPtr dqSk skBs ∗ F) := by sep_cancel
  exact Entails.trans hSwap (hCont cnts225 args225 stack225 hLen225 hCntsLe225 hMin225 hArgs225' hSl225')

private theorem step_to_173_of_check {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {skPtr : BitVec 64} {dqSk : Dfrac} {skBs : List (BitVec 8)}
    {jump : BlockId → List Val → SepProp} (hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    (hAlign : (ab 0).toNat % 16 = 0) (hAbBound : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    {ctx : GCtx} (hPl : ctx.pl = pl) (hAb0 : ab 0 = ctx.ab0) (hSk : ctx.skPtr = skPtr) (hRho : ctx.rho = (skBs.drop 3072).take 32)
    (hCnts : ∀ j < 4, ctx.cnts j ≤ 272) (hNotAll : ∃ j < 4, ctx.cnts j < 256)
    (fromBid : BlockId) (aFrom a173 : List GVal) (slFrom sl173 : GSlots) (F : SepProp)
    (hChk : gCheckAll15To173 fromBid aFrom slFrom a173 sl173 = true)
    (hCont : ∀ (args173 : List Val) (stack173 : List (BitVec 8)), stack173.length = 34800 →
      List.Forall₂ (GVal.Matches ctx) a173 args173 → GSlotsMatches ctx stack173 sl173 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack173 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ jump 173 args173) :
    ∀ (argsFrom : List Val) (stackFrom : List (BitVec 8)), stackFrom.length = 34800 →
      List.Forall₂ (GVal.Matches ctx) aFrom argsFrom → GSlotsMatches ctx stackFrom slFrom →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stackFrom ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ jump fromBid argsFrom := by
  intro argsFrom stackFrom hLen hArgs hSl
  have hM := (List.all_eq_true.mp hChk) (cntsMask ctx.cnts) (List.mem_range.mpr (cntsMask_lt_15 hNotAll))
  cases hRun : gRunExpect (some (maskFn (cntsMask ctx.cnts))) 20 173 fromBid aFrom slFrom with | none => simp [hRun] at hM | some res =>
  rcases res with ⟨aM, slM⟩; simp only [hRun, Bool.and_eq_true] at hM
  have hAEq := gValList_eq_of_beq hM.1; subst hAEq; subst hPl; subst hSk; rw [hAb0]
  exact gRun_sound hStepJ hAb0 (hAb0 ▸ hAlign) (hAb0 ▸ hAbBound) hSkBound hSkLen hRho hCnts (some (maskFn (cntsMask ctx.cnts)))
    (fun _ h => by cases h; exact maskFn_cntsMask ctx.cnts) 20 173 fromBid 173 aFrom a173 slFrom slM F (gRunExpect_to_gRun hRun)
    (fun args173 stack173 hLen173 hArgs173 hSlM => by rw [← hAb0]; exact hCont args173 stack173 hLen173 hArgs173 (GSlotsMatches_of_sub hM.2 hSlM))
    argsFrom stackFrom hLen hArgs hSl

private theorem diverge_from_b173 {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {skPtr : BitVec 64} {dqSk : Dfrac} {skBs : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (hAbBound : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (i₀ : Nat) (hDiv : ¬ RowTerm4 ((skBs.drop 3072).take 32) i₀) (hRef : checkRowRefill i₀ = true) (F : SepProp) :
    ∀ (extra : Nat) (cnts : Nat → Nat) (args173 : List Val) (stack173 : List (BitVec 8)),
      stack173.length = 34800 → (∀ j < 4, cnts j ≤ 272) →
      (∀ j < 4, min 256 (cnts j) = min 256 (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed34 ((skBs.drop 3072).take 32) i₀ j) (extra + 3))).length) →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) i₀ extra) cnts)) (rowA173 i₀) args173 →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt ((skBs.drop 3072).take 32) i₀ extra) cnts) stack173 rowSl173 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack173 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ wpP (kyberDecDivEnvCtx pl) ab 173 args173 := by
  let rho := (skBs.drop 3072).take 32; unfold checkRowRefill at hRef
  cases hBody : gRunRefillBody (rowA173 i₀) rowSl173 with | none => simp [hBody] at hRef | some r225 =>
  rcases r225 with ⟨a225, sl225⟩; simp only [hBody, Bool.and_eq_true] at hRef
  let Inv : List Val → SepProp := fun args =>
    AtomSep.sepExists fun extra : Nat => AtomSep.sepExists fun cnts : Nat → Nat => AtomSep.sepExists fun stack : List (BitVec 8) =>
      ⌜stack.length = 34800 ∧ (∀ j < 4, cnts j ≤ 272) ∧
       (∀ j < 4, min 256 (cnts j) = min 256 (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed34 rho i₀ j) (extra + 3))).length) ∧
       List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt rho i₀ extra) cnts)) (rowA173 i₀) args ∧
       GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt rho i₀ extra) cnts) stack rowSl173⌝ ∗
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack ∗ ptsTo skPtr dqSk skBs ∗ F)
  have hPack : ∀ extra cnts args stack, stack.length = 34800 → (∀ j < 4, cnts j ≤ 272) →
      (∀ j < 4, min 256 (cnts j) = min 256 (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed34 rho i₀ j) (extra + 3))).length) →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt rho i₀ extra) cnts)) (rowA173 i₀) args →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt rho i₀ extra) cnts) stack rowSl173 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ Inv args := fun extra cnts _ stack h1 h2 h3 h4 h5 => by
    dsimp only [Inv]
    refine Entails.trans ?_ (sepExists_intro _ extra)
    refine Entails.trans ?_ (sepExists_intro _ cnts)
    refine Entails.trans ?_ (sepExists_intro _ stack)
    exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5⟩ (Entails.refl _)
  have hLoop : ∀ args, Inv args ⊢ wpP (kyberDecDivEnvCtx pl) ab 173 args :=
    ProofLib.V4.wpBlockPartial_loop arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} mlkemV5KyberDec_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) 173 Inv
      fun jump hBack _ hStepJ vs => sepExists_elim fun extra => sepExists_elim fun cnts => sepExists_elim fun stack =>
        pure_sep_elim_l fun ⟨hLen, hCnts, hMin, hArgs, hSl⟩ =>
          let jump1 : BlockId → List Val → SepProp := fun b ws => if b = 173 then wpPStep (kyberDecDivEnvCtx pl) ab jump 173 ws else jump b ws
          have hJ1ToJ : ∀ b ws, jump1 b ws ⊢ jump b ws := fun b ws => by
            dsimp only [jump1]
            split
            · rename_i hEq; rw [hEq]; exact hStepJ 173 ws
            · exact Entails.refl _
          have hStepJ1 : ∀ b ws, wpPStep (kyberDecDivEnvCtx pl) ab jump1 b ws ⊢ jump1 b ws := fun b ws => by
            refine Entails.trans (ProofLib.V4.wpBlockStep_mono arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} mlkemV5KyberDec_l1 ab
              hJ1ToJ (fun _ => Entails.refl _) (fun _ => Entails.refl _) (fun _ _ h => h) b ws) ?_
            dsimp only [jump1]
            split
            · rename_i hEq; rw [hEq]; exact Entails.refl _
            · exact hStepJ b ws
          step_refill_iter (jump := jump1) hStepJ1 hAlign hAbBound hSkBound hSkLen i₀ extra (rowA173 i₀) a225 rowSl173 sl225 F hBody
            (fun cnts' args225 stack225 hLen225 hCnts' hMin' hArgs225 hSl225 =>
              have hNotAll : ∃ j < 4, cnts' j < 256 := by rcases not_rowTerm4_some_lt256 hDiv (extra + 1) with ⟨j, hj, hlt⟩; have := hMin' j hj; exact ⟨j, hj, by omega⟩
              step_to_173_of_check hStepJ hAlign hAbBound hSkBound hSkLen rfl rfl rfl rfl hCnts' hNotAll 225 a225 (rowA173 i₀) sl225 rowSl173 F hRef.1
                (fun args173' stack173' hLen173' hArgs173' hSl173' => Entails.trans (hPack (extra + 1) cnts' args173' stack173' hLen173' hCnts' hMin' hArgs173' hSl173') (hBack args173'))
                args225 stack225 hLen225 hArgs225 hSl225)
            cnts vs stack hLen hCnts hMin hArgs hSl
  exact fun extra cnts args173 stack173 h1 h2 h3 h4 h5 => Entails.trans (hPack extra cnts args173 stack173 h1 h2 h3 h4 h5) (hLoop args173)

private theorem step_term_row {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {skPtr : BitVec 64} {dqSk : Dfrac} {skBs : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (hAbBound : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (r : Nat) (hr3 : r < 3) (hTerm : RowTerm4 ((skBs.drop 3072).take 32) r)
    (hMainOk : checkRowMain r = true) (hRefOk : checkRowRefill r = true) (F : SepProp)
    (hCont : ∀ (argsNext : List Val) (stackNext : List (BitVec 8)), stackNext.length = 34800 →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (fun _ => Array.replicate 25 0#64) (fun _ => 0))) (rowA90 (r + 1)) argsNext →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (fun _ => Array.replicate 25 0#64) (fun _ => 0)) stackNext rowSl90 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stackNext ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ wpP (kyberDecDivEnvCtx pl) ab 90 argsNext) :
    ∀ (args90 : List Val) (stack90 : List (BitVec 8)), stack90.length = 34800 →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (fun _ => Array.replicate 25 0#64) (fun _ => 0))) (rowA90 r) args90 →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (fun _ => Array.replicate 25 0#64) (fun _ => 0)) stack90 rowSl90 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack90 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ wpP (kyberDecDivEnvCtx pl) ab 90 args90 := by
  let rho := (skBs.drop 3072).take 32
  have hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx pl) ab (wpP (kyberDecDivEnvCtx pl) ab) b vs ⊢ wpP (kyberDecDivEnvCtx pl) ab b vs :=
    fun b vs => ProofLib.V4.wpBlockPartial_fold arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} mlkemV5KyberDec_l1 ab _ _ _ b vs
  unfold checkRowMain at hMainOk; cases hMain : gRunRowMain r (rowA90 r) rowSl90 with | none => simp [hMain] at hMainOk | some r166 =>
  rcases r166 with ⟨a166, sl166⟩; simp only [hMain, hr3, ↓reduceIte, Bool.and_eq_true] at hMainOk; rcases hMainOk with ⟨h166To173, h166To90⟩
  unfold checkRowRefill at hRefOk; cases hBody : gRunRefillBody (rowA173 r) rowSl173 with | none => simp [hBody] at hRefOk | some r225 =>
  rcases r225 with ⟨a225, sl225⟩; simp only [hBody, hr3, ↓reduceIte, Bool.and_eq_true] at hRefOk; rcases hRefOk with ⟨h225To173, h225To90⟩
  have hExit90 : ∀ fromBid aFrom slFrom stX cntsX argsFrom stackFrom, (∀ j < 4, cntsX j ≤ 272) → (∀ j < 4, 256 ≤ cntsX j) →
      gCheckDoneTo90 fromBid aFrom slFrom (rowA90 (r + 1)) rowSl90 = true → stackFrom.length = 34800 →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs stX cntsX)) aFrom argsFrom →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs stX cntsX) stackFrom slFrom →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stackFrom ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ wpP (kyberDecDivEnvCtx pl) ab fromBid argsFrom := by
    intro fromBid aFrom slFrom stX cntsX argsFrom stackFrom hCnts hAllDone hDChk hLen hArgs hSl
    unfold gCheckDoneTo90 at hDChk; cases hR : gRunExpect (some fun _ => true) 30 90 fromBid aFrom slFrom with | none => simp [hR] at hDChk | some res =>
    rcases res with ⟨aN, slN⟩; simp only [hR, Bool.and_eq_true] at hDChk; have hAEq := gValList_eq_of_beq hDChk.1; subst hAEq
    refine gRun_sound (ctx := mkGCtx pl (ab 0) skPtr skBs stX cntsX) hStepJ rfl hAlign hAbBound hSkBound hSkLen rfl hCnts (some fun _ => true)
      (fun _ h j hj => by cases h; simp [hAllDone j hj]) 30 90 fromBid 90 aFrom (rowA90 (r + 1)) slFrom slN F (gRunExpect_to_gRun hR)
      (fun argsN stackN hLenN hArgsN hSlN => ?_) argsFrom stackFrom hLen hArgs hSl
    have hSlSub := GSlotsMatches_of_sub hDChk.2 hSlN
    exact hCont argsN stackN hLenN
      (List.forall₂_iff_get.mpr ⟨hArgsN.length_eq, fun i h1 h2 => by
        have hC := (List.all_eq_true.mp (rowA90_clean (r + 1))) _ (List.getElem_mem h1); simp only [Bool.and_eq_true] at hC
        exact GVal.Matches_updateStCnts hC.1 hC.2 ((List.forall₂_iff_get.mp hArgsN).2 i h1 h2)⟩)
      (fun sl hm => by have hC := (List.all_eq_true.mp rowSl90_clean) sl hm; simp only [Bool.and_eq_true] at hC
                       exact ⟨(hSlSub sl hm).1, GVal.Matches_updateStCnts hC.1 hC.2 (hSlSub sl hm).2⟩)
  rcases rowTerm4_witness hTerm with ⟨W, hW⟩
  have hFrom173 : ∀ rem extra, extra + rem = W → ∀ cnts args173 stack173, stack173.length = 34800 → (∀ j < 4, cnts j ≤ 272) →
      (∀ j < 4, min 256 (cnts j) = min 256 (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (seed34 rho r j) (extra + 3))).length) →
      (∃ j < 4, cnts j < 256) →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt rho r extra) cnts)) (rowA173 r) args173 →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (rowRefillSt rho r extra) cnts) stack173 rowSl173 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack173 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ wpP (kyberDecDivEnvCtx pl) ab 173 args173 := by
    intro rem; induction rem with
    | zero => intro extra hEq cnts _ _ _ _ hMin ⟨j, hj, hlt⟩ _ _; have := hMin j hj; have := hW j hj; dsimp only [rho] at *; rw [show extra = W by omega] at *; omega
    | succ rem' ih =>
        intro extra hEq cnts args173 stack173 hLen173 hCnts hMin _ hArgs173 hSl173
        refine Entails.trans (step_refill_iter hStepJ hAlign hAbBound hSkBound hSkLen r extra (rowA173 r) a225 rowSl173 sl225 F hBody
          (fun cnts' args225 stack225 hLen225 hCnts' hMin' hArgs225 hSl225 => by
            by_cases hAll : ∀ j < 4, 256 ≤ cnts' j
            · exact hExit90 225 a225 sl225 _ cnts' args225 stack225 hCnts' hAll h225To90 hLen225 hArgs225 hSl225
            · have hNotAll : ∃ j < 4, cnts' j < 256 := by by_contra hNo; exact hAll fun j hj => by by_contra hlt; exact hNo ⟨j, hj, Nat.lt_of_not_le hlt⟩
              exact step_to_173_of_check hStepJ hAlign hAbBound hSkBound hSkLen rfl rfl rfl rfl hCnts' hNotAll 225 a225 (rowA173 r) sl225 rowSl173 F h225To173
                (fun args173' stack173' hLen173' hArgs173' hSl173' => ih (extra + 1) (by omega) cnts' args173' stack173' hLen173' hCnts' hMin' hNotAll hArgs173' hSl173')
                args225 stack225 hLen225 hArgs225 hSl225)
          cnts args173 stack173 hLen173 hCnts hMin hArgs173 hSl173) (Entails.refl _)
  intro args90 stack90 hLen90 hArgs90 hSl90
  refine step_row_to_b166 hStepJ hAlign hAbBound hSkBound hSkLen r (rowA90 r) a166 rowSl90 sl166 F hMain
    (fun cnts args166 stack166 hLen166 hCnts hMin hArgs166 hSl166 => by
      by_cases hAll : ∀ j < 4, 256 ≤ cnts j
      · exact hExit90 166 a166 sl166 _ cnts args166 stack166 hCnts hAll h166To90 hLen166 hArgs166 hSl166
      · have hNotAll : ∃ j < 4, cnts j < 256 := by by_contra hNo; exact hAll fun j hj => by by_contra hlt; exact hNo ⟨j, hj, Nat.lt_of_not_le hlt⟩
        exact step_to_173_of_check hStepJ hAlign hAbBound hSkBound hSkLen rfl rfl rfl rfl hCnts hNotAll 166 a166 (rowA173 r) sl166 rowSl173 F h166To173
          (fun args173 stack173 hLen173 hArgs173 hSl173 => hFrom173 W 0 (by omega) cnts args173 stack173 hLen173 hCnts hMin hNotAll hArgs173 hSl173)
          args166 stack166 hLen166 hArgs166 hSl166)
    args90 stack90 _ _ hLen90 (fun _ _ => rfl) hArgs90 hSl90

private theorem diverge_row {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {skPtr : BitVec 64} {dqSk : Dfrac} {skBs : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (hAbBound : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hSkBound : skPtr.toNat + 3168 ≤ 2 ^ 64) (hSkLen : skBs.length = 3168)
    (i₀ : Nat) (hDiv : ¬ RowTerm4 ((skBs.drop 3072).take 32) i₀)
    (hMainOk : checkRowMain i₀ = true) (hRefOk : checkRowRefill i₀ = true) (F : SepProp) :
    ∀ (args90 : List Val) (stack90 : List (BitVec 8)), stack90.length = 34800 →
      List.Forall₂ (GVal.Matches (mkGCtx pl (ab 0) skPtr skBs (fun _ => Array.replicate 25 0#64) (fun _ => 0))) (rowA90 i₀) args90 →
      GSlotsMatches (mkGCtx pl (ab 0) skPtr skBs (fun _ => Array.replicate 25 0#64) (fun _ => 0)) stack90 rowSl90 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack90 ∗ ptsTo skPtr dqSk skBs ∗ F) ⊢ wpP (kyberDecDivEnvCtx pl) ab 90 args90 := by
  have hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx pl) ab (wpP (kyberDecDivEnvCtx pl) ab) b vs ⊢ wpP (kyberDecDivEnvCtx pl) ab b vs :=
    fun b vs => ProofLib.V4.wpBlockPartial_fold arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} mlkemV5KyberDec_l1 ab _ _ _ b vs
  unfold checkRowMain at hMainOk; cases hMain : gRunRowMain i₀ (rowA90 i₀) rowSl90 with | none => simp [hMain] at hMainOk | some r166 =>
  rcases r166 with ⟨a166, sl166⟩; simp only [hMain, Bool.and_eq_true] at hMainOk
  exact fun args90 stack90 hLen90 hArgs90 hSl90 =>
    step_row_to_b166 hStepJ hAlign hAbBound hSkBound hSkLen i₀ (rowA90 i₀) a166 rowSl90 sl166 F hMain
      (fun cnts args166 stack166 hLen166 hCnts hMin hArgs166 hSl166 =>
        have hNotAll : ∃ j < 4, cnts j < 256 := by rcases not_rowTerm4_some_lt256 hDiv 0 with ⟨j, hj, hlt⟩; have := hMin j hj; simp only [Nat.zero_add] at hlt; exact ⟨j, hj, by omega⟩
        step_to_173_of_check hStepJ hAlign hAbBound hSkBound hSkLen rfl rfl rfl rfl hCnts hNotAll 166 a166 (rowA173 i₀) sl166 rowSl173 F hMainOk.1
          (fun args173 stack173 hLen173 hArgs173 hSl173 => diverge_from_b173 hAlign hAbBound hSkBound hSkLen i₀ hDiv hRefOk F 0 cnts args173 stack173 hLen173 hCnts hMin hArgs173 hSl173)
          args166 stack166 hLen166 hArgs166 hSl166)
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
  cases h88 : gRunExpect none 20 90 88 b88InitArgs b88InitSlots with | none => simp [h88] at hB88 | some r90 =>
  rcases r90 with ⟨a90_0, sl90_0⟩; simp only [h88, Bool.and_eq_true] at hB88
  have hA90Eq := gValList_eq_of_beq hB88.1; subst hA90Eq
  refine step_b0_to_b88 hAb hsk_len hct_len fun stack88 hLen88 h2192 h264 => ?_
  let ctx0 := mkGCtx pl (ab 0) skPtr skBs (fun _ => Array.replicate 25 0#64) (fun _ => 0)
  have hStepJ : ∀ b vs, wpPStep (kyberDecDivEnvCtx pl) ab (wpP (kyberDecDivEnvCtx pl) ab) b vs ⊢ wpP (kyberDecDivEnvCtx pl) ab b vs :=
    fun b vs => ProofLib.V4.wpBlockPartial_fold arm64V4Arch .erased (kyberDecDivEnvCtx pl) {} mlkemV5KyberDec_l1 ab _ _ _ b vs
  have hSl88 : GSlotsMatches ctx0 stack88 b88InitSlots := fun sl hm => by
    simp only [b88InitSlots, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨by decide, by simpa [GVal.Matches, gBases, ctx0] using h2192⟩
    · exact ⟨by decide, by simpa [GVal.Matches, gBases, ctx0] using h264⟩
  refine gRun_sound (ctx := ctx0) hStepJ rfl hAlign hAbBound hSkBound hsk_len rfl (fun _ _ => Nat.zero_le _) none (fun _ h => nomatch h)
    20 90 88 90 b88InitArgs (rowA90 0) b88InitSlots sl90_0 (ptsTo ctPtr dqCt ctBs) (gRunExpect_to_gRun h88)
    (fun args90_0 stack90_0 hLen90_0 hArgs90_0 hSl90_0' => ?_) _ stack88 hLen88 (.cons rfl (.cons rfl (.cons rfl .nil))) hSl88
  rcases exists_first_div_row hsk_len hdiv with ⟨i₀, hi₀, hPrev, hNot⟩
  have hRowOk : ∀ r < 4, checkRowMain r = true ∧ checkRowRefill r = true := fun r hr => by
    match r, hr with | 0, _ => exact ⟨row0_main_ok, row0_refill_ok⟩ | 1, _ => exact ⟨row1_main_ok, row1_refill_ok⟩ | 2, _ => exact ⟨row2_main_ok, row2_refill_ok⟩ | 3, _ => exact ⟨row3_main_ok, row3_refill_ok⟩
  have hGo : ∀ rem r, r + rem = i₀ → ∀ args stack, stack.length = 34800 →
      List.Forall₂ (GVal.Matches ctx0) (rowA90 r) args → GSlotsMatches ctx0 stack rowSl90 →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack ∗ ptsTo skPtr dqSk skBs ∗ ptsTo ctPtr dqCt ctBs) ⊢ wpP (kyberDecDivEnvCtx pl) ab 90 args := by
    intro rem; induction rem with
    | zero => intro r hEq args stack hl ha hs; subst hEq
              exact diverge_row hAlign hAbBound hSkBound hsk_len r hNot (hRowOk r hi₀).1 (hRowOk r hi₀).2 (ptsTo ctPtr dqCt ctBs) args stack hl ha hs
    | succ rem' ih => intro r hEq args stack hl ha hs
                      exact step_term_row hAlign hAbBound hSkBound hsk_len r (by omega) (hPrev r (by omega)) (hRowOk r (by omega)).1 (hRowOk r (by omega)).2
                        (ptsTo ctPtr dqCt ctBs) (ih (r + 1) (by omega)) args stack hl ha hs
  exact hGo i₀ 0 (by omega) args90_0 stack90_0 hLen90_0 hArgs90_0 (GSlotsMatches_of_sub hB88.2 hSl90_0')

/-! ## Section 5: 4-Instruction Wrapper, `stop_of_partial_false`, & Public Exports -/

private theorem kyber1024_decaps_partial_execAt {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqDk dqCt : Dfrac} {dkBs ctBs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 36096 ≤ stackNeed)
    (hdk_len : dkBs.length = 3168) (hct_len : ctBs.length = 1568) (hdiv : ¬ Kyber1024DecapsTerminates dkBs) :
    (stopAllowed (partialStop (fun _ => False)) ∗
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
      (stopAllowed (partialStop (fun _ => False)) ∗ Kyber1024LoadedCtx pl)
      (V4CallSpec.toAbiSpec mlkemV5KyberDec_cc (mlkemV5KyberDec_hints.frameSize + 1136) v4Spec) := by
    refine abiCallOk_of_abiLowerSoundPartialNoTpidrWith (kyberDecDiv_lowerSoundPartial hpl hk) fun args ab hAb => ?_
    have hFalse : ∀ P Q : SepProp, (stopAllowed (partialStop (fun _ => False)) ∗ ⌜False⌝ ∗ P) ⊢ Q := fun _ _ =>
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
      (stopAllowed (partialStop (fun _ => False)) ∗ (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkBs ∗ ptsTo rb.x1 dqCt ctBs ∗ ptsToUninit rb.x8 32)) (fun _ => ⌜False⌝) := by
    have hDup3 : Kyber1024LoadedCtx pl ⊢ (CodeAtomLoaded kyberDecapsAtom pl ∗ Kyber1024LoadedCtx pl ∗ Kyber1024LoadedCtx pl) := by
      conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]
      refine sepConj_mono (kyberCtx_decaps_code pl) ?_
      conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]
      exact Entails.refl _
    refine AtomSep.Reaches.mono_pre (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hDup3 (Entails.refl _)))
      (by sep_cancel : _ ⊢ (CodeAtomLoaded kyberDecapsAtom pl ∗ regsOwn rb ∗
        ((stopAllowed (partialStop (fun _ => False)) ∗ Kyber1024LoadedCtx pl) ∗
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
    exact Entails.trans (by sep_cancel : _ ⊢ (((stopAllowed (partialStop (fun _ => False)) ∗ Kyber1024LoadedCtx pl) ∗ regsOwn rb1 ∗ StackBelow rb.sp stackNeed ∗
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
  refine AtomSep.ExecAt.stop_of_partial_false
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
