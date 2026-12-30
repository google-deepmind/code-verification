/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.Spec
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs

import ProofLib.Arm64
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKgV5Sample
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak
import LibsignalBinary.Proofs.Common.V5Kit
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
import GeneratedLean.VDec.MlKemV5KyberKgDecomp
import GeneratedLean.VDec.MlKemV5KyberKeyGenWrapDecomp
import GeneratedLean.CryptoAtoms
import VerifiedLibraries.MuslRust

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyberV5KeyGen

open AtomSep (SepProp SepPersistent SepNoStop Entails Dfrac MachineRegs
  regsOwn ptsTo ptsToUninit StackBelow Reaches ExecAt AbiSpec AbiCallOk
  stopAllowed partialStopMon stopAllowedMon emp)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded AtomId)
open AtomSep.ABI.V2 (CallSig FnSpecAt AtomVeneersLoaded fnSpecAt_of_abiCallOk)
open AsmCore.Process (ProcessOutcome)
open CryptoGames.MLKEM (Kyber1024KeyGenTerminates Shake128MatrixTerminates)
open CryptoGames.SHA3 (KeccakState sha3_512List keccakF1600 keccakF1600Round keccakAbsorb
  keccakExtractRate keccakPermuteN keccakRoundConstants)
open ProofLib.V4 (V4Fn V4Block Op Term Val W MemW BlockId VarId SymId AllocaId CallConvId
  CallConv CallConvTable CorePureOp V4CallSpec
  wpOps wpTerm wpBlockStep wpBlockPartial wpFnPartial
  wpBlockPartial_fold wpBlockPartial_loop wpBlockTerm_to_wpBlockPartial
  wpFnPartial_mono
  evalCorePureOp envGet envGetList)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64CallCfg Arm64AtomHints
  Arm64AtomCalleeDesc Arm64DataRefDesc
  arm64V4Arch allocaRes FrameChunksAbLayout AtomLiveVeneersLoaded
  atomLiveVeneersLoaded_of_relocs
  callConvToCallSig? readCallConvArgs readCallConvRets
  checkArm64AtomPartialProgress
  Arm64AbiLowerSoundPartialMonNoTpidrWith
  arm64AtomBridge_abiLowerSoundPartialMonNoTpidrWith_liveVeneers
  abiCallOk_of_abiLowerSoundPartialMonNoTpidrWith
  abiCallOk_of_abiLowerSoundTermNoTpidrWith)
open ProofLib.Core.V5 (Mem2RegPlan RegEnv PromotedOp PromotedFn StepOutcome
  BufCell BufMem BufRawSem BufFuncMReaches BufReaches BufReachesAux
  interpBufMem promoteFn promoteBlock promoteOps
  evalPromotedOps evalPromotedTerm evalPromotedOps_sound absEnvMatches_nil
  wpFuncM wpFuncM_of_bufFuncMReaches)
open ProofLib.Arm64.V5 (arm64BufRawSem arm64WpFuncM arm64WpSyscall_frame_l
  wpOps_isaRaw_preserveLow64)
open LibsignalBinary.Proofs.Crypto.Spec (kyberKeyGenSym)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase
  (SampleNttDivergesAtPlKeygen SampleNttStuckAtPlKeygen SampleNttStuckPostKeygen
   sampleNttStuckPostKeygen_absorb)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
  (kyberKeyGenAtom kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
   kyberKeyGenCallOffs
   ctx_kyberKeyGen ctx_kyberKeyGenNeon ctx_memset ctx_memcpy ctx_keccak
   ctx_keccakRc ctx_sampleRo)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_72_06Atom keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
  (keccak2_72_06SingleSpec keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKgV5Sample
  (KyberKgSampleMemsetOk KyberKgSampleMemcpyOk KyberKgSampleKeccak72Ok KyberKgSampleRoCtx
   checkMem2Reg_kyberKg_sample)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
  (SymVal SymBuf SymBufsMatch symEnvGet stepMlKemOpsFast runBrChain
   keptAllocaPlan bufReaches_keptAllocaPlan arm64WpFuncM_of_stepMlKemOpsFast
   bufFuncMReaches_of_stepMlKemOpsFast bufReaches_br_of_stepMlKemOpsFast
   bufReaches_condBr_of_stepMlKemOpsFast bufReaches_runBrChain
   wpOps_cons_pure_arm64 wpOps_cons_pure_val_arm64 wpOps_cons_store_uninit_arm64)
open GeneratedLean.VDec.MlKemV5KyberKgDecomp
  (mlkemV5KyberKg_cc mlkemV5KyberKg_ccEntries mlkemV5KyberKg_ccTable
   mlkemV5KyberKg_hints mlkemV5KyberKg_l1 mlkemV5KyberKg_atom_ok mlkemV5KyberKg_no_tpidr)
open GeneratedLean.VDec.MlKemV5KyberKeyGenWrapDecomp
  (mlkemV5KyberKeyGenWrap_cc mlkemV5KyberKeyGenWrap_ccEntries mlkemV5KyberKeyGenWrap_ccTable
   mlkemV5KyberKeyGenWrap_hints mlkemV5KyberKeyGenWrap_l1 mlkemV5KyberKeyGenWrap_l2
   mlkemV5KyberKeyGenWrap_lowerSoundWith)
open VerifiedLibraries.MuslRust
  (memsetAtom memcpyAtom memsetUninitSpec memcpyUninitSpec
   memset_uninit_sym_ok memcpy_uninit_sym_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
  (updateBytes_length updateBytes_slice_eq updateBytes_slice_disjoint
   list_slice_eq_of_getElem? bv64_add_ofNat_add bv64_add_toNat_le
   ptsTo_split_slice ptsTo_merge_slice ptsTo_split_two_disjoint
   interpBufMem_singleton_init
   ExtVal ExtBuf ExtCfg extEnvGet extEnvAllExact allocaMapOfBase symMapOfBase
   allocaMapOfBase_sound symMapOfBase_sound
   stepExtOpsFast stepExtBr wpOps_of_stepExtOpsFast bufReaches_br_of_stepExtOpsFast
   wpOps_cons_call_arm64
   StackSeg interpStackSegs interpStackSegs_append
   stepUninitOpsFast wpOps_of_stepUninitOpsFast
   segsContig interpStackSegs_to_uninit stackMatchesSegs materializeStackSegs
   partitionSegs partitionSegs_interp splitSegAt_wf)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak
  (wpBlockStep_enter_arm64 jump_of_bufReaches wpBlockPartial_of_bufReaches
   bufReaches_bind RejNode rejAutoRank expandRejNode checkRejNodes
   bufReaches_rejNodes_flat_of_check
   KeccakLoopCfg checkKeccak24Flat bufReaches_keccak24_of_check
   wpBlockPartial_rejRefill_diverge)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
  (KParamDesc KExitDesc evalLoopParams evalLoopExitArgs)

/-! ## Section 1: `wpBlockPartial` / `wpBlockStep` ↔ `BufReaches` Bridge -/

private theorem planFieldsRes_kept25440 (ab : AllocaId → BitVec 64) (regs : RegEnv) :
    ProofLib.Core.V5.planFieldsRes arm64V4Arch.logic mlkemV5KyberKg_l1.allocas
      (keptAllocaPlan 25440) ab regs = emp := by
  have hParts : ProofLib.Core.V5.allSlotPartitions mlkemV5KyberKg_l1.allocas (keptAllocaPlan 25440) =
      [(0, [.kept 0 0 25440])] := rfl
  simp [ProofLib.Core.V5.planFieldsRes, hParts, ProofLib.Core.V5.slotFieldsRes,
    arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]

/-! ## Section 2: `kyberKgDivEnvCtx` & PR #2448 Partial Lowering -/

private theorem abiCallOk_strengthen_ctx
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx₁ ctx₂ : SepProp} {spec : AbiSpec} {flavor : AtomSep.AbiFlavor}
    (hCtx : ctx₂ ⊢ ctx₁) (hOk : AbiCallOk onExit entry ctx₁ spec flavor) :
    AbiCallOk onExit entry ctx₂ spec flavor := by
  rw [AtomSep.AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hst
  exact AtomSep.Reaches.conseq
    (by ipm enter as [h2, hR, hS, hP]; ipm have h1 consuming h2 by hCtx; ipm frame!)
    (fun _ => AtomSep.Entails.refl _)
    (hOk rb cap hsp hst)

private theorem fnSpecAt_of_abiCallOk_v4_cc1_bupd
    {onExit : ProcessOutcome → Prop} {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {stackNeed : Nat} {sig : CallSig} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? (mlkemV5KyberKg_ccEntries[1]!).2 stackNeed .sysv = some sig)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb, v4Spec.pre [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] ⊢ |==> abiSpec.pre rb)
    (hPost : ∀ rb rb', abiSpec.post rb rb' ⊢
      v4Spec.post [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0])
    (hOk : AbiCallOk onExit addr ctx abiSpec) :
    ctx ⊢ FnSpecAt onExit addr (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig v4Spec) := by
  have hSigEq : sig = CallSig.c 3 1 stackNeed .sysv :=
    (Option.some.inj (by rw [show callConvToCallSig? (mlkemV5KyberKg_ccEntries[1]!).2 stackNeed .sysv = some (CallSig.c 3 1 stackNeed .sysv) from rfl] at hSig; exact hSig)).symm
  subst hSigEq
  exact AtomSep.ABI.V2.fnSpecAt_of_abiCallOk_conseq (abi := { abiSpec with pre := fun rb => |==> abiSpec.pre rb })
    hStack (fun rb => hPre rb) (fun rb rb' _ => hPost rb rb') (ProofLib.Arm64.V5.abiCallOk_bupd_pre hOk)

private theorem fnSpecAt_of_abiCallOk_v4_cc20_bupd
    {onExit : ProcessOutcome → Prop} {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {stackNeed : Nat} {sig : CallSig} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? (mlkemV5KyberKeyGenWrap_ccEntries[1]!).2 stackNeed .sysv = some sig)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb, v4Spec.pre [.int .w64 rb.x0, .int .w64 rb.x1] ⊢ |==> abiSpec.pre rb)
    (hPost : ∀ rb rb', abiSpec.post rb rb' ⊢ v4Spec.post [.int .w64 rb.x0, .int .w64 rb.x1] [])
    (hOk : AbiCallOk onExit addr ctx abiSpec) :
    ctx ⊢ FnSpecAt onExit addr (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig v4Spec) := by
  have hSigEq : sig = CallSig.c 2 0 stackNeed .sysv :=
    (Option.some.inj (by rw [show callConvToCallSig? (mlkemV5KyberKeyGenWrap_ccEntries[1]!).2 stackNeed .sysv = some (CallSig.c 2 0 stackNeed .sysv) from rfl] at hSig; exact hSig)).symm
  subst hSigEq
  exact AtomSep.ABI.V2.fnSpecAt_of_abiCallOk_conseq (abi := { abiSpec with pre := fun rb => |==> abiSpec.pre rb })
    hStack (fun rb => hPre rb) (fun rb rb' _ => hPost rb rb') (ProofLib.Arm64.V5.abiCallOk_bupd_pre hOk)

private def memsetBupdUninitV4Spec : V4CallSpec SepProp where
  cc := 1
  pre args :=
    match args with
    | [.int .w64 dst, .int .w64 _, .int .w64 len] =>
      ⌜dst.toNat + len.toNat ≤ 2 ^ 64⌝ ∗ |==> ptsToUninit dst len.toNat
    | _ => ⌜False⌝
  post args rets :=
    match args, rets with
    | [.int .w64 dst, .int .w64 ch, .int .w64 len], [.int .w64 ret] =>
      ptsTo dst .full (List.replicate len.toNat (ch.truncate 8)) ∗ ⌜ret = dst⌝
    | _, _ => ⌜False⌝

private def memcpyBupdUninitV4Spec (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre args :=
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 len] =>
      ⌜srcBs.length = len.toNat ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧ src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
        (|==> ptsToUninit dst len.toNat) ∗ ptsTo src .full srcBs
    | _ => ⌜False⌝
  post args rets :=
    match args, rets with
    | [.int .w64 dst, .int .w64 src, .int .w64 _], [.int .w64 ret] =>
      ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ ⌜ret = dst⌝
    | _, _ => ⌜False⌝

private def keccak72SingleBupdV4Spec (dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := 1
  pre args :=
    match args with
    | [.int .w64 desc, .int .w64 out0, .int .w64 out1] =>
      ⌜msg.length < 72 ∧ p.toNat + msg.length ≤ 2 ^ 64⌝ ∗
        ptsTo desc .full (keccakSlicePairBytes p msg.length p msg.length) ∗
        ptsTo p dq msg ∗
        (|==> ptsToUninit out0 64) ∗
        (|==> ptsToUninit out1 64)
    | _ => ⌜False⌝
  post args rets :=
    match args, rets with
    | [.int .w64 desc, .int .w64 out0, .int .w64 out1], [_] =>
      ptsTo desc .full (keccakSlicePairBytes p msg.length p msg.length) ∗
        ptsTo p dq msg ∗
        ptsTo out0 .full (sha3_512List msg) ∗
        ptsTo out1 .full (sha3_512List msg)
    | _, _ => ⌜False⌝

private def kyberKgDivDataAtomId : SymId → Option AtomId
  | 3 => some Generated.Crypto.cst16_off2910Atom.id | 5 => some Generated.Crypto.cst16_off2920Atom.id
  | 6 => some Generated.Crypto.cst16_off2930Atom.id | 7 => some Generated.Crypto.cst16_off2950Atom.id
  | 8 => some Generated.Crypto.cst16_off2940Atom.id | 10 => some Generated.Crypto.cst16_off29a0Atom.id
  | 11 => some Generated.Crypto.cst16_off29e0Atom.id | 12 => some Generated.Crypto.cst16_off29f0Atom.id
  | 13 => some Generated.Crypto.cst16_off2a00Atom.id | 14 => some Generated.Crypto.cst16_off2a10Atom.id
  | 15 => some Generated.Crypto.cst16_off2a20Atom.id | 16 => some Generated.Crypto.cst16_off2a30Atom.id
  | 17 => some Generated.Crypto.cst16_off2a40Atom.id | 18 => some Generated.Crypto.cst16_off2a50Atom.id
  | 19 => some Generated.Crypto.cst16_off2a60Atom.id | 20 => some Generated.Crypto.cst16_off2a70Atom.id
  | 21 => some Generated.Crypto.cst16_off2a80Atom.id | 22 => some Generated.Crypto.cst16_off2a90Atom.id
  | 23 => some Generated.Crypto.cst16_off2aa0Atom.id | 24 => some Generated.Crypto.cst16_off2ab0Atom.id
  | 25 => some Generated.Crypto.cst16_off2960Atom.id | 26 => some Generated.Crypto.cst16_off2ac0Atom.id
  | 27 => some Generated.Crypto.cst16_off2970Atom.id | 28 => some Generated.Crypto.cst16_off2980Atom.id
  | 29 => some Generated.Crypto.cst16_off2990Atom.id | 30 => some Generated.Crypto.cst16_off29b0Atom.id
  | 31 => some Generated.Crypto.cst16_off29c0Atom.id | 32 => some Generated.Crypto.cst16_off29d0Atom.id
  | 33 => some Generated.Crypto.cst16_off2ad0Atom.id | _ => none

private def kyberKgDivSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match kyberKgDivDataAtomId s with
  | some id => pl.atomAddr id
  | none =>
    match s with
    | 4  => pl.atomAddr keccakRcAtom.id
    | 34 => pl.atomAddr FromSeedDefs.zetaAtom.id
    | 35 => pl.atomAddr FromSeedDefs.zetaAtom.id + 134#64
    | _  => 0#64

private def kyberKgDivEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := kyberKgDivSymAddr pl
  calls sym ccId spec :=
    (sym = 0 ∧ ccId = 1 ∧ spec = memsetBupdUninitV4Spec) ∨
    (sym = 1 ∧ ccId = 1 ∧ ∃ srcBs, spec = memcpyBupdUninitV4Spec srcBs) ∨
    (sym = 2 ∧ ccId = 1 ∧ ∃ dq p msg, spec = keccak72SingleBupdV4Spec dq p msg)
  callsInd _ _ _ := False

private theorem liveRelocs_in_kyberKeyGenCallOffs :
    kyberKeyGenNeonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if mlkemV5KyberKg_hints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
          kyberKeyGenCallOffs.contains r.offset
        else true
      else true) = true := by
  decide +kernel

private theorem liveVeneers_kyberKg {pl : LinkPlacement} (hpl : KyberKeyGenPlacement pl) :
    (emp : SepProp) ⊢ AtomLiveVeneersLoaded kyberKeyGenNeonAtom mlkemV5KyberKg_hints pl := by
  apply atomLiveVeneersLoaded_of_relocs
  intro r hMem hKind hLive
  have hall := List.all_eq_true.mp liveRelocs_in_kyberKeyGenCallOffs r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : (mlkemV5KyberKg_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
    rw [List.any_eq_true]
    rcases hLive with ⟨b, hb, hd, hlo, hhi⟩
    exact ⟨b, hb, by simp [hd, hlo, hhi]⟩
  rw [hk, hl] at hall
  have hIn : r.offset ∈ kyberKeyGenCallOffs := by simpa using hall
  exact hpl.veneerAt_none hIn

private theorem kyberKgDiv_partialProgress :
    checkArm64AtomPartialProgress mlkemV5KyberKg_hints mlkemV5KyberKg_l1 = true := by
  decide

private theorem kyberKgDiv_pres :
    ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ mlkemV5KyberKg_cc.preservedLocs := by
  intro l hl
  simp only [Arm64Loc.aapcs64Preserved, mlkemV5KyberKg_cc, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem kyberKgDiv_lowerSound
    {pl : LinkPlacement} (hpl : KyberKeyGenPlacement pl) :
    Arm64AbiLowerSoundPartialMonNoTpidrWith (fun _ => False)
      (pl.atomAddr kyberKeyGenNeonAtom.id)
      (KyberKeyGenLoadedCtx pl)
      (kyberKgDivEnvCtx pl)
      mlkemV5KyberKg_cc 26736 .sysv
      (FrameChunksAbLayout mlkemV5KyberKg_hints.frameSize mlkemV5KyberKg_hints.chunks)
      mlkemV5KyberKg_l1 := by
  have hLower := arm64AtomBridge_abiLowerSoundPartialMonNoTpidrWith_liveVeneers
    (fun _ => False) kyberKeyGenNeonAtom pl (KyberKeyGenLoadedCtx pl)
    mlkemV5KyberKg_ccTable mlkemV5KyberKg_cc mlkemV5KyberKg_hints mlkemV5KyberKg_l1
    (kyberKgDivEnvCtx pl) 1136 (fun _ => 1136)
    (by rfl)
    kyberKgDiv_pres
    (ctx_kyberKeyGenNeon pl)
    (AtomSep.Entails.trans (show KyberKeyGenLoadedCtx pl ⊢ (emp : SepProp) from by ipm enter as [_]; ipm frame!)
      (liveVeneers_kyberKg hpl))
    mlkemV5KyberKg_atom_ok
    mlkemV5KyberKg_no_tpidr
    (by intro d _; exact Nat.le_refl 1136)
    (by
      intro desc calleeCc sig spec hMem hCc hSig hCalls
      dsimp only [mlkemV5KyberKg_hints] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl
      · rcases hCalls with ⟨_, _, rfl⟩ | ⟨hSym, _⟩ | ⟨hSym, _⟩
        · have hCcEq : calleeCc = (mlkemV5KyberKg_ccEntries[1]!).2 := by simpa [mlkemV5KyberKg_ccTable, mlkemV5KyberKg_ccEntries] using hCc.symm
          subst hCcEq; refine ⟨rfl, ?_⟩
          simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.ofInt_ofNat, BitVec.add_zero]
          exact AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) (fnSpecAt_of_abiCallOk_v4_cc1_bupd (v4Spec := memsetBupdUninitV4Spec) hSig (by dsimp [memsetUninitSpec]; decide)
            (fun rb => by dsimp [memsetBupdUninitV4Spec, memsetUninitSpec]; ipm enter as [hB, hU]; ipm update hU' from hyp hU; ipm update intro; ipm frame!)
            (fun _ _ => AtomSep.Entails.refl _) (abiCallOk_strengthen_ctx (ctx_memset pl) (memset_uninit_sym_ok hpl.sym_memset)))
        · exact absurd hSym (by decide)
        · exact absurd hSym (by decide)
      · rcases hCalls with ⟨hSym, _⟩ | ⟨_, _, srcBs, rfl⟩ | ⟨hSym, _⟩
        · exact absurd hSym (by decide)
        · have hCcEq : calleeCc = (mlkemV5KyberKg_ccEntries[1]!).2 := by simpa [mlkemV5KyberKg_ccTable, mlkemV5KyberKg_ccEntries] using hCc.symm
          subst hCcEq; refine ⟨rfl, ?_⟩
          simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.ofInt_ofNat, BitVec.add_zero]
          exact AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) (fnSpecAt_of_abiCallOk_v4_cc1_bupd (v4Spec := memcpyBupdUninitV4Spec srcBs) hSig (by dsimp [memcpyUninitSpec]; decide)
            (fun rb => by dsimp [memcpyBupdUninitV4Spec, memcpyUninitSpec]; ipm enter as [hP, hU, hS]; ipm update hU' from hyp hU; ipm update intro; ipm frame!)
            (fun _ _ => AtomSep.Entails.refl _) (abiCallOk_strengthen_ctx (ctx_memcpy pl) (memcpy_uninit_sym_ok .full srcBs hpl.sym_memcpy)))
        · exact absurd hSym (by decide)
      · rcases hCalls with ⟨hSym, _⟩ | ⟨hSym, _⟩ | ⟨_, _, dq, p, msg, rfl⟩
        · exact absurd hSym (by decide)
        · exact absurd hSym (by decide)
        · have hCcEq : calleeCc = (mlkemV5KyberKg_ccEntries[1]!).2 := by simpa [mlkemV5KyberKg_ccTable, mlkemV5KyberKg_ccEntries] using hCc.symm
          subst hCcEq; refine ⟨rfl, ?_⟩
          simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.ofInt_ofNat, BitVec.add_zero]
          exact AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) (fnSpecAt_of_abiCallOk_v4_cc1_bupd (v4Spec := keccak72SingleBupdV4Spec dq p msg) hSig (by dsimp [keccak2_72_06SingleSpec]; decide)
            (fun rb => by dsimp [keccak72SingleBupdV4Spec, keccak2_72_06SingleSpec]; ipm enter as [hP, hD, hM, hU0, hU1]; ipm update hU0' from hyp hU0; ipm update hU1' from hyp hU1; ipm update intro; ipm frame!)
            (fun _ _ => AtomSep.Entails.refl _) (abiCallOk_strengthen_ctx (ctx_keccak pl) ((keccak_neon_holds hpl.keccak).keccak2_72_06_single_ok (fun _ => False) .full dq p msg)))
      · rcases hCalls with ⟨hSym, _⟩ | ⟨hSym, _⟩ | ⟨hSym, _⟩ <;> exact absurd hSym (by decide)
      · rcases hCalls with ⟨hSym, _⟩ | ⟨hSym, _⟩ | ⟨hSym, _⟩ <;> exact absurd hSym (by decide))
    (hDataRefs := by
      intro desc hMem
      dsimp only [mlkemV5KyberKg_hints] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [kyberKgDivEnvCtx, kyberKgDivSymAddr, kyberKgDivDataAtomId,
          AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
          BitVec.ofInt_ofNat, BitVec.add_zero]; rfl))
    (hIndCalls := by intro desc _ _ _ hMem; cases hMem)
    (hGotRefs := by intro desc hMem; cases hMem)
    (hSyms := by
      intro desc hMem
      dsimp only [mlkemV5KyberKg_hints] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl <;>
        (simp only [kyberKgDivEnvCtx, kyberKgDivSymAddr, kyberKgDivDataAtomId,
          AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
          BitVec.ofInt_ofNat, BitVec.add_zero]; rfl))
    (hProg := kyberKgDiv_partialProgress)
  have hFrame : mlkemV5KyberKg_hints.frameSize + 1136 = 26736 := rfl
  rw [hFrame] at hLower
  exact hLower

private def kyberKgDivInnerV4Spec (pl : LinkPlacement) (dqSeed : Dfrac)
    (outPtr seedPtr : BitVec 64) (seed : List.Vector (BitVec 8) 64) : V4CallSpec SepProp where
  cc := 0
  pre args :=
    ⌜args = [.int .w64 outPtr, .int .w64 seedPtr]⌝ ∗
      ptsToUninit outPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList ∗
      KyberKgSampleRoCtx (kyberKgDivEnvCtx pl)
  post _ _ := ⌜False⌝

/-! ## Section 3: Stack Call Helpers & Shared Byte Lemmas via `MlKemV5SymEngine` -/

private theorem disjointRange_symm {a la b lb : Nat}
    (h : MlKemV5BufSim.disjointRange a la b lb = true) :
    MlKemV5BufSim.disjointRange b lb a la = true := by
  simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq] at h ⊢
  omega

private theorem updateBytes_length_eq (bs : List (BitVec 8)) (off : Nat) (patch : List (BitVec 8))
    (hBnd : off + patch.length ≤ bs.length) :
    (ProofLib.Core.V5.updateBytes bs off patch).length = bs.length :=
  updateBytes_length hBnd

private theorem updateBytes_slice_eq' (bs : List (BitVec 8)) (off : Nat) (patch : List (BitVec 8))
    (hBnd : off + patch.length ≤ bs.length) :
    ((ProofLib.Core.V5.updateBytes bs off patch).drop off).take patch.length = patch :=
  updateBytes_slice_eq hBnd

private theorem updateBytes_slice_disjoint' (bs : List (BitVec 8)) (off lo n : Nat)
    (patch : List (BitVec 8)) (hBnd : off + patch.length ≤ bs.length)
    (hDisj : MlKemV5BufSim.disjointRange lo n off patch.length = true) :
    ((ProofLib.Core.V5.updateBytes bs off patch).drop lo).take n = (bs.drop lo).take n := by
  simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq] at hDisj
  exact updateBytes_slice_disjoint hBnd hDisj

private theorem bitvec_add_ofNat_toNat (a k : BitVec 64) (off : Nat) :
    a + BitVec.ofNat 64 (off + k.toNat) = a + BitVec.ofNat 64 off + k := by
  have hk : BitVec.ofNat 64 k.toNat = k := by simp
  rw [BitVec.ofNat_add, hk, BitVec.add_assoc]

private theorem bitvec_add_ofNat_toNat_comm (a k : BitVec 64) (off : Nat) :
    a + BitVec.ofNat 64 (off + k.toNat) = k + (a + BitVec.ofNat 64 off) := by
  rw [BitVec.add_comm k, bitvec_add_ofNat_toNat]

private theorem extractCallOutSlots_nil (abs : List ProofLib.Core.V5.AbsPtr) (args : List VarId) :
    ProofLib.Core.V5.extractCallOutSlots [] abs args = [] := by
  have h := (ProofLib.Core.V5.extractCallOutSlots_spec [] abs args).2
  cases hEq : ProofLib.Core.V5.extractCallOutSlots [] abs args with
  | nil => rfl
  | cons p _ => have := h p (by simp [hEq]); simp at this

private theorem promoteOps_nil_fields :
    ∀ (ops : List Op) (abs : List ProofLib.Core.V5.AbsPtr),
      promoteOps [] [] abs ops = ops.map .orig
  | [], _ => rfl
  | op :: rest, abs => by
    cases op <;> simp only [promoteOps, ProofLib.Core.V5.lookupRetArity,
      extractCallOutSlots_nil, List.isEmpty_nil, ↓reduceIte, List.map_cons]
    all_goals try exact congrArg _ (promoteOps_nil_fields rest _)
    all_goals (split <;> simp [ProofLib.Core.V5.findPromotedField,
      ProofLib.Core.V5.findPromotedField.go, promoteOps_nil_fields])

private theorem ptsTo_to_uninit_bupd {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hLen : bs.length = n) : ptsTo addr .full bs ⊢ |==> ptsToUninit addr n :=
  AtomSep.stackFrame_ptsTo_to_uninit_len hLen

private theorem wpFuncM_call_memset_stack {α : Type}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {post : α → SepProp} {tailPost : List Val → SepProp}
    {off len : Nat} {ch : BitVec 64} {stack : List (BitVec 8)} {F : SepProp} {k : List Val → ProofLib.Core.V5.FuncM α}
    (hab : (ab 0).toNat + 25440 ≤ 2 ^ 64) (hStackLen : stack.length = 25440) (hBnd : off + len ≤ 25440) (_hPos : 0 < len)
    (hCont : (ptsTo (ab 0) .full (ProofLib.Core.V5.updateBytes stack off (List.replicate len (ch.truncate 8))) ∗ F) ⊢
      wpFuncM arm64V4Arch (kyberKgDivEnvCtx pl) cfg onExit post tailPost (k [.int .w64 (ab 0 + BitVec.ofNat 64 off)])) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ wpFuncM arm64V4Arch (kyberKgDivEnvCtx pl) cfg onExit post tailPost
      (.call 0 1 [.int .w64 (ab 0 + BitVec.ofNat 64 off), .int .w64 ch, .int .w64 (BitVec.ofNat 64 len)] k) := by
  have hLenToNat : (BitVec.ofNat 64 len).toNat = len := by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hDstBnd : (ab 0 + BitVec.ofNat 64 off).toNat + (BitVec.ofNat 64 len).toNat ≤ 2 ^ 64 := by rw [hLenToNat]; exact bv64_add_toNat_le hab hBnd
  let Fr : SepProp := ptsTo (ab 0) .full (stack.take off) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (off + len)) .full (stack.drop (off + len)) ∗ F
  refine AtomSep.Entails.trans (by
      rw [ptsTo_split_slice (off := off) (len := len) (by omega) (by omega)]; simp only [memsetBupdUninitV4Spec, hLenToNat, Fr]
      have hU : ptsTo (ab 0 + BitVec.ofNat 64 off) .full ((stack.drop off).take len) ⊢ |==> ptsToUninit (ab 0 + BitVec.ofNat 64 off) len :=
        ptsTo_to_uninit_bupd (by simp; omega)
      refine AtomSep.Entails.trans ?_ (AtomSep.sepConj_mono (AtomSep.sepConj_mono (AtomSep.Entails.refl _) hU) (AtomSep.Entails.refl _))
      ipm enter as [[hP, hM, hS], hF]; ipm frame!)
    (ProofLib.Core.V5.wpFuncM_call_intro (A := arm64V4Arch) (envCtx := kyberKgDivEnvCtx pl) (cfg := cfg) (onExit := onExit)
      (P := Fr) (spec := memsetBupdUninitV4Spec) (hCall := Or.inl ⟨rfl, rfl, rfl⟩) (hK := fun rets => by
        rcases rets with _ | ⟨⟨w, rv⟩ | _ | _, _ | _⟩
        all_goals first
          | (cases w <;> first
              | (simp only [memsetBupdUninitV4Spec, hLenToNat, Fr]; ipm enter as [[hP, hS, hF], [hNew, pure hEq]]; subst hEq
                 ipm goal apply by hCont; rw [← ptsTo_merge_slice (base := ab 0) (dq := .full) (bs := stack)
                   (patch := List.replicate len (ch.truncate 8)) (off := off) (len := len) (by omega) (by omega) List.length_replicate]; ipm frame!)
              | (simp only [memsetBupdUninitV4Spec]; ipm enter as [_, pure hF]; exact False.elim hF))
          | (simp only [memsetBupdUninitV4Spec]; ipm enter as [_, pure hF]; exact False.elim hF)))

private theorem wpFuncM_call_memcpy_stack {α : Type}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {post : α → SepProp} {tailPost : List Val → SepProp}
    {dstOff srcOff len : Nat} {stack : List (BitVec 8)} {F : SepProp} {k : List Val → ProofLib.Core.V5.FuncM α}
    (hab : (ab 0).toNat + 25440 ≤ 2 ^ 64) (hStackLen : stack.length = 25440)
    (hDstBnd : dstOff + len ≤ 25440) (hSrcBnd : srcOff + len ≤ 25440) (_hPos : 0 < len)
    (hDisj : MlKemV5BufSim.disjointRange dstOff len srcOff len = true)
    (hCont : (ptsTo (ab 0) .full (ProofLib.Core.V5.updateBytes stack dstOff ((stack.drop srcOff).take len)) ∗ F) ⊢
      wpFuncM arm64V4Arch (kyberKgDivEnvCtx pl) cfg onExit post tailPost (k [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)])) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ wpFuncM arm64V4Arch (kyberKgDivEnvCtx pl) cfg onExit post tailPost
      (.call 1 1 [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff), .int .w64 (ab 0 + BitVec.ofNat 64 srcOff), .int .w64 (BitVec.ofNat 64 len)] k) := by
  set srcBs := (stack.drop srcOff).take len
  have hSrcLen : srcBs.length = len := by simp [srcBs]; omega
  have hLenToNat : (BitVec.ofNat 64 len).toNat = len := by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hDisjOr : dstOff + len ≤ srcOff ∨ srcOff + len ≤ dstOff := by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq] at hDisj; exact hDisj
  rcases ptsTo_split_two_disjoint (base := ab 0) (dq := .full) (bs := stack) (o1 := dstOff) (l1 := len) (o2 := srcOff) (l2 := len) (by omega) (by omega) hDisjOr (by omega) with ⟨rest, hSplit, hMerge⟩
  refine AtomSep.Entails.trans (by
      rw [hSplit]; simp only [memcpyBupdUninitV4Spec, hLenToNat]
      have hD := bv64_add_toNat_le hab hDstBnd; have hS := bv64_add_toNat_le hab hSrcBnd
      have hU : ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full ((stack.drop dstOff).take len) ⊢ |==> ptsToUninit (ab 0 + BitVec.ofNat 64 dstOff) len :=
        ptsTo_to_uninit_bupd (by simp; omega)
      refine AtomSep.Entails.trans ?_ (AtomSep.sepConj_mono (AtomSep.sepConj_mono (AtomSep.Entails.refl _) (AtomSep.sepConj_mono hU (AtomSep.Entails.refl _))) (AtomSep.Entails.refl _))
      ipm enter as [[hDst, hSrc, hRest], hF]; ipm frame!)
    (ProofLib.Core.V5.wpFuncM_call_intro (A := arm64V4Arch) (envCtx := kyberKgDivEnvCtx pl) (cfg := cfg) (onExit := onExit)
      (P := rest ∗ F) (spec := memcpyBupdUninitV4Spec srcBs) (hCall := Or.inr (Or.inl ⟨rfl, rfl, srcBs, rfl⟩)) (hK := fun rets => by
        rcases rets with _ | ⟨⟨w, rv⟩ | _ | _, _ | _⟩
        all_goals first
          | (cases w <;> first
              | (simp only [memcpyBupdUninitV4Spec]; ipm enter as [[hRest, hF], [hDst', hSrc', pure hEq]]; subst hEq
                 ipm goal apply by hCont; rw [← hMerge srcBs hSrcLen]; ipm frame!)
              | (simp only [memcpyBupdUninitV4Spec]; ipm enter as [_, pure hF]; exact False.elim hF))
          | (simp only [memcpyBupdUninitV4Spec]; ipm enter as [_, pure hF]; exact False.elim hF)))

/-! ## Section 4: Pure Divergence & Keccak/Rejection Algebra -/

private def Col4Terminates (rho : List (BitVec 8)) (c : Nat) : Prop :=
  ∀ r < 4, CryptoGames.MLKEM.Shake128SeedTerminates
    (rho.take 32 ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r])

private theorem exists_first_div_col {seed : List.Vector (BitVec 8) 64}
    (hdiv : ¬ Kyber1024KeyGenTerminates seed) :
    ∃ c0 < 4,
      (∀ c < c0, Col4Terminates ((sha3_512List (seed.toList.take 32)).take 32) c) ∧
      ¬ Col4Terminates ((sha3_512List (seed.toList.take 32)).take 32) c0 := by
  set rho := (sha3_512List (seed.toList.take 32)).take 32
  have hNotAll : ¬ (∀ c < 4, Col4Terminates rho c) := by
    intro hAll
    apply hdiv
    intro i j hi hj
    exact hAll i hi j hj
  by_cases h0 : Col4Terminates rho 0
  · by_cases h1 : Col4Terminates rho 1
    · by_cases h2 : Col4Terminates rho 2
      · by_cases h3 : Col4Terminates rho 3
        · exfalso; apply hNotAll; intro c hc
          match c with
          | 0 => exact h0
          | 1 => exact h1
          | 2 => exact h2
          | 3 => exact h3
          | _ + 4 => omega
        · refine ⟨3, by omega, fun c hc => ?_, h3⟩
          match c with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | _ + 3 => omega
      · refine ⟨2, by omega, fun c hc => ?_, h2⟩
        match c with | 0 => exact h0 | 1 => exact h1 | _ + 2 => omega
    · refine ⟨1, by omega, fun c hc => ?_, h1⟩
      match c with | 0 => exact h0 | _ + 1 => omega
  · exact ⟨0, by omega, fun c hc => by omega, h0⟩

private theorem parseRej12Candidates_shake128FirstBlocks_mono
    (seed34 : List (BitVec 8)) {m n : Nat} (h : m ≤ n) :
    (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks seed34 m)).length ≤
    (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks seed34 n)).length := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_shake128FirstBlocks_succ]
    simp only [List.length_append]
    omega

private theorem col4_budget_of_terminates {rho : List (BitVec 8)} {c : Nat}
    (hTerm : Col4Terminates rho c) :
    ∃ W : Nat, ∀ r < 4,
      256 ≤ (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks
          (rho.take 32 ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r]) (W + 3))).length := by
  rcases hTerm 0 (by omega) with ⟨w0, hw0⟩
  rcases hTerm 1 (by omega) with ⟨w1, hw1⟩
  rcases hTerm 2 (by omega) with ⟨w2, hw2⟩
  rcases hTerm 3 (by omega) with ⟨w3, hw3⟩
  refine ⟨max (max w0 w1) (max w2 w3), fun r hr => ?_⟩
  interval_cases r
  · exact Nat.le_trans hw0 (parseRej12Candidates_shake128FirstBlocks_mono _ (by omega))
  · exact Nat.le_trans hw1 (parseRej12Candidates_shake128FirstBlocks_mono _ (by omega))
  · exact Nat.le_trans hw2 (parseRej12Candidates_shake128FirstBlocks_mono _ (by omega))
  · exact Nat.le_trans hw3 (parseRej12Candidates_shake128FirstBlocks_mono _ (by omega))

private theorem false_of_not_col4Terminates_all256 {rho : List (BitVec 8)} {c extra : Nat}
    (hDiv : ¬ Col4Terminates rho c)
    (hAll : ∀ r < 4,
      256 ≤ (CryptoGames.MLKEM.parseRej12Candidates
        (CryptoGames.MLKEM.shake128FirstBlocks
          (rho.take 32 ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r]) (extra + 3))).length) :
    False := by
  apply hDiv
  intro r hr
  exact ⟨extra, hAll r hr⟩

private theorem sha3_512List_length (msg : List (BitVec 8)) :
    (sha3_512List msg).length = 64 := by
  simp [sha3_512List, CryptoGames.SHA3.keccakSponge]

private def shake128AbsorbRaw (seed34 : List (BitVec 8)) : KeccakState :=
  let blk := (CryptoGames.SHA3.keccakPadBlocks 168 0x1f#8 seed34).headD []
  Array.ofFn (n := 25) fun ⟨idx, _⟩ =>
    if idx < 21 then CryptoGames.SHA3.packLane64 blk (8 * idx) else 0#64

private theorem keccakF1600_shake128AbsorbRaw {seed34 : List (BitVec 8)} (hLen : seed34.length = 34) :
    keccakF1600 (shake128AbsorbRaw seed34) = keccakAbsorb 21 0x1f#8 seed34 := by
  unfold keccakAbsorb CryptoGames.SHA3.keccakPadBlocks
  have hDiv : seed34.length / (8 * 21) = 0 := by omega
  have hMod : seed34.length % (8 * 21) = 34 := by omega
  simp only [show (8 * 21 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
    hDiv, List.range_zero, List.map_nil, List.nil_append, List.foldl_cons, List.foldl_nil]
  unfold CryptoGames.SHA3.keccakAbsorbBlock shake128AbsorbRaw CryptoGames.SHA3.keccakPadBlocks
  simp only [show (168 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
    show seed34.length / 168 = 0 by omega, List.range_zero, List.map_nil, List.nil_append,
    List.headD_cons]
  apply congrArg keccakF1600
  apply Array.ext'
  simp only [Array.toList_ofFn]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_ofFn]
    have hZero : CryptoGames.SHA3.keccakZeroState.getD i 0#64 = 0#64 := by
      simp [CryptoGames.SHA3.keccakZeroState, Array.getD]
    rw [hZero]
    split <;> simp


/-! ## Section 5: Prologue (`b0 → b1 → b2 → b4(c = 0)`) via `MlKemV5SymEngine` -/

private def kgBlk (i : Nat) : V4Block :=
  mlkemV5KyberKg_l1.blocks.getD i ⟨[], [], .unreachable⟩

private def kgAlloca0 : AllocaId → Int → Option ExtVal :=
  allocaMapOfBase (fun | 0 => some (.ptr 0 0) | _ => none)

private theorem kgAlloca0_sound {bases : Nat → BitVec 64} {ab : AllocaId → BitVec 64}
    (h0 : bases 0 = ab 0) :
    ∀ slot off ev, kgAlloca0 slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)) :=
  allocaMapOfBase_sound fun slot ev h => by
    match slot with
    | 0 => cases h; simp [ExtVal.Matches, h0]
    | _ + 1 => cases h

private def kgC2910 : BitVec 128 := AsmCore.word128OfBytesLE Generated.Crypto.cst16_off2910Atom.bytes 0
private def kgC2920 : BitVec 128 := AsmCore.word128OfBytesLE Generated.Crypto.cst16_off2920Atom.bytes 0
private def kgC2930 : BitVec 128 := AsmCore.word128OfBytesLE Generated.Crypto.cst16_off2930Atom.bytes 0
private def kgC2940 : BitVec 128 := AsmCore.word128OfBytesLE Generated.Crypto.cst16_off2940Atom.bytes 0
private def kgC2950 : BitVec 128 := AsmCore.word128OfBytesLE Generated.Crypto.cst16_off2950Atom.bytes 0

private def b4Args (ab0 rcPtr : BitVec 64) (c : Nat) : List Val :=
  [.int .w64 (BitVec.ofNat 64 c), .int .w64 (ab0 + 2384#64), .int .w64 rcPtr,
   .int .w64 (ab0 + 21072#64), .int .w64 (ab0 + 25040#64), .int .w64 (ab0 + 23504#64),
   .int .w64 (ab0 + 23768#64), .int .w64 (ab0 + 25504#64), .int .w64 544#64,
   .int .w64 (ab0 + 23515#64), .int .w64 256#64]

private structure KgPrologueStack (ab0 : BitVec 64) (rho : List (BitVec 8)) (stack : List (BitVec 8)) : Prop where
  len : stack.length = 25440
  c2950 : (stack.drop 64).take 16 = Val.encodeLE .w128 (.v128 kgC2950)
  c2940 : (stack.drop 80).take 16 = Val.encodeLE .w128 (.v128 kgC2940)
  c2930 : (stack.drop 96).take 16 = Val.encodeLE .w128 (.v128 kgC2930)
  c2920 : (stack.drop 112).take 16 = Val.encodeLE .w128 (.v128 kgC2920)
  ptr136 : (stack.drop 136).take 8 = Val.encodeLE .w64 (.int .w64 (ab0 + 23515#64))
  ptr144 : (stack.drop 144).take 8 = Val.encodeLE .w64 (.int .w64 (ab0 + 21083#64))
  ptr152 : (stack.drop 152).take 8 = Val.encodeLE .w64 (.int .w64 (ab0 + 21336#64))
  c2910 : (stack.drop 192).take 16 = Val.encodeLE .w128 (.v128 kgC2910)
  rho3 : (stack.drop 208).take 16 = Val.encodeLE .w128 (.v128 (Ntt768SimdBase.dup2x64 (AsmCore.word64OfBytesLE rho 24)))
  rho2 : (stack.drop 224).take 16 = Val.encodeLE .w128 (.v128 (Ntt768SimdBase.dup2x64 (AsmCore.word64OfBytesLE rho 16)))
  rho1 : (stack.drop 240).take 16 = Val.encodeLE .w128 (.v128 (Ntt768SimdBase.dup2x64 (AsmCore.word64OfBytesLE rho 8)))
  rho0 : (stack.drop 256).take 16 = Val.encodeLE .w128 (.v128 (Ntt768SimdBase.dup2x64 (AsmCore.word64OfBytesLE rho 0)))

private theorem kgPrologueStack_preserve {ab0 : BitVec 64} {rho stack stack' : List (BitVec 8)}
    (hP : KgPrologueStack ab0 rho stack) (hLen' : stack'.length = 25440)
    (hLo : (stack'.drop 64).take 96 = (stack.drop 64).take 96)
    (hHi : (stack'.drop 192).take 80 = (stack.drop 192).take 80) :
    KgPrologueStack ab0 rho stack' := by
  have sub : ∀ {lo n a k : Nat}, lo ≤ a → a + k ≤ lo + n →
      (stack'.drop lo).take n = (stack.drop lo).take n →
      (stack'.drop a).take k = (stack.drop a).take k := fun {lo n a k} h1 h2 hEq => by
    have hL : (stack'.drop a).take k = (((stack'.drop lo).take n).drop (a - lo)).take k := by
      rw [List.drop_take, List.take_take, List.drop_drop, Nat.add_sub_cancel' h1, Nat.min_eq_left (by omega)]
    have hR : (stack.drop a).take k = (((stack.drop lo).take n).drop (a - lo)).take k := by
      rw [List.drop_take, List.take_take, List.drop_drop, Nat.add_sub_cancel' h1, Nat.min_eq_left (by omega)]
    rw [hL, hEq, ← hR]
  exact {
    len := hLen'
    c2950 := by rw [sub (by omega) (by omega) hLo]; exact hP.c2950
    c2940 := by rw [sub (by omega) (by omega) hLo]; exact hP.c2940
    c2930 := by rw [sub (by omega) (by omega) hLo]; exact hP.c2930
    c2920 := by rw [sub (by omega) (by omega) hLo]; exact hP.c2920
    ptr136 := by rw [sub (by omega) (by omega) hLo]; exact hP.ptr136
    ptr144 := by rw [sub (by omega) (by omega) hLo]; exact hP.ptr144
    ptr152 := by rw [sub (by omega) (by omega) hLo]; exact hP.ptr152
    c2910 := by rw [sub (by omega) (by omega) hHi]; exact hP.c2910
    rho3 := by rw [sub (by omega) (by omega) hHi]; exact hP.rho3
    rho2 := by rw [sub (by omega) (by omega) hHi]; exact hP.rho2
    rho1 := by rw [sub (by omega) (by omega) hHi]; exact hP.rho1
    rho0 := by rw [sub (by omega) (by omega) hHi]; exact hP.rho0
  }

private theorem lane64_word128OfBytesLE_0 (bs : List (BitVec 8)) (off : Nat) :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (AsmCore.word128OfBytesLE bs off) 0 =
      AsmCore.word64OfBytesLE bs off := by
  have h := AtomSep.Pure.lane64_word128OfBytesLE bs off (i := 0) (by decide)
  rw [Nat.mul_zero, Nat.add_zero] at h; rw [← h]
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64, AtomSep.Pure.lane64]

private theorem lane64_word128OfBytesLE_1 (bs : List (BitVec 8)) (off : Nat) :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (AsmCore.word128OfBytesLE bs off) 1 =
      AsmCore.word64OfBytesLE bs (off + 8) := by
  have h := AtomSep.Pure.lane64_word128OfBytesLE bs off (i := 1) (by decide)
  rw [Nat.mul_one] at h; rw [← h]
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64, AtomSep.Pure.lane64,
    show 64 + i < 128 by omega]

private theorem word64OfBytesLE_take32 (bs : List (BitVec 8)) {off : Nat} (hOff : off + 8 ≤ 32) :
    AsmCore.word64OfBytesLE (bs.take 32) off = AsmCore.word64OfBytesLE bs off := by
  have hB : ∀ j, j < 8 → (bs.take 32).getD (off + j) 0#8 = bs.getD (off + j) 0#8 := by
    intro j hj; simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show off + j < 32 by omega, ↓reduceIte]
  simp only [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE]
  have h0 := hB 0 (by omega); have h1 := hB 1 (by omega); have h2 := hB 2 (by omega); have h3 := hB 3 (by omega)
  have h4 := hB 4 (by omega); have h5 := hB 5 (by omega); have h6 := hB 6 (by omega); have h7 := hB 7 (by omega)
  simp only [Nat.add_zero] at h0; simp only [Nat.add_assoc] at h4 h5 h6 h7 ⊢
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

-- Strictly linear (`List.rec`, single-match) StackSeg helpers on top of `MlKemV5SymEngine.StackSeg`
private def natEqB (a b : Nat) : Bool := Nat.ble a b && Nat.ble b a
private theorem natEqB_eq_true (a b : Nat) : natEqB a b = true ↔ a = b := by
  simp only [natEqB, Bool.and_eq_true, Nat.ble_eq]; omega

private def segsContigB (lo : Nat) (segs : List StackSeg) (hi : Nat) : Bool :=
  List.rec (fun cur => natEqB cur hi)
    (fun s _ ih cur => match s with | .uninit o l | .zero o l | .init o l _ => natEqB cur o && ih (o + l))
    segs lo

private theorem segsContig_of_bool : ∀ {lo hi : Nat} {segs : List StackSeg},
    segsContigB lo segs hi = true → (∀ s ∈ segs, s.wf) → segsContig lo segs hi
  | lo, hi, [], hB, _ => by simpa [segsContigB, natEqB_eq_true, segsContig] using hB
  | lo, hi, s :: rest, hB, hWf => by
    have hsWf := hWf s List.mem_cons_self
    have hrWf : ∀ x ∈ rest, x.wf := fun x hx => hWf x (List.mem_cons_of_mem _ hx)
    cases s with
    | uninit o l | zero o l =>
      simp only [segsContigB, Bool.and_eq_true, natEqB_eq_true] at hB
      exact ⟨hB.1.symm, hsWf, hB.1 ▸ segsContig_of_bool hB.2 hrWf⟩
    | init o l bs =>
      simp only [segsContigB, Bool.and_eq_true, natEqB_eq_true] at hB
      exact ⟨hB.1.symm, hsWf.1, hsWf.2, hB.1 ▸ segsContig_of_bool hB.2 hrWf⟩

private def segsAllInitB : List StackSeg → Bool :=
  List.rec true (fun s _ ih => match s with | .uninit _ _ => false | _ => ih)

private def segsNoInitCross (cuts : List Nat) (segs : List StackSeg) : Bool :=
  List.rec true (fun s _ ih =>
    match s with | .init o l _ => cuts.all (fun c => Nat.ble c o || Nat.ble (o + l) c) && ih | _ => ih) segs

private theorem segsNoInitCross_mem {cuts : List Nat} {segs : List StackSeg}
    (h : segsNoInitCross cuts segs = true) :
    ∀ c ∈ cuts, ∀ s ∈ segs, ∀ o l bs, s = .init o l bs → c ≤ o ∨ o + l ≤ c := by
  induction segs with
  | nil => intro _ _ _ hs; cases hs
  | cons s rest ih =>
    intro c hc x hx o l bs hEq
    cases s with
    | uninit _ _ | zero _ _ =>
      rcases List.mem_cons.mp hx with rfl | hR
      · cases hEq
      · exact ih h c hc x hR o l bs hEq
    | init o' l' bs' =>
      simp only [segsNoInitCross, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hR
      · cases hEq
        simpa only [Bool.or_eq_true, Nat.ble_eq] using List.all_eq_true.mp h.1 c hc
      · exact ih h.2 c hc x hR o l bs hEq

private def segSliceOne (lo hi : Nat) (s : StackSeg) (ih : List StackSeg) : List StackSeg :=
  match s with
  | .uninit o l =>
    let mLo := if Nat.ble o lo then lo else o
    let mHi := if Nat.ble (o + l) hi then o + l else hi
    if Nat.blt mLo mHi then .uninit mLo (mHi - mLo) :: ih else ih
  | .zero o l =>
    let mLo := if Nat.ble o lo then lo else o
    let mHi := if Nat.ble (o + l) hi then o + l else hi
    if Nat.blt mLo mHi then .zero mLo (mHi - mLo) :: ih else ih
  | .init o l bs => if Nat.blt 0 l && Nat.ble lo o && Nat.ble (o + l) hi then .init o l bs :: ih else ih

private def segSlice (lo hi : Nat) (segs : List StackSeg) : List StackSeg :=
  List.rec [] (fun s _ ih => segSliceOne lo hi s ih) segs

private theorem segSlice_cons (lo hi : Nat) (s : StackSeg) (rest : List StackSeg) :
    segSlice lo hi (s :: rest) = segSliceOne lo hi s (segSlice lo hi rest) := rfl

private theorem ite_ble_eq_max (a b : Nat) : (if Nat.ble a b then b else a) = max a b := by
  by_cases h : a ≤ b
  · rw [ite_eq_left (Nat.ble_eq.mpr h)]; omega
  · rw [ite_eq_right (by simp [Nat.ble_eq]; omega)]; omega

private theorem ite_ble_eq_min (a b : Nat) : (if Nat.ble a b then a else b) = min a b := by
  by_cases h : a ≤ b
  · rw [ite_eq_left (Nat.ble_eq.mpr h)]; omega
  · rw [ite_eq_right (by simp [Nat.ble_eq]; omega)]; omega

private theorem segSlice_wf (lo hi : Nat) : ∀ {segs : List StackSeg},
    (∀ s ∈ segs, s.wf) → ∀ s ∈ segSlice lo hi segs, s.wf
  | [], _ => fun _ h => nomatch h
  | s :: rest, hWf => by
    have hs := hWf s List.mem_cons_self
    have hr := segSlice_wf lo hi (fun x hx => hWf x (List.mem_cons_of_mem _ hx))
    intro x hx; rw [segSlice_cons] at hx
    cases s with
    | uninit o l | zero o l =>
      simp only [segSliceOne, ite_ble_eq_max, ite_ble_eq_min] at hx
      by_cases hC : Nat.blt (max o lo) (min (o + l) hi) = true
      · rw [ite_eq_left hC] at hx; rcases List.mem_cons.mp hx with rfl | h'
        · dsimp [StackSeg.wf] at hs ⊢; simp only [Nat.blt_eq] at hC; omega
        · exact hr x h'
      · rw [ite_eq_right hC] at hx; exact hr x hx
    | init o l bs =>
      dsimp only [segSliceOne] at hx
      by_cases hC : (Nat.blt 0 l && Nat.ble lo o && Nat.ble (o + l) hi) = true
      · rw [ite_eq_left hC] at hx; rcases List.mem_cons.mp hx with rfl | h'
        · exact hs
        · exact hr x h'
      · rw [ite_eq_right hC] at hx; exact hr x hx

private theorem segSlice_all_gen (base : BitVec 64) (lo hi : Nat) : ∀ {a b : Nat} {segs : List StackSeg},
    lo ≤ a → b ≤ hi → segsContig a segs b → interpStackSegs base (segSlice lo hi segs) = interpStackSegs base segs
  | _, _, [], _, _, _ => rfl
  | _, _, s :: rest, hLo, hHi, hC => by
    rw [segSlice_cons]
    cases s with
    | uninit o l =>
      rcases hC with ⟨rfl, _, hR⟩; have hLe := MlKemV5SymEngine.segsContig_end_le hR
      have hIH := segSlice_all_gen base lo hi (by omega) hHi hR
      simp only [segSliceOne, ite_ble_eq_max, ite_ble_eq_min, show max o lo = o by omega, show min (o + l) hi = o + l by omega]
      by_cases hPos : 0 < l
      · rw [ite_eq_left (Nat.blt_eq.mpr (by omega)), Nat.add_sub_cancel_left]; simp only [interpStackSegs, hIH]
      · have hl0 : l = 0 := by omega
        subst hl0; rw [ite_eq_right (by simp [Nat.blt_eq])]; simp only [interpStackSegs, StackSeg.interp, AtomSep.ptsToUninit_zero, AtomSep.emp_sepConj, hIH]
    | zero o l =>
      rcases hC with ⟨rfl, _, hR⟩; have hLe := MlKemV5SymEngine.segsContig_end_le hR
      have hIH := segSlice_all_gen base lo hi (by omega) hHi hR
      simp only [segSliceOne, ite_ble_eq_max, ite_ble_eq_min, show max o lo = o by omega, show min (o + l) hi = o + l by omega]
      by_cases hPos : 0 < l
      · rw [ite_eq_left (Nat.blt_eq.mpr (by omega)), Nat.add_sub_cancel_left]; simp only [interpStackSegs, hIH]
      · have hl0 : l = 0 := by omega
        subst hl0; rw [ite_eq_right (by simp [Nat.blt_eq])]; simp only [interpStackSegs, StackSeg.interp, List.replicate_zero, AtomSep.ptsTo_nil, AtomSep.emp_sepConj, hIH]
    | init o l bs =>
      rcases hC with ⟨rfl, hBsL, _, hR⟩; have hLe := MlKemV5SymEngine.segsContig_end_le hR
      have hIH := segSlice_all_gen base lo hi (by omega) hHi hR; simp only [segSliceOne]
      by_cases hPos : 0 < l
      · rw [ite_eq_left (by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; omega)]; simp only [interpStackSegs, hIH]
      · have hl0 : l = 0 := by omega
        subst hl0; have hNil : bs = [] := List.eq_nil_of_length_eq_zero hBsL
        subst hNil; rw [ite_eq_right (by simp [Nat.blt_eq])]; simp only [interpStackSegs, StackSeg.interp, AtomSep.ptsTo_nil, AtomSep.emp_sepConj, hIH]

private theorem segRange_split (P : BitVec 64 → Nat → SepProp) (hZero : ∀ a, P a 0 = emp)
    (hAdd : ∀ a m n, m + n ≤ 2 ^ 64 → P a (m + n) = (P a m ∗ P (a + BitVec.ofNat 64 m) n))
    (base : BitVec 64) {o l lo cut hi : Nat} (hBnd : l ≤ 2 ^ 64) (hOrd : lo ≤ cut ∧ cut ≤ hi) :
    P (base + BitVec.ofNat 64 (max o lo)) (min (o + l) hi - max o lo) =
      (P (base + BitVec.ofNat 64 (max o lo)) (min (o + l) cut - max o lo) ∗
       P (base + BitVec.ofNat 64 (max o cut)) (min (o + l) hi - max o cut)) := by
  by_cases hA : min (o + l) cut ≤ max o lo
  · rw [show min (o + l) cut - max o lo = 0 by omega, hZero, AtomSep.emp_sepConj]
    by_cases hB : min (o + l) hi ≤ max o cut
    · rw [show min (o + l) hi - max o lo = 0 by omega, show min (o + l) hi - max o cut = 0 by omega, hZero, hZero]
    · rw [show max o lo = max o cut by omega]
  · by_cases hB : min (o + l) hi ≤ max o cut
    · rw [show min (o + l) hi - max o cut = 0 by omega, hZero, AtomSep.sepConj_emp, show min (o + l) hi - max o lo = min (o + l) cut - max o lo by omega]
    · rw [← show (min (o + l) cut - max o lo) + (min (o + l) hi - max o cut) = min (o + l) hi - max o lo by omega, hAdd _ _ _ (by omega),
        show base + BitVec.ofNat 64 (max o lo) + BitVec.ofNat 64 (min (o + l) cut - max o lo) = base + BitVec.ofNat 64 (max o cut) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega]

private theorem segSlice_split (base : BitVec 64) {lo cut hi : Nat} (hOrd : lo ≤ cut ∧ cut ≤ hi) :
    ∀ {segs : List StackSeg}, (∀ s ∈ segs, s.wf) →
      (∀ s ∈ segs, ∀ o l bs, s = .init o l bs → cut ≤ o ∨ o + l ≤ cut) →
      interpStackSegs base (segSlice lo hi segs) = (interpStackSegs base (segSlice lo cut segs) ∗ interpStackSegs base (segSlice cut hi segs))
  | [], _, _ => by simp [segSlice, interpStackSegs, AtomSep.sepConj_emp]
  | s :: rest, hWf, hNo => by
    have hs := hWf s List.mem_cons_self
    have hIH := segSlice_split base hOrd (fun x hx => hWf x (List.mem_cons_of_mem _ hx)) (fun x hx => hNo x (List.mem_cons_of_mem _ hx))
    rw [segSlice_cons, segSlice_cons, segSlice_cons]
    have hSwap4 : ∀ (A B C D : SepProp), ((A ∗ B) ∗ (C ∗ D)) = ((A ∗ C) ∗ (B ∗ D)) := fun A B C D => by
      rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc B C D, AtomSep.sepConj_comm B C, AtomSep.sepConj_assoc]
    cases s with
    | uninit o l =>
      have hR : ∀ a b, interpStackSegs base (segSliceOne a b (.uninit o l) (segSlice a b rest)) =
          (ptsToUninit (base + BitVec.ofNat 64 (max o a)) (min (o + l) b - max o a) ∗ interpStackSegs base (segSlice a b rest)) := fun a b => by
        simp only [segSliceOne, ite_ble_eq_max, ite_ble_eq_min]
        by_cases hLt : max o a < min (o + l) b
        · rw [ite_eq_left (Nat.blt_eq.mpr hLt)]; rfl
        · rw [ite_eq_right (by simp [Nat.blt_eq]; omega), show min (o + l) b - max o a = 0 by omega, AtomSep.ptsToUninit_zero, AtomSep.emp_sepConj]
      rw [hR lo hi, hR lo cut, hR cut hi, hIH, segRange_split ptsToUninit AtomSep.ptsToUninit_zero (fun a m n h => AtomSep.ptsToUninit_add h) base hs hOrd]; exact hSwap4 _ _ _ _
    | zero o l =>
      have hR : ∀ a b, interpStackSegs base (segSliceOne a b (.zero o l) (segSlice a b rest)) =
          (ptsTo (base + BitVec.ofNat 64 (max o a)) .full (List.replicate (min (o + l) b - max o a) 0#8) ∗ interpStackSegs base (segSlice a b rest)) := fun a b => by
        simp only [segSliceOne, ite_ble_eq_max, ite_ble_eq_min]
        by_cases hLt : max o a < min (o + l) b
        · rw [ite_eq_left (Nat.blt_eq.mpr hLt)]; rfl
        · rw [ite_eq_right (by simp [Nat.blt_eq]; omega), show min (o + l) b - max o a = 0 by omega, List.replicate_zero, AtomSep.ptsTo_nil, AtomSep.emp_sepConj]
      rw [hR lo hi, hR lo cut, hR cut hi, hIH,
        segRange_split (fun a n => ptsTo a .full (List.replicate n 0#8)) (fun a => by simp [AtomSep.ptsTo_nil])
          (fun a m n h => by rw [List.replicate_add, AtomSep.ptsTo_append (by simp; omega), List.length_replicate]) base hs hOrd]; exact hSwap4 _ _ _ _
    | init o l bs =>
      have hC := hNo (.init o l bs) List.mem_cons_self o l bs rfl; dsimp only [segSliceOne]
      by_cases hIn : 0 < l ∧ lo ≤ o ∧ o + l ≤ hi
      · rcases hC with hGe | hLe
        · rw [ite_eq_left (by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; omega), ite_eq_right (by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; omega),
            ite_eq_left (by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; omega)]; simp only [interpStackSegs, hIH]
          rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (StackSeg.interp _ _), AtomSep.sepConj_assoc]
        · rw [ite_eq_left (by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; omega), ite_eq_left (by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; omega),
            ite_eq_right (by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; omega)]; simp only [interpStackSegs, hIH, ← AtomSep.sepConj_assoc]
      · rw [ite_eq_right (by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; omega), ite_eq_right (by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; omega),
          ite_eq_right (by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; omega), hIH]

private theorem stepUninitOpsFast_wf {ecfg : ExtCfg} {bases : Nat → BitVec 64}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal} :
    ∀ {ops : List Op} {senv senv' : List ExtVal} {segs segs' : List StackSeg},
      (∀ s ∈ segs, s.wf) → stepUninitOpsFast ecfg bases symMap allocaMap ops senv segs = some (senv', segs') → ∀ s ∈ segs', s.wf := by
  have hStWf : ∀ {off : Nat} {w : MemW} {ev : ExtVal} {segs segs' : List StackSeg},
      (∀ s ∈ segs, s.wf) → MlKemV5SymEngine.stepSegStore bases segs off w ev = some segs' → ∀ s ∈ segs', s.wf := by
    intro off w ev segs; induction segs with
    | nil => intro _ _ h; cases h
    | cons hd tl ih =>
      intro segs' hWf hSt
      have hHd := hWf hd List.mem_cons_self; have hTl : ∀ s ∈ tl, s.wf := fun s hs => hWf s (List.mem_cons_of_mem _ hs)
      have hEncLen := Val.encodeLE_length w (ev.eval bases); have hWBytes : w.bytes ≤ 2 ^ 64 := by cases w <;> decide
      cases hd with
      | uninit sOff sLen | zero sOff sLen =>
        simp only [MlKemV5SymEngine.stepSegStore] at hSt; split at hSt
        · rename_i hC; simp only [Bool.and_eq_true, Nat.ble_eq] at hC; cases hSt
          intro s hs; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with ((h1 | rfl) | h2) | h3
          · split at h1 <;> [cases h1; (simp at h1; subst h1; dsimp [StackSeg.wf] at hHd ⊢; omega)]
          · exact ⟨hEncLen, hWBytes⟩
          · split at h2 <;> [cases h2; (simp at h2; subst h2; dsimp [StackSeg.wf] at hHd ⊢; omega)]
          · exact hTl s h3
        · cases hR : MlKemV5SymEngine.stepSegStore bases tl off w ev with
          | none => simp [hR] at hSt
          | some tl' => simp only [hR, Option.map_some, Option.some.injEq] at hSt; subst hSt; intro s hs; rcases List.mem_cons.mp hs with rfl | hr <;> [exact hHd; exact ih hTl hR s hr]
      | init sOff sLen bs =>
        simp only [MlKemV5SymEngine.stepSegStore] at hSt; split at hSt
        · rename_i hC; simp only [Bool.and_eq_true, Nat.ble_eq] at hC; cases hSt
          intro s hs; rcases List.mem_cons.mp hs with rfl | hr
          · exact ⟨by rw [updateBytes_length (by rw [hHd.1]; omega)]; exact hHd.1, hHd.2⟩
          · exact hTl s hr
        · cases hR : MlKemV5SymEngine.stepSegStore bases tl off w ev with
          | none => simp [hR] at hSt
          | some tl' => simp only [hR, Option.map_some, Option.some.injEq] at hSt; subst hSt; intro s hs; rcases List.mem_cons.mp hs with rfl | hr <;> [exact hHd; exact ih hTl hR s hr]
  intro ops; induction ops with
  | nil => intro _ _ _ _ hWf h; cases h; exact hWf
  | cons op rest ih =>
    intro senv senv' segs segs' hWf h
    rw [MlKemV5SymEngine.stepUninitOpsFast_eq] at h; simp only [MlKemV5SymEngine.stepUninitOps, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨e1, segs1⟩, hOp, hRest⟩; rw [← MlKemV5SymEngine.stepUninitOpsFast_eq] at hRest
    refine ih ?_ hRest
    cases op with
    | pure _ _ =>
      dsimp only [MlKemV5SymEngine.stepUninitOp] at hOp
      split at hOp; swap; · cases hOp
      split at hOp <;> cases hOp; exact hWf
    | isaRaw _ _ => simp only [MlKemV5SymEngine.stepUninitOp, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hOp; rcases hOp with ⟨_, _, _, _, _, rfl⟩; exact hWf
    | load _ _ =>
      dsimp only [MlKemV5SymEngine.stepUninitOp] at hOp
      split at hOp; swap; · cases hOp
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hOp; rcases hOp with ⟨_, _, _, rfl⟩; exact hWf
    | store _ _ _ =>
      dsimp only [MlKemV5SymEngine.stepUninitOp] at hOp
      split at hOp; swap; · cases hOp
      split at hOp; swap; · cases hOp
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hOp; rcases hOp with ⟨_, hSt, _, rfl⟩; exact hStWf hWf hSt
    | _ => cases hOp

private def segsAllInitBytes : List StackSeg → List (BitVec 8)
  | [] => []
  | .uninit _ _ :: rest => segsAllInitBytes rest
  | .zero _ l :: rest => List.replicate l 0#8 ++ segsAllInitBytes rest
  | .init _ _ bs :: rest => bs ++ segsAllInitBytes rest

private theorem interpStackSegs_allInit (base : BitVec 64) :
    ∀ {lo hi : Nat} {segs : List StackSeg},
      segsContig lo segs hi → segsAllInitB segs = true → hi - lo ≤ 2 ^ 64 →
      (segsAllInitBytes segs).length = hi - lo ∧
      interpStackSegs base segs = ptsTo (base + BitVec.ofNat 64 lo) .full (segsAllInitBytes segs)
  | lo, hi, [], hC, _, _ => by
    dsimp only [segsContig] at hC; subst hC
    exact ⟨by simp [segsAllInitBytes], by simp [interpStackSegs, segsAllInitBytes, AtomSep.ptsTo_nil]⟩
  | lo, hi, .uninit _ _ :: _, _, hAll, _ => by cases hAll
  | lo, hi, .zero sOff sLen :: rest, hC, hAll, hBnd => by
    rcases hC with ⟨rfl, _, hR⟩
    have hLe := MlKemV5SymEngine.segsContig_end_le hR
    rcases interpStackSegs_allInit base hR hAll (by omega) with ⟨hRLen, hRInt⟩
    refine ⟨by simp [segsAllInitBytes, hRLen]; omega, ?_⟩
    simp only [interpStackSegs, StackSeg.interp, segsAllInitBytes, hRInt]
    have hApp := (AtomSep.ptsTo_append (addr := base + BitVec.ofNat 64 sOff) (dq := .full)
      (bs1 := List.replicate sLen 0#8) (bs2 := segsAllInitBytes rest)
      (by simp only [List.length_replicate, hRLen]; omega)).symm
    simpa only [List.length_replicate, bv64_add_ofNat_add] using hApp
  | lo, hi, .init sOff sLen bs :: rest, hC, hAll, hBnd => by
    rcases hC with ⟨rfl, hBsLen, _, hR⟩
    have hLe := MlKemV5SymEngine.segsContig_end_le hR
    rcases interpStackSegs_allInit base hR hAll (by omega) with ⟨hRLen, hRInt⟩
    refine ⟨by simp [segsAllInitBytes, hBsLen, hRLen]; omega, ?_⟩
    simp only [interpStackSegs, StackSeg.interp, segsAllInitBytes, hRInt]
    have hApp := (AtomSep.ptsTo_append (addr := base + BitVec.ofNat 64 sOff) (dq := .full)
      (bs1 := bs) (bs2 := segsAllInitBytes rest)
      (by simp only [hBsLen, hRLen]; omega)).symm
    simpa only [hBsLen, bv64_add_ofNat_add] using hApp

private theorem stackMatchesSegs_init_mem {lo : Nat} {stack : List (BitVec 8)}
    {sOff sLen : Nat} {bs : List (BitVec 8)} :
    ∀ {segs : List StackSeg},
      StackSeg.init sOff sLen bs ∈ segs →
      stackMatchesSegs lo stack segs →
      (stack.drop (sOff - lo)).take sLen = bs
  | [], hMem, _ => by cases hMem
  | s :: rest, hMem, hM => by
    rcases List.mem_cons.mp hMem with rfl | hR
    · exact hM.1
    · cases s <;> exact stackMatchesSegs_init_mem hR (by first | exact hM | exact hM.2)

private def prologueBases (envCtx : Arm64EnvCtx) (ab0 : BitVec 64) : Nat → BitVec 64
  | 0 => ab0 | 1 => envCtx.symAddr 4 | 2 => envCtx.symAddr 3 | 3 => envCtx.symAddr 5
  | 4 => envCtx.symAddr 6 | 5 => envCtx.symAddr 7 | 6 => envCtx.symAddr 8 | _ => 0#64

private def prologueSymMap : SymId → Int → Option ExtVal :=
  symMapOfBase fun
    | 3 => some (.ptr 2 0) | 4 => some (.ptr 1 0) | 5 => some (.ptr 3 0)
    | 6 => some (.ptr 4 0) | 7 => some (.ptr 5 0) | 8 => some (.ptr 6 0) | _ => none

private theorem prologueSymMap_sound (envCtx : Arm64EnvCtx) (ab0 : BitVec 64) :
    ∀ s addend ev, prologueSymMap s addend = some ev →
      ev.Matches (prologueBases envCtx ab0) (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)) :=
  symMapOfBase_sound fun s ev h => by
    match s with
    | 3 | 4 | 5 | 6 | 7 | 8 => cases h; simp [ExtVal.Matches, prologueBases]
    | 0 | 1 | 2 | 9 | _ + 10 => cases h

private def b1EndBases (envCtx : Arm64EnvCtx) (ab0 : BitVec 64) : Nat → BitVec 64
  | 0 => ab0 | 1 => ab0 + 20976#64 | 2 => envCtx.symAddr 3 | 3 => envCtx.symAddr 5
  | 4 => envCtx.symAddr 6 | 5 => envCtx.symAddr 7 | 6 => envCtx.symAddr 8 | 7 => envCtx.symAddr 4 | _ => 0#64

private def b1EndSymMap : SymId → Int → Option ExtVal :=
  symMapOfBase fun
    | 3 => some (.ptr 2 0) | 4 => some (.ptr 7 0) | 5 => some (.ptr 3 0)
    | 6 => some (.ptr 4 0) | 7 => some (.ptr 5 0) | 8 => some (.ptr 6 0) | _ => none

private theorem b1EndSymMap_sound (envCtx : Arm64EnvCtx) (ab0 : BitVec 64) :
    ∀ s addend ev, b1EndSymMap s addend = some ev →
      ev.Matches (b1EndBases envCtx ab0) (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)) :=
  symMapOfBase_sound fun s ev h => by
    match s with
    | 3 | 4 | 5 | 6 | 7 | 8 => cases h; simp [ExtVal.Matches, b1EndBases]
    | 0 | 1 | 2 | 9 | _ + 10 => cases h

private def b1EndAlloca : AllocaId → Int → Option ExtVal
  | 0, .ofNat n => if 20976 ≤ n && n < 21136 then some (.ptr 1 (n - 20976)) else some (.ptr 0 n)
  | _, _ => none

private theorem b1EndAlloca_sound {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64} :
    ∀ slot off ev, b1EndAlloca slot off = some ev →
      ev.Matches (b1EndBases envCtx (ab 0)) (.int .w64 (ab slot + BitVec.ofInt 64 off)) := by
  intro slot off ev h
  cases slot with
  | zero =>
    cases off with
    | ofNat n =>
      simp only [b1EndAlloca] at h
      by_cases hIn : (20976 ≤ n && n < 21136) = true
      · simp only [hIn, ↓reduceIte, Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hIn
        simp only [ExtVal.Matches, b1EndBases]
        apply congrArg (Val.int .w64)
        rw [BitVec.add_assoc, show (20976#64 : BitVec 64) = BitVec.ofNat 64 20976 from rfl,
          ← BitVec.ofNat_add, show 20976 + (n - 20976) = n by omega]; rfl
      · simp only [Bool.not_eq_true] at hIn
        simp only [hIn, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
    | negSucc _ => cases h
  | succ _ => cases h

private def b1EntryExt (seedPtr : BitVec 64) : List ExtVal :=
  [.ptr 0 10704, .val (.int .w64 0#64), .val (.int .w64 1536#64), .ptr 0 21336,
   .val (.int .w64 seedPtr), .ptr 0 10704, .ptr 0 21072, .ptr 0 25040,
   .ptr 0 23504, .ptr 0 23768, .ptr 0 25504, .val (.v128 0#128)]

private def b1Env1Lit (seedPtr : BitVec 64) : List ExtVal :=
  [.ptr 0 12240, .ptr 0 152, .ptr 0 12256] ++ (b1EntryExt seedPtr).reverse
private def b1Env2Lit (seedPtr : BitVec 64) : List ExtVal :=
  [.ptr 0 10704, .val (.int .w64 2512#64), .ptr 0 8656, .val (.int .w64 464#64),
   .val (.int .w64 2048#64), .val (.int .w32 2048#32), .ptr 0 8192, .ptr 0 8192] ++
  (.ptr 0 10704 :: b1Env1Lit seedPtr)
private def b1Env3Lit (seedPtr : BitVec 64) : List ExtVal :=
  [.ptr 0 20944, .ptr 0 20960, .ptr 0 56, .val (.int .w64 10240#64), .val (.int .w32 10240#32),
   .ptr 0 18896, .val (.int .w64 8192#64), .ptr 0 32, .val (.int .w64 0#64), .val (.int .w32 0#32),
   .val (.int .w32 0#32), .val (.int .w32 0#32), .ptr 0 10704, .val (.int .w64 2512#64),
   .ptr 0 20944, .ptr 0 8192, .val (.int .w64 10240#64), .val (.int .w32 10240#32), .val (.v128 0#128)] ++
  (.ptr 0 8656 :: b1Env2Lit seedPtr)
private def b1Env4Lit (seedPtr : BitVec 64) : List ExtVal :=
  [.ptr 0 23528, .ptr 0 2384, .ptr 0 23520, .ptr 0 40, .ptr 0 21072, .ptr 0 21088, .ptr 0 21104,
   .ptr 0 21120, .ptr 0 23512, .ptr 0 23504, .ptr 0 2384, .ptr 0 21072, .val (.int .w64 592#64),
   .ptr 0 23504, .val (.int .w64 3024#64), .val (.int .w64 32#64), .val (.int .w32 32#32),
   .ptr 0 20480, .ptr 0 20480, .val (.v128 0#128)] ++
  (.ptr 0 10704 :: b1Env3Lit seedPtr)
private def b1Env4EndLit (seedPtr : BitVec 64) : List ExtVal :=
  [.ptr 0 23528, .ptr 0 2384, .ptr 0 23520, .ptr 0 40, .ptr 1 96, .ptr 1 112, .ptr 1 128,
   .ptr 1 144, .ptr 0 23512, .ptr 0 23504, .ptr 0 2384, .ptr 1 96, .val (.int .w64 592#64),
   .ptr 0 23504, .val (.int .w64 3024#64), .val (.int .w64 32#64), .val (.int .w32 32#32),
   .ptr 0 20480, .ptr 0 20480, .val (.v128 0#128)] ++
  (.ptr 0 10704 :: b1Env3Lit seedPtr)

private def b2EntryExt (sha : List (BitVec 8)) : List ExtVal :=
  [.val (.int .w64 0#64), .ptrPage 2 0, .ptr 0 2384, .ptr 1 0,
   .ptr 0 21072, .ptr 0 25040, .ptr 0 23504, .ptr 0 23768, .ptr 0 25504,
   .val (.v128 (Ntt768SimdBase.dup2x64
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (AsmCore.word128OfBytesLE sha 16) 1))),
   .ptrPage 3 0, .val (.int .w64 544#64), .ptr 0 23515, .val (.int .w64 256#64),
   .val (.v128 (Ntt768SimdBase.dup2x64
     (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (AsmCore.word128OfBytesLE sha 16) 0)))]

private def b2EntryExtEnd (w1 : BitVec 128) : List ExtVal :=
  [.val (.int .w64 0#64), .ptrPage 2 0, .ptr 0 2384, .ptr 7 0,
   .ptr 0 21072, .ptr 0 25040, .ptr 0 23504, .ptr 0 23768, .ptr 0 25504,
   .val (.v128 (Ntt768SimdBase.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w1 1))),
   .ptrPage 3 0, .val (.int .w64 544#64), .ptr 0 23515, .val (.int .w64 256#64),
   .val (.v128 (Ntt768SimdBase.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w1 0)))]

private def b4ExtArgs (c : Nat) : List ExtVal :=
  [.val (.int .w64 (BitVec.ofNat 64 c)), .ptr 0 2384, .ptr 1 0, .ptr 0 21072, .ptr 0 25040,
   .ptr 0 23504, .ptr 0 23768, .ptr 0 25504, .val (.int .w64 544#64), .ptr 0 23515, .val (.int .w64 256#64)]

private def b0SegsOf (bases : Nat → BitVec 64) (outPtr seedPtr : BitVec 64) : List StackSeg :=
  ((stepUninitOpsFast { align0 := true, allowAny := false } bases (fun _ _ => none) kgAlloca0
    (kgBlk 0).ops [.val (.int .w64 seedPtr), .val (.int .w64 outPtr)] [.uninit 0 25440]).getD ([], [])).2

private theorem segsContig_append {lo mid hi : Nat} : ∀ {s1 s2 : List StackSeg},
    segsContig lo s1 mid → segsContig mid s2 hi → segsContig lo (s1 ++ s2) hi
  | [], _, h1, h2 => by dsimp [segsContig] at h1; subst h1; exact h2
  | s :: r, _, h1, h2 => by
    cases s with
    | uninit o l | zero o l => rcases h1 with ⟨rfl, hw, hr⟩; exact ⟨rfl, hw, segsContig_append hr h2⟩
    | init o l bs => rcases h1 with ⟨rfl, hl, hw, hr⟩; exact ⟨rfl, hl, hw, segsContig_append hr h2⟩

private theorem envGetList_map_extEval (bases : Nat → BitVec 64) (senv : List ExtVal)
    (vars : List VarId) (svals : List ExtVal) (h : vars.map (extEnvGet senv) = svals) :
    envGetList (senv.map (ExtVal.eval bases)) vars = svals.map (ExtVal.eval bases) := by
  have hElem : ∀ (l : List ExtVal) (v : VarId), envGet (l.map (ExtVal.eval bases)) v = (extEnvGet l v).eval bases := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons _ _ ih => intro v; cases v with | zero => rfl | succ v' => exact ih v'
  rw [← h]; simp only [envGetList, List.map_map]; apply List.map_congr_left; intro v _; exact hElem senv v

private theorem envGetList_rel_extEval (bases : Nat → BitVec 64) {senv : List ExtVal} {env : List Val}
    (hM : MlKemV5SymEngine.ExtEnvMatches bases senv env) (vars : List VarId) (svals : List ExtVal)
    (h : vars.map (extEnvGet senv) = svals) (hEx : extEnvAllExact svals = true) :
    envGetList env vars = svals.map (ExtVal.eval bases) := by
  have hAllEx : ∀ l, extEnvAllExact l = true → ∀ x ∈ l, MlKemV5SymEngine.extValIsExact x = true := by
    intro l; induction l with
    | nil => intro _ _ h; cases h
    | cons a xs ih =>
      intro ha x hx; simp only [extEnvAllExact, Bool.and_eq_true] at ha
      rcases List.mem_cons.mp hx with rfl | h' <;> [exact ha.1; exact ih ha.2 x h']
  have hGet : ∀ {l1 l2}, MlKemV5SymEngine.ExtEnvMatches bases l1 l2 →
      ∀ (v : VarId), (extEnvGet l1 v).Matches bases (envGet l2 v) := by
    intro l1 l2 hRel; induction hRel with
    | nil => intro v; cases v <;> simp [extEnvGet, envGet, ExtVal.Matches]
    | cons hH _ ih => intro v; cases v with | zero => exact hH | succ v' => exact ih v'
  rw [← h]; simp only [envGetList, List.map_map]; apply List.map_congr_left; intro v hv
  have hEvEx : MlKemV5SymEngine.extValIsExact (extEnvGet senv v) = true :=
    hAllEx svals hEx _ (by rw [← h]; exact List.mem_map_of_mem hv)
  exact MlKemV5SymEngine.ExtVal.eq_eval_of_matches hEvEx (hGet hM v)

set_option maxRecDepth 4096 in
private theorem prologue_b0_check (bases : Nat → BitVec 64) (outPtr seedPtr : BitVec 64) :
    ∃ e0,
      stepUninitOpsFast { align0 := true, allowAny := false } bases (fun _ _ => none) kgAlloca0
        (kgBlk 0).ops [.val (.int .w64 seedPtr), .val (.int .w64 outPtr)] [.uninit 0 25440] =
        some (e0, b0SegsOf bases outPtr seedPtr) ∧
      [43, 39, 37, 45, 50, 27, 53, 32, 47, 30, 71, 58].map (extEnvGet e0) = b1EntryExt seedPtr := by
  have h : (stepUninitOpsFast { align0 := true, allowAny := false } bases (fun _ _ => none) kgAlloca0
      (kgBlk 0).ops [.val (.int .w64 seedPtr), .val (.int .w64 outPtr)] [.uninit 0 25440]).map
      (fun p => [43, 39, 37, 45, 50, 27, 53, 32, 47, 30, 71, 58].map (extEnvGet p.1)) =
      some (b1EntryExt seedPtr) := rfl
  cases hEq : stepUninitOpsFast { align0 := true, allowAny := false } bases (fun _ _ => none) kgAlloca0
      (kgBlk 0).ops [.val (.int .w64 seedPtr), .val (.int .w64 outPtr)] [.uninit 0 25440] with
  | none => rw [hEq] at h; cases h
  | some p =>
    rw [hEq] at h; simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨p.1, by simp [b0SegsOf, hEq], h⟩

set_option maxRecDepth 4096 in
private theorem prologue_b1_s1_check (bases : Nat → BitVec 64) (outPtr seedPtr : BitVec 64) :
    ∃ s6,
      stepUninitOpsFast { align0 := true, allowAny := false } bases (fun _ _ => none) kgAlloca0
        ((kgBlk 1).ops.take 6) (b1EntryExt seedPtr).reverse (b0SegsOf bases outPtr seedPtr) =
        some (b1Env1Lit seedPtr, s6) ∧
      segsContigB 0 s6 25440 = true ∧
      segsNoInitCross [48, 56, 152, 160, 2384, 2448, 8656, 10704, 12240, 12752, 20944, 21344, 21352] s6 = true ∧
      segSlice 0 48 s6 = [.uninit 0 48] ∧
      segsContigB 48 (segSlice 48 56 s6) 56 = true ∧
      segSlice 56 152 s6 = [.uninit 56 96] ∧
      segSlice 152 160 s6 = [.init 152 8 (Val.encodeLE .w64 (.int .w64 (bases 0 + 21336#64)))] ∧
      segsContigB 160 (segSlice 160 2384 s6) 2384 = true ∧
      segsContigB 2384 (segSlice 2384 2448 s6) 2448 = true ∧
      segsContigB 2448 (segSlice 2448 8656 s6) 8656 = true ∧
      segsContigB 8656 (segSlice 8656 10704 s6) 10704 = true ∧
      segsContigB 10704 (segSlice 10704 12240 s6) 12240 = true ∧
      segsContigB 12240 (segSlice 12240 12752 s6) 12752 = true ∧
      segsAllInitB (segSlice 12240 12752 s6) = true ∧
      segsContigB 12752 (segSlice 12752 20944 s6) 20944 = true ∧
      segSlice 20944 21344 s6 = [.uninit 20944 400] ∧
      segsContigB 21344 (segSlice 21344 21352 s6) 21352 = true ∧
      segSlice 21352 25440 s6 = [.uninit 21352 4088] ∧
      [14, 13, 12].map (extEnvGet (b1Env1Lit seedPtr)) =
        [.ptr 0 10704, .val (.int .w64 0#64), .val (.int .w64 1536#64)] := by
  have h : (stepUninitOpsFast { align0 := true, allowAny := false } bases (fun _ _ => none) kgAlloca0
      ((kgBlk 1).ops.take 6) (b1EntryExt seedPtr).reverse (b0SegsOf bases outPtr seedPtr)).map
      (fun (e, s) => (e, segsContigB 0 s 25440,
        segsNoInitCross [48, 56, 152, 160, 2384, 2448, 8656, 10704, 12240, 12752, 20944, 21344, 21352] s,
        segSlice 0 48 s, segsContigB 48 (segSlice 48 56 s) 56, segSlice 56 152 s, segSlice 152 160 s,
        segsContigB 160 (segSlice 160 2384 s) 2384, segsContigB 2384 (segSlice 2384 2448 s) 2448,
        segsContigB 2448 (segSlice 2448 8656 s) 8656, segsContigB 8656 (segSlice 8656 10704 s) 10704,
        segsContigB 10704 (segSlice 10704 12240 s) 12240, segsContigB 12240 (segSlice 12240 12752 s) 12752,
        segsAllInitB (segSlice 12240 12752 s), segsContigB 12752 (segSlice 12752 20944 s) 20944,
        segSlice 20944 21344 s, segsContigB 21344 (segSlice 21344 21352 s) 21352, segSlice 21352 25440 s)) =
      some (b1Env1Lit seedPtr, true, true, [.uninit 0 48], true, [.uninit 56 96],
        [.init 152 8 (Val.encodeLE .w64 (.int .w64 (bases 0 + 21336#64)))],
        true, true, true, true, true, true, true, true, [.uninit 20944 400], true, [.uninit 21352 4088]) := rfl
  cases hEq : stepUninitOpsFast { align0 := true, allowAny := false } bases (fun _ _ => none) kgAlloca0
      ((kgBlk 1).ops.take 6) (b1EntryExt seedPtr).reverse (b0SegsOf bases outPtr seedPtr) with
  | none => rw [hEq] at h; cases h
  | some p =>
    rcases p with ⟨e, s⟩; rw [hEq] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hc0, hnx, h0, h48, h56, h152, h160, h238, h244, h865, h107, h122, hai, h127, h209, h213a, h213b⟩
    exact ⟨s, rfl, hc0, hnx, h0, h48, h56, h152, h160, h238, h244, h865, h107, h122, hai, h127, h209, h213a, h213b, rfl⟩

private theorem prologue_b1_s2_check (bases : Nat → BitVec 64) (seedPtr : BitVec 64) :
    stepUninitOpsFast { align0 := true, allowAny := false } bases (fun _ _ => none) kgAlloca0
      (((kgBlk 1).ops.drop 7).take 8) (.ptr 0 10704 :: b1Env1Lit seedPtr) [] =
      some (b1Env2Lit seedPtr, []) ∧
    [2, 0, 4].map (extEnvGet (b1Env2Lit seedPtr)) =
      [.ptr 0 8656, .ptr 0 10704, .val (.int .w64 2048#64)] := ⟨rfl, rfl⟩

set_option maxRecDepth 2048 in
private theorem prologue_b1_s3_check (bases : Nat → BitVec 64) (seedPtr : BitVec 64) :
    ∃ b32 b56 b20944 b20960,
      stepUninitOpsFast { align0 := true, allowAny := false } bases (fun _ _ => none) kgAlloca0
        (((kgBlk 1).ops.drop 16).take 23) (.ptr 0 8656 :: b1Env2Lit seedPtr)
        [.uninit 0 48, .uninit 56 96, .uninit 20944 400] =
        some (b1Env3Lit seedPtr,
          [.uninit 0 32, .init 32 8 b32, .uninit 40 8, .init 56 8 b56, .uninit 64 88,
           .init 20944 16 b20944, .init 20960 16 b20960, .uninit 20976 368]) ∧
      [12, 8, 3].map (extEnvGet (b1Env3Lit seedPtr)) =
        [.ptr 0 10704, .val (.int .w64 0#64), .val (.int .w64 10240#64)] := by
  have h : (stepUninitOpsFast { align0 := true, allowAny := false } bases (fun _ _ => none) kgAlloca0
      (((kgBlk 1).ops.drop 16).take 23) (.ptr 0 8656 :: b1Env2Lit seedPtr)
      [.uninit 0 48, .uninit 56 96, .uninit 20944 400]).map (fun (e, s) =>
        match s with
        | [.uninit 0 32, .init 32 8 _, .uninit 40 8, .init 56 8 _, .uninit 64 88,
           .init 20944 16 _, .init 20960 16 _, .uninit 20976 368] => some e
        | _ => none) = some (some (b1Env3Lit seedPtr)) := rfl
  cases hEq : stepUninitOpsFast { align0 := true, allowAny := false } bases (fun _ _ => none) kgAlloca0
      (((kgBlk 1).ops.drop 16).take 23) (.ptr 0 8656 :: b1Env2Lit seedPtr)
      [.uninit 0 48, .uninit 56 96, .uninit 20944 400] with
  | none => rw [hEq] at h; cases h
  | some p =>
    rcases p with ⟨e, s⟩; rw [hEq] at h
    simp only [Option.map_some, Option.some.injEq] at h
    split at h
    · cases h; exact ⟨_, _, _, _, rfl, rfl⟩
    · cases h

set_option maxRecDepth 2048 in
private theorem prologue_b1_s4_check (bases : Nat → BitVec 64) (seedPtr : BitVec 64) :
    ∃ b40 b21072 b21088 b21104 b21120,
      stepUninitOpsFast { align0 := true, allowAny := false } bases (fun _ _ => none) kgAlloca0
        (((kgBlk 1).ops.drop 40).take 29) (.ptr 0 10704 :: b1Env3Lit seedPtr)
        [.uninit 40 8, .uninit 20976 368, .uninit 21352 4088] =
        some (b1Env4Lit seedPtr,
          [.init 40 8 b40, .uninit 20976 96,
           .init 21072 16 b21072, .init 21088 16 b21088, .init 21104 16 b21104, .init 21120 16 b21120,
           .uninit 21136 208, .uninit 21352 2152,
           .init 23504 8 (Val.encodeLE .w64 (.int .w64 seedPtr)),
           .init 23512 8 (Val.encodeLE .w64 (.int .w64 32#64)),
           .init 23520 8 (Val.encodeLE .w64 (.int .w64 seedPtr)),
           .init 23528 8 (Val.encodeLE .w64 (.int .w64 32#64)),
           .uninit 23536 1904]) ∧
      [13, 11, 10].map (extEnvGet (b1Env4Lit seedPtr)) = [.ptr 0 23504, .ptr 0 21072, .ptr 0 2384] := by
  have h : (stepUninitOpsFast { align0 := true, allowAny := false } bases (fun _ _ => none) kgAlloca0
      (((kgBlk 1).ops.drop 40).take 29) (.ptr 0 10704 :: b1Env3Lit seedPtr)
      [.uninit 40 8, .uninit 20976 368, .uninit 21352 4088]).map (fun (e, s) =>
        match s with
        | [.init 40 8 _, .uninit 20976 96,
           .init 21072 16 _, .init 21088 16 _, .init 21104 16 _, .init 21120 16 _,
           .uninit 21136 208, .uninit 21352 2152, d0, d1, d2, d3, .uninit 23536 1904] => some (e, d0, d1, d2, d3)
        | _ => none) =
      some (some (b1Env4Lit seedPtr,
        .init 23504 8 (Val.encodeLE .w64 (.int .w64 seedPtr)),
        .init 23512 8 (Val.encodeLE .w64 (.int .w64 32#64)),
        .init 23520 8 (Val.encodeLE .w64 (.int .w64 seedPtr)),
        .init 23528 8 (Val.encodeLE .w64 (.int .w64 32#64)))) := rfl
  cases hEq : stepUninitOpsFast { align0 := true, allowAny := false } bases (fun _ _ => none) kgAlloca0
      (((kgBlk 1).ops.drop 40).take 29) (.ptr 0 10704 :: b1Env3Lit seedPtr)
      [.uninit 40 8, .uninit 20976 368, .uninit 21352 4088] with
  | none => rw [hEq] at h; cases h
  | some p =>
    rcases p with ⟨e, s⟩; rw [hEq] at h
    simp only [Option.map_some, Option.some.injEq] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨_, _, _, _, _, rfl, rfl⟩
    · cases h

set_option maxRecDepth 2048 in
private theorem prologue_b1_end_check (b0 b1 : BitVec 64) (seedPtr : BitVec 64)
    (st0 st1 : List (BitVec 8)) (w0 w1 w2 w3 : BitVec 128) :
    let eb0 : ExtBuf := { base := b0, len := 20976, constBytes := some st0, readConst := false }
    let eb1 : ExtBuf := { base := b1, len := 160, constBytes := some st1, readConst := false, slots := [
      (96, .w128, .val (.v128 w0)), (112, .w128, .val (.v128 w1)),
      (128, .w128, .val (.v128 w2)), (144, .w128, .val (.v128 w3))] }
    ∃ eEnd eb0' eb1',
      stepExtOpsFast { align0 := true, allowAny := true } b1EndSymMap b1EndAlloca
        ((kgBlk 1).ops.drop 71) (.ptr 1 128 :: .any :: b1Env4EndLit seedPtr) [eb0, eb1] =
        some (eEnd, [eb0', eb1']) ∧
      [21, 25, 43, 20, 100, 99, 98, 97, 96, 0, 9, 7, 31, 5, 1].map (extEnvGet eEnd) = b2EntryExtEnd w1 ∧
      eb0'.base = b0 ∧ eb0'.dq = .full ∧ eb0'.len = 20976 ∧ eb0'.constBytes = some st0 ∧
      eb1'.base = b1 ∧ eb1'.dq = .full ∧ eb1'.len = 160 ∧
      MlKemV5SymEngine.lookupSlot 136 .w64 eb0'.slots = some (.ptr 0 23515) ∧
      MlKemV5SymEngine.lookupSlot 144 .w64 eb0'.slots = some (.ptr 0 21083) ∧
      MlKemV5SymEngine.lookupSlot 240 .w128 eb0'.slots =
        some (.val (.v128 (Ntt768SimdBase.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w0 1)))) ∧
      MlKemV5SymEngine.lookupSlot 256 .w128 eb0'.slots =
        some (.val (.v128 (Ntt768SimdBase.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w0 0)))) ∧
      MlKemV5SymEngine.allDisjoint eb0'.clobbered 152 8 = true := by
  intro eb0 eb1
  have hMap : (stepExtOpsFast { align0 := true, allowAny := true } b1EndSymMap b1EndAlloca
      ((kgBlk 1).ops.drop 71) (.ptr 1 128 :: .any :: b1Env4EndLit seedPtr) [eb0, eb1]).map (fun p =>
        match p.2 with
        | [eb0', eb1'] =>
          some ([21, 25, 43, 20, 100, 99, 98, 97, 96, 0, 9, 7, 31, 5, 1].map (extEnvGet p.1),
            eb0'.base, eb0'.dq, eb0'.len, eb0'.constBytes, eb1'.base, eb1'.dq, eb1'.len,
            MlKemV5SymEngine.lookupSlot 136 .w64 eb0'.slots,
            MlKemV5SymEngine.lookupSlot 144 .w64 eb0'.slots,
            MlKemV5SymEngine.lookupSlot 240 .w128 eb0'.slots,
            MlKemV5SymEngine.lookupSlot 256 .w128 eb0'.slots,
            MlKemV5SymEngine.allDisjoint eb0'.clobbered 152 8)
        | _ => none) =
      some (some (b2EntryExtEnd w1, b0, .full, 20976, some st0, b1, .full, 160,
        some (.ptr 0 23515), some (.ptr 0 21083),
        some (.val (.v128 (Ntt768SimdBase.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w0 1)))),
        some (.val (.v128 (Ntt768SimdBase.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w0 0)))),
        true)) := rfl
  cases hEq : stepExtOpsFast { align0 := true, allowAny := true } b1EndSymMap b1EndAlloca
      ((kgBlk 1).ops.drop 71) (.ptr 1 128 :: .any :: b1Env4EndLit seedPtr) [eb0, eb1] with
  | none => rw [hEq] at hMap; cases hMap
  | some p =>
    rcases p with ⟨eEnd, ebs⟩; rw [hEq] at hMap
    rcases ebs with _ | ⟨eb0', _ | ⟨eb1', _ | _⟩⟩
    all_goals try (simp at hMap; done)
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
    rcases hMap with ⟨hA, h0b, h0d, h0l, h0c, h1b, h1d, h1l, h136, h144, h240, h256, hd152⟩
    exact ⟨eEnd, eb0', eb1', rfl, hA, h0b, h0d, h0l, h0c, h1b, h1d, h1l, h136, h144, h240, h256, hd152⟩

private theorem prologue_b2_step {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {dqSeed : Dfrac} {seedPtr : BitVec 64} {msg : List (BitVec 8)} {stack1 : List (BitVec 8)}
    (habAlign : (ab 0).toNat % 16 = 0) (hLen1 : stack1.length = 25440)
    (h136 : (stack1.drop 136).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 23515#64)))
    (h144 : (stack1.drop 144).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 21083#64)))
    (h152 : (stack1.drop 152).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 21336#64)))
    (h240 : (stack1.drop 240).take 16 = Val.encodeLE .w128 (.v128 (Ntt768SimdBase.dup2x64 (AsmCore.word64OfBytesLE ((sha3_512List msg).take 32) 8))))
    (h256 : (stack1.drop 256).take 16 = Val.encodeLE .w128 (.v128 (Ntt768SimdBase.dup2x64 (AsmCore.word64OfBytesLE ((sha3_512List msg).take 32) 0))))
    (hCont : ∀ stack2 : List (BitVec 8), KgPrologueStack (ab 0) ((sha3_512List msg).take 32) stack2 →
      (ptsTo (ab 0) .full stack2 ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
      wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) 4 (b4Args (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) 0)) :
    (ptsTo (ab 0) .full stack1 ∗ ptsTo seedPtr dqSeed msg ∗ KyberKgSampleRoCtx (kyberKgDivEnvCtx pl)) ⊢
    wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False)
      2 ((b2EntryExt (sha3_512List msg)).map (ExtVal.eval (prologueBases (kyberKgDivEnvCtx pl) (ab 0)))) := by
  let envCtx := kyberKgDivEnvCtx pl; let bases := prologueBases envCtx (ab 0); let sha := sha3_512List msg
  have hShaLen : sha.length = 64 := sha3_512List_length msg
  let mTail : BufMem := [.init (envCtx.symAddr 4) .discarded keccakRcAtom.bytes, .init (envCtx.symAddr 3) .discarded Generated.Crypto.cst16_off2910Atom.bytes,
    .init (envCtx.symAddr 5) .discarded Generated.Crypto.cst16_off2920Atom.bytes, .init (envCtx.symAddr 6) .discarded Generated.Crypto.cst16_off2930Atom.bytes,
    .init (envCtx.symAddr 7) .discarded Generated.Crypto.cst16_off2950Atom.bytes, .init (envCtx.symAddr 8) .discarded Generated.Crypto.cst16_off2940Atom.bytes]
  let ebufs0 : List ExtBuf := [{ base := bases 0, len := 25440, constBytes := some stack1, readConst := false },
    { base := bases 1, len := 192, dq := .discarded, constBytes := some keccakRcAtom.bytes, readConst := false },
    { base := bases 2, len := 16, dq := .discarded, slots := [(0, .w128, .val (.v128 kgC2910))] },
    { base := bases 3, len := 16, dq := .discarded, slots := [(0, .w128, .val (.v128 kgC2920))] },
    { base := bases 4, len := 16, dq := .discarded, slots := [(0, .w128, .val (.v128 kgC2930))] },
    { base := bases 5, len := 16, dq := .discarded, slots := [(0, .w128, .val (.v128 kgC2950))] },
    { base := bases 6, len := 16, dq := .discarded, slots := [(0, .w128, .val (.v128 kgC2940))] }]
  have hRoSlot : ∀ (addr : BitVec 64) (atom : AtomSep.ObjLink.ObjDataAtom), atom.bytes.length = 16 →
      ExtBuf.Matches bases { base := addr, len := 16, dq := .discarded, slots := [(0, .w128, .val (.v128 (AsmCore.word128OfBytesLE atom.bytes 0)))] }
        (.init addr .discarded atom.bytes) := fun addr atom hL => by
    have hM := ExtBuf.Matches.init_slots (bases := bases) (base := addr) (dq := .discarded) (bs := atom.bytes)
      (slots := [(0, .w128, .val (.v128 (AsmCore.word128OfBytesLE atom.bytes 0)))]) (keepOrig := false) (by omega) (fun off w ev hMem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl, rfl⟩
        refine ⟨by dsimp [MemW.bytes]; omega, ?_⟩; dsimp only [ExtVal.Matches, MemW.bytes]
        rw [← AtomSep.Pure.leBytes128_word128OfBytesLE (xs := atom.bytes) (off := 0) (by omega)]
        exact ProofLib.V4.Val.decodeLE_encodeLE (w := .w128) (v := .v128 (AsmCore.word128OfBytesLE atom.bytes 0)) rfl)
    exact (show @Eq ExtBuf { base := addr, len := atom.bytes.length, dq := .discarded, slots := [(0, .w128, .val (.v128 (AsmCore.word128OfBytesLE atom.bytes 0)))] }
      { base := addr, len := 16, dq := .discarded, slots := [(0, .w128, .val (.v128 (AsmCore.word128OfBytesLE atom.bytes 0)))] } by rw [hL]) ▸ hM
  have hMatch0 : MlKemV5SymEngine.ExtBufsMatch bases ebufs0 (.init (ab 0) .full stack1 :: mTail) := by
    refine MlKemV5SymEngine.extBufsMatch_cons ?_ (MlKemV5SymEngine.extBufsMatch_cons ?_ (MlKemV5SymEngine.extBufsMatch_cons (hRoSlot _ _ (by decide))
      (MlKemV5SymEngine.extBufsMatch_cons (hRoSlot _ _ (by decide)) (MlKemV5SymEngine.extBufsMatch_cons (hRoSlot _ _ (by decide))
        (MlKemV5SymEngine.extBufsMatch_cons (hRoSlot _ _ (by decide)) (MlKemV5SymEngine.extBufsMatch_cons (hRoSlot _ _ (by decide)) (MlKemV5SymEngine.extBufsMatch_nil bases)))))))
    · exact (show @Eq ExtBuf { base := ab 0, len := stack1.length, dq := .full, constBytes := some stack1, readConst := false }
        { base := bases 0, len := 25440, constBytes := some stack1, readConst := false } by rw [hLen1]; rfl) ▸
        ExtBuf.Matches.init_constBytes (bases := bases) (base := ab 0) (dq := .full) (bs := stack1) (readConst := false) (by omega)
    · have hRcL : keccakRcAtom.bytes.length = 192 := by decide +kernel
      exact (show @Eq ExtBuf { base := envCtx.symAddr 4, len := keccakRcAtom.bytes.length, dq := .discarded, constBytes := some keccakRcAtom.bytes, readConst := false }
        { base := bases 1, len := 192, dq := .discarded, constBytes := some keccakRcAtom.bytes, readConst := false } by rw [hRcL]; rfl) ▸
        ExtBuf.Matches.init_constBytes (bases := bases) (base := envCtx.symAddr 4) (dq := .discarded) (bs := keccakRcAtom.bytes) (readConst := false) (by omega)
  have hB2Step : ∃ eb0' eb1' eb2' eb3' eb4' eb5' eb6',
      stepExtBr { align0 := true, allowAny := false } prologueSymMap kgAlloca0 (kgBlk 2) (b2EntryExt sha) ebufs0 = some (4, b4ExtArgs 0, [eb0', eb1', eb2', eb3', eb4', eb5', eb6']) ∧
      eb0'.base = ab 0 ∧ eb0'.dq = .full ∧ eb0'.len = 25440 ∧ eb1'.base = envCtx.symAddr 4 ∧ eb1'.dq = .discarded ∧ eb1'.len = 192 ∧
      eb1'.constBytes = some keccakRcAtom.bytes ∧ eb1'.clobbered = [] ∧
      MlKemV5SymEngine.lookupSlot 64 .w128 eb0'.slots = some (.val (.v128 kgC2950)) ∧ MlKemV5SymEngine.lookupSlot 80 .w128 eb0'.slots = some (.val (.v128 kgC2940)) ∧
      MlKemV5SymEngine.lookupSlot 96 .w128 eb0'.slots = some (.val (.v128 kgC2930)) ∧ MlKemV5SymEngine.lookupSlot 112 .w128 eb0'.slots = some (.val (.v128 kgC2920)) ∧
      MlKemV5SymEngine.lookupSlot 192 .w128 eb0'.slots = some (.val (.v128 kgC2910)) ∧
      MlKemV5SymEngine.lookupSlot 224 .w128 eb0'.slots = some (.val (.v128 (Ntt768SimdBase.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (AsmCore.word128OfBytesLE sha 16) 0)))) ∧
      MlKemV5SymEngine.lookupSlot 208 .w128 eb0'.slots = some (.val (.v128 (Ntt768SimdBase.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (AsmCore.word128OfBytesLE sha 16) 1)))) ∧
      MlKemV5SymEngine.allDisjoint eb0'.clobbered 136 8 = true ∧ MlKemV5SymEngine.allDisjoint eb0'.clobbered 144 8 = true ∧
      MlKemV5SymEngine.allDisjoint eb0'.clobbered 152 8 = true ∧ MlKemV5SymEngine.allDisjoint eb0'.clobbered 240 16 = true ∧
      MlKemV5SymEngine.allDisjoint eb0'.clobbered 256 16 = true ∧ eb0'.constBytes = some stack1 := by
    have hMap : (stepExtBr { align0 := true, allowAny := false } prologueSymMap kgAlloca0 (kgBlk 2) (b2EntryExt sha) ebufs0).map (fun p =>
          match p.2.2 with
          | [eb0', eb1', _, _, _, _, _] => some (p.1, p.2.1, eb0'.base, eb0'.dq, eb0'.len, eb1'.base, eb1'.dq, eb1'.len, eb1'.constBytes, eb1'.clobbered,
              MlKemV5SymEngine.lookupSlot 64 .w128 eb0'.slots, MlKemV5SymEngine.lookupSlot 80 .w128 eb0'.slots, MlKemV5SymEngine.lookupSlot 96 .w128 eb0'.slots,
              MlKemV5SymEngine.lookupSlot 112 .w128 eb0'.slots, MlKemV5SymEngine.lookupSlot 192 .w128 eb0'.slots, MlKemV5SymEngine.lookupSlot 224 .w128 eb0'.slots,
              MlKemV5SymEngine.lookupSlot 208 .w128 eb0'.slots, MlKemV5SymEngine.allDisjoint eb0'.clobbered 136 8, MlKemV5SymEngine.allDisjoint eb0'.clobbered 144 8,
              MlKemV5SymEngine.allDisjoint eb0'.clobbered 152 8, MlKemV5SymEngine.allDisjoint eb0'.clobbered 240 16, MlKemV5SymEngine.allDisjoint eb0'.clobbered 256 16, eb0'.constBytes)
          | _ => none) =
        some (some (4, b4ExtArgs 0, ab 0, .full, 25440, envCtx.symAddr 4, .discarded, 192, some keccakRcAtom.bytes, [],
          some (.val (.v128 kgC2950)), some (.val (.v128 kgC2940)), some (.val (.v128 kgC2930)), some (.val (.v128 kgC2920)), some (.val (.v128 kgC2910)),
          some (.val (.v128 (Ntt768SimdBase.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (AsmCore.word128OfBytesLE sha 16) 0)))),
          some (.val (.v128 (Ntt768SimdBase.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (AsmCore.word128OfBytesLE sha 16) 1)))),
          true, true, true, true, true, some stack1)) := rfl
    cases hEq : stepExtBr { align0 := true, allowAny := false } prologueSymMap kgAlloca0 (kgBlk 2) (b2EntryExt sha) ebufs0 with
    | none => rw [hEq] at hMap; cases hMap
    | some p =>
      rcases p with ⟨b', a', ebs'⟩; rw [hEq] at hMap
      rcases ebs' with _ | ⟨eb0', _ | ⟨eb1', _ | ⟨eb2', _ | ⟨eb3', _ | ⟨eb4', _ | ⟨eb5', _ | ⟨eb6', _ | _⟩⟩⟩⟩⟩⟩⟩
      all_goals try (simp at hMap; done)
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
      rcases hMap with ⟨rfl, rfl, h0b, h0d, h0l, h1b, h1d, h1l, h1cb, h1cl, h64, h80, h96, h112, h192, h224, h208, hd136, hd144, hd152, hd240, hd256, hCb⟩
      exact ⟨eb0', eb1', eb2', eb3', eb4', eb5', eb6', rfl, h0b, h0d, h0l, h1b, h1d, h1l, h1cb, h1cl, h64, h80, h96, h112, h192, h224, h208, hd136, hd144, hd152, hd240, hd256, hCb⟩
  rcases hB2Step with ⟨eb0', eb1', eb2', eb3', eb4', eb5', eb6', hSt2, h0b, h0d, h0l, h1b, h1d, h1l, h1cb, h1cl, h64, h80, h96, h112, h192, h224, h208, hd136, hd144, hd152, hd240, hd256, hCb⟩
  refine AtomSep.Entails.trans (by
      show _ ⊢ (interpBufMem arm64V4Arch.logic (.init (ab 0) .full stack1 :: mTail) ∗ ptsTo seedPtr dqSeed msg)
      simp only [interpBufMem, ProofLib.Core.V5.interpBufCell, mTail, KyberKgSampleRoCtx]; ipm enter as [hStk, hSeed, [h2910, h2920, h2930, h2940, h2950, hRc]]; ipm frame!)
    (wpBlockPartial_of_bufReaches (Stop := fun out m' => ∃ stack2 c2 c3 c4 c5 c6, out = .jump 4 (b4Args (ab 0) (envCtx.symAddr 4) 0) [] ∧
        m' = [.init (ab 0) .full stack2, .init (envCtx.symAddr 4) .discarded keccakRcAtom.bytes, c2, c3, c4, c5, c6] ∧ KgPrologueStack (ab 0) (sha.take 32) stack2)
      (F := ptsTo seedPtr dqSeed msg) ?_
      (by rintro _ _ _ _ ⟨stack2, _, _, _, _, _, hOutEq, rfl, hProl⟩; cases hOutEq; simp only [interpBufMem, ProofLib.Core.V5.interpBufCell]; ipm enter as [[hStk2, hRc, _, _, _, _, _], _]; ipm goal apply by hCont stack2 hProl; ipm frame!)
      (by rintro _ _ _ ⟨_, _, _, _, _, _, hEq, _⟩; cases hEq))
  refine bufReaches_br_of_stepExtOpsFast (bases := bases) (by rfl) (fun _ => habAlign)
    (fun i eb hi => by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [ebufs0] at hi; subst hi; rfl | _ + 7 => simp [ebufs0] at hi)
    (prologueSymMap_sound envCtx (ab 0)) (kgAlloca0_sound rfl) rfl rfl hSt2 hMatch0 fun m' hM' => ?_
  rw [show (b4ExtArgs 0).map (ExtVal.eval bases) = b4Args (ab 0) (envCtx.symAddr 4) 0 by simp [b4ExtArgs, b4Args, ExtVal.eval, bases, prologueBases]]
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hM' with ⟨c0, r0, rfl, hc0, hr0⟩
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hr0 with ⟨c1, r1, rfl, hc1, hr1⟩
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hr1 with ⟨c2, r2, rfl, _, hr2⟩
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hr2 with ⟨c3, r3, rfl, _, hr3⟩
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hr3 with ⟨c4, r4, rfl, _, hr4⟩
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hr4 with ⟨c5, r5, rfl, _, hr5⟩
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hr5 with ⟨c6, r6, rfl, _, hr6⟩
  have hr6Nil := MlKemV5SymEngine.extBufsMatch_nil_elim hr6; subst hr6Nil
  rcases hc0 with ⟨stack2, rfl, hLen2, hBnd2, hConst2, hCh2, hSl2⟩
  rcases hc1 with ⟨rcBs, rfl, hRcLen', _, hRcConst, _, _⟩
  have hRcEq : rcBs = keccakRcAtom.bytes := by
    have h := hRcConst keccakRcAtom.bytes 0 192 h1cb (by simp [h1cl, MlKemV5SymEngine.allDisjoint])
    have hRcL : keccakRcAtom.bytes.length = 192 := by decide +kernel
    rwa [List.drop_zero, List.drop_zero, List.take_of_length_le (by rw [hRcLen', h1l]), List.take_of_length_le (by rw [hRcL])] at h
  rw [h0b, h0d, h1b, h1d, hRcEq]
  have hM0' : ExtBuf.Matches bases eb0' (.init (ab 0) .full stack2) := by rw [← h0b, ← h0d]; exact ⟨stack2, rfl, hLen2, hBnd2, hConst2, hCh2, hSl2⟩
  exact ProofLib.Core.V5.BufReaches.done _ _ _ _ ⟨stack2, c2, c3, c4, c5, c6, rfl, rfl, {
    len := by rw [hLen2, h0l]
    c2950 := (ExtBuf.Matches.get_slot128 hM0' h64).2
    c2940 := (ExtBuf.Matches.get_slot128 hM0' h80).2
    c2930 := (ExtBuf.Matches.get_slot128 hM0' h96).2
    c2920 := (ExtBuf.Matches.get_slot128 hM0' h112).2
    ptr136 := by rw [ExtBuf.Matches.get_untouched hM0' hCb hd136, h136]
    ptr144 := by rw [ExtBuf.Matches.get_untouched hM0' hCb hd144, h144]
    ptr152 := by rw [ExtBuf.Matches.get_untouched hM0' hCb hd152, h152]
    c2910 := (ExtBuf.Matches.get_slot128 hM0' h192).2
    rho3 := by rw [← show LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (AsmCore.word128OfBytesLE sha 16) 1 = AsmCore.word64OfBytesLE (sha.take 32) 24 by rw [lane64_word128OfBytesLE_1, word64OfBytesLE_take32 sha (by omega)]]; exact (ExtBuf.Matches.get_slot128 hM0' h208).2
    rho2 := by rw [← show LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (AsmCore.word128OfBytesLE sha 16) 0 = AsmCore.word64OfBytesLE (sha.take 32) 16 by rw [lane64_word128OfBytesLE_0, word64OfBytesLE_take32 sha (by omega)]]; exact (ExtBuf.Matches.get_slot128 hM0' h224).2
    rho1 := by rw [ExtBuf.Matches.get_untouched hM0' hCb hd240, h240]
    rho0 := by rw [ExtBuf.Matches.get_untouched hM0' hCb hd256, h256] }⟩

private theorem wpOps_call_memset_uninit {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {dst : BitVec 64} {len : Nat} (hVa : dst.toNat + len ≤ 2 ^ 64) (hLen : len < 2 ^ 64)
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {F : SepProp}
    (hArgs : envGetList env argVars = [.int .w64 dst, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 len)])
    (hCont : (ptsTo dst .full (List.replicate len 0#8) ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} ab onExit rest (.int .w64 dst :: env) k) :
    ((|==> ptsToUninit dst len) ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} ab onExit (.call 0 1 argVars :: rest) env k := by
  have hMod : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hLen
  refine wpOps_cons_call_arm64 (F := F) memsetBupdUninitV4Spec (Or.inl ⟨rfl, rfl, rfl⟩)
    (by rw [hArgs]; simp only [memsetBupdUninitV4Spec, hMod]; ipm enter as [hU, hF]; ipm frame!)
    (fun rets => by
      rw [hArgs]; rcases rets with _ | ⟨⟨w, rv⟩ | _ | _, _ | _⟩
      all_goals first
        | (cases w <;> first
            | (simp only [memsetBupdUninitV4Spec, hMod, show (0#64 : BitVec 64).truncate 8 = 0#8 from rfl]
               ipm enter as [hF, [hZ, pure hEq]]; subst hEq; ipm goal apply by hCont; ipm frame!)
            | (simp only [memsetBupdUninitV4Spec]; ipm enter as [_, pure hF]; exact False.elim hF))
        | (simp only [memsetBupdUninitV4Spec]; ipm enter as [_, pure hF]; exact False.elim hF))

private theorem wpOps_call_memcpy_uninit {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {dst src : BitVec 64} {srcBs : List (BitVec 8)} {len : Nat}
    (hLenEq : srcBs.length = len) (hLen : len < 2 ^ 64)
    (hDVa : dst.toNat + len ≤ 2 ^ 64) (hSVa : src.toNat + len ≤ 2 ^ 64)
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {F : SepProp}
    (hArgs : envGetList env argVars = [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 len)])
    (hCont : (ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} ab onExit rest (.int .w64 dst :: env) k) :
    ((|==> ptsToUninit dst len) ∗ ptsTo src .full srcBs ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} ab onExit (.call 1 1 argVars :: rest) env k := by
  have hMod : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hLen
  refine wpOps_cons_call_arm64 (F := F) (memcpyBupdUninitV4Spec srcBs) (Or.inr (Or.inl ⟨rfl, rfl, srcBs, rfl⟩))
    (by rw [hArgs]; simp only [memcpyBupdUninitV4Spec, hMod]; ipm enter as [hU, hSrc, hF]; ipm frame!)
    (fun rets => by
      rw [hArgs]; rcases rets with _ | ⟨⟨w, rv⟩ | _ | _, _ | _⟩
      all_goals first
        | (cases w <;> first
            | (simp only [memcpyBupdUninitV4Spec]; ipm enter as [hF, [hDst, hSrc, pure hEq]]; subst hEq; ipm goal apply by hCont; ipm frame!)
            | (simp only [memcpyBupdUninitV4Spec]; ipm enter as [_, pure hF]; exact False.elim hF))
        | (simp only [memcpyBupdUninitV4Spec]; ipm enter as [_, pure hF]; exact False.elim hF))

private theorem wpOps_call_keccak72_uninit {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {dqSeed : Dfrac} {descPtr out0 out1 seedPtr : BitVec 64} {msg : List (BitVec 8)}
    (hMsgLt : msg.length < 72) (hSeedVa : seedPtr.toNat + msg.length ≤ 2 ^ 64)
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {F : SepProp}
    (hArgs : envGetList env argVars = [.int .w64 descPtr, .int .w64 out0, .int .w64 out1])
    (hCont : ∀ ret : Val,
      (ptsTo descPtr .full (keccakSlicePairBytes seedPtr msg.length seedPtr msg.length) ∗
       ptsTo seedPtr dqSeed msg ∗ ptsTo out0 .full (sha3_512List msg) ∗ ptsTo out1 .full (sha3_512List msg) ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} ab onExit rest (ret :: env) k) :
    (ptsTo descPtr .full (keccakSlicePairBytes seedPtr msg.length seedPtr msg.length) ∗
     ptsTo seedPtr dqSeed msg ∗ (|==> ptsToUninit out0 64) ∗ (|==> ptsToUninit out1 64) ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} ab onExit (.call 2 1 argVars :: rest) env k := by
  refine wpOps_cons_call_arm64 (F := F) (keccak72SingleBupdV4Spec dqSeed seedPtr msg) (Or.inr (Or.inr ⟨rfl, rfl, dqSeed, seedPtr, msg, rfl⟩))
    (by rw [hArgs]; simp only [keccak72SingleBupdV4Spec]; ipm enter as [hD, hS, hU0, hU1, hF]; ipm frame!)
    (fun rets => by
      rw [hArgs]; rcases rets with _ | ⟨ret, _ | _⟩
      all_goals first
        | (simp only [keccak72SingleBupdV4Spec]; ipm enter as [hF, [hD, hS, hO0, hO1]]; ipm goal apply by hCont ret; ipm frame!)
        | (simp only [keccak72SingleBupdV4Spec]; ipm enter as [_, pure hF]; exact False.elim hF))

private theorem prologue_b1_end_wpOps {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {dqSeed : Dfrac} {seedPtr : BitVec 64} {msg : List (BitVec 8)} {retK72 : Val} {stack0 : List (BitVec 8)}
    (habAlign : (ab 0).toNat % 16 = 0) (hLen0 : stack0.length = 25440)
    (hStk152 : (stack0.drop 152).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 21336#64)))
    (hStkSha : (stack0.drop 21072).take 64 = sha3_512List msg)
    (hCont : ∀ stack : List (BitVec 8), KgPrologueStack (ab 0) ((sha3_512List msg).take 32) stack →
      (ptsTo (ab 0) .full stack ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
      wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) 4 (b4Args (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) 0)) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo seedPtr dqSeed msg ∗ KyberKgSampleRoCtx (kyberKgDivEnvCtx pl)) ⊢
      wpOps arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} ab (fun _ _ => False) ((kgBlk 1).ops.drop 71)
        (.int .w64 (ab 0 + 21104#64) :: retK72 :: (b1Env4Lit seedPtr).map (ExtVal.eval (prologueBases (kyberKgDivEnvCtx pl) (ab 0))))
        (fun env' => wpTerm arm64V4Arch .erased (kyberKgDivEnvCtx pl) 1 (wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False)) (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (kgBlk 1).term env') := by
  let envCtx := kyberKgDivEnvCtx pl; let bases := prologueBases envCtx (ab 0); let sha := sha3_512List msg
  have hShaLen : sha.length = 64 := sha3_512List_length msg
  set st0 := stack0.take 20976; set st1 := (stack0.drop 20976).take 160; set st2 := stack0.drop 21136
  have hLSt0 : st0.length = 20976 := by simp [st0, hLen0]
  have hLSt1 : st1.length = 160 := by simp [st1, hLen0]
  have hLSt2 : st2.length = 4304 := by simp [st2, hLen0]
  let eBases := b1EndBases envCtx (ab 0)
  let w0 := AsmCore.word128OfBytesLE sha 0; let w1 := AsmCore.word128OfBytesLE sha 16
  let w2 := AsmCore.word128OfBytesLE sha 32; let w3 := AsmCore.word128OfBytesLE sha 48
  let eb0 : ExtBuf := { base := ab 0, len := 20976, constBytes := some st0, readConst := false }
  let eb1 : ExtBuf := { base := ab 0 + 20976#64, len := 160, constBytes := some st1, readConst := false, slots := [(96, .w128, .val (.v128 w0)), (112, .w128, .val (.v128 w1)), (128, .w128, .val (.v128 w2)), (144, .w128, .val (.v128 w3))] }
  have hEb0M : ExtBuf.Matches eBases eb0 (.init (ab 0) .full st0) := by
    simpa [eb0, hLSt0] using ExtBuf.Matches.init_constBytes (bases := eBases) (base := ab 0) (dq := .full) (bs := st0) (readConst := false) (by omega)
  have hEb1M : ExtBuf.Matches eBases eb1 (.init (ab 0 + 20976#64) .full st1) := by
    have hSub : ∀ k, k + 16 ≤ 64 → (st1.drop (96 + k)).take 16 = Val.encodeLE .w128 (.v128 (AsmCore.word128OfBytesLE sha k)) := fun k hk => by
      rw [show (st1.drop (96 + k)).take 16 = (((stack0.drop 21072).take 64).drop k).take 16 by
        simp only [st1, List.drop_take, List.take_take, List.drop_drop, show 20976 + (96 + k) = 21072 + k by omega,
          Nat.min_eq_left (show 16 ≤ 160 - (96 + k) by omega), Nat.min_eq_left (show 16 ≤ 64 - k by omega)], hStkSha]
      exact (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := sha) (off := k) (by omega)).symm
    simpa [eb1, hLSt1] using ExtBuf.Matches.init_slots (bases := eBases) (base := ab 0 + 20976#64) (dq := .full) (bs := st1) (slots := eb1.slots) (keepOrig := true) (by omega) (fun off w ev hm => by
      simp only [eb1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        refine ⟨by dsimp [MemW.bytes]; omega, ?_⟩ <;> dsimp only [ExtVal.Matches, MemW.bytes, w0, w1, w2, w3]
      · rw [show (96 : Nat) = 96 + 0 from rfl, hSub 0 (by omega)]; exact ProofLib.V4.Val.decodeLE_encodeLE .w128 rfl
      · rw [show (112 : Nat) = 96 + 16 from rfl, hSub 16 (by omega)]; exact ProofLib.V4.Val.decodeLE_encodeLE .w128 rfl
      · rw [show (128 : Nat) = 96 + 32 from rfl, hSub 32 (by omega)]; exact ProofLib.V4.Val.decodeLE_encodeLE .w128 rfl
      · rw [show (144 : Nat) = 96 + 48 from rfl, hSub 48 (by omega)]; exact ProofLib.V4.Val.decodeLE_encodeLE .w128 rfl)
  have hEnvM : MlKemV5SymEngine.ExtEnvMatches eBases (.ptr 1 128 :: .any :: b1Env4EndLit seedPtr)
      (.int .w64 (ab 0 + 21104#64) :: retK72 :: (b1Env4Lit seedPtr).map (ExtVal.eval bases)) := by
    refine .cons (by simp [ExtVal.Matches, eBases, b1EndBases, BitVec.add_assoc]) (.cons trivial ?_)
    rw [← show (b1Env4EndLit seedPtr).map (ExtVal.eval eBases) = (b1Env4Lit seedPtr).map (ExtVal.eval bases) by
      simp [b1Env4EndLit, b1Env4Lit, b1Env3Lit, b1Env2Lit, b1Env1Lit, b1EntryExt, ExtVal.eval, eBases, b1EndBases, bases, prologueBases, BitVec.add_assoc]]
    exact MlKemV5SymEngine.extEnvMatches_map_eval (bases := eBases) rfl
  rcases prologue_b1_end_check (ab 0) (ab 0 + 20976#64) seedPtr st0 st1 w0 w1 w2 w3 with
    ⟨eEnd, eb0', eb1', hStEnd, hArgs2, h0b, h0d, h0l, h0c, h1b, h1d, h1l, hS136, hS144, hS240, hS256, hD152⟩
  refine AtomSep.Entails.trans (by
    show _ ⊢ (interpBufMem arm64V4Arch.logic [.init (ab 0) .full st0, .init (ab 0 + 20976#64) .full st1] ∗
      ptsTo (ab 0 + 21136#64) .full st2 ∗ ptsTo seedPtr dqSeed msg ∗ KyberKgSampleRoCtx envCtx)
    rw [show ptsTo (ab 0) .full stack0 = (ptsTo (ab 0) .full st0 ∗ ptsTo (ab 0 + 20976#64) .full st1 ∗ ptsTo (ab 0 + 21136#64) .full st2) by
      simpa only [st0, st1, st2] using ptsTo_split_slice (base := ab 0) (dq := .full) (bs := stack0) (off := 20976) (len := 160) (by omega) (by omega)]
    simp only [interpBufMem, ProofLib.Core.V5.interpBufCell]; ipm enter as [[hA, hB, hC], [hSeed, hRo]]; ipm frame!) ?_
  rw [show (kgBlk 1).ops.drop 71 = (kgBlk 1).ops.drop 71 ++ [] from (List.append_nil _).symm]
  refine MlKemV5SymEngine.wpOps_of_stepExtOpsFast_rel (bases := eBases) (fun _ => habAlign)
    (fun i eb hi => by match i with | 0 | 1 => simp at hi; subst hi; rfl | _ + 2 => simp at hi)
    (b1EndSymMap_sound envCtx (ab 0)) b1EndAlloca_sound hStEnd hEnvM
    (MlKemV5SymEngine.extBufsMatch_cons hEb0M (MlKemV5SymEngine.extBufsMatch_cons hEb1M (MlKemV5SymEngine.extBufsMatch_nil eBases)))
    fun envEnd mEnd hEnvEnd hMEnd => ?_
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hMEnd with ⟨c0, r0, rfl, hc0, hr0⟩
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hr0 with ⟨c1, r1, rfl, hc1, hr1⟩
  have hr1Nil := MlKemV5SymEngine.extBufsMatch_nil_elim hr1; subst hr1Nil
  rcases hc0 with ⟨st0', rfl, hL0', hB0', hC0', hCh0', hSl0'⟩; rcases hc1 with ⟨st1', rfl, hL1', _, _, _, _⟩
  rw [h0b, h0d, h1b, h1d]
  have hM0' : ExtBuf.Matches eBases eb0' (.init (ab 0) .full st0') := by rw [← h0b, ← h0d]; exact ⟨st0', rfl, hL0', hB0', hC0', hCh0', hSl0'⟩
  set stack1 := st0' ++ st1' ++ st2
  have hLen1 : stack1.length = 25440 := by simp [stack1, hL0', h0l, hL1', h1l, hLSt2]
  refine AtomSep.Entails.trans (by
    show _ ⊢ (ptsTo (ab 0) .full stack1 ∗ ptsTo seedPtr dqSeed msg ∗ KyberKgSampleRoCtx envCtx)
    have hA := AtomSep.ptsTo_append (addr := ab 0) (dq := .full) (bs1 := st0') (bs2 := st1') (by rw [hL0', h0l, hL1', h1l]; decide)
    have hB := AtomSep.ptsTo_append (addr := ab 0) (dq := .full) (bs1 := st0' ++ st1') (bs2 := st2) (by simp [hL0', h0l, hL1', h1l, hLSt2])
    simp only [List.length_append, hL0', h0l, hL1', h1l] at hA hB; rw [show (20976 + 160 : Nat) = 21136 from rfl] at hB
    simp only [interpBufMem, ProofLib.Core.V5.interpBufCell]; rw [show stack1 = (st0' ++ st1') ++ st2 from rfl, hB, hA]
    ipm enter as [[h0, h1, _], [h2, [hSeed, hRo]]]; ipm frame!) ?_
  dsimp only [wpOps]; rw [show (kgBlk 1).term = .br 2 [21, 25, 43, 20, 100, 99, 98, 97, 96, 0, 9, 7, 31, 5, 1] from rfl]; dsimp only [wpTerm]
  rw [envGetList_rel_extEval eBases hEnvEnd _ _ hArgs2 rfl, show (b2EntryExtEnd w1).map (ExtVal.eval eBases) = (b2EntryExt sha).map (ExtVal.eval bases) by
    simp [b2EntryExtEnd, b2EntryExt, ExtVal.eval, eBases, b1EndBases, bases, prologueBases, w1]]
  have hPref : ∀ lo len, lo + len ≤ 20976 → (stack1.drop lo).take len = (st0'.drop lo).take len := fun lo len hB => by
    simp only [stack1, List.append_assoc, List.drop_append_of_le_length (show lo ≤ st0'.length by omega), List.take_append_of_le_length (show len ≤ (st0'.drop lo).length by simp; omega)]
  have hPtrSlot : ∀ off tgt, MlKemV5SymEngine.lookupSlot off .w64 eb0'.slots = some (.ptr 0 tgt) → off + 8 ≤ 20976 →
      (stack1.drop off).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + BitVec.ofNat 64 tgt)) := fun off tgt hS hB => by
    rw [hPref off 8 hB]; have h := ExtBuf.Matches.get_slot (bases := eBases) hM0' hS
    rw [← show Val.decodeLE .w64 ((st0'.drop off).take 8) = .int .w64 (ab 0 + BitVec.ofNat 64 tgt) by simpa [ExtVal.Matches, eBases, b1EndBases] using h.2]
    exact (ProofLib.V4.Val.encodeLE_decodeLE .w64 (by simp [hL0', h0l]; omega)).symm
  exact prologue_b2_step habAlign hLen1 (hPtrSlot 136 23515 hS136 (by decide)) (hPtrSlot 144 21083 hS144 (by decide))
    (by rw [hPref 152 8 (by decide), ExtBuf.Matches.get_untouched hM0' h0c hD152]; simpa only [st0, List.drop_take, List.take_take, Nat.min_eq_left (by decide : 8 ≤ 20976 - 152)] using hStk152)
    (by rw [hPref 240 16 (by decide), ← show LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w0 1 = AsmCore.word64OfBytesLE (sha.take 32) 8 by rw [lane64_word128OfBytesLE_1, word64OfBytesLE_take32 sha (by omega)]]; exact (ExtBuf.Matches.get_slot128 hM0' hS240).2)
    (by rw [hPref 256 16 (by decide), ← show LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w0 0 = AsmCore.word64OfBytesLE (sha.take 32) 0 by rw [lane64_word128OfBytesLE_0, word64OfBytesLE_take32 sha (by omega)]]; exact (ExtBuf.Matches.get_slot128 hM0' hS256).2)
    hCont

private theorem prologue_b0_b4_wpBlockPartial {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {dqSeed : Dfrac} {outPtr seedPtr : BitVec 64} {seed : List.Vector (BitVec 8) 64}
    (hab : (ab 0).toNat + 25440 ≤ 2 ^ 64) (habAlign : (ab 0).toNat % 16 = 0) (hSeedBnd : seedPtr.toNat + 32 ≤ 2 ^ 64)
    (hCont : ∀ stack : List (BitVec 8), KgPrologueStack (ab 0) ((sha3_512List (seed.toList.take 32)).take 32) stack →
      (ptsTo (ab 0) .full stack ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
      wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) 4 (b4Args (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) 0)) :
    (ptsToUninit (ab 0) 25440 ∗ ptsTo seedPtr dqSeed (seed.toList.take 32) ∗ KyberKgSampleRoCtx (kyberKgDivEnvCtx pl)) ⊢
    wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) 0 [.int .w64 outPtr, .int .w64 seedPtr] := by
  let envCtx := kyberKgDivEnvCtx pl; let bases := prologueBases envCtx (ab 0)
  let msg := seed.toList.take 32; let sha := sha3_512List msg
  have hMsgLen : msg.length = 32 := by simp [msg, seed.toList_length]
  have hShaLen : sha.length = 64 := sha3_512List_length msg
  have hV152Len : (Val.encodeLE .w64 (.int .w64 (ab 0 + 21336#64))).length = 8 := rfl
  refine AtomSep.Entails.trans ?_ (wpBlockPartial_fold arm64V4Arch .erased envCtx {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) 0 [.int .w64 outPtr, .int .w64 seedPtr])
  refine wpBlockStep_enter_arm64 (blk := kgBlk 0) rfl ?_
  rw [show ptsToUninit (ab 0) 25440 = interpStackSegs (bases 0) [.uninit 0 25440] by simp [interpStackSegs, StackSeg.interp, bases, prologueBases, AtomSep.sepConj_emp]]
  rcases prologue_b0_check bases outPtr seedPtr with ⟨e0, hSt0, hA1⟩
  have hWfInit : ∀ s ∈ ([.uninit 0 25440] : List StackSeg), s.wf := fun s hs => by simp at hs; subst hs; dsimp [StackSeg.wf]; decide
  have hWf0 := stepUninitOpsFast_wf hWfInit hSt0
  rw [show (kgBlk 0).ops = (kgBlk 0).ops ++ [] from (List.append_nil _).symm,
    show ([.int .w64 outPtr, .int .w64 seedPtr] : List Val).reverse = ([.val (.int .w64 seedPtr), .val (.int .w64 outPtr)] : List ExtVal).map (ExtVal.eval bases) from rfl]
  refine wpOps_of_stepUninitOpsFast (ecfg := { align0 := true, allowAny := false }) (bases := bases) (symMap := fun _ _ => none) (allocaMap := kgAlloca0)
    (fun _ => habAlign) (fun _ _ _ h => by cases h) (kgAlloca0_sound rfl) rfl hWfInit hSt0 ?_
  dsimp only [wpOps]; rw [show (kgBlk 0).term = .br 1 [43, 39, 37, 45, 50, 27, 53, 32, 47, 30, 71, 58] from rfl]; dsimp only [wpTerm]
  rw [envGetList_map_extEval bases e0 _ _ hA1]
  refine AtomSep.Entails.trans ?_ (wpBlockPartial_fold arm64V4Arch .erased envCtx {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) 1 _)
  refine wpBlockStep_enter_arm64 (blk := kgBlk 1) rfl ?_
  rw [show (kgBlk 1).ops = (kgBlk 1).ops.take 6 ++ (.call 0 1 [14, 13, 12] :: (((kgBlk 1).ops.drop 7).take 8 ++ (.call 1 1 [2, 0, 4] ::
    (((kgBlk 1).ops.drop 16).take 23 ++ (.call 0 1 [12, 8, 3] :: (((kgBlk 1).ops.drop 40).take 29 ++ (.call 2 1 [13, 11, 10] ::
    (((kgBlk 1).ops.drop 70).take 1 ++ (kgBlk 1).ops.drop 71)))))))) from rfl, ← List.map_reverse]
  rcases prologue_b1_s1_check bases outPtr seedPtr with ⟨s6, hSt1, hc6, hnx6, h0_48, hc48, h56_152, h152_6, hc160, hc238, hc244, hc865, hc107, hc122, hai122, hc127, h209_213, hc213a, h213b, hArg1⟩
  have hWf6 := stepUninitOpsFast_wf hWf0 hSt1; have hNo6 := segsNoInitCross_mem hnx6
  refine wpOps_of_stepUninitOpsFast (fun _ => habAlign) (fun _ _ _ h => by cases h) (kgAlloca0_sound rfl) rfl hWf0 hSt1 ?_
  have hSplit6 : interpStackSegs (ab 0) s6 = (ptsToUninit (ab 0) 48 ∗ interpStackSegs (ab 0) (segSlice 48 56 s6) ∗ ptsToUninit (ab 0 + 56#64) 96 ∗
      ptsTo (ab 0 + 152#64) .full (Val.encodeLE .w64 (.int .w64 (ab 0 + 21336#64))) ∗ interpStackSegs (ab 0) (segSlice 160 2384 s6) ∗
      interpStackSegs (ab 0) (segSlice 2384 2448 s6) ∗ interpStackSegs (ab 0) (segSlice 2448 8656 s6) ∗ interpStackSegs (ab 0) (segSlice 8656 10704 s6) ∗
      interpStackSegs (ab 0) (segSlice 10704 12240 s6) ∗ interpStackSegs (ab 0) (segSlice 12240 12752 s6) ∗ interpStackSegs (ab 0) (segSlice 12752 20944 s6) ∗
      ptsToUninit (ab 0 + 20944#64) 400 ∗ interpStackSegs (ab 0) (segSlice 21344 21352 s6) ∗ ptsToUninit (ab 0 + 21352#64) 4088) := by
    rw [← segSlice_all_gen (ab 0) 0 25440 (le_refl _) (le_refl _) (segsContig_of_bool hc6 hWf6),
      segSlice_split (ab 0) (lo := 0) (cut := 48) (hi := 25440) ⟨by omega, by omega⟩ hWf6 (hNo6 48 (by simp)),
      segSlice_split (ab 0) (lo := 48) (cut := 56) (hi := 25440) ⟨by omega, by omega⟩ hWf6 (hNo6 56 (by simp)),
      segSlice_split (ab 0) (lo := 56) (cut := 152) (hi := 25440) ⟨by omega, by omega⟩ hWf6 (hNo6 152 (by simp)),
      segSlice_split (ab 0) (lo := 152) (cut := 160) (hi := 25440) ⟨by omega, by omega⟩ hWf6 (hNo6 160 (by simp)),
      segSlice_split (ab 0) (lo := 160) (cut := 2384) (hi := 25440) ⟨by omega, by omega⟩ hWf6 (hNo6 2384 (by simp)),
      segSlice_split (ab 0) (lo := 2384) (cut := 2448) (hi := 25440) ⟨by omega, by omega⟩ hWf6 (hNo6 2448 (by simp)),
      segSlice_split (ab 0) (lo := 2448) (cut := 8656) (hi := 25440) ⟨by omega, by omega⟩ hWf6 (hNo6 8656 (by simp)),
      segSlice_split (ab 0) (lo := 8656) (cut := 10704) (hi := 25440) ⟨by omega, by omega⟩ hWf6 (hNo6 10704 (by simp)),
      segSlice_split (ab 0) (lo := 10704) (cut := 12240) (hi := 25440) ⟨by omega, by omega⟩ hWf6 (hNo6 12240 (by simp)),
      segSlice_split (ab 0) (lo := 12240) (cut := 12752) (hi := 25440) ⟨by omega, by omega⟩ hWf6 (hNo6 12752 (by simp)),
      segSlice_split (ab 0) (lo := 12752) (cut := 20944) (hi := 25440) ⟨by omega, by omega⟩ hWf6 (hNo6 20944 (by simp)),
      segSlice_split (ab 0) (lo := 20944) (cut := 21344) (hi := 25440) ⟨by omega, by omega⟩ hWf6 (hNo6 21344 (by simp)),
      segSlice_split (ab 0) (lo := 21344) (cut := 21352) (hi := 25440) ⟨by omega, by omega⟩ hWf6 (hNo6 21352 (by simp)),
      h0_48, h56_152, h152_6, h209_213, h213b]
    simp only [interpStackSegs, StackSeg.interp, bases, prologueBases, BitVec.add_zero, AtomSep.sepConj_emp]
  have hTail122 := interpStackSegs_allInit (ab 0) (segsContig_of_bool hc122 (segSlice_wf 12240 12752 hWf6)) hai122 (by decide)
  set tailBs := segsAllInitBytes (segSlice 12240 12752 s6); set srcBs := List.replicate 1536 (0#8 : BitVec 8) ++ tailBs
  have hSrcBsLen : srcBs.length = 2048 := by simp only [srcBs, List.length_append, List.length_replicate, hTail122.1]
  let Fcommon : SepProp := interpStackSegs (ab 0) (segSlice 48 56 s6) ∗ ptsTo (ab 0 + 152#64) .full (Val.encodeLE .w64 (.int .w64 (ab 0 + 21336#64))) ∗
    interpStackSegs (ab 0) (segSlice 160 2384 s6) ∗ interpStackSegs (ab 0) (segSlice 2448 8656 s6) ∗
    interpStackSegs (ab 0) (segSlice 21344 21352 s6) ∗ ptsTo seedPtr dqSeed msg ∗ KyberKgSampleRoCtx envCtx
  let F1 : SepProp := ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 0 + 56#64) 96 ∗ interpStackSegs (ab 0) (segSlice 2384 2448 s6) ∗
    interpStackSegs (ab 0) (segSlice 8656 10704 s6) ∗ ptsTo (ab 0 + 12240#64) .full tailBs ∗
    interpStackSegs (ab 0) (segSlice 12752 20944 s6) ∗ ptsToUninit (ab 0 + 20944#64) 400 ∗ ptsToUninit (ab 0 + 21352#64) 4088 ∗ Fcommon
  refine AtomSep.Entails.trans (by
      show (interpStackSegs (bases 0) s6 ∗ _) ⊢ ((|==> ptsToUninit (ab 0 + 10704#64) 1536) ∗ F1)
      change (interpStackSegs (ab 0) s6 ∗ _) ⊢ _; rw [hSplit6, hTail122.2]; dsimp only [F1, Fcommon]
      have hU : interpStackSegs (ab 0) (segSlice 10704 12240 s6) ⊢ |==> ptsToUninit (ab 0 + 10704#64) 1536 := by
        simpa using interpStackSegs_to_uninit (ab 0) (segsContig_of_bool hc107 (segSlice_wf _ _ hWf6)) (by decide)
      refine AtomSep.Entails.trans ?_ (AtomSep.sepConj_mono hU (AtomSep.Entails.refl _))
      ipm enter as [[u0, s48, u56, h152, s160, s238, s244, s865, s107, h122, s127, u209, s213a, u213b], [hSeed, hRo]]; ipm frame!)
    (wpOps_call_memset_uninit (dst := ab 0 + 10704#64) (len := 1536) (F := F1) (bv64_add_toNat_le hab (by decide)) (by decide)
      (by rw [envGetList_map_extEval bases _ _ _ hArg1]; simp [ExtVal.eval, bases, prologueBases]) ?_)
  have hJoinSrc : (ptsTo (ab 0 + 10704#64) .full (List.replicate 1536 0#8) ∗ ptsTo (ab 0 + 12240#64) .full tailBs) = ptsTo (ab 0 + 10704#64) .full srcBs := by
    have hA := AtomSep.ptsTo_append (addr := ab 0 + 10704#64) (dq := .full) (bs1 := List.replicate 1536 (0#8 : BitVec 8)) (bs2 := tailBs) (by rw [List.length_replicate, hTail122.1]; decide)
    rw [List.length_replicate, BitVec.add_assoc, show (10704#64 : BitVec 64) + 1536#64 = 12240#64 from rfl] at hA; exact hA.symm
  rw [show Val.int .w64 (ab 0 + 10704#64) :: (b1Env1Lit seedPtr).map (ExtVal.eval bases) = (ExtVal.ptr 0 10704 :: b1Env1Lit seedPtr).map (ExtVal.eval bases) by simp [ExtVal.eval, bases, prologueBases]]
  rcases prologue_b1_s2_check bases seedPtr with ⟨hSt2, hArg2⟩
  let F2 : SepProp := ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 0 + 56#64) 96 ∗ interpStackSegs (ab 0) (segSlice 2384 2448 s6) ∗
    interpStackSegs (ab 0) (segSlice 8656 10704 s6) ∗ ptsTo (ab 0 + 10704#64) .full srcBs ∗
    interpStackSegs (ab 0) (segSlice 12752 20944 s6) ∗ ptsToUninit (ab 0 + 20944#64) 400 ∗ ptsToUninit (ab 0 + 21352#64) 4088 ∗ Fcommon
  refine AtomSep.Entails.trans (by
      show _ ⊢ (interpStackSegs (bases 0) [] ∗ F2); simp only [interpStackSegs, F2, ← hJoinSrc]
      ipm enter as [hNew, [u0, u56, s238, s865, h122, s127, u209, u213b, hFc]]; ipm frame!)
    (wpOps_of_stepUninitOpsFast (R := F2) (fun _ => habAlign) (fun _ _ _ h => by cases h) (kgAlloca0_sound rfl) rfl (fun _ h => by cases h) hSt2 ?_)
  let F2c : SepProp := ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 0 + 56#64) 96 ∗ interpStackSegs (ab 0) (segSlice 2384 2448 s6) ∗
    interpStackSegs (ab 0) (segSlice 12752 20944 s6) ∗ ptsToUninit (ab 0 + 20944#64) 400 ∗ ptsToUninit (ab 0 + 21352#64) 4088 ∗ Fcommon
  refine AtomSep.Entails.trans (by
      show (interpStackSegs (bases 0) [] ∗ F2) ⊢ ((|==> ptsToUninit (ab 0 + 8656#64) 2048) ∗ ptsTo (ab 0 + 10704#64) .full srcBs ∗ F2c)
      have hU : interpStackSegs (ab 0) (segSlice 8656 10704 s6) ⊢ |==> ptsToUninit (ab 0 + 8656#64) 2048 := by
        simpa using interpStackSegs_to_uninit (ab 0) (segsContig_of_bool hc865 (segSlice_wf _ _ hWf6)) (by decide)
      refine AtomSep.Entails.trans ?_ (AtomSep.sepConj_mono hU (AtomSep.Entails.refl _))
      simp only [interpStackSegs, F2, F2c]; ipm enter as [_, [u0, u56, s238, s865, hSrc, s127, u209, u213b, hFc]]; ipm frame!)
    (wpOps_call_memcpy_uninit (dst := ab 0 + 8656#64) (src := ab 0 + 10704#64) (len := 2048) (F := F2c) hSrcBsLen (by decide)
      (bv64_add_toNat_le hab (by decide)) (bv64_add_toNat_le hab (by decide))
      (by rw [envGetList_map_extEval bases _ _ _ hArg2]; simp [ExtVal.eval, bases, prologueBases]) ?_)
  rw [show Val.int .w64 (ab 0 + 8656#64) :: (b1Env2Lit seedPtr).map (ExtVal.eval bases) = (ExtVal.ptr 0 8656 :: b1Env2Lit seedPtr).map (ExtVal.eval bases) by simp [ExtVal.eval, bases, prologueBases]]
  have hWf3In : ∀ s ∈ ([.uninit 0 48, .uninit 56 96, .uninit 20944 400] : List StackSeg), s.wf := fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl <;> (dsimp [StackSeg.wf]; decide)
  rcases prologue_b1_s3_check bases seedPtr with ⟨b32, b56, b20944, b20960, hSt3, hArg3⟩
  have hWf3Out := stepUninitOpsFast_wf hWf3In hSt3
  have hLb32 : b32.length = 8 := (hWf3Out (.init 32 8 b32) (by simp)).1; have hLb56 : b56.length = 8 := (hWf3Out (.init 56 8 b56) (by simp)).1
  have hLb20944 : b20944.length = 16 := (hWf3Out (.init 20944 16 b20944) (by simp)).1; have hLb20960 : b20960.length = 16 := (hWf3Out (.init 20960 16 b20960) (by simp)).1
  let F3 : SepProp := ptsTo (ab 0 + 8656#64) .full srcBs ∗ ptsTo (ab 0 + 10704#64) .full srcBs ∗ interpStackSegs (ab 0) (segSlice 2384 2448 s6) ∗
    interpStackSegs (ab 0) (segSlice 12752 20944 s6) ∗ ptsToUninit (ab 0 + 21352#64) 4088 ∗ Fcommon
  refine AtomSep.Entails.trans (by
      show _ ⊢ (interpStackSegs (bases 0) [.uninit 0 48, .uninit 56 96, .uninit 20944 400] ∗ F3)
      simp only [interpStackSegs, StackSeg.interp, bases, prologueBases, BitVec.add_zero, F2c, F3]
      ipm enter as [hDst, hSrc, [u0, u56, s238, s127, u209, u213b, hFc]]; ipm frame!)
    (wpOps_of_stepUninitOpsFast (R := F3) (fun _ => habAlign) (fun _ _ _ h => by cases h) (kgAlloca0_sound rfl) rfl hWf3In hSt3 ?_)
  have hMerge107 : (ptsTo (ab 0 + 10704#64) .full srcBs ∗ interpStackSegs (ab 0) (segSlice 12752 20944 s6)) ⊢ |==> ptsToUninit (ab 0 + 10704#64) 10240 := by
    have hA := AtomSep.ptsToUninit_add (addr := ab 0 + 10704#64) (m := 2048) (n := 8192) (by decide)
    rw [BitVec.add_assoc, show (10704#64 : BitVec 64) + 2048#64 = 12752#64 from rfl] at hA; rw [hA]
    exact LibsignalBinary.Proofs.Common.V5Kit.entails_bupd_sep_pair (ptsTo_to_uninit_bupd hSrcBsLen) (by simpa using interpStackSegs_to_uninit (ab 0) (segsContig_of_bool hc127 (segSlice_wf _ _ hWf6)) (by decide))
  let F3c : SepProp := ptsToUninit (ab 0) 32 ∗ ptsTo (ab 0 + 32#64) .full b32 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗ ptsTo (ab 0 + 56#64) .full b56 ∗
    ptsToUninit (ab 0 + 64#64) 88 ∗ ptsTo (ab 0 + 20944#64) .full b20944 ∗ ptsTo (ab 0 + 20960#64) .full b20960 ∗ ptsToUninit (ab 0 + 20976#64) 368 ∗
    ptsTo (ab 0 + 8656#64) .full srcBs ∗ interpStackSegs (ab 0) (segSlice 2384 2448 s6) ∗ ptsToUninit (ab 0 + 21352#64) 4088 ∗ Fcommon
  refine AtomSep.Entails.trans (by
      show _ ⊢ ((|==> ptsToUninit (ab 0 + 10704#64) 10240) ∗ F3c)
      refine AtomSep.Entails.trans ?_ (AtomSep.sepConj_mono hMerge107 (AtomSep.Entails.refl _))
      simp only [interpStackSegs, StackSeg.interp, bases, prologueBases, BitVec.add_zero, F3, F3c]
      ipm enter as [[u0a, h32, u40, h56, u64, h20944, h20960, u20976, _], [hDst, hSrc, s238, s127, u213b, hFc]]; ipm frame!)
    (wpOps_call_memset_uninit (dst := ab 0 + 10704#64) (len := 10240) (F := F3c) (bv64_add_toNat_le hab (by decide)) (by decide)
      (by rw [envGetList_map_extEval bases _ _ _ hArg3]; simp [ExtVal.eval, bases, prologueBases]) ?_)
  rw [show Val.int .w64 (ab 0 + 10704#64) :: (b1Env3Lit seedPtr).map (ExtVal.eval bases) = (ExtVal.ptr 0 10704 :: b1Env3Lit seedPtr).map (ExtVal.eval bases) by simp [ExtVal.eval, bases, prologueBases]]
  have hWf4In : ∀ s ∈ ([.uninit 40 8, .uninit 20976 368, .uninit 21352 4088] : List StackSeg), s.wf := fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl <;> (dsimp [StackSeg.wf]; decide)
  rcases prologue_b1_s4_check bases seedPtr with ⟨b40, b21072, b21088, b21104, b21120, hSt4, hArg4⟩
  have hWf4Out := stepUninitOpsFast_wf hWf4In hSt4
  have hLb40 : b40.length = 8 := (hWf4Out (.init 40 8 b40) (by simp)).1; have hLb72 : b21072.length = 16 := (hWf4Out (.init 21072 16 b21072) (by simp)).1
  have hLb88 : b21088.length = 16 := (hWf4Out (.init 21088 16 b21088) (by simp)).1; have hLb04 : b21104.length = 16 := (hWf4Out (.init 21104 16 b21104) (by simp)).1
  have hLb20 : b21120.length = 16 := (hWf4Out (.init 21120 16 b21120) (by simp)).1
  let F4 : SepProp := ptsTo (ab 0 + 10704#64) .full (List.replicate 10240 0#8) ∗ ptsToUninit (ab 0) 32 ∗ ptsTo (ab 0 + 32#64) .full b32 ∗
    ptsTo (ab 0 + 56#64) .full b56 ∗ ptsToUninit (ab 0 + 64#64) 88 ∗ ptsTo (ab 0 + 20944#64) .full b20944 ∗
    ptsTo (ab 0 + 20960#64) .full b20960 ∗ ptsTo (ab 0 + 8656#64) .full srcBs ∗ interpStackSegs (ab 0) (segSlice 2384 2448 s6) ∗ Fcommon
  refine AtomSep.Entails.trans (by
      show _ ⊢ (interpStackSegs (bases 0) [.uninit 40 8, .uninit 20976 368, .uninit 21352 4088] ∗ F4)
      simp only [interpStackSegs, StackSeg.interp, bases, prologueBases, F3c, F4]
      ipm enter as [hZ, [u0a, h32, u40, h56, u64, h20944, h20960, u20976, hDst, s238, u213b, hFc]]; ipm frame!)
    (wpOps_of_stepUninitOpsFast (R := F4) (fun _ => habAlign) (fun _ _ _ h => by cases h) (kgAlloca0_sound rfl) rfl hWf4In hSt4 ?_)
  have hDescJoin : (ptsTo (ab 0 + 23504#64) .full (Val.encodeLE .w64 (.int .w64 seedPtr)) ∗ ptsTo (ab 0 + 23512#64) .full (Val.encodeLE .w64 (.int .w64 32#64)) ∗
      ptsTo (ab 0 + 23520#64) .full (Val.encodeLE .w64 (.int .w64 seedPtr)) ∗ ptsTo (ab 0 + 23528#64) .full (Val.encodeLE .w64 (.int .w64 32#64))) =
      ptsTo (ab 0 + 23504#64) .full (keccakSlicePairBytes seedPtr msg.length seedPtr msg.length) := by
    rw [hMsgLen, show keccakSlicePairBytes seedPtr 32 seedPtr 32 = Val.encodeLE .w64 (.int .w64 seedPtr) ++ Val.encodeLE .w64 (.int .w64 32#64) ++
      Val.encodeLE .w64 (.int .w64 seedPtr) ++ Val.encodeLE .w64 (.int .w64 32#64) by simp [keccakSlicePairBytes, Val.encodeLE, List.append_assoc]]
    have hL8 : ∀ x : BitVec 64, (Val.encodeLE .w64 (.int .w64 x)).length = 8 := fun _ => rfl
    have hA1 := (AtomSep.ptsTo_append (addr := ab 0 + 23504#64) (dq := .full) (bs1 := Val.encodeLE .w64 (.int .w64 seedPtr)) (bs2 := Val.encodeLE .w64 (.int .w64 32#64)) (by simp [hL8])).symm
    have hA2 := (AtomSep.ptsTo_append (addr := ab 0 + 23504#64) (dq := .full) (bs1 := Val.encodeLE .w64 (.int .w64 seedPtr) ++ Val.encodeLE .w64 (.int .w64 32#64)) (bs2 := Val.encodeLE .w64 (.int .w64 seedPtr)) (by simp [hL8])).symm
    have hA3 := (AtomSep.ptsTo_append (addr := ab 0 + 23504#64) (dq := .full) (bs1 := Val.encodeLE .w64 (.int .w64 seedPtr) ++ Val.encodeLE .w64 (.int .w64 32#64) ++ Val.encodeLE .w64 (.int .w64 seedPtr)) (bs2 := Val.encodeLE .w64 (.int .w64 32#64)) (by simp [hL8])).symm
    simp only [List.length_append, hL8, BitVec.add_assoc] at hA1 hA2 hA3
    rw [show (23504#64 : BitVec 64) + 8#64 = 23512#64 from rfl] at hA1; rw [show (23504#64 : BitVec 64) + 16#64 = 23520#64 from rfl] at hA2
    rw [show (23504#64 : BitVec 64) + 24#64 = 23528#64 from rfl] at hA3; rw [← AtomSep.sepConj_assoc, hA1, ← AtomSep.sepConj_assoc, hA2, hA3]
  have h210U : (ptsTo (ab 0 + 21072#64) .full b21072 ∗ ptsTo (ab 0 + 21088#64) .full b21088 ∗ ptsTo (ab 0 + 21104#64) .full b21104 ∗ ptsTo (ab 0 + 21120#64) .full b21120) ⊢ |==> ptsToUninit (ab 0 + 21072#64) 64 := by
    simpa only [interpStackSegs, StackSeg.interp, AtomSep.sepConj_emp] using interpStackSegs_to_uninit (ab 0) (lo := 21072) (hi := 21136)
      (segs := [.init 21072 16 b21072, .init 21088 16 b21088, .init 21104 16 b21104, .init 21120 16 b21120]) ⟨rfl, hLb72, by decide, rfl, hLb88, by decide, rfl, hLb04, by decide, rfl, hLb20, by decide, rfl⟩ (by decide)
  let Frest : SepProp := ptsToUninit (ab 0) 32 ∗ ptsTo (ab 0 + 32#64) .full b32 ∗ ptsTo (ab 0 + 40#64) .full b40 ∗ ptsTo (ab 0 + 56#64) .full b56 ∗
    ptsToUninit (ab 0 + 64#64) 88 ∗ ptsTo (ab 0 + 8656#64) .full srcBs ∗ ptsTo (ab 0 + 10704#64) .full (List.replicate 10240 0#8) ∗
    ptsTo (ab 0 + 20944#64) .full b20944 ∗ ptsTo (ab 0 + 20960#64) .full b20960 ∗ ptsToUninit (ab 0 + 20976#64) 96 ∗ ptsToUninit (ab 0 + 21136#64) 208 ∗
    ptsToUninit (ab 0 + 21352#64) 2152 ∗ ptsToUninit (ab 0 + 23536#64) 1904 ∗ interpStackSegs (ab 0) (segSlice 48 56 s6) ∗
    ptsTo (ab 0 + 152#64) .full (Val.encodeLE .w64 (.int .w64 (ab 0 + 21336#64))) ∗ interpStackSegs (ab 0) (segSlice 160 2384 s6) ∗
    interpStackSegs (ab 0) (segSlice 2448 8656 s6) ∗ interpStackSegs (ab 0) (segSlice 21344 21352 s6) ∗ KyberKgSampleRoCtx envCtx
  refine AtomSep.Entails.trans (by
      show _ ⊢ (ptsTo (ab 0 + 23504#64) .full (keccakSlicePairBytes seedPtr msg.length seedPtr msg.length) ∗
        ptsTo seedPtr dqSeed msg ∗ (|==> ptsToUninit (ab 0 + 21072#64) 64) ∗ (|==> ptsToUninit (ab 0 + 2384#64) 64) ∗ Frest)
      simp only [interpStackSegs, StackSeg.interp, bases, prologueBases, F4, Fcommon, Frest, AtomSep.sepConj_emp]
      have h238U : interpStackSegs (ab 0) (segSlice 2384 2448 s6) ⊢ |==> ptsToUninit (ab 0 + 2384#64) 64 := by
        simpa using interpStackSegs_to_uninit (ab 0) (segsContig_of_bool hc238 (segSlice_wf _ _ hWf6)) (by decide)
      rw [← hDescJoin]
      refine AtomSep.Entails.trans ?_ (AtomSep.sepConj_mono (AtomSep.Entails.refl _) (AtomSep.sepConj_mono (AtomSep.Entails.refl _) (AtomSep.sepConj_mono h210U (AtomSep.sepConj_mono h238U (AtomSep.Entails.refl _)))))
      ipm enter as [[h40, u20976, h72, h88, h04, h20, u21136, u21352, d0, d1, d2, d3, u23536], [hZ, u0a, h32, h56, u64, h20944, h20960, hDst, s238, [s48, h152, s160, s244, s213a, hSeed, hRo]]]; ipm frame!)
    (wpOps_call_keccak72_uninit (descPtr := ab 0 + 23504#64) (out0 := ab 0 + 21072#64) (out1 := ab 0 + 2384#64) (F := Frest)
      (by omega) (by rw [hMsgLen]; exact hSeedBnd) (by rw [envGetList_map_extEval bases _ _ _ hArg4]; simp [ExtVal.eval, bases, prologueBases]) fun retK72 => ?_)
  let segs70 : List StackSeg := [.uninit 0 32, .init 32 8 b32, .init 40 8 b40] ++ segSlice 48 56 s6 ++
    [.init 56 8 b56, .uninit 64 88, .init 152 8 (Val.encodeLE .w64 (.int .w64 (ab 0 + 21336#64)))] ++ segSlice 160 2384 s6 ++ [.init 2384 64 sha] ++ segSlice 2448 8656 s6 ++
    [.init 8656 2048 srcBs, .zero 10704 10240, .init 20944 16 b20944, .init 20960 16 b20960, .uninit 20976 96, .init 21072 64 sha, .uninit 21136 208] ++
    segSlice 21344 21352 s6 ++ [.uninit 21352 2152, .init 23504 32 (keccakSlicePairBytes seedPtr msg.length seedPtr msg.length), .uninit 23536 1904]
  have hDescLen : (keccakSlicePairBytes seedPtr msg.length seedPtr msg.length).length = 32 := by simp [keccakSlicePairBytes]
  have hC70 : segsContig 0 segs70 25440 :=
    segsContig_append (segsContig_append (segsContig_append (segsContig_append (segsContig_append (segsContig_append (segsContig_append (segsContig_append
      ⟨rfl, by decide, rfl, hLb32, by decide, rfl, hLb40, by decide, rfl⟩ (segsContig_of_bool hc48 (segSlice_wf _ _ hWf6)))
      ⟨rfl, hLb56, by decide, rfl, by decide, rfl, hV152Len, by decide, rfl⟩) (segsContig_of_bool hc160 (segSlice_wf _ _ hWf6)))
      ⟨rfl, hShaLen, by decide, rfl⟩) (segsContig_of_bool hc244 (segSlice_wf _ _ hWf6)))
      ⟨rfl, hSrcBsLen, by decide, rfl, by decide, rfl, hLb20944, by decide, rfl, hLb20960, by decide, rfl, by decide, rfl, hShaLen, by decide, rfl, by decide, rfl⟩)
      (segsContig_of_bool hc213a (segSlice_wf _ _ hWf6))) ⟨rfl, by decide, rfl, hDescLen, by decide, rfl, by decide, rfl⟩
  refine AtomSep.Entails.trans (by
    show _ ⊢ (interpStackSegs (ab 0) segs70 ∗ ptsTo seedPtr dqSeed msg ∗ KyberKgSampleRoCtx envCtx)
    simp only [segs70, Frest, interpStackSegs_append, interpStackSegs, StackSeg.interp, BitVec.add_zero, AtomSep.sepConj_emp]
    ipm enter as [hD, hS, hO0, hO1, [u0a, h32, h40, h56, u64, hDst, hZ, h20944, h20960, u20976, u21136, u21352, u23536, s48, h152, s160, s244, s213a, hRo]]; ipm frame!) ?_
  have hDrop71 : (kgBlk 1).ops.drop 71 = .load .w128 0 :: (kgBlk 1).ops.drop 72 := rfl
  rw [show (((kgBlk 1).ops.drop 70).take 1) = [.pure (.allocaAddr 0 21104) []] from rfl, List.singleton_append]
  apply wpOps_cons_pure_arm64; simp only [ProofLib.V4.evalCorePureOp, BitVec.ofInt_ofNat]; rw [hDrop71]
  refine materializeStackSegs (ab 0) hC70 (by decide) fun stack0 hLen0 hMatch70 => ?_
  simp only [BitVec.add_zero, Nat.sub_zero] at hLen0 hMatch70 ⊢; rw [← hDrop71]
  exact prologue_b1_end_wpOps habAlign hLen0 (stackMatchesSegs_init_mem (by simp [segs70]) hMatch70) (stackMatchesSegs_init_mem (by simp [segs70, sha]) hMatch70) hCont

/-! ## Section 6a: Keccak-f[1600] Dual-Lane Loop Configs (`K0..K7`) via `MlKemV5RejKeccak` -/

private inductive KArgSpec where
  | rcPtr
  | rcOff
  | carry (idx : Nat)
  | lane (k : Nat)
  deriving DecidableEq, Repr

private def KArgSpec.eval (s0 s1 : KeccakState) (rcBase : BitVec 64) (r : Nat) (carry : List Val) :
    KArgSpec → Val
  | .rcPtr => .int .w64 rcBase
  | .rcOff => .int .w64 (BitVec.ofNat 64 (8 * r))
  | .carry idx => carry.getD idx (.int .w64 0#64)
  | .lane k => .v128 (dualLane s0 s1 k)

private def KArgSpec.toParam : KArgSpec → KParamDesc
  | .rcPtr => .rcBase
  | .rcOff => .rcOff
  | .carry idx => .pass idx
  | .lane k => .lane k

private def KArgSpec.toExit : KArgSpec → KExitDesc
  | .rcPtr => .rcBase
  | .rcOff => .pass 999
  | .carry idx => .pass idx
  | .lane k => .lane k

private structure KeccakLoopMeta where
  hdr : BlockId
  exitBlk : BlockId
  hdrArgs : List KArgSpec
  exitArgs : List KArgSpec
  inSpills : List (Nat × Nat)
  exitSpills : List (Nat × Nat)
  writtenOffs : List Nat
  deriving DecidableEq, Repr

private def KeccakLoopMeta.toCfg (m : KeccakLoopMeta) : KeccakLoopCfg where
  params := m.hdrArgs.map KArgSpec.toParam
  slots := m.writtenOffs.map fun o => (o, (m.inSpills.find? (·.1 == o)).map Prod.snd, (m.exitSpills.find? (·.1 == o)).map Prod.snd)
  exitArgs := m.exitArgs.map KArgSpec.toExit

private def checkKeccakRound (m : KeccakLoopMeta) : Bool :=
  m.exitArgs.all (fun | .rcOff => false | _ => true) && m.inSpills.all (fun p => m.writtenOffs.contains p.1) &&
  m.exitSpills.all (fun p => m.writtenOffs.contains p.1 && (m.exitSpills.find? (·.1 == p.1) == some p)) &&
  m.writtenOffs.all (· + 16 ≤ 25440) && checkKeccak24Flat mlkemV5KyberKg_l1 m.hdr m.exitBlk 25440 m.toCfg 8

private def KSpillsMatch (s0 s1 : KeccakState) (spills : List (Nat × Nat)) (stack : List (BitVec 8)) : Prop :=
  stack.length = 25440 ∧ ∀ p ∈ spills, p.1 + 16 ≤ 25440 ∧ (stack.drop p.1).take 16 = Val.encodeLE .w128 (.v128 (dualLane s0 s1 p.2))

private theorem lane64_ext {u v : BitVec 128}
    (h0 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 u ⟨0, by decide⟩ = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v ⟨0, by decide⟩)
    (h1 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 u ⟨1, by decide⟩ = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v ⟨1, by decide⟩) : u = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hlt : k < 64
  · simpa [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64, hlt] using congrArg (fun x : BitVec 64 => x.getLsbD k) h0
  · simpa [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64, show k - 64 < 64 by omega, show 64 + (k - 64) = k by omega] using congrArg (fun x : BitVec 64 => x.getLsbD (k - 64)) h1

private theorem lane64_zero (i : Fin 2) : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 0#128 i = 0#64 := by fin_cases i <;> decide

private theorem map_eval_toParam (ab0 : BitVec 64) (s0 s1 : KeccakState) (rcBase : BitVec 64) (carry : List Val) : ∀ (specs : List KArgSpec),
    specs.map (KArgSpec.eval s0 s1 rcBase 0 carry) = evalLoopParams ab0 s0 s1 rcBase 0#64 carry (specs.map KArgSpec.toParam)
  | [] => rfl
  | sp :: rest => by cases sp <;> simp only [List.map_cons, KArgSpec.eval, KArgSpec.toParam, evalLoopParams, Nat.mul_zero, map_eval_toParam ab0 s0 s1 rcBase carry rest]

private theorem map_eval_toExit (ab0 : BitVec 64) (s0 s1 : KeccakState) (rcBase : BitVec 64) (carry : List Val) : ∀ (specs : List KArgSpec),
    specs.all (fun | .rcOff => false | _ => true) = true →
    evalLoopExitArgs ab0 s0 s1 rcBase carry (specs.map KArgSpec.toExit) = specs.map (KArgSpec.eval s0 s1 rcBase 24 carry)
  | [], _ => rfl
  | sp :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases sp with | rcOff => cases h.1 | rcPtr | carry _ | lane _ => simp only [List.map_cons, KArgSpec.eval, KArgSpec.toExit, evalLoopExitArgs, map_eval_toExit ab0 s0 s1 rcBase carry rest h.2]

private theorem keccakLoop_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {rcBase : BitVec 64} {mTail : BufMem} {carry : List Val}
    (m : KeccakLoopMeta) (hChk : checkKeccakRound m = true) (hRcCell : mTail[0]? = some (.init rcBase .discarded keccakRcAtom.bytes))
    {s0 s1 : KeccakState} {stack0 : List (BitVec 8)} (hSp0 : KSpillsMatch s0 s1 m.inSpills stack0)
    (hCont : ∀ stack', KSpillsMatch (keccakF1600 s0) (keccakF1600 s1) m.exitSpills stack' →
      (∀ lo n, (m.writtenOffs.all fun w => MlKemV5BufSim.disjointRange lo n w 16) = true → (stack'.drop lo).take n = (stack0.drop lo).take n) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        m.exitBlk (m.exitArgs.map (KArgSpec.eval (keccakF1600 s0) (keccakF1600 s1) rcBase 24 carry)) rs (.init (ab 0) .full stack' :: mTail) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop
      m.hdr (m.hdrArgs.map (KArgSpec.eval s0 s1 rcBase 0 carry)) rs (.init (ab 0) .full stack0 :: mTail) arm64BufRawSem := by
  simp only [checkKeccakRound, Bool.and_eq_true] at hChk; rcases hChk with ⟨⟨⟨⟨hNoRcOff, _⟩, hOutSub⟩, hWrBnd⟩, hFlat⟩
  rw [map_eval_toParam (ab 0) s0 s1 rcBase carry m.hdrArgs]
  have hSlotsMap : m.toCfg.slots.map Prod.fst = m.writtenOffs := by simp [KeccakLoopMeta.toCfg, List.map_map, Function.comp_def]
  have hInSlots : ∀ p ∈ m.toCfg.inSlots, ∀ k, p.2 = some k → (stack0.drop p.1.toNat).take 16 = AsmCore.leBytes128 (dualLane s0 s1 k) := by
    intro p hp k hk; simp only [KeccakLoopCfg.inSlots, KeccakLoopMeta.toCfg, List.map_map, Function.comp_def, List.mem_map] at hp
    rcases hp with ⟨o, ho, rfl⟩; dsimp only at hk
    cases hFind : m.inSpills.find? (·.1 == o) with
    | none => simp [hFind] at hk
    | some q =>
      simp only [hFind, Option.map_some, Option.some.injEq] at hk; subst hk
      have hEqO : q.1 = o := by simpa [beq_iff_eq] using List.find?_some hFind
      have hBnd : o + 16 ≤ 25440 := by simpa [decide_eq_true_eq] using List.all_eq_true.mp hWrBnd o ho
      rw [show (BitVec.ofNat 64 o).toNat = o by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega), ← hEqO]
      exact (hSp0.2 q (List.mem_of_find?_eq_some hFind)).2
  refine bufReaches_keccak24_of_check (stkIdx := 0) (rcIdx := 1) m.toCfg hFlat (by decide) (by decide) hSp0.1 hInSlots rfl (by simpa using hRcCell) ?_
  intro stack' hLen' hOutSlots hPresByte; dsimp only [KeccakLoopMeta.toCfg, List.set]
  rw [map_eval_toExit (ab 0) (keccakF1600 s0) (keccakF1600 s1) rcBase carry m.exitArgs hNoRcOff]
  refine hCont stack' ⟨hLen', fun q hq => ?_⟩ fun lo n hAll => ?_
  · have hqOut := List.all_eq_true.mp hOutSub q hq; simp only [Bool.and_eq_true, beq_iff_eq] at hqOut
    have ho : q.1 ∈ m.writtenOffs := List.contains_iff_mem.mp hqOut.1
    have hBnd : q.1 + 16 ≤ 25440 := by simpa [decide_eq_true_eq] using List.all_eq_true.mp hWrBnd q.1 ho
    refine ⟨hBnd, ?_⟩
    have hSl := hOutSlots _ (by simp only [KeccakLoopCfg.outSlots, KeccakLoopMeta.toCfg, List.map_map, Function.comp_def, List.mem_map]; exact ⟨q.1, ho, rfl⟩) q.2 (by rw [hqOut.2]; rfl)
    rwa [show (BitVec.ofNat 64 q.1).toNat = q.1 by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)] at hSl
  · apply list_slice_eq_of_getElem?; intro j hLo hHi; apply hPresByte j; rw [hSlotsMap]; intro o ho
    have hD := List.all_eq_true.mp hAll o ho; simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq] at hD; omega

private def k0Meta : KeccakLoopMeta :=
  { hdr := 5, exitBlk := 9, inSpills := [(2000, 4)], exitSpills := [(1472, 1), (1504, 3), (2000, 4), (1488, 6)],
    writtenOffs := [1472, 1488, 1504, 1520, 1616, 1632, 1648, 2000, 2304, 2368],
    hdrArgs := [.rcOff, .carry 0, .rcPtr, .carry 1, .carry 2, .carry 3, .carry 4, .carry 5, .lane 0, .carry 6, .carry 7, .carry 8, .carry 9, .lane 19, .lane 2, .lane 3, .lane 8, .lane 7, .lane 11, .lane 14, .lane 13, .lane 10, .lane 22, .lane 23, .lane 24, .lane 5, .lane 15, .lane 6, .lane 1, .lane 20, .lane 18, .lane 12, .lane 21, .lane 9, .lane 17, .lane 16],
    exitArgs := [.carry 0, .rcPtr, .carry 1, .carry 2, .carry 3, .carry 4, .carry 5, .lane 0, .carry 6, .carry 7, .carry 8, .carry 9, .lane 19, .lane 2, .lane 8, .lane 7, .lane 11, .lane 14, .lane 13, .lane 10, .lane 22, .lane 23, .lane 24, .lane 5, .lane 15, .lane 20, .lane 18, .lane 12, .lane 21, .lane 9, .lane 17, .lane 16] }
private def k1Meta : KeccakLoopMeta :=
  { hdr := 10, exitBlk := 14, inSpills := [(1840, 4)], exitSpills := [(1440, 1), (1840, 4), (1296, 5), (1312, 6)],
    writtenOffs := [1296, 1312, 1440, 1456, 1568, 1584, 1600, 1840, 1952, 2272, 2368],
    hdrArgs := [.rcOff, .carry 0, .rcPtr, .carry 1, .carry 2, .carry 3, .carry 4, .carry 5, .carry 6, .carry 7, .carry 8, .carry 9, .lane 0, .lane 3, .lane 9, .lane 8, .lane 13, .lane 14, .lane 18, .lane 10, .lane 7, .lane 20, .lane 23, .lane 24, .lane 5, .lane 6, .lane 1, .lane 15, .lane 11, .lane 21, .lane 2, .lane 16, .lane 12, .lane 22, .lane 17, .lane 19],
    exitArgs := [.carry 0, .rcPtr, .carry 1, .carry 2, .carry 3, .carry 4, .carry 5, .carry 6, .carry 7, .carry 8, .carry 9, .lane 0, .lane 3, .lane 9, .lane 8, .lane 13, .lane 14, .lane 18, .lane 10, .lane 7, .lane 20, .lane 23, .lane 24, .lane 15, .lane 11, .lane 21, .lane 2, .lane 16, .lane 12, .lane 22, .lane 17, .lane 19] }
private def k2Meta : KeccakLoopMeta :=
  { hdr := 15, exitBlk := 19, inSpills := [(1552, 4)], exitSpills := [(1216, 1), (1232, 2), (1248, 3), (1552, 4)],
    writtenOffs := [1216, 1232, 1248, 1264, 1280, 1408, 1424, 1552, 1984, 2304, 2368],
    hdrArgs := [.rcOff, .carry 0, .rcPtr, .carry 1, .carry 2, .carry 3, .carry 4, .carry 5, .carry 6, .carry 7, .carry 8, .carry 9, .lane 2, .lane 8, .lane 9, .lane 18, .lane 15, .lane 14, .lane 17, .lane 0, .lane 13, .lane 23, .lane 24, .lane 5, .lane 22, .lane 6, .lane 20, .lane 16, .lane 11, .lane 21, .lane 7, .lane 12, .lane 3, .lane 1, .lane 19, .lane 10],
    exitArgs := [.carry 0, .rcPtr, .carry 1, .carry 2, .carry 3, .carry 4, .carry 5, .carry 6, .carry 7, .carry 8, .carry 9, .lane 2, .lane 8, .lane 9, .lane 18, .lane 15, .lane 14, .lane 17, .lane 0, .lane 13, .lane 23, .lane 24, .lane 5, .lane 22, .lane 6, .lane 20, .lane 16, .lane 11, .lane 21, .lane 7, .lane 12, .lane 3, .lane 1, .lane 19, .lane 10] }
private def k3Meta : KeccakLoopMeta :=
  { hdr := 20, exitBlk := 24, inSpills := [], exitSpills := [(2352, 2), (2288, 3), (2368, 4), (1680, 5), (1760, 6)],
    writtenOffs := [1680, 1744, 1760, 1776, 1792, 1808, 1984, 2256, 2288, 2304, 2320, 2336, 2352, 2368],
    hdrArgs := [.rcOff, .carry 0, .rcPtr, .carry 1, .carry 2, .carry 3, .carry 4, .carry 5, .carry 6, .carry 7, .carry 8, .carry 9, .lane 2, .lane 1, .lane 9, .lane 11, .lane 10, .lane 14, .lane 17, .lane 6, .lane 13, .lane 23, .lane 24, .lane 5, .lane 22, .lane 7, .lane 4, .lane 12, .lane 16, .lane 19, .lane 21, .lane 20, .lane 8, .lane 15, .lane 3, .lane 0, .lane 18],
    exitArgs := [.carry 0, .rcPtr, .carry 1, .carry 2, .carry 3, .carry 4, .carry 5, .carry 6, .carry 7, .carry 8, .carry 9, .lane 1, .lane 9, .lane 11, .lane 10, .lane 14, .lane 17, .lane 13, .lane 23, .lane 24, .lane 22, .lane 7, .lane 12, .lane 16, .lane 19, .lane 21, .lane 20, .lane 8, .lane 15, .lane 0, .lane 18] }
private def k4Meta : KeccakLoopMeta :=
  { hdr := 25, exitBlk := 29, inSpills := [(1536, 3), (1936, 4), (1824, 8), (1920, 9)],
    exitSpills := [(1200, 1), (1536, 3), (1824, 8), (1920, 9), (1936, 4)],
    writtenOffs := [1200, 1328, 1344, 1360, 1376, 1392, 1536, 1824, 1920, 1936, 2272, 2320, 2336],
    hdrArgs := [.rcOff, .carry 0, .rcPtr, .carry 1, .carry 2, .carry 3, .carry 4, .carry 5, .carry 6, .carry 7, .carry 8, .carry 9, .lane 2, .lane 14, .lane 7, .lane 12, .lane 11, .lane 0, .lane 1, .lane 24, .lane 19, .lane 5, .lane 6, .lane 21, .lane 13, .lane 23, .lane 18, .lane 17, .lane 10, .lane 20, .lane 15, .lane 22, .lane 16],
    exitArgs := [.carry 0, .rcPtr, .carry 1, .carry 2, .carry 3, .carry 4, .carry 5, .carry 6, .carry 7, .carry 8, .carry 9, .lane 2, .lane 14, .lane 7, .lane 12, .lane 11, .lane 0, .lane 1, .lane 24, .lane 19, .lane 5, .lane 6, .lane 21, .lane 13, .lane 23, .lane 18, .lane 17, .lane 10, .lane 20, .lane 15, .lane 22, .lane 16] }
private def k5Meta : KeccakLoopMeta :=
  { hdr := 30, exitBlk := 34,
    inSpills := [(2160, 3), (2336, 4), (2176, 5), (2224, 6), (1888, 7), (1712, 12), (2192, 13), (1856, 15)],
    exitSpills := [(2160, 3), (2336, 4), (2176, 5), (2224, 6), (1888, 7), (1712, 12), (2192, 13), (1856, 15)],
    writtenOffs := [1696, 1712, 1728, 1856, 1872, 1888, 1904, 1952, 2160, 2176, 2192, 2208, 2224, 2240, 2272, 2320, 2336],
    hdrArgs := [.rcOff, .carry 0, .rcPtr, .carry 1, .carry 2, .carry 3, .carry 4, .carry 5, .carry 6, .carry 7, .carry 8, .lane 9, .carry 9, .lane 14, .lane 8, .lane 2, .lane 10, .lane 11, .lane 21, .lane 24, .lane 18, .lane 23, .lane 19, .lane 20, .lane 0, .lane 16, .lane 22, .lane 17, .lane 1],
    exitArgs := [.carry 0, .rcPtr, .carry 1, .carry 2, .carry 3, .carry 4, .carry 5, .carry 6, .carry 7, .carry 8, .lane 9, .carry 9, .lane 14, .lane 8, .lane 2, .lane 10, .lane 11, .lane 21, .lane 24, .lane 18, .lane 23, .lane 19, .lane 20, .lane 0, .lane 16, .lane 22, .lane 17, .lane 1] }
private def k6Meta : KeccakLoopMeta :=
  { hdr := 89, exitBlk := 93, inSpills := [(2032, 15)], exitSpills := [(2032, 15), (2048, 1), (2352, 2), (2368, 4)],
    writtenOffs := [2000, 2032, 2048, 2096, 2112, 2128, 2144, 2256, 2288, 2304, 2352, 2368],
    hdrArgs := [.carry 0, .rcOff, .carry 1, .rcPtr, .carry 2, .carry 3, .carry 4, .carry 5, .carry 6, .carry 7, .carry 8, .lane 0, .carry 9, .lane 8, .lane 20, .lane 3, .lane 16, .lane 24, .lane 13, .lane 2, .lane 17, .lane 14, .lane 7, .lane 19, .lane 22, .lane 11, .lane 12, .lane 6, .lane 18, .lane 21, .lane 9, .lane 5, .lane 4, .lane 10, .lane 23, .lane 1],
    exitArgs := [.carry 0, .carry 1, .rcPtr, .carry 2, .carry 3, .carry 4, .carry 5, .carry 6, .carry 7, .carry 8, .lane 0, .carry 9, .lane 8, .lane 20, .lane 3, .lane 16, .lane 24, .lane 13, .lane 2, .lane 17, .lane 14, .lane 7, .lane 19, .lane 22, .lane 11, .lane 12, .lane 6, .lane 18, .lane 21, .lane 9, .lane 5, .lane 4, .lane 10, .lane 23, .lane 1] }
private def k7Meta : KeccakLoopMeta :=
  { hdr := 95, exitBlk := 99,
    inSpills := [(2080, 1), (2016, 2), (2160, 3), (2336, 4), (2176, 5), (2320, 9), (2064, 10)],
    exitSpills := [(2080, 1), (2016, 2), (2160, 3), (2336, 4), (2176, 5), (2320, 9), (2064, 10)],
    writtenOffs := [2000, 2016, 2064, 2080, 2160, 2176, 2192, 2208, 2224, 2240, 2272, 2320, 2336],
    hdrArgs := [.carry 0, .carry 1, .carry 2, .rcPtr, .carry 3, .carry 4, .carry 5, .carry 6, .carry 7, .carry 8, .carry 9, .carry 10, .carry 11, .lane 14, .lane 21, .lane 17, .lane 18, .lane 7, .lane 8, .lane 16, .lane 20, .lane 23, .lane 12, .lane 22, .lane 15, .lane 19, .lane 13, .lane 11, .lane 6, .lane 0, .lane 24, .rcOff],
    exitArgs := [.carry 0, .carry 1, .carry 2, .rcPtr, .carry 3, .carry 4, .carry 5, .carry 6, .carry 7, .carry 8, .carry 9, .carry 10, .carry 11, .lane 14, .lane 21, .lane 17, .lane 18, .lane 7, .lane 8, .lane 16, .lane 20, .lane 23, .lane 12, .lane 22, .lane 15, .lane 19, .lane 13, .lane 11, .lane 6, .lane 0, .lane 24] }

private theorem k0_chk : checkKeccakRound k0Meta = true := rfl
private theorem k1_chk : checkKeccakRound k1Meta = true := rfl
private theorem k2_chk : checkKeccakRound k2Meta = true := rfl
private theorem k3_chk : checkKeccakRound k3Meta = true := rfl
private theorem k4_chk : checkKeccakRound k4Meta = true := rfl
private theorem k5_chk : checkKeccakRound k5Meta = true := rfl
private theorem k6_chk : checkKeccakRound k6Meta = true := rfl
private theorem k7_chk : checkKeccakRound k7Meta = true := rfl


/-! ### Section 6b: Generic Glue & Squeeze Engine (`b4..b41 → b43` and `b88..b100 → b102`) -/

private theorem kgC2910_val : kgC2910 = 0xffffffffffffffffffffffffff0000ff#128 := by decide
private theorem kgC2920_val : kgC2920 = 0x000000000000000000000000001f0100#128 := by decide
private theorem kgC2930_val : kgC2930 = 0x000000000000000000000000001f0200#128 := by decide
private theorem kgC2940_val : kgC2940 = 0x000000000000000000000000001f0300#128 := by decide

private theorem word64OfBytesLE_eq_packLane64 (bs : List (BitVec 8)) (off : Nat) :
    AsmCore.word64OfBytesLE bs off = CryptoGames.SHA3.packLane64 bs off :=
  KeccakNeonDefs.word64OfBytesLE_eq_packLane64 bs off

private theorem packLane64_append_left {a b : List (BitVec 8)} {off : Nat} (h : off + 8 ≤ a.length) :
    CryptoGames.SHA3.packLane64 (a ++ b) off = CryptoGames.SHA3.packLane64 a off := by
  unfold CryptoGames.SHA3.packLane64
  have hAt : ∀ k < 8, (a ++ b).getD (off + k) 0#8 = a.getD (off + k) 0#8 := fun k hk => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : off + k < a.length)]
  simp only [show (a ++ b).getD off 0#8 = a.getD off 0#8 by simpa using hAt 0 (by decide),
    hAt 1 (by decide), hAt 2 (by decide), hAt 3 (by decide), hAt 4 (by decide), hAt 5 (by decide), hAt 6 (by decide), hAt 7 (by decide)]

private theorem shake128AbsorbRaw_getD {seed34 : List (BitVec 8)} (hLen : seed34.length = 34) (k : Nat) :
    (shake128AbsorbRaw seed34).getD k 0#64 =
      if k < 21 then CryptoGames.SHA3.packLane64 (seed34 ++ [0x1f#8] ++ List.replicate 132 0#8 ++ [0x80#8]) (8 * k) else 0#64 := by
  have hBlk : (CryptoGames.SHA3.keccakPadBlocks 168 0x1f#8 seed34).headD [] = seed34 ++ [0x1f#8] ++ List.replicate 132 0#8 ++ [0x80#8] := by
    unfold CryptoGames.SHA3.keccakPadBlocks
    simp only [show (168 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, show seed34.length / 168 = 0 by omega,
      show seed34.length % 168 = 34 by omega, Nat.zero_mul, List.drop_zero, List.range_zero, List.map_nil, List.nil_append, List.headD_cons]
    refine List.ext_getElem (by simp [hLen]) fun j hj1 _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    have hJ : j < 168 := by simpa using hj1
    have hL35 : (seed34 ++ [0x1f#8]).length = 35 := by simp [hLen]
    have hL167 : (seed34 ++ [0x1f#8] ++ List.replicate 132 0#8).length = 167 := by simp [hLen]
    by_cases hj167 : j = 167
    · subst hj167; rw [List.getElem_append_right (by omega)]; simp
    · simp only [show (j == 168 - 1) = false by rw [beq_eq_false_iff_ne]; omega, Bool.false_eq_true, ↓reduceIte]; rw [List.getElem_append_left (by omega)]
      by_cases hj34 : j < 34
      · simp only [hj34, ↓reduceIte]; rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]; simp [List.getD_eq_getElem?_getD, show j < seed34.length by omega]
      · simp only [hj34, ↓reduceIte]
        by_cases hEq34 : j = 34
        · subst hEq34; rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]; simp [hLen]
        · simp only [show (j == 34) = false by rw [beq_eq_false_iff_ne]; omega, Bool.false_eq_true, ↓reduceIte]; rw [List.getElem_append_right (by omega), List.getElem_replicate]
  unfold shake128AbsorbRaw; rw [hBlk]
  by_cases hk : k < 25
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some]
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_none, show ¬(k < 21) by omega, ↓reduceIte]

private theorem dualLane_shake128AbsorbRaw_rho {rho : List (BitVec 8)} (hRho : rho.length = 32) (c l0 l1 : Nat) {k : Nat} (hk : k < 4) :
    dualLane (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 l0])) (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 l1])) k =
      Ntt768SimdBase.dup2x64 (AsmCore.word64OfBytesLE rho (8 * k)) := by
  have hL : ∀ l, (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 l]).length = 34 := fun _ => by simp [hRho]
  apply lane64_ext <;> (simp only [KeccakNeonDefs.lane64_dualLane, ↓reduceIte, show ¬(1 = 0) by decide, Ntt768SimdBase.lane64_dup2x64,
    shake128AbsorbRaw_getD (hL _) k, show k < 21 by omega, word64OfBytesLE_eq_packLane64, List.append_assoc]; exact packLane64_append_left (by omega))

private theorem packLane64_shake128_tail {rho : List (BitVec 8)} (hRho : rho.length = 32) (c l k : Nat) (hGe : 4 ≤ k) :
    CryptoGames.SHA3.packLane64 (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 l] ++ [0x1f#8] ++ List.replicate 132 0#8 ++ [0x80#8]) (8 * k) =
    CryptoGames.SHA3.packLane64 ([BitVec.ofNat 8 c, BitVec.ofNat 8 l, 0x1f#8] ++ List.replicate 132 0#8 ++ [0x80#8]) (8 * (k - 4)) := by
  unfold CryptoGames.SHA3.packLane64
  have hAt : ∀ j < 8, (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 l] ++ [0x1f#8] ++ List.replicate 132 0#8 ++ [0x80#8]).getD (8 * k + j) 0#8 =
      ([BitVec.ofNat 8 c, BitVec.ofNat 8 l, 0x1f#8] ++ List.replicate 132 0#8 ++ [0x80#8]).getD (8 * (k - 4) + j) 0#8 := fun j hj => by
    rw [show rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 l] ++ [0x1f#8] ++ List.replicate 132 0#8 ++ [0x80#8] =
      rho ++ ([BitVec.ofNat 8 c, BitVec.ofNat 8 l, 0x1f#8] ++ List.replicate 132 0#8 ++ [0x80#8]) by simp,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hRho]; omega)]
    congr 2; rw [hRho]; omega
  simp only [show (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 l] ++ [0x1f#8] ++ List.replicate 132 0#8 ++ [0x80#8]).getD (8 * k) 0#8 =
    ([BitVec.ofNat 8 c, BitVec.ofNat 8 l, 0x1f#8] ++ List.replicate 132 0#8 ++ [0x80#8]).getD (8 * (k - 4)) 0#8 by simpa using hAt 0 (by decide),
    hAt 1 (by decide), hAt 2 (by decide), hAt 3 (by decide), hAt 4 (by decide), hAt 5 (by decide), hAt 6 (by decide), hAt 7 (by decide)]

private theorem packLane64_padTail (x y : BitVec 8) {k : Nat} (h5 : 5 ≤ k) (h21 : k < 21) :
    CryptoGames.SHA3.packLane64 ([x, y, 0x1f#8] ++ List.replicate 132 0#8 ++ [0x80#8]) (8 * (k - 4)) = if k = 20 then 0x8000000000000000#64 else 0#64 := by
  unfold CryptoGames.SHA3.packLane64
  have hAt : ∀ j < 8, ([x, y, 0x1f#8] ++ List.replicate 132 0#8 ++ [0x80#8]).getD (8 * (k - 4) + j) 0#8 = if k = 20 ∧ j = 7 then 0x80#8 else 0#8 := fun j hj => by
    have hL135 : ([x, y, 0x1f#8] ++ List.replicate 132 0#8).length = 135 := by simp
    by_cases h135 : 8 * (k - 4) + j = 135
    · have hk20 : k = 20 ∧ j = 7 := by omega
      rw [show (if k = 20 ∧ j = 7 then (0x80#8 : BitVec 8) else 0#8) = 0x80#8 by simp [hk20], h135, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hL135]), hL135]; rfl
    · have hNot : ¬(k = 20 ∧ j = 7) := by omega
      have h3 : ([x, y, 0x1f#8] : List (BitVec 8)).length = 3 := rfl
      rw [show (if k = 20 ∧ j = 7 then (0x80#8 : BitVec 8) else 0#8) = 0#8 by simp [hNot], List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [hL135]; omega), List.getElem?_append_right (by rw [h3]; omega), h3, List.getElem?_replicate]
      simp [show 8 * (k - 4) + j - 3 < 132 by omega]
  by_cases h20 : k = 20
  · subst h20
    have h0 : ([x, y, 0x1f#8] ++ List.replicate 132 0#8 ++ [0x80#8]).getD (8 * (20 - 4)) 0#8 = 0#8 := by have := hAt 0 (by decide); simp only [Nat.add_zero] at this; exact this
    simp only [↓reduceIte, h0, hAt 1 (by decide), hAt 2 (by decide), hAt 3 (by decide), hAt 4 (by decide), hAt 5 (by decide), hAt 6 (by decide), hAt 7 (by decide)]; decide
  · have h0 : ([x, y, 0x1f#8] ++ List.replicate 132 0#8 ++ [0x80#8]).getD (8 * (k - 4)) 0#8 = 0#8 := by simpa [h20] using hAt 0 (by decide)
    simp only [h20, ↓reduceIte, false_and, h0, hAt 1 (by decide), hAt 2 (by decide), hAt 3 (by decide), hAt 4 (by decide), hAt 5 (by decide), hAt 6 (by decide), hAt 7 (by decide)]; decide

private def kgIns8C (c : Nat) : BitVec 128 :=
  Ntt768SimdBase.simdIns8 0#128 0 ((BitVec.ofNat 64 c).truncate 8)
private def kgBslC0 (c : Nat) : BitVec 128 :=
  (((kgIns8C c ^^^ 0x001f001f001f001f001f001f001f001f#128) &&& kgC2910) ^^^ 0x001f001f001f001f001f001f001f001f#128)
private def kgBslC1 (c : Nat) : BitVec 128 := (((kgIns8C c ^^^ kgC2920) &&& kgC2910) ^^^ kgC2920)
private def kgBitC2 (c : Nat) : BitVec 128 := (kgC2930 ^^^ ((kgC2930 ^^^ kgIns8C c) &&& kgC2910))
private def kgBslC3 (c : Nat) : BitVec 128 := (((kgIns8C c ^^^ kgC2940) &&& kgC2910) ^^^ kgC2940)

private theorem bvInsertBits_bslC0_bslC1_eq_dualLane4 {rho : List (BitVec 8)} (hRho : rho.length = 32)
    {c : Nat} (hc : c < 4) :
    ProofLib.V4.bvInsertBits 64 64 (kgBslC0 c) (kgBslC1 c) =
      dualLane (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 0#8]))
               (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 1#8])) 4 := by
  have hL : ∀ l : Nat, (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 l]).length = 34 := fun _ => by simp [hRho]
  apply lane64_ext <;>
  · simp only [KeccakNeonDefs.lane64_dualLane, ↓reduceIte, show ¬(1 = 0) by decide,
      shake128AbsorbRaw_getD (hL _) 4, show (4 : Nat) < 21 by decide,
      packLane64_shake128_tail hRho c _ 4 (by decide)]
    have hc4 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hc4 with rfl | rfl | rfl | rfl <;>
    · simp only [kgBslC0, kgBslC1, kgIns8C, kgC2910_val, kgC2920_val]; decide

private theorem bvInsertBits_bitC2_bslC3_eq_dualLane4 {rho : List (BitVec 8)} (hRho : rho.length = 32)
    {c : Nat} (hc : c < 4) :
    ProofLib.V4.bvInsertBits 64 64 (kgBitC2 c) (kgBslC3 c) =
      dualLane (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 2#8]))
               (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 3#8])) 4 := by
  have hL : ∀ l : Nat, (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 l]).length = 34 := fun _ => by simp [hRho]
  apply lane64_ext <;>
  · simp only [KeccakNeonDefs.lane64_dualLane, ↓reduceIte, show ¬(1 = 0) by decide,
      shake128AbsorbRaw_getD (hL _) 4, show (4 : Nat) < 21 by decide,
      packLane64_shake128_tail hRho c _ 4 (by decide)]
    have hc4 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hc4 with rfl | rfl | rfl | rfl <;>
    · simp only [kgBitC2, kgBslC3, kgIns8C, kgC2910_val, kgC2930_val, kgC2940_val]; decide

private theorem simdZip2_2d_bitC2_bslC3_eq_zero {c : Nat} (hc : c < 4) :
    Ntt768SimdBase.simdZip2_2d (kgBitC2 c) (kgBslC3 c) = 0#128 := by
  have hc4 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hc4 with rfl | rfl | rfl | rfl <;>
  · simp only [kgBitC2, kgBslC3, kgIns8C, kgC2910_val, kgC2930_val, kgC2940_val]; decide

private theorem dualLane_shake128AbsorbRaw_lane20 {rho : List (BitVec 8)} (hRho : rho.length = 32)
    (c l0 l1 : Nat) :
    Ntt768SimdBase.simdFneg2d 0#128 =
      dualLane (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 l0]))
               (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 l1])) 20 := by
  have hL : ∀ l, (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 l]).length = 34 := fun _ => by simp [hRho]
  apply lane64_ext <;>
  · simp only [KeccakNeonDefs.lane64_dualLane, ↓reduceIte, show ¬(1 = 0) by decide,
      shake128AbsorbRaw_getD (hL _) 20, show (20 : Nat) < 21 by decide,
      packLane64_shake128_tail hRho c _ 20 (by decide), packLane64_padTail (k := 20) _ _ (by decide) (by decide)]
    decide

private theorem dualLane_shake128AbsorbRaw_zero_lane {rho : List (BitVec 8)} (hRho : rho.length = 32)
    (c l0 l1 k : Nat) (hGe5 : 5 ≤ k) (hNe20 : k ≠ 20) :
    0#128 = dualLane (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 l0]))
                     (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 l1])) k := by
  have hL : ∀ l, (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 l]).length = 34 := fun _ => by simp [hRho]
  apply lane64_ext <;>
  · simp only [lane64_zero, KeccakNeonDefs.lane64_dualLane, ↓reduceIte, show ¬(1 = 0) by decide,
      shake128AbsorbRaw_getD (hL _) k]
    split
    · rename_i hk21
      rw [packLane64_shake128_tail hRho c _ k (by omega), packLane64_padTail _ _ hGe5 hk21]
      simp [hNe20]
    · rfl

private theorem encodeLE_w64_eq_unpackLane64 (w : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 w) = CryptoGames.SHA3.unpackLane64 w := by
  rw [← KeccakNeonDefs.leBytes64_eq_unpackLane64]; rfl

private theorem encodeLE_w128_eq_split64 (v : BitVec 128) :
    Val.encodeLE .w128 (.v128 v) =
      CryptoGames.SHA3.unpackLane64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 0) ++
      CryptoGames.SHA3.unpackLane64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 1) := by
  have hP : v = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64 (fun l =>
      if l.val = 0 then LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 0
      else LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 1) := by
    apply lane64_ext <;> simp [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64_pack2x64]
  have h1 := KeccakNeonDefs.leBytes128_pack2x64
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 0)
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 1)
  rw [← hP] at h1; exact h1

private theorem encodeLE_w128_zip1_dualLane (s0 s1 : KeccakState) (a b : Nat) :
    Val.encodeLE .w128 (.v128 (Ntt768SimdBase.simdZip1_2d (dualLane s0 s1 a) (dualLane s0 s1 b))) =
      CryptoGames.SHA3.unpackLane64 (s0.getD a 0#64) ++ CryptoGames.SHA3.unpackLane64 (s0.getD b 0#64) := by
  rw [encodeLE_w128_eq_split64, Ntt768SimdBase.lane64_simdZip1_2d, Ntt768SimdBase.lane64_simdZip1_2d]
  simp [KeccakNeonDefs.lane64_dualLane]

private theorem encodeLE_w128_zip2_dualLane (s0 s1 : KeccakState) (a b : Nat) :
    Val.encodeLE .w128 (.v128 (Ntt768SimdBase.simdZip2_2d (dualLane s0 s1 a) (dualLane s0 s1 b))) =
      CryptoGames.SHA3.unpackLane64 (s1.getD a 0#64) ++ CryptoGames.SHA3.unpackLane64 (s1.getD b 0#64) := by
  rw [encodeLE_w128_eq_split64, Ntt768SimdBase.lane64_simdZip2_2d, Ntt768SimdBase.lane64_simdZip2_2d]
  simp [KeccakNeonDefs.lane64_dualLane]

private theorem encodeLE_w64_trunc_dualLane (s0 s1 : KeccakState) (a : Nat) :
    Val.encodeLE .w64 (.int .w64 ((dualLane s0 s1 a).truncate 64)) =
      CryptoGames.SHA3.unpackLane64 (s0.getD a 0#64) := by
  rw [encodeLE_w64_eq_unpackLane64]
  change CryptoGames.SHA3.unpackLane64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (dualLane s0 s1 a) 0) = _
  simp [KeccakNeonDefs.lane64_dualLane]

private theorem encodeLE_w64_lane1_dualLane (s0 s1 : KeccakState) (a : Nat) :
    Val.encodeLE .w64 (.int .w64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (dualLane s0 s1 a) 1)) =
      CryptoGames.SHA3.unpackLane64 (s1.getD a 0#64) := by
  rw [encodeLE_w64_eq_unpackLane64]; simp [KeccakNeonDefs.lane64_dualLane]

private theorem slice_append_split {α : Type} (xs : List α) (off n m : Nat) :
    (xs.drop off).take (n + m) = (xs.drop off).take n ++ (xs.drop (off + n)).take m := by
  rw [List.take_add, List.drop_drop, Nat.add_comm]

private theorem keccakExtractRate_21_eq_of_slices {stack : List (BitVec 8)} {base : Nat} (s : KeccakState)
    (hPairs : ∀ k < 10, (stack.drop (base + 16 * k)).take 16 =
      CryptoGames.SHA3.unpackLane64 (s.getD (2 * k) 0#64) ++
      CryptoGames.SHA3.unpackLane64 (s.getD (2 * k + 1) 0#64))
    (hLast : (stack.drop (base + 160)).take 8 = CryptoGames.SHA3.unpackLane64 (s.getD 20 0#64)) :
    (stack.drop base).take 168 = CryptoGames.SHA3.keccakExtractRate 21 s := by
  have hStep : ∀ m ≤ 10,
      (stack.drop base).take (16 * m) =
        ((List.range (2 * m)).map fun idx => CryptoGames.SHA3.unpackLane64 (s.getD idx 0#64)).flatten := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [show 16 * (m + 1) = 16 * m + 16 by omega, slice_append_split, ih (by omega), hPairs m (by omega)]
      rw [show List.range (2 * (m + 1)) = List.range (2 * m) ++ [2 * m, 2 * m + 1] by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.range_succ, List.range_succ]; simp]
      simp [List.map_append, List.flatten_append]
  rw [show (168 : Nat) = 160 + 8 by decide, slice_append_split, hStep 10 (le_refl _), hLast]
  unfold CryptoGames.SHA3.keccakExtractRate
  conv_rhs => rw [show (21 : Nat) = 20 + 1 by decide, List.range_succ, List.map_append, List.flatten_append]
  simp

/-- Generic pointwise environment matching helper shared across Glue, Clamp, and ColFinish engines. -/
private def envRel {α : Type} (R : α → Val → Prop) : List α → List Val → Prop
  | [], [] => True
  | a :: xs, v :: vs => R a v ∧ envRel R xs vs
  | _, _ => False

private theorem envRel_get? {α : Type} {R : α → Val → Prop} :
    ∀ {xs : List α} {vs : List Val}, envRel R xs vs → ∀ {i : Nat} {a : α}, xs[i]? = some a → R a (envGet vs i)
  | [], [], _, _, _, h => by cases h
  | _ :: _, _ :: _, h, 0, _, hq => by cases hq; exact h.1
  | _ :: _, _ :: _, h, i + 1, _, hq => envRel_get? h.2 hq
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => by cases h

private theorem envRel_append {α : Type} {R : α → Val → Prop} :
    ∀ {a1 a2 : List α} {b1 b2 : List Val}, envRel R a1 b1 → envRel R a2 b2 → envRel R (a1 ++ a2) (b1 ++ b2)
  | [], _, [], _, _, h2 => h2
  | _ :: _, _, _ :: _, _, h1, h2 => ⟨h1.1, envRel_append h1.2 h2⟩
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => by cases h

private theorem envRel_reverse {α : Type} {R : α → Val → Prop} :
    ∀ {xs : List α} {vs : List Val}, envRel R xs vs → envRel R xs.reverse vs.reverse
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => by simp only [List.reverse_cons]; exact envRel_append (envRel_reverse h.2) ⟨h.1, trivial⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem envRel_mapM {α : Type} {R : α → Val → Prop} {xs : List α} {vs : List Val} (hM : envRel R xs vs) :
    ∀ {vars : List VarId} {out : List α}, vars.mapM (fun i => xs[i]?) = some out → envRel R out (envGetList vs vars)
  | [], _, h => by cases h; trivial
  | v :: vars, _, h => by
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, Option.pure_def] at h
      rcases h with ⟨a, hA, rest, hR, hEq⟩; cases hEq
      exact ⟨envRel_get? hM hA, envRel_mapM hM hR⟩

private theorem envRel_map_of {α : Type} {R : α → Val → Prop} {f : α → Val} (hf : ∀ a, R a (f a)) :
    ∀ (xs : List α), envRel R xs (xs.map f)
  | [] => trivial
  | a :: xs => ⟨hf a, envRel_map_of hf xs⟩

/-- Symbolic value domain for all 19 glue & squeeze blocks (`b4..b41`, `b88..b100`). -/
private inductive GVal where
  | spPtr (off : Nat) | rcPtr | col | colPlus1
  | const32 (v : BitVec 32) | const64 (v : BitVec 64) | const128 (v : BitVec 128)
  | c2910 | c2920 | c2930 | c2940 | c2950
  | ins8C | bslC0 | bslC1 | bitC2 | bslC3
  | lane (tag k : Nat) | zip1 (tag a b : Nat) | zip2 (tag a b : Nat)
  | lane0_64 (tag k : Nat) | lane1_128 (tag k : Nat) | lane1_64 (tag k : Nat)
  | dead128
  deriving DecidableEq, Repr

private def GVal.memWTy : GVal → Option MemW
  | .spPtr _ | .rcPtr | .col | .colPlus1 | .const64 _ | .lane0_64 _ _ | .lane1_64 _ _ => some .w64
  | .const128 _ | .c2910 | .c2920 | .c2930 | .c2940 | .c2950 | .ins8C | .bslC0 | .bslC1 | .bitC2 | .bslC3
  | .lane _ _ | .zip1 _ _ _ | .zip2 _ _ _ | .lane1_128 _ _ | .dead128 => some .w128
  | .const32 _ => none

private def GVal.eval (st0 st1 : Nat → KeccakState) (ab0 rcBase : BitVec 64) (c : Nat) : GVal → Val
  | .spPtr off => .int .w64 (ab0 + BitVec.ofNat 64 off)
  | .rcPtr => .int .w64 rcBase
  | .col => .int .w64 (BitVec.ofNat 64 c)
  | .colPlus1 => .int .w64 (BitVec.ofNat 64 c + 1#64)
  | .const32 x => .int .w32 x
  | .const64 x => .int .w64 x
  | .const128 x => .v128 x
  | .c2910 => .v128 kgC2910
  | .c2920 => .v128 kgC2920
  | .c2930 => .v128 kgC2930
  | .c2940 => .v128 kgC2940
  | .c2950 => .v128 kgC2950
  | .ins8C => .v128 (kgIns8C c)
  | .bslC0 => .v128 (kgBslC0 c)
  | .bslC1 => .v128 (kgBslC1 c)
  | .bitC2 => .v128 (kgBitC2 c)
  | .bslC3 => .v128 (kgBslC3 c)
  | .lane tag k => .v128 (dualLane (st0 tag) (st1 tag) k)
  | .zip1 tag a b => .v128 (Ntt768SimdBase.simdZip1_2d (dualLane (st0 tag) (st1 tag) a) (dualLane (st0 tag) (st1 tag) b))
  | .zip2 tag a b => .v128 (Ntt768SimdBase.simdZip2_2d (dualLane (st0 tag) (st1 tag) a) (dualLane (st0 tag) (st1 tag) b))
  | .lane0_64 tag k => .int .w64 ((dualLane (st0 tag) (st1 tag) k).truncate 64)
  | .lane1_128 tag k => .v128 ((LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
      (dualLane (st0 tag) (st1 tag) k) 1).zeroExtend 128)
  | .lane1_64 tag k => .int .w64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
      (dualLane (st0 tag) (st1 tag) k) 1)
  | .dead128 => .v128 0#128

private def GVal.Matches (st0 st1 : Nat → KeccakState) (ab0 rcBase : BitVec 64) (c : Nat)
    (gv : GVal) (v : Val) : Prop :=
  match gv with
  | .dead128 => ∃ x : BitVec 128, v = .v128 x
  | _ => v = gv.eval st0 st1 ab0 rcBase c

private theorem GVal.matches_eq_eval {st0 st1 ab0 rcBase c} {gv : GVal} {v : Val}
    (hne : gv ≠ .dead128) (hM : gv.Matches st0 st1 ab0 rcBase c v) :
    v = gv.eval st0 st1 ab0 rcBase c := by
  cases gv <;> first | exact False.elim (hne rfl) | exact hM

private theorem GVal.matches_eval (st0 st1 ab0 rcBase c) (gv : GVal) :
    gv.Matches st0 st1 ab0 rcBase c (gv.eval st0 st1 ab0 rcBase c) := by
  cases gv <;> first | exact ⟨0#128, rfl⟩ | rfl

private theorem GVal.memWTy_sound {st0 st1 ab0 rcBase c} {gv : GVal} {w : MemW} {v : Val}
    (hTy : gv.memWTy = some w) (hM : gv.Matches st0 st1 ab0 rcBase c v) : v.ty = w.toTy := by
  cases gv <;> simp [GVal.memWTy] at hTy <;> subst hTy <;> simp [GVal.Matches, GVal.eval] at hM
  all_goals try (subst hM; rfl)
  rcases hM with ⟨_, rfl⟩; rfl

private abbrev gEnvMatches (st0 st1 : Nat → KeccakState) (ab0 rcBase : BitVec 64) (c : Nat) :=
  envRel (GVal.Matches st0 st1 ab0 rcBase c)

private theorem gEnvMatches_eq_map_eval {st0 st1 ab0 rcBase c} :
    ∀ {gs : List GVal} {vs : List Val},
      gEnvMatches st0 st1 ab0 rcBase c gs vs → (∀ g ∈ gs, g ≠ .dead128) →
      vs = gs.map (GVal.eval st0 st1 ab0 rcBase c)
  | [], [], _, _ => rfl
  | g :: gs, v :: vs, h, hNd => by
      rw [List.map_cons, GVal.matches_eq_eval (hNd g (by simp)) h.1,
        gEnvMatches_eq_map_eval h.2 (fun x hx => hNd x (by simp [hx]))]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp only [gEnvMatches, envRel] at h

private def gStackLookup (off : Nat) (w : MemW) : List (Nat × MemW × GVal) → Option GVal
  | [] => none
  | (o, w', gv) :: rest => if o == off && w' == w then some gv else gStackLookup off w rest

private def gStackUpdate (off : Nat) (w : MemW) (gv : GVal) (gs : List (Nat × MemW × GVal)) :
    List (Nat × MemW × GVal) :=
  (off, w, gv) :: gs.filter (fun p => MlKemV5BufSim.disjointRange off w.bytes p.1 p.2.1.bytes)

private def GStackMatches (st0 st1 : Nat → KeccakState) (ab0 rcBase : BitVec 64) (c : Nat)
    (gs : List (Nat × MemW × GVal)) (stack : List (BitVec 8)) : Prop :=
  stack.length = 25440 ∧
  ∀ p ∈ gs, p.1 + p.2.1.bytes ≤ 25440 ∧
    ∃ v, p.2.2.Matches st0 st1 ab0 rcBase c v ∧ v.ty = p.2.1.toTy ∧
      (stack.drop p.1).take p.2.1.bytes = Val.encodeLE p.2.1 v

private theorem gStackLookup_mem {off : Nat} {w : MemW} {gv : GVal} :
    ∀ {l : List (Nat × MemW × GVal)}, gStackLookup off w l = some gv → (off, w, gv) ∈ l
  | [], h => by cases h
  | (o, w', v') :: tl, h => by
      dsimp only [gStackLookup] at h
      split at h
      · rename_i hEq; simp only [Bool.and_eq_true, beq_iff_eq] at hEq
        rcases hEq with ⟨rfl, rfl⟩; cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (gStackLookup_mem h)

/-- Side conditions needed only when `stepGlueOp` emits `.lane 0 4`, `.lane 1 4`, `.lane 0 20`, or `zip2(bitC2, bslC3)`. -/
private structure GlueInitSide (st0 st1 : Nat → KeccakState) (c : Nat) : Prop where
  hc : c < 4
  lane4_01 : ProofLib.V4.bvInsertBits 64 64 (kgBslC0 c) (kgBslC1 c) = dualLane (st0 0) (st1 0) 4
  lane4_23 : ProofLib.V4.bvInsertBits 64 64 (kgBitC2 c) (kgBslC3 c) = dualLane (st0 1) (st1 1) 4
  lane20_0 : Ntt768SimdBase.simdFneg2d 0#128 = dualLane (st0 0) (st1 0) 20

private theorem if_beq_some {α : Type} {a b : Nat} {t e : Option α} {v : α}
    (h : (if a == b then t else e) = some v) : (a = b ∧ t = some v) ∨ (a ≠ b ∧ e = some v) := by
  by_cases hab : a = b
  · left; subst hab; simpa using h
  · right; simp [beq_false_of_ne hab] at h; exact ⟨hab, h⟩

private def stepGluePureVal (initMode : Bool) (pop : CorePureOp) (gargs : List GVal) : Option GVal :=
  match pop with
  | .allocaAddr 0 (.ofNat off) => match gargs with | [] => some (.spPtr off) | _ => none
  | .const .w32 x => match gargs with | [] => some (.const32 x) | _ => none
  | .const .w64 x => match gargs with | [] => some (.const64 x) | _ => none
  | .const128 x => match gargs with | [] => some (.const128 x) | _ => none
  | .bin bop w =>
      match bop, w, gargs with
      | .add, .w64, [.spPtr off, .const64 k] => if k.toNat < 2 ^ 63 then some (.spPtr (off + k.toNat)) else none
      | .add, .w64, [.const64 k, .spPtr off] => if k.toNat < 2 ^ 63 then some (.spPtr (off + k.toNat)) else none
      | .add, .w64, [.col, .const64 k] => if k == 1#64 then some .colPlus1 else none
      | .add, .w64, [.const64 k, .col] => if k == 1#64 then some .colPlus1 else none
      | .or, .w32, [.const32 x, .const32 y] => some (.const32 (x ||| y))
      | .or, .w64, [.const64 k, vb] => if k == 0#64 && vb.memWTy == some .w64 then some vb else none
      | .or, .w64, [va, .const64 k] => if k == 0#64 && va.memWTy == some .w64 then some va else none
      | _, _, _ => none
  | .zext .w32 .w64 => match gargs with | [.const32 x] => some (.const64 (x.zeroExtend 64)) | _ => none
  | .insertLane128 lo wd =>
      if initMode && lo == 64 && wd == 64 then
        match gargs with
        | [.bslC0, .bslC1] => some (.lane 0 4)
        | [.bitC2, .bslC3] => some (.lane 1 4)
        | _ => none
      else none
  | _ => none

private theorem stepGluePureVal_sound {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {st0 st1 : Nat → KeccakState} {rcBase : BitVec 64} {c : Nat}
    {initMode : Bool} (hSide : initMode = true → GlueInitSide st0 st1 c)
    {pop : CorePureOp} {gargs : List GVal} {args : List Val} {gv : GVal}
    (hStep : stepGluePureVal initMode pop gargs = some gv)
    (hArgs : gEnvMatches st0 st1 (ab 0) rcBase c gargs args) :
    gv.Matches st0 st1 (ab 0) rcBase c (evalCorePureOp symAddr ab tls pop args) := by
  have hV64Of : ∀ {g : GVal} {v : Val}, g.memWTy = some .w64 → g.Matches st0 st1 (ab 0) rcBase c v → ∃ x : BitVec 64, v = .int .w64 x := by
    intro g v hTy hM; have hT := GVal.memWTy_sound hTy hM
    cases hv : v with | int w' x => rw [hv] at hT; cases hT; exact ⟨x, rfl⟩ | bool _ | v128 _ => rw [hv] at hT; cases hT
  cases pop with
  | allocaAddr aid off =>
    cases aid with | succ _ => cases hStep | zero =>
    cases off with | negSucc _ => cases hStep | ofNat _ =>
    rcases gargs with _ | _ <;> try (cases hStep; done)
    rcases args with _ | _ <;> try (simp only [gEnvMatches, envRel] at hArgs; done)
    cases hStep; rfl
  | const w x =>
    cases w <;> try cases hStep
    all_goals rcases gargs with _ | _ <;> try (cases hStep; done)
    all_goals rcases args with _ | _ <;> try (simp only [gEnvMatches, envRel] at hArgs; done)
    all_goals cases hStep; rfl
  | const128 x =>
    rcases gargs with _ | _ <;> try (cases hStep; done)
    rcases args with _ | _ <;> try (simp only [gEnvMatches, envRel] at hArgs; done)
    cases hStep; rfl
  | bin bop w =>
    rcases gargs with _ | ⟨ga, _ | ⟨gb, _ | _⟩⟩
    · cases bop <;> cases w <;> simp [stepGluePureVal] at hStep
    · cases bop <;> cases w <;> simp [stepGluePureVal] at hStep
    · rcases args with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩ <;> simp only [gEnvMatches, envRel, and_false] at hArgs
      rcases hArgs with ⟨hMa, hMb, _⟩
      cases bop with
      | add =>
        cases w <;> try cases hStep
        cases ga <;> cases gb <;> dsimp only [stepGluePureVal] at hStep <;> try cases hStep
        · split at hStep; swap; · cases hStep
          cases hStep; dsimp only [GVal.Matches, GVal.eval] at hMa hMb; rw [hMa, hMb]
          exact congrArg (Val.int .w64) (bitvec_add_ofNat_toNat (ab 0) _ _).symm
        · split at hStep; swap; · cases hStep
          rename_i hk; simp only [beq_iff_eq] at hk; subst hk; cases hStep; dsimp only [GVal.Matches, GVal.eval] at hMa hMb; rw [hMa, hMb]; rfl
        · split at hStep; swap; · cases hStep
          cases hStep; dsimp only [GVal.Matches, GVal.eval] at hMa hMb; rw [hMa, hMb]
          exact congrArg (Val.int .w64) (bitvec_add_ofNat_toNat_comm (ab 0) _ _).symm
        · split at hStep; swap; · cases hStep
          rename_i hk; simp only [beq_iff_eq] at hk; subst hk; cases hStep; dsimp only [GVal.Matches, GVal.eval] at hMa hMb; rw [hMa, hMb]
          exact congrArg (Val.int .w64) (BitVec.add_comm _ _)
      | or =>
        cases w with
        | w32 =>
          cases ga <;> cases gb <;> dsimp only [stepGluePureVal] at hStep <;> try (cases hStep; done)
          cases hStep; dsimp only [GVal.Matches, GVal.eval] at hMa hMb; rw [hMa, hMb]; rfl
        | w64 =>
          dsimp only [stepGluePureVal] at hStep
          cases ga with
          | const64 k =>
            dsimp only at hStep; split at hStep; swap; · cases hStep
            rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq] at hC; rcases hC with ⟨rfl, hTy⟩; cases hStep
            rcases hV64Of hTy hMb with ⟨x, rfl⟩; dsimp only [GVal.Matches, GVal.eval] at hMa; rw [hMa]
            simpa [evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, ProofLib.V4.evalBinOp] using hMb
          | _ =>
            cases gb <;> dsimp only at hStep <;> try cases hStep
            split at hStep; swap; · cases hStep
            rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq] at hC; rcases hC with ⟨rfl, hTy⟩; cases hStep
            rcases hV64Of hTy hMa with ⟨x, rfl⟩; dsimp only [GVal.Matches, GVal.eval] at hMb; rw [hMb]
            simpa [evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, ProofLib.V4.evalBinOp] using hMa
        | w8 | w16 => cases hStep
      | _ => cases hStep
    · cases bop <;> cases w <;> simp [stepGluePureVal] at hStep
  | zext ws wd =>
    cases ws <;> cases wd <;> try cases hStep
    rcases gargs with _ | ⟨ga, _ | _⟩; · cases hStep
    · rcases args with _ | ⟨v1, _ | _⟩ <;> simp only [gEnvMatches, envRel, and_false] at hArgs
      cases ga <;> dsimp only [stepGluePureVal] at hStep <;> try (cases hStep; done)
      cases hStep; dsimp only [gEnvMatches, envRel, GVal.Matches, GVal.eval] at hArgs; rcases hArgs with ⟨rfl, _⟩; rfl
    · simp [stepGluePureVal] at hStep
  | insertLane128 lo wd =>
    dsimp only [stepGluePureVal] at hStep; split at hStep; swap; · cases hStep
    rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq] at hC; rcases hC with ⟨⟨hIm, rfl⟩, rfl⟩
    rcases gargs with _ | ⟨ga, _ | ⟨gb, _ | _⟩⟩
    · cases hStep
    · simp at hStep
    · rcases args with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩ <;> simp only [gEnvMatches, envRel, and_false] at hArgs
      cases ga <;> cases gb <;> dsimp only at hStep <;> try (cases hStep; done)
      · cases hStep; dsimp only [gEnvMatches, envRel, GVal.Matches, GVal.eval] at hArgs; rcases hArgs with ⟨rfl, rfl, _⟩
        rw [ProofLib.Core.V5.evalCorePureOp_insertLane128, (hSide hIm).lane4_01]; rfl
      · cases hStep; dsimp only [gEnvMatches, envRel, GVal.Matches, GVal.eval] at hArgs; rcases hArgs with ⟨rfl, rfl, _⟩
        rw [ProofLib.Core.V5.evalCorePureOp_insertLane128, (hSide hIm).lane4_23]; rfl
    · simp at hStep
  | _ => cases hStep

private def stepGlueRawDetVal (initMode : Bool) (id : Nat) (gargs : List GVal) : Option GVal :=
  match gargs with
  | [ga] =>
      if id == 0x05ef then match ga with | .const128 x => if initMode && x == 0#128 then some (.lane 0 20) else none | _ => none
      else if id == 0x0107 then match ga with | .lane t k => some (.lane0_64 t k) | .lane1_128 t k => some (.lane1_64 t k) | _ => none
      else if id == 0x0111 then match ga with | .lane t k => some (.lane0_64 t k) | _ => none
      else if id == 0x08b8 then match ga with | .lane t k => some (.lane1_128 t k) | _ => none
      else if id == 0x1587 then match ga with | .lane t k => some (.lane1_64 t k) | _ => none
      else none
  | [ga, gb] =>
      if id == 0x0343 then if ga == gb && ga.memWTy == some .w128 then some ga else none
      else if id == 0x1413 then match ga, gb with | .const128 x, .col => if x == 0#128 then some .ins8C else none | _, _ => none
      else if id == 0x083b then match ga, gb with | .lane t1 k1, .lane t2 k2 => if t1 == t2 then some (.zip1 t1 k1 k2) else none | _, _ => none
      else if id == 0x083f then
        match ga, gb with
        | .lane t1 k1, .lane t2 k2 => if t1 == t2 then some (.zip2 t1 k1 k2) else none
        | .bitC2, .bslC3 => if initMode then some (.const128 0#128) else none
        | _, _ => none
      else none
  | [ga, gb, gd] =>
      if id == 0x03a3 then
        match ga, gb, gd with
        | .c2910, .ins8C, .const128 x => if x == 0x001f001f001f001f001f001f001f001f#128 then some .bslC0 else none
        | .c2910, .ins8C, .c2920 => some .bslC1
        | .c2910, .ins8C, .c2940 => some .bslC3
        | _, _, _ => none
      else if id == 0x03c3 then
        match ga, gb, gd with | .c2930, .ins8C, .c2910 => some .bitC2 | _, _, _ => none
      else none
  | _ => none

private theorem stepGlueRawDetVal_sound {st0 st1 : Nat → KeccakState} {ab0 rcBase : BitVec 64} {c : Nat}
    {initMode : Bool} (hSide : initMode = true → GlueInitSide st0 st1 c)
    {id : Nat} {gargs : List GVal} {args : List Val} {gv : GVal}
    (hStep : stepGlueRawDetVal initMode id gargs = some gv)
    (hArgs : gEnvMatches st0 st1 ab0 rcBase c gargs args) :
    ∃ outV,
      (∃ eff timing retTys, ProofLib.Arm64.V4.arm64RawTable id = some (eff, timing, retTys) ∧
        ∀ cfg outs', ProofLib.Arm64.V4.arm64RawRel cfg id args outs' → outs' = [outV]) ∧
      gv.Matches st0 st1 ab0 rcBase c outV := by
  rcases gargs with _ | ⟨ga, _ | ⟨gb, _ | ⟨gd, _ | _⟩⟩⟩
  · cases hStep
  · rcases args with _ | ⟨v1, _ | _⟩ <;> try (simp only [gEnvMatches, envRel, and_false] at hArgs; done)
    rcases hArgs with ⟨hMa, _⟩; dsimp only [stepGlueRawDetVal] at hStep
    rcases if_beq_some hStep with ⟨rfl, h⟩ | ⟨_, hStep⟩
    · cases ga <;> dsimp only at h <;> try cases h
      split at h; swap; · cases h
      rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq] at hC; rcases hC with ⟨hIm, rfl⟩; cases h
      dsimp only [GVal.Matches, GVal.eval] at hMa; rw [hMa]
      exact ⟨_, MlKemV5BufSim.evalMlKemRaw_sound 0x05ef _ _ rfl, by simp [GVal.Matches, GVal.eval, (hSide hIm).lane20_0]⟩
    rcases if_beq_some hStep with ⟨rfl, h⟩ | ⟨_, hStep⟩
    · cases ga <;> dsimp only at h <;> try (cases h; done)
      · cases h; dsimp only [GVal.Matches, GVal.eval] at hMa; rw [hMa]; exact ⟨_, MlKemV5BufSim.evalMlKemRaw_sound 0x0107 _ _ rfl, rfl⟩
      · cases h; dsimp only [GVal.Matches, GVal.eval] at hMa; rw [hMa]; exact ⟨_, MlKemV5BufSim.evalMlKemRaw_sound 0x0107 _ _ rfl, by simp [GVal.Matches, GVal.eval]⟩
    rcases if_beq_some hStep with ⟨rfl, h⟩ | ⟨_, hStep⟩
    · cases ga <;> dsimp only at h <;> cases h
      dsimp only [GVal.Matches, GVal.eval] at hMa; rw [hMa]; exact ⟨_, MlKemV5BufSim.evalMlKemRaw_sound 0x0111 _ _ rfl, rfl⟩
    rcases if_beq_some hStep with ⟨rfl, h⟩ | ⟨_, hStep⟩
    · cases ga <;> dsimp only at h <;> try (cases h; done)
      cases h; dsimp only [GVal.Matches, GVal.eval] at hMa; rw [hMa]; exact ⟨_, MlKemV5BufSim.evalMlKemRaw_sound 0x08b8 _ _ rfl, rfl⟩
    rcases if_beq_some hStep with ⟨rfl, h⟩ | ⟨_, hStep⟩
    · cases ga <;> dsimp only at h <;> try (cases h; done)
      cases h; dsimp only [GVal.Matches, GVal.eval] at hMa; rw [hMa]; exact ⟨_, MlKemV5BufSim.evalMlKemRaw_sound 0x1587 _ _ rfl, rfl⟩
    cases hStep
  · rcases args with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩ <;> try (simp only [gEnvMatches, envRel, and_false] at hArgs; done)
    rcases hArgs with ⟨hMa, hMb, _⟩; dsimp only [stepGlueRawDetVal] at hStep
    rcases if_beq_some hStep with ⟨rfl, h⟩ | ⟨_, hStep⟩
    · split at h; swap; · cases h
      rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq] at hC; rcases hC with ⟨rfl, hTy⟩; cases h
      have hT1 := GVal.memWTy_sound hTy hMa; have hT2 := GVal.memWTy_sound hTy hMb
      cases hv1 : v1 with
      | v128 x1 =>
        cases hv2 : v2 with
        | v128 x2 =>
          rw [hv1] at hMa; rw [hv2] at hMb
          refine ⟨.v128 (x1 ||| x2), MlKemV5BufSim.evalMlKemRaw_sound 0x0343 _ _ rfl, ?_⟩
          by_cases hd : gv = .dead128
          · subst hd; exact ⟨_, rfl⟩
          · have hE1 := GVal.matches_eq_eval hd hMa; have hE2 := GVal.matches_eq_eval hd hMb; rw [← hE1] at hE2; cases hE2; simpa using hMa
        | int _ _ | bool _ => rw [hv2] at hT2; cases hT2
      | int _ _ | bool _ => rw [hv1] at hT1; cases hT1
    rcases if_beq_some hStep with ⟨rfl, h⟩ | ⟨_, hStep⟩
    · cases ga <;> cases gb <;> dsimp only at h <;> try cases h
      split at h; swap; · cases h
      rename_i hx; simp only [beq_iff_eq] at hx; subst hx; cases h
      dsimp only [GVal.Matches, GVal.eval] at hMa hMb; rw [hMa, hMb]; exact ⟨_, MlKemV5BufSim.evalMlKemRaw_sound 0x1413 _ _ rfl, rfl⟩
    rcases if_beq_some hStep with ⟨rfl, h⟩ | ⟨_, hStep⟩
    · cases ga <;> cases gb <;> dsimp only at h <;> try cases h
      split at h; swap; · cases h
      rename_i ht; simp only [beq_iff_eq] at ht; subst ht; cases h
      dsimp only [GVal.Matches, GVal.eval] at hMa hMb; rw [hMa, hMb]; exact ⟨_, MlKemV5BufSim.evalMlKemRaw_sound 0x083b _ _ rfl, rfl⟩
    rcases if_beq_some hStep with ⟨rfl, h⟩ | ⟨_, hStep⟩
    · cases ga <;> cases gb <;> dsimp only at h <;> try cases h
      · split at h; swap; · cases h
        rename_i hIm; cases h; dsimp only [GVal.Matches, GVal.eval] at hMa hMb; rw [hMa, hMb]
        exact ⟨_, MlKemV5BufSim.evalMlKemRaw_sound 0x083f _ _ rfl, by simp [GVal.Matches, GVal.eval, simdZip2_2d_bitC2_bslC3_eq_zero (hSide hIm).hc]⟩
      · split at h; swap; · cases h
        rename_i ht; simp only [beq_iff_eq] at ht; subst ht; cases h
        dsimp only [GVal.Matches, GVal.eval] at hMa hMb; rw [hMa, hMb]; exact ⟨_, MlKemV5BufSim.evalMlKemRaw_sound 0x083f _ _ rfl, rfl⟩
    cases hStep
  · rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩ <;> try (simp only [gEnvMatches, envRel, and_false] at hArgs; done)
    rcases hArgs with ⟨hMa, hMb, hMd, _⟩; dsimp only [stepGlueRawDetVal] at hStep
    rcases if_beq_some hStep with ⟨rfl, h⟩ | ⟨_, hStep⟩
    · cases ga with
      | c2910 =>
        cases gb with
        | ins8C =>
          cases gd <;> dsimp only at h <;> try (cases h; done)
          · split at h; swap; · cases h
            rename_i hx; simp only [beq_iff_eq] at hx; subst hx; cases h
            dsimp only [GVal.Matches, GVal.eval] at hMa hMb hMd; rw [hMa, hMb, hMd]; exact ⟨_, MlKemV5BufSim.evalMlKemRaw_sound 0x03a3 _ _ rfl, rfl⟩
          · cases h; dsimp only [GVal.Matches, GVal.eval] at hMa hMb hMd; rw [hMa, hMb, hMd]; exact ⟨_, MlKemV5BufSim.evalMlKemRaw_sound 0x03a3 _ _ rfl, rfl⟩
          · cases h; dsimp only [GVal.Matches, GVal.eval] at hMa hMb hMd; rw [hMa, hMb, hMd]; exact ⟨_, MlKemV5BufSim.evalMlKemRaw_sound 0x03a3 _ _ rfl, rfl⟩
        | _ => simp at h
      | _ => simp at h
    rcases if_beq_some hStep with ⟨rfl, h⟩ | ⟨_, hStep⟩
    · cases ga with
      | c2930 =>
        cases gb with
        | ins8C =>
          cases gd with
          | c2910 => cases h; dsimp only [GVal.Matches, GVal.eval] at hMa hMb hMd; rw [hMa, hMb, hMd]; exact ⟨_, MlKemV5BufSim.evalMlKemRaw_sound 0x03c3 _ _ rfl, rfl⟩
          | _ => simp at h
        | _ => simp at h
      | _ => simp at h
    cases hStep
  · cases hStep

private def gValBeq : GVal → GVal → Bool
  | .spPtr a, .spPtr b => Nat.beq a b
  | .rcPtr, .rcPtr | .col, .col | .colPlus1, .colPlus1
  | .c2910, .c2910 | .c2920, .c2920 | .c2930, .c2930 | .c2940, .c2940 | .c2950, .c2950
  | .ins8C, .ins8C | .bslC0, .bslC0 | .bslC1, .bslC1 | .bitC2, .bitC2 | .bslC3, .bslC3
  | .dead128, .dead128 => true
  | .const32 a, .const32 b => Nat.beq a.toNat b.toNat
  | .const64 a, .const64 b => Nat.beq a.toNat b.toNat
  | .const128 a, .const128 b => Nat.beq a.toNat b.toNat
  | .lane t1 k1, .lane t2 k2 | .lane0_64 t1 k1, .lane0_64 t2 k2
  | .lane1_128 t1 k1, .lane1_128 t2 k2 | .lane1_64 t1 k1, .lane1_64 t2 k2 => Nat.beq t1 t2 && Nat.beq k1 k2
  | .zip1 t1 a1 b1, .zip1 t2 a2 b2 | .zip2 t1 a1 b1, .zip2 t2 a2 b2 =>
      Nat.beq t1 t2 && Nat.beq a1 a2 && Nat.beq b1 b2
  | _, _ => false

private theorem gValBeq_eq_true {a b : GVal} (h : gValBeq a b = true) : a = b := by
  cases a <;> cases b <;> dsimp only [gValBeq] at h <;> try (cases h; done)
  all_goals first
    | rfl
    | (simp only [Nat.beq_eq] at h; subst h; rfl)
    | (simp only [Nat.beq_eq] at h; exact congrArg _ (BitVec.eq_of_toNat_eq h))
    | (simp only [Bool.and_eq_true, Nat.beq_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl)
    | (simp only [Bool.and_eq_true, Nat.beq_eq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl)

private def optGValBeq : Option GVal → Option GVal → Bool
  | none, none => true
  | some a, some b => gValBeq a b
  | _, _ => false

private theorem optGValBeq_eq_true {a b : Option GVal} (h : optGValBeq a b = true) : a = b := by
  cases a <;> cases b <;> dsimp only [optGValBeq] at h <;> try (cases h; done)
  · rfl
  · exact congrArg some (gValBeq_eq_true h)

private def gValListBeq : List GVal → List GVal → Bool
  | [], [] => true
  | a :: xs, b :: ys => gValBeq a b && gValListBeq xs ys
  | _, _ => false

private theorem gValListBeq_eq_true : ∀ {xs ys : List GVal}, gValListBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | a :: xs, b :: ys, h => by
      simp only [gValListBeq, Bool.and_eq_true] at h
      rw [gValBeq_eq_true h.1, gValListBeq_eq_true h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

private def optMemWBeq : Option MemW → MemW → Bool
  | some w1, w2 => MlKemV5SymEngine.memWBeq w1 w2
  | none, _ => false

private theorem optMemWBeq_eq_true {ow : Option MemW} {w : MemW} (h : optMemWBeq ow w = true) : ow = some w := by
  cases ow with
  | none => cases h
  | some w1 =>
      simp only [optMemWBeq, MlKemV5SymEngine.memWBeq_eq_beq, beq_iff_eq] at h
      rw [h]

private abbrev GStackTrie := MlKemV5SymEngine.NatTrie (MemW × GVal)

private def gStackTrieLookup (off : Nat) (w : MemW) (gt : GStackTrie) : Option GVal :=
  if Nat.beq (Nat.land off 7) 0 then
    match gt.get? (Nat.shiftRight off 3) with
    | some (w', gv) => if MlKemV5SymEngine.memWBeq w' w then some gv else none
    | none => none
  else none

private def gStackTrieClear (k : Nat) (w : MemW) (gt : GStackTrie) : GStackTrie :=
  let gt1 := match k with
    | 0 => gt
    | k' + 1 => match gt.get? k' with
      | some (.w128, _) => gt.set k' none
      | _ => gt
  match w with
  | .w128 => gt1.set (Nat.add k 1) none
  | _ => gt1

private def gStackTrieUpdate (off : Nat) (w : MemW) (gv : GVal) (gt : GStackTrie) : GStackTrie :=
  let k := Nat.shiftRight off 3
  (gStackTrieClear k w gt).set k (some (w, gv))

private def gStackTrieClearMany (gt : GStackTrie) : List Nat → GStackTrie
  | [] => gt
  | w :: rest =>
      let k := Nat.shiftRight w 3
      gStackTrieClearMany ((gStackTrieClear k .w128 gt).set k none) rest

private def gStackTrieInsertExitSpills (outTag : Nat) (gt : GStackTrie) : List (Nat × Nat) → GStackTrie
  | [] => gt
  | (off, lane) :: rest =>
      gStackTrieInsertExitSpills outTag (gStackTrieUpdate off .w128 (.lane outTag lane) gt) rest

private def gStackTrieOfList : List (Nat × MemW × GVal) → GStackTrie
  | [] => .empty
  | (off, w, gv) :: rest => (gStackTrieOfList rest).set (Nat.shiftRight off 3) (some (w, gv))

private def GStackTrieMatches (st0 st1 : Nat → KeccakState) (ab0 rcBase : BitVec 64) (c : Nat)
    (gt : GStackTrie) (stack : List (BitVec 8)) : Prop :=
  stack.length = 25440 ∧
  ∀ (k : Nat) (w : MemW) (gv : GVal), gt.get? k = some (w, gv) →
    8 * k + w.bytes ≤ 25440 ∧ (w = .w64 ∨ w = .w128) ∧
    ∃ v, gv.Matches st0 st1 ab0 rcBase c v ∧ v.ty = w.toTy ∧
      (stack.drop (8 * k)).take w.bytes = Val.encodeLE w v

private theorem nat_land7_eq_mod8 (n : Nat) : Nat.land n 7 = n % 8 :=
  Nat.and_two_pow_sub_one_eq_mod n 3

private theorem nat_shr3_eq_div8 (n : Nat) : Nat.shiftRight n 3 = n / 8 :=
  Nat.shiftRight_eq_div_pow n 3

private theorem gStackTrieLookup_sound {st0 st1 ab0 rcBase c} {off : Nat} {w : MemW} {gv : GVal}
    {gt : GStackTrie} {stack : List (BitVec 8)}
    (hStk : GStackTrieMatches st0 st1 ab0 rcBase c gt stack)
    (hLk : gStackTrieLookup off w gt = some gv) :
    off + w.bytes ≤ 25440 ∧ ∃ v, gv.Matches st0 st1 ab0 rcBase c v ∧ v.ty = w.toTy ∧
      (stack.drop off).take w.bytes = Val.encodeLE w v := by
  dsimp only [gStackTrieLookup] at hLk
  split at hLk; swap; · cases hLk
  rename_i hMod
  rw [Nat.beq_eq, nat_land7_eq_mod8] at hMod
  cases hGet : gt.get? (Nat.shiftRight off 3) with
  | none => rw [hGet] at hLk; cases hLk
  | some p =>
      rcases p with ⟨w', gv'⟩; rw [hGet] at hLk; dsimp only at hLk
      split at hLk; swap; · cases hLk
      rename_i hW; rw [MlKemV5SymEngine.memWBeq_eq_beq, beq_iff_eq] at hW; subst hW; cases hLk
      have hOff : 8 * Nat.shiftRight off 3 = off := by rw [nat_shr3_eq_div8]; omega
      rcases hStk.2 (Nat.shiftRight off 3) w' gv hGet with ⟨hBnd, _, hEx⟩
      rw [hOff] at hBnd hEx
      exact ⟨hBnd, hEx⟩

private theorem gStackTrieClear_get? {k j : Nat} {w w' : MemW} {gv' : GVal} {gt : GStackTrie}
    (h : (gStackTrieClear k w gt).get? j = some (w', gv')) :
    gt.get? j = some (w', gv') ∧
    (j + 1 = k → w' ≠ .w128) ∧
    (w = .w128 → j ≠ k + 1) := by
  dsimp only [gStackTrieClear] at h
  have hStep2 : ∀ (gt1 : GStackTrie),
      (match w with | .w128 => gt1.set (Nat.add k 1) none | _ => gt1).get? j = some (w', gv') →
      gt1.get? j = some (w', gv') ∧ (w = .w128 → j ≠ k + 1) := by
    intro gt1 h2
    cases w with
    | w128 =>
        rw [MlKemV5SymEngine.NatTrie.get?_set] at h2
        by_cases hEq : j = Nat.add k 1
        · simp only [hEq, ↓reduceIte] at h2; cases h2
        · simp only [hEq, ↓reduceIte] at h2; exact ⟨h2, fun _ hjk => hEq hjk⟩
    | w8 | w16 | w32 | w64 => exact ⟨h2, fun hw => by cases hw⟩
  rcases hStep2 _ h with ⟨h1, hNeK1⟩
  cases k with
  | zero => exact ⟨h1, fun h0 => by omega, hNeK1⟩
  | succ k' =>
      dsimp only at h1
      cases hPrev : gt.get? k' with
      | none =>
          rw [hPrev] at h1; dsimp only at h1
          exact ⟨h1, (fun hjk _ => by have hjk' : j = k' := (by omega); subst hjk'; rw [hPrev] at h1; cases h1), hNeK1⟩
      | some p =>
          rcases p with ⟨pw, pgv⟩
          cases pw with
          | w128 =>
              rw [hPrev] at h1; dsimp only at h1
              rw [MlKemV5SymEngine.NatTrie.get?_set] at h1
              by_cases hEq : j = k'
              · simp only [hEq, ↓reduceIte] at h1; cases h1
              · simp only [hEq, ↓reduceIte] at h1; exact ⟨h1, fun hjk _ => hEq (by omega), hNeK1⟩
          | w8 | w16 | w32 | w64 =>
              rw [hPrev] at h1; dsimp only at h1
              refine ⟨h1, fun hjk hw' => ?_, hNeK1⟩
              have : j = k' := by omega
              subst this; rw [hPrev] at h1; cases h1; cases hw'

private theorem gStackTrieClear_disjoint {k j : Nat} {w w' : MemW} {gv' : GVal} {gt : GStackTrie}
    (hw : w = .w64 ∨ w = .w128) (hw' : w' = .w64 ∨ w' = .w128)
    (hNe : j ≠ k) (h : (gStackTrieClear k w gt).get? j = some (w', gv')) :
    MlKemV5BufSim.disjointRange (8 * k) w.bytes (8 * j) w'.bytes = true := by
  rcases gStackTrieClear_get? h with ⟨_, hPrev, hNext⟩
  simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq]
  rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl <;> simp only [MemW.bytes]
  · omega
  · have : j + 1 ≠ k := fun hEq => hPrev hEq rfl; omega
  · have : j ≠ k + 1 := hNext rfl; omega
  · have h1 : j + 1 ≠ k := fun hEq => hPrev hEq rfl
    have h2 : j ≠ k + 1 := hNext rfl; omega

private theorem gStackTrieMatches_update {st0 st1 ab0 rcBase c}
    {gt : GStackTrie} {stack : List (BitVec 8)} {off : Nat} {w : MemW} {gv : GVal} {v : Val}
    (hStk : GStackTrieMatches st0 st1 ab0 rcBase c gt stack)
    (hMod : off % 8 = 0) (hw : w = .w64 ∨ w = .w128) (hBnd : off + w.bytes ≤ 25440)
    (hMv : gv.Matches st0 st1 ab0 rcBase c v) (hTy : v.ty = w.toTy) :
    GStackTrieMatches st0 st1 ab0 rcBase c (gStackTrieUpdate off w gv gt)
      (ProofLib.Core.V5.updateBytes stack off (Val.encodeLE w v)) := by
  have hEncLen : (Val.encodeLE w v).length = w.bytes := Val.encodeLE_length w v
  have hLen' : (ProofLib.Core.V5.updateBytes stack off (Val.encodeLE w v)).length = 25440 := by
    rw [updateBytes_length_eq stack off _ (by rw [hStk.1, hEncLen]; exact hBnd), hStk.1]
  refine ⟨hLen', fun j w' gv' hGet => ?_⟩
  dsimp only [gStackTrieUpdate] at hGet
  rw [MlKemV5SymEngine.NatTrie.get?_set] at hGet
  set k := Nat.shiftRight off 3
  have hOffK : 8 * k = off := by dsimp only [k]; rw [nat_shr3_eq_div8]; omega
  by_cases hEq : j = k
  · simp only [hEq, ↓reduceIte] at hGet; cases hGet; subst hEq; rw [hOffK]
    exact ⟨hBnd, hw, v, hMv, hTy, by simpa [hEncLen] using updateBytes_slice_eq' stack off (Val.encodeLE w v) (by rw [hStk.1, hEncLen]; exact hBnd)⟩
  · simp only [hEq, ↓reduceIte] at hGet
    rcases gStackTrieClear_get? hGet with ⟨hOld, _, _⟩
    rcases hStk.2 j w' gv' hOld with ⟨hjBnd, hjW, pv, hPv, hPTy, hPSl⟩
    have hDisj := gStackTrieClear_disjoint hw hjW hEq hGet
    rw [hOffK] at hDisj
    exact ⟨hjBnd, hjW, pv, hPv, hPTy, by
      rw [updateBytes_slice_disjoint' stack off (8 * j) w'.bytes (Val.encodeLE w v)
        (by rw [hStk.1, hEncLen]; exact hBnd) (by rw [hEncLen]; exact disjointRange_symm hDisj), hPSl]⟩

private theorem gStackTrieMatches_filterKey_disjoint {st0 st1 ab0 rcBase c}
    {gt : GStackTrie} {stack stack' : List (BitVec 8)} {dst len : Nat}
    (hStk : GStackTrieMatches st0 st1 ab0 rcBase c gt stack) (hLen' : stack'.length = 25440)
    (hPres : ∀ lo n, MlKemV5BufSim.disjointRange lo n dst len = true → (stack'.drop lo).take n = (stack.drop lo).take n) :
    GStackTrieMatches st0 st1 ab0 rcBase c
      (gt.filterKey fun k => MlKemV5BufSim.disjointRange (8 * k) 16 dst len) stack' := by
  refine ⟨hLen', fun j w' gv' hGet => ?_⟩
  rw [MlKemV5SymEngine.NatTrie.get?_filterKey] at hGet
  split at hGet; swap; · cases hGet
  rename_i hD16
  rcases hStk.2 j w' gv' hGet with ⟨hBnd, hW, v, hMv, hTy, hSl⟩
  have hDw : MlKemV5BufSim.disjointRange (8 * j) w'.bytes dst len = true := by
    simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq] at hD16 ⊢
    rcases hW with rfl | rfl <;> simp only [MemW.bytes] at * <;> omega
  exact ⟨hBnd, hW, v, hMv, hTy, by rw [hPres (8 * j) w'.bytes hDw, hSl]⟩

private theorem gStackTrieClearMany_get? :
    ∀ (ws : List Nat) (gt : GStackTrie) {j : Nat} {w' : MemW} {gv' : GVal},
      (w' = .w64 ∨ w' = .w128) →
      (∀ w ∈ ws, w % 8 = 0) →
      (gStackTrieClearMany gt ws).get? j = some (w', gv') →
      gt.get? j = some (w', gv') ∧ (ws.all fun w => MlKemV5BufSim.disjointRange (8 * j) w'.bytes w 16) = true
  | [], _, _, _, _, _, _, h => ⟨h, rfl⟩
  | w :: rest, gt, j, w', gv', hW', hMods, h => by
      dsimp only [gStackTrieClearMany] at h
      rcases gStackTrieClearMany_get? rest _ hW' (fun x hx => hMods x (List.mem_cons_of_mem _ hx)) h with ⟨hStep, hAllRest⟩
      rw [MlKemV5SymEngine.NatTrie.get?_set] at hStep
      by_cases hEq : j = Nat.shiftRight w 3
      · simp only [hEq, ↓reduceIte] at hStep; cases hStep
      · simp only [hEq, ↓reduceIte] at hStep
        rcases gStackTrieClear_get? hStep with ⟨hOld, _, _⟩
        have hModW : w % 8 = 0 := hMods w (by simp)
        have hWk : 8 * Nat.shiftRight w 3 = w := by rw [nat_shr3_eq_div8]; omega
        have hDisj := gStackTrieClear_disjoint (Or.inr rfl) hW' hEq hStep
        rw [hWk] at hDisj
        refine ⟨hOld, ?_⟩
        simp only [List.all_cons, Bool.and_eq_true]
        exact ⟨disjointRange_symm hDisj, hAllRest⟩

private theorem gStackTrieMatches_after_keccak {st0 st1 ab0 rcBase c}
    {m : KeccakLoopMeta} {outTag : Nat} {gt : GStackTrie} {stack stack' : List (BitVec 8)}
    (hStk : GStackTrieMatches st0 st1 ab0 rcBase c gt stack)
    (hWrMod : ∀ w ∈ m.writtenOffs, w % 8 = 0)
    (hExMod : ∀ p ∈ m.exitSpills, p.1 % 8 = 0)
    (hExitSp : KSpillsMatch (st0 outTag) (st1 outTag) m.exitSpills stack')
    (hPres : ∀ lo n, (m.writtenOffs.all fun w => MlKemV5BufSim.disjointRange lo n w 16) = true →
      (stack'.drop lo).take n = (stack.drop lo).take n) :
    GStackTrieMatches st0 st1 ab0 rcBase c
      (gStackTrieInsertExitSpills outTag (gStackTrieClearMany gt m.writtenOffs) m.exitSpills) stack' := by
  have hBase : GStackTrieMatches st0 st1 ab0 rcBase c (gStackTrieClearMany gt m.writtenOffs) stack' := by
    refine ⟨hExitSp.1, fun j w' gv' hGet => ?_⟩
    have hOld0 : gt.get? j = some (w', gv') := by
      -- First recover `gt.get? j = some (w', gv')` without needing `hW'` yet
      have aux : ∀ (ws : List Nat) (t : GStackTrie),
          (gStackTrieClearMany t ws).get? j = some (w', gv') → t.get? j = some (w', gv') := by
        intro ws; induction ws with
        | nil => intro t ht; exact ht
        | cons w rest ih =>
            intro t ht; dsimp only [gStackTrieClearMany] at ht
            have ht1 := ih _ ht
            rw [MlKemV5SymEngine.NatTrie.get?_set] at ht1
            by_cases hEq : j = Nat.shiftRight w 3
            · simp only [hEq, ↓reduceIte] at ht1; cases ht1
            · simp only [hEq, ↓reduceIte] at ht1; exact (gStackTrieClear_get? ht1).1
      exact aux m.writtenOffs gt hGet
    rcases hStk.2 j w' gv' hOld0 with ⟨hBnd, hW', v, hMv, hTy, hSl⟩
    have hDisj := (gStackTrieClearMany_get? m.writtenOffs gt hW' hWrMod hGet).2
    exact ⟨hBnd, hW', v, hMv, hTy, by rw [hPres (8 * j) w'.bytes hDisj, hSl]⟩
  have auxIns : ∀ (spills : List (Nat × Nat)) (t : GStackTrie),
      GStackTrieMatches st0 st1 ab0 rcBase c t stack' →
      (∀ p ∈ spills, p.1 % 8 = 0) →
      (∀ p ∈ spills, p.1 + 16 ≤ 25440 ∧ (stack'.drop p.1).take 16 = Val.encodeLE .w128 (.v128 (dualLane (st0 outTag) (st1 outTag) p.2))) →
      GStackTrieMatches st0 st1 ab0 rcBase c (gStackTrieInsertExitSpills outTag t spills) stack' := by
    intro spills; induction spills with
    | nil => intro t ht _ _; exact ht
    | cons p rest ih =>
        intro t ht hM hS
        dsimp only [gStackTrieInsertExitSpills]
        refine ih _ ⟨ht.1, fun j w' gv' hGet => ?_⟩ (fun q hq => hM q (List.mem_cons_of_mem _ hq))
          (fun q hq => hS q (List.mem_cons_of_mem _ hq))
        dsimp only [gStackTrieUpdate] at hGet
        rw [MlKemV5SymEngine.NatTrie.get?_set] at hGet
        by_cases hEq : j = Nat.shiftRight p.1 3
        · simp only [hEq, ↓reduceIte] at hGet; cases hGet; subst hEq
          have hPMod : p.1 % 8 = 0 := hM p (by simp)
          have hOff : 8 * Nat.shiftRight p.1 3 = p.1 := by rw [nat_shr3_eq_div8]; omega
          rcases hS p (by simp) with ⟨hBnd, hSl⟩
          rw [hOff]
          exact ⟨hBnd, Or.inr rfl, .v128 (dualLane (st0 outTag) (st1 outTag) p.2), rfl, rfl, hSl⟩
        · simp only [hEq, ↓reduceIte] at hGet
          exact ht.2 j w' gv' (gStackTrieClear_get? hGet).1
  exact auxIns m.exitSpills _ hBase hExMod hExitSp.2

private theorem gStackTrieMatches_ofList {st0 st1 ab0 rcBase c} {stack : List (BitVec 8)} :
    ∀ (l : List (Nat × MemW × GVal)),
      (∀ p ∈ l, p.1 % 8 = 0 ∧ (p.2.1 = .w64 ∨ p.2.1 = .w128)) →
      GStackMatches st0 st1 ab0 rcBase c l stack →
      GStackTrieMatches st0 st1 ab0 rcBase c (gStackTrieOfList l) stack
  | [], _, hStk => ⟨hStk.1, fun _ _ _ h => by cases h⟩
  | (off, w, gv) :: rest, hWf, hStk => by
      have ih := gStackTrieMatches_ofList rest (fun p hp => hWf p (List.mem_cons_of_mem _ hp))
        ⟨hStk.1, fun p hp => hStk.2 p (List.mem_cons_of_mem _ hp)⟩
      refine ⟨hStk.1, fun j w' gv' hGet => ?_⟩
      dsimp only [gStackTrieOfList] at hGet
      rw [MlKemV5SymEngine.NatTrie.get?_set] at hGet
      by_cases hEq : j = Nat.shiftRight off 3
      · simp only [hEq, ↓reduceIte] at hGet; cases hGet; subst hEq
        rcases hWf (off, w, gv) (by simp) with ⟨hMod, hW⟩
        have hOff : 8 * Nat.shiftRight off 3 = off := by rw [nat_shr3_eq_div8]; omega
        rcases hStk.2 (off, w, gv) (by simp) with ⟨hBnd, hEx⟩
        rw [hOff]
        exact ⟨hBnd, hW, hEx⟩
      · simp only [hEq, ↓reduceIte] at hGet
        exact ih.2 j w' gv' hGet

private def gStackTrieHasAll (req : List (Nat × MemW × GVal)) (gt : GStackTrie) : Bool :=
  req.all fun (off, w, gv) => optGValBeq (gStackTrieLookup off w gt) (some gv)

private theorem gStackMatches_of_trieHasAll {st0 st1 ab0 rcBase c}
    {req : List (Nat × MemW × GVal)} {gt : GStackTrie} {stack : List (BitVec 8)}
    (hHas : gStackTrieHasAll req gt = true) (hStk : GStackTrieMatches st0 st1 ab0 rcBase c gt stack) :
    GStackMatches st0 st1 ab0 rcBase c req stack := by
  refine ⟨hStk.1, fun p hp => ?_⟩
  have hLk := optGValBeq_eq_true (List.all_eq_true.mp hHas p hp)
  exact gStackTrieLookup_sound hStk hLk

private def gFastEnvMatches (st0 st1 : Nat → KeccakState) (ab0 rcBase : BitVec 64) (c : Nat)
    (fe : MlKemV5SymEngine.FastEnv GVal) (env : List Val) : Prop :=
  ∃ gs : List GVal, fe.Equiv gs ∧ gEnvMatches st0 st1 ab0 rcBase c gs env

private theorem gFastEnvMatches_ofArgs {st0 st1 ab0 rcBase c} {args : List GVal} {vs : List Val}
    (h : gEnvMatches st0 st1 ab0 rcBase c args vs) :
    gFastEnvMatches st0 st1 ab0 rcBase c (MlKemV5SymEngine.FastEnv.ofArgs args) vs.reverse :=
  ⟨args.reverse, MlKemV5SymEngine.FastEnv.equiv_ofArgs args, envRel_reverse h⟩

private theorem gFastEnvMatches_push {st0 st1 ab0 rcBase c} {fe : MlKemV5SymEngine.FastEnv GVal}
    {env : List Val} {gv : GVal} {v : Val}
    (hE : gFastEnvMatches st0 st1 ab0 rcBase c fe env) (hM : gv.Matches st0 st1 ab0 rcBase c v) :
    gFastEnvMatches st0 st1 ab0 rcBase c (fe.push gv) (v :: env) := by
  rcases hE with ⟨gs, hEq, hRel⟩
  exact ⟨gv :: gs, MlKemV5SymEngine.FastEnv.equiv_push hEq gv, ⟨hM, hRel⟩⟩

private theorem gFastEnvMatches_get? {st0 st1 ab0 rcBase c} {fe : MlKemV5SymEngine.FastEnv GVal}
    {env : List Val} {i : Nat} {gv : GVal}
    (hE : gFastEnvMatches st0 st1 ab0 rcBase c fe env) (hGet : fe.get? i = some gv) :
    gv.Matches st0 st1 ab0 rcBase c (envGet env i) := by
  rcases hE with ⟨gs, hEq, hRel⟩
  have h0 := MlKemV5SymEngine.FastEnv.equiv_getD hEq i .rcPtr
  have h1 := MlKemV5SymEngine.FastEnv.equiv_getD hEq i .col
  simp only [MlKemV5SymEngine.FastEnv.getD, hGet, List.getD_eq_getElem?_getD] at h0 h1
  have hGs : gs[i]? = some gv := by
    cases hg : gs[i]? with
    | none => rw [hg] at h0 h1; exact False.elim (by cases (h0.symm.trans h1))
    | some x => rw [hg] at h0; exact congrArg some h0.symm
  exact envRel_get? hRel hGs

private def fastEnvMapArgs (fe : MlKemV5SymEngine.FastEnv GVal) : List VarId → Option (List GVal)
  | [] => some []
  | i :: rest =>
      match fe.get? i with
      | none => none
      | some v => match fastEnvMapArgs fe rest with | none => none | some vs => some (v :: vs)

private theorem gFastEnvMatches_mapArgs {st0 st1 ab0 rcBase c} {fe : MlKemV5SymEngine.FastEnv GVal}
    {env : List Val} (hE : gFastEnvMatches st0 st1 ab0 rcBase c fe env) :
    ∀ {idxs : List VarId} {out : List GVal}, fastEnvMapArgs fe idxs = some out →
      gEnvMatches st0 st1 ab0 rcBase c out (envGetList env idxs)
  | [], _, h => by cases h; trivial
  | i :: rest, out, h => by
      dsimp only [fastEnvMapArgs] at h
      cases hG : fe.get? i with
      | none => rw [hG] at h; cases h
      | some v =>
          rw [hG] at h; dsimp only at h
          cases hR : fastEnvMapArgs fe rest with
          | none => rw [hR] at h; cases h
          | some vs =>
              rw [hR] at h; cases h
              exact ⟨gFastEnvMatches_get? hE hG, gFastEnvMatches_mapArgs hE hR⟩

private def stepGlueOp (allow : Nat → Nat → Bool) (initMode : Bool)
    (op : Op) (fe : MlKemV5SymEngine.FastEnv GVal) (gt : GStackTrie) :
    Option (MlKemV5SymEngine.FastEnv GVal × GStackTrie) :=
  match op with
  | .pure pop argVars =>
      match fastEnvMapArgs fe argVars with
      | none => none
      | some gargs =>
          match stepGluePureVal initMode pop gargs with
          | none => none
          | some gv => some (fe.push gv, gt)
  | .load w a =>
      if MlKemV5SymEngine.memWBeq w .w64 || MlKemV5SymEngine.memWBeq w .w128 then
        match fe.get? a with
        | some (.spPtr off) =>
            match gStackTrieLookup off w gt with
            | none => none
            | some gv => some (fe.push gv, gt)
        | _ => none
      else none
  | .store w a v =>
      if MlKemV5SymEngine.memWBeq w .w64 || MlKemV5SymEngine.memWBeq w .w128 then
        match fe.get? a, fe.get? v with
        | some (.spPtr off), some gv =>
            if Nat.beq (Nat.land off 7) 0 && Nat.ble (Nat.add off w.bytes) 25440 && allow off w.bytes && optMemWBeq gv.memWTy w then
              MlKemV5RejKeccak.forceTrie (gStackTrieUpdate off w gv gt) fun gt' => some (fe, gt')
            else none
        | _, _ => none
      else none
  | .isaRaw id argVars =>
      if Nat.beq id 0x0118 then
        match argVars with
        | [a] => match fe.get? a with
            | some gv => if optMemWBeq gv.memWTy .w128 then some (fe.push .dead128, gt) else none
            | none => none
        | _ => none
      else
        match fastEnvMapArgs fe argVars with
        | none => none
        | some gargs =>
            match stepGlueRawDetVal initMode id gargs with
            | none => none
            | some gv => some (fe.push gv, gt)
  | _ => none

private def stepGlueOps (allow : Nat → Nat → Bool) (initMode : Bool) :
    List Op → MlKemV5SymEngine.FastEnv GVal → GStackTrie → Option (MlKemV5SymEngine.FastEnv GVal × GStackTrie)
  | [], fe, gt => some (fe, gt)
  | op :: rest, fe, gt =>
      match stepGlueOp allow initMode op fe gt with
      | none => none
      | some (fe', gt') => stepGlueOps allow initMode rest fe' gt'

private theorem bufFuncMReaches_of_stepGlueOps {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {st0 st1 : Nat → KeccakState} {rcBase : BitVec 64} {c : Nat}
    {mTail : BufMem} {regs : RegEnv} {k : List Val → RegEnv → ProofLib.Core.V5.FuncM α}
    {Q : α → BufMem → Prop} {allow : Nat → Nat → Bool} {initMode : Bool}
    (hSide : initMode = true → GlueInitSide st0 st1 c) :
    ∀ {ops : List Op} {fe fe' : MlKemV5SymEngine.FastEnv GVal} {env : List Val}
      {gt gt' : GStackTrie} {stack : List (BitVec 8)},
      stepGlueOps allow initMode ops fe gt = some (fe', gt') →
      gFastEnvMatches st0 st1 (ab 0) rcBase c fe env → GStackTrieMatches st0 st1 (ab 0) rcBase c gt stack →
      (∀ env' stack', gFastEnvMatches st0 st1 (ab 0) rcBase c fe' env' → GStackTrieMatches st0 st1 (ab 0) rcBase c gt' stack' →
        (∀ lo n, (∀ off len, allow off len = true → MlKemV5BufSim.disjointRange lo n off len = true) → (stack'.drop lo).take n = (stack.drop lo).take n) →
        BufFuncMReaches (.init (ab 0) .full stack' :: mTail) (k env' regs) Q arm64BufRawSem) →
      BufFuncMReaches (.init (ab 0) .full stack :: mTail) (evalPromotedOps symAddr ab tls (ops.map .orig) env regs k) Q arm64BufRawSem
  | [], _, _, env, _, _, stack, hSt, hEnv, hStk, hCont => by cases hSt; exact hCont env stack hEnv hStk (fun _ _ _ => rfl)
  | op :: rest, fe, fe', env, gt, gt', stack, hSt, hEnv, hStk, hCont => by
      dsimp only [stepGlueOps] at hSt
      cases h1 : stepGlueOp allow initMode op fe gt with
      | none => rw [h1] at hSt; cases hSt
      | some p =>
      rcases p with ⟨fe1, gt1⟩; rw [h1] at hSt; dsimp only at hSt
      have hRec := fun {env1 stack1} =>
        bufFuncMReaches_of_stepGlueOps (symAddr := symAddr) (ab := ab) (tls := tls) (st0 := st0) (st1 := st1) (rcBase := rcBase) (c := c)
          (mTail := mTail) (regs := regs) (k := k) (Q := Q) (allow := allow) (initMode := initMode) hSide (ops := rest) (env := env1) (stack := stack1) hSt
      cases op with
      | pure pop argVars =>
        dsimp only [stepGlueOp] at h1
        cases hMap : fastEnvMapArgs fe argVars with
        | none => rw [hMap] at h1; cases h1
        | some gargs =>
          rw [hMap] at h1; dsimp only at h1
          cases hP : stepGluePureVal initMode pop gargs with
          | none => rw [hP] at h1; cases h1
          | some gv =>
            rw [hP] at h1; cases h1; simp only [List.map_cons, evalPromotedOps]
            exact hRec (gFastEnvMatches_push hEnv (stepGluePureVal_sound hSide hP (gFastEnvMatches_mapArgs hEnv hMap))) hStk hCont
      | load w addrVar =>
        dsimp only [stepGlueOp] at h1; split at h1; swap; · cases h1
        cases hA : fe.get? addrVar with
        | none => rw [hA] at h1; cases h1
        | some gAddr =>
          rw [hA] at h1; cases gAddr <;> try cases h1
          rename_i off; dsimp only at h1
          cases hLk : gStackTrieLookup off w gt with
          | none => rw [hLk] at h1; cases h1
          | some gv =>
            rw [hLk] at h1; cases h1
            have hMa : envGet env addrVar = .int .w64 (ab 0 + BitVec.ofNat 64 off) := gFastEnvMatches_get? hEnv hA
            rcases gStackTrieLookup_sound hStk hLk with ⟨hBnd, v, hMv, hTy, hSl⟩
            have hRead : (BufCell.init (ab 0) .full stack).read (ab 0 + BitVec.ofNat 64 off) w = some v := by
              rw [ProofLib.Core.V5.BufCell.read_init_at (ab 0) .full stack off w (by rw [hStk.1]; decide) (by rw [hStk.1]; exact hBnd), hSl, ProofLib.V4.Val.decodeLE_encodeLE w hTy]
            simp only [List.map_cons, evalPromotedOps, show (envGet env addrVar).as64 = ab 0 + BitVec.ofNat 64 off by rw [hMa]]
            exact ProofLib.Core.V5.BufFuncMReaches.load_at (idx := 0) rfl hRead (hRec (gFastEnvMatches_push hEnv hMv) hStk hCont)
      | store w addrVar valVar =>
        dsimp only [stepGlueOp] at h1; split at h1; swap; · cases h1
        rename_i hWBool
        have hW : w = .w64 ∨ w = .w128 := by
          simp only [Bool.or_eq_true, MlKemV5SymEngine.memWBeq_eq_beq, beq_iff_eq] at hWBool; exact hWBool
        cases hA : fe.get? addrVar with
        | none => rw [hA] at h1; cases h1
        | some gAddr =>
          rw [hA] at h1
          cases hV : fe.get? valVar with
          | none => rw [hV] at h1; cases gAddr <;> cases h1
          | some gv =>
            rw [hV] at h1; cases gAddr <;> try cases h1
            rename_i off; dsimp only at h1
            split at h1; swap; · cases h1
            rename_i hC
            simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, nat_land7_eq_mod8] at hC
            rcases hC with ⟨⟨⟨hMod, hBnd⟩, hAllow⟩, hTyBool⟩
            have hTy : gv.memWTy = some w := optMemWBeq_eq_true hTyBool
            have hForce : MlKemV5RejKeccak.forceTrie (gStackTrieUpdate off w gv gt) (fun gt' => some (fe, gt')) = some (fe, gStackTrieUpdate off w gv gt) := by
              cases gStackTrieUpdate off w gv gt <;> rfl
            rw [hForce] at h1; cases h1
            have hMa : envGet env addrVar = .int .w64 (ab 0 + BitVec.ofNat 64 off) := gFastEnvMatches_get? hEnv hA
            have hMv := gFastEnvMatches_get? hEnv hV; let v := envGet env valVar; let enc := Val.encodeLE w v
            have hEncLen : enc.length = w.bytes := Val.encodeLE_length w v
            have hBnd' : off + w.bytes ≤ 25440 := by simpa [Nat.add_eq] using hBnd
            have hWr := ProofLib.Core.V5.BufCell.write_init_at (ab 0) stack off w v (by rw [hStk.1]; decide) (by rw [hStk.1]; exact hBnd')
            have hStk' := gStackTrieMatches_update hStk hMod hW hBnd' hMv (GVal.memWTy_sound hTy hMv)
            simp only [List.map_cons, evalPromotedOps, show (envGet env addrVar).as64 = ab 0 + BitVec.ofNat 64 off by rw [hMa]]
            exact ProofLib.Core.V5.BufFuncMReaches.store_at (idx := 0) rfl hWr (hRec hEnv hStk' fun env'' stack'' hE'' hS'' hP'' =>
              hCont env'' stack'' hE'' hS'' fun lo n hAll => by rw [hP'' lo n hAll, updateBytes_slice_disjoint' stack off lo n enc (by rw [hStk.1, hEncLen]; exact hBnd') (by rw [hEncLen]; exact hAll off w.bytes hAllow)])
      | isaRaw id argVars =>
        dsimp only [stepGlueOp] at h1
        by_cases h118 : id = 0x0118
        · subst h118; simp only [show Nat.beq 0x0118 0x0118 = true from rfl, ↓reduceIte] at h1; rcases argVars with _ | ⟨a, _ | _⟩ <;> try cases h1
          cases ha : fe.get? a with
          | none => simp [ha] at h1
          | some ga =>
            simp only [ha] at h1; split at h1; swap; · cases h1
            rename_i hTyBool; have hTy := optMemWBeq_eq_true hTyBool; cases h1
            have hV128 := GVal.memWTy_sound hTy (gFastEnvMatches_get? hEnv ha)
            cases hv : envGet env a with
            | v128 x => simp only [List.map_cons, evalPromotedOps]; refine ProofLib.Arm64.V5.buf_step_isaRaw_preserveLow64 (env := env) (argVars := [a]) (v := x) (by simp only [envGetList, List.map, hv]) fun x' _ => hRec (gFastEnvMatches_push hEnv ⟨x', rfl⟩) hStk hCont
            | int _ _ | bool _ => rw [hv] at hV128; cases hV128
        · simp only [show Nat.beq id 0x0118 = false from MlKemV5SymEngine.nat_beq_false h118, Bool.false_eq_true, ↓reduceIte] at h1
          cases hMap : fastEnvMapArgs fe argVars with
          | none => rw [hMap] at h1; cases h1
          | some gargs =>
            rw [hMap] at h1; dsimp only at h1
            cases hR : stepGlueRawDetVal initMode id gargs with
            | none => rw [hR] at h1; cases h1
            | some gv =>
              rw [hR] at h1; cases h1
              rcases stepGlueRawDetVal_sound hSide hR (gFastEnvMatches_mapArgs hEnv hMap) with ⟨outV, ⟨_, _, _, hTab, hDet⟩, hMo⟩
              simp only [List.map_cons, evalPromotedOps]
              exact ProofLib.Core.V5.BufFuncMReaches.isaRaw_det1 (raw := arm64BufRawSem) hTab (fun outs' ⟨cfg, hRel⟩ => hDet cfg outs' hRel) (hRec (gFastEnvMatches_push hEnv hMo) hStk hCont)
      | _ => simp [stepGlueOp] at h1

private theorem wpFuncM_of_stepGlueOps_kyberKg {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {post : α → SepProp} {tailPost : List Val → SepProp}
    {st0 st1 : Nat → KeccakState} {rcBase : BitVec 64} {c : Nat}
    {mTail : BufMem} {regs : RegEnv} {k : List Val → RegEnv → ProofLib.Core.V5.FuncM α}
    {F : SepProp} {allow : Nat → Nat → Bool} {initMode : Bool}
    (hSide : initMode = true → GlueInitSide st0 st1 c)
    {ops : List Op} {rest : List PromotedOp} {fe fe' : MlKemV5SymEngine.FastEnv GVal} {env : List Val}
    {gt gt' : GStackTrie} {stack : List (BitVec 8)}
    (hStep : stepGlueOps allow initMode ops fe gt = some (fe', gt'))
    (hEnv : gFastEnvMatches st0 st1 (ab 0) rcBase c fe env) (hStk : GStackTrieMatches st0 st1 (ab 0) rcBase c gt stack)
    (hCont : ∀ env' stack', gFastEnvMatches st0 st1 (ab 0) rcBase c fe' env' → GStackTrieMatches st0 st1 (ab 0) rcBase c gt' stack' →
      (∀ lo n, (∀ off len, allow off len = true → MlKemV5BufSim.disjointRange lo n off len = true) → (stack'.drop lo).take n = (stack.drop lo).take n) →
      (interpBufMem arm64V4Arch.logic (.init (ab 0) .full stack' :: mTail) ∗ F) ⊢
        wpFuncM arm64V4Arch envCtx cfg onExit post tailPost (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest env' regs k)) :
    (interpBufMem arm64V4Arch.logic (.init (ab 0) .full stack :: mTail) ∗ F) ⊢
      wpFuncM arm64V4Arch envCtx cfg onExit post tailPost (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) env regs k) := by
  rw [MlKemV5BufSim.evalPromotedOps_append_bind, ProofLib.Core.V5.wpFuncM_bind arm64V4Arch envCtx cfg onExit post tailPost]
  refine ProofLib.Core.V5.wpFuncM_of_bufFuncMReaches (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg) (onExit := onExit) (tailPost := tailPost) (raw := arm64BufRawSem)
    (Q := fun p m' => ∃ env' stack', m' = .init (ab 0) .full stack' :: mTail ∧ p = (env', regs) ∧
      gFastEnvMatches st0 st1 (ab 0) rcBase c fe' env' ∧ GStackTrieMatches st0 st1 (ab 0) rcBase c gt' stack' ∧
      (∀ lo n, (∀ off len, allow off len = true → MlKemV5BufSim.disjointRange lo n off len = true) → (stack'.drop lo).take n = (stack.drop lo).take n)) (F := F)
    (bufFuncMReaches_of_stepGlueOps hSide hStep hEnv hStk (fun env' stack' hE' hS' hP' => ProofLib.Core.V5.BufFuncMReaches.ret ⟨env', stack', rfl, rfl, hE', hS', hP'⟩))
    (by rintro ⟨env', regs'⟩ m' ⟨_, stack', rfl, hEq, hE', hS', hP'⟩; cases hEq; exact hCont env' stack' hE' hS' hP')

/-- Step a single `.br` glue block or chain via `stepGlueOps` (O(log N) `IdxTree` + `FastEnv` + `NatTrie`). -/
private def stepGlueBlock (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) (allow : Nat → Nat → Bool) (initMode : Bool)
    (bid : BlockId) (inArgs : List GVal) (inStk : GStackTrie) :
    Option (BlockId × List GVal × GStackTrie) :=
  match blkTree.get? bid with
  | none => none
  | some blk =>
      match stepGlueOps allow initMode blk.ops (MlKemV5SymEngine.FastEnv.ofArgs inArgs) inStk with
      | none => none
      | some (fe', gt') =>
          match blk.term with
          | .br nextBlk argVars =>
              match fastEnvMapArgs fe' argVars with
              | none => none
              | some outArgs => some (nextBlk, outArgs, gt')
          | _ => none

private def stepGlueChainTo (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) (allow : Nat → Nat → Bool) (initMode : Bool) :
    List BlockId → BlockId → List GVal → GStackTrie → Option (List GVal × GStackTrie)
  | [], _, _, _ => none
  | [b], expectNext, inArgs, inStk =>
      match stepGlueBlock blkTree allow initMode b inArgs inStk with
      | some (nb, oa, os) => if Nat.beq nb expectNext then some (oa, os) else none
      | none => none
  | b :: b2 :: rest, expectNext, inArgs, inStk =>
      match stepGlueBlock blkTree allow initMode b inArgs inStk with
      | some (nb, oa, os) => if Nat.beq nb b2 then stepGlueChainTo blkTree allow initMode (b2 :: rest) expectNext oa os else none
      | none => none

private theorem bufReaches_of_stepGlueBlock
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {st0 st1 : Nat → KeccakState} {rcBase : BitVec 64} {c : Nat} {mTail : BufMem} {allow : Nat → Nat → Bool} {initMode : Bool}
    (hSide : initMode = true → GlueInitSide st0 st1 c)
    {bid nextBlk : BlockId} {inArgs outArgs : List GVal} {args : List Val}
    {inStk outStk : GStackTrie} {stack : List (BitVec 8)}
    (hStep : stepGlueBlock (MlKemV5SymEngine.idxTreeOfList mlkemV5KyberKg_l1.blocks) allow initMode bid inArgs inStk = some (nextBlk, outArgs, outStk))
    (hArgs : gEnvMatches st0 st1 (ab 0) rcBase c inArgs args) (hStk : GStackTrieMatches st0 st1 (ab 0) rcBase c inStk stack)
    (hNext : ∀ args' stack', gEnvMatches st0 st1 (ab 0) rcBase c outArgs args' → GStackTrieMatches st0 st1 (ab 0) rcBase c outStk stack' →
      (∀ lo n, (∀ off len, allow off len = true → MlKemV5BufSim.disjointRange lo n off len = true) → (stack'.drop lo).take n = (stack.drop lo).take n) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop nextBlk args' rs (.init (ab 0) .full stack' :: mTail) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop bid args rs (.init (ab 0) .full stack :: mTail) arm64BufRawSem := by
  dsimp only [stepGlueBlock] at hStep
  rw [MlKemV5SymEngine.get?_idxTreeOfList] at hStep
  cases hBlk : mlkemV5KyberKg_l1.blocks[bid]? with
  | none => rw [hBlk] at hStep; cases hStep
  | some blk =>
    rw [hBlk] at hStep; dsimp only at hStep
    cases hOps : stepGlueOps allow initMode blk.ops (MlKemV5SymEngine.FastEnv.ofArgs inArgs) inStk with
    | none => rw [hOps] at hStep; cases hStep
    | some p =>
      rcases p with ⟨fe', gt'⟩; rw [hOps] at hStep; dsimp only at hStep
      cases hTerm : blk.term with
      | br nb argVars =>
        rw [hTerm] at hStep; dsimp only at hStep
        cases hMap : fastEnvMapArgs fe' argVars with
        | none => rw [hMap] at hStep; cases hStep
        | some oa =>
          rw [hMap] at hStep; cases hStep
          refine ProofLib.Core.V5.BufReaches.step_blk_eq hBlk (ops := blk.ops.map .orig) (by simp only [promoteBlock, Mem2RegPlan.empty, promoteOps_nil_fields]) ?_
          refine bufFuncMReaches_of_stepGlueOps hSide hOps (gFastEnvMatches_ofArgs hArgs) hStk fun env' stack' hE' hS' hP' => ?_
          simp only [evalPromotedTerm, hTerm]; exact ProofLib.Core.V5.BufFuncMReaches.ret (hNext _ stack' (gFastEnvMatches_mapArgs hE' hMap) hS' hP')
      | _ => rw [hTerm] at hStep; cases hStep

private theorem bufReaches_of_stepGlueChainTo
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {st0 st1 : Nat → KeccakState} {rcBase : BitVec 64} {c : Nat} {mTail : BufMem} {allow : Nat → Nat → Bool} {initMode : Bool}
    (hSide : initMode = true → GlueInitSide st0 st1 c) :
    ∀ {bids : List BlockId} {b0 nextBlk : BlockId} {inArgs outArgs : List GVal} {args : List Val}
      {inStk outStk : GStackTrie} {stack : List (BitVec 8)},
      bids.head? = some b0 →
      stepGlueChainTo (MlKemV5SymEngine.idxTreeOfList mlkemV5KyberKg_l1.blocks) allow initMode bids nextBlk inArgs inStk = some (outArgs, outStk) →
      gEnvMatches st0 st1 (ab 0) rcBase c inArgs args → GStackTrieMatches st0 st1 (ab 0) rcBase c inStk stack →
      (∀ args' stack', gEnvMatches st0 st1 (ab 0) rcBase c outArgs args' → GStackTrieMatches st0 st1 (ab 0) rcBase c outStk stack' →
        (∀ lo n, (∀ off len, allow off len = true → MlKemV5BufSim.disjointRange lo n off len = true) → (stack'.drop lo).take n = (stack.drop lo).take n) →
        BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop nextBlk args' rs (.init (ab 0) .full stack' :: mTail) arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop b0 args rs (.init (ab 0) .full stack :: mTail) arm64BufRawSem := by
  intro bids; induction bids with
  | nil => intro _ _ _ _ _ _ _ _ hHd; cases hHd
  | cons b tl ih =>
    intro b0 nextBlk inArgs outArgs args inStk outStk stack hHd hCh hArgs hStk hNext; cases hHd
    cases tl with
    | nil =>
      dsimp only [stepGlueChainTo] at hCh
      cases hB : stepGlueBlock (MlKemV5SymEngine.idxTreeOfList mlkemV5KyberKg_l1.blocks) allow initMode b inArgs inStk with
      | none => rw [hB] at hCh; cases hCh
      | some p =>
        rcases p with ⟨nb, oa, os⟩; rw [hB] at hCh; dsimp only at hCh; split at hCh; swap; · cases hCh
        rename_i hEq; rw [Nat.beq_eq] at hEq; subst hEq; cases hCh
        exact bufReaches_of_stepGlueBlock hSide hB hArgs hStk hNext
    | cons b2 rest =>
      dsimp only [stepGlueChainTo] at hCh
      cases hB : stepGlueBlock (MlKemV5SymEngine.idxTreeOfList mlkemV5KyberKg_l1.blocks) allow initMode b inArgs inStk with
      | none => rw [hB] at hCh; cases hCh
      | some p =>
        rcases p with ⟨nb, midArgs, midStk⟩; rw [hB] at hCh; dsimp only at hCh; split at hCh; swap; · cases hCh
        rename_i hEq; rw [Nat.beq_eq] at hEq; subst hEq
        refine bufReaches_of_stepGlueBlock hSide hB hArgs hStk fun args1 stack1 hA1 hS1 hP1 => ?_
        exact ih rfl hCh hA1 hS1
          (fun args2 stack2 hA2 hS2 hP2 => hNext args2 stack2 hA2 hS2 fun lo n hD => by rw [hP2 lo n hD, hP1 lo n hD])

private def gValMatchesKArg (inTag : Nat) (initMode : Bool) (carries : List GVal)
    (gv : GVal) (sp : KArgSpec) : Bool :=
  match sp with
  | .rcPtr => gValBeq gv .rcPtr
  | .rcOff => gValBeq gv (.const64 0#64)
  | .carry i => !gValBeq gv .dead128 && optGValBeq carries[i]? (some gv)
  | .lane k =>
      if gValBeq gv (.lane inTag k) then true
      else if initMode then
        (Nat.blt k 4 && gValBeq gv (.lane 0 k)) || (Nat.beq k 20 && gValBeq gv (.lane 0 20)) ||
        (Nat.ble 5 k && !Nat.beq k 20 && gValBeq gv (.const128 0#128))
      else false

private def gCheckKEntry (inTag : Nat) (initMode : Bool) (m : KeccakLoopMeta)
    (gargs : List GVal) (gt : GStackTrie) (carries : List GVal) : Bool :=
  Nat.beq gargs.length m.hdrArgs.length &&
  (gargs.zip m.hdrArgs).all (fun (gv, sp) => gValMatchesKArg inTag initMode carries gv sp) &&
  m.inSpills.all (fun (off, k) => optGValBeq (gStackTrieLookup off .w128 gt) (some (.lane inTag k)))

private def gExtractCarries (m : KeccakLoopMeta) (gargs : List GVal) : List GVal :=
  let pairs := (gargs.zip m.hdrArgs).filterMap fun (gv, sp) =>
    match sp with | .carry i => some (i, gv) | _ => none
  let maxI := pairs.foldl (fun acc p => max acc (p.1 + 1)) 0
  (List.range maxI).map fun i => (pairs.find? (fun p => Nat.beq p.1 i)).map Prod.snd |>.getD .dead128

private def gKExitArgs (outTag : Nat) (m : KeccakLoopMeta) (carries : List GVal) : List GVal :=
  m.exitArgs.map fun
    | .carry i => carries.getD i .dead128
    | .rcPtr => .rcPtr
    | .rcOff => .const64 192#64
    | .lane k => .lane outTag k

private def gKExitStk (outTag : Nat) (m : KeccakLoopMeta) (gt : GStackTrie) : GStackTrie :=
  gStackTrieInsertExitSpills outTag (gStackTrieClearMany gt m.writtenOffs) m.exitSpills

private def stepKMeta (inTag outTag : Nat) (initMode : Bool) (m : KeccakLoopMeta)
    (gargs : List GVal) (gt : GStackTrie) : Option (List GVal × GStackTrie) :=
  let carries := gExtractCarries m gargs
  if gCheckKEntry inTag initMode m gargs gt carries &&
      m.exitArgs.all (fun sp => match sp with | .carry i => Nat.blt i carries.length | _ => true) &&
      m.writtenOffs.all (fun w => Nat.beq (Nat.land w 7) 0) &&
      m.exitSpills.all (fun p => Nat.beq (Nat.land p.1 7) 0) then
    MlKemV5RejKeccak.forceTrie (gKExitStk outTag m gt) fun gt' => some (gKExitArgs outTag m carries, gt')
  else none

private theorem gCheckKEntry_sound {st0 st1 : Nat → KeccakState} {ab0 rcBase : BitVec 64} {c : Nat}
    {inTag : Nat} {initMode : Bool} {m : KeccakLoopMeta}
    {gargs : List GVal} {args : List Val} {gt : GStackTrie} {stack : List (BitVec 8)} {carries : List GVal}
    (hInit : initMode = true → (∀ k < 4, dualLane (st0 0) (st1 0) k = dualLane (st0 inTag) (st1 inTag) k) ∧
      dualLane (st0 0) (st1 0) 20 = dualLane (st0 inTag) (st1 inTag) 20 ∧ (∀ k, 5 ≤ k → k ≠ 20 → 0#128 = dualLane (st0 inTag) (st1 inTag) k))
    (hChk : gCheckKEntry inTag initMode m gargs gt carries = true)
    (hArgs : gEnvMatches st0 st1 ab0 rcBase c gargs args) (hStk : GStackTrieMatches st0 st1 ab0 rcBase c gt stack) :
    args = m.hdrArgs.map (KArgSpec.eval (st0 inTag) (st1 inTag) rcBase 0 (carries.map (GVal.eval st0 st1 ab0 rcBase c))) ∧
    KSpillsMatch (st0 inTag) (st1 inTag) m.inSpills stack := by
  let carryVals := carries.map (GVal.eval st0 st1 ab0 rcBase c)
  simp only [gCheckKEntry, Bool.and_eq_true, Nat.beq_eq] at hChk; rcases hChk with ⟨⟨hLen, hAllArgs⟩, hAllSp⟩
  have hArgsEq : ∀ {gl : List GVal} {vl : List Val} {sl : List KArgSpec}, gl.length = sl.length → gEnvMatches st0 st1 ab0 rcBase c gl vl →
      ((gl.zip sl).all fun (gv, sp) => gValMatchesKArg inTag initMode carries gv sp) = true →
      vl = sl.map (KArgSpec.eval (st0 inTag) (st1 inTag) rcBase 0 carryVals) := by
    intro gl; induction gl with
    | nil => intro vl sl hl hM _; cases sl <;> cases vl <;> first | rfl | (simp only [gEnvMatches, envRel] at hM; done) | simp at hl
    | cons g gs ih =>
      intro vl sl hl hM hAll; cases sl with | nil => simp at hl | cons sp sps =>
      cases vl with | nil => simp only [gEnvMatches, envRel] at hM | cons v vs =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
      rw [List.map_cons, ih (by simp at hl; omega) hM.2 hAll.2]; congr 1
      have hG := hAll.1; have hMv := hM.1
      cases sp with
      | rcPtr | rcOff => have hEq := gValBeq_eq_true hG; subst hEq; exact hMv
      | carry i =>
        simp only [gValMatchesKArg, Bool.and_eq_true, Bool.not_eq_true'] at hG
        have hNd : g ≠ .dead128 := fun h => by subst h; cases hG.1
        have hCi := optGValBeq_eq_true hG.2
        simpa [KArgSpec.eval, carryVals, List.getD_eq_getElem?_getD, List.getElem?_map, hCi] using GVal.matches_eq_eval hNd hMv
      | lane k =>
        dsimp only [gValMatchesKArg] at hG; split at hG
        · rename_i hEq; have hEq' := gValBeq_eq_true hEq; subst hEq'; exact hMv
        · split at hG; swap; · cases hG
          rename_i hIm; rcases hInit hIm with ⟨hRho, hL20, hZ⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hG
          rcases hG with (⟨hk4, hG0⟩ | ⟨rfl, hG20⟩) | ⟨⟨h5, hne⟩, hGZ⟩
          · have hEq := gValBeq_eq_true hG0; subst hEq; dsimp only [GVal.Matches, GVal.eval] at hMv; rw [hMv, hRho k hk4]; rfl
          · have hEq := gValBeq_eq_true hG20; subst hEq; dsimp only [GVal.Matches, GVal.eval] at hMv; rw [hMv, hL20]; rfl
          · have hEq := gValBeq_eq_true hGZ; subst hEq; dsimp only [GVal.Matches, GVal.eval] at hMv
            have hne' : k ≠ 20 := fun h => by subst h; cases hne
            rw [hMv, hZ k h5 hne']; rfl
  refine ⟨hArgsEq hLen hArgs hAllArgs, ⟨hStk.1, fun p hp => ?_⟩⟩
  have hLk := optGValBeq_eq_true (List.all_eq_true.mp hAllSp p hp)
  rcases gStackTrieLookup_sound hStk hLk with ⟨hBnd, v, hMv, _, hSl⟩
  dsimp only [GVal.Matches, GVal.eval] at hMv; rw [hMv] at hSl; exact ⟨hBnd, hSl⟩

private theorem gEnvMatches_kExitArgs {st0 st1 : Nat → KeccakState} {ab0 rcBase : BitVec 64} {c outTag : Nat}
    {m : KeccakLoopMeta} {carries : List GVal}
    (hNoOob : m.exitArgs.all (fun sp => match sp with | .carry i => Nat.blt i carries.length | _ => true) = true) :
    gEnvMatches st0 st1 ab0 rcBase c (gKExitArgs outTag m carries)
      (m.exitArgs.map (KArgSpec.eval (st0 outTag) (st1 outTag) rcBase 24 (carries.map (GVal.eval st0 st1 ab0 rcBase c)))) := by
  have aux : ∀ l : List KArgSpec, l.all (fun sp => match sp with | .carry i => Nat.blt i carries.length | _ => true) = true →
      gEnvMatches st0 st1 ab0 rcBase c (l.map fun sp => match sp with | .carry i => carries.getD i .dead128 | .rcPtr => .rcPtr | .rcOff => .const64 192#64 | .lane k => .lane outTag k)
        (l.map (KArgSpec.eval (st0 outTag) (st1 outTag) rcBase 24 (carries.map (GVal.eval st0 st1 ab0 rcBase c)))) := by
    intro l; induction l with | nil => intro _; trivial | cons sp sps ih =>
      intro hAll; simp only [List.all_cons, Bool.and_eq_true] at hAll; refine ⟨?_, ih hAll.2⟩
      cases sp with
      | carry i =>
        have hi : i < carries.length := Nat.blt_eq.mp hAll.1
        simp only [KArgSpec.eval, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases hq : carries[i]? with | none => exact False.elim (by have := List.getElem?_eq_none_iff.mp hq; omega) | some gv => simpa using GVal.matches_eval st0 st1 ab0 rcBase c gv
      | rcPtr | rcOff | lane _ => rfl
  exact aux m.exitArgs hNoOob

private theorem bufReaches_of_stepKMeta {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} {st0 st1 : Nat → KeccakState} {rcBase : BitVec 64} {c : Nat} {mTail : BufMem}
    {inTag outTag : Nat} {initMode : Bool} {m : KeccakLoopMeta} {gargs outArgs : List GVal} {args : List Val}
    {gt outGt : GStackTrie} {stack : List (BitVec 8)}
    (hOut0 : st0 outTag = keccakF1600 (st0 inTag)) (hOut1 : st1 outTag = keccakF1600 (st1 inTag))
    (hInit : initMode = true → (∀ k < 4, dualLane (st0 0) (st1 0) k = dualLane (st0 inTag) (st1 inTag) k) ∧
      dualLane (st0 0) (st1 0) 20 = dualLane (st0 inTag) (st1 inTag) 20 ∧ (∀ k, 5 ≤ k → k ≠ 20 → 0#128 = dualLane (st0 inTag) (st1 inTag) k))
    (hRcCell : mTail[0]? = some (BufCell.init rcBase .discarded keccakRcAtom.bytes)) (hKChk : checkKeccakRound m = true)
    (hStep : stepKMeta inTag outTag initMode m gargs gt = some (outArgs, outGt))
    (hArgs : gEnvMatches st0 st1 (ab 0) rcBase c gargs args) (hStk : GStackTrieMatches st0 st1 (ab 0) rcBase c gt stack)
    (hCont : ∀ args' stack', gEnvMatches st0 st1 (ab 0) rcBase c outArgs args' → GStackTrieMatches st0 st1 (ab 0) rcBase c outGt stack' →
      (∀ lo n, (m.writtenOffs.all fun w => MlKemV5BufSim.disjointRange lo n w 16) = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop m.exitBlk args' rs (.init (ab 0) .full stack' :: mTail) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop m.hdr args rs (.init (ab 0) .full stack :: mTail) arm64BufRawSem := by
  dsimp only [stepKMeta] at hStep; split at hStep; swap; · cases hStep
  rename_i hCond; simp only [Bool.and_eq_true] at hCond
  have hForce : MlKemV5RejKeccak.forceTrie (gKExitStk outTag m gt) (fun gt' => some (gKExitArgs outTag m (gExtractCarries m gargs), gt')) =
      some (gKExitArgs outTag m (gExtractCarries m gargs), gKExitStk outTag m gt) := by
    cases gKExitStk outTag m gt <;> rfl
  rw [hForce] at hStep; cases hStep
  rcases hCond with ⟨⟨⟨hEnt, hNoOob⟩, hWrMod⟩, hExMod⟩
  have hWrMod' : ∀ w ∈ m.writtenOffs, w % 8 = 0 := fun w hw => by
    have := List.all_eq_true.mp hWrMod w hw; rwa [Nat.beq_eq, nat_land7_eq_mod8] at this
  have hExMod' : ∀ p ∈ m.exitSpills, p.1 % 8 = 0 := fun p hp => by
    have := List.all_eq_true.mp hExMod p hp; rwa [Nat.beq_eq, nat_land7_eq_mod8] at this
  rcases gCheckKEntry_sound hInit hEnt hArgs hStk with ⟨hArgsEq, hSp0⟩; rw [hArgsEq]
  refine keccakLoop_bufReaches m hKChk hRcCell hSp0 fun stack' hExitSp hPres => ?_
  rw [← hOut0, ← hOut1] at hExitSp ⊢
  exact hCont _ stack' (gEnvMatches_kExitArgs hNoOob) (gStackTrieMatches_after_keccak hStk hWrMod' hExMod' hExitSp hPres) hPres

/-- Prologue stack slots represented as `GVal` entries. -/
private def kgProlGStk : List (Nat × MemW × GVal) :=
  [(64, .w128, .c2950), (80, .w128, .c2940), (96, .w128, .c2930), (112, .w128, .c2920),
   (136, .w64, .spPtr 23515), (144, .w64, .spPtr 21083), (152, .w64, .spPtr 21336),
   (192, .w128, .c2910),
   (208, .w128, .lane 0 3), (224, .w128, .lane 0 2), (240, .w128, .lane 0 1), (256, .w128, .lane 0 0)]

private def b4GArgs : List GVal :=
  [.col, .spPtr 2384, .rcPtr, .spPtr 21072, .spPtr 25040, .spPtr 23504, .spPtr 23768,
   .spPtr 25504, .const64 544#64, .spPtr 23515, .const64 256#64]

private def kgInitSt0 (rho : List (BitVec 8)) (c : Nat) : Nat → KeccakState
  | 0 => shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 0#8])
  | 1 => shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 2#8])
  | 2 => keccakF1600 (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 0#8]))
  | 3 => keccakF1600 (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 2#8]))
  | 4 => keccakF1600 (keccakF1600 (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 0#8])))
  | 5 => keccakF1600 (keccakF1600 (keccakF1600 (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 0#8]))))
  | 6 => keccakF1600 (keccakF1600 (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 2#8])))
  | _ => keccakF1600 (keccakF1600 (keccakF1600 (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 2#8]))))

private def kgInitSt1 (rho : List (BitVec 8)) (c : Nat) : Nat → KeccakState
  | 0 => shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 1#8])
  | 1 => shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 3#8])
  | 2 => keccakF1600 (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 1#8]))
  | 3 => keccakF1600 (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 3#8]))
  | 4 => keccakF1600 (keccakF1600 (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 1#8])))
  | 5 => keccakF1600 (keccakF1600 (keccakF1600 (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 1#8]))))
  | 6 => keccakF1600 (keccakF1600 (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 3#8])))
  | _ => keccakF1600 (keccakF1600 (keccakF1600 (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, 3#8]))))

private def kgRefillSt0 (s01_0 s23_0 : KeccakState) : Nat → KeccakState
  | 0 => s01_0 | 1 => s23_0 | 2 => keccakF1600 s01_0 | _ => keccakF1600 s23_0

private def kgRefillSt1 (s01_1 s23_1 : KeccakState) : Nat → KeccakState
  | 0 => s01_1 | 1 => s23_1 | 2 => keccakF1600 s01_1 | _ => keccakF1600 s23_1

private def checkSqueezeBlockInGStk (base tag : Nat) (is1 : Bool) (gt : GStackTrie) : Bool :=
  ((List.range 10).all fun k =>
    optGValBeq (gStackTrieLookup (base + 16 * k) .w128 gt)
      (some (if is1 then .zip2 tag (2 * k) (2 * k + 1) else .zip1 tag (2 * k) (2 * k + 1)))) &&
  optGValBeq (gStackTrieLookup (base + 160) .w64 gt) (some (if is1 then .lane1_64 tag 20 else .lane0_64 tag 20))

private theorem squeezeBlock_of_gStackTrieMatches {st0 st1 : Nat → KeccakState}
    {ab0 rcBase : BitVec 64} {c base tag : Nat} {is1 : Bool}
    {gt : GStackTrie} {stack : List (BitVec 8)}
    (hChk : checkSqueezeBlockInGStk base tag is1 gt = true)
    (hStk : GStackTrieMatches st0 st1 ab0 rcBase c gt stack) :
    (stack.drop base).take 168 = CryptoGames.SHA3.keccakExtractRate 21 (if is1 then st1 tag else st0 tag) := by
  simp only [checkSqueezeBlockInGStk, Bool.and_eq_true] at hChk
  refine keccakExtractRate_21_eq_of_slices (if is1 then st1 tag else st0 tag) (fun k hk => ?_) ?_
  · have hk' := optGValBeq_eq_true (List.all_eq_true.mp hChk.1 k (List.mem_range.mpr hk))
    rcases gStackTrieLookup_sound hStk hk' with ⟨_, v, hMv, _, hSl⟩
    cases is1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hMv ⊢ <;> dsimp only [GVal.Matches, GVal.eval] at hMv
    · rw [hSl, hMv, encodeLE_w128_zip1_dualLane]
    · rw [hSl, hMv, encodeLE_w128_zip2_dualLane]
  · have h2 := optGValBeq_eq_true hChk.2
    rcases gStackTrieLookup_sound hStk h2 with ⟨_, v, hMv, _, hSl⟩
    cases is1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hMv ⊢ <;> dsimp only [GVal.Matches, GVal.eval] at hMv
    · rw [hSl, hMv, encodeLE_w64_trunc_dualLane]
    · rw [hSl, hMv, encodeLE_w64_lane1_dualLane]

/-- Canonical `b43` (Rej1 entry) argument list. -/
private def b43GArgs : List GVal :=
  [.colPlus1, .const64 0#64, .spPtr 2384, .rcPtr, .spPtr 25040, .spPtr 23504, .spPtr 23768,
   .spPtr 25504, .lane 5 22, .spPtr 21083, .const64 544#64, .spPtr 23515, .const64 256#64,
   .lane 5 0, .col, .lane 5 1, .lane 5 2, .lane 5 17, .lane 5 16, .lane 7 20, .lane 5 12,
   .lane 5 18, .lane 7 6, .lane 7 12, .lane 7 19, .lane 5 20, .lane 7 13]

/-- Canonical `b88` (Refill header) argument list (with tag 0 = `s_cur_01`, tag 1 = `s_cur_23`). -/
private def b88GArgs : List GVal :=
  [.colPlus1, .spPtr 2384, .rcPtr, .spPtr 25040, .spPtr 23504, .spPtr 23768, .spPtr 25504,
   .lane 0 22, .const64 544#64, .spPtr 23515, .const64 256#64, .lane 0 0, .col, .lane 0 9,
   .lane 0 1, .lane 0 8, .lane 1 14, .lane 0 24, .lane 0 13, .lane 0 2, .lane 0 17, .lane 0 16,
   .lane 1 20, .lane 0 7, .lane 1 22, .lane 0 11, .lane 0 12, .lane 0 18, .lane 0 21, .lane 1 6,
   .lane 1 21, .lane 1 12, .lane 0 4, .lane 0 10, .lane 0 23, .lane 1 19, .lane 0 20, .lane 1 13]

/-- Canonical `b102` (Rej2 entry) argument list (with tag 2 = `s_next_01`, tag 3 = `s_next_23`). -/
private def b102GArgs : List GVal :=
  [.colPlus1, .spPtr 23515, .spPtr 2384, .rcPtr, .spPtr 25040, .spPtr 23504, .spPtr 23768,
   .spPtr 25504, .const64 544#64, .spPtr 23515, .const64 256#64, .lane 3 15, .col, .lane 3 14,
   .lane 3 23, .lane 3 18, .lane 3 20, .lane 3 19, .lane 3 21, .lane 3 16, .lane 3 11, .lane 3 6,
   .lane 3 24, .lane 3 12, .lane 3 8, .lane 3 0, .lane 3 13, .const64 0#64]

/-- The 40 stack spill offsets holding `s_cur_01` (tag 0) / `s_cur_23` (tag 1) preserved across every refill iteration. -/
private def refillCoreSpills (t01 t23 : Nat) : List (Nat × MemW × GVal) :=
  [(1056, .w128, .lane t01 20), (1072, .w128, .lane t01 0), (1088, .w128, .lane t01 16),
   (1104, .w128, .lane t23 0), (1120, .w128, .lane t01 10), (1136, .w128, .lane t01 11),
   (1152, .w128, .lane t01 8), (1184, .w128, .lane t01 21), (1664, .w128, .lane t23 22),
   (1680, .w128, .lane t01 5), (1696, .w128, .lane t23 17), (1728, .w128, .lane t23 18),
   (1744, .w128, .lane t01 17), (1760, .w128, .lane t01 6), (1776, .w128, .lane t01 12),
   (1792, .w128, .lane t01 18), (1808, .w128, .lane t01 14), (1856, .w128, .lane t23 15),
   (1872, .w128, .lane t23 16), (1888, .w128, .lane t23 7), (1904, .w128, .lane t23 8),
   (1936, .w128, .lane t23 11), (1952, .w128, .lane t23 23), (1984, .w128, .lane t01 23),
   (2016, .w128, .lane t23 2), (2032, .w128, .lane t01 15), (2064, .w128, .lane t23 10),
   (2080, .w128, .lane t23 1), (2096, .w128, .lane t01 19), (2112, .w128, .lane t01 7),
   (2128, .w128, .lane t01 13), (2144, .w128, .lane t01 22), (2160, .w128, .lane t23 3),
   (2176, .w128, .lane t23 5), (2256, .w128, .lane t01 9), (2272, .w128, .lane t23 24),
   (2288, .w128, .lane t01 3), (2304, .w128, .lane t01 24), (2320, .w128, .lane t23 9),
   (2336, .w128, .lane t23 4)]

private def refillB102Spills (t01 t23 : Nat) : List (Nat × MemW × GVal) :=
  (refillCoreSpills t01 t23).filter fun p => !(p.1 ∈ [1104, 1728, 1856, 1872, 1904, 1936, 1952, 2272])

private def clamp1ExtraSpills (t01 t23 : Nat) : List (Nat × MemW × GVal) :=
  [(1040, .w128, .lane t23 20), (1168, .w128, .lane t23 21), (1712, .w128, .lane t23 12),
   (2048, .w128, .lane t01 1), (2192, .w128, .lane t23 13), (2208, .w128, .lane t23 19),
   (2224, .w128, .lane t23 6), (2240, .w128, .lane t23 14), (2352, .w128, .lane t01 2),
   (2368, .w128, .lane t01 4)]

private def gStkHasAll (req gstk : List (Nat × MemW × GVal)) : Bool :=
  req.all fun (off, w, gv) => gStackLookup off w gstk == some gv

private theorem gStackMatches_subset {st0 st1 ab0 rcBase c}
    {req gstk : List (Nat × MemW × GVal)} {stack : List (BitVec 8)}
    (hHas : gStkHasAll req gstk = true) (hStk : GStackMatches st0 st1 ab0 rcBase c gstk stack) :
    GStackMatches st0 st1 ab0 rcBase c req stack := by
  refine ⟨hStk.1, fun p hp => ?_⟩
  have hLk := List.all_eq_true.mp hHas p hp; simp only [beq_iff_eq] at hLk
  exact hStk.2 p (gStackLookup_mem hLk)

private def allowInit (off len : Nat) : Bool :=
  MlKemV5BufSim.disjointRange off len 64 96 &&
  MlKemV5BufSim.disjointRange off len 192 80 &&
  MlKemV5BufSim.disjointRange off len 2384 2176

private def allowRefill (off len : Nat) : Bool :=
  allowInit off len && MlKemV5BufSim.disjointRange off len 25040 32

private def optGuard {α : Type} (b : Bool) (k : Unit → Option α) : Option α := if b then k () else none

private theorem optGuard_eq_some {α : Type} {b : Bool} {k : Unit → Option α} {v : α}
    (h : optGuard b k = some v) : b = true ∧ k () = some v := by
  cases b with | true => exact ⟨rfl, h⟩ | false => cases h

private def brTermOf (blk : V4Block) : Option (BlockId × List VarId) :=
  match blk.term with | .br nb args => some (nb, args) | _ => none

private theorem brTermOf_eq_some {blk : V4Block} {nb : BlockId} {args : List VarId}
    (h : brTermOf blk = some (nb, args)) : blk.term = .br nb args := by
  unfold brTermOf at h; cases hT : blk.term <;> rw [hT] at h <;> cases h; rfl

private def stepGlueMemsetBlock (blkTree : ProofLib.Arm64.V4.IdxTree V4Block)
    (allow : Nat → Nat → Bool) (initMode : Bool)
    (bid splitIdx : Nat) (vDst vCh vLen : VarId) (dstOff len : Nat) (expectNext : BlockId)
    (inArgs : List GVal) (inStk : GStackTrie) :
    Option (List GVal × GStackTrie) :=
  match blkTree.get? bid with
  | none => none
  | some blk =>
      match stepGlueOps allow initMode (blk.ops.take splitIdx) (MlKemV5SymEngine.FastEnv.ofArgs inArgs) inStk with
      | none => none
      | some (ea, sa) =>
          optGuard (optGValBeq (ea.get? vDst) (some (.spPtr dstOff)) &&
            optGValBeq (ea.get? vCh) (some (.const64 0#64)) &&
            optGValBeq (ea.get? vLen) (some (.const64 (BitVec.ofNat 64 len)))) fun _ =>
          MlKemV5RejKeccak.forceTrie (sa.filterKey fun k => MlKemV5BufSim.disjointRange (8 * k) 16 dstOff len) fun sm =>
          match stepGlueOps allow initMode (blk.ops.drop (splitIdx + 1)) (ea.push (.spPtr dstOff)) sm with
          | none => none
          | some (eb, sb) =>
              match brTermOf blk with
              | none => none
              | some (nb, aNext) =>
                  optGuard (Nat.beq nb expectNext) fun _ =>
                  match fastEnvMapArgs eb aNext with
                  | none => none
                  | some gNext => some (gNext, sb)

private def initPhaseStep1 (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) :
    Option (List GVal × GStackTrie) :=
  stepGlueMemsetBlock blkTree allowInit true 4 14 8 4 2 2384 2176 5 b4GArgs (gStackTrieOfList kgProlGStk) >>= fun (g5, s4) =>
  stepKMeta 0 2 true k0Meta g5 s4 >>= fun (g9, s9) =>
  stepGlueChainTo blkTree allowInit true [9] 10 g9 s9 >>= fun (g10, s10) => stepKMeta 1 3 true k1Meta g10 s10

private def initPhaseStep2 (blkTree : ProofLib.Arm64.V4.IdxTree V4Block)
    (g14 : List GVal) (s14 : GStackTrie) : Option (List GVal × GStackTrie) :=
  stepGlueMemsetBlock blkTree allowInit true 14 56 33 29 27 22376 712 15 g14 s14 >>= fun (g15, s15) =>
  stepKMeta 2 4 false k2Meta g15 s15 >>= fun (g19, s19) =>
  stepGlueChainTo blkTree allowInit true [19] 20 g19 s19 >>= fun (g20, s20) =>
  stepKMeta 4 5 false k3Meta g20 s20 >>= fun (g24, s24) =>
  stepGlueChainTo blkTree allowInit true [24] 25 g24 s24 >>= fun (g25, s25) =>
  stepKMeta 3 6 false k4Meta g25 s25 >>= fun (g29, s29) =>
  stepGlueChainTo blkTree allowInit true [29] 30 g29 s29 >>= fun (g30, s30) =>
  stepKMeta 6 7 false k5Meta g30 s30 >>= fun (g34, s34) =>
  stepGlueChainTo blkTree allowInit true [34, 35, 36, 37, 38, 39, 40, 41] 43 g34 s34

private def checkInitialPhaseOpt : Option Unit :=
  let blkTree := MlKemV5SymEngine.idxTreeOfList mlkemV5KyberKg_l1.blocks
  initPhaseStep1 blkTree >>= fun (g14, s14) =>
  initPhaseStep2 blkTree g14 s14 >>= fun (g43, s43) =>
  optGuard (gValListBeq g43 b43GArgs &&
    gStackTrieHasAll (refillCoreSpills 5 7) s43 && gStackTrieHasAll (clamp1ExtraSpills 5 7) s43 &&
    optGValBeq (gStackTrieLookup 25040 .w128 s43) (some (.const128 0#128)) &&
    optGValBeq (gStackTrieLookup 25056 .w128 s43) (some (.const128 0#128)) &&
    checkSqueezeBlockInGStk 21072 2 false s43 && checkSqueezeBlockInGStk 21240 4 false s43 &&
    checkSqueezeBlockInGStk 21408 5 false s43 && checkSqueezeBlockInGStk 21576 2 true s43 &&
    checkSqueezeBlockInGStk 21744 4 true s43 && checkSqueezeBlockInGStk 21912 5 true s43 &&
    checkSqueezeBlockInGStk 22080 3 false s43 && checkSqueezeBlockInGStk 22248 6 false s43 &&
    checkSqueezeBlockInGStk 22416 7 false s43 && checkSqueezeBlockInGStk 22584 3 true s43 &&
    checkSqueezeBlockInGStk 22752 6 true s43 && checkSqueezeBlockInGStk 22920 7 true s43) fun _ => some ()

set_option maxRecDepth 32768 in
private theorem checkInitialPhaseOpt_ok : checkInitialPhaseOpt = some () := rfl

private def checkRefillOpt : Option Unit :=
  let blkTree := MlKemV5SymEngine.idxTreeOfList mlkemV5KyberKg_l1.blocks
  stepGlueChainTo blkTree allowRefill false [88] 89 b88GArgs (gStackTrieOfList (refillCoreSpills 0 1)) >>= fun (g89, s89) =>
  stepKMeta 0 2 false k6Meta g89 s89 >>= fun (g93, s93) =>
  stepGlueChainTo blkTree allowRefill false [93, 94] 95 g93 s93 >>= fun (g95, s95) =>
  stepKMeta 1 3 false k7Meta g95 s95 >>= fun (g99, s99) =>
  stepGlueChainTo blkTree allowRefill false [99, 100] 102 g99 s99 >>= fun (g102, s102) =>
  optGuard (gValListBeq g102 b102GArgs &&
    gStackTrieHasAll (refillB102Spills 2 3) s102 &&
    optGValBeq (gStackTrieLookup 2048 .w128 s102) (some (.lane 2 1)) &&
    optGValBeq (gStackTrieLookup 2352 .w128 s102) (some (.lane 2 2)) &&
    optGValBeq (gStackTrieLookup 2368 .w128 s102) (some (.lane 2 4)) &&
    checkSqueezeBlockInGStk 23504 2 false s102 && checkSqueezeBlockInGStk 23672 2 true s102 &&
    checkSqueezeBlockInGStk 23840 3 false s102 && checkSqueezeBlockInGStk 24008 3 true s102) fun _ => some ()

set_option maxRecDepth 32768 in
private theorem checkRefillOpt_ok : checkRefillOpt = some () := rfl

private theorem glueInitSide_kgInit {rho : List (BitVec 8)} (hRho : rho.length = 32) {c : Nat} (hc : c < 4) :
    GlueInitSide (kgInitSt0 rho c) (kgInitSt1 rho c) c :=
  ⟨hc, bvInsertBits_bslC0_bslC1_eq_dualLane4 hRho hc, bvInsertBits_bitC2_bslC3_eq_dualLane4 hRho hc,
    dualLane_shake128AbsorbRaw_lane20 hRho c 0 1⟩

private theorem gInitSide_k0 {rho : List (BitVec 8)} (hRho : rho.length = 32) (c : Nat) :
    (∀ k < 4, dualLane (kgInitSt0 rho c 0) (kgInitSt1 rho c 0) k = dualLane (kgInitSt0 rho c 0) (kgInitSt1 rho c 0) k) ∧
    dualLane (kgInitSt0 rho c 0) (kgInitSt1 rho c 0) 20 = dualLane (kgInitSt0 rho c 0) (kgInitSt1 rho c 0) 20 ∧
    (∀ k, 5 ≤ k → k ≠ 20 → 0#128 = dualLane (kgInitSt0 rho c 0) (kgInitSt1 rho c 0) k) :=
  ⟨fun _ _ => rfl, rfl, fun k h5 hne => dualLane_shake128AbsorbRaw_zero_lane hRho c 0 1 k h5 hne⟩

private theorem gInitSide_k1 {rho : List (BitVec 8)} (hRho : rho.length = 32) (c : Nat) :
    (∀ k < 4, dualLane (kgInitSt0 rho c 0) (kgInitSt1 rho c 0) k = dualLane (kgInitSt0 rho c 1) (kgInitSt1 rho c 1) k) ∧
    dualLane (kgInitSt0 rho c 0) (kgInitSt1 rho c 0) 20 = dualLane (kgInitSt0 rho c 1) (kgInitSt1 rho c 1) 20 ∧
    (∀ k, 5 ≤ k → k ≠ 20 → 0#128 = dualLane (kgInitSt0 rho c 1) (kgInitSt1 rho c 1) k) :=
  ⟨fun k hk => by simp only [kgInitSt0, kgInitSt1]; rw [dualLane_shake128AbsorbRaw_rho hRho c 0 1 hk, dualLane_shake128AbsorbRaw_rho hRho c 2 3 hk],
   by simp only [kgInitSt0, kgInitSt1]; rw [← dualLane_shake128AbsorbRaw_lane20 hRho c 0 1, ← dualLane_shake128AbsorbRaw_lane20 hRho c 2 3],
   fun k h5 hne => dualLane_shake128AbsorbRaw_zero_lane hRho c 2 3 k h5 hne⟩

private theorem encodeLE_w128_zero : Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 0#8 := by decide

private theorem wpBlockStep_of_evalPromoted_kyberKg
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {post tailPost : List Val → SepProp} {jump : BlockId → List Val → SepProp}
    {bid : BlockId} {blk : V4Block} {args : List Val} {P : SepProp}
    (hBlk : mlkemV5KyberKg_l1.blocks[bid]? = some blk)
    (hRun : P ⊢ wpFuncM arm64V4Arch envCtx cfg onExit
      (fun env' => wpTerm arm64V4Arch .erased envCtx bid jump post tailPost blk.term env')
      tailPost
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (blk.ops.map .orig) args.reverse [] (fun env' _ => .ret env'))) :
    P ⊢ wpBlockStep arm64V4Arch .erased envCtx cfg mlkemV5KyberKg_l1 ab post tailPost onExit jump bid args := by
  refine wpBlockStep_enter_arm64 hBlk ?_
  have hSound := ProofLib.Core.V5.evalPromotedOps_sound
    (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (ProofLib.Arm64.V5.arm64WpSyscall_frame_l .erased cfg onExit)
    mlkemV5KyberKg_l1.allocas (keptAllocaPlan 25440) (by decide)
    (fun env' => wpTerm arm64V4Arch .erased envCtx bid jump post tailPost blk.term env') tailPost
    (fun env' => wpTerm arm64V4Arch .erased envCtx bid jump post tailPost blk.term env')
    (fun env' _ => .ret env') blk.ops [] args.reverse []
    (ProofLib.Core.V5.absEnvMatches_nil ab args.reverse)
    (by simp [ProofLib.Core.V5.RegEnvWf, keptAllocaPlan])
    (fun env' regs' _ _ => by
      rw [planFieldsRes_kept25440 ab regs']; simp only [wpFuncM]
      change (emp ∗ _) ⊢ _; rw [AtomSep.emp_sepConj]; exact AtomSep.Entails.refl _)
  rw [planFieldsRes_kept25440 ab []] at hSound
  dsimp only [keptAllocaPlan] at hSound
  rw [promoteOps_nil_fields blk.ops []] at hSound
  change (emp ∗ _) ⊢ _ at hSound; rw [AtomSep.emp_sepConj] at hSound
  exact AtomSep.Entails.trans hRun hSound

private theorem slice_concat_two {bs : List (BitVec 8)} {off n1 n2 : Nat} {a b : List (BitVec 8)}
    (h1 : (bs.drop off).take n1 = a) (h2 : (bs.drop (off + n1)).take n2 = b) :
    (bs.drop off).take (n1 + n2) = a ++ b := by
  rw [← h1, ← h2, ← List.drop_drop, List.take_add]

private theorem shake128FirstBlocks_3_of_raw {seed34 : List (BitVec 8)} (hLen : seed34.length = 34) :
    CryptoGames.SHA3.keccakExtractRate 21 (keccakF1600 (shake128AbsorbRaw seed34)) ++
    CryptoGames.SHA3.keccakExtractRate 21 (keccakF1600 (keccakF1600 (shake128AbsorbRaw seed34))) ++
    CryptoGames.SHA3.keccakExtractRate 21 (keccakF1600 (keccakF1600 (keccakF1600 (shake128AbsorbRaw seed34)))) =
    CryptoGames.MLKEM.shake128FirstBlocks seed34 3 := by
  rw [keccakF1600_shake128AbsorbRaw hLen,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.shake128FirstBlocks_three]
  simp only [CryptoGames.SHA3.shake128BlockAt, CryptoGames.SHA3.keccakPermuteN]

private theorem kgProlGStk_matches {rho : List (BitVec 8)} {c : Nat}
    {ab0 rcBase : BitVec 64} {stack : List (BitVec 8)}
    (hRho : rho.length = 32) (hProl : KgPrologueStack ab0 rho stack) :
    GStackMatches (kgInitSt0 rho c) (kgInitSt1 rho c) ab0 rcBase c kgProlGStk stack := by
  refine ⟨hProl.len, fun p hp => ?_⟩
  simp only [kgProlGStk, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hLane : ∀ k < 4,
      Val.encodeLE .w128 (.v128 (dualLane (kgInitSt0 rho c 0) (kgInitSt1 rho c 0) k)) =
      Val.encodeLE .w128 (.v128 (Ntt768SimdBase.dup2x64 (AsmCore.word64OfBytesLE rho (8 * k)))) :=
    fun k hk => by rw [kgInitSt0, kgInitSt1, dualLane_shake128AbsorbRaw_rho hRho c 0 1 hk]
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, _, rfl, rfl, hProl.c2950⟩
  · exact ⟨by decide, _, rfl, rfl, hProl.c2940⟩
  · exact ⟨by decide, _, rfl, rfl, hProl.c2930⟩
  · exact ⟨by decide, _, rfl, rfl, hProl.c2920⟩
  · exact ⟨by decide, _, rfl, rfl, hProl.ptr136⟩
  · exact ⟨by decide, _, rfl, rfl, hProl.ptr144⟩
  · exact ⟨by decide, _, rfl, rfl, hProl.ptr152⟩
  · exact ⟨by decide, _, rfl, rfl, hProl.c2910⟩
  · exact ⟨by decide, _, rfl, rfl, by dsimp only [MemW.bytes, GVal.eval]; rw [hLane 3 (by omega)]; exact hProl.rho3⟩
  · exact ⟨by decide, _, rfl, rfl, by dsimp only [MemW.bytes, GVal.eval]; rw [hLane 2 (by omega)]; exact hProl.rho2⟩
  · exact ⟨by decide, _, rfl, rfl, by dsimp only [MemW.bytes, GVal.eval]; rw [hLane 1 (by omega)]; exact hProl.rho1⟩
  · exact ⟨by decide, _, rfl, rfl, by dsimp only [MemW.bytes, GVal.eval]; rw [hLane 0 (by omega)]; exact hProl.rho0⟩

private theorem memFmt_stack_rc (ab0 rcBase : BitVec 64) (bs : List (BitVec 8)) :
    (ptsTo ab0 .full bs ∗ ptsTo rcBase .discarded keccakRcAtom.bytes) =
    (interpBufMem arm64V4Arch.logic [.init ab0 .full bs, .init rcBase .discarded keccakRcAtom.bytes] ∗ emp) := by
  simp only [interpBufMem, ProofLib.Core.V5.interpBufCell]
  change (ptsTo ab0 .full bs ∗ ptsTo rcBase .discarded keccakRcAtom.bytes) =
    ((ptsTo ab0 .full bs ∗ (ptsTo rcBase .discarded keccakRcAtom.bytes ∗ emp)) ∗ emp)
  rw [AtomSep.sepConj_emp, AtomSep.sepConj_emp]

private theorem glueBlockWithMemset_wpBlockPartial {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {st0 st1 : Nat → KeccakState} {c : Nat} {allow : Nat → Nat → Bool} {initMode : Bool}
    (hSide : initMode = true → GlueInitSide st0 st1 c) (hab : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    {bid splitIdx : Nat} {vDst vCh vLen : VarId} {dstOff len : Nat} {nextBlk : BlockId}
    {inArgs outArgs : List GVal} {args : List Val} {inStk outStk : GStackTrie} {stack : List (BitVec 8)}
    (hOpsSplit : ∀ blk, mlkemV5KyberKg_l1.blocks[bid]? = some blk →
      blk.ops = blk.ops.take splitIdx ++ [.call 0 1 [vDst, vCh, vLen]] ++ blk.ops.drop (splitIdx + 1))
    (hBnd : dstOff + len ≤ 25440) (hPos : 0 < len)
    (hStep : stepGlueMemsetBlock (MlKemV5SymEngine.idxTreeOfList mlkemV5KyberKg_l1.blocks) allow initMode bid splitIdx vDst vCh vLen dstOff len nextBlk inArgs inStk = some (outArgs, outStk))
    (hArgs : gEnvMatches st0 st1 (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c inArgs args)
    (hStk : GStackTrieMatches st0 st1 (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c inStk stack)
    (hCont : ∀ args' stack', gEnvMatches st0 st1 (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c outArgs args' →
      GStackTrieMatches st0 st1 (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c outStk stack' →
      (∀ lo n, (∀ off l, allow off l = true → MlKemV5BufSim.disjointRange lo n off l = true) → MlKemV5BufSim.disjointRange lo n dstOff len = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      ((∀ off l, allow off l = true → MlKemV5BufSim.disjointRange dstOff len off l = true) → (stack'.drop dstOff).take len = List.replicate len 0#8) →
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack', .init ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes] ∗ emp) ⊢
        wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) nextBlk args') :
    (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack, .init ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes] ∗ emp) ⊢
      wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) bid args := by
  let rcBase := (kyberKgDivEnvCtx pl).symAddr 4
  dsimp only [stepGlueMemsetBlock] at hStep
  rw [MlKemV5SymEngine.get?_idxTreeOfList] at hStep
  cases hBlk : mlkemV5KyberKg_l1.blocks[bid]? with
  | none => rw [hBlk] at hStep; cases hStep
  | some blk =>
    rw [hBlk] at hStep; dsimp only at hStep
    cases hA : stepGlueOps allow initMode (blk.ops.take splitIdx) (MlKemV5SymEngine.FastEnv.ofArgs inArgs) inStk with
    | none => rw [hA] at hStep; cases hStep
    | some pA =>
      rcases pA with ⟨ea, sa⟩; rw [hA] at hStep; dsimp only at hStep
      rcases optGuard_eq_some hStep with ⟨hCallArgs, h2⟩
      simp only [Bool.and_eq_true] at hCallArgs
      have hDst := optGValBeq_eq_true hCallArgs.1.1
      have hCh := optGValBeq_eq_true hCallArgs.1.2
      have hLen := optGValBeq_eq_true hCallArgs.2
      set sm := sa.filterKey fun k => MlKemV5BufSim.disjointRange (8 * k) 16 dstOff len
      have hForceSm : ∀ {β : Type} (k : GStackTrie → β), MlKemV5RejKeccak.forceTrie sm k = k sm := fun k => by cases sm <;> rfl
      rw [hForceSm] at h2
      cases hB : stepGlueOps allow initMode (blk.ops.drop (splitIdx + 1)) (ea.push (.spPtr dstOff)) sm with
      | none => rw [hB] at h2; cases h2
      | some pB =>
        rcases pB with ⟨eb, sb⟩; rw [hB] at h2; dsimp only at h2
        cases hTOpt : brTermOf blk with
        | none => rw [hTOpt] at h2; cases h2
        | some pT =>
          rcases pT with ⟨nb, aNext⟩; rw [hTOpt] at h2; dsimp only at h2
          have hT := brTermOf_eq_some hTOpt
          rcases optGuard_eq_some h2 with ⟨hNb, h5⟩; rw [Nat.beq_eq] at hNb; subst hNb
          cases hMap : fastEnvMapArgs eb aNext with
          | none => rw [hMap] at h5; cases h5
          | some gNext =>
            rw [hMap] at h5; cases h5
            refine AtomSep.Entails.trans ?_ (ProofLib.V4.wpBlockPartial_fold arm64V4Arch _ _ _ _ _ _ _ _ _ _)
            refine wpBlockStep_of_evalPromoted_kyberKg (blk := blk) hBlk ?_
            rw [hOpsSplit blk hBlk, List.map_append, List.map_append, List.append_assoc]
            refine wpFuncM_of_stepGlueOps_kyberKg hSide hA (gFastEnvMatches_ofArgs hArgs) hStk fun envA stackA hEA hSA hPA => ?_
            simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
            refine ProofLib.Core.V5.funcm_step_call_val (A := arm64V4Arch) (env := envA) (argVars := [vDst, vCh, vLen])
              (vs := [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff), .int .w64 0#64, .int .w64 (BitVec.ofNat 64 len)])
              (by have h0 : envGet envA vDst = .int .w64 (ab 0 + BitVec.ofNat 64 dstOff) := gFastEnvMatches_get? hEA hDst
                  have h1 : envGet envA vCh = .int .w64 0#64 := gFastEnvMatches_get? hEA hCh
                  have h2' : envGet envA vLen = .int .w64 (BitVec.ofNat 64 len) := gFastEnvMatches_get? hEA hLen
                  simp only [envGetList, List.map, h0, h1, h2']) ?_
            rw [← memFmt_stack_rc (ab 0) rcBase stackA]
            refine wpFuncM_call_memset_stack (pl := pl) (off := dstOff) (len := len) (ch := 0#64) hab hSA.1 hBnd hPos ?_
            rw [show BitVec.truncate 8 0#64 = 0#8 from rfl]
            set stackM := ProofLib.Core.V5.updateBytes stackA dstOff (List.replicate len 0#8)
            have hMLen : stackM.length = 25440 := by rw [updateBytes_length (by rw [hSA.1, List.length_replicate]; exact hBnd), hSA.1]
            have hMPres : ∀ lo n, MlKemV5BufSim.disjointRange lo n dstOff len = true → (stackM.drop lo).take n = (stackA.drop lo).take n :=
              fun lo n hD => updateBytes_slice_disjoint' stackA dstOff lo n (List.replicate len 0#8) (by rw [hSA.1, List.length_replicate]; exact hBnd) (by rw [List.length_replicate]; exact hD)
            rw [memFmt_stack_rc (ab 0) rcBase stackM]; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
            rw [show (blk.ops.drop (splitIdx + 1)).map PromotedOp.orig = (blk.ops.drop (splitIdx + 1)).map PromotedOp.orig ++ [] from (List.append_nil _).symm]
            refine wpFuncM_of_stepGlueOps_kyberKg hSide hB (gFastEnvMatches_push hEA (show GVal.Matches st0 st1 (ab 0) rcBase c (.spPtr dstOff) (.int .w64 (ab 0 + BitVec.ofNat 64 dstOff)) from rfl))
              (gStackTrieMatches_filterKey_disjoint hSA hMLen hMPres) fun envB stackB hEB hSB hPB => ?_
            simp only [evalPromotedOps, wpFuncM, hT, wpTerm]
            exact hCont _ stackB (gFastEnvMatches_mapArgs hEB hMap) hSB (fun lo n hAll hD => by rw [hPB lo n hAll, hMPres lo n hD, hPA lo n hAll])
              (fun hAll => by rw [hPB dstOff len hAll]; simpa [List.length_replicate] using updateBytes_slice_eq' stackA dstOff (List.replicate len 0#8) (by rw [hSA.1, List.length_replicate]; exact hBnd))

private def InitPresRange (lo n : Nat) : Prop :=
  (lo = 64 ∧ n = 96) ∨ (lo = 192 ∧ n = 80) ∨ (lo = 2384 ∧ n = 2176)

private theorem allowInit_disj {lo n : Nat} (h : InitPresRange lo n) :
    ∀ off len, allowInit off len = true → MlKemV5BufSim.disjointRange lo n off len = true := by
  intro off len hAl; simp only [allowInit, Bool.and_eq_true] at hAl
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact disjointRange_symm hAl.1.1; exact disjointRange_symm hAl.1.2; exact disjointRange_symm hAl.2]

private theorem initialPhase_b4_b43_wpBlockPartial
    {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {rho : List (BitVec 8)} {c : Nat} {stack : List (BitVec 8)}
    (hab : (ab 0).toNat + 25440 ≤ 2 ^ 64) (hRho : rho.length = 32) (hc : c < 4) (hProl : KgPrologueStack (ab 0) rho stack)
    (hCont : ∀ stack' : List (BitVec 8), KgPrologueStack (ab 0) rho stack' →
      GStackMatches (kgInitSt0 rho c) (kgInitSt1 rho c) (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c (refillCoreSpills 5 7) stack' →
      GStackMatches (kgInitSt0 rho c) (kgInitSt1 rho c) (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c (clamp1ExtraSpills 5 7) stack' →
      (stack'.drop 2384).take 2176 = List.replicate 2176 0#8 → (stack'.drop 25040).take 32 = List.replicate 32 0#8 →
      (∀ r < 4, (stack'.drop (21072 + 504 * r)).take 504 = CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r]) 3) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
        wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False)
          43 (b43GArgs.map (GVal.eval (kgInitSt0 rho c) (kgInitSt1 rho c) (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c))) :
    (ptsTo (ab 0) .full stack ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
      wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False)
        4 (b4Args (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c) := by
  let rcBase := (kyberKgDivEnvCtx pl).symAddr 4; let st0 := kgInitSt0 rho c; let st1 := kgInitSt1 rho c
  have hSide := glueInitSide_kgInit hRho hc
  have hKDisj : ∀ m ∈ [k0Meta, k1Meta, k2Meta, k3Meta, k4Meta, k5Meta], ∀ lo n, InitPresRange lo n →
      (m.writtenOffs.all fun w => MlKemV5BufSim.disjointRange lo n w 16) = true := by
    intro m hm lo n hC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> (rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  have hChk0 := checkInitialPhaseOpt_ok; unfold checkInitialPhaseOpt at hChk0
  rcases Option.bind_eq_some_iff.mp hChk0 with ⟨⟨g14, s14⟩, hS1, hChk1⟩; rcases Option.bind_eq_some_iff.mp hChk1 with ⟨⟨g43, s43⟩, hS2, hChk2⟩
  rcases optGuard_eq_some hChk2 with ⟨hChk, _⟩; simp only [Bool.and_eq_true] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hG43Eq, hCoreOk⟩, hExtraOk⟩, hZ0b⟩, hZ1b⟩, hSq00⟩, hSq01⟩, hSq02⟩, hSq10⟩, hSq11⟩, hSq12⟩, hSq20⟩, hSq21⟩, hSq22⟩, hSq30⟩, hSq31⟩, hSq32⟩
  have hG43 : g43 = b43GArgs := gValListBeq_eq_true hG43Eq; subst hG43
  have hZ0 := optGValBeq_eq_true hZ0b; have hZ1 := optGValBeq_eq_true hZ1b
  unfold initPhaseStep1 at hS1
  rcases Option.bind_eq_some_iff.mp hS1 with ⟨⟨g5, s4⟩, hB4, hS1a⟩; rcases Option.bind_eq_some_iff.mp hS1a with ⟨⟨g9, s9⟩, hK0, hS1b⟩
  rcases Option.bind_eq_some_iff.mp hS1b with ⟨⟨g10, s10⟩, h9, hK1⟩
  unfold initPhaseStep2 at hS2
  rcases Option.bind_eq_some_iff.mp hS2 with ⟨⟨g15, s15⟩, hB14, hS2a⟩; rcases Option.bind_eq_some_iff.mp hS2a with ⟨⟨g19, s19⟩, hK2, hS2b⟩
  rcases Option.bind_eq_some_iff.mp hS2b with ⟨⟨g20, s20⟩, h19, hS2c⟩; rcases Option.bind_eq_some_iff.mp hS2c with ⟨⟨g24, s24⟩, hK3, hS2d⟩
  rcases Option.bind_eq_some_iff.mp hS2d with ⟨⟨g25, s25⟩, h24, hS2e⟩; rcases Option.bind_eq_some_iff.mp hS2e with ⟨⟨g29, s29⟩, hK4, hS2f⟩
  rcases Option.bind_eq_some_iff.mp hS2f with ⟨⟨g30, s30⟩, h29, hS2g⟩; rcases Option.bind_eq_some_iff.mp hS2g with ⟨⟨g34, s34⟩, hK5, h34⟩
  clear hChk0 hChk1 hChk2 hS1a hS1b hS2a hS2b hS2c hS2d hS2e hS2f hS2g
  rw [show b4Args (ab 0) rcBase c = b4GArgs.map (GVal.eval st0 st1 (ab 0) rcBase c) from rfl, memFmt_stack_rc (ab 0) rcBase stack]
  have hProlTrie : GStackTrieMatches st0 st1 (ab 0) rcBase c (gStackTrieOfList kgProlGStk) stack :=
    gStackTrieMatches_ofList kgProlGStk (by decide) (kgProlGStk_matches hRho hProl)
  refine glueBlockWithMemset_wpBlockPartial (fun _ => hSide) hab
    (fun blk hB => by rw [show mlkemV5KyberKg_l1.blocks[4]? = some (kgBlk 4) from rfl] at hB; cases hB; rfl)
    (by omega) (by omega) hB4
    (envRel_map_of (GVal.matches_eval st0 st1 (ab 0) rcBase c) b4GArgs) hProlTrie fun a5 stack4b hA5 hS4b hP4 h4Z => ?_
  refine wpBlockPartial_of_bufReaches (Stop := fun o m => ∃ a14 st14', o = .jump 14 a14 [] ∧
      m = [.init (ab 0) .full st14', .init rcBase .discarded keccakRcAtom.bytes] ∧
      gEnvMatches st0 st1 (ab 0) rcBase c g14 a14 ∧ GStackTrieMatches st0 st1 (ab 0) rcBase c s14 st14' ∧
      ∀ lo n, InitPresRange lo n → (st14'.drop lo).take n = (stack4b.drop lo).take n) (F := emp) ?_ ?_ (by intro _ _ _ ⟨_, _, hO, _⟩; cases hO)
  · refine bufReaches_of_stepKMeta (st0 := st0) (st1 := st1) (m := k0Meta) (inTag := 0) (outTag := 2) (initMode := true) rfl rfl (fun _ => gInitSide_k0 hRho c) rfl k0_chk hK0 hA5 hS4b fun a9 st9 hA9 hS9 hPk0 => ?_
    refine bufReaches_of_stepGlueChainTo (fun _ => hSide) (bids := [9]) rfl h9 hA9 hS9 fun a10 st10 hA10 hS10 hP9 => ?_
    refine bufReaches_of_stepKMeta (st0 := st0) (st1 := st1) (m := k1Meta) (inTag := 1) (outTag := 3) (initMode := true) rfl rfl (fun _ => gInitSide_k1 hRho c) rfl k1_chk hK1 hA10 hS10 fun a14 st14' hA14 hS14' hPk1 => ?_
    exact ProofLib.Core.V5.BufReaches.done _ _ _ _ ⟨a14, st14', rfl, rfl, hA14, hS14', fun lo n hC => by rw [hPk1 _ _ (hKDisj _ (by simp) _ _ hC), hP9 _ _ (allowInit_disj hC), hPk0 _ _ (hKDisj _ (by simp) _ _ hC)]⟩
  · rintro _ _ _ _ ⟨a14, st14', hO, rfl, hA14, hS14', hP14⟩; cases hO
    refine glueBlockWithMemset_wpBlockPartial (fun _ => hSide) hab
      (fun blk hB => by rw [show mlkemV5KyberKg_l1.blocks[14]? = some (kgBlk 14) from rfl] at hB; cases hB; rfl)
      (by omega) (by omega) hB14 hA14 hS14' fun a15 stack14b hA15 hS14b hP14b _ => ?_
    refine wpBlockPartial_of_bufReaches (Stop := fun o m => ∃ a43 st43, o = .jump 43 a43 [] ∧
        m = [.init (ab 0) .full st43, .init rcBase .discarded keccakRcAtom.bytes] ∧
        gEnvMatches st0 st1 (ab 0) rcBase c b43GArgs a43 ∧ GStackTrieMatches st0 st1 (ab 0) rcBase c s43 st43 ∧
        ∀ lo n, InitPresRange lo n → (st43.drop lo).take n = (stack14b.drop lo).take n) (F := emp) ?_ ?_ (by intro _ _ _ ⟨_, _, hO, _⟩; cases hO)
    · refine bufReaches_of_stepKMeta (st0 := st0) (st1 := st1) (m := k2Meta) (inTag := 2) (outTag := 4) (initMode := false) rfl rfl (fun h => by cases h) rfl k2_chk hK2 hA15 hS14b fun a19 st19 hA19 hS19 hPk2 => ?_
      refine bufReaches_of_stepGlueChainTo (fun _ => hSide) (bids := [19]) rfl h19 hA19 hS19 fun a20 st20 hA20 hS20 hP19 => ?_
      refine bufReaches_of_stepKMeta (st0 := st0) (st1 := st1) (m := k3Meta) (inTag := 4) (outTag := 5) (initMode := false) rfl rfl (fun h => by cases h) rfl k3_chk hK3 hA20 hS20 fun a24 st24 hA24 hS24 hPk3 => ?_
      refine bufReaches_of_stepGlueChainTo (fun _ => hSide) (bids := [24]) rfl h24 hA24 hS24 fun a25 st25 hA25 hS25 hP24 => ?_
      refine bufReaches_of_stepKMeta (st0 := st0) (st1 := st1) (m := k4Meta) (inTag := 3) (outTag := 6) (initMode := false) rfl rfl (fun h => by cases h) rfl k4_chk hK4 hA25 hS25 fun a29 st29 hA29 hS29 hPk4 => ?_
      refine bufReaches_of_stepGlueChainTo (fun _ => hSide) (bids := [29]) rfl h29 hA29 hS29 fun a30 st30 hA30 hS30 hP29 => ?_
      refine bufReaches_of_stepKMeta (st0 := st0) (st1 := st1) (m := k5Meta) (inTag := 6) (outTag := 7) (initMode := false) rfl rfl (fun h => by cases h) rfl k5_chk hK5 hA30 hS30 fun a34 st34 hA34 hS34 hPk5 => ?_
      refine bufReaches_of_stepGlueChainTo (fun _ => hSide) (bids := [34, 35, 36, 37, 38, 39, 40, 41]) rfl h34 hA34 hS34 fun a43 st43 hA43 hS43 hP34 => ?_
      exact ProofLib.Core.V5.BufReaches.done _ _ _ _ ⟨a43, st43, rfl, rfl, hA43, hS43, fun lo n hC => by
        rw [hP34 _ _ (allowInit_disj hC), hPk5 _ _ (hKDisj _ (by simp) _ _ hC), hP29 _ _ (allowInit_disj hC), hPk4 _ _ (hKDisj _ (by simp) _ _ hC),
          hP24 _ _ (allowInit_disj hC), hPk3 _ _ (hKDisj _ (by simp) _ _ hC), hP19 _ _ (allowInit_disj hC), hPk2 _ _ (hKDisj _ (by simp) _ _ hC)]⟩
    · rintro _ nvs _ _ ⟨a43, st43, hO, rfl, hA43, hS43, hP43⟩; cases hO
      rw [gEnvMatches_eq_map_eval hA43 (by decide), ← memFmt_stack_rc (ab 0) rcBase st43]
      have hPresAll : ∀ lo n, InitPresRange lo n → (st43.drop lo).take n = (stack4b.drop lo).take n := fun lo n hC => by
        rw [hP43 lo n hC, hP14b lo n (allowInit_disj hC) (by rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide), hP14 lo n hC]
      have hProl' : KgPrologueStack (ab 0) rho st43 := kgPrologueStack_preserve hProl hS43.1
        (by rw [hPresAll 64 96 (Or.inl ⟨rfl, rfl⟩), hP4 64 96 (allowInit_disj (Or.inl ⟨rfl, rfl⟩)) (by decide)])
        (by rw [hPresAll 192 80 (Or.inr (Or.inl ⟨rfl, rfl⟩)), hP4 192 80 (allowInit_disj (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide)])
      have hZCnt : (st43.drop 25040).take 32 = List.replicate 32 0#8 := by
        rcases gStackTrieLookup_sound hS43 hZ0 with ⟨_, _, hMv0, _, hSl0⟩; rcases gStackTrieLookup_sound hS43 hZ1 with ⟨_, _, hMv1, _, hSl1⟩
        dsimp only [MemW.bytes, GVal.Matches, GVal.eval] at hMv0 hMv1 hSl0 hSl1; rw [hMv0, encodeLE_w128_zero] at hSl0; rw [hMv1, encodeLE_w128_zero] at hSl1
        simpa [← List.replicate_add] using slice_concat_two hSl0 hSl1
      have hSqLane : ∀ (base t0 t1 t2 : Nat) (is1 : Bool) (r : Nat),
          checkSqueezeBlockInGStk base t0 is1 s43 = true → checkSqueezeBlockInGStk (base + 168) t1 is1 s43 = true → checkSqueezeBlockInGStk (base + 336) t2 is1 s43 = true →
          (if is1 then st1 t0 else st0 t0) = keccakF1600 (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r])) →
          (if is1 then st1 t1 else st0 t1) = keccakF1600 (keccakF1600 (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r]))) →
          (if is1 then st1 t2 else st0 t2) = keccakF1600 (keccakF1600 (keccakF1600 (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r])))) →
          (st43.drop base).take 504 = CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r]) 3 := fun base t0 t1 t2 is1 r h0 h1 h2 e0 e1 e2 => by
        have hCat := slice_concat_two (slice_concat_two (squeezeBlock_of_gStackTrieMatches h0 hS43) (squeezeBlock_of_gStackTrieMatches h1 hS43)) (squeezeBlock_of_gStackTrieMatches h2 hS43)
        rw [e0, e1, e2] at hCat; rw [hCat]; exact shake128FirstBlocks_3_of_raw (by simp [hRho])
      refine hCont st43 hProl' (gStackMatches_of_trieHasAll hCoreOk hS43) (gStackMatches_of_trieHasAll hExtraOk hS43)
        (by rw [hPresAll 2384 2176 (Or.inr (Or.inr ⟨rfl, rfl⟩)), h4Z (allowInit_disj (Or.inr (Or.inr ⟨rfl, rfl⟩)))]) hZCnt fun r hr => ?_
      match r with
      | 0 => exact hSqLane 21072 2 4 5 false 0 hSq00 hSq01 hSq02 rfl rfl rfl
      | 1 => exact hSqLane 21576 2 4 5 true 1 hSq10 hSq11 hSq12 rfl rfl rfl
      | 2 => exact hSqLane 22080 3 6 7 false 2 hSq20 hSq21 hSq22 rfl rfl rfl
      | 3 => exact hSqLane 22584 3 6 7 true 3 hSq30 hSq31 hSq32 rfl rfl rfl

private theorem wpBlockStep_of_stepGlueBlockTo_kyberKg {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop} {post tailPost : List Val → SepProp} {jump : BlockId → List Val → SepProp}
    {st0 st1 : Nat → KeccakState} {rcBase : BitVec 64} {c : Nat} {mTail : BufMem} {F : SepProp} {allow : Nat → Nat → Bool} {initMode : Bool}
    (hSide : initMode = true → GlueInitSide st0 st1 c) {bid nextBlk : BlockId} {inArgs outArgs : List GVal} {args : List Val}
    {inStk outStk : GStackTrie} {stack : List (BitVec 8)}
    (hStep : stepGlueChainTo (MlKemV5SymEngine.idxTreeOfList mlkemV5KyberKg_l1.blocks) allow initMode [bid] nextBlk inArgs inStk = some (outArgs, outStk))
    (hArgs : gEnvMatches st0 st1 (ab 0) rcBase c inArgs args) (hStk : GStackTrieMatches st0 st1 (ab 0) rcBase c inStk stack)
    (hNext : ∀ args' stack', gEnvMatches st0 st1 (ab 0) rcBase c outArgs args' → GStackTrieMatches st0 st1 (ab 0) rcBase c outStk stack' →
      (∀ lo n, (∀ off len, allow off len = true → MlKemV5BufSim.disjointRange lo n off len = true) → (stack'.drop lo).take n = (stack.drop lo).take n) →
      (interpBufMem arm64V4Arch.logic (.init (ab 0) .full stack' :: mTail) ∗ F) ⊢ jump nextBlk args') :
    (interpBufMem arm64V4Arch.logic (.init (ab 0) .full stack :: mTail) ∗ F) ⊢
      wpBlockStep arm64V4Arch .erased envCtx cfg mlkemV5KyberKg_l1 ab post tailPost onExit jump bid args := by
  dsimp only [stepGlueChainTo, stepGlueBlock] at hStep
  rw [MlKemV5SymEngine.get?_idxTreeOfList] at hStep
  cases hBlk : mlkemV5KyberKg_l1.blocks[bid]? with
  | none => rw [hBlk] at hStep; cases hStep
  | some blk =>
    rw [hBlk] at hStep; dsimp only at hStep
    cases hOps : stepGlueOps allow initMode blk.ops (MlKemV5SymEngine.FastEnv.ofArgs inArgs) inStk with
    | none => rw [hOps] at hStep; cases hStep
    | some p =>
      rcases p with ⟨fe', gt'⟩; rw [hOps] at hStep; dsimp only at hStep
      cases hTerm : blk.term with
      | br nb' argVars =>
        rw [hTerm] at hStep; dsimp only at hStep
        cases hMap : fastEnvMapArgs fe' argVars with
        | none => rw [hMap] at hStep; cases hStep
        | some oa' =>
          rw [hMap] at hStep; dsimp only at hStep; split at hStep; swap; · cases hStep
          rename_i hEq; rw [Nat.beq_eq] at hEq; subst hEq; cases hStep
          refine wpBlockStep_of_evalPromoted_kyberKg hBlk ?_
          rw [show blk.ops.map PromotedOp.orig = blk.ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
          refine wpFuncM_of_stepGlueOps_kyberKg hSide hOps (gFastEnvMatches_ofArgs hArgs) hStk fun env' stack' hE' hS' hP' => ?_
          simp only [evalPromotedOps, wpFuncM, hTerm, wpTerm]; exact hNext _ stack' (gFastEnvMatches_mapArgs hE' hMap) hS' hP'
      | _ => rw [hTerm] at hStep; cases hStep

private def RefillPresRange (lo n : Nat) : Prop := InitPresRange lo n ∨ (lo = 25040 ∧ n = 32)

private theorem refillPhase_b88_wpBlockStep {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop} {post tailPost : List Val → SepProp} {jump : BlockId → List Val → SepProp}
    (hStep : ∀ b vs, wpBlockStep arm64V4Arch .erased envCtx cfg mlkemV5KyberKg_l1 ab post tailPost onExit jump b vs ⊢ jump b vs)
    {s01_0 s01_1 s23_0 s23_1 : KeccakState} {rcBase : BitVec 64} {c : Nat} {stack : List (BitVec 8)}
    (hStk : GStackMatches (kgRefillSt0 s01_0 s23_0) (kgRefillSt1 s01_1 s23_1) (ab 0) rcBase c (refillCoreSpills 0 1) stack)
    (hCont : ∀ args' stack', gEnvMatches (kgRefillSt0 s01_0 s23_0) (kgRefillSt1 s01_1 s23_1) (ab 0) rcBase c b102GArgs args' →
      GStackMatches (kgRefillSt0 s01_0 s23_0) (kgRefillSt1 s01_1 s23_1) (ab 0) rcBase c (refillB102Spills 2 3) stack' →
      (stack'.drop 2048).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s01_0) (keccakF1600 s01_1) 1)) →
      (stack'.drop 2352).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s01_0) (keccakF1600 s01_1) 2)) →
      (stack'.drop 2368).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s01_0) (keccakF1600 s01_1) 4)) →
      (stack'.drop 23504).take 168 = CryptoGames.SHA3.keccakExtractRate 21 (keccakF1600 s01_0) →
      (stack'.drop 23672).take 168 = CryptoGames.SHA3.keccakExtractRate 21 (keccakF1600 s01_1) →
      (stack'.drop 23840).take 168 = CryptoGames.SHA3.keccakExtractRate 21 (keccakF1600 s23_0) →
      (stack'.drop 24008).take 168 = CryptoGames.SHA3.keccakExtractRate 21 (keccakF1600 s23_1) →
      (stack'.drop 64).take 96 = (stack.drop 64).take 96 → (stack'.drop 192).take 80 = (stack.drop 192).take 80 →
      (stack'.drop 2384).take 2176 = (stack.drop 2384).take 2176 → (stack'.drop 25040).take 32 = (stack.drop 25040).take 32 →
      (ptsTo (ab 0) .full stack' ∗ ptsTo rcBase .discarded keccakRcAtom.bytes) ⊢ jump 102 args') :
    (ptsTo (ab 0) .full stack ∗ ptsTo rcBase .discarded keccakRcAtom.bytes) ⊢
      wpBlockStep arm64V4Arch .erased envCtx cfg mlkemV5KyberKg_l1 ab post tailPost onExit jump
        88 (b88GArgs.map (GVal.eval (kgRefillSt0 s01_0 s23_0) (kgRefillSt1 s01_1 s23_1) (ab 0) rcBase c)) := by
  let st0 := kgRefillSt0 s01_0 s23_0; let st1 := kgRefillSt1 s01_1 s23_1
  have hChk0 := checkRefillOpt_ok; unfold checkRefillOpt at hChk0
  rcases Option.bind_eq_some_iff.mp hChk0 with ⟨⟨g89, s89⟩, h88, hChk1⟩; rcases Option.bind_eq_some_iff.mp hChk1 with ⟨⟨g93, s93⟩, hK6, hChk2⟩
  rcases Option.bind_eq_some_iff.mp hChk2 with ⟨⟨g95, s95⟩, h93, hChk3⟩; rcases Option.bind_eq_some_iff.mp hChk3 with ⟨⟨g99, s99⟩, hK7, hChk4⟩
  rcases Option.bind_eq_some_iff.mp hChk4 with ⟨⟨g102, s102⟩, h99, hChk5⟩; rcases optGuard_eq_some hChk5 with ⟨hFinal, _⟩
  simp only [Bool.and_eq_true] at hFinal; rcases hFinal with ⟨⟨⟨⟨⟨⟨⟨⟨hG102Eq, hCore⟩, h2048b⟩, h2352b⟩, h2368b⟩, hSq0⟩, hSq1⟩, hSq2⟩, hSq3⟩
  have hG102 : g102 = b102GArgs := gValListBeq_eq_true hG102Eq; subst hG102
  have h2048 := optGValBeq_eq_true h2048b; have h2352 := optGValBeq_eq_true h2352b; have h2368 := optGValBeq_eq_true h2368b
  clear hChk0 hChk1 hChk2 hChk3 hChk4 hChk5
  have hAllowPres : ∀ lo n, RefillPresRange lo n → ∀ off len, allowRefill off len = true → MlKemV5BufSim.disjointRange lo n off len = true := fun lo n hC off len hAl => by
    simp only [allowRefill, Bool.and_eq_true] at hAl; rcases hC with hI | ⟨rfl, rfl⟩
    · exact allowInit_disj hI off len hAl.1
    · exact disjointRange_symm hAl.2
  have hKDisj : ∀ m ∈ [k6Meta, k7Meta], ∀ lo n, RefillPresRange lo n → (m.writtenOffs.all fun w => MlKemV5BufSim.disjointRange lo n w 16) = true := by
    intro m hm lo n hC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> (rcases hC with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;> decide)
  rw [memFmt_stack_rc (ab 0) rcBase stack]
  have hStkTrie : GStackTrieMatches st0 st1 (ab 0) rcBase c (gStackTrieOfList (refillCoreSpills 0 1)) stack :=
    gStackTrieMatches_ofList (refillCoreSpills 0 1) (by decide) hStk
  refine wpBlockStep_of_stepGlueBlockTo_kyberKg (fun h => by cases h) h88 (envRel_map_of (GVal.matches_eval st0 st1 (ab 0) rcBase c) b88GArgs) hStkTrie fun a89 st89 hA89 hS89 hP88 => ?_
  refine jump_of_bufReaches hStep (Stop := fun o m => ∃ a102 st102, o = .jump 102 a102 [] ∧
      m = [.init (ab 0) .full st102, .init rcBase .discarded keccakRcAtom.bytes] ∧ gEnvMatches st0 st1 (ab 0) rcBase c b102GArgs a102 ∧
      GStackTrieMatches st0 st1 (ab 0) rcBase c s102 st102 ∧ ∀ lo n, RefillPresRange lo n → (st102.drop lo).take n = (st89.drop lo).take n) (F := emp) ?_ ?_ (by intro _ _ _ ⟨_, _, hO, _⟩; cases hO)
  · refine bufReaches_of_stepKMeta (st0 := st0) (st1 := st1) (m := k6Meta) (inTag := 0) (outTag := 2) (initMode := false) rfl rfl (fun h => by cases h) rfl k6_chk hK6 hA89 hS89 fun a93 st93 hA93 hS93 hPk6 => ?_
    refine bufReaches_of_stepGlueChainTo (fun h => by cases h) (bids := [93, 94]) rfl h93 hA93 hS93 fun a95 st95 hA95 hS95 hP93 => ?_
    refine bufReaches_of_stepKMeta (st0 := st0) (st1 := st1) (m := k7Meta) (inTag := 1) (outTag := 3) (initMode := false) rfl rfl (fun h => by cases h) rfl k7_chk hK7 hA95 hS95 fun a99 st99 hA99 hS99 hPk7 => ?_
    refine bufReaches_of_stepGlueChainTo (fun h => by cases h) (bids := [99, 100]) rfl h99 hA99 hS99 fun a102 st102 hA102 hS102 hP99 => ?_
    exact ProofLib.Core.V5.BufReaches.done _ _ _ _ ⟨a102, st102, rfl, rfl, hA102, hS102, fun lo n hC => by
      rw [hP99 _ _ (hAllowPres _ _ hC), hPk7 _ _ (hKDisj _ (by simp) _ _ hC), hP93 _ _ (hAllowPres _ _ hC), hPk6 _ _ (hKDisj _ (by simp) _ _ hC)]⟩
  · rintro _ nvs _ _ ⟨a102, st102, hO, rfl, hA102, hS102, hPr⟩; cases hO; rw [← memFmt_stack_rc (ab 0) rcBase st102]
    have hSpOf : ∀ off k, gStackTrieLookup off .w128 s102 = some (.lane 2 k) → (st102.drop off).take 16 = Val.encodeLE .w128 (.v128 (dualLane (keccakF1600 s01_0) (keccakF1600 s01_1) k)) :=
      fun off k hLk => by rcases gStackTrieLookup_sound hS102 hLk with ⟨_, _, rfl, _, hSl⟩; exact hSl
    have hP : ∀ lo n, RefillPresRange lo n → (st102.drop lo).take n = (stack.drop lo).take n := fun lo n hC => by rw [hPr lo n hC, hP88 lo n (hAllowPres lo n hC)]
    exact hCont nvs st102 hA102 (gStackMatches_of_trieHasAll hCore hS102) (hSpOf 2048 1 h2048) (hSpOf 2352 2 h2352) (hSpOf 2368 4 h2368)
      (by simpa [st0, st1, kgRefillSt0, kgRefillSt1] using squeezeBlock_of_gStackTrieMatches hSq0 hS102)
      (by simpa [st0, st1, kgRefillSt0, kgRefillSt1] using squeezeBlock_of_gStackTrieMatches hSq1 hS102)
      (by simpa [st0, st1, kgRefillSt0, kgRefillSt1] using squeezeBlock_of_gStackTrieMatches hSq2 hS102)
      (by simpa [st0, st1, kgRefillSt0, kgRefillSt1] using squeezeBlock_of_gStackTrieMatches hSq3 hS102)
      (hP 64 96 (Or.inl (Or.inl ⟨rfl, rfl⟩))) (hP 192 80 (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      (hP 2384 2176 (Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (hP 25040 32 (Or.inr ⟨rfl, rfl⟩))

/-! ### Section 7: Unified Rejection-Sampling Engine (Rej1 `b42..b80` & Rej2 `b101..b139`) -/

private def RejCntRaw (cands : List Nat) (sampled : Nat) : Prop :=
  sampled ≤ 271 ∧
  (cands.length < 256 → sampled = cands.length) ∧
  (256 ≤ cands.length → 256 ≤ sampled)

private def RejCntClamped (cands : List Nat) (sampled : Nat) : Prop :=
  sampled = min cands.length 256


private def rejInitEnv (nCarry : Nat) : List MlKemV5RejKeccak.RVal :=
  (List.range nCarry).map .pass ++ [.pass nCarry, .sampled, .slotPtr, .ldAddr 11, .pass (nCarry + 1)]

private def rejExitEnv (nCarry : Nat) : List MlKemV5RejKeccak.RVal :=
  (List.range nCarry).map .pass ++ [.pass nCarry, .sampled, .slotPtr, .ldAddr 11, .pass (nCarry + 1), .acc 0]

private def kgRejTopoOffs : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 20, 7, 21, 8, 22, 9, 23, 10, 24, 11, 25, 12, 26, 13, 27, 14, 28,
   15, 29, 16, 30, 17, 31, 18, 19, 32, 33]

private def checkRejLadderFull (base exitBid : BlockId) (initEnv exitEnv : List MlKemV5RejKeccak.RVal) : Bool :=
  MlKemV5RejKeccak.checkRejLadderWith mlkemV5KyberKg_l1 base exitBid initEnv exitEnv (kgRejTopoOffs.map (· + base))

private theorem checkRej1Ladder_ok :
    checkRejLadderFull 47 44 (rejInitEnv 27) (rejExitEnv 27) = true := rfl

private theorem checkRej2Ladder_ok :
    checkRejLadderFull 106 103 (rejInitEnv 28) (rejExitEnv 28) = true := rfl

private theorem bufReaches_rejLadderFull_flat
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {base exitBid : BlockId} {initEnv exitEnv : List MlKemV5RejKeccak.RVal}
    (hFull : checkRejLadderFull base exitBid initEnv exitEnv = true) {passVals : List Val} {sampled : Nat} (hSamp : sampled < 256)
    {stkBase : BitVec 64} {slotOff rateOff stkLen : Nat} {stkBs : List (BitVec 8)} {stkIdx : Nat}
    (hSlotOff : slotOff + 544 ≤ stkLen) (hRateOff : rateOff + 24 ≤ stkLen) (hDisj : slotOff + 544 ≤ rateOff ∨ rateOff + 24 ≤ slotOff)
    (hStkLen : stkBs.length = stkLen) (hStkLen64 : stkLen ≤ 2 ^ 64) {rs : RegEnv} {hws : List (BitVec 16)} {m : BufMem}
    (hHwsLen : hws.length = 272)
    (hSlot : (stkBs.drop slotOff).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws)
    (hStkAt : m[stkIdx]? = some (.init stkBase .full stkBs))
    (hCont : ∀ stkBsFinal : List (BitVec 8), stkBsFinal.length = stkLen →
      (stkBsFinal.drop slotOff).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.rejWriteCandidates hws sampled
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 ((stkBs.drop rateOff).take 24))) →
      (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → stkBsFinal[i]? = stkBs[i]?) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop exitBid
        (exitEnv.map (MlKemV5RejKeccak.RVal.denote passVals sampled (stkBase + BitVec.ofNat 64 slotOff) (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24)
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 ((stkBs.drop rateOff).take 24)).length))
        rs (m.set stkIdx (.init stkBase .full stkBsFinal)) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop base
      (initEnv.map (MlKemV5RejKeccak.RVal.denote passVals sampled (stkBase + BitVec.ofNat 64 slotOff) (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24) 0))
      rs m arm64BufRawSem :=
  MlKemV5RejKeccak.bufReaches_rejLadderWith_flat_of_check hFull hSamp hSlotOff hRateOff hDisj hStkLen hStkLen64 hHwsLen hSlot hStkAt hCont

private theorem exists_packHalfwordsLE (bs : List (BitVec 8)) (hLen : bs.length = 544) :
    ∃ hws : List (BitVec 16), hws.length = 272 ∧ bs = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws := by
  have aux : ∀ (n : Nat) (l : List (BitVec 8)), l.length = 2 * n → ∃ hws : List (BitVec 16), hws.length = n ∧ l = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws := by
    intro n; induction n with
    | zero => intro l hl; cases l with | nil => exact ⟨[], rfl, rfl⟩ | cons _ _ => simp at hl
    | succ k ih =>
      intro l hl; rcases l with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
      · simp at hl
      · simp at hl; omega
      · rcases ih rest (by simp at hl; omega) with ⟨hws, hL, hEq⟩
        refine ⟨AsmCore.word16OfBytesLE [b0, b1] 0 :: hws, by simp [hL], ?_⟩
        rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE_cons, ← hEq]
        change [b0, b1] ++ rest = AsmCore.leBytes16 (AsmCore.word16OfBytesLE [b0, b1] 0) ++ rest
        rw [AtomSep.Pure.leBytes16_word16OfBytesLE (xs := [b0, b1]) (off := 0) (by simp)]; rfl
  exact aux 272 bs hLen

private theorem map_rval_denote_range_pass (carry tail : List Val) (cnt : Nat) (slotPtr chunkBase : BitVec 64) (chunk : List (BitVec 8)) (acc : Nat) :
    ((List.range carry.length).map MlKemV5RejKeccak.RVal.pass).map (MlKemV5RejKeccak.RVal.denote (carry ++ tail) cnt slotPtr chunkBase chunk acc) = carry := by
  apply List.ext_getElem; · simp
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range, MlKemV5RejKeccak.RVal.denote, List.getD_eq_getElem?_getD, List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2, Option.getD_some]

/-! ### Piece B2: Unified Chunk Loop (`b46/b44/b45` & `b105/b103/b104`) and 4-Lane Outer Loops (`b43/b42` & `b102/b101`) -/

private theorem rejCntRaw_of_clamped {cands : List Nat} {s : Nat} (h : RejCntClamped cands s) : RejCntRaw cands s := by
  unfold RejCntClamped at h; exact ⟨by omega, fun _ => by omega, fun _ => by omega⟩

private theorem rejCntRaw_step_skip {cands : List Nat} {s : Nat} {chunk : List (BitVec 8)} (h : RejCntRaw cands s) (hGe : 256 ≤ s) :
    RejCntRaw (cands ++ LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk) s := by
  have : 256 ≤ cands.length := by by_contra hC; have := h.2.1 (by omega); omega
  exact ⟨h.1, fun h2 => by simp at h2; omega, fun _ => hGe⟩

private theorem rejCntRaw_step_run {cands : List Nat} {s : Nat} {chunk : List (BitVec 8)} (h : RejCntRaw cands s) (hSlt : s < 256) :
    RejCntRaw (cands ++ LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk)
      (s + (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk).length) := by
  have hCandsLt : cands.length < 256 := by by_contra hC; have := h.2.2 (by omega); omega
  have hEq := h.2.1 hCandsLt
  have := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24_length_le_16 chunk
  exact ⟨by omega, fun _ => by simp [hEq], fun h2 => by simp at h2; omega⟩

private def mkRejHeaderOps : List Op :=
  [.pure (.const .w64 0x100#64) [], .pure (.bin .sub .w64) [4, 0], .pure (.const .w64 0#64) [],
   .pure (.cmp .slt .w64) [1, 0], .pure (.cmp .eq .w64) [2, 1], .pure (.cmp .uge .w64) [8, 4], .pure (.ovf .subS .w64) [9, 5]]
private def mkRejHeaderTerm (base nCarry : Nat) : Term :=
  let allVars := (List.range (nCarry + 5)).reverse.map (· + 7); .condBr 1 (base + 3) allVars (base + 5) allVars
private def mkRejAddOps : List Op := [.pure (.bin .add .w64) [0, 4]]
private def mkRejAddTerm (base nCarry : Nat) : Term :=
  .br (base + 3) ((List.range nCarry).reverse.map (· + 7) ++ [6, 0, 4, 3, 2])
private def mkRejStepOps : List Op :=
  [.pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [1, 0], .pure (.const .w64 0#64) [],
   .pure (.cmp .slt .w64) [1, 0], .pure (.cmp .eq .w64) [2, 1], .pure (.cmp .uge .w64) [5, 4],
   .pure (.ovf .subS .w64) [6, 5], .pure (.const .w64 0x18#64) [], .pure (.bin .add .w64) [9, 0]]
private def mkRejStepTerm (base nCarry : Nat) : Term :=
  let cv := (List.range nCarry).reverse.map (· + 14)
  .condBr 4 base (cv ++ [13, 12]) (base + 4) (cv ++ [13, 12, 11, 0, 7])

private theorem blk46_ok : ∃ blk, mlkemV5KyberKg_l1.blocks[46]? = some blk ∧ blk.ops = mkRejHeaderOps ∧ blk.term = mkRejHeaderTerm 42 27 := ⟨_, rfl, rfl, rfl⟩
private theorem blk44_ok : ∃ blk, mlkemV5KyberKg_l1.blocks[44]? = some blk ∧ blk.ops = mkRejAddOps ∧ blk.term = mkRejAddTerm 42 27 := ⟨_, rfl, rfl, rfl⟩
private theorem blk45_ok : ∃ blk, mlkemV5KyberKg_l1.blocks[45]? = some blk ∧ blk.ops = mkRejStepOps ∧ blk.term = mkRejStepTerm 42 27 := ⟨_, rfl, rfl, rfl⟩
private theorem blk105_ok : ∃ blk, mlkemV5KyberKg_l1.blocks[105]? = some blk ∧ blk.ops = mkRejHeaderOps ∧ blk.term = mkRejHeaderTerm 101 28 := ⟨_, rfl, rfl, rfl⟩
private theorem blk103_ok : ∃ blk, mlkemV5KyberKg_l1.blocks[103]? = some blk ∧ blk.ops = mkRejAddOps ∧ blk.term = mkRejAddTerm 101 28 := ⟨_, rfl, rfl, rfl⟩
private theorem blk104_ok : ∃ blk, mlkemV5KyberKg_l1.blocks[104]? = some blk ∧ blk.ops = mkRejStepOps ∧ blk.term = mkRejStepTerm 101 28 := ⟨_, rfl, rfl, rfl⟩

private theorem envGetList_rev_shift {vs : List Val} {pref : List Val} (k : Nat) (hPref : pref.length = k) :
    envGetList (pref ++ vs.reverse) ((List.range vs.length).reverse.map (· + k)) = vs := by
  apply List.ext_getElem; · simp [envGetList]
  intro i hi1 hi2
  simp only [envGetList, List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range] at hi1 ⊢
  unfold envGet
  rw [show vs.length - 1 - i + k = pref.length + (vs.length - 1 - i) by omega,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    show pref.length + (vs.length - 1 - i) - pref.length = vs.length - 1 - i by omega,
    List.getElem?_eq_getElem (by simp; omega)]
  simp [List.getElem_reverse, show vs.length - 1 - (vs.length - 1 - i) = i by omega]

private theorem rejChunkLoop_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64} {base nCarry : Nat}
    (hTbl : checkRejLadderFull (base + 5) (base + 2) (rejInitEnv nCarry) (rejExitEnv nCarry) = true)
    (hHdr : ∃ blk, mlkemV5KyberKg_l1.blocks[base + 4]? = some blk ∧ blk.ops = mkRejHeaderOps ∧ blk.term = mkRejHeaderTerm base nCarry)
    (hAdd : ∃ blk, mlkemV5KyberKg_l1.blocks[base + 2]? = some blk ∧ blk.ops = mkRejAddOps ∧ blk.term = mkRejAddTerm base nCarry)
    (hStp : ∃ blk, mlkemV5KyberKg_l1.blocks[base + 3]? = some blk ∧ blk.ops = mkRejStepOps ∧ blk.term = mkRejStepTerm base nCarry)
    {carry : List Val} (hCarryLen : carry.length = nCarry) {lane slotBase : Nat} (hSlot : slotBase ≤ 24896)
    {mTail : BufMem} {regs : RegEnv} {Stop : StepOutcome → BufMem → Prop} :
    ∀ (rem : Nat), 1 ≤ rem → ∀ (sqzOff : Nat) (cands : List Nat) (cnt : Nat) (stack : List (BitVec 8)),
      sqzOff + 24 * rem ≤ 25440 → MlKemV5BufSim.disjointRange slotBase 544 sqzOff (24 * rem) = true →
      RejCntRaw cands cnt → stack.length = 25440 →
      (∀ cnt' stack', RejCntRaw (cands ++ CryptoGames.MLKEM.parseRej12Candidates ((stack.drop sqzOff).take (24 * rem))) cnt' → stack'.length = 25440 →
        (∀ lo m, MlKemV5BufSim.disjointRange lo m slotBase 544 = true → (stack'.drop lo).take m = (stack.drop lo).take m) →
        BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop base
          (carry ++ [.int .w64 (BitVec.ofNat 64 lane), .int .w64 (BitVec.ofNat 64 cnt')]) regs (.init (ab 0) .full stack' :: mTail) arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop (base + 4)
        (carry ++ [.int .w64 (BitVec.ofNat 64 lane), .int .w64 (BitVec.ofNat 64 cnt),
          .int .w64 (ab 0 + BitVec.ofNat 64 slotBase), .int .w64 (ab 0 + BitVec.ofNat 64 (sqzOff + 11)), .int .w64 (BitVec.ofNat 64 rem)])
        regs (.init (ab 0) .full stack :: mTail) arm64BufRawSem := by
  subst hCarryLen; rcases hHdr with ⟨blkHdr, hHdrBlk, hHdrOps, hHdrTerm⟩
  rcases hAdd with ⟨blkAdd, hAddBlk, hAddOps, hAddTerm⟩; rcases hStp with ⟨blkStp, hStpBlk, hStpOps, hStpTerm⟩
  intro rem; induction rem with
  | zero => intro h; omega
  | succ rem' ih =>
    intro _ sqzOff cands cnt stack hSqzBnd hDisjAll hCntRaw hLen hStop
    set chunk := (stack.drop sqzOff).take 24
    have hChunkLen : chunk.length = 24 := by simp only [chunk, List.length_take, List.length_drop, hLen]; omega
    have hDisjChunk : MlKemV5BufSim.disjointRange slotBase 544 sqzOff 24 = true := by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq] at hDisjAll ⊢; omega
    let mkTail := fun (c' : Nat) => [Val.int .w64 (BitVec.ofNat 64 lane), Val.int .w64 (BitVec.ofNat 64 c'),
      Val.int .w64 (ab 0 + BitVec.ofNat 64 slotBase), Val.int .w64 (ab 0 + BitVec.ofNat 64 (sqzOff + 11)), Val.int .w64 (BitVec.ofNat 64 (rem' + 1))]
    have hRevMk : ∀ c', (carry ++ mkTail c').reverse = [Val.int .w64 (BitVec.ofNat 64 (rem' + 1)), Val.int .w64 (ab 0 + BitVec.ofNat 64 (sqzOff + 11)),
        Val.int .w64 (ab 0 + BitVec.ofNat 64 slotBase), Val.int .w64 (BitVec.ofNat 64 c'), Val.int .w64 (BitVec.ofNat 64 lane)] ++ carry.reverse := fun _ => by simp [mkTail, List.reverse_append]
    have hC14 : ∀ (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : Val),
        List.map (envGet (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: v12 :: v13 :: carry.reverse)) ((List.range carry.length).reverse.map (· + 14)) = carry :=
      fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 => envGetList_rev_shift 14 (pref := [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]) rfl
    have hC7 : ∀ (v0 v1 v2 v3 v4 v5 v6 : Val),
        List.map (envGet (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: carry.reverse)) ((List.range carry.length).reverse.map (· + 7)) = carry :=
      fun v0 v1 v2 v3 v4 v5 v6 => envGetList_rev_shift 7 (pref := [v0, v1, v2, v3, v4, v5, v6]) rfl
    have hAll7 : ∀ (v0 v1 v2 v3 v4 v5 v6 : Val),
        List.map (envGet (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: Val.int .w64 (BitVec.ofNat 64 (rem' + 1)) :: Val.int .w64 (ab 0 + BitVec.ofNat 64 (sqzOff + 11)) ::
          Val.int .w64 (ab 0 + BitVec.ofNat 64 slotBase) :: Val.int .w64 (BitVec.ofNat 64 cnt) :: Val.int .w64 (BitVec.ofNat 64 lane) :: carry.reverse))
          ((List.range (carry.length + 5)).reverse.map (· + 7)) = carry ++ mkTail cnt := fun v0 v1 v2 v3 v4 v5 v6 => by
      have h := envGetList_rev_shift 7 (vs := carry ++ mkTail cnt) (pref := [v0, v1, v2, v3, v4, v5, v6]) rfl
      rw [hRevMk, show (carry ++ mkTail cnt).length = carry.length + 5 by simp [mkTail]] at h
      simpa only [envGetList, List.cons_append, List.nil_append] using h
    have hStepFromB3 : ∀ (cnt1 : Nat) (stack1 : List (BitVec 8)),
        RejCntRaw (cands ++ LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk) cnt1 → stack1.length = 25440 →
        (∀ lo m, MlKemV5BufSim.disjointRange lo m slotBase 544 = true → (stack1.drop lo).take m = (stack.drop lo).take m) →
        BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop (base + 3) (carry ++ mkTail cnt1) regs (.init (ab 0) .full stack1 :: mTail) arm64BufRawSem := by
      intro cnt1 stack1 hCnt1 hLen1 hPres1
      refine ProofLib.Core.V5.BufReaches.step_blk_eq hStpBlk (ops := blkStp.ops.map .orig) (by simp only [promoteBlock, Mem2RegPlan.empty, promoteOps_nil_fields]) ?_
      rw [hStpOps, hStpTerm]; simp only [mkRejStepOps, mkRejStepTerm, List.map, evalPromotedOps, evalPromotedTerm, hRevMk]
      have hSubRem : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow]; omega
      have hAddSqz : ab 0 + BitVec.ofNat 64 (sqzOff + 11) + 0x18#64 = ab 0 + BitVec.ofNat 64 ((sqzOff + 24) + 11) := by
        rw [BitVec.add_assoc, show (0x18#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]
      simp only [List.cons_append, List.nil_append, envGetList, envGet, List.getD_cons_zero, List.getD_cons_succ,
        evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalBinOp, ProofLib.V4.evalCmpPred, hSubRem, hAddSqz, ProofLib.V4.Val.asBool]
      cases rem' with
      | zero =>
        simp only [show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte, List.map_append]; rw [hC14]
        rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_eq_chunk24 hChunkLen] at hStop
        exact ProofLib.Core.V5.BufFuncMReaches.ret (hStop cnt1 stack1 hCnt1 hLen1 hPres1)
      | succ rem'' =>
        have hNe0 : (BitVec.ofNat 64 (rem'' + 1) == 0#64) = false := by
          apply Bool.eq_false_iff.mpr; intro hEq; simp only [beq_iff_eq] at hEq
          have := congrArg BitVec.toNat hEq; simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        simp only [hNe0, Bool.false_eq_true, ↓reduceIte, List.map_append]; rw [hC14]
        have hDisjRest : MlKemV5BufSim.disjointRange slotBase 544 (sqzOff + 24) (24 * (rem'' + 1)) = true := by
          simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq] at hDisjAll ⊢; omega
        refine ProofLib.Core.V5.BufFuncMReaches.ret (ih (by omega) (sqzOff + 24)
          (cands ++ LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk)
          cnt1 stack1 (by omega) hDisjRest hCnt1 hLen1 fun cnt2 stack2 hCnt2 hLen2 hPres2 => ?_)
        have hSplitBytes : (stack.drop sqzOff).take (24 * (rem'' + 1 + 1)) = chunk ++ (stack1.drop (sqzOff + 24)).take (24 * (rem'' + 1)) := by
          rw [hPres1 (sqzOff + 24) (24 * (rem'' + 1)) (disjointRange_symm hDisjRest), show 24 * (rem'' + 1 + 1) = 24 + 24 * (rem'' + 1) by omega, List.take_add, List.drop_drop]
        rw [hSplitBytes, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_append (by rw [hChunkLen]),
          LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_eq_chunk24 hChunkLen, ← List.append_assoc] at hStop
        exact hStop cnt2 stack2 hCnt2 hLen2 (fun lo m hD => by rw [hPres2 lo m hD, hPres1 lo m hD])
    refine ProofLib.Core.V5.BufReaches.step_blk_eq hHdrBlk (ops := blkHdr.ops.map .orig) (by simp only [promoteBlock, Mem2RegPlan.empty, promoteOps_nil_fields]) ?_
    rw [hHdrOps, hHdrTerm]; simp only [mkRejHeaderOps, mkRejHeaderTerm, List.map, evalPromotedOps, evalPromotedTerm]
    rw [show carry ++ [.int .w64 (BitVec.ofNat 64 lane), .int .w64 (BitVec.ofNat 64 cnt), .int .w64 (ab 0 + BitVec.ofNat 64 slotBase),
        .int .w64 (ab 0 + BitVec.ofNat 64 (sqzOff + 11)), .int .w64 (BitVec.ofNat 64 (rem' + 1))] = carry ++ mkTail cnt from rfl, hRevMk]
    simp only [List.cons_append, List.nil_append, envGetList, envGet, List.getD_cons_zero, List.getD_cons_succ,
      evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalBinOp, ProofLib.V4.evalCmpPred, ProofLib.V4.Val.asBool]
    have hCntLe : cnt ≤ 271 := hCntRaw.1
    rw [show (0x100#64).ule (BitVec.ofNat 64 cnt) = decide (256 ≤ cnt) by
      apply Bool.eq_iff_iff.mpr; simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, decide_eq_true_eq]; rw [Nat.mod_eq_of_lt (by omega : cnt < 2 ^ 64)]]
    by_cases hGe : 256 ≤ cnt
    · simp only [decide_eq_true hGe, ↓reduceIte]; rw [hAll7]
      exact ProofLib.Core.V5.BufFuncMReaches.ret (hStepFromB3 cnt stack (rejCntRaw_step_skip hCntRaw hGe) hLen (fun _ _ _ => rfl))
    · simp only [decide_eq_false hGe, Bool.false_eq_true, ↓reduceIte]; rw [hAll7]
      let passVals : List Val := carry ++ [.int .w64 (BitVec.ofNat 64 lane), .int .w64 (BitVec.ofNat 64 (rem' + 1))]
      have hPass0 : passVals.getD carry.length (.int .w64 0#64) = .int .w64 (BitVec.ofNat 64 lane) := by simp [passVals, List.getD_eq_getElem?_getD]
      have hPass1 : passVals.getD (carry.length + 1) (.int .w64 0#64) = .int .w64 (BitVec.ofNat 64 (rem' + 1)) := by simp [passVals, List.getD_eq_getElem?_getD]
      have hLd11 := bv64_add_ofNat_add (ab 0) sqzOff 11
      have hInitEq : (rejInitEnv carry.length).map (MlKemV5RejKeccak.RVal.denote passVals cnt (ab 0 + BitVec.ofNat 64 slotBase) (ab 0 + BitVec.ofNat 64 sqzOff) chunk 0) = carry ++ mkTail cnt := by
        simp only [rejInitEnv, List.map_append, mkTail]; rw [map_rval_denote_range_pass]; congr 1; simp only [List.map_cons, List.map_nil, MlKemV5RejKeccak.RVal.denote, hPass0, hPass1, hLd11]
      have hExitEq : ∀ delta : Nat, (rejExitEnv carry.length).map (MlKemV5RejKeccak.RVal.denote passVals cnt (ab 0 + BitVec.ofNat 64 slotBase) (ab 0 + BitVec.ofNat 64 sqzOff) chunk delta) =
          carry ++ mkTail cnt ++ [.int .w64 (BitVec.ofNat 64 delta)] := fun delta => by
        simp only [rejExitEnv, List.map_append, mkTail, List.append_assoc, List.cons_append, List.nil_append]; rw [map_rval_denote_range_pass]; congr 1; simp only [List.map_cons, List.map_nil, MlKemV5RejKeccak.RVal.denote, hPass0, hPass1, hLd11, Nat.add_zero]
      rcases exists_packHalfwordsLE ((stack.drop slotBase).take 544) (by simp [List.length_take, List.length_drop, hLen]; omega) with ⟨hws, hHwsLen, hSlotPack⟩
      refine ProofLib.Core.V5.BufFuncMReaches.ret ?_; rw [← hInitEq]
      refine bufReaches_rejLadderFull_flat (stkIdx := 0) hTbl (by omega) (by omega) (by omega) (by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq] at hDisjChunk; exact hDisjChunk) hLen (by decide) hHwsLen hSlotPack rfl ?_
      intro stack1 hLen1 _ hPresByte; rw [hExitEq]
      have hPres1 : ∀ lo m, MlKemV5BufSim.disjointRange lo m slotBase 544 = true → (stack1.drop lo).take m = (stack.drop lo).take m := fun lo m hD =>
        list_slice_eq_of_getElem? fun j hLo hHi => hPresByte j (by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq] at hD; omega)
      refine ProofLib.Core.V5.BufReaches.step_blk_eq hAddBlk (ops := blkAdd.ops.map .orig) (by simp only [promoteBlock, Mem2RegPlan.empty, promoteOps_nil_fields]) ?_
      rw [hAddOps, hAddTerm]; simp only [mkRejAddOps, mkRejAddTerm, List.map, evalPromotedOps, evalPromotedTerm]
      set delta := (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk).length
      rw [List.reverse_append, List.reverse_singleton, hRevMk, List.singleton_append]
      simp only [List.cons_append, List.nil_append, envGetList, envGet, List.getD_cons_zero, List.getD_cons_succ, evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, ↓reduceDIte,
        ProofLib.V4.evalBinOp, show BitVec.ofNat 64 delta + BitVec.ofNat 64 cnt = BitVec.ofNat 64 (cnt + delta) by rw [← BitVec.ofNat_add, Nat.add_comm], List.map_append]; rw [hC7]
      exact ProofLib.Core.V5.BufFuncMReaches.ret (hStepFromB3 (cnt + delta) stack1 (rejCntRaw_step_run hCntRaw (by omega)) hLen1 hPres1)

private def CountsAt25040 (stack : List (BitVec 8)) (s : Fin 4 → Nat) : Prop :=
  ∀ r : Fin 4, (stack.drop (25040 + 8 * r.val)).take 8 =
    Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (s r)))

private theorem countsAt25040_of_zero {stack : List (BitVec 8)}
    (hZ : (stack.drop 25040).take 32 = List.replicate 32 0#8) :
    CountsAt25040 stack (fun _ => 0) := by
  intro r
  have hSub : (stack.drop (25040 + 8 * r.val)).take 8 =
      (((stack.drop 25040).take 32).drop (8 * r.val)).take 8 := by
    rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
  rw [hSub, hZ]
  have hR : ((List.replicate 32 (0#8 : BitVec 8)).drop (8 * r.val)).take 8 = List.replicate 8 0#8 := by
    rcases r with ⟨r, hr⟩; interval_cases r <;> rfl
  rw [hR]
  exact (by decide : List.replicate 8 (0#8 : BitVec 8) = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 0)))

private theorem countsAt25040_update {stack : List (BitVec 8)} {s : Fin 4 → Nat}
    (hLen : stack.length = 25440) (hC : CountsAt25040 stack s)
    (lane : Fin 4) (v : Nat) :
    CountsAt25040
      (ProofLib.Core.V5.updateBytes stack (25040 + 8 * lane.val)
        (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 v))))
      (fun r => if r = lane then v else s r) := by
  intro r
  set bs := Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 v))
  have hBsLen : bs.length = 8 := Val.encodeLE_length .w64 _
  by_cases hr : r = lane
  · subst hr
    simp only [↓reduceIte]
    have hEq := updateBytes_slice_eq' stack (25040 + 8 * r.val) bs (by rw [hLen, hBsLen]; omega)
    simpa [hBsLen] using hEq
  · simp only [hr, ↓reduceIte]
    have hNe : r.val ≠ lane.val := fun h => hr (Fin.ext h)
    have hDisj : MlKemV5BufSim.disjointRange (25040 + 8 * r.val) 8 (25040 + 8 * lane.val) bs.length = true := by
      simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq, hBsLen]; omega
    rw [updateBytes_slice_disjoint' stack (25040 + 8 * lane.val) (25040 + 8 * r.val) 8 bs
      (by rw [hLen, hBsLen]; omega) hDisj]
    exact hC r

private def b43GArgsAt (lane : Nat) : List GVal :=
  [.colPlus1, .const64 (BitVec.ofNat 64 lane), .spPtr 2384, .rcPtr, .spPtr 25040, .spPtr 23504, .spPtr 23768,
   .spPtr 25504, .lane 5 22, .spPtr (21072 + 504 * lane + 11), .const64 544#64, .spPtr 23515, .const64 256#64,
   .lane 5 0, .col, .lane 5 1, .lane 5 2, .lane 5 17, .lane 5 16, .lane 7 20, .lane 5 12,
   .lane 5 18, .lane 7 6, .lane 7 12, .lane 7 19, .lane 5 20, .lane 7 13]

private def b81GArgs : List GVal :=
  [.colPlus1, .spPtr 2384, .rcPtr, .spPtr 25040, .spPtr 23504, .spPtr 23768,
   .spPtr 25504, .lane 5 22, .const64 544#64, .spPtr 23515, .const64 256#64,
   .lane 5 0, .col, .lane 5 1, .lane 5 2, .lane 5 17, .lane 5 16, .lane 7 20, .lane 5 12,
   .lane 5 18, .lane 7 6, .lane 7 12, .lane 7 19, .lane 5 20, .lane 7 13]

private def b102GArgsAt (lane : Nat) : List GVal :=
  [.colPlus1, .spPtr (23504 + 168 * lane + 11), .spPtr 2384, .rcPtr, .spPtr 25040, .spPtr 23504, .spPtr 23768,
   .spPtr 25504, .const64 544#64, .spPtr 23515, .const64 256#64, .lane 3 15, .col, .lane 3 14,
   .lane 3 23, .lane 3 18, .lane 3 20, .lane 3 19, .lane 3 21, .lane 3 16, .lane 3 11, .lane 3 6,
   .lane 3 24, .lane 3 12, .lane 3 8, .lane 3 0, .lane 3 13, .const64 (BitVec.ofNat 64 lane)]

private def b140GArgs : List GVal :=
  [.colPlus1, .spPtr 2384, .rcPtr, .spPtr 25040, .spPtr 23504, .spPtr 23768,
   .spPtr 25504, .const64 544#64, .spPtr 23515, .const64 256#64, .lane 3 15, .col, .lane 3 14,
   .lane 3 23, .lane 3 18, .lane 3 20, .lane 3 19, .lane 3 21, .lane 3 16, .lane 3 11, .lane 3 6,
   .lane 3 24, .lane 3 12, .lane 3 8, .lane 3 0, .lane 3 13]

private def mkB43Ops : List Op :=
  [.pure (.bin .mul .w64) [25, 16], .pure (.bin .add .w64) [25, 0], .pure (.const .w64 3#64) [],
   .pure (.bin .shl .w64) [28, 0], .pure (.bin .add .w64) [26, 0], .load .w64 0, .pure (.const .w64 0#64) [],
   .pure (.bin .or .w64) [0, 32], .pure (.const .w64 1#64) [], .pure (.bin .add .w64) [34, 0],
   .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 28], .pure (.const .w32 0x15#32) [], .pure (.zext .w32 .w64) [0]]
private def mkB43Term : Term :=
  .br 46 [40, 4, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 6, 8, 12, 2, 0]
private def mkB42Ops : List Op :=
  [.pure (.const .w64 4#64) [], .pure (.bin .sub .w64) [28, 0], .pure (.const .w64 0#64) [],
   .pure (.cmp .slt .w64) [1, 0], .pure (.cmp .eq .w64) [2, 1], .pure (.cmp .uge .w64) [32, 4],
   .pure (.ovf .subS .w64) [33, 5], .pure (.const .w64 0x1f8#64) [], .pure (.bin .add .w64) [27, 0],
   .pure (.const .w64 3#64) [], .pure (.bin .shl .w64) [11, 0], .pure (.bin .add .w64) [35, 0], .store .w64 0 12]
private def mkB42Term : Term :=
  .condBr 7 81 [40, 38, 37, 36, 35, 34, 33, 32, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14]
    43 [40, 39, 38, 37, 36, 35, 34, 33, 32, 3, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14]
private def mkB102Ops : List Op :=
  [.pure (.bin .mul .w64) [0, 19], .pure (.bin .add .w64) [26, 0], .pure (.const .w64 3#64) [],
   .pure (.bin .shl .w64) [3, 0], .pure (.bin .add .w64) [27, 0], .load .w64 0, .pure (.const .w64 0#64) [],
   .pure (.bin .or .w64) [0, 7], .pure (.const .w64 1#64) [], .pure (.bin .add .w64) [9, 0],
   .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 37], .pure (.const .w32 7#32) [], .pure (.zext .w32 .w64) [0]]
private def mkB102Term : Term :=
  .br 105 [41, 40, 39, 38, 37, 36, 35, 34, 6, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 4, 8, 12, 2, 0]
private def mkB101Ops : List Op :=
  [.pure (.const .w64 4#64) [], .pure (.bin .sub .w64) [2, 0], .pure (.const .w64 0#64) [],
   .pure (.cmp .slt .w64) [1, 0], .pure (.cmp .eq .w64) [2, 1], .pure (.cmp .uge .w64) [6, 4],
   .pure (.ovf .subS .w64) [7, 5], .pure (.const .w64 0xa8#64) [], .pure (.bin .add .w64) [36, 0],
   .pure (.const .w64 3#64) [], .pure (.bin .shl .w64) [31, 0], .pure (.bin .add .w64) [36, 0], .store .w64 0 12]
private def mkB101Term : Term :=
  .condBr 7 140 [41, 39, 38, 37, 36, 35, 34, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14]
    102 [41, 3, 39, 38, 37, 36, 35, 34, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13]

private theorem blk43_ok : ∃ blk, mlkemV5KyberKg_l1.blocks[43]? = some blk ∧ blk.ops = mkB43Ops ∧ blk.term = mkB43Term := ⟨_, rfl, rfl, rfl⟩
private theorem blk42_ok : ∃ blk, mlkemV5KyberKg_l1.blocks[42]? = some blk ∧ blk.ops = mkB42Ops ∧ blk.term = mkB42Term := ⟨_, rfl, rfl, rfl⟩
private theorem blk102_ok : ∃ blk, mlkemV5KyberKg_l1.blocks[102]? = some blk ∧ blk.ops = mkB102Ops ∧ blk.term = mkB102Term := ⟨_, rfl, rfl, rfl⟩
private theorem blk101_ok : ∃ blk, mlkemV5KyberKg_l1.blocks[101]? = some blk ∧ blk.ops = mkB101Ops ∧ blk.term = mkB101Term := ⟨_, rfl, rfl, rfl⟩

private theorem rejLane_readCnt {ab0 : BitVec 64} {stack : List (BitVec 8)} {s : Fin 4 → Nat}
    (lane : Fin 4) (hLen : stack.length = 25440) (hCnts : CountsAt25040 stack s) :
    (BufCell.init ab0 .full stack).read (ab0 + BitVec.ofNat 64 (25040 + 8 * lane.val)) .w64 =
      some (.int .w64 (BitVec.ofNat 64 (s lane))) := by
  rw [ProofLib.Core.V5.BufCell.read_init_at ab0 .full stack (25040 + 8 * lane.val) .w64
    (by rw [hLen]; decide) (by rw [hLen]; simp only [MemW.bytes]; omega)]
  simp only [MemW.bytes, hCnts lane, ProofLib.V4.Val.decodeLE_encodeLE (w := .w64) (v := .int .w64 (BitVec.ofNat 64 (s lane))) rfl]

private theorem rejLane_arith (ab0 : BitVec 64) (lane : Fin 4) :
    BitVec.ofNat 64 lane.val * 544#64 = BitVec.ofNat 64 (544 * lane.val) ∧
    ab0 + BitVec.ofNat 64 2384 + BitVec.ofNat 64 (544 * lane.val) = ab0 + BitVec.ofNat 64 (2384 + 544 * lane.val) ∧
    BitVec.ofNat 64 lane.val <<< ((3#64 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (8 * lane.val) ∧
    ab0 + BitVec.ofNat 64 25040 + BitVec.ofNat 64 (8 * lane.val) = ab0 + BitVec.ofNat 64 (25040 + 8 * lane.val) ∧
    BitVec.ofNat 64 lane.val + 1#64 = BitVec.ofNat 64 (lane.val + 1) ∧
    (BitVec.ofNat 64 (lane.val + 1) - 4#64 == 0#64) = decide (lane.val = 3) :=
  ⟨by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega,
   by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
   by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.shiftLeft_eq]; omega,
   by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
   by rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add],
   (by decide : ∀ lv : Fin 4, (BitVec.ofNat 64 (lv.val + 1) - 4#64 == 0#64) = decide (lv.val = 3)) lane⟩

private theorem rejLane_writeCnt {ab0 : BitVec 64} {stack stack1 : List (BitVec 8)}
    {s : Fin 4 → Nat} (lane : Fin 4) (cnt' : Nat)
    (hLen1 : stack1.length = 25440) (hCnts : CountsAt25040 stack s)
    (hPres1 : ∀ lo m, MlKemV5BufSim.disjointRange lo m (2384 + 544 * lane.val) 544 = true →
      (stack1.drop lo).take m = (stack.drop lo).take m) :
    let vCnt := Val.int .w64 (BitVec.ofNat 64 cnt')
    let stack2 := ProofLib.Core.V5.updateBytes stack1 (25040 + 8 * lane.val) (Val.encodeLE .w64 vCnt)
    (BufCell.init ab0 .full stack1).write (ab0 + BitVec.ofNat 64 (25040 + 8 * lane.val)) .w64 vCnt =
      some [.init ab0 .full stack2] ∧
    stack2.length = 25440 ∧
    CountsAt25040 stack2 (fun r => if r = lane then cnt' else s r) ∧
    (∀ lo m, MlKemV5BufSim.disjointRange lo m 2384 2176 = true →
      MlKemV5BufSim.disjointRange lo m 25040 32 = true →
      (stack2.drop lo).take m = (stack.drop lo).take m) := by
  intro vCnt stack2
  have hEncLen : (Val.encodeLE .w64 vCnt).length = 8 := Val.encodeLE_length .w64 vCnt
  have hCnts1 : CountsAt25040 stack1 s := fun r => by
    rw [hPres1 _ _ (by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq]; omega), hCnts r]
  refine ⟨ProofLib.Core.V5.BufCell.write_init_at ab0 stack1 (25040 + 8 * lane.val) .w64 vCnt
      (by rw [hLen1]; decide) (by rw [hLen1]; simp only [MemW.bytes]; omega),
    by rw [updateBytes_length_eq _ _ _ (by rw [hLen1, hEncLen]; omega), hLen1],
    countsAt25040_update hLen1 hCnts1 lane cnt', fun lo m hD1 hD2 => ?_⟩
  rw [updateBytes_slice_disjoint' stack1 (25040 + 8 * lane.val) lo m _ (by rw [hLen1, hEncLen]; omega)
    (by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq, hEncLen] at hD2 ⊢; omega)]
  exact hPres1 lo m (by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq] at hD1 ⊢; omega)

private theorem rej4Lanes_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {mTail : BufMem} {regs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {bid exitBid : BlockId} {entryArgs : Nat → List Val} {exitArgs : List Val} {sqzBase sqzStride : Nat}
    (hDisjSqz : ∀ r : Fin 4, MlKemV5BufSim.disjointRange (sqzBase + sqzStride * r.val) sqzStride 2384 2176 = true ∧
      MlKemV5BufSim.disjointRange (sqzBase + sqzStride * r.val) sqzStride 25040 32 = true)
    (hOne : ∀ (lane : Fin 4) {s : Fin 4 → Nat} {cands : List Nat} {stack : List (BitVec 8)},
      stack.length = 25440 → CountsAt25040 stack s → RejCntRaw cands (s lane) →
      (∀ cnt' stack', RejCntRaw (cands ++ CryptoGames.MLKEM.parseRej12Candidates ((stack.drop (sqzBase + sqzStride * lane.val)).take sqzStride)) cnt' →
        stack'.length = 25440 → CountsAt25040 stack' (fun r => if r = lane then cnt' else s r) →
        (∀ lo m, MlKemV5BufSim.disjointRange lo m 2384 2176 = true → MlKemV5BufSim.disjointRange lo m 25040 32 = true → (stack'.drop lo).take m = (stack.drop lo).take m) →
        if lane.val = 3 then Stop (.jump exitBid exitArgs regs) (.init (ab 0) .full stack' :: mTail)
        else BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop bid (entryArgs (lane.val + 1)) regs (.init (ab 0) .full stack' :: mTail) arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop bid (entryArgs lane.val) regs (.init (ab 0) .full stack :: mTail) arm64BufRawSem)
    {cands0 : Fin 4 → List Nat} {s0 : Fin 4 → Nat} {sqz : Fin 4 → List (BitVec 8)} {stack : List (BitVec 8)}
    (hLen : stack.length = 25440) (hCnts0 : CountsAt25040 stack s0) (hRaw0 : ∀ r : Fin 4, RejCntRaw (cands0 r) (s0 r))
    (hSqz : ∀ r : Fin 4, (stack.drop (sqzBase + sqzStride * r.val)).take sqzStride = sqz r)
    (hStop : ∀ (s : Fin 4 → Nat) (stack' : List (BitVec 8)), (∀ r : Fin 4, RejCntRaw (cands0 r ++ CryptoGames.MLKEM.parseRej12Candidates (sqz r)) (s r)) →
      stack'.length = 25440 → CountsAt25040 stack' s →
      (∀ lo m, MlKemV5BufSim.disjointRange lo m 2384 2176 = true → MlKemV5BufSim.disjointRange lo m 25040 32 = true → (stack'.drop lo).take m = (stack.drop lo).take m) →
      Stop (.jump exitBid exitArgs regs) (.init (ab 0) .full stack' :: mTail)) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop bid (entryArgs 0) regs (.init (ab 0) .full stack :: mTail) arm64BufRawSem := by
  refine hOne ⟨0, by omega⟩ hLen hCnts0 (hRaw0 ⟨0, by omega⟩) fun c0 stA hR0 hLenA hCA hPA => ?_
  dsimp only [show (0 : Nat) ≠ 3 by decide, ↓reduceIte]; rw [hSqz ⟨0, by omega⟩] at hR0
  refine hOne ⟨1, by omega⟩ hLenA hCA (by simpa using hRaw0 ⟨1, by omega⟩) fun c1 stB hR1 hLenB hCB hPB => ?_
  dsimp only [show (1 : Nat) ≠ 3 by decide, ↓reduceIte]; rw [hPA _ _ (hDisjSqz ⟨1, by omega⟩).1 (hDisjSqz ⟨1, by omega⟩).2, hSqz ⟨1, by omega⟩] at hR1
  refine hOne ⟨2, by omega⟩ hLenB hCB (by simpa using hRaw0 ⟨2, by omega⟩) fun c2 stC hR2 hLenC hCC hPC => ?_
  dsimp only [show (2 : Nat) ≠ 3 by decide, ↓reduceIte]
  rw [hPB _ _ (hDisjSqz ⟨2, by omega⟩).1 (hDisjSqz ⟨2, by omega⟩).2, hPA _ _ (hDisjSqz ⟨2, by omega⟩).1 (hDisjSqz ⟨2, by omega⟩).2, hSqz ⟨2, by omega⟩] at hR2
  refine hOne ⟨3, by omega⟩ hLenC hCC (by simpa using hRaw0 ⟨3, by omega⟩) fun c3 stD hR3 hLenD hCD hPD => ?_
  dsimp only [↓reduceIte]
  rw [hPC _ _ (hDisjSqz ⟨3, by omega⟩).1 (hDisjSqz ⟨3, by omega⟩).2, hPB _ _ (hDisjSqz ⟨3, by omega⟩).1 (hDisjSqz ⟨3, by omega⟩).2,
      hPA _ _ (hDisjSqz ⟨3, by omega⟩).1 (hDisjSqz ⟨3, by omega⟩).2, hSqz ⟨3, by omega⟩] at hR3
  exact hStop _ stD (fun ⟨r, hr⟩ => by interval_cases r <;> simpa using ‹_›) hLenD hCD (fun lo m h1 h2 => by rw [hPD lo m h1 h2, hPC lo m h1 h2, hPB lo m h1 h2, hPA lo m h1 h2])

private theorem rej1_oneLane_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {st0 st1 : Nat → KeccakState} {rcBase : BitVec 64} {c : Nat} {mTail : BufMem} {regs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    (lane : Fin 4) {s : Fin 4 → Nat} {cands : List Nat} {stack : List (BitVec 8)}
    (hLen : stack.length = 25440) (hCnts : CountsAt25040 stack s) (hRaw : RejCntRaw cands (s lane))
    (hCont : ∀ cnt' stack', RejCntRaw (cands ++ CryptoGames.MLKEM.parseRej12Candidates ((stack.drop (21072 + 504 * lane.val)).take 504)) cnt' →
      stack'.length = 25440 → CountsAt25040 stack' (fun r => if r = lane then cnt' else s r) →
      (∀ lo m, MlKemV5BufSim.disjointRange lo m 2384 2176 = true → MlKemV5BufSim.disjointRange lo m 25040 32 = true → (stack'.drop lo).take m = (stack.drop lo).take m) →
      if lane.val = 3 then Stop (.jump 81 (b81GArgs.map (GVal.eval st0 st1 (ab 0) rcBase c)) regs) (.init (ab 0) .full stack' :: mTail)
      else BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 43 ((b43GArgsAt (lane.val + 1)).map (GVal.eval st0 st1 (ab 0) rcBase c)) regs (.init (ab 0) .full stack' :: mTail) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 43 ((b43GArgsAt lane.val).map (GVal.eval st0 st1 (ab 0) rcBase c)) regs (.init (ab 0) .full stack :: mTail) arm64BufRawSem := by
  rcases blk43_ok with ⟨blk43, h43Blk, h43Ops, h43Term⟩; rcases blk42_ok with ⟨blk42, h42Blk, h42Ops, h42Term⟩
  rcases rejLane_arith (ab 0) lane with ⟨hMul, hSlotAdd, hShl3, hCntAdd, hLaneAdd1, hSub4⟩
  have hOr0 : ∀ x : BitVec 64, 0#64 ||| x = x := fun x => by simp
  refine ProofLib.Core.V5.BufReaches.step_blk_eq h43Blk (ops := blk43.ops.map .orig) (by simp only [promoteBlock, Mem2RegPlan.empty, promoteOps_nil_fields]) ?_
  rw [h43Ops, h43Term]
  simp only [b43GArgsAt, List.map, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, GVal.eval, mkB43Ops, mkB43Term,
    evalPromotedOps, evalPromotedTerm, envGetList, envGet, List.getD_cons_zero, List.getD_cons_succ, evalCorePureOp, ProofLib.V4.argAt,
    ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalBinOp, W.bits, hMul, hSlotAdd, hShl3, hCntAdd, hLaneAdd1, hOr0, ProofLib.V4.Val.as64]
  refine ProofLib.Core.V5.BufFuncMReaches.load_at (idx := 0) rfl (rejLane_readCnt lane hLen hCnts) ?_
  rw [show (0x15#32 : BitVec 32).zeroExtend 64 = BitVec.ofNat 64 21 by decide]
  let ev := GVal.eval st0 st1 (ab 0) rcBase c
  let carry := [ev .colPlus1, .int .w64 (BitVec.ofNat 64 (lane.val + 1)), ev (.spPtr 2384), ev .rcPtr, ev (.spPtr 25040), ev (.spPtr 23504),
    ev (.spPtr 23768), ev (.spPtr 25504), ev (.lane 5 22), ev (.spPtr (21072 + 504 * lane.val + 11)), ev (.const64 544#64), ev (.spPtr 23515),
    ev (.const64 256#64), ev (.lane 5 0), ev .col, ev (.lane 5 1), ev (.lane 5 2), ev (.lane 5 17), ev (.lane 5 16), ev (.lane 7 20),
    ev (.lane 5 12), ev (.lane 5 18), ev (.lane 7 6), ev (.lane 7 12), ev (.lane 7 19), ev (.lane 5 20), ev (.lane 7 13)]
  refine ProofLib.Core.V5.BufFuncMReaches.ret (rejChunkLoop_bufReaches checkRej1Ladder_ok blk46_ok blk44_ok blk45_ok (carry := carry) rfl
    (lane := lane.val) (slotBase := 2384 + 544 * lane.val) (by omega) 21 (by omega) (21072 + 504 * lane.val) cands (s lane) stack
    (by omega) (by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq]; omega) hRaw hLen fun cnt' stack1 hRaw' hLen1 hPres1 => ?_)
  refine ProofLib.Core.V5.BufReaches.step_blk_eq h42Blk (ops := blk42.ops.map .orig) (by simp only [promoteBlock, Mem2RegPlan.empty, promoteOps_nil_fields]) ?_
  rw [h42Ops, h42Term]
  have hAddSqzLane : ab 0 + BitVec.ofNat 64 (21072 + 504 * lane.val + 11) + 0x1f8#64 = ab 0 + BitVec.ofNat 64 (21072 + 504 * (lane.val + 1) + 11) := by
    rw [BitVec.add_assoc, show (0x1f8#64 : BitVec 64) = BitVec.ofNat 64 504 from rfl, ← BitVec.ofNat_add, show 21072 + 504 * lane.val + 11 + 504 = 21072 + 504 * (lane.val + 1) + 11 by omega]
  rcases rejLane_writeCnt (ab0 := ab 0) lane cnt' hLen1 hCnts hPres1 with ⟨hWr, hLen2, hCnts2, hPresAll⟩
  simp only [carry, ev, List.map, List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil, GVal.eval, mkB42Ops, mkB42Term,
    evalPromotedOps, evalPromotedTerm, envGetList, envGet, List.getD_cons_zero, List.getD_cons_succ, evalCorePureOp, ProofLib.V4.argAt,
    ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalBinOp, ProofLib.V4.evalCmpPred, W.bits, hAddSqzLane, hShl3, hCntAdd, hSub4, ProofLib.V4.Val.as64, ProofLib.V4.Val.asBool]
  refine ProofLib.Core.V5.BufFuncMReaches.store_at (idx := 0) rfl hWr ?_
  have hCont' := hCont cnt' _ hRaw' hLen2 hCnts2 hPresAll
  by_cases hL3 : lane.val = 3 <;> simp only [hL3, ↓reduceIte] at hCont' ⊢
  · exact ProofLib.Core.V5.BufFuncMReaches.ret (ProofLib.Core.V5.BufReaches.done _ _ _ _ hCont')
  · exact ProofLib.Core.V5.BufFuncMReaches.ret hCont'

private theorem rej1_b43_b81_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {st0 st1 : Nat → KeccakState} {rcBase : BitVec 64} {c : Nat} {mTail : BufMem} {regs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {sqz : Fin 4 → List (BitVec 8)} {stack : List (BitVec 8)}
    (hLen : stack.length = 25440) (hZero : (stack.drop 25040).take 32 = List.replicate 32 0#8)
    (hSqz : ∀ r : Fin 4, (stack.drop (21072 + 504 * r.val)).take 504 = sqz r)
    (hStop : ∀ (s : Fin 4 → Nat) (stack' : List (BitVec 8)), (∀ r : Fin 4, RejCntRaw (CryptoGames.MLKEM.parseRej12Candidates (sqz r)) (s r)) →
      stack'.length = 25440 → CountsAt25040 stack' s →
      (∀ lo m, MlKemV5BufSim.disjointRange lo m 2384 2176 = true → MlKemV5BufSim.disjointRange lo m 25040 32 = true → (stack'.drop lo).take m = (stack.drop lo).take m) →
      Stop (.jump 81 (b81GArgs.map (GVal.eval st0 st1 (ab 0) rcBase c)) regs) (.init (ab 0) .full stack' :: mTail)) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 43 (b43GArgs.map (GVal.eval st0 st1 (ab 0) rcBase c)) regs (.init (ab 0) .full stack :: mTail) arm64BufRawSem :=
  rej4Lanes_bufReaches (bid := 43) (exitBid := 81) (entryArgs := fun i => (b43GArgsAt i).map (GVal.eval st0 st1 (ab 0) rcBase c))
    (exitArgs := b81GArgs.map (GVal.eval st0 st1 (ab 0) rcBase c)) (sqzBase := 21072) (sqzStride := 504)
    (fun r => ⟨by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq]; omega, by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq]; omega⟩)
    (fun lane => rej1_oneLane_bufReaches lane) (cands0 := fun _ => []) hLen (countsAt25040_of_zero hZero)
    (fun _ => ⟨by omega, fun _ => rfl, fun h => by simp at h⟩) hSqz (fun s st hR => hStop s st (fun r => by simpa using hR r))

private theorem rej2_oneLane_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {st0 st1 : Nat → KeccakState} {rcBase : BitVec 64} {c : Nat} {mTail : BufMem} {regs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    (lane : Fin 4) {s : Fin 4 → Nat} {cands : List Nat} {stack : List (BitVec 8)}
    (hLen : stack.length = 25440) (hCnts : CountsAt25040 stack s) (hRaw : RejCntRaw cands (s lane))
    (hCont : ∀ cnt' stack', RejCntRaw (cands ++ CryptoGames.MLKEM.parseRej12Candidates ((stack.drop (23504 + 168 * lane.val)).take 168)) cnt' →
      stack'.length = 25440 → CountsAt25040 stack' (fun r => if r = lane then cnt' else s r) →
      (∀ lo m, MlKemV5BufSim.disjointRange lo m 2384 2176 = true → MlKemV5BufSim.disjointRange lo m 25040 32 = true → (stack'.drop lo).take m = (stack.drop lo).take m) →
      if lane.val = 3 then Stop (.jump 140 (b140GArgs.map (GVal.eval st0 st1 (ab 0) rcBase c)) regs) (.init (ab 0) .full stack' :: mTail)
      else BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 102 ((b102GArgsAt (lane.val + 1)).map (GVal.eval st0 st1 (ab 0) rcBase c)) regs (.init (ab 0) .full stack' :: mTail) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 102 ((b102GArgsAt lane.val).map (GVal.eval st0 st1 (ab 0) rcBase c)) regs (.init (ab 0) .full stack :: mTail) arm64BufRawSem := by
  rcases blk102_ok with ⟨blk102, h102Blk, h102Ops, h102Term⟩; rcases blk101_ok with ⟨blk101, h101Blk, h101Ops, h101Term⟩
  rcases rejLane_arith (ab 0) lane with ⟨hMul, hSlotAdd, hShl3, hCntAdd, hLaneAdd1, hSub4⟩
  have hOr0 : ∀ x : BitVec 64, 0#64 ||| x = x := fun x => by simp
  refine ProofLib.Core.V5.BufReaches.step_blk_eq h102Blk (ops := blk102.ops.map .orig) (by simp only [promoteBlock, Mem2RegPlan.empty, promoteOps_nil_fields]) ?_
  rw [h102Ops, h102Term]
  simp only [b102GArgsAt, List.map, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, GVal.eval, mkB102Ops, mkB102Term,
    evalPromotedOps, evalPromotedTerm, envGetList, envGet, List.getD_cons_zero, List.getD_cons_succ, evalCorePureOp, ProofLib.V4.argAt,
    ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalBinOp, W.bits, hMul, hSlotAdd, hShl3, hCntAdd, hLaneAdd1, hOr0, ProofLib.V4.Val.as64]
  refine ProofLib.Core.V5.BufFuncMReaches.load_at (idx := 0) rfl (rejLane_readCnt lane hLen hCnts) ?_
  rw [show (7#32 : BitVec 32).zeroExtend 64 = BitVec.ofNat 64 7 by decide]
  let ev := GVal.eval st0 st1 (ab 0) rcBase c
  let carry := [ev .colPlus1, ev (.spPtr (23504 + 168 * lane.val + 11)), ev (.spPtr 2384), ev .rcPtr, ev (.spPtr 25040), ev (.spPtr 23504),
    ev (.spPtr 23768), ev (.spPtr 25504), .int .w64 (BitVec.ofNat 64 lane.val), ev (.const64 544#64), ev (.spPtr 23515), ev (.const64 256#64),
    ev (.lane 3 15), ev .col, ev (.lane 3 14), ev (.lane 3 23), ev (.lane 3 18), ev (.lane 3 20), ev (.lane 3 19), ev (.lane 3 21),
    ev (.lane 3 16), ev (.lane 3 11), ev (.lane 3 6), ev (.lane 3 24), ev (.lane 3 12), ev (.lane 3 8), ev (.lane 3 0), ev (.lane 3 13)]
  refine ProofLib.Core.V5.BufFuncMReaches.ret (rejChunkLoop_bufReaches checkRej2Ladder_ok blk105_ok blk103_ok blk104_ok (carry := carry) rfl
    (lane := lane.val + 1) (slotBase := 2384 + 544 * lane.val) (by omega) 7 (by omega) (23504 + 168 * lane.val) cands (s lane) stack
    (by omega) (by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq]; omega) hRaw hLen fun cnt' stack1 hRaw' hLen1 hPres1 => ?_)
  refine ProofLib.Core.V5.BufReaches.step_blk_eq h101Blk (ops := blk101.ops.map .orig) (by simp only [promoteBlock, Mem2RegPlan.empty, promoteOps_nil_fields]) ?_
  rw [h101Ops, h101Term]
  have hAddSqzLane : ab 0 + BitVec.ofNat 64 (23504 + 168 * lane.val + 11) + 0xa8#64 = ab 0 + BitVec.ofNat 64 (23504 + 168 * (lane.val + 1) + 11) := by
    rw [BitVec.add_assoc, show (0xa8#64 : BitVec 64) = BitVec.ofNat 64 168 from rfl, ← BitVec.ofNat_add, show 23504 + 168 * lane.val + 11 + 168 = 23504 + 168 * (lane.val + 1) + 11 by omega]
  rcases rejLane_writeCnt (ab0 := ab 0) lane cnt' hLen1 hCnts hPres1 with ⟨hWr, hLen2, hCnts2, hPresAll⟩
  simp only [carry, ev, List.map, List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil, GVal.eval, mkB101Ops, mkB101Term,
    evalPromotedOps, evalPromotedTerm, envGetList, envGet, List.getD_cons_zero, List.getD_cons_succ, evalCorePureOp, ProofLib.V4.argAt,
    ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalBinOp, ProofLib.V4.evalCmpPred, W.bits, hAddSqzLane, hShl3, hCntAdd, hSub4, ProofLib.V4.Val.as64, ProofLib.V4.Val.asBool]
  refine ProofLib.Core.V5.BufFuncMReaches.store_at (idx := 0) rfl hWr ?_
  have hCont' := hCont cnt' _ hRaw' hLen2 hCnts2 hPresAll
  by_cases hL3 : lane.val = 3 <;> simp only [hL3, ↓reduceIte] at hCont' ⊢
  · exact ProofLib.Core.V5.BufFuncMReaches.ret (ProofLib.Core.V5.BufReaches.done _ _ _ _ hCont')
  · exact ProofLib.Core.V5.BufFuncMReaches.ret hCont'

private theorem rej2_b102_b140_bufReaches {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {st0 st1 : Nat → KeccakState} {rcBase : BitVec 64} {c : Nat} {mTail : BufMem} {regs : RegEnv} {Stop : StepOutcome → BufMem → Prop}
    {cands0 : Fin 4 → List Nat} {s0 : Fin 4 → Nat} {sqz : Fin 4 → List (BitVec 8)} {stack : List (BitVec 8)}
    (hLen : stack.length = 25440) (hCnts0 : CountsAt25040 stack s0) (hClamped0 : ∀ r : Fin 4, RejCntClamped (cands0 r) (s0 r))
    (hSqz : ∀ r : Fin 4, (stack.drop (23504 + 168 * r.val)).take 168 = sqz r)
    (hStop : ∀ (s : Fin 4 → Nat) (stack' : List (BitVec 8)), (∀ r : Fin 4, RejCntRaw (cands0 r ++ CryptoGames.MLKEM.parseRej12Candidates (sqz r)) (s r)) →
      stack'.length = 25440 → CountsAt25040 stack' s →
      (∀ lo m, MlKemV5BufSim.disjointRange lo m 2384 2176 = true → MlKemV5BufSim.disjointRange lo m 25040 32 = true → (stack'.drop lo).take m = (stack.drop lo).take m) →
      Stop (.jump 140 (b140GArgs.map (GVal.eval st0 st1 (ab 0) rcBase c)) regs) (.init (ab 0) .full stack' :: mTail)) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop 102 (b102GArgs.map (GVal.eval st0 st1 (ab 0) rcBase c)) regs (.init (ab 0) .full stack :: mTail) arm64BufRawSem :=
  rej4Lanes_bufReaches (bid := 102) (exitBid := 140) (entryArgs := fun i => (b102GArgsAt i).map (GVal.eval st0 st1 (ab 0) rcBase c))
    (exitArgs := b140GArgs.map (GVal.eval st0 st1 (ab 0) rcBase c)) (sqzBase := 23504) (sqzStride := 168)
    (fun r => ⟨by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq]; omega, by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq]; omega⟩)
    (fun lane => rej2_oneLane_bufReaches lane) hLen hCnts0 (fun r => rejCntRaw_of_clamped (hClamped0 r)) hSqz hStop

/-! ### Piece C: Unified Clamp1 (`b81..b87`) & Clamp2 (`b140..b143`) Symbolic Verifier -/

private def clamp256 (n : Nat) : Nat := min n 256

private theorem rejCntClamped_of_raw {cands : List Nat} {s : Nat} (h : RejCntRaw cands s) :
    RejCntClamped cands (clamp256 s) := by
  rcases h with ⟨_, hLt, hGe⟩; unfold RejCntClamped clamp256
  by_cases hc : cands.length < 256
  · rw [hLt hc]
  · have := hGe (by omega); omega

private def b88GArgsWith (t01 t23 : Nat) : List GVal :=
  [.colPlus1, .spPtr 2384, .rcPtr, .spPtr 25040, .spPtr 23504, .spPtr 23768, .spPtr 25504,
   .lane t01 22, .const64 544#64, .spPtr 23515, .const64 256#64, .lane t01 0, .col, .lane t01 9,
   .lane t01 1, .lane t01 8, .lane t23 14, .lane t01 24, .lane t01 13, .lane t01 2, .lane t01 17, .lane t01 16,
   .lane t23 20, .lane t01 7, .lane t23 22, .lane t01 11, .lane t01 12, .lane t01 18, .lane t01 21, .lane t23 6,
   .lane t23 21, .lane t23 12, .lane t01 4, .lane t01 10, .lane t01 23, .lane t23 19, .lane t01 20, .lane t23 13]

private def b144GArgs : List GVal :=
  [.colPlus1, .spPtr 2384, .rcPtr, .spPtr 25040, .spPtr 23768, .spPtr 25504, .const64 544#64, .col]

private inductive CVal where
  | gval (gv : GVal) | rawCnt (i : Fin 4) | clampedCnt (i : Fin 4)
  | subRaw255 (i : Fin 4) | eqRaw255 (i : Fin 4) | neRaw255 (i : Fin 4)
  | ugeRaw255 (i : Fin 4) | gt255Raw (i : Fin 4)
  | subClamped (i : Fin 4) (q : BitVec 64) | eqClamped255 (i : Fin 4) | neClamped255 (i : Fin 4)
  | ugeClamped255 (i : Fin 4) | ge256 (i : Fin 4) | lt256 (i : Fin 4) | dead
  deriving DecidableEq, Repr

private def CVal.eval (st0 st1 : Nat → KeccakState) (ab0 rcBase : BitVec 64) (c : Nat) (s : Fin 4 → Nat) : CVal → Val
  | .gval gv => gv.eval st0 st1 ab0 rcBase c
  | .rawCnt i => .int .w64 (BitVec.ofNat 64 (s i))
  | .clampedCnt i => .int .w64 (BitVec.ofNat 64 (clamp256 (s i)))
  | .subRaw255 i => .int .w64 (BitVec.ofNat 64 (s i) - 255#64)
  | .eqRaw255 i => .bool (BitVec.ofNat 64 (s i) - 255#64 == 0#64)
  | .neRaw255 i => .bool (!(BitVec.ofNat 64 (s i) - 255#64 == 0#64))
  | .ugeRaw255 i => .bool ((255#64).ule (BitVec.ofNat 64 (s i)))
  | .gt255Raw i => .bool (decide (255 < s i))
  | .subClamped i q => .int .w64 (BitVec.ofNat 64 (clamp256 (s i)) - q)
  | .eqClamped255 i => .bool (BitVec.ofNat 64 (clamp256 (s i)) - 255#64 == 0#64)
  | .neClamped255 i => .bool (!(BitVec.ofNat 64 (clamp256 (s i)) - 255#64 == 0#64))
  | .ugeClamped255 i => .bool ((255#64).ule (BitVec.ofNat 64 (clamp256 (s i))))
  | .ge256 i => .bool (decide (256 ≤ clamp256 (s i)))
  | .lt256 i => .bool (decide (clamp256 (s i) < 256))
  | .dead => .bool false

private def CVal.Matches (st0 st1 : Nat → KeccakState) (ab0 rcBase : BitVec 64) (c : Nat)
    (s : Fin 4 → Nat) (cv : CVal) (v : Val) : Prop :=
  match cv with | .dead => True | _ => v = cv.eval st0 st1 ab0 rcBase c s

private abbrev cEnvMatches (st0 st1 : Nat → KeccakState) (ab0 rcBase : BitVec 64) (c : Nat)
    (s : Fin 4 → Nat) := envRel (CVal.Matches st0 st1 ab0 rcBase c s)

private theorem cEnvMatches_of_gvals {st0 st1 ab0 rcBase c s} (gvs : List GVal) :
    cEnvMatches st0 st1 ab0 rcBase c s (gvs.map CVal.gval) (gvs.map (GVal.eval st0 st1 ab0 rcBase c)) := by
  induction gvs with | nil => trivial | cons _ _ ih => exact ⟨rfl, ih⟩

private theorem cEnvMatches_eq_gvals {st0 st1 ab0 rcBase c s} :
    ∀ {gvs : List GVal} {vs : List Val}, cEnvMatches st0 st1 ab0 rcBase c s (gvs.map CVal.gval) vs →
      vs = gvs.map (GVal.eval st0 st1 ab0 rcBase c)
  | [], [], _ => rfl
  | g :: gs, v :: vs, h => by
      have h1 : v = g.eval st0 st1 ab0 rcBase c := h.1
      rw [List.map_cons, h1, cEnvMatches_eq_gvals h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

private def countIdxOfOff (off : Nat) : Option (Fin 4) :=
  if off == 25040 then some ⟨0, by omega⟩ else if off == 25048 then some ⟨1, by omega⟩
  else if off == 25056 then some ⟨2, by omega⟩ else if off == 25064 then some ⟨3, by omega⟩ else none

private theorem countIdxOfOff_eq {off : Nat} {i : Fin 4} (h : countIdxOfOff off = some i) : off = 25040 + 8 * i.val := by
  unfold countIdxOfOff at h
  repeat (split at h; · (rename_i heq; simp only [beq_iff_eq] at heq; cases h; exact heq))
  cases h

private def stepClampPure (pop : CorePureOp) (cenv : List CVal) (av : List VarId) : Option CVal :=
  match pop, av with
  | .allocaAddr 0 (.ofNat off), [] => some (.gval (.spPtr off))
  | .const .w64 x, [] => some (.gval (.const64 x))
  | .bin .sub .w64, [a, b] => match cenv[a]?, cenv[b]? with
      | some (.rawCnt i), some (.gval (.const64 q)) => some (if q == 255#64 then .subRaw255 i else .dead)
      | some (.clampedCnt i), some (.gval (.const64 q)) => some (.subClamped i q)
      | _, _ => none
  | .cmp .slt .w64, [_, _] | .ovf .subS .w64, [_, _] => some .dead
  | .cmp .eq .w64, [a, b] => match cenv[a]?, cenv[b]? with
      | some (.subRaw255 i), some (.gval (.const64 z)) => if z == 0#64 then some (.eqRaw255 i) else none
      | some (.subClamped i q), some (.gval (.const64 z)) => if z == 0#64 then some (if q == 255#64 then .eqClamped255 i else .dead) else none
      | some .dead, some (.gval (.const64 z)) => if z == 0#64 then some .dead else none
      | _, _ => none
  | .cmp .uge .w64, [a, b] => match cenv[a]?, cenv[b]? with
      | some (.rawCnt i), some (.gval (.const64 q)) => if q == 255#64 then some (.ugeRaw255 i) else if q == 256#64 then some (.ge256 i) else none
      | some (.clampedCnt i), some (.gval (.const64 q)) => if q == 256#64 then some (.ge256 i) else if q == 255#64 then some (.ugeClamped255 i) else none
      | _, _ => none
  | .boolNot, [a] => match cenv[a]? with
      | some (.eqRaw255 i) => some (.neRaw255 i) | some (.eqClamped255 i) => some (.neClamped255 i)
      | some (.ge256 i) | some (.gt255Raw i) => some (.lt256 i) | some (.lt256 i) => some (.ge256 i) | _ => none
  | .boolAnd, [a, b] => match cenv[a]?, cenv[b]? with
      | some (.ugeRaw255 i), some (.neRaw255 j) => if i == j then some (.gt255Raw i) else none
      | some (.ugeClamped255 i), some (.neClamped255 j) => if i == j then some (.ge256 i) else none
      | _, _ => none
  | .select (.int .w64), [cVar, tVar, fVar] => match cenv[cVar]?, cenv[tVar]?, cenv[fVar]? with
      | some (.gt255Raw i), some (.gval (.const64 k)), some (.rawCnt j) => if k == 256#64 && i == j then some (.clampedCnt i) else none
      | _, _, _ => none
  | _, _ => none

private def stepClampOp (op : Op) (cenv : List CVal) (gstk : List (Nat × MemW × GVal))
    (stored : Fin 4 → Bool) : Option (List CVal × List (Nat × MemW × GVal) × (Fin 4 → Bool)) :=
  match op with
  | .pure pop av => (stepClampPure pop cenv av).map fun cv => (cv :: cenv, gstk, stored)
  | .isaRaw 0x0343 [a, b] => if a == b then (match cenv[a]? with | some (.gval (.lane t k)) => some (.gval (.lane t k) :: cenv, gstk, stored) | _ => none) else none
  | .load .w64 a => match cenv[a]? with | some (.gval (.spPtr off)) => (match countIdxOfOff off with | some i => if !(stored i) then some (.rawCnt i :: cenv, gstk, stored) else none | none => none) | _ => none
  | .load .w128 a => match cenv[a]? with | some (.gval (.spPtr off)) => (match gStackLookup off .w128 gstk with | some (.lane t l) => some (.gval (.lane t l) :: cenv, gstk, stored) | _ => none) | _ => none
  | .store .w64 a v => match cenv[a]?, cenv[v]? with | some (.gval (.spPtr off)), some (.clampedCnt i) => (match countIdxOfOff off with | some j => if i == j then some (cenv, gstk, fun r => if r == i then true else stored r) else none | none => none) | _, _ => none
  | .store .w128 a v => match cenv[a]?, cenv[v]? with | some (.gval (.spPtr off)), some (.gval (.lane t l)) => if 1040 ≤ off && off + 16 ≤ 2384 then some (cenv, gStackUpdate off .w128 (.lane t l) gstk, stored) else none | _, _ => none
  | _ => none

private def stepClampOps : List Op → List CVal → List (Nat × MemW × GVal) → (Fin 4 → Bool) →
    Option (List CVal × List (Nat × MemW × GVal) × (Fin 4 → Bool))
  | [], cenv, gstk, stored => some (cenv, gstk, stored)
  | op :: rest, cenv, gstk, stored => stepClampOp op cenv gstk stored >>= fun (c', g', s') => stepClampOps rest c' g' s'

private theorem clamp_gt255_iff {x : Nat} (hx : x ≤ 271) :
    ((255#64).ule (BitVec.ofNat 64 x) && !(BitVec.ofNat 64 x - 255#64 == 0#64)) = decide (255 < x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule_iff_le,
    BitVec.le_def, BitVec.toNat_ofNat, decide_eq_true_eq, Nat.mod_eq_of_lt (by omega : x < 2 ^ 64)]
  have hNe : (BitVec.ofNat 64 x - 255#64 ≠ 0#64) ↔ x ≠ 255 := by
    refine ⟨fun h hEq => by subst hEq; exact h (by decide), fun h hEq => ?_⟩
    have h1 : BitVec.ofNat 64 x = 255#64 := by rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 x) 255#64, hEq]; simp
    have h2 := congrArg BitVec.toNat h1; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x < 2 ^ 64)] at h2; omega
  rw [hNe]; show (255 ≤ x ∧ x ≠ 255) ↔ 255 < x; omega

private theorem stepClampPure_sound {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls rcBase : BitVec 64} {st0 st1 : Nat → KeccakState} {c : Nat} {s : Fin 4 → Nat} (hsLe : ∀ i : Fin 4, s i ≤ 271)
    {cenv : List CVal} {env : List Val} (hEnv : cEnvMatches st0 st1 (ab 0) rcBase c s cenv env)
    {pop : CorePureOp} {av : List VarId} {cv : CVal} (h : stepClampPure pop cenv av = some cv) :
    cv.Matches st0 st1 (ab 0) rcBase c s (evalCorePureOp symAddr ab tls pop (envGetList env av)) := by
  have hGet := fun i v (hi : cenv[i]? = some v) => envRel_get? hEnv hi
  cases pop with
  | allocaAddr aid off =>
    cases aid with | succ _ => cases h | zero =>
    cases off with | negSucc _ => cases h | ofNat _ =>
    rcases av with _ | _ <;> [ (cases h; simp [evalCorePureOp, CVal.Matches, CVal.eval, GVal.eval]); cases h ]
  | const w x =>
    cases w <;> try cases h
    rcases av with _ | _ <;> [ (cases h; rfl); cases h ]
  | bin bop w =>
    cases bop <;> try cases h
    cases w <;> try cases h
    rcases av with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [stepClampPure] at h; done)
    dsimp only [stepClampPure] at h
    cases ha : cenv[a]? with | none => simp [ha] at h | some va =>
    cases hb : cenv[b]? with | none => simp [ha, hb] at h | some vb =>
    simp only [ha, hb] at h
    cases va with
    | rawCnt i =>
      cases vb with
      | gval gv =>
        cases gv with
        | const64 q =>
          cases h; by_cases hQ : q = 255#64
          · subst hQ; have hMa := hGet a _ ha; have hMb := hGet b _ hb; dsimp only [CVal.Matches, CVal.eval, GVal.eval] at hMa hMb
            simp only [beq_self_eq_true, ↓reduceIte, evalCorePureOp, envGetList, List.map, hMa, hMb, ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalBinOp, CVal.Matches, CVal.eval]
          · simp [beq_false_of_ne hQ, CVal.Matches]
        | _ => simp at h
      | _ => simp at h
    | clampedCnt i =>
      cases vb with
      | gval gv =>
        cases gv with
        | const64 q =>
          cases h; have hMa := hGet a _ ha; have hMb := hGet b _ hb; dsimp only [CVal.Matches, CVal.eval, GVal.eval] at hMa hMb
          simp only [evalCorePureOp, envGetList, List.map, hMa, hMb, ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalBinOp, CVal.Matches, CVal.eval]
        | _ => simp at h
      | _ => simp at h
    | _ => simp at h
  | ovf op w =>
    cases op <;> try cases h
    cases w <;> try cases h
    rcases av with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> [simp [stepClampPure] at h; simp [stepClampPure] at h; (cases h; trivial); simp [stepClampPure] at h]
  | cmp pred w =>
    cases w <;> try (cases pred <;> simp [stepClampPure] at h; done)
    rcases av with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (cases pred <;> simp [stepClampPure] at h; done)
    cases pred with
      | slt => cases h; trivial
      | eq =>
        dsimp only [stepClampPure] at h
        cases ha : cenv[a]? with | none => simp [ha] at h | some va =>
        cases hb : cenv[b]? with | none => simp [ha, hb] at h | some vb =>
        simp only [ha, hb] at h
        cases vb with
        | gval gv =>
          cases gv with
          | const64 z =>
            cases va with
            | subRaw255 i =>
              dsimp only at h; split at h; swap; · cases h
              rename_i hz; simp only [beq_iff_eq] at hz; subst hz; cases h
              have hMa := hGet a _ ha; have hMb := hGet b _ hb; dsimp only [CVal.Matches, CVal.eval, GVal.eval] at hMa hMb
              simp only [evalCorePureOp, envGetList, List.map, hMa, hMb, ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalCmpPred, CVal.Matches, CVal.eval]
            | subClamped i q =>
              dsimp only at h; split at h; swap; · cases h
              rename_i hz; simp only [beq_iff_eq] at hz; subst hz; cases h
              by_cases hQ : q = 255#64
              · subst hQ; have hMa := hGet a _ ha; have hMb := hGet b _ hb; dsimp only [CVal.Matches, CVal.eval, GVal.eval] at hMa hMb
                simp only [beq_self_eq_true, ↓reduceIte, evalCorePureOp, envGetList, List.map, hMa, hMb, ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalCmpPred, CVal.Matches, CVal.eval]
              · simp [beq_false_of_ne hQ, CVal.Matches]
            | dead =>
              dsimp only at h; split at h; swap; · cases h
              cases h; trivial
            | _ => simp at h
          | _ => simp at h
        | _ => simp at h
      | uge =>
        dsimp only [stepClampPure] at h
        cases ha : cenv[a]? with | none => simp [ha] at h | some va =>
        cases hb : cenv[b]? with | none => simp [ha, hb] at h | some vb =>
        simp only [ha, hb] at h
        cases vb with
        | gval gv =>
          cases gv with
          | const64 q =>
            cases va with
            | rawCnt i =>
              have hMa := hGet a _ ha; have hMb := hGet b _ hb; dsimp only [CVal.Matches, CVal.eval, GVal.eval] at hMa hMb
              dsimp only at h; split at h
              · rename_i hQ; simp only [beq_iff_eq] at hQ; subst hQ; cases h
                simp only [evalCorePureOp, envGetList, List.map, hMa, hMb, ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalCmpPred, CVal.Matches, CVal.eval]
              · split at h; swap; · cases h
                rename_i hQ; simp only [beq_iff_eq] at hQ; subst hQ; cases h
                simp only [evalCorePureOp, envGetList, List.map, hMa, hMb, ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalCmpPred, CVal.Matches, CVal.eval]
                congr 1; apply Bool.eq_iff_iff.mpr; simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, decide_eq_true_eq]
                have := hsLe i; rw [Nat.mod_eq_of_lt (by omega : s i < 2 ^ 64)]; unfold clamp256; omega
            | clampedCnt i =>
              have hMa := hGet a _ ha; have hMb := hGet b _ hb; dsimp only [CVal.Matches, CVal.eval, GVal.eval] at hMa hMb
              dsimp only at h; split at h
              · rename_i hQ; simp only [beq_iff_eq] at hQ; subst hQ; cases h
                simp only [evalCorePureOp, envGetList, List.map, hMa, hMb, ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalCmpPred, CVal.Matches, CVal.eval]
                congr 1; apply Bool.eq_iff_iff.mpr; simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, decide_eq_true_eq]
                have : clamp256 (s i) ≤ 256 := Nat.min_le_right _ _; rw [Nat.mod_eq_of_lt (by omega : clamp256 (s i) < 2 ^ 64)]
              · split at h; swap; · cases h
                rename_i hQ; simp only [beq_iff_eq] at hQ; subst hQ; cases h
                simp only [evalCorePureOp, envGetList, List.map, hMa, hMb, ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalCmpPred, CVal.Matches, CVal.eval]
            | _ => simp at h
          | _ => simp at h
        | _ => simp at h
      | _ => cases h
  | boolNot =>
    rcases av with _ | ⟨a, _ | _⟩ <;> try (simp [stepClampPure] at h; done)
    dsimp only [stepClampPure] at h; cases ha : cenv[a]? with | none => simp [ha] at h | some va =>
    simp only [ha] at h
    cases va with
    | eqRaw255 i | eqClamped255 i =>
      cases h; have hMa := hGet a _ ha; dsimp only [CVal.Matches, CVal.eval] at hMa
      simp only [evalCorePureOp, envGetList, List.map, hMa, ProofLib.V4.argAt, List.getD_cons_zero, ProofLib.V4.Val.asBool, CVal.Matches, CVal.eval]
    | gt255Raw i =>
      cases h; have hMa := hGet a _ ha; dsimp only [CVal.Matches, CVal.eval] at hMa
      simp only [evalCorePureOp, envGetList, List.map, hMa, ProofLib.V4.argAt, List.getD_cons_zero, ProofLib.V4.Val.asBool, CVal.Matches, CVal.eval]
      congr 1; unfold clamp256; by_cases hl : min (s i) 256 < 256 <;> simp [hl, show (255 < s i) ↔ ¬(min (s i) 256 < 256) by omega]
    | ge256 i | lt256 i =>
      cases h; have hMa := hGet a _ ha; dsimp only [CVal.Matches, CVal.eval] at hMa
      simp only [evalCorePureOp, envGetList, List.map, hMa, ProofLib.V4.argAt, List.getD_cons_zero, ProofLib.V4.Val.asBool, CVal.Matches, CVal.eval]
      congr 1; by_cases hl : clamp256 (s i) < 256 <;> simp [hl, show (256 ≤ clamp256 (s i)) ↔ ¬(clamp256 (s i) < 256) by omega]
    | _ => simp at h
  | boolAnd =>
    rcases av with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [stepClampPure] at h; done)
    dsimp only [stepClampPure] at h
    cases ha : cenv[a]? with | none => simp [ha] at h | some va =>
    cases hb : cenv[b]? with | none => simp [ha, hb] at h | some vb =>
    simp only [ha, hb] at h
    cases va with
    | ugeRaw255 i =>
      cases vb with
      | neRaw255 j =>
        dsimp only at h; split at h; swap; · cases h
        rename_i hEq; simp only [beq_iff_eq] at hEq; subst hEq; cases h
        have hMa := hGet a _ ha; have hMb := hGet b _ hb; dsimp only [CVal.Matches, CVal.eval] at hMa hMb
        simp only [evalCorePureOp, envGetList, List.map, hMa, hMb, ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ProofLib.V4.Val.asBool, CVal.Matches, CVal.eval]
        congr 1; exact clamp_gt255_iff (hsLe i)
      | _ => simp at h
    | ugeClamped255 i =>
      cases vb with
      | neClamped255 j =>
        dsimp only at h; split at h; swap; · cases h
        rename_i hEq; simp only [beq_iff_eq] at hEq; subst hEq; cases h
        have hMa := hGet a _ ha; have hMb := hGet b _ hb; dsimp only [CVal.Matches, CVal.eval] at hMa hMb
        simp only [evalCorePureOp, envGetList, List.map, hMa, hMb, ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ProofLib.V4.Val.asBool, CVal.Matches, CVal.eval]
        congr 1; unfold clamp256; rw [clamp_gt255_iff (Nat.le_trans (Nat.min_le_right _ _) (by omega))]
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
      | _ => simp at h
    | _ => simp at h
  | select ty =>
    cases ty <;> try cases h
    rename_i w; cases w <;> try cases h
    rcases av with _ | ⟨cVar, _ | ⟨tVar, _ | ⟨fVar, _ | _⟩⟩⟩ <;> try (simp [stepClampPure] at h; done)
    dsimp only [stepClampPure] at h
    cases hc : cenv[cVar]? with | none => simp [hc] at h | some vc =>
    cases ht : cenv[tVar]? with | none => simp [hc, ht] at h | some vt =>
    cases hf : cenv[fVar]? with | none => simp [hc, ht, hf] at h | some vf =>
    simp only [hc, ht, hf] at h
    cases vc with
    | gt255Raw i =>
      cases vt with
      | gval gv =>
        cases gv with
        | const64 k =>
          cases vf with
          | rawCnt j =>
            dsimp only at h; split at h; swap; · cases h
            rename_i hEq; simp only [Bool.and_eq_true, beq_iff_eq] at hEq; rcases hEq with ⟨rfl, rfl⟩; cases h
            have hMc := hGet cVar _ hc; have hMt := hGet tVar _ ht; have hMf := hGet fVar _ hf
            dsimp only [CVal.Matches, CVal.eval, GVal.eval] at hMc hMt hMf
            simp only [evalCorePureOp, envGetList, List.map, hMc, hMt, hMf, ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ProofLib.V4.Val.asBool, CVal.Matches, CVal.eval]
            rw [show clamp256 (s i) = if 255 < s i then 256 else s i by unfold clamp256; rw [Nat.min_def]; split <;> split <;> omega]
            by_cases hGt : 255 < s i <;> simp [hGt]
          | _ => simp at h
        | _ => simp at h
      | _ => simp at h
    | _ => simp at h
  | _ => cases h

private theorem bufFuncMReaches_of_stepClampOps {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {st0 st1 : Nat → KeccakState} {rcBase : BitVec 64} {c : Nat} {s : Fin 4 → Nat} (hsLe : ∀ i : Fin 4, s i ≤ 271)
    {mTail : BufMem} {regs : RegEnv} {k : List Val → RegEnv → ProofLib.Core.V5.FuncM α}
    {ops : List Op} {cenv cenv' : List CVal} {env : List Val} {gstk gstk' : List (Nat × MemW × GVal)} {stored stored' : Fin 4 → Bool} {stack : List (BitVec 8)}
    (hStep : stepClampOps ops cenv gstk stored = some (cenv', gstk', stored')) (hEnv : cEnvMatches st0 st1 (ab 0) rcBase c s cenv env)
    (hGStk : GStackMatches st0 st1 (ab 0) rcBase c gstk stack) (hGStkDisj : ∀ e ∈ gstk, MlKemV5BufSim.disjointRange e.1 e.2.1.bytes 25040 32 = true)
    (hCnts : CountsAt25040 stack (fun i => if stored i then clamp256 (s i) else s i)) {Q : α → BufMem → Prop}
    (hCont : ∀ env' stack', cEnvMatches st0 st1 (ab 0) rcBase c s cenv' env' → GStackMatches st0 st1 (ab 0) rcBase c gstk' stack' →
      (∀ e ∈ gstk', MlKemV5BufSim.disjointRange e.1 e.2.1.bytes 25040 32 = true) → CountsAt25040 stack' (fun i => if stored' i then clamp256 (s i) else s i) →
      (∀ lo m, MlKemV5BufSim.disjointRange lo m 1040 1344 = true → MlKemV5BufSim.disjointRange lo m 25040 32 = true → (stack'.drop lo).take m = (stack.drop lo).take m) →
      BufFuncMReaches (.init (ab 0) .full stack' :: mTail) (k env' regs) Q arm64BufRawSem) :
    BufFuncMReaches (.init (ab 0) .full stack :: mTail) (evalPromotedOps symAddr ab tls (ops.map .orig) env regs k) Q arm64BufRawSem := by
  induction ops generalizing cenv env gstk stored stack with
  | nil => cases hStep; exact hCont env stack hEnv hGStk hGStkDisj hCnts (fun _ _ _ _ => rfl)
  | cons op rest ih =>
    simp only [stepClampOps, Option.bind_eq_bind] at hStep
    cases h1 : stepClampOp op cenv gstk stored with
    | none => rw [h1] at hStep; cases hStep
    | some p =>
      rcases p with ⟨cenv1, gstk1, stored1⟩; rw [h1] at hStep
      have hGet := fun i cv (h : cenv[i]? = some cv) => envRel_get? hEnv h
      cases op with
      | pure pop av =>
        simp only [stepClampOp, Option.map_eq_some_iff, Prod.mk.injEq] at h1; rcases h1 with ⟨cv, hP, rfl, rfl, rfl⟩
        simp only [List.map_cons, evalPromotedOps]; exact ih hStep ⟨stepClampPure_sound hsLe hEnv hP, hEnv⟩ hGStk hGStkDisj hCnts hCont
      | isaRaw tag av =>
        by_cases hTag : tag = 0x0343; swap; · simp [stepClampOp, hTag] at h1
        subst hTag
        match av, h1 with
        | [a, b], h1 =>
          simp only [stepClampOp] at h1; split at h1; swap; · cases h1
          rename_i hAb; simp only [beq_iff_eq] at hAb; subst hAb
          split at h1; swap; · cases h1
          rename_i t l hA; cases h1
          have hMa := hGet a (.gval (.lane t l)) hA; dsimp only [CVal.Matches, CVal.eval, GVal.eval] at hMa; simp only [List.map_cons, evalPromotedOps]
          rcases MlKemV5BufSim.evalMlKemRaw_sound 0x0343 [.v128 (dualLane (st0 t) (st1 t) l), .v128 (dualLane (st0 t) (st1 t) l)]
            [.v128 (dualLane (st0 t) (st1 t) l)] (by simp [MlKemV5BufSim.evalMlKemRaw, BitVec.or_self]) with ⟨_, _, _, hTab, hDet⟩
          exact ProofLib.Core.V5.BufFuncMReaches.isaRaw_det1 (raw := arm64BufRawSem) hTab
            (fun outs' ⟨cfg, hRel⟩ => by simp only [List.map, hMa] at hRel; exact hDet cfg outs' hRel) (ih hStep ⟨rfl, hEnv⟩ hGStk hGStkDisj hCnts hCont)
        | [], h1 | [_], h1 | _ :: _ :: _ :: _, h1 => simp [stepClampOp] at h1
      | load w a =>
        cases w with
        | w64 =>
          simp only [stepClampOp] at h1; split at h1; swap; · cases h1
          rename_i off hA; split at h1; swap; · cases h1
          rename_i i hIdx; split at h1; swap; · cases h1
          rename_i hNotSt; cases h1
          have hOffEq := countIdxOfOff_eq hIdx; subst hOffEq
          have hMa := hGet a (.gval (.spPtr (25040 + 8 * i.val))) hA; dsimp only [CVal.Matches, CVal.eval, GVal.eval] at hMa
          have hRd : (BufCell.init (ab 0) .full stack).read (ab 0 + BitVec.ofNat 64 (25040 + 8 * i.val)) .w64 = some (.int .w64 (BitVec.ofNat 64 (s i))) := by
            rw [ProofLib.Core.V5.BufCell.read_init_at (ab 0) .full stack (25040 + 8 * i.val) .w64 (by rw [hGStk.1]; decide) (by rw [hGStk.1]; simp only [MemW.bytes]; omega)]
            congr 1; have hC := hCnts i; simp only [Bool.not_eq_true'] at hNotSt; simp only [hNotSt, Bool.false_eq_true, ↓reduceIte] at hC
            simp only [MemW.bytes]; rw [hC, ProofLib.V4.Val.decodeLE_encodeLE (w := .w64) (v := .int .w64 (BitVec.ofNat 64 (s i))) rfl]
          simp only [List.map_cons, evalPromotedOps, show (envGet env a).as64 = ab 0 + BitVec.ofNat 64 (25040 + 8 * i.val) by rw [hMa]]
          exact ProofLib.Core.V5.BufFuncMReaches.load_at (idx := 0) rfl hRd (ih hStep ⟨rfl, hEnv⟩ hGStk hGStkDisj hCnts hCont)
        | w128 =>
          simp only [stepClampOp] at h1; split at h1; swap; · cases h1
          rename_i off hA; split at h1; swap; · cases h1
          rename_i t l hFind; cases h1
          have hMa := hGet a (.gval (.spPtr off)) hA; dsimp only [CVal.Matches, CVal.eval, GVal.eval] at hMa
          rcases hGStk.2 (off, .w128, .lane t l) (gStackLookup_mem hFind) with ⟨hBnd, v, hMv, hTy, hSl⟩
          have hRd : (BufCell.init (ab 0) .full stack).read (ab 0 + BitVec.ofNat 64 off) .w128 = some v := by
            rw [ProofLib.Core.V5.BufCell.read_init_at (ab 0) .full stack off .w128 (by rw [hGStk.1]; decide) (by rw [hGStk.1]; exact hBnd), hSl, ProofLib.V4.Val.decodeLE_encodeLE .w128 hTy]
          simp only [List.map_cons, evalPromotedOps, show (envGet env a).as64 = ab 0 + BitVec.ofNat 64 off by rw [hMa]]
          exact ProofLib.Core.V5.BufFuncMReaches.load_at (idx := 0) rfl hRd (ih hStep ⟨hMv, hEnv⟩ hGStk hGStkDisj hCnts hCont)
        | _ => simp [stepClampOp] at h1
      | store w a v =>
        cases w with
        | w64 =>
          simp only [stepClampOp] at h1; split at h1; swap; · cases h1
          rename_i off i hA hV; split at h1; swap; · cases h1
          rename_i j hIdx; split at h1; swap; · cases h1
          rename_i hEq; simp only [beq_iff_eq] at hEq; subst hEq; cases h1
          have hOffEq := countIdxOfOff_eq hIdx; subst hOffEq
          have hMa := hGet a (.gval (.spPtr (25040 + 8 * i.val))) hA; have hMv := hGet v (.clampedCnt i) hV; dsimp only [CVal.Matches, CVal.eval, GVal.eval] at hMa hMv
          set val := Val.int .w64 (BitVec.ofNat 64 (clamp256 (s i))); set stack1 := ProofLib.Core.V5.updateBytes stack (25040 + 8 * i.val) (Val.encodeLE .w64 val)
          have hEncLen : (Val.encodeLE .w64 val).length = 8 := Val.encodeLE_length .w64 val
          have hWr := ProofLib.Core.V5.BufCell.write_init_at (ab 0) stack (25040 + 8 * i.val) .w64 val (by rw [hGStk.1]; decide) (by rw [hGStk.1]; simp only [MemW.bytes]; omega)
          have hLen1 : stack1.length = 25440 := by rw [updateBytes_length (by rw [hGStk.1, hEncLen]; omega), hGStk.1]
          have hPres1 : ∀ lo m, MlKemV5BufSim.disjointRange lo m 25040 32 = true → (stack1.drop lo).take m = (stack.drop lo).take m := fun lo m hD =>
            updateBytes_slice_disjoint' stack (25040 + 8 * i.val) lo m _ (by rw [hGStk.1, hEncLen]; omega) (by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq, hEncLen] at hD ⊢; omega)
          have hCnts1 : CountsAt25040 stack1 (fun r => if (if r == i then true else stored r) then clamp256 (s r) else s r) := fun r => by
            have hr := countsAt25040_update hGStk.1 hCnts i (clamp256 (s i)) r
            by_cases hri : r = i
            · subst hri; simpa using hr
            · simpa [hri, beq_false_of_ne hri] using hr
          simp only [List.map_cons, evalPromotedOps, show (envGet env a).as64 = ab 0 + BitVec.ofNat 64 (25040 + 8 * i.val) by rw [hMa], hMv]
          exact ProofLib.Core.V5.BufFuncMReaches.store_at (idx := 0) rfl hWr (ih hStep hEnv
            ⟨hLen1, fun e he => let ⟨hB, ev, hEv, hT, hS⟩ := hGStk.2 e he; ⟨hB, ev, hEv, hT, by rw [hPres1 _ _ (hGStkDisj e he), hS]⟩⟩ hGStkDisj hCnts1
            fun env' stack' hE' hG' hGD' hC' hP' => hCont env' stack' hE' hG' hGD' hC' (fun lo m h1 h2 => by rw [hP' lo m h1 h2, hPres1 lo m h2]))
        | w128 =>
          simp only [stepClampOp] at h1; split at h1; swap; · cases h1
          rename_i off t l hA hV; split at h1; swap; · cases h1
          rename_i hRng; cases h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at hRng
          have hMa := hGet a (.gval (.spPtr off)) hA; have hMv := hGet v (.gval (.lane t l)) hV; dsimp only [CVal.Matches, CVal.eval, GVal.eval] at hMa hMv
          set val := Val.v128 (dualLane (st0 t) (st1 t) l); set stack1 := ProofLib.Core.V5.updateBytes stack off (Val.encodeLE .w128 val)
          have hEncLen : (Val.encodeLE .w128 val).length = 16 := Val.encodeLE_length .w128 val
          have hWr := ProofLib.Core.V5.BufCell.write_init_at (ab 0) stack off .w128 val (by rw [hGStk.1]; decide) (by rw [hGStk.1]; simp only [MemW.bytes]; omega)
          have hLen1 : stack1.length = 25440 := by rw [updateBytes_length (by rw [hGStk.1, hEncLen]; omega), hGStk.1]
          have hPres1 : ∀ lo m, MlKemV5BufSim.disjointRange lo m 1040 1344 = true → (stack1.drop lo).take m = (stack.drop lo).take m := fun lo m hD =>
            updateBytes_slice_disjoint' stack off lo m _ (by rw [hGStk.1, hEncLen]; omega) (by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq, hEncLen] at hD ⊢; omega)
          have hGStk1 : GStackMatches st0 st1 (ab 0) rcBase c (gStackUpdate off .w128 (.lane t l) gstk) stack1 := by
            refine ⟨hLen1, fun e he => ?_⟩; simp only [gStackUpdate, List.mem_cons, List.mem_filter] at he
            rcases he with rfl | ⟨heOld, hDisj⟩
            · exact ⟨by simp only [MemW.bytes]; omega, val, rfl, rfl, by simpa only [MemW.bytes, hEncLen] using updateBytes_slice_eq' stack off (Val.encodeLE .w128 val) (by rw [hGStk.1, hEncLen]; omega)⟩
            · have ⟨hBnd, ev, hEv, hETy, hSl⟩ := hGStk.2 e heOld
              exact ⟨hBnd, ev, hEv, hETy, by rw [updateBytes_slice_disjoint' stack off e.1 e.2.1.bytes _ (by rw [hGStk.1, hEncLen]; omega) (by rw [hEncLen]; exact disjointRange_symm hDisj), hSl]⟩
          simp only [List.map_cons, evalPromotedOps, show (envGet env a).as64 = ab 0 + BitVec.ofNat 64 off by rw [hMa], hMv]
          exact ProofLib.Core.V5.BufFuncMReaches.store_at (idx := 0) rfl hWr (ih hStep hEnv hGStk1
            (fun e he => by
              simp only [gStackUpdate, List.mem_cons, List.mem_filter] at he
              rcases he with rfl | ⟨heOld, _⟩
              · simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq, MemW.bytes]; omega
              · exact hGStkDisj e heOld)
            (fun r => by rw [hPres1 _ _ (by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq]; omega), hCnts r])
            fun env' stack' hE' hG' hGD' hC' hP' => hCont env' stack' hE' hG' hGD' hC' (fun lo m h1 h2 => by rw [hP' lo m h1 h2, hPres1 lo m h1]))
        | _ => simp [stepClampOp] at h1
      | _ => simp [stepClampOp] at h1

private def all4True (f : Fin 4 → Bool) : Bool :=
  f ⟨0, by omega⟩ && f ⟨1, by omega⟩ && f ⟨2, by omega⟩ && f ⟨3, by omega⟩

private def checkClampGraph (t01 t23 : Nat) :
    Nat → BlockId → List CVal → List (Nat × MemW × GVal) → (Fin 4 → Bool) → (Fin 4 → Bool) → Bool → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, bid, inArgs, gstk, stored, checkedGe, sawLt =>
      if bid == 88 then sawLt && all4True stored && (inArgs == (b88GArgsWith t01 t23).map CVal.gval) && ((refillCoreSpills t01 t23).all fun e => gstk.any (· == e))
      else if bid == 144 then all4True stored && all4True checkedGe && (inArgs == b144GArgs.map CVal.gval) && ((refillCoreSpills t01 t23).all fun e => gstk.any (· == e))
      else match mlkemV5KyberKg_l1.blocks[bid]? with
        | none => false
        | some blk => match stepClampOps blk.ops inArgs.reverse gstk stored with
            | none => false
            | some (cenv', gstk', stored') => match blk.term with
                | .br nb av => match av.mapM (fun i => cenv'[i]?) with | none => false | some outArgs => checkClampGraph t01 t23 fuel nb outArgs gstk' stored' checkedGe sawLt
                | .condBr c tBlk tAv fBlk fAv => match cenv'[c]?, tAv.mapM (fun i => cenv'[i]?), fAv.mapM (fun i => cenv'[i]?) with
                    | some (.lt256 idx), some tA, some fA =>
                        checkClampGraph t01 t23 fuel tBlk tA gstk' stored' checkedGe true &&
                        checkClampGraph t01 t23 fuel fBlk fA gstk' stored' (fun r => if r == idx then true else checkedGe r) sawLt
                    | some (.ge256 idx), some tA, some fA | some (.gt255Raw idx), some tA, some fA =>
                        checkClampGraph t01 t23 fuel tBlk tA gstk' stored' (fun r => if r == idx then true else checkedGe r) sawLt &&
                        checkClampGraph t01 t23 fuel fBlk fA gstk' stored' checkedGe true
                    | _, _, _ => false
                | _ => false

private def clamp1InitSpills : List (Nat × MemW × GVal) := refillCoreSpills 5 7 ++ clamp1ExtraSpills 5 7
private def clamp2InitSpills : List (Nat × MemW × GVal) :=
  refillB102Spills 2 3 ++ [(2048, .w128, .lane 2 1), (2352, .w128, .lane 2 2), (2368, .w128, .lane 2 4)]

private theorem checkClamp1_ok :
    checkClampGraph 5 7 7 81 (b81GArgs.map CVal.gval) clamp1InitSpills (fun _ => false) (fun _ => false) false = true := rfl
private theorem checkClamp2_ok :
    checkClampGraph 2 3 7 140 (b140GArgs.map CVal.gval) clamp2InitSpills (fun _ => false) (fun _ => false) false = true := rfl

private theorem gStackMatches_of_any {st0 st1 ab0 rcBase c} {sub sup : List (Nat × MemW × GVal)} {stack : List (BitVec 8)}
    (hSub : (sub.all fun e => sup.any (· == e)) = true) (hSup : GStackMatches st0 st1 ab0 rcBase c sup stack) :
    GStackMatches st0 st1 ab0 rcBase c sub stack := ⟨hSup.1, fun e he => by
  rcases List.any_eq_true.mp (List.all_eq_true.mp hSub e he) with ⟨e', he', hEq⟩
  simp only [beq_iff_eq] at hEq; subst hEq; exact hSup.2 e' he'⟩

private theorem all4True_iff {f : Fin 4 → Bool} : all4True f = true ↔ ∀ i : Fin 4, f i = true := by
  unfold all4True; refine ⟨fun h ⟨i, hi⟩ => ?_, fun h => by simp only [Bool.and_eq_true]; exact ⟨⟨⟨h ⟨0, by omega⟩, h ⟨1, by omega⟩⟩, h ⟨2, by omega⟩⟩, h ⟨3, by omega⟩⟩⟩
  simp only [Bool.and_eq_true] at h; interval_cases i <;> [exact h.1.1.1; exact h.1.1.2; exact h.1.2; exact h.2]

private theorem clampGraph_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {st0 st1 : Nat → KeccakState} {rcBase : BitVec 64} {c : Nat}
    {s : Fin 4 → Nat} (hsLe : ∀ i : Fin 4, s i ≤ 271)
    {t01 t23 : Nat} {mTail : BufMem} {regs : RegEnv} {Stop : StepOutcome → BufMem → Prop} :
    ∀ (fuel : Nat) (bid : BlockId) (inArgs : List CVal) (args : List Val)
      (gstk : List (Nat × MemW × GVal)) (stored checkedGe : Fin 4 → Bool) (sawLt : Bool) (stack : List (BitVec 8)),
      checkClampGraph t01 t23 fuel bid inArgs gstk stored checkedGe sawLt = true →
      (sawLt = true → ∃ i : Fin 4, s i < 256) → (∀ i : Fin 4, checkedGe i = true → 256 ≤ s i) →
      cEnvMatches st0 st1 (ab 0) rcBase c s inArgs args →
      GStackMatches st0 st1 (ab 0) rcBase c gstk stack →
      (∀ e ∈ gstk, MlKemV5BufSim.disjointRange e.1 e.2.1.bytes 25040 32 = true) →
      CountsAt25040 stack (fun i => if stored i then clamp256 (s i) else s i) →
      (∀ stack', (∃ i : Fin 4, s i < 256) → GStackMatches st0 st1 (ab 0) rcBase c (refillCoreSpills t01 t23) stack' →
        CountsAt25040 stack' (fun i => clamp256 (s i)) →
        (∀ lo m, MlKemV5BufSim.disjointRange lo m 1040 1344 = true → MlKemV5BufSim.disjointRange lo m 25040 32 = true → (stack'.drop lo).take m = (stack.drop lo).take m) →
        Stop (.jump 88 ((b88GArgsWith t01 t23).map (GVal.eval st0 st1 (ab 0) rcBase c)) regs) (.init (ab 0) .full stack' :: mTail)) →
      (∀ stack', (∀ i : Fin 4, 256 ≤ s i) → GStackMatches st0 st1 (ab 0) rcBase c (refillCoreSpills t01 t23) stack' →
        CountsAt25040 stack' (fun i => clamp256 (s i)) →
        (∀ lo m, MlKemV5BufSim.disjointRange lo m 1040 1344 = true → MlKemV5BufSim.disjointRange lo m 25040 32 = true → (stack'.drop lo).take m = (stack.drop lo).take m) →
        Stop (.jump 144 (b144GArgs.map (GVal.eval st0 st1 (ab 0) rcBase c)) regs) (.init (ab 0) .full stack' :: mTail)) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) symAddr ab tls Stop
        bid args regs (.init (ab 0) .full stack :: mTail) arm64BufRawSem := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ hChk; cases hChk
  | succ fuel ih =>
    intro bid inArgs args gstk stored checkedGe sawLt stack hChk hLtImp hGeImp hEnv hGStk hGDisj hCnts hStop88 hStop144
    unfold checkClampGraph at hChk
    split at hChk
    · rename_i hB88; simp only [beq_iff_eq] at hB88; subst hB88
      simp only [Bool.and_eq_true, beq_iff_eq] at hChk; rcases hChk with ⟨⟨⟨hSaw, hAllSt⟩, rfl⟩, hSub⟩
      have hCntsAll : CountsAt25040 stack (fun i => clamp256 (s i)) := fun i => by have h := hCnts i; dsimp only at h; rw [all4True_iff.mp hAllSt i] at h; simpa using h
      rw [cEnvMatches_eq_gvals hEnv]
      exact ProofLib.Core.V5.BufReaches.done _ _ _ _ (hStop88 stack (hLtImp hSaw) (gStackMatches_of_any hSub hGStk) hCntsAll (fun _ _ _ _ => rfl))
    · split at hChk
      · rename_i hB144; simp only [beq_iff_eq] at hB144; subst hB144
        simp only [Bool.and_eq_true, beq_iff_eq] at hChk; rcases hChk with ⟨⟨⟨hAllSt, hAllGe⟩, rfl⟩, hSub⟩
        have hCntsAll : CountsAt25040 stack (fun i => clamp256 (s i)) := fun i => by have h := hCnts i; dsimp only at h; rw [all4True_iff.mp hAllSt i] at h; simpa using h
        rw [cEnvMatches_eq_gvals hEnv]
        exact ProofLib.Core.V5.BufReaches.done _ _ _ _
          (hStop144 stack (fun i => hGeImp i (all4True_iff.mp hAllGe i)) (gStackMatches_of_any hSub hGStk) hCntsAll (fun _ _ _ _ => rfl))
      · cases hBlk : mlkemV5KyberKg_l1.blocks[bid]? with
        | none => simp [hBlk] at hChk
        | some blk =>
          simp only [hBlk] at hChk
          cases hOps : stepClampOps blk.ops inArgs.reverse gstk stored with
          | none => simp [hOps] at hChk
          | some res =>
            rcases res with ⟨cenv', gstk', stored'⟩; simp only [hOps] at hChk
            refine ProofLib.Core.V5.BufReaches.step_blk_eq hBlk (ops := blk.ops.map .orig)
              (by simp only [promoteBlock, Mem2RegPlan.empty, promoteOps_nil_fields]) ?_
            refine bufFuncMReaches_of_stepClampOps hsLe hOps (envRel_reverse hEnv) hGStk hGDisj hCnts ?_
            intro env' stack1 hE' hG1 hGD1 hC1 hP1
            let hS88' := fun s2 h1 h2 h3 (h4 : ∀ lo m, MlKemV5BufSim.disjointRange lo m 1040 1344 = true → MlKemV5BufSim.disjointRange lo m 25040 32 = true → (s2.drop lo).take m = (stack1.drop lo).take m) =>
              hStop88 s2 h1 h2 h3 (fun lo m a b => by rw [h4 lo m a b, hP1 lo m a b])
            let hS144' := fun s2 h1 h2 h3 (h4 : ∀ lo m, MlKemV5BufSim.disjointRange lo m 1040 1344 = true → MlKemV5BufSim.disjointRange lo m 25040 32 = true → (s2.drop lo).take m = (stack1.drop lo).take m) =>
              hStop144 s2 h1 h2 h3 (fun lo m a b => by rw [h4 lo m a b, hP1 lo m a b])
            cases hTerm : blk.term with
            | br nb av =>
              simp only [hTerm] at hChk
              cases hMap : av.mapM (fun i => cenv'[i]?) with
              | none => simp [hMap] at hChk
              | some outArgs =>
                simp only [hMap] at hChk; simp only [evalPromotedTerm]
                exact ProofLib.Core.V5.BufFuncMReaches.ret (ih nb outArgs (envGetList env' av) gstk' stored' checkedGe sawLt stack1 hChk hLtImp hGeImp (envRel_mapM hE' hMap) hG1 hGD1 hC1 hS88' hS144')
            | condBr cVar tBlk tAv fBlk fAv =>
              simp only [hTerm] at hChk
              cases hC : cenv'[cVar]? with | none => simp [hC] at hChk | some cv =>
              cases hMt : tAv.mapM (fun i => cenv'[i]?) with | none => simp [hC, hMt] at hChk | some tA =>
              cases hMf : fAv.mapM (fun i => cenv'[i]?) with | none => simp [hC, hMt, hMf] at hChk | some fA =>
              simp only [hC, hMt, hMf] at hChk
              have hMc := envRel_get? hE' hC
              have hGeStep : ∀ (idx : Fin 4), 256 ≤ s idx → ∀ i : Fin 4, (if i == idx then true else checkedGe i) = true → 256 ≤ s i := by
                intro idx hSGe i hi; by_cases hEq : i = idx
                · subst hEq; exact hSGe
                · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at hi; exact hGeImp i hi
              cases cv with
              | lt256 idx =>
                simp only [Bool.and_eq_true] at hChk; rcases hChk with ⟨hChkT, hChkF⟩
                simp only [CVal.Matches, CVal.eval] at hMc; simp only [evalPromotedTerm, hMc, ProofLib.V4.Val.asBool]
                by_cases hLt : clamp256 (s idx) < 256
                · simp only [decide_eq_true hLt, ↓reduceIte]
                  exact ProofLib.Core.V5.BufFuncMReaches.ret (ih tBlk tA (envGetList env' tAv) gstk' stored' checkedGe true stack1 hChkT (fun _ => ⟨idx, by unfold clamp256 at hLt; omega⟩) hGeImp (envRel_mapM hE' hMt) hG1 hGD1 hC1 hS88' hS144')
                · simp only [decide_eq_false hLt, Bool.false_eq_true, ↓reduceIte]
                  exact ProofLib.Core.V5.BufFuncMReaches.ret (ih fBlk fA (envGetList env' fAv) gstk' stored' (fun r => if r == idx then true else checkedGe r) sawLt stack1 hChkF hLtImp (hGeStep idx (by unfold clamp256 at hLt; omega)) (envRel_mapM hE' hMf) hG1 hGD1 hC1 hS88' hS144')
              | ge256 idx | gt255Raw idx =>
                simp only [Bool.and_eq_true] at hChk; rcases hChk with ⟨hChkT, hChkF⟩
                simp only [CVal.Matches, CVal.eval] at hMc; simp only [evalPromotedTerm, hMc, ProofLib.V4.Val.asBool]
                first
                | rw [show decide (256 ≤ clamp256 (s idx)) = decide (256 ≤ s idx) by apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; unfold clamp256; omega]
                | rw [show decide (255 < s idx) = decide (256 ≤ s idx) by apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega]
                by_cases hGe : 256 ≤ s idx
                · simp only [decide_eq_true hGe, ↓reduceIte]
                  exact ProofLib.Core.V5.BufFuncMReaches.ret (ih tBlk tA (envGetList env' tAv) gstk' stored' (fun r => if r == idx then true else checkedGe r) sawLt stack1 hChkT hLtImp (hGeStep idx hGe) (envRel_mapM hE' hMt) hG1 hGD1 hC1 hS88' hS144')
                · simp only [decide_eq_false hGe, Bool.false_eq_true, ↓reduceIte]
                  exact ProofLib.Core.V5.BufFuncMReaches.ret (ih fBlk fA (envGetList env' fAv) gstk' stored' checkedGe true stack1 hChkF (fun _ => ⟨idx, by omega⟩) hGeImp (envRel_mapM hE' hMf) hG1 hGD1 hC1 hS88' hS144')
              | _ => simp at hChk
            | _ => simp [hTerm] at hChk

/-! ### Piece D: Column Finish (`b144..b152 → b3 → b4(c+1)` for `c + 1 < 4`) -/

private theorem slice_subrange {α : Type} {l1 l2 : List α} {lo m subLo subM : Nat}
    (hEq : (l1.drop lo).take m = (l2.drop lo).take m) (hGe : lo ≤ subLo) (hLe : subLo + subM ≤ lo + m) :
    (l1.drop subLo).take subM = (l2.drop subLo).take subM := by
  have h1 := congrArg (fun xs => (xs.drop (subLo - lo)).take subM) hEq
  simp only [List.drop_take, List.take_take, List.drop_drop] at h1
  rwa [show lo + (subLo - lo) = subLo by omega, show min subM (m - (subLo - lo)) = subM by omega] at h1

private def kgC2950Lo : Nat := (kgC2950.truncate 64).toNat
private def kgC2950Hi : Nat := ((kgC2950 >>> 64).truncate 64).toNat
private theorem kgC2950_lo64 : (Val.encodeLE .w128 (.v128 kgC2950)).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 kgC2950Lo)) := by decide
private theorem kgC2950_hi64 : ((Val.encodeLE .w128 (.v128 kgC2950)).drop 8).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 kgC2950Hi)) := by decide

private inductive CfVal where
  | spPtr (off cMul : Nat) | rcPtr | lin64 (base cMul : Nat) | const32 (x : BitVec 32)
  | const128C2950 | subColPlus1Four | eqColPlus1Four | opaqueVal
  deriving DecidableEq, Repr

private def CfVal.is64 : CfVal → Bool | .spPtr _ _ | .rcPtr | .lin64 _ _ => true | _ => false

private def CfVal.Matches (ab0 rcBase : BitVec 64) (c : Nat) : CfVal → Val → Prop
  | .spPtr off cMul, v => v = .int .w64 (ab0 + BitVec.ofNat 64 (off + cMul * c))
  | .rcPtr, v => v = .int .w64 rcBase
  | .lin64 base cMul, v => v = .int .w64 (BitVec.ofNat 64 (base + cMul * c))
  | .const32 x, v => v = .int .w32 x
  | .const128C2950, v => v = .v128 kgC2950
  | .subColPlus1Four, v => v = .int .w64 (BitVec.ofNat 64 (c + 1) - 4#64)
  | .eqColPlus1Four, v => v = .bool (BitVec.ofNat 64 (c + 1) - 4#64 == 0#64)
  | .opaqueVal, _ => True

private abbrev cfEnvMatches (ab0 rcBase : BitVec 64) (c : Nat) := envRel (CfVal.Matches ab0 rcBase c)

private def b144CfArgs : List CfVal :=
  [.lin64 1 1, .spPtr 2384 0, .rcPtr, .spPtr 25040 0, .spPtr 23768 0, .spPtr 25504 0, .lin64 544 0, .lin64 0 1]
private def b4NextCfArgs : List CfVal :=
  [.lin64 1 1, .spPtr 2384 0, .rcPtr, .spPtr 21072 0, .spPtr 25040 0, .spPtr 23504 0,
   .spPtr 23768 0, .spPtr 25504 0, .lin64 544 0, .spPtr 23515 0, .lin64 256 0]

private theorem cfEnvMatches_b144GArgs {st0 st1 ab0 rcBase c} :
    cfEnvMatches ab0 rcBase c b144CfArgs (b144GArgs.map (GVal.eval st0 st1 ab0 rcBase c)) := by
  dsimp only [b144CfArgs, b144GArgs, List.map, cfEnvMatches, envRel, CfVal.Matches, GVal.eval]
  simp only [Nat.zero_mul, Nat.add_zero, true_and, and_true]
  exact ⟨by rw [show 1 + 1 * c = c + 1 by omega, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add],
    by rw [show 0 + 1 * c = c by omega]⟩

private theorem cfEnvMatches_b4Next_eq {ab0 rcBase : BitVec 64} {c : Nat} {vs : List Val}
    (h : cfEnvMatches ab0 rcBase c b4NextCfArgs vs) : vs = b4Args ab0 rcBase (c + 1) := by
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | ⟨v8, _ | ⟨v9, _ | ⟨v10, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp [b4NextCfArgs, cfEnvMatches, envRel] at h; done)
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩
  simp only [CfVal.Matches, Nat.zero_mul, Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [b4Args, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, show 1 + 1 * c = c + 1 by omega]

private def cfMemcpyRangeOk (dOff dMul sOff sMul len : Nat) : Bool :=
  0 < len && (List.range 3).all (fun c => 2400 ≤ dOff + dMul * c && dOff + dMul * c + len ≤ 25440 &&
    sOff + sMul * c + len ≤ 25440 && MlKemV5BufSim.disjointRange (dOff + dMul * c) len (sOff + sMul * c) len)

private def stepCfPure (pop : CorePureOp) (cenv : List CfVal) (av : List VarId) : CfVal :=
  match pop, av with
  | .allocaAddr 0 (.ofNat off), [] => .spPtr off 0
  | .const .w64 x, [] => .lin64 x.toNat 0
  | .const .w32 x, [] => .const32 x
  | .zext .w32 .w64, [a] => match cenv[a]? with | some (.const32 x) => .lin64 x.toNat 0 | _ => .opaqueVal
  | .bin .or .w64, [a, b] => match cenv[a]?, cenv[b]? with | some (.lin64 0 0), some v => if v.is64 then v else .opaqueVal | _, _ => .opaqueVal
  | .bin .add .w64, [a, b] => match cenv[a]?, cenv[b]? with
      | some (.spPtr o1 m1), some (.lin64 o2 m2) | some (.lin64 o1 m1), some (.spPtr o2 m2) => .spPtr (o1 + o2) (m1 + m2)
      | some (.lin64 o1 m1), some (.lin64 o2 m2) => .lin64 (o1 + o2) (m1 + m2)
      | _, _ => .opaqueVal
  | .bin .shl .w64, [a, b] => match cenv[a]?, cenv[b]? with
      | some (.lin64 o m), some (.lin64 sh 0) => if sh < 16 then .lin64 (o * 2 ^ sh) (m * 2 ^ sh) else .opaqueVal
      | _, _ => .opaqueVal
  | .bin .sub .w64, [a, b] => match cenv[a]?, cenv[b]? with | some (.lin64 1 1), some (.lin64 4 0) => .subColPlus1Four | _, _ => .opaqueVal
  | .cmp .eq .w64, [a, b] => match cenv[a]?, cenv[b]? with | some .subColPlus1Four, some (.lin64 0 0) => .eqColPlus1Four | _, _ => .opaqueVal
  | _, _ => .opaqueVal

private def stepCfOp (op : Op) (cenv : List CfVal) (has2384 : Bool) : Option (List CfVal × Bool) :=
  match op with
  | .pure pop av => some (stepCfPure pop cenv av :: cenv, has2384)
  | .load w a => match cenv[a]? with
      | some (.spPtr off 0) =>
          if w == .w64 && off == 136 then some (.spPtr 23515 0 :: cenv, has2384)
          else if w == .w128 && off == 64 then some (.const128C2950 :: cenv, has2384)
          else if w == .w64 && off == 2384 && has2384 then some (.lin64 kgC2950Lo 0 :: cenv, has2384)
          else if w == .w64 && off == 2392 && has2384 then some (.lin64 kgC2950Hi 0 :: cenv, has2384)
          else if off + w.bytes ≤ 25440 then some (.opaqueVal :: cenv, has2384) else none
      | _ => none
  | .store w a v => match cenv[a]? with
      | some (.spPtr off 0) =>
          if w == .w128 && off == 2384 && cenv[v]? == some .const128C2950 then some (cenv, true)
          else if 2400 ≤ off && off + w.bytes ≤ 25440 then some (cenv, has2384) else none
      | _ => none
  | .call 1 1 [d, s, l] => match cenv[d]?, cenv[s]?, cenv[l]? with
      | some (.spPtr dOff dMul), some (.spPtr sOff sMul), some (.lin64 len 0) =>
          if cfMemcpyRangeOk dOff dMul sOff sMul len then some (.spPtr dOff dMul :: cenv, has2384) else none
      | _, _, _ => none
  | _ => none

private def stepCfOps : List Op → List CfVal → Bool → Option (List CfVal × Bool)
  | [], cenv, has2384 => some (cenv, has2384)
  | op :: rest, cenv, has2384 => stepCfOp op cenv has2384 >>= fun (c', h') => stepCfOps rest c' h'

private theorem bitvec_shl_ofNat_lt16 (x sh : Nat) (hSh : sh < 16) :
    (BitVec.ofNat 64 x) <<< ((BitVec.ofNat 64 sh).toNat % W.w64.bits) = BitVec.ofNat 64 (x * 2 ^ sh) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, W.bits, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : sh < 64), Nat.shiftLeft_eq]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem stepCfPure_sound {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls rcBase : BitVec 64} {c : Nat} {cenv : List CfVal} {env : List Val}
    (hEnv : cfEnvMatches (ab 0) rcBase c cenv env) (pop : CorePureOp) (av : List VarId) :
    (stepCfPure pop cenv av).Matches (ab 0) rcBase c (evalCorePureOp symAddr ab tls pop (envGetList env av)) := by
  have hGet := fun i cv (h : cenv[i]? = some cv) => envRel_get? hEnv h
  cases pop with
  | allocaAddr aid off =>
    cases aid with
    | zero =>
      cases off with
      | ofNat off => cases av with | nil => change Val.int .w64 (ab 0 + BitVec.ofInt 64 (Int.ofNat off)) = Val.int .w64 (ab 0 + BitVec.ofNat 64 (off + 0 * c)); simp | cons _ _ => trivial
      | negSucc _ => trivial
    | succ _ => trivial
  | const w x => cases w <;> cases av <;> first | trivial | simp [stepCfPure, evalCorePureOp, CfVal.Matches]
  | zext ws wd =>
    cases ws <;> cases wd <;> try trivial
    rcases av with _ | ⟨a, _ | _⟩ <;> try trivial
    dsimp only [stepCfPure]; cases ha : cenv[a]? with | none => trivial | some va =>
    cases va <;> try trivial
    have hMa := hGet a _ ha; dsimp only [CfVal.Matches] at hMa
    simp only [evalCorePureOp, envGetList, List.map, hMa, ProofLib.V4.argAt, List.getD_cons_zero, ProofLib.V4.Val.asInt, ↓reduceDIte, CfVal.Matches, Nat.zero_mul, Nat.add_zero]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]
  | bin bop w =>
    cases w with
    | w64 =>
      rcases av with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (cases bop <;> trivial)
      cases bop with
      | or =>
        dsimp only [stepCfPure]; cases ha : cenv[a]? with | none => trivial | some va =>
        cases hb : cenv[b]? with | none => simp [CfVal.Matches] | some vb =>
        cases va <;> try trivial
        rename_i o m; cases o <;> cases m <;> try trivial
        simp only []; split; swap; · trivial
        rename_i h64; have hMa := hGet a _ ha; have hMb := hGet b _ hb; dsimp only [CfVal.Matches] at hMa
        cases vb with
        | spPtr _ _ | rcPtr | lin64 _ _ =>
          dsimp only [CfVal.Matches] at hMb ⊢
          simp only [evalCorePureOp, envGetList, List.map, hMa, hMb, ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalBinOp, Nat.zero_mul, Nat.add_zero, BitVec.zero_or]
        | _ => simp [CfVal.is64] at h64
      | add =>
        dsimp only [stepCfPure]; cases ha : cenv[a]? with | none => trivial | some va =>
        cases hb : cenv[b]? with | none => simp [CfVal.Matches] | some vb =>
        cases va <;> cases vb <;> try trivial
        all_goals
          have hMa := hGet a _ ha; have hMb := hGet b _ hb; dsimp only [CfVal.Matches] at hMa hMb
          simp only [evalCorePureOp, envGetList, List.map, hMa, hMb, ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalBinOp, CfVal.Matches]; congr 1
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; rw [Nat.add_mul]; omega
        · rw [BitVec.add_comm (BitVec.ofNat 64 _), BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; rw [Nat.add_mul]; omega
        · rw [← BitVec.ofNat_add]; congr 1; rw [Nat.add_mul]; omega
      | shl =>
        dsimp only [stepCfPure]; cases ha : cenv[a]? with | none => trivial | some va =>
        cases hb : cenv[b]? with | none => simp [CfVal.Matches] | some vb =>
        cases va <;> cases vb <;> try trivial
        rename_i o m sh sm; cases sm <;> try trivial
        simp only []; split; swap; · trivial
        rename_i hSh; have hMa := hGet a _ ha; have hMb := hGet b _ hb; dsimp only [CfVal.Matches] at hMa hMb
        simp only [evalCorePureOp, envGetList, List.map, hMa, hMb, ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalBinOp, CfVal.Matches, Nat.zero_mul, Nat.add_zero]
        congr 1; rw [bitvec_shl_ofNat_lt16 _ sh hSh]; congr 1; rw [Nat.add_mul, Nat.mul_right_comm]
      | sub =>
        dsimp only [stepCfPure]; cases ha : cenv[a]? with | none => trivial | some va =>
        cases hb : cenv[b]? with | none => simp [CfVal.Matches] | some vb =>
        cases va <;> cases vb <;> try (simp [CfVal.Matches]; done)
        rename_i o1 m1 o2 m2; rcases o1 with _ | (_ | _); · trivial
        · rcases m1 with _ | (_ | _); · trivial
          · rcases o2 with _ | (_ | (_ | (_ | (_ | _)))) <;> try trivial
            rcases m2 with _ | _ <;> try trivial
            have hMa := hGet a _ ha; have hMb := hGet b _ hb; dsimp only [CfVal.Matches] at hMa hMb
            simp only [evalCorePureOp, envGetList, List.map, hMa, hMb, ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalBinOp, CfVal.Matches, Nat.zero_mul, Nat.add_zero]
            congr 2; congr 1; omega
          · trivial
        · trivial
      | _ => trivial
    | _ => cases bop <;> cases av <;> trivial
  | cmp pred w =>
    cases pred <;> cases w <;> try trivial
    rcases av with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try trivial
    dsimp only [stepCfPure]; cases ha : cenv[a]? with | none => trivial | some va =>
    cases hb : cenv[b]? with | none => simp [CfVal.Matches] | some vb =>
    cases va <;> cases vb <;> try trivial
    rename_i o m; cases o <;> cases m <;> try trivial
    have hMa := hGet a _ ha; have hMb := hGet b _ hb; dsimp only [CfVal.Matches] at hMa hMb
    simp only [evalCorePureOp, envGetList, List.map, hMa, hMb, ProofLib.V4.argAt, List.getD_cons_zero, List.getD_cons_succ, ProofLib.V4.Val.asInt, ↓reduceDIte, ProofLib.V4.evalCmpPred, CfVal.Matches, Nat.zero_mul, Nat.add_zero]
  | _ => trivial

private theorem wpFuncM_of_stepCfOps {α : Type} {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {post : α → SepProp} {tailPost : List Val → SepProp}
    {rho : List (BitVec 8)} {c : Nat} (hc : c < 3) (hab : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    {F : SepProp} {regs : RegEnv} {k : List Val → RegEnv → ProofLib.Core.V5.FuncM α}
    {ops : List Op} {cenv cenv' : List CfVal} {has2384 has2384' : Bool} {env : List Val} {stack : List (BitVec 8)}
    (hStep : stepCfOps ops cenv has2384 = some (cenv', has2384'))
    (hEnv : cfEnvMatches (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c cenv env)
    (hProl : KgPrologueStack (ab 0) rho stack)
    (h2384 : has2384 = true → (stack.drop 2384).take 16 = Val.encodeLE .w128 (.v128 kgC2950))
    (hCont : ∀ env' stack', cfEnvMatches (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c cenv' env' →
      KgPrologueStack (ab 0) rho stack' → (has2384' = true → (stack'.drop 2384).take 16 = Val.encodeLE .w128 (.v128 kgC2950)) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢ wpFuncM arm64V4Arch (kyberKgDivEnvCtx pl) {} onExit post tailPost (k env' regs)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      wpFuncM arm64V4Arch (kyberKgDivEnvCtx pl) {} onExit post tailPost
        (evalPromotedOps (kyberKgDivEnvCtx pl).symAddr ab 0#64 (ops.map .orig) env regs k) := by
  let rcBase := (kyberKgDivEnvCtx pl).symAddr 4
  induction ops generalizing cenv has2384 env stack with
  | nil => cases hStep; exact hCont env stack hEnv hProl h2384
  | cons op rest ih =>
    simp only [stepCfOps, Option.bind_eq_bind] at hStep
    cases h1 : stepCfOp op cenv has2384 with
    | none => rw [h1] at hStep; cases hStep
    | some p =>
      rcases p with ⟨cenv1, has1⟩; rw [h1] at hStep
      have hGet := fun i cv (h : cenv[i]? = some cv) => envRel_get? hEnv h
      have hProlUpd : ∀ (off : Nat) (patch : List (BitVec 8)), 2384 ≤ off → off + patch.length ≤ 25440 →
          KgPrologueStack (ab 0) rho (ProofLib.Core.V5.updateBytes stack off patch) := fun off patch hGe hLe =>
        kgPrologueStack_preserve hProl (by rw [updateBytes_length (by rw [hProl.len]; exact hLe), hProl.len])
          (updateBytes_slice_disjoint' stack off 64 96 patch (by rw [hProl.len]; exact hLe) (by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq]; omega))
          (updateBytes_slice_disjoint' stack off 192 80 patch (by rw [hProl.len]; exact hLe) (by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq]; omega))
      cases op with
      | pure pop av => cases h1; simp only [List.map_cons, evalPromotedOps]; exact ih hStep ⟨stepCfPure_sound hEnv pop av, hEnv⟩ hProl h2384
      | load w a =>
        simp only [stepCfOp] at h1; split at h1; swap; · cases h1
        rename_i off hA; have hMa := hGet a (.spPtr off 0) hA; simp only [CfVal.Matches, Nat.zero_mul, Nat.add_zero] at hMa
        have hLoadKnown : ∀ (v : Val) (cv : CfVal), off + w.bytes ≤ 25440 → (stack.drop off).take w.bytes = Val.encodeLE w v →
            v.ty = w.toTy → cv.Matches (ab 0) rcBase c v → cenv1 = cv :: cenv → has1 = has2384 →
            (ptsTo (ab 0) .full stack ∗ F) ⊢ wpFuncM arm64V4Arch (kyberKgDivEnvCtx pl) {} onExit post tailPost
              (evalPromotedOps (kyberKgDivEnvCtx pl).symAddr ab 0#64 ((Op.load w a :: rest).map .orig) env regs k) := by
          intro v cv hBnd hSl hTy hMv hE1 hH1; subst hE1; subst hH1
          have hRd : (BufCell.init (ab 0) .full stack).read (ab 0 + BitVec.ofNat 64 off) w = some v := by
            rw [ProofLib.Core.V5.BufCell.read_init_at (ab 0) .full stack off w (by rw [hProl.len]; decide) (by rw [hProl.len]; exact hBnd), hSl, ProofLib.V4.Val.decodeLE_encodeLE w hTy]
          simp only [List.map_cons, evalPromotedOps, show (envGet env a).as64 = ab 0 + BitVec.ofNat 64 off by rw [hMa]]
          refine ProofLib.Core.V5.BufCell.read_sound arm64V4Arch (kyberKgDivEnvCtx pl) {} onExit (c := .init (ab 0) .full stack) hRd ?_
          exact ih hStep ⟨hMv, hEnv⟩ hProl h2384
        split at h1
        · rename_i h136; simp only [Bool.and_eq_true, beq_iff_eq] at h136; rcases h136 with ⟨rfl, rfl⟩; cases h1
          exact hLoadKnown (.int .w64 (ab 0 + 23515#64)) (.spPtr 23515 0) (by decide) hProl.ptr136 rfl (by simp [CfVal.Matches]) rfl rfl
        · split at h1
          · rename_i h64; simp only [Bool.and_eq_true, beq_iff_eq] at h64; rcases h64 with ⟨rfl, rfl⟩; cases h1
            exact hLoadKnown (.v128 kgC2950) .const128C2950 (by decide) hProl.c2950 rfl rfl rfl rfl
          · split at h1
            · rename_i hLo; simp only [Bool.and_eq_true, beq_iff_eq] at hLo; rcases hLo with ⟨⟨rfl, rfl⟩, hHas⟩; cases h1
              have hSl : (stack.drop 2384).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 kgC2950Lo)) := by
                have := congrArg (List.take 8) (h2384 hHas); simp only [List.take_take] at this; rwa [show min 8 16 = 8 by decide, kgC2950_lo64] at this
              exact hLoadKnown _ (.lin64 kgC2950Lo 0) (by decide) hSl rfl (by simp [CfVal.Matches]) rfl rfl
            · split at h1
              · rename_i hHi; simp only [Bool.and_eq_true, beq_iff_eq] at hHi; rcases hHi with ⟨⟨rfl, rfl⟩, hHas⟩; cases h1
                have hSl : (stack.drop 2392).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 kgC2950Hi)) := by
                  have := congrArg (fun xs => (xs.drop 8).take 8) (h2384 hHas); simp only [List.drop_take, List.take_take, List.drop_drop] at this
                  rwa [show 2384 + 8 = 2392 by decide, show min 8 (16 - 8) = 8 by decide, kgC2950_hi64] at this
                exact hLoadKnown _ (.lin64 kgC2950Hi 0) (by decide) hSl rfl (by simp [CfVal.Matches]) rfl rfl
              · split at h1; swap; · cases h1
                rename_i hBnd; cases h1
                have hRd := ProofLib.Core.V5.BufCell.read_init_at (ab 0) .full stack off w (by rw [hProl.len]; decide) (by rw [hProl.len]; exact hBnd)
                simp only [List.map_cons, evalPromotedOps, show (envGet env a).as64 = ab 0 + BitVec.ofNat 64 off by rw [hMa]]
                refine ProofLib.Core.V5.BufCell.read_sound arm64V4Arch (kyberKgDivEnvCtx pl) {} onExit (c := .init (ab 0) .full stack) hRd ?_
                exact ih hStep ⟨trivial, hEnv⟩ hProl h2384
      | store w a v =>
        simp only [stepCfOp] at h1; split at h1; swap; · cases h1
        rename_i off hA; have hMa := hGet a (.spPtr off 0) hA; simp only [CfVal.Matches, Nat.zero_mul, Nat.add_zero] at hMa
        have hDoStore : 2384 ≤ off ∧ off + w.bytes ≤ 25440 →
            (has1 = true → ((ProofLib.Core.V5.updateBytes stack off (Val.encodeLE w (envGet env v))).drop 2384).take 16 = Val.encodeLE .w128 (.v128 kgC2950)) →
            cenv1 = cenv →
            (ptsTo (ab 0) .full stack ∗ F) ⊢ wpFuncM arm64V4Arch (kyberKgDivEnvCtx pl) {} onExit post tailPost
              (evalPromotedOps (kyberKgDivEnvCtx pl).symAddr ab 0#64 ((Op.store w a v :: rest).map .orig) env regs k) := by
          intro hOff h2384' hE1; subst hE1
          have hWr := ProofLib.Core.V5.BufCell.write_init_at (ab 0) stack off w (envGet env v) (by rw [hProl.len]; decide) (by rw [hProl.len]; exact hOff.2)
          simp only [List.map_cons, evalPromotedOps, show (envGet env a).as64 = ab 0 + BitVec.ofNat 64 off by rw [hMa]]
          refine ProofLib.Core.V5.BufCell.write_sound arm64V4Arch (kyberKgDivEnvCtx pl) {} onExit (c := .init (ab 0) .full stack) hWr ?_
          rw [interpBufMem_singleton_init]
          exact ih hStep hEnv (hProlUpd off _ hOff.1 (by rw [Val.encodeLE_length]; exact hOff.2)) h2384'
        split at h1
        · rename_i hC2950; simp only [Bool.and_eq_true, beq_iff_eq] at hC2950; rcases hC2950 with ⟨⟨rfl, rfl⟩, hV⟩; cases h1
          refine hDoStore ⟨by decide, by decide⟩ (fun _ => ?_) rfl
          rw [show envGet env v = .v128 kgC2950 from hGet v .const128C2950 hV]
          simpa only [Val.encodeLE_length] using updateBytes_slice_eq' stack 2384 (Val.encodeLE .w128 (.v128 kgC2950)) (by rw [hProl.len]; decide)
        · split at h1; swap; · cases h1
          rename_i hRng; simp only [Bool.and_eq_true, decide_eq_true_eq] at hRng; cases h1
          refine hDoStore ⟨by omega, hRng.2⟩ (fun hh => ?_) rfl
          have hEncLen := Val.encodeLE_length w (envGet env v)
          rw [updateBytes_slice_disjoint' stack off 2384 16 _ (by rw [hProl.len, hEncLen]; omega)
            (by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq, hEncLen]; omega)]; exact h2384 hh
      | call sym cc av =>
        by_cases hSym : sym = 1; swap; · simp [stepCfOp, hSym] at h1
        subst hSym; by_cases hCc : cc = 1; swap; · simp [stepCfOp, hCc] at h1
        subst hCc
        match av, h1 with
        | [d, s, l], h1 =>
          simp only [stepCfOp] at h1; split at h1; swap; · cases h1
          rename_i dOff dMul sOff sMul len hD hS hL; split at h1; swap; · cases h1
          rename_i hOk; cases h1
          have hMd := hGet d (.spPtr dOff dMul) hD; have hMs := hGet s (.spPtr sOff sMul) hS; have hMl := hGet l (.lin64 len 0) hL
          simp only [CfVal.Matches, Nat.zero_mul, Nat.add_zero] at hMd hMs hMl
          simp only [cfMemcpyRangeOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hOk
          have hC := hOk.2 c hc
          simp only [evalPromotedOps, envGetList, List.map, hMd, hMs, hMl]
          refine wpFuncM_call_memcpy_stack hab hProl.len hC.1.1.2 hC.1.2 hOk.1 hC.2 ?_
          have hSrcLen : ((stack.drop (sOff + sMul * c)).take len).length = len := by simp [hProl.len]; omega
          exact ih hStep ⟨rfl, hEnv⟩ (hProlUpd _ _ (by omega) (by rw [hSrcLen]; exact hC.1.1.2)) (fun hh => by
            rw [updateBytes_slice_disjoint' stack _ 2384 16 _ (by rw [hProl.len, hSrcLen]; omega)
              (by simp only [MlKemV5BufSim.disjointRange, Bool.or_eq_true, Nat.ble_eq, hSrcLen]; omega)]; exact h2384 hh)
        | [], h1 | [_], h1 | [_, _], h1 | _ :: _ :: _ :: _ :: _, h1 => simp [stepCfOp] at h1
      | _ => simp [stepCfOp] at h1

private def checkColFinishGraph : Nat → BlockId → List CfVal → Bool → Bool
  | 0, _, _, _ => false
  | fuel + 1, bid, inArgs, has2384 =>
      if bid == 4 then inArgs == b4NextCfArgs
      else match mlkemV5KyberKg_l1.blocks[bid]? with
        | none => false
        | some blk => match stepCfOps blk.ops inArgs.reverse has2384 with
            | none => false
            | some (cenv', has2384') => match blk.term with
                | .br nb av => match av.mapM (fun i => cenv'[i]?) with | none => false | some outArgs => checkColFinishGraph fuel nb outArgs has2384'
                | .condBr cVar tBlk tAv fBlk fAv =>
                    if cenv'[cVar]? == some .eqColPlus1Four then
                      match fAv.mapM (fun i => cenv'[i]?) with | none => false | some fA => checkColFinishGraph fuel fBlk fA has2384'
                    else match tAv.mapM (fun i => cenv'[i]?), fAv.mapM (fun i => cenv'[i]?) with
                      | some tA, some fA => checkColFinishGraph fuel tBlk tA has2384' && checkColFinishGraph fuel fBlk fA has2384'
                      | _, _ => false
                | _ => false

private theorem checkColFinish_ok : checkColFinishGraph 12 144 b144CfArgs false = true := rfl

private theorem colFinishGraph_wpBlockPartial
    {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {rho : List (BitVec 8)} {c : Nat} (hc : c < 3)
    (hab : (ab 0).toNat + 25440 ≤ 2 ^ 64) {F : SepProp} :
    ∀ (fuel : Nat) (bid : BlockId) (inArgs : List CfVal) (has2384 : Bool) (args : List Val) (stack : List (BitVec 8)),
      checkColFinishGraph fuel bid inArgs has2384 = true →
      cfEnvMatches (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c inArgs args →
      KgPrologueStack (ab 0) rho stack →
      (has2384 = true → (stack.drop 2384).take 16 = Val.encodeLE .w128 (.v128 kgC2950)) →
      (∀ stack', KgPrologueStack (ab 0) rho stack' → (ptsTo (ab 0) .full stack' ∗ F) ⊢
        wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab
          (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) 4 (b4Args (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) (c + 1))) →
      (ptsTo (ab 0) .full stack ∗ F) ⊢
        wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab
          (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) bid args := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro bid inArgs has2384 args stack hChk hEnv hProl h2384 hCont
    unfold checkColFinishGraph at hChk
    split at hChk
    · rename_i hB4; simp only [beq_iff_eq] at hB4 hChk; subst hB4; subst hChk
      rw [cfEnvMatches_b4Next_eq hEnv]; exact hCont stack hProl
    · cases hBlk : mlkemV5KyberKg_l1.blocks[bid]? with | none => simp [hBlk] at hChk | some blk =>
      simp only [hBlk] at hChk
      cases hOps : stepCfOps blk.ops inArgs.reverse has2384 with | none => simp [hOps] at hChk | some res =>
      rcases res with ⟨cenv', has2384'⟩; simp only [hOps] at hChk
      refine AtomSep.Entails.trans ?_ (ProofLib.V4.wpBlockPartial_fold arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) bid args)
      refine wpBlockStep_of_evalPromoted_kyberKg hBlk (wpFuncM_of_stepCfOps hc hab hOps (envRel_reverse hEnv) hProl h2384 fun env' stack1 hE' hProl1 h2384' => ?_)
      simp only [wpFuncM]
      cases hTerm : blk.term with
      | br nb av =>
        simp only [hTerm] at hChk
        cases hMap : av.mapM (fun i => cenv'[i]?) with | none => simp [hMap] at hChk | some outArgs =>
        simp only [hMap] at hChk; simp only [wpTerm]
        exact ih nb outArgs has2384' (envGetList env' av) stack1 hChk (envRel_mapM hE' hMap) hProl1 h2384' hCont
      | condBr cVar tBlk tAv fBlk fAv =>
        simp only [hTerm] at hChk; split at hChk
        · rename_i hEq4; simp only [beq_iff_eq] at hEq4
          cases hMf : fAv.mapM (fun i => cenv'[i]?) with | none => simp [hMf] at hChk | some fA =>
          simp only [hMf] at hChk; have hMc := envRel_get? hE' hEq4; dsimp only [CfVal.Matches] at hMc
          have hFalse : (BitVec.ofNat 64 (c + 1) - 4#64 == 0#64) = false := by interval_cases c <;> decide
          simp only [wpTerm, hMc, ProofLib.V4.Val.asBool, hFalse, Bool.false_eq_true, ↓reduceIte]
          change _ ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
          exact ih fBlk fA has2384' (envGetList env' fAv) stack1 hChk (envRel_mapM hE' hMf) hProl1 h2384' hCont
        · cases hMt : tAv.mapM (fun i => cenv'[i]?) with | none => simp [hMt] at hChk | some tA =>
          cases hMf : fAv.mapM (fun i => cenv'[i]?) with | none => simp [hMt, hMf] at hChk | some fA =>
          simp only [hMt, hMf, Bool.and_eq_true] at hChk; simp only [wpTerm]
          change _ ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]; split
          · exact ih tBlk tA has2384' (envGetList env' tAv) stack1 hChk.1 (envRel_mapM hE' hMt) hProl1 h2384' hCont
          · exact ih fBlk fA has2384' (envGetList env' fAv) stack1 hChk.2 (envRel_mapM hE' hMf) hProl1 h2384' hCont
      | _ => simp [hTerm] at hChk

/-! ### Piece E: Full Divergence Assembly (`kyberKg_v5_div_body`) -/

private def kgLaneSt (rho : List (BitVec 8)) (c r extra : Nat) : KeccakState :=
  CryptoGames.SHA3.keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r]))

private theorem kgLaneSt_zero_eq {rho : List (BitVec 8)} {c r : Nat} (hRho : rho.length = 32) :
    keccakF1600 (keccakF1600 (keccakF1600 (shake128AbsorbRaw (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r])))) =
    kgLaneSt rho c r 0 := by rw [keccakF1600_shake128AbsorbRaw (by simp [hRho])]; rfl

private theorem keccakF1600_kgLaneSt (rho : List (BitVec 8)) (c r extra : Nat) :
    keccakF1600 (kgLaneSt rho c r extra) = kgLaneSt rho c r (extra + 1) := by
  unfold kgLaneSt; rw [show extra + 1 + 2 = (extra + 2) + 1 by omega]
  exact (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.keccakPermuteN_succ_right (extra + 2) _).symm

private theorem keccakExtractRate_kgLaneSt (rho : List (BitVec 8)) (c r extra : Nat) :
    CryptoGames.SHA3.keccakExtractRate 21 (keccakF1600 (kgLaneSt rho c r extra)) =
    CryptoGames.SHA3.shake128BlockAt (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r]) (extra + 3) := by
  rw [keccakF1600_kgLaneSt]; simp only [kgLaneSt, CryptoGames.SHA3.shake128BlockAt, show extra + 1 + 2 = extra + 3 by omega, keccakAbsorb]

private theorem gStackMatches_of_pres {st0 st1 ab0 rcBase c} {entries : List (Nat × MemW × GVal)} {stack stack' : List (BitVec 8)}
    (hStk : GStackMatches st0 st1 ab0 rcBase c entries stack) (hLen : stack'.length = 25440)
    (hPres : ∀ e ∈ entries, (stack'.drop e.1).take e.2.1.bytes = (stack.drop e.1).take e.2.1.bytes) :
    GStackMatches st0 st1 ab0 rcBase c entries stack' :=
  ⟨hLen, fun e he => let ⟨hBnd, v, hMv, hTy, hSl⟩ := hStk.2 e he; ⟨hBnd, v, hMv, hTy, by rw [hPres e he, hSl]⟩⟩

private theorem gStackMatches_append {st0 st1 ab0 rcBase c} {l1 l2 : List (Nat × MemW × GVal)} {stack : List (BitVec 8)}
    (h1 : GStackMatches st0 st1 ab0 rcBase c l1 stack) (h2 : GStackMatches st0 st1 ab0 rcBase c l2 stack) :
    GStackMatches st0 st1 ab0 rcBase c (l1 ++ l2) stack :=
  ⟨h1.1, fun e he => (List.mem_append.mp he).elim (h1.2 e) (h2.2 e)⟩

private def retagGVal (t01 t23 : Nat) : GVal → GVal
  | .lane 0 l => .lane t01 l | .lane 1 l => .lane t23 l | g => g

private def gValRetagSafe : GVal → Bool
  | .lane 0 _ | .lane 1 _ | .colPlus1 | .col | .spPtr _ | .rcPtr | .const64 _ => true | _ => false

private theorem retagGVal_eval {st0 st1 st0' st1' : Nat → KeccakState} {ab0 rcBase : BitVec 64} {c t01 t23 : Nat}
    (h00 : st0' 0 = st0 t01) (h10 : st1' 0 = st1 t01) (h01 : st0' 1 = st0 t23) (h11 : st1' 1 = st1 t23)
    {g : GVal} (hSafe : gValRetagSafe g = true) :
    (retagGVal t01 t23 g).eval st0 st1 ab0 rcBase c = g.eval st0' st1' ab0 rcBase c := by
  cases g with
  | lane t l => cases t with | zero => simp [retagGVal, GVal.eval, h00, h10] | succ t => cases t with | zero => simp [retagGVal, GVal.eval, h01, h11] | succ _ => cases hSafe
  | colPlus1 | col | spPtr _ | rcPtr | const64 _ => rfl
  | _ => cases hSafe

private theorem gStackMatches_retag_refillCore {st0 st1 st0' st1' : Nat → KeccakState} {ab0 rcBase : BitVec 64} {c t01 t23 : Nat}
    {stack : List (BitVec 8)} (h00 : st0' 0 = st0 t01) (h10 : st1' 0 = st1 t01) (h01 : st0' 1 = st0 t23) (h11 : st1' 1 = st1 t23)
    (hStk : GStackMatches st0 st1 ab0 rcBase c (refillCoreSpills t01 t23) stack) :
    GStackMatches st0' st1' ab0 rcBase c (refillCoreSpills 0 1) stack := ⟨hStk.1, fun e he => by
  have hMap : refillCoreSpills t01 t23 = (refillCoreSpills 0 1).map (fun x => (x.1, x.2.1, retagGVal t01 t23 x.2.2)) := rfl
  rcases hStk.2 _ (hMap ▸ List.mem_map_of_mem he) with ⟨hBnd, v, hMv, hTy, hSl⟩
  have hSafe : gValRetagSafe e.2.2 = true := (by decide : ∀ x ∈ refillCoreSpills 0 1, gValRetagSafe x.2.2 = true) e he
  have hNd : e.2.2 ≠ .dead128 := fun h => by rw [h] at hSafe; cases hSafe
  have hNd' : retagGVal t01 t23 e.2.2 ≠ .dead128 := by
    cases h : e.2.2 with
    | lane t l => cases t with | zero => simp [retagGVal] | succ t => cases t <;> simp [retagGVal]
    | _ => simp_all [gValRetagSafe, retagGVal]
  refine ⟨hBnd, v, ?_, hTy, hSl⟩
  rw [GVal.matches_eq_eval hNd' hMv, retagGVal_eval h00 h10 h01 h11 hSafe]; exact GVal.matches_eval _ _ _ _ _ _⟩

private theorem b88GArgs_retag {st0 st1 st0' st1' : Nat → KeccakState} {ab0 rcBase : BitVec 64} {c t01 t23 : Nat}
    (h00 : st0' 0 = st0 t01) (h10 : st1' 0 = st1 t01) (h01 : st0' 1 = st0 t23) (h11 : st1' 1 = st1 t23) :
    (b88GArgsWith t01 t23).map (GVal.eval st0 st1 ab0 rcBase c) = b88GArgs.map (GVal.eval st0' st1' ab0 rcBase c) := by
  have hEq : b88GArgsWith t01 t23 = b88GArgs.map (retagGVal t01 t23) := rfl
  rw [hEq, List.map_map]
  exact List.map_congr_left fun g hg => retagGVal_eval h00 h10 h01 h11 ((by decide : ∀ x ∈ b88GArgs, gValRetagSafe x = true) g hg)

private theorem rejCntClamped_iff_ge256 {cands : List Nat} {n : Nat} (h : RejCntClamped cands n) : 256 ≤ n ↔ 256 ≤ cands.length := by
  unfold RejCntClamped at h; omega

private theorem rejCntRaw_iff_ge256 {cands : List Nat} {s : Nat} (h : RejCntRaw cands s) : 256 ≤ s ↔ 256 ≤ cands.length := by
  rcases h with ⟨_, hLt, hGe⟩
  by_cases hc : cands.length < 256
  · rw [hLt hc]
  · have := hGe (by omega); omega

private theorem kgPrologueStack_of_pres2 {ab0 : BitVec 64} {rho stack stack' : List (BitVec 8)} {lo1 n1 : Nat}
    (hProl : KgPrologueStack ab0 rho stack) (hLen : stack'.length = 25440)
    (hD64 : MlKemV5BufSim.disjointRange 64 96 lo1 n1 = true) (hD192 : MlKemV5BufSim.disjointRange 192 80 lo1 n1 = true)
    (hPres : ∀ lo m, MlKemV5BufSim.disjointRange lo m lo1 n1 = true → MlKemV5BufSim.disjointRange lo m 25040 32 = true → (stack'.drop lo).take m = (stack.drop lo).take m) :
    KgPrologueStack ab0 rho stack' :=
  kgPrologueStack_preserve hProl hLen (hPres 64 96 hD64 (by decide)) (hPres 192 80 hD192 (by decide))

private theorem rejClamp_to_jump {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {jump : BlockId → List Val → SepProp}
    (hStep : ∀ b vs, wpBlockStep arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) jump b vs ⊢ jump b vs)
    {st0 st1 st0' st1' : Nat → KeccakState} {rho : List (BitVec 8)} {c nBlocks t01 t23 rejBid clampBid : Nat}
    {rejGArgs clampGArgs : List GVal} {clampSpills : List (Nat × MemW × GVal)} {stack1 : List (BitVec 8)}
    (h00 : st0' 0 = st0 t01) (h10 : st1' 0 = st1 t01) (h01 : st0' 1 = st0 t23) (h11 : st1' 1 = st1 t23)
    (hClampChk : checkClampGraph t01 t23 7 clampBid (clampGArgs.map CVal.gval) clampSpills (fun _ => false) (fun _ => false) false = true)
    (hSpDisj : ∀ e ∈ clampSpills, MlKemV5BufSim.disjointRange e.1 e.2.1.bytes 2384 2176 = true ∧ MlKemV5BufSim.disjointRange e.1 e.2.1.bytes 25040 32 = true)
    (hProl1 : KgPrologueStack (ab 0) rho stack1) (hClampInit : GStackMatches st0 st1 (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c clampSpills stack1)
    (hRej : ∀ Stop : StepOutcome → BufMem → Prop,
      (∀ (s2 : Fin 4 → Nat) (stack2 : List (BitVec 8)),
        (∀ r : Fin 4, RejCntRaw (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r.val]) nBlocks)) (s2 r)) →
        stack2.length = 25440 → CountsAt25040 stack2 s2 →
        (∀ lo m, MlKemV5BufSim.disjointRange lo m 2384 2176 = true → MlKemV5BufSim.disjointRange lo m 25040 32 = true → (stack2.drop lo).take m = (stack1.drop lo).take m) →
        Stop (.jump clampBid (clampGArgs.map (GVal.eval st0 st1 (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c)) []) [.init (ab 0) .full stack2]) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) (kyberKgDivEnvCtx pl).symAddr ab 0#64
        Stop rejBid (rejGArgs.map (GVal.eval st0 st1 (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c)) [] [.init (ab 0) .full stack1] arm64BufRawSem)
    (hJump88 : ∀ (s1 : Fin 4 → Nat) (stack' : List (BitVec 8)), (∃ r : Fin 4, s1 r < 256) →
      KgPrologueStack (ab 0) rho stack' → GStackMatches st0' st1' (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c (refillCoreSpills 0 1) stack' →
      CountsAt25040 stack' s1 → (∀ r : Fin 4, RejCntClamped (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r.val]) nBlocks)) (s1 r)) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
        jump 88 (b88GArgs.map (GVal.eval st0' st1' (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c)))
    (hJump144 : ∀ stack' : List (BitVec 8),
      (∀ r < 4, 256 ≤ (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r]) nBlocks)).length) →
      KgPrologueStack (ab 0) rho stack' →
      (ptsTo (ab 0) .full stack' ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
        jump 144 (b144GArgs.map (GVal.eval st0 st1 (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c))) :
    (ptsTo (ab 0) .full stack1 ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
      jump rejBid (rejGArgs.map (GVal.eval st0 st1 (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c)) := by
  let rcBase := (kyberKgDivEnvCtx pl).symAddr 4
  rw [← interpBufMem_singleton_init (ab 0) .full stack1]
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ stack3 : List (BitVec 8), m' = [.init (ab 0) .full stack3] ∧
      ((∃ s1 : Fin 4 → Nat, out = .jump 88 ((b88GArgsWith t01 t23).map (GVal.eval st0 st1 (ab 0) rcBase c)) [] ∧
          (∃ r : Fin 4, s1 r < 256) ∧ KgPrologueStack (ab 0) rho stack3 ∧ GStackMatches st0 st1 (ab 0) rcBase c (refillCoreSpills t01 t23) stack3 ∧
          CountsAt25040 stack3 s1 ∧ ∀ r : Fin 4, RejCntClamped (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r.val]) nBlocks)) (s1 r)) ∨
       (out = .jump 144 (b144GArgs.map (GVal.eval st0 st1 (ab 0) rcBase c)) [] ∧
        (∀ r < 4, 256 ≤ (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r]) nBlocks)).length) ∧
        KgPrologueStack (ab 0) rho stack3))
  have hReach : BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) (kyberKgDivEnvCtx pl).symAddr ab 0#64
      Stop rejBid (rejGArgs.map (GVal.eval st0 st1 (ab 0) rcBase c)) [] [.init (ab 0) .full stack1] arm64BufRawSem := by
    refine bufReaches_bind (hRej (fun out m' => ∃ s2 stack2, m' = [.init (ab 0) .full stack2] ∧
      out = .jump clampBid (clampGArgs.map (GVal.eval st0 st1 (ab 0) rcBase c)) [] ∧
      (∀ r : Fin 4, RejCntRaw (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r.val]) nBlocks)) (s2 r)) ∧
      stack2.length = 25440 ∧ CountsAt25040 stack2 s2 ∧ KgPrologueStack (ab 0) rho stack2 ∧ GStackMatches st0 st1 (ab 0) rcBase c clampSpills stack2)
      (fun s2 stack2 hRaw2 hLen2 hCnts2 hPres2 => ⟨s2, stack2, rfl, rfl, hRaw2, hLen2, hCnts2,
        kgPrologueStack_of_pres2 hProl1 hLen2 (by decide) (by decide) hPres2,
        gStackMatches_of_pres hClampInit hLen2 (fun e he => hPres2 e.1 e.2.1.bytes (hSpDisj e he).1 (hSpDisj e he).2)⟩))
      (fun _ _ _ ⟨_, _, _, hEq, _⟩ => by cases hEq) ?_
    rintro _ _ _ _ ⟨s2, stack2, rfl, hEq, hRaw2, _, hCnts2, hProl2, hGStk2⟩; cases hEq
    refine clampGraph_bufReaches (fun i => (hRaw2 i).1) 7 clampBid (clampGArgs.map CVal.gval) _ clampSpills (fun _ => false) (fun _ => false) false stack2
      hClampChk (fun h => by cases h) (fun _ h => by cases h) (cEnvMatches_of_gvals clampGArgs) hGStk2 (fun e he => (hSpDisj e he).2) (by simpa using hCnts2)
      (fun stack3 ⟨idx, hLt⟩ hCore3 hCnts3 hPres3 => ⟨stack3, rfl, Or.inl ⟨fun i => clamp256 (s2 i), rfl, ⟨idx, by dsimp only; unfold clamp256; omega⟩,
        kgPrologueStack_of_pres2 hProl2 hCore3.1 (by decide) (by decide) hPres3, hCore3, hCnts3, fun r => rejCntClamped_of_raw (hRaw2 r)⟩⟩)
      (fun stack3 hGe3 hCore3 _ hPres3 => ⟨stack3, rfl, Or.inr ⟨rfl, fun r hr => (rejCntRaw_iff_ge256 (hRaw2 ⟨r, hr⟩)).mp (hGe3 ⟨r, hr⟩),
        kgPrologueStack_of_pres2 hProl2 hCore3.1 (by decide) (by decide) hPres3⟩⟩)
  refine jump_of_bufReaches hStep hReach ?_ (fun _ _ _ h => by rcases h with ⟨_, _, ⟨_, hEq, _⟩ | ⟨hEq, _⟩⟩ <;> cases hEq)
  rintro _ _ _ _ ⟨stack3, rfl, ⟨s1, hEq, hLt, hProl3, hCore3, hCnts3, hCl3⟩ | ⟨hEq, hAllGe, hProl3⟩⟩
  · cases hEq; rw [interpBufMem_singleton_init, b88GArgs_retag (t01 := t01) (t23 := t23) h00 h10 h01 h11]
    exact hJump88 s1 stack3 hLt hProl3 (gStackMatches_retag_refillCore (t01 := t01) (t23 := t23) h00 h10 h01 h11 hCore3) hCnts3 hCl3
  · cases hEq; rw [interpBufMem_singleton_init]; exact hJump144 stack3 hAllGe hProl3

private theorem refill_rej2_clamp2_wpBlockStep {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {jump : BlockId → List Val → SepProp}
    (hStep : ∀ b vs, wpBlockStep arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) jump b vs ⊢ jump b vs)
    {rho : List (BitVec 8)} {c extra : Nat} {s0 : Fin 4 → Nat} {stack : List (BitVec 8)} (hProl : KgPrologueStack (ab 0) rho stack)
    (hGStk : GStackMatches (kgRefillSt0 (kgLaneSt rho c 0 extra) (kgLaneSt rho c 2 extra)) (kgRefillSt1 (kgLaneSt rho c 1 extra) (kgLaneSt rho c 3 extra)) (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c (refillCoreSpills 0 1) stack)
    (hCnts : CountsAt25040 stack s0) (hClamped : ∀ r : Fin 4, RejCntClamped (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r.val]) (extra + 3))) (s0 r))
    (hJump88 : ∀ (s1 : Fin 4 → Nat) (stack' : List (BitVec 8)), (∃ r : Fin 4, s1 r < 256) → KgPrologueStack (ab 0) rho stack' →
      GStackMatches (kgRefillSt0 (kgLaneSt rho c 0 (extra + 1)) (kgLaneSt rho c 2 (extra + 1))) (kgRefillSt1 (kgLaneSt rho c 1 (extra + 1)) (kgLaneSt rho c 3 (extra + 1))) (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c (refillCoreSpills 0 1) stack' →
      CountsAt25040 stack' s1 → (∀ r : Fin 4, RejCntClamped (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r.val]) (extra + 1 + 3))) (s1 r)) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
        jump 88 (b88GArgs.map (GVal.eval (kgRefillSt0 (kgLaneSt rho c 0 (extra + 1)) (kgLaneSt rho c 2 (extra + 1))) (kgRefillSt1 (kgLaneSt rho c 1 (extra + 1)) (kgLaneSt rho c 3 (extra + 1))) (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c)))
    (hJump144 : ∀ stack' : List (BitVec 8), (∀ r < 4, 256 ≤ (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r]) (extra + 1 + 3))).length) →
      KgPrologueStack (ab 0) rho stack' → (ptsTo (ab 0) .full stack' ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
        jump 144 (b144GArgs.map (GVal.eval (kgRefillSt0 (kgLaneSt rho c 0 extra) (kgLaneSt rho c 2 extra)) (kgRefillSt1 (kgLaneSt rho c 1 extra) (kgLaneSt rho c 3 extra)) (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c))) :
    (ptsTo (ab 0) .full stack ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
      wpBlockStep arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) jump
        88 (b88GArgs.map (GVal.eval (kgRefillSt0 (kgLaneSt rho c 0 extra) (kgLaneSt rho c 2 extra)) (kgRefillSt1 (kgLaneSt rho c 1 extra) (kgLaneSt rho c 3 extra)) (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c)) := by
  refine refillPhase_b88_wpBlockStep hStep hGStk fun args1 stack1 hArgs1 hB102 h2048 h2352 h2368 hSq0 hSq1 hSq2 hSq3 hP64 hP192 _ hP25040 => ?_
  rw [gEnvMatches_eq_map_eval hArgs1 (by decide)]
  refine rejClamp_to_jump hStep (st0 := kgRefillSt0 (kgLaneSt rho c 0 extra) (kgLaneSt rho c 2 extra)) (st1 := kgRefillSt1 (kgLaneSt rho c 1 extra) (kgLaneSt rho c 3 extra))
    (st0' := kgRefillSt0 (kgLaneSt rho c 0 (extra + 1)) (kgLaneSt rho c 2 (extra + 1))) (st1' := kgRefillSt1 (kgLaneSt rho c 1 (extra + 1)) (kgLaneSt rho c 3 (extra + 1)))
    (t01 := 2) (t23 := 3) (nBlocks := extra + 1 + 3) (rejBid := 102) (clampBid := 140)
    (keccakF1600_kgLaneSt rho c 0 extra).symm (keccakF1600_kgLaneSt rho c 1 extra).symm (keccakF1600_kgLaneSt rho c 2 extra).symm (keccakF1600_kgLaneSt rho c 3 extra).symm
    checkClamp2_ok (by decide) (kgPrologueStack_preserve hProl hB102.1 hP64 hP192)
    (gStackMatches_append hB102 ⟨hB102.1, fun e he => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> exact ⟨by decide, _, rfl, rfl, ‹_›⟩⟩)
    (fun Stop hSt => rej2_b102_b140_bufReaches (sqz := fun r => CryptoGames.SHA3.shake128BlockAt (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r.val]) (extra + 3)) hB102.1
      (fun r => by rw [slice_subrange hP25040 (by omega) (by omega)]; exact hCnts r) hClamped
      (fun ⟨r, hr⟩ => by interval_cases r <;> [simpa [keccakExtractRate_kgLaneSt] using hSq0; simpa [keccakExtractRate_kgLaneSt] using hSq1; simpa [keccakExtractRate_kgLaneSt] using hSq2; simpa [keccakExtractRate_kgLaneSt] using hSq3])
      (fun s2 st2 hR2 => hSt s2 st2 fun r => by rw [show extra + 1 + 3 = (extra + 3) + 1 by omega, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_shake128FirstBlocks_succ]; exact hR2 r))
    hJump88 hJump144

private theorem init_rej1_clamp1_wpBlockPartial {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {rho : List (BitVec 8)} {c : Nat} {stack : List (BitVec 8)}
    (hab : (ab 0).toNat + 25440 ≤ 2 ^ 64) (hRho : rho.length = 32) (hc : c < 4) (hProl : KgPrologueStack (ab 0) rho stack)
    (hJump88 : ∀ (s1 : Fin 4 → Nat) (stack' : List (BitVec 8)), (∃ r : Fin 4, s1 r < 256) → KgPrologueStack (ab 0) rho stack' →
      GStackMatches (kgRefillSt0 (kgLaneSt rho c 0 0) (kgLaneSt rho c 2 0)) (kgRefillSt1 (kgLaneSt rho c 1 0) (kgLaneSt rho c 3 0)) (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c (refillCoreSpills 0 1) stack' →
      CountsAt25040 stack' s1 → (∀ r : Fin 4, RejCntClamped (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r.val]) 3)) (s1 r)) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
        wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False)
          88 (b88GArgs.map (GVal.eval (kgRefillSt0 (kgLaneSt rho c 0 0) (kgLaneSt rho c 2 0)) (kgRefillSt1 (kgLaneSt rho c 1 0) (kgLaneSt rho c 3 0)) (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c)))
    (hJump144 : ∀ stack' : List (BitVec 8), (∀ r < 4, 256 ≤ (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r]) 3)).length) →
      KgPrologueStack (ab 0) rho stack' → (ptsTo (ab 0) .full stack' ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
        wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False)
          144 (b144GArgs.map (GVal.eval (kgInitSt0 rho c) (kgInitSt1 rho c) (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c))) :
    (ptsTo (ab 0) .full stack ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
      wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False)
        4 (b4Args (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c) :=
  initialPhase_b4_b43_wpBlockPartial hab hRho hc hProl fun _ hProl1 hCore1 hExtra1 _ hZero hSqz1 =>
    rejClamp_to_jump (fun b vs => ProofLib.V4.wpBlockPartial_fold arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) b vs)
      (st0 := kgInitSt0 rho c) (st1 := kgInitSt1 rho c) (st0' := kgRefillSt0 (kgLaneSt rho c 0 0) (kgLaneSt rho c 2 0)) (st1' := kgRefillSt1 (kgLaneSt rho c 1 0) (kgLaneSt rho c 3 0))
      (t01 := 5) (t23 := 7) (nBlocks := 3) (rejBid := 43) (clampBid := 81)
      (kgLaneSt_zero_eq (c := c) (r := 0) hRho).symm (kgLaneSt_zero_eq (c := c) (r := 1) hRho).symm (kgLaneSt_zero_eq (c := c) (r := 2) hRho).symm (kgLaneSt_zero_eq (c := c) (r := 3) hRho).symm
      checkClamp1_ok (by decide) hProl1 (gStackMatches_append hCore1 hExtra1)
      (fun _ hSt => rej1_b43_b81_bufReaches hProl1.len hZero (fun r => hSqz1 r.val r.isLt) hSt) hJump88 hJump144

private theorem terminatingCol_b4_b4_wpBlockPartial {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {rho : List (BitVec 8)} {c : Nat} {stack : List (BitVec 8)}
    (hab : (ab 0).toNat + 25440 ≤ 2 ^ 64) (hRho : rho.length = 32) (hc : c < 3) (hTerm : Col4Terminates rho c) (hProl : KgPrologueStack (ab 0) rho stack)
    (hCont : ∀ stack', KgPrologueStack (ab 0) rho stack' → (ptsTo (ab 0) .full stack' ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
      wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) 4 (b4Args (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) (c + 1))) :
    (ptsTo (ab 0) .full stack ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
      wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) 4 (b4Args (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c) := by
  rcases col4_budget_of_terminates hTerm with ⟨W, hW⟩
  simp only [List.take_of_length_le (show rho.length ≤ 32 by omega)] at hW
  have hRefill : ∀ (fuel extra : Nat) (s0 : Fin 4 → Nat) (stk : List (BitVec 8)), extra + fuel = W → (∃ r : Fin 4, s0 r < 256) →
      KgPrologueStack (ab 0) rho stk →
      GStackMatches (kgRefillSt0 (kgLaneSt rho c 0 extra) (kgLaneSt rho c 2 extra)) (kgRefillSt1 (kgLaneSt rho c 1 extra) (kgLaneSt rho c 3 extra)) (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c (refillCoreSpills 0 1) stk →
      CountsAt25040 stk s0 → (∀ r : Fin 4, RejCntClamped (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r.val]) (extra + 3))) (s0 r)) →
      (ptsTo (ab 0) .full stk ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
        wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False)
          88 (b88GArgs.map (GVal.eval (kgRefillSt0 (kgLaneSt rho c 0 extra) (kgLaneSt rho c 2 extra)) (kgRefillSt1 (kgLaneSt rho c 1 extra) (kgLaneSt rho c 3 extra)) (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c)) := by
    intro fuel; induction fuel with
    | zero => intro extra s0 _ hEq ⟨r, hLt⟩ _ _ _ hCl; have hEx : extra = W := (by omega); subst hEx; have := (rejCntClamped_iff_ge256 (hCl r)).mpr (hW r.val r.isLt); omega
    | succ fuel ih =>
      intro extra s0 stk hEq _ hP hG hC hCl
      refine AtomSep.Entails.trans ?_ (ProofLib.V4.wpBlockPartial_fold arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) 88 _)
      exact refill_rej2_clamp2_wpBlockStep (fun b vs => ProofLib.V4.wpBlockPartial_fold arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) b vs)
        hP hG hC hCl (fun s1 stk1 => ih (extra + 1) s1 stk1 (by omega))
        (fun stk1 _ hP1 => colFinishGraph_wpBlockPartial hc hab 12 144 b144CfArgs false _ stk1 checkColFinish_ok cfEnvMatches_b144GArgs hP1 (fun h => by cases h) hCont)
  exact init_rej1_clamp1_wpBlockPartial hab hRho (by omega) hProl
    (fun s1 stk1 hLt1 hP1 hG1 hC1 hCl1 => hRefill W 0 s1 stk1 (by omega) hLt1 hP1 hG1 hC1 (by simpa using hCl1))
    (fun stk1 _ hP1 => colFinishGraph_wpBlockPartial hc hab 12 144 b144CfArgs false _ stk1 checkColFinish_ok cfEnvMatches_b144GArgs hP1 (fun h => by cases h) hCont)

private theorem divergingCol_b4_wpBlockPartial {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {rho : List (BitVec 8)} {c0 : Nat} {stack : List (BitVec 8)}
    (hab : (ab 0).toNat + 25440 ≤ 2 ^ 64) (hRho : rho.length = 32) (hc0 : c0 < 4) (hDiv : ¬ Col4Terminates rho c0)
    (hProl : KgPrologueStack (ab 0) rho stack) :
    (ptsTo (ab 0) .full stack ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
      wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False)
        4 (b4Args (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c0) := by
  let rcBase := (kyberKgDivEnvCtx pl).symAddr 4
  have hTakeRho : rho.take 32 = rho := List.take_of_length_le (by omega)
  let Inv : List Val → SepProp := fun vs =>
    ∃ₛ extra : Nat, ∃ₛ s0 : Fin 4 → Nat, ∃ₛ stk : List (BitVec 8),
      ⌜vs = b88GArgs.map (GVal.eval (kgRefillSt0 (kgLaneSt rho c0 0 extra) (kgLaneSt rho c0 2 extra)) (kgRefillSt1 (kgLaneSt rho c0 1 extra) (kgLaneSt rho c0 3 extra)) (ab 0) rcBase c0) ∧
       KgPrologueStack (ab 0) rho stk ∧
       GStackMatches (kgRefillSt0 (kgLaneSt rho c0 0 extra) (kgLaneSt rho c0 2 extra)) (kgRefillSt1 (kgLaneSt rho c0 1 extra) (kgLaneSt rho c0 3 extra)) (ab 0) rcBase c0 (refillCoreSpills 0 1) stk ∧
       CountsAt25040 stk s0 ∧
       ∀ r : Fin 4, RejCntClamped (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c0, BitVec.ofNat 8 r.val]) (extra + 3))) (s0 r)⌝ ∗
      ptsTo (ab 0) .full stk ∗ ptsTo rcBase .discarded keccakRcAtom.bytes
  have hMkInv : ∀ extra s0 stk, KgPrologueStack (ab 0) rho stk →
      GStackMatches (kgRefillSt0 (kgLaneSt rho c0 0 extra) (kgLaneSt rho c0 2 extra)) (kgRefillSt1 (kgLaneSt rho c0 1 extra) (kgLaneSt rho c0 3 extra)) (ab 0) rcBase c0 (refillCoreSpills 0 1) stk →
      CountsAt25040 stk s0 → (∀ r : Fin 4, RejCntClamped (CryptoGames.MLKEM.parseRej12Candidates (CryptoGames.MLKEM.shake128FirstBlocks (rho ++ [BitVec.ofNat 8 c0, BitVec.ofNat 8 r.val]) (extra + 3))) (s0 r)) →
      (ptsTo (ab 0) .full stk ∗ ptsTo rcBase .discarded keccakRcAtom.bytes) ⊢
        Inv (b88GArgs.map (GVal.eval (kgRefillSt0 (kgLaneSt rho c0 0 extra) (kgLaneSt rho c0 2 extra)) (kgRefillSt1 (kgLaneSt rho c0 1 extra) (kgLaneSt rho c0 3 extra)) (ab 0) rcBase c0)) := by
    intro extra s0 stk hP hG hC hCl
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ extra)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ s0)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ stk)
    ipm enter as [hS, hRc]; ipm goal split
    · exact ⟨rfl, hP, hG, hC, hCl⟩
    · ipm frame!
  refine init_rej1_clamp1_wpBlockPartial hab hRho hc0 hProl (fun s1 stk1 _ hP1 hG1 hC1 hCl1 => ?_)
    (fun _ hAllGe _ => False.elim (false_of_not_col4Terminates_all256 hDiv (extra := 0) (by simpa [hTakeRho] using hAllGe)))
  refine AtomSep.Entails.trans (hMkInv 0 s1 stk1 hP1 hG1 hC1 (by simpa using hCl1))
    (ProofLib.V4.wpBlockPartial_loop arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) 88 Inv ?_ _)
  intro jump hInv _ hStep vs
  refine AtomSep.sepExists_elim fun extra => AtomSep.sepExists_elim fun s0 => AtomSep.sepExists_elim fun stk => ?_
  ipm enter as [pure hInvEq, hS, hRc]; rcases hInvEq with ⟨rfl, hP, hG, hC, hCl⟩
  refine AtomSep.Entails.trans (by ipm frame!) (refill_rej2_clamp2_wpBlockStep hStep hP hG hC hCl
    (fun s2 stk2 _ hP2 hG2 hC2 hCl2 => AtomSep.Entails.trans (hMkInv (extra + 1) s2 stk2 hP2 hG2 hC2 hCl2) (hInv _))
    (fun _ hAllGe _ => False.elim (false_of_not_col4Terminates_all256 hDiv (extra := extra + 1) (by simpa [hTakeRho] using hAllGe))))

private theorem kyberKg_v5_div_body {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {dqSeed : Dfrac} {outPtr seedPtr : BitVec 64}
    {seed : List.Vector (BitVec 8) 64} (hab : (ab 0).toNat + 25440 ≤ 2 ^ 64) (habAlign : (ab 0).toNat % 16 = 0)
    (hSeedBnd : seedPtr.toNat + 32 ≤ 2 ^ 64) (hdiv : ¬ Kyber1024KeyGenTerminates seed) :
    (ptsToUninit (ab 0) 25440 ∗ ptsTo seedPtr dqSeed (seed.toList.take 32) ∗ KyberKgSampleRoCtx (kyberKgDivEnvCtx pl)) ⊢
      wpFnPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) [.int .w64 outPtr, .int .w64 seedPtr] := by
  refine prologue_b0_b4_wpBlockPartial hab habAlign hSeedBnd fun stack0 hProl0 => ?_
  set rho := (sha3_512List (seed.toList.take 32)).take 32
  have hRhoLen : rho.length = 32 := by simp [rho]
  rcases exists_first_div_col hdiv with ⟨c0, hc0, hPrev, hDivC0⟩
  have hLoop : ∀ (rem c : Nat) (stk : List (BitVec 8)), c + rem = c0 → KgPrologueStack (ab 0) rho stk →
      (ptsTo (ab 0) .full stk ∗ ptsTo ((kyberKgDivEnvCtx pl).symAddr 4) .discarded keccakRcAtom.bytes) ⊢
        wpBlockPartial arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ _ => False) 4 (b4Args (ab 0) ((kyberKgDivEnvCtx pl).symAddr 4) c) := by
    intro rem; induction rem with
    | zero => intro c stk hEq hP; have hCeq : c = c0 := (by omega); subst hCeq; exact divergingCol_b4_wpBlockPartial hab hRhoLen hc0 hDivC0 hP
    | succ rem ih => intro c stk hEq hP; exact terminatingCol_b4_b4_wpBlockPartial hab hRhoLen (by omega) (hPrev c (by omega)) hP (fun stk' => ih (c + 1) stk' (by omega))
  exact hLoop c0 0 stack0 (by omega) hProl0

private theorem kyberKeyGenLoadedCtx_sampleRo (pl : LinkPlacement) :
    KyberKeyGenLoadedCtx pl ⊢ KyberKgSampleRoCtx (kyberKgDivEnvCtx pl) := by
  refine AtomSep.Entails.trans (show KyberKeyGenLoadedCtx pl ⊢ (KyberKeyGenDefs.KyberKeyGenSampleRoCtx pl ∗ AtomSep.ObjLink.RODataAtomLoaded keccakRcAtom pl) from by
    ipm enter as [pers hctx]; ipm goal split
    · ipm goal apply by ctx_sampleRo pl; ipm goal assumption
    · ipm goal apply by ctx_keccakRc pl; ipm goal assumption) ?_
  simp only [KyberKeyGenDefs.KyberKeyGenSampleRoCtx, KyberKgSampleRoCtx, kyberKgDivEnvCtx, kyberKgDivSymAddr, kyberKgDivDataAtomId]
  ipm enter as [[ha, hb, hc, hd, he], hrc]
  ipm have ha' consuming ha by AtomSep.ObjLink.roDataAtomLoaded_noRelocs (atom := Generated.Crypto.cst16_off2910Atom) (by rfl) (by decide)
  ipm have hb' consuming hb by AtomSep.ObjLink.roDataAtomLoaded_noRelocs (atom := Generated.Crypto.cst16_off2920Atom) (by rfl) (by decide)
  ipm have hc' consuming hc by AtomSep.ObjLink.roDataAtomLoaded_noRelocs (atom := Generated.Crypto.cst16_off2930Atom) (by rfl) (by decide)
  ipm have hd' consuming hd by AtomSep.ObjLink.roDataAtomLoaded_noRelocs (atom := Generated.Crypto.cst16_off2940Atom) (by rfl) (by decide)
  ipm have he' consuming he by AtomSep.ObjLink.roDataAtomLoaded_noRelocs (atom := Generated.Crypto.cst16_off2950Atom) (by rfl) (by decide)
  ipm have hrc' consuming hrc by AtomSep.ObjLink.roDataAtomLoaded_noRelocs (atom := keccakRcAtom) (by rfl) (by decide +kernel)
  ipm frame!

private def kyberKeyGenInnerDivSpec (dqSeed : Dfrac) (outPtr seedPtr : BitVec 64) (seed : List.Vector (BitVec 8) 64) : AbiSpec where
  stackNeed := 26736; pre rb := ⌜rb.x0 = outPtr ∧ rb.x1 = seedPtr⌝ ∗ ptsToUninit outPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList; post _ _ := ⌜False⌝

private def kyberKeyGenWrapDivSpec (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64) (seed : List.Vector (BitVec 8) 64) : AbiSpec where
  stackNeed := 26736; pre rb := ⌜rb.x8 = sretPtr ∧ rb.x0 = seedPtr⌝ ∗ ptsToUninit sretPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList; post _ _ := ⌜False⌝

private theorem kyber_keygen_neon_div_ok {pl : LinkPlacement} (hpl : KyberKeyGenPlacement pl)
    (dqSeed : Dfrac) (outPtr seedPtr : BitVec 64) (seed : List.Vector (BitVec 8) 64) (hdiv : ¬ Kyber1024KeyGenTerminates seed) :
    AbiCallOk (fun _ => False) (pl.atomAddr kyberKeyGenNeonAtom.id)
      (stopAllowedMon (partialStopMon (fun _ => False)) ∗ KyberKeyGenLoadedCtx pl) (kyberKeyGenInnerDivSpec dqSeed outPtr seedPtr seed) := by
  have hOk := abiCallOk_of_abiLowerSoundPartialMonNoTpidrWith (kyberKgDiv_lowerSound hpl)
    (spec := kyberKgDivInnerV4Spec pl dqSeed outPtr seedPtr seed) (by
      intro args ab ⟨sp0, hsp0Al, hAbEq⟩
      have hAlign : (ab 0).toNat % 16 = 0 := by
        rw [show ab 0 = sp0 + BitVec.ofInt 64 (-25600) by rw [hAbEq]; rfl, BitVec.toNat_add,
          show (BitVec.ofInt 64 (-25600)).toNat = 2 ^ 64 - 25600 by decide]; omega
      dsimp only [kyberKgDivInnerV4Spec]
      conv_lhs => rw [show allocaRes mlkemV5KyberKg_l1.allocas ab = (⌜(ab 0).toNat + 25440 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 25440 ∗ emp) from
        ProofLib.Arm64.V4.allocaRes_singleton (d := { size := 25440, align := 16 }) (ab := ab)]
      ipm enter as [_, [pure hArgsEq, _, hSeed, hRo], [pure hBnd, hStk, _]]; subst hArgsEq
      ipm have pure hVa borrowing hSeed by (by
        have hvb := AtomSep.ptsTo_va_bound (addr := seedPtr) (dq := dqSeed) (bs := seed.toList) (fun hNil => by have := seed.toList_length; rw [hNil] at this; simp at this)
        rwa [seed.toList_length] at hvb)
      have hUva : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
      have hSeedSplit : ptsTo seedPtr dqSeed seed.toList ⊢
          (ptsTo seedPtr dqSeed (seed.toList.take 32) ∗ ptsTo (seedPtr + 32#64) dqSeed (seed.toList.drop 32)) := by
        conv_lhs => rw [← List.take_append_drop 32 seed.toList]
        rw [AtomSep.ptsTo_append (by simp only [List.length_take, List.length_drop, seed.toList_length]; omega), show (seed.toList.take 32).length = 32 by simp]
        exact AtomSep.Entails.refl _
      ipm have [hSeed32, _] consuming hSeed by hSeedSplit
      ipm goal apply by AtomSep.Entails.trans (kyberKg_v5_div_body hBnd hAlign (by omega) hdiv)
        (wpFnPartial_mono arm64V4Arch .erased (kyberKgDivEnvCtx pl) {} mlkemV5KyberKg_l1 ab
          (fun _ => by ipm enter as [pure hF]; exact False.elim hF) (fun _ => by ipm enter as [pure hF]; exact False.elim hF) (fun _ _ h => h) _)
      ipm frame!)
  rw [AtomSep.AbiCallOk.def_iff] at hOk ⊢; intro rb stackAvail hsp hst
  refine AtomSep.Reaches.conseq ?_ (fun _ => by dsimp only [kyberKeyGenInnerDivSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, kyberKgDivInnerV4Spec]; ipm enter as [_, hEx]; ipm have exists rb', [_, _, _, pure hF] from hyp hEx; exact False.elim hF) (hOk rb stackAvail hsp hst)
  dsimp only [kyberKeyGenInnerDivSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, kyberKgDivInnerV4Spec]
  ipm enter as [[hStop, pers hCtx], hReg, hStk, [pure hRegsEq, hOut, hSeed]]; rcases hRegsEq with ⟨rfl, rfl⟩
  ipm have hRo borrowing hCtx by kyberKeyGenLoadedCtx_sampleRo pl
  have hEqArgs : readCallConvArgs mlkemV5KyberKg_cc rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
  ipm frame!

private def wrapDivEnvCtx (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64) (seed : List.Vector (BitVec 8) 64) : Arm64EnvCtx where
  symAddr _ := 0#64
  calls sym ccId spec := sym = 0 ∧ ccId = 1 ∧ spec = {
    cc := 1, pre := fun args => ⌜args = [.int .w64 sretPtr, .int .w64 seedPtr]⌝ ∗ ptsToUninit sretPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList, post := fun _ _ => ⌜False⌝ }
  callsInd _ _ _ := False

private theorem kyber1024_keygen_wrap_div_ok {pl : LinkPlacement} (hpl : KyberKeyGenPlacement pl)
    (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64) (seed : List.Vector (BitVec 8) 64) (hdiv : ¬ Kyber1024KeyGenTerminates seed) :
    AbiCallOk (fun _ => False) (pl.symAddr kyberKeyGenSym)
      (stopAllowedMon (partialStopMon (fun _ => False)) ∗ KyberKeyGenLoadedCtx pl) (kyberKeyGenWrapDivSpec dqSeed sretPtr seedPtr seed) := by
  rw [hpl.sym_kyber_keygen]
  let ctx' : SepProp := stopAllowedMon (partialStopMon (fun _ => False)) ∗ KyberKeyGenLoadedCtx pl
  have hVen : KyberKeyGenLoadedCtx pl ⊢ AtomVeneersLoaded kyberKeyGenAtom pl :=
    AtomSep.Entails.trans (by show KyberKeyGenLoadedCtx pl ⊢ emp; ipm enter as [_]; ipm frame!) (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hMem hKind => by
      have h1 := List.all_eq_true.mp (by decide : kyberKeyGenAtom.relocs.all (fun r => !(r.kind == .call26 || r.kind == .jump26) || r.offset == 8) = true) r hMem
      have hOff : r.offset = 8 := by rcases hKind with h | h <;> simp [h] at h1 <;> exact h1
      rw [hOff]; exact hpl.ven_wrap_0008)
  have hLower := mlkemV5KyberKeyGenWrap_lowerSoundWith (fun _ => False) pl ctx' (wrapDivEnvCtx dqSeed sretPtr seedPtr seed) 26736 (fun _ => 26736)
    (AtomSep.Entails.trans (by show ctx' ⊢ KyberKeyGenLoadedCtx pl; ipm enter as [_, h]; ipm goal exact h) (ctx_kyberKeyGen pl))
    (AtomSep.Entails.trans (by show ctx' ⊢ KyberKeyGenLoadedCtx pl; ipm enter as [_, h]; ipm goal exact h) hVen) (fun _ _ => Nat.le_refl 26736) (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [mlkemV5KyberKeyGenWrap_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; subst hMem
      rcases hCall with ⟨_, _, rfl⟩
      have hCcEq : calleeCc = (mlkemV5KyberKeyGenWrap_ccEntries[1]!).2 := by simpa [mlkemV5KyberKeyGenWrap_ccTable, mlkemV5KyberKeyGenWrap_ccEntries] using hCc.symm
      subst hCcEq
      refine ⟨rfl, ?_⟩
      change ctx' ⊢ FnSpecAt (fun _ => False) (pl.resolveTarget (AtomSep.ObjLink.TargetRef.atom kyberKeyGenNeonAtom.id 0) 0) _
      rw [show pl.resolveTarget (AtomSep.ObjLink.TargetRef.atom kyberKeyGenNeonAtom.id 0) 0 = pl.atomAddr kyberKeyGenNeonAtom.id by
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]]
      exact fnSpecAt_of_abiCallOk_v4_cc20_bupd hSig (Nat.le_refl 26736)
        (fun rb => by dsimp only [kyberKeyGenInnerDivSpec]; ipm enter as [pure hEq, hOut, hSeed]
                      have h0 : rb.x0 = sretPtr := by injection hEq with h1; injection h1
                      have h1 : rb.x1 = seedPtr := by injection hEq with _ h2; injection h2 with h3; injection h3
                      ipm update intro; ipm frame!)
        (fun _ _ => by ipm enter as [pure hF]; exact False.elim hF) (kyber_keygen_neon_div_ok hpl dqSeed sretPtr seedPtr seed hdiv))
  let callSpec : V4CallSpec SepProp := { cc := 1, pre := fun args => ⌜args = [.int .w64 sretPtr, .int .w64 seedPtr]⌝ ∗ ptsToUninit sretPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList, post := fun _ _ => ⌜False⌝ }
  have hOk := abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower (spec := { callSpec with cc := 0 }) (by
    intro args ab _; ipm enter as [[pure hArgsEq, hOut, hSeed], _]; subst hArgsEq; ipm exit; unfold ProofLib.V4.wpFnTerm
    refine AtomSep.Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold arm64V4Arch .erased ..)
    apply wpBlockStep_enter_arm64 (by decide : mlkemV5KyberKeyGenWrap_l2.blocks[0]? = some {
      params := [.int .w64, .int .w64], ops := [.pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 1], .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 4]], term := .tailCall 0 1 [0, 2] })
    iterate 4 apply wpOps_cons_pure_arm64
    simp only [wpOps, wpTerm, envGetList, envGet, evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.evalBinOp, Val.asInt, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map]
    ipm enter as [_, hOut, hSeed]; ipm goal exists callSpec; ipm goal split
    · exact ⟨rfl, rfl, rfl⟩
    · ipm goal split left [hOut, hSeed]
      · dsimp only [callSpec]; ipm frame!
      · ipm intro rets; ipm intro pure hF; exact False.elim hF)
  rw [AtomSep.AbiCallOk.def_iff] at hOk ⊢; intro rb stackAvail hsp hst
  refine AtomSep.Reaches.conseq ?_ (fun _ => by dsimp only [kyberKeyGenWrapDivSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec]; ipm enter as [_, hEx]; ipm have exists rb', [_, _, _, pure hF] from hyp hEx; exact False.elim hF) (hOk rb stackAvail hsp hst)
  dsimp only [kyberKeyGenWrapDivSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, callSpec]
  ipm enter as [hCtx, hReg, hStk, [pure hRegsEq, hOut, hSeed]]; rcases hRegsEq with ⟨rfl, rfl⟩
  have hEqArgs : readCallConvArgs mlkemV5KyberKeyGenWrap_cc rb = [.int .w64 rb.x8, .int .w64 rb.x0] := rfl
  ipm frame!

public theorem kyber1024_keygen_sampleNttStuckPost
    {pl : LinkPlacement} {rb : MachineRegs} {dqSeed : Dfrac}
    {seed : List.Vector (BitVec 8) 64} {stackNeed : Nat}
    (hpl : KyberKeyGenPlacement pl) (R : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 26736 ≤ stackNeed)
    (hdiv : ¬ Kyber1024KeyGenTerminates seed) :
    (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
      ptsToUninit rb.x8 4736 ∗ ptsTo rb.x0 dqSeed seed.toList ∗ R) ⊢
    SampleNttStuckPostKeygen pl (pl.symAddr kyberKeyGenSym) := by
  let P_entry : SepProp := KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsToUninit rb.x8 4736 ∗ ptsTo rb.x0 dqSeed seed.toList
  have hPart : (stopAllowedMon (partialStopMon (fun _ => False)) ∗ P_entry) ⊢ ExecAt (fun _ => False) (pl.symAddr kyberKeyGenSym) := by
    have hWrap := kyber1024_keygen_wrap_div_ok hpl dqSeed rb.x8 rb.x0 seed hdiv; rw [AtomSep.AbiCallOk.def_iff] at hWrap
    refine AtomSep.Entails.trans ?_
      (AtomSep.Reaches.to_execAt (hWrap rb stackNeed hsp hstack) fun _ => by dsimp only [kyberKeyGenWrapDivSpec]; ipm enter as [_, hEx]; ipm have exists rb', [_, _, _, pure hF] from hyp hEx; exact False.elim hF)
    ipm enter as [hStop, [hCtx, hReg, hStk, hOut, hSeed]]; dsimp only [kyberKeyGenWrapDivSpec]; ipm frame!
  have hCore : P_entry ⊢ SampleNttStuckPostKeygen pl (pl.symAddr kyberKeyGenSym) := by
    unfold SampleNttStuckPostKeygen; ipm enter as [hP]; ipm goal exists P_entry; ipm goal split; swap; · ipm goal exact hP
    intro onExit
    refine AtomSep.ExecAt.stop_of_partial_false_mt (rb := rb) (ptr := rb.x0) (dq := dqSeed) (bs := seed.toList)
      (by ipm enter as [_, hReg, _, _, hSeed]; ipm frame!) hPart fun u hRun hPc hRegs hMem hDiv => ⟨hRun, Or.inr ⟨hPc, ?_⟩, hDiv⟩
    have hx0 : u.readReg64 .x0 = rb.x0 := by simpa [AtomSep.MachineRegs.ofState, Arm64.CpuState.readReg64] using congrArg MachineRegs.x0 hRegs
    have hVec : (⟨u.mem.readBytes (u.readReg64 .x0) 64, SampleNttDivBase.readBytes_len_eq u.mem (u.readReg64 .x0) 64⟩ : List.Vector (BitVec 8) 64) = seed :=
      Subtype.ext (by change u.mem.readBytes (u.readReg64 .x0) 64 = seed.toList; rw [hx0]; simpa [seed.2] using hMem)
    simpa [hVec] using hdiv
  refine AtomSep.Entails.trans ?_
    (AtomSep.Entails.trans (AtomSep.sepConj_mono hCore (AtomSep.Entails.refl R)) (sampleNttStuckPostKeygen_absorb pl (pl.symAddr kyberKeyGenSym) R))
  dsimp only [P_entry]; ipm enter as [hc, hr, hs, ho, hsd, hR]; ipm frame!

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyberV5KeyGen
