/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
import ProofLib.Arm64.V4.Arm64ShallowBridges
import ProofLib.Arm64.V4.Arm64WpSteps
import ProofLib.Arm64.V4.Arm64ErasedSteps
public import LibsignalBinary.Proofs.Crypto.Spec
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize
import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps
import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridges
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesExt
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
import GeneratedLean.VDec.MlKemV5KyberEncDecomp
import GeneratedLean.CryptoAtoms
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Common.FastSep

open AsmCore.Process (ProcessOutcome)
open AtomSep (AbiCallOk AbiFlavor AbiSpec Dfrac Entails ExecAt MachineRegs Reaches SepNoStop SepPersistent SepProp StackBelow applyOptPState bupd bupd_frame_r bupd_intro bupd_mono bupd_trans emp emp_sepConj evalLogicalPure partialStopMon stopAllowedMon pers_dup ptsTo ptsToUninit ptsToUninit_length_le ptsToUninit_split ptsToUninit_zero ptsTo_append ptsTo_length_le ptsTo_nil ptsTo_split3 ptsTo_va_bound pure_elim pure_sepConj_elim_left pure_sepConj_elim_right pure_sepConj_intro_left regsOwn sepConj sepConj_assoc sepConj_comm sepConj_elim_left sepConj_elim_right sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepExists_sepConj_left sepForall_elim sepForall_intro sepImp sepImp_elim sepImp_intro sepImp_mono sepImp_pure_mp stopAllowed)
open AtomSep.ABI.V2 (CallSpec FnSpecAt)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement ObjDataAtom RODataAtomLoaded dataAtomRealizesSliceFor_noRelocs_eq dataAtomRealizesSlice_eq_for step_atom_pure_noReloc step_atom_tail_jump26)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates Shake128SeedTerminates mlkemQ parseRej12Candidates shake128FirstBlocks)
open CryptoGames.SHA3 (KeccakState keccakAbsorb keccakAbsorbBlock keccakExtractRate keccakF1600 keccakF1600Round keccakPadBlocks keccakPermuteN keccakRoundConstants keccakSponge keccakZeroState packLane64 sha3_256List sha3_512List shake128BlockAt unpackLane64)
open GeneratedLean.VDec.MlKemV5KyberEncDecomp (mlkemV5KyberEnc_atom_ok mlkemV5KyberEnc_cc mlkemV5KyberEnc_ccTable mlkemV5KyberEnc_hints mlkemV5KyberEnc_l1 mlkemV5KyberEnc_no_tpidr)
open LibsignalBinary.Generated.Crypto (cst16_off2540Atom cst16_off2550Atom cst16_off2560Atom cst16_off2570Atom cst16_off2580Atom cst16_off2590Atom rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj48_Kh6_ECsfhQiQHXAZCx_14libcrux_ml_kemAtomId rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj88_Kh6_ECsfhQiQHXAZCx_14libcrux_ml_kemAtomId)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps (ConstantTimeOpsCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonLoadedCtx KeccakNeonPlacement dualLane keccak2_136_06Atom keccak2_72_06Atom keccakRcAtom lane64_dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute (KExitDesc KParamDesc evalLoopExitArgs evalLoopParams)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts keccak2_136_06SingleSpec keccak2_72_06SingleSpec keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024LoadedCtx Kyber1024Placement encapsNeonCallOffs kyberCtx_keccak2_136_06_single_ok kyberCtx_keccak2_72_06_single_ok kyberCtx_memcpy_ok kyberCtx_memcpy_uninit_ok kyberCtx_memset_ok kyberCtx_memset_uninit_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (lookupNat)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak (KeccakLoopCfg RVal bufReaches_rejLadderWith_flat_of_check checkKeccak24Flat checkRejLadderWith jump_keccak24_flat_of_check jump_of_bufReaches)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine (ExtBuf ExtBufsMatch ExtVal NatTrie StackSeg allocaMapOfBase allocaMapOfBase_sound bv64_add_ofNat_add extBufsMatch_cons extBufsMatch_cons_elim extBufsMatch_nil extBufsMatch_nil_elim extEnvAllExact get?_idxTreeOfList idxTreeOfList interpBufMem_singleton_init interpStackSegs list_slice_eq_of_getElem? lookupNat_mem lookupSlot materializeStackSegs memWBeq memWBeq_eq_beq ptsTo_merge_slice ptsTo_split_slice stepExtOpsFast symMapOfBase symMapOfBase_sound updateBytes_length updateBytes_slice_disjoint updateBytes_slice_eq wpOps_of_stepExtOpsFast)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (dup2x64 kyberEncapsAtom kyberEncapsNeonAtom lane64_dup2x64)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (KyberDecapsRodataCtx KyberEncapsRodataCtx keccakRcAtom_bytes_len)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize (Deserialize11Ctx)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttDivergesAtPl SampleNttExcuseCtx SampleNttStuckPost reaches_of_sampleNttStuck)
open LibsignalBinary.Proofs.Crypto.Spec (kyberEncapsSym)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (keccakPermuteN_succ_right packHalfwordsLE packHalfwordsLE_cons parseRej12Candidates_append parseRej12Candidates_eq_chunk24 parseRej12Candidates_shake128FirstBlocks_succ parseRej12Candidates_shake128_mono parseRej12Chunk24 parseRej12Chunk24_length_le_16 shake128BlockAt_length shake128FirstBlocks_length shake128FirstBlocks_three)
open VerifiedLibraries.MuslRust (memcpySpec memcpyUninitSpec memsetSpec memsetUninitSpec)

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyberV5Encaps

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open ProofLib.V4 hiding IdxTree

/-! ## Section 1: `SepNoStop` for `Kyber1024LoadedCtx` & Context Projections -/

private instance instSepNoStopKyberEncapsRodataCtx (pl : LinkPlacement) :
    SepNoStop (KyberEncapsRodataCtx pl) := by
  unfold KyberEncapsRodataCtx; infer_instance

private instance instSepNoStopKyberDecapsRodataCtx (pl : LinkPlacement) :
    SepNoStop (KyberDecapsRodataCtx pl) := by
  unfold KyberDecapsRodataCtx; infer_instance

private instance instSepNoStopKeccakNeonLoadedCtx (pl : LinkPlacement) :
    SepNoStop (KeccakNeonLoadedCtx pl) := by
  unfold KeccakNeonLoadedCtx; infer_instance

private instance instSepNoStopDeserialize11Ctx (pl : LinkPlacement) :
    SepNoStop (Deserialize11Ctx pl) := by
  unfold Deserialize11Ctx; infer_instance

private instance instSepNoStopConstantTimeOpsCtx (pl : LinkPlacement) :
    SepNoStop (ConstantTimeOpsCtx pl) := by
  unfold ConstantTimeOpsCtx ConstantTimeSelect.IsNonZeroCtx; infer_instance

private instance instSepNoStopKyber1024LoadedCtx (pl : LinkPlacement) :
    SepNoStop (Kyber1024LoadedCtx pl) := by
  unfold Kyber1024LoadedCtx; infer_instance

private theorem sep_drop_left (P Q : SepProp) : (P ∗ Q) ⊢ Q := by
  rw [sepConj_comm]; exact sepConj_elim_left Q P

private theorem sep_drop_all (P : SepProp) : P ⊢ emp := by
  simpa [emp_sepConj] using sepConj_elim_left emp P

private theorem kyberCtx_encaps_code (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberEncapsAtom pl := by
  unfold Kyber1024LoadedCtx
  exact sepConj_elim_left _ _

private theorem kyberCtx_encaps_neon_code (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl := by
  unfold Kyber1024LoadedCtx
  refine AtomSep.Entails.trans (sep_drop_left _ _) (sepConj_elim_left _ _)

private theorem kyberCtx_keccakRc (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded keccakRcAtom pl := by
  unfold Kyber1024LoadedCtx KeccakNeonLoadedCtx
  refine AtomSep.Entails.trans (by sep_perm) (sepConj_elim_left _ _)

/-! ## Section 2: PR #2448 Partial Lowering Bridge for `mlkemV5KyberEnc_l1` -/

private def kyberEncDivSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match mlkemV5KyberEnc_hints.dataRefs.find? (fun d => d.sym == s) with
  | some d => pl.resolveTarget d.target d.addend - BitVec.ofInt 64 d.symAddend
  | none =>
    match mlkemV5KyberEnc_hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => 0#64

private def kyberEncDivCalleeStack (d : Arm64AtomCalleeDesc) : Nat :=
  match d.sym with
  | 0 => 1136
  | 1 => 1136
  | 2 => 0
  | 4 => 0
  | _ => 1136

private def bupdPreAbi (spec : AbiSpec) : AbiSpec :=
  { spec with pre := fun rb => |==> spec.pre rb }

private theorem abiCallOk_bupd_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (h : AbiCallOk onExit entry ctx spec flavor) :
    AbiCallOk onExit entry ctx (bupdPreAbi spec) flavor := by
  cases flavor <;>
  · intro rb cap hsp hcap
    refine AtomSep.Reaches.bupd_left ?_ (h rb cap hsp hcap)
    dsimp only [bupdPreAbi]
    refine AtomSep.Entails.trans (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗ |==> spec.pre rb)
      (by sep_perm) ?_
    exact AtomSep.Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono (by sep_perm))

private def ofAbiSpecRet1 (ccId : CallConvId) (cc : CallConv Arm64Loc) (abi : AbiSpec) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args => abi.pre (writeCallConvLocs {} cc.argLocs args)
  post := fun args rets =>
    match rets with
    | [rv] =>
      match rv with
      | .int .w64 x =>
        abi.post (writeCallConvLocs {} cc.argLocs args)
          (writeCallConvLocs {} cc.retLocs [.int .w64 x])
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private def kyberEncDivEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := kyberEncDivSymAddr pl
  callConvs := mlkemV5KyberEnc_ccTable
  calls sym ccId spec :=
    match sym, ccId with
    | 0, 1 =>
      ∃ (dqDesc dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8)),
        spec = ofAbiSpecRet1 1 (aapcs64CallConv 3 1 0 0 false)
          (bupdPreAbi (keccak2_136_06SingleSpec dqDesc dq p msg))
    | 1, 1 =>
      ∃ (dqDesc dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8)),
        spec = ofAbiSpecRet1 1 (aapcs64CallConv 3 1 0 0 false)
          (bupdPreAbi (keccak2_72_06SingleSpec dqDesc dq p msg))
    | 2, 1 =>
      spec = ofAbiSpecRet1 1 (aapcs64CallConv 3 1 0 0 false) (bupdPreAbi memsetUninitSpec) ∨
      ∃ oldBs : List (BitVec 8),
        spec = ofAbiSpecRet1 1 (aapcs64CallConv 3 1 0 0 false) (memsetSpec oldBs)
    | 4, 1 =>
      (∃ (dq : Dfrac) (srcBs : List (BitVec 8)),
        spec = ofAbiSpecRet1 1 (aapcs64CallConv 3 1 0 0 false)
          (bupdPreAbi (memcpyUninitSpec dq srcBs))) ∨
      (∃ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
        spec = ofAbiSpecRet1 1 (aapcs64CallConv 3 1 0 0 false) (memcpySpec dq dstBs srcBs))
    | _, _ => False
  callsInd := fun _ _ _ => False

private theorem kyberEncDiv_live_blocks_lt_44288 :
    ∀ bh ∈ mlkemV5KyberEnc_hints.blocks, bh.dead = false → bh.off + bh.insnsLen * 4 ≤ 44288 := by
  have hB : mlkemV5KyberEnc_hints.blocks.all
      (fun bh => bh.dead || decide (bh.off + bh.insnsLen * 4 ≤ 44288)) = true := by
    set_option maxRecDepth 4000 in decide
  intro bh hbh hnd
  have h := List.all_eq_true.mp hB bh hbh
  simpa [hnd] using h

private theorem kyberEncDiv_relocs_lt_44288_in_offs :
    ∀ r ∈ kyberEncapsNeonAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset < 44288 →
      r.offset ∈ encapsNeonCallOffs := by
  have hB : kyberEncapsNeonAtom.relocs.all (fun r =>
      if (r.kind == .call26 || r.kind == .jump26) && decide (r.offset < 44288)
      then encapsNeonCallOffs.contains r.offset
      else true) = true := by decide
  intro r hmem hkind hlt
  have hR := List.all_eq_true.mp hB r hmem
  have hK : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  simp only [hK, hlt, decide_true, Bool.and_self, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hR
  exact hR

private theorem kyberEncDiv_live_relocs_in_offs :
    ∀ r ∈ kyberEncapsNeonAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset mlkemV5KyberEnc_hints r.offset →
      r.offset ∈ encapsNeonCallOffs := by
  intro r hmem hkind hlive
  rcases hlive with ⟨bh, hbh, hnd, _, hhi⟩
  have hlt : r.offset < 44288 := Nat.lt_of_lt_of_le hhi (kyberEncDiv_live_blocks_lt_44288 bh hbh hnd)
  exact kyberEncDiv_relocs_lt_44288_in_offs r hmem hkind hlt

private theorem kyberEncDiv_liveVeneers_ok {pl : LinkPlacement} (hpl : Kyber1024Placement pl) :
    Kyber1024LoadedCtx pl ⊢ AtomLiveVeneersLoaded kyberEncapsNeonAtom mlkemV5KyberEnc_hints pl := by
  refine AtomSep.Entails.trans (sep_drop_all _) (atomLiveVeneersLoaded_of_relocs ?_)
  intro r hmem hkind hlive
  exact hpl.veneer_encaps r.offset (kyberEncDiv_live_relocs_in_offs r hmem hkind hlive)

private theorem kyberEncDiv_dataRefs_find :
    ∀ desc ∈ mlkemV5KyberEnc_hints.dataRefs,
      mlkemV5KyberEnc_hints.dataRefs.find? (fun d => d.sym == desc.sym) = some desc := by
  decide

private theorem kyberEncDiv_dataRefs_ok (pl : LinkPlacement) :
    ∀ desc ∈ mlkemV5KyberEnc_hints.dataRefs,
      (kyberEncDivEnvCtx pl).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
  intro desc hmem
  simp only [kyberEncDivEnvCtx, kyberEncDivSymAddr, kyberEncDiv_dataRefs_find desc hmem]
  bv_omega

private theorem kyberEncDiv_syms_find :
    ∀ desc ∈ mlkemV5KyberEnc_hints.syms,
      mlkemV5KyberEnc_hints.dataRefs.find? (fun d => d.sym == desc.sym) = none ∧
      mlkemV5KyberEnc_hints.syms.find? (fun d => d.sym == desc.sym) = some desc := by
  decide

private theorem kyberEncDiv_syms_ok (pl : LinkPlacement) :
    ∀ desc ∈ mlkemV5KyberEnc_hints.syms,
      (kyberEncDivEnvCtx pl).symAddr desc.sym =
        pl.resolveTarget desc.target desc.addend := by
  intro desc hmem
  obtain ⟨hNone, hFind⟩ := kyberEncDiv_syms_find desc hmem
  simp only [kyberEncDivEnvCtx, kyberEncDivSymAddr, hNone, hFind]

set_option maxRecDepth 8000 in
private theorem kyberEncDiv_partialProgress :
    checkArm64AtomPartialProgress mlkemV5KyberEnc_hints mlkemV5KyberEnc_l1 = true := by
  decide

private theorem kyberEncDiv_callee_ok {pl : LinkPlacement} {calleeCc : CallConv Arm64Loc} {sig : AtomSep.ABI.V2.CallSig}
    {entry : BitVec 64} {maxStack : Nat} {abi : AbiSpec}
    (hcc : calleeCc = aapcs64CallConv 3 1 0 0 false)
    (hSig : callConvToCallSig? calleeCc maxStack .sysv = some sig)
    (hSt : abi.stackNeed ≤ maxStack)
    (hPre : ∀ rb : MachineRegs, abi.pre (writeCallConvLocs {} (aapcs64CallConv 3 1 0 0 false).argLocs
      (readCallConvArgs (aapcs64CallConv 3 1 0 0 false) rb)) ⊢ abi.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abi.post rb rb' ⊢ abi.post
      (writeCallConvLocs {} (aapcs64CallConv 3 1 0 0 false).argLocs (readCallConvArgs (aapcs64CallConv 3 1 0 0 false) rb))
      (writeCallConvLocs {} (aapcs64CallConv 3 1 0 0 false).retLocs [.int .w64 rb'.x0]))
    (hCallOk : AbiCallOk (fun _ => False) entry (Kyber1024LoadedCtx pl) abi .sysv) :
    (stopAllowedMon (partialStopMon (fun _ => False)) ∗ Kyber1024LoadedCtx pl) ⊢
      FnSpecAt (fun _ => False) entry
        (V4CallSpec.toCallSpec sig (ofAbiSpecRet1 1 (aapcs64CallConv 3 1 0 0 false) abi)) := by
  subst hcc
  exact AtomSep.Entails.trans (sep_drop_left _ _)
    (ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 hSig hSt hPre (fun rb rb' => hPost rb rb') hCallOk)

private theorem kyberEncDiv_lowerSoundPartial {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl) :
    Arm64AbiLowerSoundPartialMonNoTpidrWith (fun _ => False)
      (pl.atomAddr kyberEncapsNeonAtom.id) (Kyber1024LoadedCtx pl) (kyberEncDivEnvCtx pl)
      mlkemV5KyberEnc_cc (mlkemV5KyberEnc_hints.frameSize + 1136) .sysv
      (FrameChunksAbLayout mlkemV5KyberEnc_hints.frameSize mlkemV5KyberEnc_hints.chunks)
      mlkemV5KyberEnc_l1 := by
  refine arm64AtomBridge_abiLowerSoundPartialMonNoTpidrWith_liveVeneers
    (onExit := fun _ => False) (atom := kyberEncapsNeonAtom) (pl := pl)
    (ctx := Kyber1024LoadedCtx pl) (ccTable := mlkemV5KyberEnc_ccTable)
    (cc := mlkemV5KyberEnc_cc) (hints := mlkemV5KyberEnc_hints)
    (fn := mlkemV5KyberEnc_l1) (envCtx := kyberEncDivEnvCtx pl)
    (maxCalleeStack := 1136) (calleeStack := kyberEncDivCalleeStack)
    (hcc := by decide) (hPres := fun _ h => h) (hCode := kyberCtx_encaps_neon_code pl)
    (hVen := kyberEncDiv_liveVeneers_ok hpl) (hChk := mlkemV5KyberEnc_atom_ok)
    (hNoTp := mlkemV5KyberEnc_no_tpidr) (hStackLe := by decide) (hCalls := ?_)
    (hDataRefs := kyberEncDiv_dataRefs_ok pl) (hSyms := kyberEncDiv_syms_ok pl)
    (hProg := kyberEncDiv_partialProgress)
  intro desc calleeCc sig spec hmem hccLookup hSig hCall
  have hRwArgs : ∀ rb : MachineRegs,
      let r := writeCallConvLocs {} (aapcs64CallConv 3 1 0 0 false).argLocs (readCallConvArgs (aapcs64CallConv 3 1 0 0 false) rb)
      r.x0 = rb.x0 ∧ r.x1 = rb.x1 ∧ r.x2 = rb.x2 := fun _ => ⟨rfl, rfl, rfl⟩
  have hRwRet : ∀ rb' : MachineRegs, (writeCallConvLocs {} (aapcs64CallConv 3 1 0 0 false).retLocs [.int .w64 rb'.x0]).x0 = rb'.x0 := fun _ => rfl
  have hCc1 : mlkemV5KyberEnc_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  have hccEq : ∀ (_ : mlkemV5KyberEnc_ccTable.lookup 1 = some calleeCc), calleeCc = aapcs64CallConv 3 1 0 0 false :=
    fun h => Option.some.inj (h.symm.trans hCc1)
  rcases List.mem_cons.mp hmem with rfl | hmem
  · simp only [kyberEncDivCalleeStack] at hSig
    rcases hCall with ⟨dqDesc, dq, p, msg, rfl⟩
    refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], by
      simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget, show keccak2_136_06Atom.id =
          rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj88_Kh6_ECsfhQiQHXAZCx_14libcrux_ml_kemAtomId from rfl] using
        kyberEncDiv_callee_ok (maxStack := 1136) (hccEq hccLookup) hSig (by simp [bupdPreAbi, keccak2_136_06SingleSpec])
          (fun rb => by obtain ⟨h0, h1, h2⟩ := hRwArgs rb; simp [bupdPreAbi, keccak2_136_06SingleSpec, h0, h1, h2]; exact AtomSep.Entails.refl _)
          (fun rb rb' => by obtain ⟨h0, h1, h2⟩ := hRwArgs rb; simp [bupdPreAbi, keccak2_136_06SingleSpec, h0, h1, h2]; exact AtomSep.Entails.refl _)
          (abiCallOk_bupd_pre (kyberCtx_keccak2_136_06_single_ok hk dqDesc dq p msg))⟩
  rcases List.mem_cons.mp hmem with rfl | hmem
  · simp only [kyberEncDivCalleeStack] at hSig
    rcases hCall with ⟨dqDesc, dq, p, msg, rfl⟩
    refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], by
      simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget, show keccak2_72_06Atom.id =
          rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj48_Kh6_ECsfhQiQHXAZCx_14libcrux_ml_kemAtomId from rfl] using
        kyberEncDiv_callee_ok (maxStack := 1136) (hccEq hccLookup) hSig (by simp [bupdPreAbi, keccak2_72_06SingleSpec])
          (fun rb => by obtain ⟨h0, h1, h2⟩ := hRwArgs rb; simp [bupdPreAbi, keccak2_72_06SingleSpec, h0, h1, h2]; exact AtomSep.Entails.refl _)
          (fun rb rb' => by obtain ⟨h0, h1, h2⟩ := hRwArgs rb; simp [bupdPreAbi, keccak2_72_06SingleSpec, h0, h1, h2]; exact AtomSep.Entails.refl _)
          (abiCallOk_bupd_pre (kyberCtx_keccak2_72_06_single_ok hk dqDesc dq p msg))⟩
  rcases List.mem_cons.mp hmem with rfl | hmem
  · simp only [kyberEncDivCalleeStack] at hSig
    refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
    rcases hCall with rfl | ⟨oldBs, rfl⟩
    · simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget] using
        kyberEncDiv_callee_ok (maxStack := 0) (hccEq hccLookup) hSig (by simp [bupdPreAbi, memsetUninitSpec])
          (fun rb => by obtain ⟨h0, _, h2⟩ := hRwArgs rb; simp [bupdPreAbi, memsetUninitSpec, h0, h2]; exact AtomSep.Entails.refl _)
          (fun rb rb' => by obtain ⟨h0, _, h2⟩ := hRwArgs rb; simp [bupdPreAbi, memsetUninitSpec, h0, h2, hRwRet rb']; exact AtomSep.Entails.refl _)
          (abiCallOk_bupd_pre (kyberCtx_memset_uninit_ok hpl))
    · simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget] using
        kyberEncDiv_callee_ok (maxStack := 0) (hccEq hccLookup) hSig (by simp [memsetSpec])
          (fun rb => by obtain ⟨h0, _, h2⟩ := hRwArgs rb; simp [memsetSpec, h0, h2]; exact AtomSep.Entails.refl _)
          (fun rb rb' => by obtain ⟨h0, _, h2⟩ := hRwArgs rb; simp [memsetSpec, h0, h2, hRwRet rb']; exact AtomSep.Entails.refl _)
          (kyberCtx_memset_ok hpl oldBs)
  rcases List.mem_cons.mp hmem with rfl | hmem
  · simp only [kyberEncDivCalleeStack] at hSig
    refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
    rcases hCall with ⟨dq, srcBs, rfl⟩ | ⟨dq, dstBs, srcBs, rfl⟩
    · simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget] using
        kyberEncDiv_callee_ok (maxStack := 0) (hccEq hccLookup) hSig (by simp [bupdPreAbi, memcpyUninitSpec])
          (fun rb => by obtain ⟨h0, h1, h2⟩ := hRwArgs rb; simp [bupdPreAbi, memcpyUninitSpec, h0, h1, h2]; exact AtomSep.Entails.refl _)
          (fun rb rb' => by obtain ⟨h0, h1, _⟩ := hRwArgs rb; simp [bupdPreAbi, memcpyUninitSpec, h0, h1, hRwRet rb']; exact AtomSep.Entails.refl _)
          (abiCallOk_bupd_pre (kyberCtx_memcpy_uninit_ok hpl dq srcBs))
    · simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget] using
        kyberEncDiv_callee_ok (maxStack := 0) (hccEq hccLookup) hSig (by simp [memcpySpec])
          (fun rb => by obtain ⟨h0, h1, h2⟩ := hRwArgs rb; simp [memcpySpec, h0, h1, h2]; exact AtomSep.Entails.refl _)
          (fun rb rb' => by obtain ⟨h0, h1, _⟩ := hRwArgs rb; simp [memcpySpec, h0, h1, hRwRet rb']; exact AtomSep.Entails.refl _)
          (kyberCtx_memcpy_ok hpl dq dstBs srcBs)
  rcases List.mem_cons.mp hmem with rfl | hmem
  · simp only [kyberEncDivEnvCtx] at hCall
  · exact False.elim (List.not_mem_nil hmem)

/-! ## Section 3: `wpBlockPartial` Combinators for `mlkemV5KyberEnc_l1` -/

private abbrev wpP (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (b : BlockId) (vs : List Val) : SepProp :=
  wpBlockPartial arm64V4Arch .erased envCtx { tlsBase := 0#64 } mlkemV5KyberEnc_l1 ab
    (fun _ => |==> (allocaRes mlkemV5KyberEnc_l1.allocas ab ∗ (⌜False⌝ : SepProp)))
    (fun _ => |==> (allocaRes mlkemV5KyberEnc_l1.allocas ab ∗ (⌜False⌝ : SepProp)))
    (fun _ _ => False) b vs

private abbrev wpPStep (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (jump : BlockId → List Val → SepProp) (b : BlockId) (vs : List Val) : SepProp :=
  wpBlockStep arm64V4Arch .erased envCtx { tlsBase := 0#64 } mlkemV5KyberEnc_l1 ab
    (fun _ => |==> (allocaRes mlkemV5KyberEnc_l1.allocas ab ∗ (⌜False⌝ : SepProp)))
    (fun _ => |==> (allocaRes mlkemV5KyberEnc_l1.allocas ab ∗ (⌜False⌝ : SepProp)))
    (fun _ _ => False) jump b vs

/-! ## Section 3C: Memory-Safety + Tracked Pointer/Scalar Interpreter (`MS` Engine) -/

private theorem sepExists_sepConj_elim_left {α : Sort _} {Φ : α → SepProp} {F Q : SepProp}
    (h : ∀ x, (Φ x ∗ F) ⊢ Q) : ((∃ₛ x, Φ x) ∗ F) ⊢ Q := by
  rw [sepExists_sepConj_left]; exact sepExists_elim h

private theorem pure_sepConj_elim_mid {φ : Prop} {A B C : SepProp}
    (h : φ → (A ∗ B) ⊢ C) : ((⌜φ⌝ ∗ A) ∗ B) ⊢ C :=
  AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left h)

private theorem pure_sepConj_of_entails {P : SepProp} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ ⌜φ⌝ ∗ P := by
  by_cases hφ : φ
  · exact pure_sepConj_intro_left hφ (AtomSep.Entails.refl _)
  · exact AtomSep.Entails.trans h (pure_elim fun hp => False.elim (hφ hp))

private def kyberEncBlocksTree : IdxTree V4Block :=
  idxTreeOfList mlkemV5KyberEnc_l1.blocks

private theorem kyberEncBlocksTree_get? (bid : BlockId) :
    kyberEncBlocksTree.get? bid = mlkemV5KyberEnc_l1.blocks[bid]? :=
  get?_idxTreeOfList mlkemV5KyberEnc_l1.blocks bid

private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl

private structure Chunk8 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α
  v7 : α

private theorem nat_blt_add_right_false (j k : Nat) : Nat.blt (j + k) k = false :=
  Bool.eq_false_iff.mpr (by simp [Nat.blt_eq])

private theorem nat_sub_add_right (j k : Nat) : Nat.sub (j + k) k = j :=
  Nat.add_sub_cancel j k

private def Chunk8.get {α : Type} (c : Chunk8 α) (r : Nat) : α :=
  match r with
  | 0 => c.v0
  | r + 1 => match r with
    | 0 => c.v1
    | r + 1 => match r with
      | 0 => c.v2
      | r + 1 => match r with
        | 0 => c.v3
        | r + 1 => match r with
          | 0 => c.v4
          | r + 1 => match r with
            | 0 => c.v5
            | r + 1 => match r with
              | 0 => c.v6
              | _ => c.v7

private def chunk8ListToList {α : Type} : List (Chunk8 α) → List α
  | [] => []
  | c :: rest => c.v0 :: c.v1 :: c.v2 :: c.v3 :: c.v4 :: c.v5 :: c.v6 :: c.v7 :: chunk8ListToList rest

private def chunk8ListGet? {α : Type} : List (Chunk8 α) → Nat → Nat → Option α
  | [], _, _ => none
  | c :: _, 0, r => some (c.get r)
  | _ :: rest, q + 1, r => chunk8ListGet? rest q r

private theorem chunk8ListGet?_eq {α : Type} :
    ∀ (cs : List (Chunk8 α)) (q r : Nat), r < 8 →
      chunk8ListGet? cs q r = (chunk8ListToList cs)[8 * q + r]?
  | [], _, _, _ => by simp [chunk8ListGet?, chunk8ListToList]
  | c :: rest, 0, r, hr => by
    simp only [chunk8ListGet?, chunk8ListToList, Nat.mul_zero, Nat.zero_add]
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r <;> first | rfl | omega
  | c :: rest, q + 1, r, hr => by
    simp only [chunk8ListGet?, chunk8ListToList]
    have hEq : 8 * (q + 1) + r = (8 * q + r) + 8 := by omega
    rw [hEq, chunk8ListGet?_eq rest q r hr]
    rfl

private theorem chunk8ListGet?_idx {α : Type} (cs : List (Chunk8 α)) (i : Nat) :
    chunk8ListGet? cs (Nat.shiftRight i 3) (Nat.land i 7) = (chunk8ListToList cs)[i]? := by
  have hS : Nat.shiftRight i 3 = i / 8 := by simp [Nat.shiftRight_eq_div_pow]
  have hL : Nat.land i 7 = i % 8 := Nat.and_two_pow_sub_one_eq_mod i 3
  rw [hS, hL, chunk8ListGet?_eq cs (i / 8) (i % 8) (Nat.mod_lt i (by decide)), Nat.div_add_mod]

private theorem chunk8List_getElem?_toList {α : Type} (dflt : α) :
    ∀ (cs : List (Chunk8 α)) (q r : Nat), r < 8 →
      (match cs[q]? with | some c => c.get r | none => dflt) = (chunk8ListToList cs).getD (8 * q + r) dflt
  | [], _, _, _ => by simp [chunk8ListToList]
  | c :: rest, 0, r, hr => by
    simp only [List.getElem?_cons_zero, chunk8ListToList, Nat.mul_zero, Nat.zero_add]
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r <;> first | rfl | omega
  | c :: rest, q + 1, r, hr => by
    simp only [List.getElem?_cons_succ, chunk8ListToList]
    have hEq : 8 * (q + 1) + r = (8 * q + r) + 8 := by omega
    rw [hEq, chunk8List_getElem?_toList dflt rest q r hr]
    rfl

private inductive Front8 (α R : Type) where
  | c0 (r : R)
  | c1 (a0 : α) (r : R)
  | c2 (a0 a1 : α) (r : R)
  | c3 (a0 a1 a2 : α) (r : R)
  | c4 (a0 a1 a2 a3 : α) (r : R)
  | c5 (a0 a1 a2 a3 a4 : α) (r : R)
  | c6 (a0 a1 a2 a3 a4 a5 : α) (r : R)
  | c7 (a0 a1 a2 a3 a4 a5 a6 : α) (r : R)

private def chunkEnv1Push {α : Type} (e : Front8 α (List (Chunk8 α))) (v : α) : Front8 α (List (Chunk8 α)) :=
  match e with
  | .c0 r => .c1 v r
  | .c1 a0 r => .c2 v a0 r
  | .c2 a0 a1 r => .c3 v a0 a1 r
  | .c3 a0 a1 a2 r => .c4 v a0 a1 a2 r
  | .c4 a0 a1 a2 a3 r => .c5 v a0 a1 a2 a3 r
  | .c5 a0 a1 a2 a3 a4 r => .c6 v a0 a1 a2 a3 a4 r
  | .c6 a0 a1 a2 a3 a4 a5 r => .c7 v a0 a1 a2 a3 a4 a5 r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => .c0 (⟨v, a0, a1, a2, a3, a4, a5, a6⟩ :: r)

private def chunkEnv1Get? {α : Type} (e : Front8 α (List (Chunk8 α))) (i : Nat) : Option α :=
  match e with
  | .c0 r => chunk8ListGet? r (Nat.shiftRight i 3) (Nat.land i 7)
  | .c1 a0 r => match i with
    | 0 => some a0 | j + 1 => chunk8ListGet? r (Nat.shiftRight j 3) (Nat.land j 7)
  | .c2 a0 a1 r => match Nat.blt i 2 with
    | true => match i with | 0 => some a0 | _ => some a1
    | false => let j := Nat.sub i 2; chunk8ListGet? r (Nat.shiftRight j 3) (Nat.land j 7)
  | .c3 a0 a1 a2 r => match Nat.blt i 3 with
    | true => match i with | 0 => some a0 | k + 1 => match k with | 0 => some a1 | _ => some a2
    | false => let j := Nat.sub i 3; chunk8ListGet? r (Nat.shiftRight j 3) (Nat.land j 7)
  | .c4 a0 a1 a2 a3 r => match Nat.blt i 4 with
    | true => match i with | 0 => some a0 | k + 1 => match k with | 0 => some a1 | k + 1 => match k with | 0 => some a2 | _ => some a3
    | false => let j := Nat.sub i 4; chunk8ListGet? r (Nat.shiftRight j 3) (Nat.land j 7)
  | .c5 a0 a1 a2 a3 a4 r => match Nat.blt i 5 with
    | true => match i with | 0 => some a0 | k + 1 => match k with | 0 => some a1 | k + 1 => match k with | 0 => some a2 | k + 1 => match k with | 0 => some a3 | _ => some a4
    | false => let j := Nat.sub i 5; chunk8ListGet? r (Nat.shiftRight j 3) (Nat.land j 7)
  | .c6 a0 a1 a2 a3 a4 a5 r => match Nat.blt i 6 with
    | true => match i with | 0 => some a0 | k + 1 => match k with | 0 => some a1 | k + 1 => match k with | 0 => some a2 | k + 1 => match k with | 0 => some a3 | k + 1 => match k with | 0 => some a4 | _ => some a5
    | false => let j := Nat.sub i 6; chunk8ListGet? r (Nat.shiftRight j 3) (Nat.land j 7)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => match Nat.blt i 7 with
    | true => match i with | 0 => some a0 | k + 1 => match k with | 0 => some a1 | k + 1 => match k with | 0 => some a2 | k + 1 => match k with | 0 => some a3 | k + 1 => match k with | 0 => some a4 | k + 1 => match k with | 0 => some a5 | _ => some a6
    | false => let j := Nat.sub i 7; chunk8ListGet? r (Nat.shiftRight j 3) (Nat.land j 7)

private def Front8.toListWith {α R : Type} (restToList : R → List α) : Front8 α R → List α
  | .c0 r => restToList r
  | .c1 a0 r => a0 :: restToList r
  | .c2 a0 a1 r => a0 :: a1 :: restToList r
  | .c3 a0 a1 a2 r => a0 :: a1 :: a2 :: restToList r
  | .c4 a0 a1 a2 a3 r => a0 :: a1 :: a2 :: a3 :: restToList r
  | .c5 a0 a1 a2 a3 a4 r => a0 :: a1 :: a2 :: a3 :: a4 :: restToList r
  | .c6 a0 a1 a2 a3 a4 a5 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: restToList r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: restToList r

private theorem chunkEnv1Push_toList {α : Type} (e : Front8 α (List (Chunk8 α))) (v : α) :
    (chunkEnv1Push e v).toListWith chunk8ListToList = v :: e.toListWith chunk8ListToList := by
  cases e <;> rfl

private theorem chunkEnv1Get?_eq {α : Type} (e : Front8 α (List (Chunk8 α))) (i : Nat) :
    chunkEnv1Get? e i = (e.toListWith chunk8ListToList)[i]? := by
  cases e <;> dsimp only [chunkEnv1Get?, Front8.toListWith]
  · exact chunk8ListGet?_idx _ i
  · rcases i with _ | j <;> first | rfl | exact chunk8ListGet?_idx _ j
  · rcases i with _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 2, nat_sub_add_right j 2]; exact chunk8ListGet?_idx _ j)
  · rcases i with _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 3, nat_sub_add_right j 3]; exact chunk8ListGet?_idx _ j)
  · rcases i with _ | _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 4, nat_sub_add_right j 4]; exact chunk8ListGet?_idx _ j)
  · rcases i with _ | _ | _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 5, nat_sub_add_right j 5]; exact chunk8ListGet?_idx _ j)
  · rcases i with _ | _ | _ | _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 6, nat_sub_add_right j 6]; exact chunk8ListGet?_idx _ j)
  · rcases i with _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 7, nat_sub_add_right j 7]; exact chunk8ListGet?_idx _ j)

private def chunkEnv1GetD {α : Type} (dflt : α) (r : Front8 (Chunk8 α) (List (Chunk8 (Chunk8 α)))) (j : Nat) : α :=
  match chunkEnv1Get? r (Nat.shiftRight j 3) with
  | some c => c.get (Nat.land j 7)
  | none => dflt

private theorem chunkEnv1GetD_eq {α : Type} (dflt : α) (r : Front8 (Chunk8 α) (List (Chunk8 (Chunk8 α)))) (j : Nat) :
    chunkEnv1GetD dflt r j = (chunk8ListToList (r.toListWith chunk8ListToList)).getD j dflt := by
  dsimp only [chunkEnv1GetD]
  have hS : Nat.shiftRight j 3 = j / 8 := by simp [Nat.shiftRight_eq_div_pow]
  have hL : Nat.land j 7 = j % 8 := Nat.and_two_pow_sub_one_eq_mod j 3
  rw [chunkEnv1Get?_eq, hS, hL, chunk8List_getElem?_toList dflt _ (j / 8) (j % 8) (Nat.mod_lt j (by decide)), Nat.div_add_mod]

private def ChunkEnv (α : Type) : Type := Front8 α (Front8 (Chunk8 α) (List (Chunk8 (Chunk8 α))))

private def ChunkEnv.empty {α : Type} : ChunkEnv α := Front8.c0 (Front8.c0 [])

private def ChunkEnv.push {α : Type} (e : ChunkEnv α) (v : α) : ChunkEnv α :=
  match e with
  | .c0 r => .c1 v r
  | .c1 a0 r => .c2 v a0 r
  | .c2 a0 a1 r => .c3 v a0 a1 r
  | .c3 a0 a1 a2 r => .c4 v a0 a1 a2 r
  | .c4 a0 a1 a2 a3 r => .c5 v a0 a1 a2 a3 r
  | .c5 a0 a1 a2 a3 a4 r => .c6 v a0 a1 a2 a3 a4 r
  | .c6 a0 a1 a2 a3 a4 a5 r => .c7 v a0 a1 a2 a3 a4 a5 r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => .c0 (chunkEnv1Push r ⟨v, a0, a1, a2, a3, a4, a5, a6⟩)

private def ChunkEnv.pushList {α : Type} (e : ChunkEnv α) : List α → ChunkEnv α
  | [] => e
  | v :: vs => pushList (e.push v) vs

private def ChunkEnv.ofArgs {α : Type} (args : List α) : ChunkEnv α :=
  ChunkEnv.empty.pushList args

private def ChunkEnv.getD {α : Type} (e : ChunkEnv α) (i : Nat) (dflt : α) : α :=
  match e with
  | .c0 r => chunkEnv1GetD dflt r i
  | .c1 a0 r => match i with | 0 => a0 | j + 1 => chunkEnv1GetD dflt r j
  | .c2 a0 a1 r => match Nat.blt i 2 with
    | true => match i with | 0 => a0 | _ => a1
    | false => chunkEnv1GetD dflt r (Nat.sub i 2)
  | .c3 a0 a1 a2 r => match Nat.blt i 3 with
    | true => match i with | 0 => a0 | k + 1 => match k with | 0 => a1 | _ => a2
    | false => chunkEnv1GetD dflt r (Nat.sub i 3)
  | .c4 a0 a1 a2 a3 r => match Nat.blt i 4 with
    | true => match i with | 0 => a0 | k + 1 => match k with | 0 => a1 | k + 1 => match k with | 0 => a2 | _ => a3
    | false => chunkEnv1GetD dflt r (Nat.sub i 4)
  | .c5 a0 a1 a2 a3 a4 r => match Nat.blt i 5 with
    | true => match i with | 0 => a0 | k + 1 => match k with | 0 => a1 | k + 1 => match k with | 0 => a2 | k + 1 => match k with | 0 => a3 | _ => a4
    | false => chunkEnv1GetD dflt r (Nat.sub i 5)
  | .c6 a0 a1 a2 a3 a4 a5 r => match Nat.blt i 6 with
    | true => match i with | 0 => a0 | k + 1 => match k with | 0 => a1 | k + 1 => match k with | 0 => a2 | k + 1 => match k with | 0 => a3 | k + 1 => match k with | 0 => a4 | _ => a5
    | false => chunkEnv1GetD dflt r (Nat.sub i 6)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => match Nat.blt i 7 with
    | true => match i with | 0 => a0 | k + 1 => match k with | 0 => a1 | k + 1 => match k with | 0 => a2 | k + 1 => match k with | 0 => a3 | k + 1 => match k with | 0 => a4 | k + 1 => match k with | 0 => a5 | _ => a6
    | false => chunkEnv1GetD dflt r (Nat.sub i 7)

private def ChunkEnv.getList {α : Type} (e : ChunkEnv α) (dflt : α) : List VarId → List α
  | [] => []
  | i :: rest => e.getD i dflt :: e.getList dflt rest

private theorem ChunkEnv.getList_eq {α : Type} (e : ChunkEnv α) (dflt : α) :
    ∀ xs : List VarId, e.getList dflt xs = xs.map fun i => e.getD i dflt
  | [] => rfl
  | _ :: rest => congrArg _ (e.getList_eq dflt rest)

private def ChunkEnv.toList {α : Type} (e : ChunkEnv α) : List α :=
  Front8.toListWith (fun r => chunk8ListToList (Front8.toListWith chunk8ListToList r)) e

private def ChunkEnv.Equiv {α : Type} (e : ChunkEnv α) (senv : List α) : Prop :=
  e.toList = senv

private theorem ChunkEnv.equiv_empty {α : Type} : ChunkEnv.Equiv (ChunkEnv.empty : ChunkEnv α) [] := rfl

private theorem ChunkEnv.equiv_push {α : Type} {e : ChunkEnv α} {senv : List α} (h : e.Equiv senv) (v : α) :
    (e.push v).Equiv (v :: senv) := by
  subst h
  cases e with
  | c7 _ _ _ _ _ _ _ r =>
    change chunk8ListToList ((chunkEnv1Push r _).toListWith chunk8ListToList) = _
    rw [chunkEnv1Push_toList]; rfl
  | _ => rfl

private theorem ChunkEnv.equiv_pushList {α : Type} : ∀ {e : ChunkEnv α} {senv : List α} (vs : List α),
    e.Equiv senv → (e.pushList vs).Equiv (vs.reverse ++ senv)
  | _, _, [], h => by simpa [pushList] using h
  | e, senv, v :: vs, h => by simpa [pushList, List.reverse_cons, List.append_assoc] using equiv_pushList vs (equiv_push h v)

private theorem ChunkEnv.equiv_ofArgs {α : Type} (args : List α) :
    (ChunkEnv.ofArgs args).Equiv args.reverse := by
  simpa [ofArgs] using equiv_pushList args (equiv_empty (α := α))

private theorem ChunkEnv.toList_push {α : Type} (e : ChunkEnv α) (v : α) :
    (e.push v).toList = v :: e.toList :=
  ChunkEnv.equiv_push (rfl : e.Equiv e.toList) v

private theorem ChunkEnv.toList_pushList {α : Type} (e : ChunkEnv α) (vs : List α) :
    (e.pushList vs).toList = vs.reverse ++ e.toList :=
  ChunkEnv.equiv_pushList vs (rfl : e.Equiv e.toList)

private theorem ChunkEnv.equiv_getD {α : Type} {e : ChunkEnv α} {senv : List α} (h : e.Equiv senv) (i : Nat) (dflt : α) :
    e.getD i dflt = senv.getD i dflt := by
  subst h
  cases e <;> dsimp only [ChunkEnv.getD, ChunkEnv.toList, Front8.toListWith]
  · exact chunkEnv1GetD_eq dflt _ i
  · rcases i with _ | j <;> first | rfl | exact chunkEnv1GetD_eq dflt _ j
  · rcases i with _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 2, nat_sub_add_right j 2]; exact chunkEnv1GetD_eq dflt _ j)
  · rcases i with _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 3, nat_sub_add_right j 3]; exact chunkEnv1GetD_eq dflt _ j)
  · rcases i with _ | _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 4, nat_sub_add_right j 4]; exact chunkEnv1GetD_eq dflt _ j)
  · rcases i with _ | _ | _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 5, nat_sub_add_right j 5]; exact chunkEnv1GetD_eq dflt _ j)
  · rcases i with _ | _ | _ | _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 6, nat_sub_add_right j 6]; exact chunkEnv1GetD_eq dflt _ j)
  · rcases i with _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 7, nat_sub_add_right j 7]; exact chunkEnv1GetD_eq dflt _ j)

private inductive MSVal where
  | ptr (b : Nat) (off : BitVec 64)
  | pageHi (b : Nat)
  | pageLo (b : Nat)
  | val (v : Val)
  | any
deriving DecidableEq

private theorem bv_toNat_eq_iff {n : Nat} {a b : BitVec n} : a.toNat = b.toNat ↔ a = b :=
  ⟨BitVec.eq_of_toNat_eq, congrArg BitVec.toNat⟩

private def valBeq : Val → Val → Bool
  | .int .w8 a, .int .w8 b => Nat.beq a.toNat b.toNat
  | .int .w16 a, .int .w16 b => Nat.beq a.toNat b.toNat
  | .int .w32 a, .int .w32 b => Nat.beq a.toNat b.toNat
  | .int .w64 a, .int .w64 b => Nat.beq a.toNat b.toNat
  | .v128 a, .v128 b => Nat.beq a.toNat b.toNat
  | .bool true, .bool true | .bool false, .bool false => true
  | _, _ => false

private theorem valBeq_iff (a b : Val) : valBeq a b = true ↔ a = b := by
  cases a with
  | int w1 x =>
    cases w1 <;> cases b with
    | int w2 y => cases w2 <;> simp [valBeq, Nat.beq_eq, bv_toNat_eq_iff]
    | _ => simp [valBeq]
  | v128 x => cases b <;> simp [valBeq, Nat.beq_eq, bv_toNat_eq_iff]
  | bool x => cases x <;> cases b with | bool y => cases y <;> simp [valBeq] | _ => simp [valBeq]

private def msValBeq : MSVal → MSVal → Bool
  | .ptr b1 o1, .ptr b2 o2 => Nat.beq b1 b2 && Nat.beq o1.toNat o2.toNat
  | .pageHi b1, .pageHi b2 => Nat.beq b1 b2
  | .pageLo b1, .pageLo b2 => Nat.beq b1 b2
  | .val v1, .val v2 => valBeq v1 v2
  | .any, .any => true
  | _, _ => false

private theorem msValBeq_iff (a b : MSVal) : msValBeq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [msValBeq, Nat.beq_eq, bv_toNat_eq_iff, valBeq_iff]

private def optMsValBeq : Option MSVal → Option MSVal → Bool
  | none, none => true
  | some a, some b => msValBeq a b
  | _, _ => false

private theorem optMsValBeq_iff (a b : Option MSVal) : optMsValBeq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [optMsValBeq, msValBeq_iff]

private def msValListBeq : List MSVal → List MSVal → Bool
  | [], [] => true
  | a :: ar, b :: br => msValBeq a b && msValListBeq ar br
  | _, _ => false

private theorem msValListBeq_iff : ∀ a b : List MSVal, msValListBeq a b = true ↔ a = b
  | [], [] => by simp [msValListBeq]
  | [], _ :: _ | _ :: _, [] => by simp [msValListBeq]
  | a :: ar, b :: br => by simp [msValListBeq, msValBeq_iff, msValListBeq_iff ar br]

private def MSVal.isTrackable : MSVal → Bool
  | .ptr _ _ | .val (.int .w64 _) => true
  | _ => false

private def MSVal.Matches (bases : Nat → BitVec 64) : MSVal → Val → Prop
  | .ptr b off, v => v = .int .w64 (bases b + off)
  | .pageHi b, v => v = .int .w64 (bases b &&& 0xfffffffffffff000#64)
  | .pageLo b, v => v = .int .w64 (bases b &&& 0x0000000000000fff#64)
  | .val v0, v => v = v0
  | .any, _ => True

private theorem MSVal.matches_w64_ty {bases : Nat → BitVec 64} {sv : MSVal} {v : Val}
    (ht : sv.isTrackable = true) (hm : sv.Matches bases v) : v.ty = .int .w64 := by
  cases sv with
  | ptr _ _ => subst hm; rfl
  | pageHi _ | pageLo _ | any => simp [MSVal.isTrackable] at ht
  | val v0 => cases v0 with
    | int w _ => cases w <;> simp_all [MSVal.isTrackable, MSVal.Matches, Val.ty]
    | v128 _ | bool _ => simp [MSVal.isTrackable] at ht

private def isAddrFreeOp : CorePureOp → Bool
  | .symAddr _ _ | .allocaAddr _ _ | .tlsBase => false
  | _ => true

private theorem evalCorePureOp_addrFree (s1 s2 : SymId → BitVec 64)
    (a1 a2 : AllocaId → BitVec 64) (t1 t2 : BitVec 64) (op : CorePureOp) (vs : List Val)
    (h : isAddrFreeOp op = true) :
    evalCorePureOp s1 a1 t1 op vs = evalCorePureOp s2 a2 t2 op vs := by
  cases op <;> simp_all [isAddrFreeOp, evalCorePureOp]

private def msSymMap : SymId → Option MSVal
  | 3 => some (.ptr 4 0#64)
  | 5 => some (.ptr 5 0#64)
  | 6 => some (.ptr 6 0#64)
  | 7 => some (.ptr 7 0#64)
  | 8 => some (.ptr 8 0#64)
  | 9 => some (.ptr 9 0#64)
  | 10 => some (.ptr 10 0#64)
  | _ => none

private def evalMSPureSpecial (op : CorePureOp) (args : List MSVal) : Option MSVal :=
  match op, args with
  | .allocaAddr 0 (.ofNat n), [] => some (.ptr 0 (BitVec.ofNat 64 n))
  | .allocaAddr 0 off, [] => some (.ptr 0 (BitVec.ofInt 64 off))
  | .symAddr s add, [] =>
      match msSymMap s with
      | some (.ptr b o) => some (.ptr b (o + match add with | .ofNat n => BitVec.ofNat 64 n | _ => BitVec.ofInt 64 add))
      | _ => none
  | .bin .add .w64, [.ptr b o, .val (.int .w64 d)] => some (.ptr b (o + d))
  | .bin .add .w64, [.val (.int .w64 d), .ptr b o] => some (.ptr b (o + d))
  | .bin .and .w64, [.ptr b 0#64, .val (.int .w64 0xfffffffffffff000#64)] => some (.pageHi b)
  | .bin .and .w64, [.ptr b 0#64, .val (.int .w64 0x0000000000000fff#64)] => some (.pageLo b)
  | .bin .add .w64, [.pageHi b1, .pageLo b2] => match Nat.beq b1 b2 with | true => some (.ptr b1 0#64) | false => none
  | .bin .add .w64, [.pageLo b1, .pageHi b2] => match Nat.beq b1 b2 with | true => some (.ptr b1 0#64) | false => none
  | .bin .sub .w64, [.ptr b o, .val (.int .w64 d)] => some (.ptr b (o - d))
  | .bin .or .w64, [.val (.int .w64 0#64), .ptr b o] => some (.ptr b o)
  | .bin .or .w64, [.ptr b o, .val (.int .w64 0#64)] => some (.ptr b o)
  | .cmp .eq .w64, [.ptr b1 o1, .ptr b2 o2] => match Nat.beq b1 b2 with | true => some (.val (.bool (Nat.beq o1.toNat o2.toNat))) | false => none
  | .cmp .ne .w64, [.ptr b1 o1, .ptr b2 o2] => match Nat.beq b1 b2 with | true => some (.val (.bool (!Nat.beq o1.toNat o2.toNat))) | false => none
  | .select ty, [.val (.bool c), t, f] =>
      let r := if c then t else f
      match r with
      | .ptr _ _ | .pageHi _ | .pageLo _ => if ty == .int .w64 then some r else none
      | .val v => if v.ty == ty then some r else none
      | .any => some .any
  | .const .w64 v, [] => some (.val (.int .w64 v))
  | .const .w32 v, [] => some (.val (.int .w32 v))
  | .ovf _ _, _ => some .any
  | .cmp .slt _, _ => some .any
  | .boolNot, [.val (.bool c)] => some (.val (.bool (!c)))
  | .bin .add .w64, [.val (.int .w64 a), .val (.int .w64 b)] => some (.val (.int .w64 (a + b)))
  | .bin .sub .w64, [.val (.int .w64 a), .val (.int .w64 b)] => some (.val (.int .w64 (a - b)))
  | .cmp .eq .w64, [.val (.int .w64 a), .val (.int .w64 b)] => some (.val (.bool (Nat.beq a.toNat b.toNat)))
  | _, _ => none

private def msExtractVals : List MSVal → Option (List Val)
  | [] => some []
  | .val v :: rest => match msExtractVals rest with | some vs => some (v :: vs) | none => none
  | _ :: _ => none

private def evalMSPure (op : CorePureOp) (args : List MSVal) : MSVal :=
  match evalMSPureSpecial op args with
  | some r => r
  | none =>
      match isAddrFreeOp op with
      | true =>
        match msExtractVals args with
        | some vs => .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 op vs)
        | none => .any
      | false => .any

private theorem msExtractVals_matches {bases : Nat → BitVec 64} :
    ∀ {sargs : List MSVal} {args vs : List Val},
      List.Forall₂ (MSVal.Matches bases) sargs args →
      msExtractVals sargs = some vs → args = vs
  | [], [], _, _, h => by simp_all [msExtractVals]
  | .val _ :: _, _ :: _, _, .cons hm hr, h => by
    dsimp only [msExtractVals] at h
    cases h1 : msExtractVals _ with
    | none => rw [h1] at h; cases h
    | some vs' =>
      rw [h1] at h; cases h; dsimp only [MSVal.Matches] at hm; subst hm
      exact congrArg (_ :: ·) (msExtractVals_matches hr h1)
  | .ptr _ _ :: _, _ :: _, _, _, h | .pageHi _ :: _, _ :: _, _, _, h
  | .pageLo _ :: _, _ :: _, _, _, h | .any :: _, _ :: _, _, _, h => by cases h

private theorem evalMSPureSpecial_sound {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {bases : Nat → BitVec 64} (hAb0 : bases 0 = ab 0)
    (hSym : ∀ s b o, msSymMap s = some (.ptr b o) → bases b + o = symAddr s)
    (op : CorePureOp) {sargs : List MSVal} {args : List Val} {res : MSVal}
    (hArgs : List.Forall₂ (MSVal.Matches bases) sargs args)
    (hSpec : evalMSPureSpecial op sargs = some res) :
    res.Matches bases (evalCorePureOp symAddr ab tls op args) := by
  unfold evalMSPureSpecial at hSpec
  split at hSpec
  · cases hSpec; cases hArgs; simp [MSVal.Matches, evalCorePureOp, hAb0]
  · cases hSpec; cases hArgs; simp [MSVal.Matches, evalCorePureOp, hAb0]
  · rename_i s add; cases hArgs
    cases hS : msSymMap s with
    | none => simp [hS] at hSpec
    | some sv => cases sv with
      | ptr b o =>
        simp only [hS, Option.some.injEq] at hSpec; subst hSpec
        cases add with
        | ofNat n =>
          simp only [MSVal.Matches, evalCorePureOp, AtomSep.BV.bv_ofInt_ofNat]
          rw [← hSym s b o hS, BitVec.add_assoc]
        | negSucc n =>
          simp only [MSVal.Matches, evalCorePureOp]
          rw [← hSym s b o hS, BitVec.add_assoc]
      | _ => simp [hS] at hSpec
  · cases hSpec; rcases hArgs with _ | ⟨h1, _ | ⟨h2, _⟩⟩
    dsimp only [MSVal.Matches] at h1 h2; subst h1; subst h2
    simp [MSVal.Matches, evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.add_assoc]
  · cases hSpec; rcases hArgs with _ | ⟨h1, _ | ⟨h2, _⟩⟩
    dsimp only [MSVal.Matches] at h1 h2; subst h1; subst h2
    simp only [MSVal.Matches, evalCorePureOp, evalBinOp, argAt, Val.asInt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
    exact congrArg (Val.int .w64) (by rw [BitVec.add_comm, BitVec.add_assoc])
  · cases hSpec; rcases hArgs with _ | ⟨h1, _ | ⟨h2, _⟩⟩
    dsimp only [MSVal.Matches] at h1 h2; subst h1; subst h2
    simp [MSVal.Matches, evalCorePureOp, evalBinOp, argAt, Val.asInt]
  · cases hSpec; rcases hArgs with _ | ⟨h1, _ | ⟨h2, _⟩⟩
    dsimp only [MSVal.Matches] at h1 h2; subst h1; subst h2
    simp [MSVal.Matches, evalCorePureOp, evalBinOp, argAt, Val.asInt]
  · split at hSpec
    · rename_i hEq; simp only [Nat.beq_eq] at hEq; subst hEq
      simp only [Option.some.injEq] at hSpec; subst hSpec
      rcases hArgs with _ | ⟨h1, _ | ⟨h2, _⟩⟩
      dsimp only [MSVal.Matches] at h1 h2; subst h1; subst h2
      simp only [MSVal.Matches, evalCorePureOp, evalBinOp, argAt, Val.asInt, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
      exact congrArg (Val.int .w64) (by rw [BitVec.add_zero]; exact LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine.bv64_page_add_off _)
    · cases hSpec
  · split at hSpec
    · rename_i hEq; simp only [Nat.beq_eq] at hEq; subst hEq
      simp only [Option.some.injEq] at hSpec; subst hSpec
      rcases hArgs with _ | ⟨h1, _ | ⟨h2, _⟩⟩
      dsimp only [MSVal.Matches] at h1 h2; subst h1; subst h2
      simp only [MSVal.Matches, evalCorePureOp, evalBinOp, argAt, Val.asInt, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
      exact congrArg (Val.int .w64) (by rw [BitVec.add_comm, BitVec.add_zero]; exact LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine.bv64_page_add_off _)
    · cases hSpec
  · cases hSpec; rcases hArgs with _ | ⟨h1, _ | ⟨h2, _⟩⟩
    dsimp only [MSVal.Matches] at h1 h2; subst h1; subst h2
    simp only [MSVal.Matches, evalCorePureOp, evalBinOp, argAt, Val.asInt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
    exact congrArg (Val.int .w64) (by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc])
  · cases hSpec; rcases hArgs with _ | ⟨h1, _ | ⟨h2, _⟩⟩
    dsimp only [MSVal.Matches] at h1 h2; subst h1; subst h2
    simp [MSVal.Matches, evalCorePureOp, evalBinOp, argAt, Val.asInt]
  · cases hSpec; rcases hArgs with _ | ⟨h1, _ | ⟨h2, _⟩⟩
    dsimp only [MSVal.Matches] at h1 h2; subst h1; subst h2
    simp [MSVal.Matches, evalCorePureOp, evalBinOp, argAt, Val.asInt]
  · rename_i b1 o1 b2 o2; split at hSpec
    · rename_i hEq; simp only [Nat.beq_eq] at hEq; subst hEq
      simp only [Option.some.injEq] at hSpec; subst hSpec
      rcases hArgs with _ | ⟨h1, _ | ⟨h2, _⟩⟩
      dsimp only [MSVal.Matches] at h1 h2; subst h1; subst h2
      simp only [MSVal.Matches, evalCorePureOp, evalCmpPred, argAt, Val.asInt, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
      exact congrArg Val.bool (Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, Nat.beq_eq, bv_toNat_eq_iff]; constructor <;> intro h <;> bv_omega))
    · cases hSpec
  · rename_i b1 o1 b2 o2; split at hSpec
    · rename_i hEq; simp only [Nat.beq_eq] at hEq; subst hEq
      simp only [Option.some.injEq] at hSpec; subst hSpec
      rcases hArgs with _ | ⟨h1, _ | ⟨h2, _⟩⟩
      dsimp only [MSVal.Matches] at h1 h2; subst h1; subst h2
      simp only [MSVal.Matches, evalCorePureOp, evalCmpPred, argAt, Val.asInt, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
      exact congrArg Val.bool (Bool.eq_iff_iff.mpr (by
        by_cases h : o1 = o2
        · subst h; simp
        · have h1 : bases b1 + o1 ≠ bases b1 + o2 := fun he => h (by bv_omega)
          have h2 : o1.toNat.beq o2.toNat = false := Bool.eq_false_iff.mpr (by simp [Nat.beq_eq, bv_toNat_eq_iff, h])
          simp [h1, h2]))
    · cases hSpec
  · rename_i ty c t f
    rcases hArgs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _⟩⟩⟩
    dsimp only [MSVal.Matches] at h1; subst h1
    have hSel : ∀ (sv : MSVal) (v : Val), sv.Matches bases v →
        (match sv with
          | .ptr _ _ | .pageHi _ | .pageLo _ => if ty == .int .w64 then some sv else none
          | .val v0 => if v0.ty == ty then some sv else none
          | .any => some .any) = some res →
        res.Matches bases (if v.ty = ty then v else Val.default ty) := by
      intro sv v hmv hS
      cases sv with
      | ptr _ _ | pageHi _ | pageLo _ =>
        dsimp only [] at hS; split at hS
        · rename_i hT; simp only [beq_iff_eq] at hT; subst hT
          simp only [Option.some.injEq] at hS; subst hS
          dsimp only [MSVal.Matches] at hmv; subst hmv; simp [Val.ty, MSVal.Matches]
        · cases hS
      | val v0 =>
        dsimp only [] at hS; split at hS
        · rename_i hT; simp only [beq_iff_eq] at hT; subst hT
          simp only [Option.some.injEq] at hS; subst hS
          dsimp only [MSVal.Matches] at hmv; subst hmv; simp [MSVal.Matches]
        · cases hS
      | any => simp only [Option.some.injEq] at hS; subst hS; trivial
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, evalCorePureOp, argAt, Val.asBool, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hSpec ⊢
    · exact hSel f _ h3 hSpec
    · exact hSel t _ h2 hSpec
  · cases hSpec; cases hArgs; rfl
  · cases hSpec; cases hArgs; rfl
  · cases hSpec; trivial
  · cases hSpec; trivial
  · cases hSpec; rcases hArgs with _ | ⟨h1, _⟩; dsimp only [MSVal.Matches] at h1; subst h1; rfl
  · cases hSpec; rcases hArgs with _ | ⟨h1, _ | ⟨h2, _⟩⟩; dsimp only [MSVal.Matches] at h1 h2; subst h1; subst h2; rfl
  · cases hSpec; rcases hArgs with _ | ⟨h1, _ | ⟨h2, _⟩⟩; dsimp only [MSVal.Matches] at h1 h2; subst h1; subst h2; rfl
  · cases hSpec; rcases hArgs with _ | ⟨h1, _ | ⟨h2, _⟩⟩; dsimp only [MSVal.Matches] at h1 h2; subst h1; subst h2
    simp only [MSVal.Matches, evalCorePureOp, evalCmpPred, argAt, Val.asInt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
    exact congrArg Val.bool (Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq, bv_toNat_eq_iff]))
  · cases hSpec

private theorem evalMSPure_sound {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {bases : Nat → BitVec 64} (hAb0 : bases 0 = ab 0)
    (hSym : ∀ s b o, msSymMap s = some (.ptr b o) → bases b + o = symAddr s)
    (op : CorePureOp) {sargs : List MSVal} {args : List Val}
    (hArgs : List.Forall₂ (MSVal.Matches bases) sargs args) :
    (evalMSPure op sargs).Matches bases (evalCorePureOp symAddr ab tls op args) := by
  dsimp only [evalMSPure]
  cases hSpec : evalMSPureSpecial op sargs with
  | some res => exact evalMSPureSpecial_sound hAb0 hSym op hArgs hSpec
  | none =>
    dsimp only []; split
    · rename_i hAF
      cases hM : msExtractVals sargs with
      | none => trivial
      | some vs =>
        have hEq := msExtractVals_matches hArgs hM; subst hEq
        exact evalCorePureOp_addrFree symAddr _ ab _ tls _ op args hAF
    · trivial

private structure MSCtx where
  bases : Nat → BitVec 64
  roDq : Nat → Dfrac
  roBytes : Nat → List (BitVec 8)

private inductive MSRegion where
  | ro (b off len : Nat)
  | rw (b off len : Nat) (slots : List (Nat × MSVal))
  | uninit (b off len : Nat)
deriving DecidableEq

private def msSlotsBeq : List (Nat × MSVal) → List (Nat × MSVal) → Bool
  | [], [] => true
  | (o1, v1) :: r1, (o2, v2) :: r2 => Nat.beq o1 o2 && msValBeq v1 v2 && msSlotsBeq r1 r2
  | _, _ => false

private theorem msSlotsBeq_iff : ∀ a b : List (Nat × MSVal), msSlotsBeq a b = true ↔ a = b
  | [], [] => by simp [msSlotsBeq]
  | [], _ :: _ | _ :: _, [] => by simp [msSlotsBeq]
  | (o1, v1) :: r1, (o2, v2) :: r2 => by simp [msSlotsBeq, Nat.beq_eq, msValBeq_iff, msSlotsBeq_iff r1 r2]

private def msRegionBeq : MSRegion → MSRegion → Bool
  | .ro b1 o1 l1, .ro b2 o2 l2 => Nat.beq b1 b2 && Nat.beq o1 o2 && Nat.beq l1 l2
  | .rw b1 o1 l1 s1, .rw b2 o2 l2 s2 => Nat.beq b1 b2 && Nat.beq o1 o2 && Nat.beq l1 l2 && msSlotsBeq s1 s2
  | .uninit b1 o1 l1, .uninit b2 o2 l2 => Nat.beq b1 b2 && Nat.beq o1 o2 && Nat.beq l1 l2
  | _, _ => false

private theorem msRegionBeq_iff (a b : MSRegion) : msRegionBeq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [msRegionBeq, Nat.beq_eq, msSlotsBeq_iff, and_assoc]

private def msRegionListBeq : List MSRegion → List MSRegion → Bool
  | [], [] => true
  | a :: ar, b :: br => msRegionBeq a b && msRegionListBeq ar br
  | _, _ => false

private theorem msRegionListBeq_iff : ∀ a b : List MSRegion, msRegionListBeq a b = true ↔ a = b
  | [], [] => by simp [msRegionListBeq]
  | [], _ :: _ | _ :: _, [] => by simp [msRegionListBeq]
  | a :: ar, b :: br => by simp [msRegionListBeq, msRegionBeq_iff, msRegionListBeq_iff ar br]

private def MSSlotsMatch (bases : Nat → BitVec 64) (bs : List (BitVec 8))
    (slots : List (Nat × MSVal)) : Prop :=
  ∀ p ∈ slots, p.1 + 8 ≤ bs.length ∧ p.2.isTrackable = true ∧
    ∃ v, p.2.Matches bases v ∧ (bs.drop p.1).take 8 = Val.encodeLE .w64 v

private def msRegionInterp (ctx : MSCtx) : MSRegion → SepProp
  | .ro b off len => ⌜(ctx.roBytes b).length = len⌝ ∗ ptsTo (ctx.bases b + BitVec.ofNat 64 off) (ctx.roDq b) (ctx.roBytes b)
  | .rw b off len slots => ∃ₛ bs : List (BitVec 8), ⌜bs.length = len ∧ MSSlotsMatch ctx.bases bs slots⌝ ∗ ptsTo (ctx.bases b + BitVec.ofNat 64 off) .full bs
  | .uninit b off len => ptsToUninit (ctx.bases b + BitVec.ofNat 64 off) len

private theorem msRw_intro {ctx : MSCtx} {b off len : Nat} {slots : List (Nat × MSVal)}
    (bs : List (BitVec 8)) (hLen : bs.length = len) (hSl : MSSlotsMatch ctx.bases bs slots) :
    ptsTo (ctx.bases b + BitVec.ofNat 64 off) .full bs ⊢ msRegionInterp ctx (.rw b off len slots) := by
  unfold msRegionInterp
  refine AtomSep.Entails.trans ?_ (sepExists_intro _ bs)
  exact pure_sepConj_intro_left ⟨hLen, hSl⟩ (AtomSep.Entails.refl _)

private def msMemInterp (ctx : MSCtx) : List MSRegion → SepProp
  | [] => emp
  | r :: rest => msRegionInterp ctx r ∗ msMemInterp ctx rest

private theorem msMemInterp_append (ctx : MSCtx) (xs ys : List MSRegion) :
    msMemInterp ctx (xs ++ ys) = (msMemInterp ctx xs ∗ msMemInterp ctx ys) := by
  induction xs with
  | nil => simp [msMemInterp, emp_sepConj]
  | cons x xs ih => simp [msMemInterp, ih, sepConj_assoc]

private def msSplitAt (b cut : Nat) : List MSRegion → List MSRegion
  | [] => []
  | r :: rest =>
      let tail := msSplitAt b cut rest
      match r with
      | .rw b' ro len slots =>
          match Nat.beq b' b && Nat.blt ro cut && Nat.blt cut (Nat.add ro len) with
          | true =>
            let leftLen := Nat.sub cut ro
            let leftSlots := slots.filter (fun p => Nat.ble (Nat.add p.1 8) leftLen)
            let rightSlots := slots.filterMap (fun p => match Nat.ble leftLen p.1 with | true => some (Nat.sub p.1 leftLen, p.2) | false => none)
            .rw b ro leftLen leftSlots :: .rw b cut (Nat.sub (Nat.add ro len) cut) rightSlots :: tail
          | false => r :: tail
      | .uninit b' ro len =>
          match Nat.beq b' b && Nat.blt ro cut && Nat.blt cut (Nat.add ro len) with
          | true => .uninit b ro (Nat.sub cut ro) :: .uninit b cut (Nat.sub (Nat.add ro len) cut) :: tail
          | false => r :: tail
      | .ro _ _ _ => r :: tail

private theorem msSplitAt_sound (ctx : MSCtx) (b cut : Nat) (mem : List MSRegion) :
    msMemInterp ctx mem ⊢ msMemInterp ctx (msSplitAt b cut mem) := by
  induction mem with
  | nil => exact AtomSep.Entails.refl _
  | cons r rest ih =>
    dsimp only [msSplitAt]
    cases r with
    | ro _ _ _ => exact sepConj_mono (AtomSep.Entails.refl _) ih
    | uninit b' ro len =>
      dsimp only []; split
      · rename_i hC; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, nat_add_eq] at hC
        rcases hC with ⟨⟨rfl, hLt1⟩, hLt2⟩; dsimp only [msMemInterp, msRegionInterp]; simp only [nat_add_eq, nat_sub_eq]
        refine AtomSep.Entails.trans (sepConj_mono (pure_sepConj_of_entails (ptsToUninit_length_le _ _)) ih) ?_
        refine pure_sepConj_elim_mid fun hLen64 => ?_
        have hSp : ptsToUninit (ctx.bases b' + BitVec.ofNat 64 ro) len =
            (ptsToUninit (ctx.bases b' + BitVec.ofNat 64 ro) (cut - ro) ∗
             ptsToUninit (ctx.bases b' + BitVec.ofNat 64 cut) (ro + len - cut)) := by
          conv_lhs => rw [show len = (cut - ro) + (ro + len - cut) by omega]
          rw [ptsToUninit_split _ _ _ (by omega), bv64_add_ofNat_add, show ro + (cut - ro) = cut by omega]
        rw [hSp]; sep_perm
      · exact sepConj_mono (AtomSep.Entails.refl _) ih
    | rw b' ro len slots =>
      dsimp only []; split
      · rename_i hC; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, nat_add_eq] at hC
        rcases hC with ⟨⟨rfl, hLt1⟩, hLt2⟩; dsimp only [msMemInterp, msRegionInterp]; simp only [nat_add_eq, nat_sub_eq]
        refine AtomSep.Entails.trans (sepConj_mono (AtomSep.Entails.refl _) ih) (sepExists_sepConj_elim_left fun bs => ?_)
        refine pure_sepConj_elim_mid fun ⟨hLen, hSlots⟩ => ?_
        refine AtomSep.Entails.trans (sepConj_mono_left _ (pure_sepConj_of_entails (ptsTo_length_le _ _ _))) ?_
        refine pure_sepConj_elim_mid fun hLen64 => ?_
        have hLenL : (bs.take (cut - ro)).length = cut - ro := by simp [hLen]; omega
        have hLenR : (bs.drop (cut - ro)).length = ro + len - cut := by simp [hLen]; omega
        have hSlotsL : MSSlotsMatch ctx.bases (bs.take (cut - ro)) (slots.filter (fun p => Nat.ble (p.1 + 8) (cut - ro))) := by
          intro p hp; simp only [List.mem_filter, Nat.ble_eq] at hp
          obtain ⟨hBnd, hTr, v, hMv, hSl⟩ := hSlots p hp.1
          refine ⟨by omega, hTr, v, hMv, ?_⟩
          rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]; exact hSl
        have hSlotsR : MSSlotsMatch ctx.bases (bs.drop (cut - ro))
            (slots.filterMap (fun p => match Nat.ble (cut - ro) p.1 with | true => some (p.1 - (cut - ro), p.2) | false => none)) := by
          intro p hp; simp only [List.mem_filterMap] at hp; rcases hp with ⟨q, hqM, hqE⟩
          split at hqE
          · rename_i hLe; simp only [Nat.ble_eq] at hLe; simp only [Option.some.injEq] at hqE; subst hqE
            obtain ⟨hBnd, hTr, v, hMv, hSl⟩ := hSlots q hqM
            refine ⟨by omega, hTr, v, hMv, ?_⟩
            rw [List.drop_drop, show cut - ro + (q.1 - (cut - ro)) = q.1 by omega]; exact hSl
          · cases hqE
        have hPts : ptsTo (ctx.bases b' + BitVec.ofNat 64 ro) .full bs =
            (ptsTo (ctx.bases b' + BitVec.ofNat 64 ro) .full (bs.take (cut - ro)) ∗
             ptsTo (ctx.bases b' + BitVec.ofNat 64 cut) .full (bs.drop (cut - ro))) := by
          conv_lhs => rw [← List.take_append_drop (cut - ro) bs]
          rw [ptsTo_append (by omega), hLenL, bv64_add_ofNat_add, show ro + (cut - ro) = cut by omega]
        rw [hPts]
        refine AtomSep.Entails.trans (Q := ptsTo (ctx.bases b' + BitVec.ofNat 64 ro) .full (bs.take (cut - ro)) ∗
          ptsTo (ctx.bases b' + BitVec.ofNat 64 cut) .full (bs.drop (cut - ro)) ∗
          msMemInterp ctx (msSplitAt b' cut rest)) (by sep_perm) ?_
        refine sepConj_mono (msRw_intro _ hLenL hSlotsL) (sepConj_mono (msRw_intro _ hLenR hSlotsR) (AtomSep.Entails.refl _))
      · exact sepConj_mono (AtomSep.Entails.refl _) ih

private def msPopExact (b off : Nat) : List MSRegion → Option (Nat × List MSRegion)
  | [] => none
  | r :: rest =>
      match r with
      | .rw b' ro len _ | .uninit b' ro len =>
          match Nat.beq b' b && Nat.beq ro off && Nat.blt 0 len with
          | true => some (len, rest)
          | false => match msPopExact b off rest with | none => none | some (l, rem) => some (l, r :: rem)
      | .ro _ _ _ => match msPopExact b off rest with | none => none | some (l, rem) => some (l, r :: rem)

private theorem bupd_sepConj_pair (P Q : SepProp) : ((|==> P) ∗ (|==> Q)) ⊢ |==> (P ∗ Q) :=
  AtomSep.Entails.trans (bupd_frame_r _ _)
    (AtomSep.Entails.trans (bupd_mono (AtomSep.bupd_frame_l _ _)) (AtomSep.Entails.of_eq (bupd_trans _)))

private theorem msPopExact_sound (ctx : MSCtx) (b off : Nat) :
    ∀ {mem rem : List MSRegion} {len : Nat}, msPopExact b off mem = some (len, rem) →
      0 < len ∧ (msMemInterp ctx mem ⊢ (|==> ptsToUninit (ctx.bases b + BitVec.ofNat 64 off) len) ∗ msMemInterp ctx rem)
  | [], _, _, h => by cases h
  | r :: rest, rem, len, h => by
    have hTail : (match msPopExact b off rest with | none => none | some (l, rm) => some (l, r :: rm)) = some (len, rem) →
        0 < len ∧ (msMemInterp ctx (r :: rest) ⊢ (|==> ptsToUninit (ctx.bases b + BitVec.ofNat 64 off) len) ∗ msMemInterp ctx rem) := by
      intro hm
      cases hR : msPopExact b off rest with
      | none => rw [hR] at hm; cases hm
      | some p =>
        rcases p with ⟨l, rm⟩; rw [hR] at hm; cases hm
        obtain ⟨hPos, hSub⟩ := msPopExact_sound ctx b off hR
        exact ⟨hPos, AtomSep.Entails.trans (sepConj_mono_right _ hSub) (by dsimp only [msMemInterp]; sep_perm)⟩
    cases r with
    | ro _ _ _ => exact hTail h
    | uninit b' ro rLen =>
      dsimp only [msPopExact] at h; split at h
      · rename_i hC; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hC
        rcases hC with ⟨⟨rfl, rfl⟩, hPos⟩; cases h; exact ⟨hPos, sepConj_mono_left _ (bupd_intro _)⟩
      · exact hTail h
    | rw b' ro rLen slots =>
      dsimp only [msPopExact] at h; split at h
      · rename_i hC; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hC
        rcases hC with ⟨⟨rfl, rfl⟩, hPos⟩; cases h; refine ⟨hPos, ?_⟩
        dsimp only [msMemInterp, msRegionInterp]
        refine sepExists_sepConj_elim_left fun bs => pure_sepConj_elim_mid fun ⟨hLen, _⟩ =>
          sepConj_mono_left _ (by rw [← hLen]; exact AtomSep.IPM.ptsTo_to_uninit _ bs)
      · exact hTail h

private def msExtractSpan (b : Nat) : Nat → Nat → Nat → List MSRegion → Option (List MSRegion)
  | 0, _, _, _ => none
  | fuel + 1, cur, target, mem =>
      match Nat.beq cur target with
      | true => some mem
      | false => match Nat.blt cur target with
        | true =>
          match msPopExact b cur mem with
          | some (len, rem) =>
              let nxt := Nat.add cur len
              match Nat.ble nxt target with
              | true => msExtractSpan b fuel nxt target rem
              | false => none
          | none => none
        | false => none

private theorem msExtractSpan_sound (ctx : MSCtx) (b : Nat) :
    ∀ (fuel cur target : Nat) {mem rem : List MSRegion}, msExtractSpan b fuel cur target mem = some rem →
      msMemInterp ctx mem ⊢ (|==> ptsToUninit (ctx.bases b + BitVec.ofNat 64 cur) (target - cur)) ∗ msMemInterp ctx rem
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, cur, target, mem, rem, h => by
    dsimp only [msExtractSpan] at h; split at h
    · rename_i hEq; simp only [Nat.beq_eq] at hEq; subst hEq; cases h
      simp only [Nat.sub_self, ptsToUninit_zero]
      exact AtomSep.Entails.trans (AtomSep.Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ (bupd_intro _))
    · split at h
      · rename_i hLt; simp only [Nat.blt_eq] at hLt
        cases hPop : msPopExact b cur mem with
        | none => rw [hPop] at h; cases h
        | some p =>
          rcases p with ⟨l, rem'⟩; rw [hPop] at h; dsimp only [nat_add_eq] at h; split at h
          · rename_i hLe; simp only [Nat.ble_eq] at hLe
            obtain ⟨_, hHead⟩ := msPopExact_sound ctx b cur hPop
            have hTail := msExtractSpan_sound ctx b fuel (cur + l) target h
            refine AtomSep.Entails.trans hHead (AtomSep.Entails.trans (sepConj_mono_right _ hTail) ?_)
            refine AtomSep.Entails.trans (Q := ((|==> ptsToUninit (ctx.bases b + BitVec.ofNat 64 cur) l) ∗
                (|==> ptsToUninit (ctx.bases b + BitVec.ofNat 64 (cur + l)) (target - (cur + l)))) ∗
                msMemInterp ctx rem) (by sep_perm) (sepConj_mono_left _ ?_)
            refine AtomSep.Entails.trans (bupd_sepConj_pair _ _) (bupd_mono ?_)
            exact AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (bv64_add_ofNat_add _ _ _) (by omega)
          · cases h
      · cases h

private def msCarveUninit (b off len : Nat) (mem : List MSRegion) : Option (List MSRegion) :=
  let endOff := Nat.add off len
  let m1 := msSplitAt b endOff (msSplitAt b off mem)
  msExtractSpan b (Nat.add m1.length 1) off endOff m1

private theorem msCarveUninit_sound (ctx : MSCtx) (b off len : Nat)
    {mem rem : List MSRegion} (h : msCarveUninit b off len mem = some rem) :
    msMemInterp ctx mem ⊢ (|==> ptsToUninit (ctx.bases b + BitVec.ofNat 64 off) len) ∗ msMemInterp ctx rem := by
  dsimp only [msCarveUninit, nat_add_eq] at h
  simpa only [Nat.add_sub_cancel_left] using AtomSep.Entails.trans
    (AtomSep.Entails.trans (msSplitAt_sound ctx b off mem) (msSplitAt_sound ctx b (off + len) _))
    (msExtractSpan_sound ctx b _ off (off + len) h)

private def msCoalescePair (b : Nat) : Nat → List MSRegion → List MSRegion
  | 0, mem => mem
  | _ + 1, [] => []
  | _ + 1, [r] => [r]
  | fuel + 1, r1 :: r2 :: rest =>
      match r1, r2 with
      | .rw b1 o1 l1 s1, .rw b2 o2 l2 s2 =>
          match Nat.beq b1 b && Nat.beq b2 b && Nat.beq (Nat.add o1 l1) o2 with
          | true =>
            let s' := match s2 with | [] => s1 | _ => s1 ++ s2.map (fun p => (Nat.add p.1 l1, p.2))
            msCoalescePair b fuel (.rw b o1 (Nat.add l1 l2) s' :: rest)
          | false =>
            match Nat.beq b1 b && Nat.beq b2 b && Nat.beq (Nat.add o2 l2) o1 with
            | true =>
              let s' := match s1 with | [] => s2 | _ => s2 ++ s1.map (fun p => (Nat.add p.1 l2, p.2))
              msCoalescePair b fuel (.rw b o2 (Nat.add l2 l1) s' :: rest)
            | false => r1 :: msCoalescePair b fuel (r2 :: rest)
      | _, _ => r1 :: msCoalescePair b fuel (r2 :: rest)

private theorem ptsTo_len_le_userVa (a : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo a .full bs ⊢ ⌜bs.length ≤ USER_VA_LIMIT⌝ ∗ ptsTo a .full bs := by
  by_cases h : bs = []
  · subst h; exact pure_sepConj_intro_left (by simp) (AtomSep.Entails.refl _)
  · exact AtomSep.Entails.trans (pure_sepConj_of_entails (ptsTo_va_bound h))
      (pure_sepConj_elim_left fun hU => pure_sepConj_intro_left (by omega) (AtomSep.Entails.refl _))

private theorem msCoalesceTwo_sound (ctx : MSCtx) (b o1 l1 l2 : Nat) (s1 s2 : List (Nat × MSVal)) :
    (msRegionInterp ctx (.rw b o1 l1 s1) ∗ msRegionInterp ctx (.rw b (o1 + l1) l2 s2)) ⊢
    msRegionInterp ctx (.rw b o1 (l1 + l2) (s1 ++ s2.map (fun p => (p.1 + l1, p.2)))) := by
  dsimp only [msRegionInterp]
  refine sepExists_sepConj_elim_left fun bs1 => AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_comm _ _))
    (sepExists_sepConj_elim_left fun bs2 => ?_)
  refine AtomSep.Entails.trans (Q := ⌜bs2.length = l2 ∧ MSSlotsMatch ctx.bases bs2 s2⌝ ∗
      ⌜bs1.length = l1 ∧ MSSlotsMatch ctx.bases bs1 s1⌝ ∗
      ptsTo (ctx.bases b + BitVec.ofNat 64 o1) .full bs1 ∗
      ptsTo (ctx.bases b + BitVec.ofNat 64 (o1 + l1)) .full bs2) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hL2, hS2⟩ => pure_sepConj_elim_left fun ⟨hL1, hS1⟩ => ?_
  refine AtomSep.Entails.trans (sepConj_mono (ptsTo_len_le_userVa _ bs1) (ptsTo_len_le_userVa _ bs2)) ?_
  refine AtomSep.Entails.trans (Q := ⌜bs1.length ≤ USER_VA_LIMIT⌝ ∗ ⌜bs2.length ≤ USER_VA_LIMIT⌝ ∗
      ptsTo (ctx.bases b + BitVec.ofNat 64 o1) .full bs1 ∗
      ptsTo (ctx.bases b + BitVec.ofNat 64 (o1 + l1)) .full bs2) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hU1 => pure_sepConj_elim_left fun hU2 => ?_
  have hSum64 : bs1.length + bs2.length ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hU1 hU2; omega
  have hSlots : MSSlotsMatch ctx.bases (bs1 ++ bs2) (s1 ++ s2.map (fun p => (p.1 + l1, p.2))) := by
    intro p hp; rcases List.mem_append.mp hp with hp1 | hp2
    · obtain ⟨hB, hT, v, hM, hSl⟩ := hS1 p hp1
      refine ⟨by simp; omega, hT, v, hM, ?_⟩
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]; exact hSl
    · simp only [List.mem_map] at hp2; rcases hp2 with ⟨q, hq, rfl⟩
      obtain ⟨hB, hT, v, hM, hSl⟩ := hS2 q hq
      refine ⟨by simp; omega, hT, v, hM, ?_⟩
      rw [show q.1 + l1 = bs1.length + q.1 by omega, List.drop_append,
        List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]; exact hSl
  refine AtomSep.Entails.trans ?_ (msRw_intro (bs1 ++ bs2) (by simp [hL1, hL2]) hSlots)
  rw [ptsTo_append hSum64, hL1, bv64_add_ofNat_add]; exact AtomSep.Entails.refl _

private theorem msCoalescePair_sound (ctx : MSCtx) (b : Nat) :
    ∀ (fuel : Nat) (mem : List MSRegion), msMemInterp ctx mem ⊢ msMemInterp ctx (msCoalescePair b fuel mem)
  | 0, _ | _ + 1, [] | _ + 1, [_] => AtomSep.Entails.refl _
  | fuel + 1, .rw b1 o1 l1 s1 :: .rw b2 o2 l2 s2 :: rest => by
    dsimp only [msCoalescePair]; split
    · rename_i hC; simp only [Bool.and_eq_true, Nat.beq_eq, nat_add_eq] at hC; rcases hC with ⟨⟨rfl, rfl⟩, rfl⟩
      have hS : (match s2 with | [] => s1 | _ => s1 ++ s2.map (fun p => (Nat.add p.1 l1, p.2))) = s1 ++ s2.map (fun p => (p.1 + l1, p.2)) := by
        cases s2 <;> simp
      rw [hS, nat_add_eq]
      exact AtomSep.Entails.trans (Q := msMemInterp ctx (.rw b2 o1 (l1 + l2) _ :: rest))
        (AtomSep.Entails.trans (AtomSep.Entails.of_eq (by dsimp only [msMemInterp]; rw [sepConj_assoc]))
          (sepConj_mono_left _ (msCoalesceTwo_sound ctx b2 o1 l1 l2 s1 s2))) (msCoalescePair_sound ctx b2 fuel _)
    · split
      · rename_i hC; simp only [Bool.and_eq_true, Nat.beq_eq, nat_add_eq] at hC; rcases hC with ⟨⟨rfl, rfl⟩, rfl⟩
        have hS : (match s1 with | [] => s2 | _ => s2 ++ s1.map (fun p => (Nat.add p.1 l2, p.2))) = s2 ++ s1.map (fun p => (p.1 + l2, p.2)) := by
          cases s1 <;> simp
        rw [hS, nat_add_eq]
        exact AtomSep.Entails.trans (Q := msMemInterp ctx (.rw b2 o2 (l2 + l1) _ :: rest))
          (AtomSep.Entails.trans (Q := (msRegionInterp ctx (.rw b2 o2 l2 s2) ∗ msRegionInterp ctx (.rw b2 (o2 + l2) l1 s1)) ∗ msMemInterp ctx rest)
            (by dsimp only [msMemInterp]; sep_perm)
            (sepConj_mono_left _ (msCoalesceTwo_sound ctx b2 o2 l2 l1 s2 s1))) (msCoalescePair_sound ctx b2 fuel _)
      · exact sepConj_mono_right _ (msCoalescePair_sound ctx b fuel (MSRegion.rw b2 o2 l2 s2 :: rest))
  | fuel + 1, .rw _ _ _ _ :: .ro b2 o2 l2 :: rest => sepConj_mono_right _ (msCoalescePair_sound ctx b fuel (.ro b2 o2 l2 :: rest))
  | fuel + 1, .rw _ _ _ _ :: .uninit b2 o2 l2 :: rest => sepConj_mono_right _ (msCoalescePair_sound ctx b fuel (.uninit b2 o2 l2 :: rest))
  | fuel + 1, .ro _ _ _ :: r2 :: rest => sepConj_mono_right _ (msCoalescePair_sound ctx b fuel (r2 :: rest))
  | fuel + 1, .uninit _ _ _ :: r2 :: rest => sepConj_mono_right _ (msCoalescePair_sound ctx b fuel (r2 :: rest))

private def msRegionKey : MSRegion → Nat × Nat
  | .ro b o _ | .rw b o _ _ | .uninit b o _ => (b, o)

private def msInsertSorted (r : MSRegion) : List MSRegion → List MSRegion
  | [] => [r]
  | h :: t =>
      let (rb, ro) := msRegionKey r; let (hb, ho) := msRegionKey h
      match Nat.blt rb hb || (Nat.beq rb hb && Nat.ble ro ho) with
      | true => r :: h :: t
      | false => h :: msInsertSorted r t

private theorem msInsertSorted_sound (ctx : MSCtx) (r : MSRegion) :
    ∀ mem : List MSRegion, (msRegionInterp ctx r ∗ msMemInterp ctx mem) ⊢ msMemInterp ctx (msInsertSorted r mem)
  | [] => AtomSep.Entails.refl _
  | h :: t => by
    dsimp only [msInsertSorted]; split
    · exact AtomSep.Entails.refl _
    · exact AtomSep.Entails.trans (Q := msRegionInterp ctx h ∗ (msRegionInterp ctx r ∗ msMemInterp ctx t))
        (by dsimp only [msMemInterp]; sep_perm) (sepConj_mono_right _ (msInsertSorted_sound ctx r t))

private def msAddRw (b off len : Nat) (slots : List (Nat × MSVal)) (mem : List MSRegion) : List MSRegion :=
  let ins := msInsertSorted (.rw b off len slots) mem
  msCoalescePair b (Nat.add ins.length 1) ins

private theorem msAddRw_sound (ctx : MSCtx) (b off len : Nat) (slots : List (Nat × MSVal)) (mem : List MSRegion) :
    (msRegionInterp ctx (.rw b off len slots) ∗ msMemInterp ctx mem) ⊢ msMemInterp ctx (msAddRw b off len slots mem) :=
  AtomSep.Entails.trans (msInsertSorted_sound ctx _ mem) (msCoalescePair_sound ctx b _ _)

private theorem ptsTo_focus_slice {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off len : Nat} (hBnd : off + len ≤ bs.length) :
    ptsTo base dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
      (ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) -∗ ptsTo base dq bs) := by
  refine AtomSep.Entails.trans (pure_sepConj_of_entails (ptsTo_length_le _ _ _)) (pure_sepConj_elim_left fun hLen64 => ?_)
  rw [ptsTo_split_slice hBnd hLen64]
  refine AtomSep.Entails.trans (Q := ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
      (ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len)))) (by sep_perm) ?_
  exact sepConj_mono_right _ (sepImp_intro (by sep_perm))

private theorem msFocus_frame {a : BitVec 64} {P : Dfrac → List (BitVec 8) → Prop} {H R : SepProp}
    (hR : R ⊢ ∃ₛ dq, ∃ₛ bs, ⌜P dq bs⌝ ∗ ptsTo a dq bs ∗ (ptsTo a dq bs -∗ R)) :
    (H ∗ R) ⊢ ∃ₛ dq, ∃ₛ bs, ⌜P dq bs⌝ ∗ ptsTo a dq bs ∗ (ptsTo a dq bs -∗ (H ∗ R)) := by
  refine AtomSep.Entails.trans (sepConj_mono_right _ hR)
    (AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_comm _ _)) (sepExists_sepConj_elim_left fun dq =>
      sepExists_sepConj_elim_left fun bs => ?_))
  refine AtomSep.Entails.trans ?_ (sepExists_intro _ dq)
  refine AtomSep.Entails.trans ?_ (sepExists_intro _ bs)
  refine AtomSep.Entails.trans (Q := ⌜P dq bs⌝ ∗ ptsTo a dq bs ∗ ((ptsTo a dq bs -∗ R) ∗ H)) (by sep_perm) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  exact AtomSep.Entails.trans (Q := H ∗ ((ptsTo a dq bs -∗ R) ∗ ptsTo a dq bs)) (by sep_perm)
    (sepConj_mono_right _ (sepImp_elim (AtomSep.Entails.refl _)))

private def msCheckReadable (b off len : Nat) : List MSRegion → Bool
  | [] => false
  | .ro b' ro rLen :: rest | .rw b' ro rLen _ :: rest =>
      (Nat.beq b' b && Nat.ble ro off && Nat.ble (Nat.add (Nat.sub off ro) len) rLen) || msCheckReadable b off len rest
  | .uninit _ _ _ :: rest => msCheckReadable b off len rest

private theorem msCheckReadable_sound (ctx : MSCtx) (b off len : Nat) :
    ∀ {mem : List MSRegion}, msCheckReadable b off len mem = true →
      msMemInterp ctx mem ⊢ ∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = len⌝ ∗ ptsTo (ctx.bases b + BitVec.ofNat 64 off) dq bs ∗
        (ptsTo (ctx.bases b + BitVec.ofNat 64 off) dq bs -∗ msMemInterp ctx mem)
  | [], h => by cases h
  | .uninit _ _ _ :: _, h => msFocus_frame (msCheckReadable_sound ctx b off len h)
  | .ro b' ro rLen :: rest, h => by
    dsimp only [msCheckReadable] at h; rcases Bool.or_eq_true_iff.mp h with hHit | hRest
    · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, nat_add_eq, nat_sub_eq] at hHit; rcases hHit with ⟨⟨rfl, hLe⟩, hBnd⟩
      dsimp only [msMemInterp, msRegionInterp]
      refine pure_sepConj_elim_mid fun hLen => ?_
      have hFoc := ptsTo_focus_slice (base := ctx.bases b' + BitVec.ofNat 64 ro) (dq := ctx.roDq b')
        (bs := ctx.roBytes b') (off := off - ro) (len := len) (by omega)
      rw [bv64_add_ofNat_add, show ro + (off - ro) = off by omega] at hFoc
      refine AtomSep.Entails.trans (sepConj_mono_left _ hFoc) ?_
      refine AtomSep.Entails.trans ?_ (sepExists_intro _ (ctx.roDq b'))
      refine AtomSep.Entails.trans ?_ (sepExists_intro _ (((ctx.roBytes b').drop (off - ro)).take len))
      refine pure_sepConj_intro_left (by simp; omega) (AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ (sepImp_intro ?_)))
      let sl := ((ctx.roBytes b').drop (off - ro)).take len
      refine AtomSep.Entails.trans (Q := ((ptsTo (ctx.bases b' + BitVec.ofNat 64 off) (ctx.roDq b') sl -∗
          ptsTo (ctx.bases b' + BitVec.ofNat 64 ro) (ctx.roDq b') (ctx.roBytes b')) ∗
          ptsTo (ctx.bases b' + BitVec.ofNat 64 off) (ctx.roDq b') sl) ∗ msMemInterp ctx rest) (by sep_perm) ?_
      exact AtomSep.Entails.trans (sepConj_mono_left _ (sepImp_elim (AtomSep.Entails.refl _)))
        (sepConj_mono_left _ (pure_sepConj_intro_left hLen (AtomSep.Entails.refl _)))
    · exact msFocus_frame (msCheckReadable_sound ctx b off len hRest)
  | .rw b' ro rLen slots :: rest, h => by
    dsimp only [msCheckReadable] at h; rcases Bool.or_eq_true_iff.mp h with hHit | hRest
    · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, nat_add_eq, nat_sub_eq] at hHit; rcases hHit with ⟨⟨rfl, hLe⟩, hBnd⟩
      dsimp only [msMemInterp, msRegionInterp]
      refine sepExists_sepConj_elim_left fun bs => pure_sepConj_elim_mid fun ⟨hLen, hSlots⟩ => ?_
      have hFoc := ptsTo_focus_slice (base := ctx.bases b' + BitVec.ofNat 64 ro) (dq := .full)
        (bs := bs) (off := off - ro) (len := len) (by omega)
      rw [bv64_add_ofNat_add, show ro + (off - ro) = off by omega] at hFoc
      refine AtomSep.Entails.trans (sepConj_mono_left _ hFoc) ?_
      refine AtomSep.Entails.trans ?_ (sepExists_intro _ AtomSep.Dfrac.full)
      refine AtomSep.Entails.trans ?_ (sepExists_intro _ ((bs.drop (off - ro)).take len))
      refine pure_sepConj_intro_left (by simp; omega) (AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ (sepImp_intro ?_)))
      let sl := (bs.drop (off - ro)).take len
      refine AtomSep.Entails.trans (Q := ((ptsTo (ctx.bases b' + BitVec.ofNat 64 off) .full sl -∗
          ptsTo (ctx.bases b' + BitVec.ofNat 64 ro) .full bs) ∗
          ptsTo (ctx.bases b' + BitVec.ofNat 64 off) .full sl) ∗ msMemInterp ctx rest) (by sep_perm) ?_
      exact AtomSep.Entails.trans (sepConj_mono_left _ (sepImp_elim (AtomSep.Entails.refl _)))
        (sepConj_mono_left _ (msRw_intro bs hLen hSlots))
    · exact msFocus_frame (msCheckReadable_sound ctx b off len hRest)

private theorem val_decodeLE_w128_of_2u64 {bs : List (BitVec 8)} {lo hi : BitVec 64}
    (hLen : bs.length = 16) (hLo : bs.take 8 = leBytes64 lo) (hHi : (bs.drop 8).take 8 = leBytes64 hi) :
    Val.decodeLE .w128 bs = .v128 (hi.zeroExtend 128 <<< 64 ||| lo.zeroExtend 128) := by
  have hBs : bs = leBytes64 lo ++ leBytes64 hi := by
    rw [← hLo, ← hHi, show (bs.drop 8).take 8 = bs.drop 8 from List.take_of_length_le (by simp [hLen]), List.take_append_drop]
  have hE0 : BitVec.extractLsb' 0 64 (hi.zeroExtend 128 <<< 64 ||| lo.zeroExtend 128) = lo := by
    ext i hi'; simp [BitVec.getElem_extractLsb', BitVec.zeroExtend, show i < 128 by omega, hi']
  have hE1 : BitVec.extractLsb' 64 64 (hi.zeroExtend 128 <<< 64 ||| lo.zeroExtend 128) = hi := by
    ext i hi'; simp [BitVec.getElem_extractLsb', BitVec.zeroExtend, show 64 ≤ 64 + i by omega,
      show ¬ (64 + i < 64) by omega, show 64 + i < 128 by omega, hi']
  rw [hBs, show leBytes64 lo ++ leBytes64 hi = leBytes128 (hi.zeroExtend 128 <<< 64 ||| lo.zeroExtend 128) by simp only [leBytes128, hE0, hE1],
    ProofLib.V4.Tactics.val_decodeLE_w128]

private theorem leBytes128_take8_drop8 (v : BitVec 128) :
    (leBytes128 v).take 8 = leBytes64 (v.truncate 64) ∧
    ((leBytes128 v).drop 8).take 8 = leBytes64 ((v >>> 64).truncate 64) := by
  have h0 : BitVec.extractLsb' 0 64 v = v.truncate 64 := by ext i; simp [BitVec.getElem_extractLsb', BitVec.truncate, BitVec.getElem_setWidth]
  have h1 : BitVec.extractLsb' 64 64 v = (v >>> 64).truncate 64 := by ext i; simp [BitVec.getElem_extractLsb', BitVec.truncate, BitVec.getElem_setWidth]
  simp only [leBytes128, h0, h1]
  exact ⟨List.take_left' (by simp [leBytes64]), by rw [List.drop_left' (by simp [leBytes64])]; exact List.take_of_length_le (by simp [leBytes64])⟩

private def msLookupLoad (b off : Nat) (w : MemW) : List MSRegion → Option MSVal
  | [] => none
  | .ro b' ro rLen :: rest =>
      match Nat.beq b' b && Nat.ble ro off && Nat.ble (Nat.add (Nat.sub off ro) w.bytes) rLen with
      | true => some .any
      | false => msLookupLoad b off w rest
  | .rw b' ro rLen slots :: rest =>
      match Nat.beq b' b && Nat.ble ro off && Nat.ble (Nat.add (Nat.sub off ro) w.bytes) rLen with
      | true =>
        match slots with
        | [] => some .any
        | _ =>
          let rel := Nat.sub off ro
          match w with
          | .w64 => some ((lookupNat slots rel).getD .any)
          | .w128 =>
            match lookupNat slots rel, lookupNat slots (Nat.add rel 8) with
            | some (.val (.int .w64 lo)), some (.val (.int .w64 hi)) =>
                some (.val (.v128 (hi.zeroExtend 128 <<< 64 ||| lo.zeroExtend 128)))
            | _, _ => some .any
          | _ => some .any
      | false => msLookupLoad b off w rest
  | .uninit _ _ _ :: rest => msLookupLoad b off w rest

private theorem msLookupLoad_sound (ctx : MSCtx) (b off : Nat) (w : MemW) :
    ∀ {mem : List MSRegion} {sv : MSVal}, msLookupLoad b off w mem = some sv →
      msMemInterp ctx mem ⊢ ∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = w.bytes ∧ sv.Matches ctx.bases (Val.decodeLE w bs)⌝ ∗
        ptsTo (ctx.bases b + BitVec.ofNat 64 off) dq bs ∗
        (ptsTo (ctx.bases b + BitVec.ofNat 64 off) dq bs -∗ msMemInterp ctx mem)
  | [], _, h => by cases h
  | .uninit _ _ _ :: _, _, h => msFocus_frame (msLookupLoad_sound ctx b off w h)
  | .ro b' ro rLen :: rest, sv, h => by
    dsimp only [msLookupLoad] at h
    cases hHit : (Nat.beq b' b && Nat.ble ro off && Nat.ble (Nat.add (Nat.sub off ro) w.bytes) rLen) with
    | true =>
      rw [hHit] at h; cases h
      refine AtomSep.Entails.trans (msCheckReadable_sound ctx b off w.bytes (by simp only [msCheckReadable, hHit, Bool.true_or]))
        (sepExists_elim fun dq => sepExists_elim fun bs => pure_sepConj_elim_left fun hLen => ?_)
      refine AtomSep.Entails.trans ?_ (sepExists_intro _ dq)
      refine AtomSep.Entails.trans ?_ (sepExists_intro _ bs)
      exact pure_sepConj_intro_left ⟨hLen, trivial⟩ (AtomSep.Entails.refl _)
    | false =>
      rw [hHit] at h; exact msFocus_frame (msLookupLoad_sound ctx b off w h)
  | .rw b' ro rLen slots :: rest, sv, h => by
    dsimp only [msLookupLoad] at h; split at h
    · rename_i hHit; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, nat_add_eq, nat_sub_eq] at hHit
      rcases hHit with ⟨⟨rfl, hLe⟩, hBnd⟩; dsimp only [msMemInterp, msRegionInterp]; simp only [nat_add_eq, nat_sub_eq] at h
      refine sepExists_sepConj_elim_left fun bs => pure_sepConj_elim_mid fun ⟨hLen, hSlots⟩ => ?_
      have hFoc := ptsTo_focus_slice (base := ctx.bases b' + BitVec.ofNat 64 ro) (dq := .full)
        (bs := bs) (off := off - ro) (len := w.bytes) (by omega)
      rw [bv64_add_ofNat_add, show ro + (off - ro) = off by omega] at hFoc
      have hMatch : sv.Matches ctx.bases (Val.decodeLE w ((bs.drop (off - ro)).take w.bytes)) := by
        cases slots with
        | nil => cases h; trivial
        | cons sp srest =>
          cases w with
          | w64 =>
            cases h
            cases hLk : lookupNat (sp :: srest) (off - ro) with
            | none => trivial
            | some sv0 =>
              obtain ⟨_, hTr, v, hMv, hSl⟩ := hSlots (off - ro, sv0) (lookupNat_mem hLk)
              simpa only [Option.getD_some, MemW.bytes, hSl, Val.decodeLE_encodeLE .w64 (MSVal.matches_w64_ty hTr hMv)] using hMv
          | w128 =>
            dsimp only [] at h
            cases hLk0 : lookupNat (sp :: srest) (off - ro) with
            | none => simp [hLk0] at h; subst h; trivial
            | some sv0 => cases hLk8 : lookupNat (sp :: srest) (off - ro + 8) with
              | none => simp [hLk0, hLk8] at h; subst h; trivial
              | some sv8 =>
                match sv0, sv8, h with
                | .val (.int .w64 lo), .val (.int .w64 hi), h =>
                  simp only [hLk0, hLk8, Option.some.injEq] at h; subst h
                  obtain ⟨_, _, _, hm0, hsl0⟩ := hSlots (off - ro, _) (lookupNat_mem hLk0)
                  obtain ⟨_, _, _, hm8, hsl8⟩ := hSlots (off - ro + 8, _) (lookupNat_mem hLk8)
                  dsimp only [MSVal.Matches] at hm0 hm8; subst hm0; subst hm8
                  exact val_decodeLE_w128_of_2u64 (by simp; omega)
                    (by dsimp only [MemW.bytes]; rw [List.take_take, Nat.min_eq_left (by decide)]; exact hsl0)
                    (by dsimp only [MemW.bytes]; rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by decide)]; exact hsl8)
                | .ptr _ _, _, h | .pageHi _ , _, h | .pageLo _, _, h | .any, _, h
                | .val (.v128 _), _, h | .val (.bool _), _, h | .val (.int .w8 _), _, h
                | .val (.int .w16 _), _, h | .val (.int .w32 _), _, h
                | .val (.int .w64 _), .ptr _ _, h | .val (.int .w64 _), .pageHi _, h
                | .val (.int .w64 _), .pageLo _, h | .val (.int .w64 _), .any, h
                | .val (.int .w64 _), .val (.v128 _), h | .val (.int .w64 _), .val (.bool _), h
                | .val (.int .w64 _), .val (.int .w8 _), h | .val (.int .w64 _), .val (.int .w16 _), h
                | .val (.int .w64 _), .val (.int .w32 _), h =>
                  simp [hLk0, hLk8] at h; subst h; trivial
          | w8 | w16 | w32 => cases h; trivial
      refine AtomSep.Entails.trans (sepConj_mono_left _ hFoc) ?_
      refine AtomSep.Entails.trans ?_ (sepExists_intro _ AtomSep.Dfrac.full)
      refine AtomSep.Entails.trans ?_ (sepExists_intro _ ((bs.drop (off - ro)).take w.bytes))
      refine pure_sepConj_intro_left ⟨by simp; omega, hMatch⟩ (AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ (sepImp_intro ?_)))
      let sl := (bs.drop (off - ro)).take w.bytes
      refine AtomSep.Entails.trans (Q := ((ptsTo (ctx.bases b' + BitVec.ofNat 64 off) .full sl -∗
          ptsTo (ctx.bases b' + BitVec.ofNat 64 ro) .full bs) ∗
          ptsTo (ctx.bases b' + BitVec.ofNat 64 off) .full sl) ∗ msMemInterp ctx rest) (by sep_perm) ?_
      exact AtomSep.Entails.trans (sepConj_mono_left _ (sepImp_elim (AtomSep.Entails.refl _)))
        (sepConj_mono_left _ (msRw_intro bs hLen hSlots))
    · exact msFocus_frame (msLookupLoad_sound ctx b off w h)

private def msPopRwExact (b off len : Nat) : List MSRegion → Option (List (Nat × MSVal) × List MSRegion)
  | [] => none
  | r :: rest =>
      match r with
      | .rw b' ro rLen slots =>
          match Nat.beq b' b && Nat.beq ro off && Nat.beq rLen len with
          | true => some (slots, rest)
          | false => match msPopRwExact b off len rest with | none => none | some (s, rem) => some (s, r :: rem)
      | _ => match msPopRwExact b off len rest with | none => none | some (s, rem) => some (s, r :: rem)

private theorem msPopRwExact_sound (ctx : MSCtx) (b off len : Nat) :
    ∀ {mem rem : List MSRegion} {slots : List (Nat × MSVal)}, msPopRwExact b off len mem = some (slots, rem) →
      (msMemInterp ctx mem ⊢ msRegionInterp ctx (.rw b off len slots) ∗ msMemInterp ctx rem) ∧
      ((msRegionInterp ctx (.rw b off len slots) ∗ msMemInterp ctx rem) ⊢ msMemInterp ctx mem)
  | [], _, _, h => by cases h
  | r :: rest, rem, slots, h => by
    have hTail : (match msPopRwExact b off len rest with | none => none | some (s, rm) => some (s, r :: rm)) = some (slots, rem) →
        (msMemInterp ctx (r :: rest) ⊢ msRegionInterp ctx (.rw b off len slots) ∗ msMemInterp ctx rem) ∧
        ((msRegionInterp ctx (.rw b off len slots) ∗ msMemInterp ctx rem) ⊢ msMemInterp ctx (r :: rest)) := by
      intro hm
      cases hR : msPopRwExact b off len rest with
      | none => rw [hR] at hm; cases hm
      | some p =>
        rcases p with ⟨s, rm⟩; rw [hR] at hm; cases hm
        obtain ⟨h1, h2⟩ := msPopRwExact_sound ctx b off len hR
        exact ⟨AtomSep.Entails.trans (sepConj_mono_right _ h1) (by dsimp only [msMemInterp]; sep_perm),
               AtomSep.Entails.trans (Q := msRegionInterp ctx r ∗ (msRegionInterp ctx (.rw b off len slots) ∗ msMemInterp ctx rm))
                 (by dsimp only [msMemInterp]; sep_perm) (sepConj_mono_right _ h2)⟩
    cases r with
    | rw b' ro rLen s0 =>
      dsimp only [msPopRwExact] at h; split at h
      · rename_i hC; simp only [Bool.and_eq_true, Nat.beq_eq] at hC; rcases hC with ⟨⟨rfl, rfl⟩, rfl⟩
        cases h; exact ⟨AtomSep.Entails.refl _, AtomSep.Entails.refl _⟩
      · exact hTail h
    | ro _ _ _ | uninit _ _ _ => exact hTail h

private theorem keccakSlicePairBytes_of_4slots {bases : Nat → BitVec 64} {bs : List (BitVec 8)}
    {slots : List (Nat × MSVal)} {bSrc oSrc lenSrc : Nat} (hLen : bs.length = 32)
    (hSlots : MSSlotsMatch bases bs slots)
    (h0 : lookupNat slots 0 = some (.ptr bSrc (BitVec.ofNat 64 oSrc)))
    (h8 : lookupNat slots 8 = some (.val (.int .w64 (BitVec.ofNat 64 lenSrc))))
    (h16 : lookupNat slots 16 = some (.ptr bSrc (BitVec.ofNat 64 oSrc)))
    (h24 : lookupNat slots 24 = some (.val (.int .w64 (BitVec.ofNat 64 lenSrc)))) :
    bs = keccakSlicePairBytes (bases bSrc + BitVec.ofNat 64 oSrc) lenSrc
      (bases bSrc + BitVec.ofNat 64 oSrc) lenSrc := by
  obtain ⟨_, _, _, hm0, hs0⟩ := hSlots (0, _) (lookupNat_mem h0)
  obtain ⟨_, _, _, hm8, hs8⟩ := hSlots (8, _) (lookupNat_mem h8)
  obtain ⟨_, _, _, hm16, hs16⟩ := hSlots (16, _) (lookupNat_mem h16)
  obtain ⟨_, _, _, hm24, hs24⟩ := hSlots (24, _) (lookupNat_mem h24)
  dsimp only [MSVal.Matches] at hm0 hm8 hm16 hm24; subst hm0; subst hm8; subst hm16; subst hm24
  have hSplit : bs = bs.take 8 ++ (bs.drop 8).take 8 ++ (bs.drop 16).take 8 ++ (bs.drop 24).take 8 := by
    rw [show (bs.drop 24).take 8 = bs.drop 24 from List.take_of_length_le (by simp [hLen]),
      List.append_assoc, List.append_assoc,
      show (24 : Nat) = 16 + 8 by rfl, ← List.drop_drop, List.take_append_drop,
      show (16 : Nat) = 8 + 8 by rfl, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  rw [hSplit, show bs.take 8 = (bs.drop 0).take 8 from rfl, hs0, hs8, hs16, hs24]
  simp [keccakSlicePairBytes, Val.encodeLE, List.append_assoc]

private def msRawRetCount (id : RawId) : Option Nat :=
  (arm64RawTable id).map fun (_, _, retTys) => retTys.length

private def natSetOfList : List Nat → NatTrie Unit
  | [] => .empty
  | k :: rest => (natSetOfList rest).set k (some ())

private theorem natSetOfList_sound {P : Nat → Prop} :
    ∀ {xs : List Nat}, (∀ k ∈ xs, P k) → ∀ k, (natSetOfList xs).get? k = some () → P k
  | [], _, _, h => by cases h
  | x :: rest, hAll, k, h => by
    simp only [natSetOfList, NatTrie.get?_set] at h
    split at h
    · rename_i hEq; subst hEq; exact hAll _ List.mem_cons_self
    · exact natSetOfList_sound (fun y hy => hAll y (List.mem_cons_of_mem _ hy)) k h

private def msRawRet1Ids : List RawId :=
  [259, 771, 816, 819, 822, 835, 848, 935, 936, 944, 2089, 2090, 2091, 2093, 2094, 2095,
   2184, 2186, 2324, 2452, 2594, 2888, 2889, 2890, 2891, 5153, 5248, 5504, 5828, 6024, 6092,
   25568, 25866, 26122, 26378, 29248, 29312, 29376, 29440, 29504, 29568, 29632, 30688,
   47372, 47420, 47612, 47885, 48112]

private def msRawRet1Trie : NatTrie Unit :=
  natSetOfList msRawRet1Ids

private theorem msRawRet1Trie_sound (id : RawId) (h : msRawRet1Trie.get? id = some ()) :
    msRawRetCount id = some 1 :=
  natSetOfList_sound (P := fun k => msRawRetCount k = some 1) (by decide) id h

private def msDropSlots (off len : Nat) : List (Nat × MSVal) → List (Nat × MSVal)
  | [] => []
  | (so, sv) :: rest =>
      match Nat.ble (Nat.add so 8) off || Nat.ble (Nat.add off len) so with
      | true => (so, sv) :: msDropSlots off len rest
      | false => msDropSlots off len rest

private theorem msDropSlots_mem {off len : Nat} :
    ∀ {slots : List (Nat × MSVal)} {p : Nat × MSVal},
      p ∈ msDropSlots off len slots → p ∈ slots ∧ (p.1 + 8 ≤ off ∨ off + len ≤ p.1)
  | [], _, h => by cases h
  | (so, sv) :: rest, p, h => by
    dsimp only [msDropSlots] at h; split at h
    · rename_i hD
      simp only [Bool.or_eq_true, Nat.ble_eq, nat_add_eq] at hD
      rcases List.mem_cons.mp h with rfl | hp'
      · exact ⟨List.mem_cons_self, hD⟩
      · obtain ⟨hIn, hDisj⟩ := msDropSlots_mem hp'
        exact ⟨List.mem_cons_of_mem _ hIn, hDisj⟩
    · obtain ⟨hIn, hDisj⟩ := msDropSlots_mem h
      exact ⟨List.mem_cons_of_mem _ hIn, hDisj⟩

private def msInsertSlot (p : Nat × MSVal) : List (Nat × MSVal) → List (Nat × MSVal)
  | [] => [p]
  | q :: rest =>
      match Nat.ble p.1 q.1 with
      | true => p :: q :: rest
      | false => q :: msInsertSlot p rest

private theorem msInsertSlot_mem {p x : Nat × MSVal} :
    ∀ {s : List (Nat × MSVal)}, x ∈ msInsertSlot p s → x = p ∨ x ∈ s
  | [], h => by simp [msInsertSlot] at h; exact Or.inl h
  | q :: rest, h => by
    dsimp only [msInsertSlot] at h; split at h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr h'
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inr List.mem_cons_self
      · exact (msInsertSlot_mem h').elim Or.inl (fun hm => Or.inr (List.mem_cons_of_mem _ hm))

private def msInsertSlots : List (Nat × MSVal) → List (Nat × MSVal) → List (Nat × MSVal)
  | [], acc => acc
  | p :: rest, acc => msInsertSlots rest (msInsertSlot p acc)

private theorem msInsertSlots_mem {x : Nat × MSVal} :
    ∀ {ns acc : List (Nat × MSVal)}, x ∈ msInsertSlots ns acc → x ∈ ns ∨ x ∈ acc
  | [], _, h => Or.inr h
  | p :: rest, acc, h => by
    dsimp only [msInsertSlots] at h
    rcases msInsertSlots_mem h with hR | hAcc
    · exact Or.inl (List.mem_cons_of_mem _ hR)
    · rcases msInsertSlot_mem hAcc with rfl | hA
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hA

private def msUpdateSlots (rel len : Nat) (newSlots s0 : List (Nat × MSVal)) : List (Nat × MSVal) :=
  let kept := match s0 with | [] => [] | _ => msDropSlots rel len s0
  match newSlots with
  | [] => kept
  | _ => msInsertSlots (newSlots.map fun p => (Nat.add p.1 rel, p.2)) kept

private theorem msUpdateSlots_mem {rel len : Nat} {newSlots s0 : List (Nat × MSVal)} {p : Nat × MSVal}
    (h : p ∈ msUpdateSlots rel len newSlots s0) :
    (p ∈ s0 ∧ (p.1 + 8 ≤ rel ∨ rel + len ≤ p.1)) ∨ ∃ q ∈ newSlots, p = (q.1 + rel, q.2) := by
  have hKept : p ∈ (match s0 with | [] => [] | _ => msDropSlots rel len s0) →
      p ∈ s0 ∧ (p.1 + 8 ≤ rel ∨ rel + len ≤ p.1) := by
    cases s0 with | nil => intro h0; cases h0 | cons _ _ => exact msDropSlots_mem
  unfold msUpdateSlots at h
  cases newSlots with
  | nil => exact Or.inl (hKept h)
  | cons _ _ =>
    rcases msInsertSlots_mem h with hN | hK
    · simp only [List.mem_map, nat_add_eq] at hN
      rcases hN with ⟨q, hq, rfl⟩; exact Or.inr ⟨q, hq, rfl⟩
    · exact Or.inl (hKept hK)

private def msFastStore (b off len : Nat) (newSlots : List (Nat × MSVal)) : List MSRegion → Option (List MSRegion)
  | [] => none
  | .rw b1 r0 l0 s0 :: rest =>
      match Nat.beq b1 b && Nat.ble r0 off && Nat.ble (Nat.add (Nat.sub off r0) len) l0 with
      | true => some (.rw b1 r0 l0 (msUpdateSlots (Nat.sub off r0) len newSlots s0) :: rest)
      | false => match rest with
        | .uninit b2 u0 uLen :: rest2 =>
            match Nat.beq u0 off && Nat.beq b1 b && Nat.beq b2 b && Nat.beq (Nat.add r0 l0) u0 && Nat.blt len uLen with
            | true =>
                let s' := match newSlots with | [] => s0 | _ => s0 ++ newSlots.map (fun p => (Nat.add p.1 l0, p.2))
                some (.rw b r0 (Nat.add l0 len) s' :: .uninit b (Nat.add u0 len) (Nat.sub uLen len) :: rest2)
            | false => match msFastStore b off len newSlots rest with
              | some rem => some (.rw b1 r0 l0 s0 :: rem)
              | none => none
        | _ =>
            match msFastStore b off len newSlots rest with
            | some rem => some (.rw b1 r0 l0 s0 :: rem)
            | none => none
  | .uninit b1 u0 uLen :: rest =>
      let endOff := Nat.add off len
      let uEnd := Nat.add u0 uLen
      match Nat.beq b1 b && Nat.ble u0 off && Nat.ble endOff uEnd with
      | false => match msFastStore b off len newSlots rest with
        | some rem => some (.uninit b1 u0 uLen :: rem)
        | none => none
      | true =>
        match Nat.blt u0 off && Nat.blt endOff uEnd with
        | true =>
            some (.uninit b u0 (Nat.sub off u0) :: .rw b off len newSlots ::
              .uninit b endOff (Nat.sub uEnd endOff) :: rest)
        | false =>
          match Nat.beq u0 off && Nat.blt len uLen with
          | true => some (.rw b u0 len newSlots :: .uninit b (Nat.add u0 len) (Nat.sub uLen len) :: rest)
          | false =>
            match rest with
            | .rw b2 r0 l0 s0 :: rest2 =>
                match Nat.beq b2 b && Nat.beq uEnd r0 && Nat.beq endOff r0 && Nat.blt len uLen with
                | true =>
                    let s' := match s0 with | [] => newSlots | _ => newSlots ++ s0.map (fun p => (Nat.add p.1 len, p.2))
                    some (.uninit b u0 (Nat.sub uLen len) :: .rw b off (Nat.add len l0) s' :: rest2)
                | false => none
            | _ => none
  | r :: rest =>
      match msFastStore b off len newSlots rest with
      | some rem => some (r :: rem)
      | none => none

private theorem msFastStore_sound (ctx : MSCtx) (b off len : Nat) (patch : List (BitVec 8))
    (newSlots : List (Nat × MSVal)) (hPLen : patch.length = len) (hNew : MSSlotsMatch ctx.bases patch newSlots) :
    ∀ {mem mem' : List MSRegion}, msFastStore b off len newSlots mem = some mem' →
      msMemInterp ctx mem ⊢
        (|==> ptsToUninit (ctx.bases b + BitVec.ofNat 64 off) len) ∗
        (ptsTo (ctx.bases b + BitVec.ofNat 64 off) .full patch -∗ msMemInterp ctx mem')
  | [], _, h => by cases h
  | r :: rest, mem', h => by
    have hSkip : (match msFastStore b off len newSlots rest with | some rem => some (r :: rem) | none => none) = some mem' →
        msMemInterp ctx (r :: rest) ⊢
          (|==> ptsToUninit (ctx.bases b + BitVec.ofNat 64 off) len) ∗
          (ptsTo (ctx.bases b + BitVec.ofNat 64 off) .full patch -∗ msMemInterp ctx mem') := fun hRest => by
      cases hSub : msFastStore b off len newSlots rest with
      | none => rw [hSub] at hRest; cases hRest
      | some rem =>
        rw [hSub] at hRest; cases hRest
        have ih := msFastStore_sound ctx b off len patch newSlots hPLen hNew hSub
        dsimp only [msMemInterp]
        refine AtomSep.Entails.trans (sepConj_mono_right _ ih) ?_
        refine AtomSep.Entails.trans (Q := (|==> ptsToUninit (ctx.bases b + BitVec.ofNat 64 off) len) ∗
            ((ptsTo (ctx.bases b + BitVec.ofNat 64 off) .full patch -∗ msMemInterp ctx rem) ∗ msRegionInterp ctx r))
          (by sep_perm) (sepConj_mono_right _ (sepImp_intro ?_))
        exact AtomSep.Entails.trans (Q := msRegionInterp ctx r ∗
            ((ptsTo (ctx.bases b + BitVec.ofNat 64 off) .full patch -∗ msMemInterp ctx rem) ∗
             ptsTo (ctx.bases b + BitVec.ofNat 64 off) .full patch))
          (by sep_perm) (sepConj_mono_right _ (sepImp_elim (AtomSep.Entails.refl _)))
    cases r with
    | ro _ _ _ => exact hSkip h
    | uninit b1 u0 uLen =>
      dsimp only [msFastStore] at h; split at h
      · exact hSkip h
      · rename_i hIn
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, nat_add_eq] at hIn
        rcases hIn with ⟨⟨hB1, hLe1⟩, hLe2⟩; subst hB1
        split at h
        · rename_i hMid; cases h
          simp only [Bool.and_eq_true, Nat.blt_eq, nat_add_eq] at hMid
          rcases hMid with ⟨hLt1, hLt2⟩
          dsimp only [msMemInterp, msRegionInterp]; simp only [nat_add_eq, nat_sub_eq]
          refine AtomSep.Entails.trans (sepConj_mono_left _ (pure_sepConj_of_entails (ptsToUninit_length_le _ _))) ?_
          refine pure_sepConj_elim_mid fun hLen64 => ?_
          have hSp1 : ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 u0) uLen =
              (ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 u0) (off - u0) ∗
               ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 off) (u0 + uLen - off)) := by
            conv_lhs => rw [show uLen = (off - u0) + (u0 + uLen - off) by omega]
            rw [ptsToUninit_split _ _ _ (by omega), bv64_add_ofNat_add, show u0 + (off - u0) = off by omega]
          have hSp2 : ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 off) (u0 + uLen - off) =
              (ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 off) len ∗
               ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 (off + len)) (u0 + uLen - (off + len))) := by
            conv_lhs => rw [show u0 + uLen - off = len + (u0 + uLen - (off + len)) by omega]
            rw [ptsToUninit_split _ _ _ (by omega), bv64_add_ofNat_add]
          rw [hSp1, hSp2]
          refine AtomSep.Entails.trans (Q := ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 off) len ∗
              (ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 u0) (off - u0) ∗
               ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 (off + len)) (u0 + uLen - (off + len)) ∗ msMemInterp ctx rest))
            (by sep_perm) (sepConj_mono (bupd_intro _) (sepImp_intro ?_))
          refine AtomSep.Entails.trans (Q := ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 u0) (off - u0) ∗
              ptsTo (ctx.bases b1 + BitVec.ofNat 64 off) .full patch ∗
              ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 (off + len)) (u0 + uLen - (off + len)) ∗ msMemInterp ctx rest)
            (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ (msRw_intro patch hPLen hNew)))
        · split at h
          · rename_i hStart; cases h
            simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hStart
            rcases hStart with ⟨rfl, hLt⟩
            dsimp only [msMemInterp, msRegionInterp]; simp only [nat_add_eq, nat_sub_eq]
            refine AtomSep.Entails.trans (sepConj_mono_left _ (pure_sepConj_of_entails (ptsToUninit_length_le _ _))) ?_
            refine pure_sepConj_elim_mid fun hLen64 => ?_
            have hSp : ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 u0) uLen =
                (ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 u0) len ∗
                 ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 (u0 + len)) (uLen - len)) := by
              conv_lhs => rw [show uLen = len + (uLen - len) by omega]
              rw [ptsToUninit_split _ _ _ (by omega), bv64_add_ofNat_add]
            rw [hSp]
            refine AtomSep.Entails.trans (Q := ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 u0) len ∗
                (ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 (u0 + len)) (uLen - len) ∗ msMemInterp ctx rest))
              (by sep_perm) (sepConj_mono (bupd_intro _) (sepImp_intro ?_))
            refine AtomSep.Entails.trans (Q := ptsTo (ctx.bases b1 + BitVec.ofNat 64 u0) .full patch ∗
                ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 (u0 + len)) (uLen - len) ∗ msMemInterp ctx rest)
              (by sep_perm) (sepConj_mono_left _ (msRw_intro patch hPLen hNew))
          · cases rest with
            | nil => cases h
            | cons r2 rest2 =>
              cases r2 with
              | ro _ _ _ => cases h
              | uninit _ _ _ => cases h
              | rw b2 r0 l0 s0 =>
                dsimp only [] at h; split at h
                · rename_i hPre; cases h
                  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, nat_add_eq] at hPre
                  rcases hPre with ⟨⟨⟨hB2, hAdj⟩, hOffEnd⟩, hLt⟩; subst b2
                  dsimp only [msMemInterp]; simp only [nat_add_eq, nat_sub_eq]
                  refine AtomSep.Entails.trans (sepConj_mono_left _ (pure_sepConj_of_entails (ptsToUninit_length_le _ _))) ?_
                  refine pure_sepConj_elim_mid fun hLen64 => ?_
                  have hSp : ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 u0) uLen =
                      (ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 u0) (uLen - len) ∗
                       ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 off) len) := by
                    conv_lhs => rw [show uLen = (uLen - len) + len by omega]
                    rw [ptsToUninit_split _ _ _ (by omega), bv64_add_ofNat_add, show u0 + (uLen - len) = off by omega]
                  rw [show msRegionInterp ctx (.uninit b1 u0 uLen) = ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 u0) uLen from rfl, hSp]
                  refine AtomSep.Entails.trans (Q := ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 off) len ∗
                      (ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 u0) (uLen - len) ∗
                       msRegionInterp ctx (.rw b1 r0 l0 s0) ∗ msMemInterp ctx rest2))
                    (by sep_perm) (sepConj_mono (bupd_intro _) (sepImp_intro ?_))
                  have hCoal := msCoalesceTwo_sound ctx b1 off len l0 newSlots s0
                  rw [hOffEnd] at hCoal
                  have hS' : ∀ s : List (Nat × MSVal),
                      (match s with | [] => newSlots | _ => newSlots ++ s.map (fun p => (p.1 + len, p.2))) =
                      newSlots ++ s.map (fun p => (p.1 + len, p.2)) := fun s => by cases s <;> simp
                  rw [hS' s0]
                  refine AtomSep.Entails.trans (Q := ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 u0) (uLen - len) ∗
                      (ptsTo (ctx.bases b1 + BitVec.ofNat 64 off) .full patch ∗ msRegionInterp ctx (.rw b1 r0 l0 s0)) ∗
                      msMemInterp ctx rest2) (by sep_perm) ?_
                  refine AtomSep.Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (AtomSep.Entails.trans
                      (sepConj_mono_left _ (msRw_intro patch hPLen hNew)) hCoal))) ?_
                  rw [show msRegionInterp ctx (.uninit b1 u0 (uLen - len)) =
                        ptsToUninit (ctx.bases b1 + BitVec.ofNat 64 u0) (uLen - len) from rfl]
                  sep_perm
                · cases h
    | rw b' ro rLen slots =>
      dsimp only [msFastStore] at h; split at h
      · rename_i hHit; cases h
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, nat_add_eq, nat_sub_eq] at hHit
        rcases hHit with ⟨⟨rfl, hLe⟩, hBnd⟩; dsimp only [msMemInterp, msRegionInterp]; simp only [nat_sub_eq]
        refine sepExists_sepConj_elim_left fun bs => pure_sepConj_elim_mid fun ⟨hLen, hSlots⟩ => ?_
        refine AtomSep.Entails.trans (sepConj_mono_left _ (pure_sepConj_of_entails (ptsTo_length_le _ _ _))) ?_
        refine pure_sepConj_elim_mid fun hLen64 => ?_
        have hSp := ptsTo_split_slice (base := ctx.bases b' + BitVec.ofNat 64 ro) (dq := .full)
          (bs := bs) (off := off - ro) (len := len) (by omega) hLen64
        rw [bv64_add_ofNat_add, show ro + (off - ro) = off by omega] at hSp
        rw [hSp]
        have hUnLen : ((bs.drop (off - ro)).take len).length = len := by
          simp [List.length_take, List.length_drop, hLen]; omega
        have hUn : ptsTo (ctx.bases b' + BitVec.ofNat 64 off) .full ((bs.drop (off - ro)).take len) ⊢
            |==> ptsToUninit (ctx.bases b' + BitVec.ofNat 64 off) len := by
          have h0 := AtomSep.IPM.ptsTo_to_uninit (ctx.bases b' + BitVec.ofNat 64 off) ((bs.drop (off - ro)).take len)
          rw [hUnLen] at h0; exact h0
        refine AtomSep.Entails.trans (Q := ptsTo (ctx.bases b' + BitVec.ofNat 64 off) .full ((bs.drop (off - ro)).take len) ∗
            (ptsTo (ctx.bases b' + BitVec.ofNat 64 ro) .full (bs.take (off - ro)) ∗
             ptsTo (ctx.bases b' + BitVec.ofNat 64 ro + BitVec.ofNat 64 (off - ro + len)) .full (bs.drop (off - ro + len)) ∗
             msMemInterp ctx rest)) (by sep_perm) (sepConj_mono hUn (sepImp_intro ?_))
        have hMg := ptsTo_merge_slice (base := ctx.bases b' + BitVec.ofNat 64 ro) (dq := .full)
          (bs := bs) (patch := patch) (off := off - ro) (len := len) (by omega) hLen64 hPLen
        rw [bv64_add_ofNat_add, show ro + (off - ro) = off by omega] at hMg
        refine AtomSep.Entails.trans (Q := (ptsTo (ctx.bases b' + BitVec.ofNat 64 ro) .full (bs.take (off - ro)) ∗
            ptsTo (ctx.bases b' + BitVec.ofNat 64 off) .full patch ∗
            ptsTo (ctx.bases b' + BitVec.ofNat 64 ro + BitVec.ofNat 64 (off - ro + len)) .full (bs.drop (off - ro + len))) ∗
            msMemInterp ctx rest) (by sep_perm) ?_
        rw [hMg]
        exact sepConj_mono_left _ (msRw_intro (updateBytes bs (off - ro) patch)
          ((updateBytes_length (by omega)).trans hLen) fun p hp => by
            rcases msUpdateSlots_mem hp with ⟨hpIn, hDisjP⟩ | ⟨q, hq, rfl⟩
            · obtain ⟨hPLen', hTr, v, hMv, hSl⟩ := hSlots p hpIn
              refine ⟨by rw [updateBytes_length (by omega)]; exact hPLen', hTr, v, hMv, ?_⟩
              rw [updateBytes_slice_disjoint (by rw [hPLen]; omega) (by rw [hPLen]; exact hDisjP), hSl]
            · obtain ⟨hQLen, hTr, v, hMv, hSl⟩ := hNew q hq
              refine ⟨by rw [updateBytes_length (by omega)]; omega, hTr, v, hMv, ?_⟩
              have hUp := updateBytes_slice_eq (bs := bs) (off := off - ro) (patch := patch) (by omega)
              have hSlice := congrArg (fun l => (l.drop q.1).take 8) hUp
              rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega),
                show off - ro + q.1 = q.1 + (off - ro) by omega] at hSlice
              rw [hSlice, hSl])
      · cases rest with
        | nil => exact hSkip h
        | cons r2 rest2 =>
          cases r2 with
          | ro _ _ _ => exact hSkip h
          | rw _ _ _ _ => exact hSkip h
          | uninit b2 u0 uLen =>
            dsimp only [] at h; split at h
            · rename_i hExt; cases h
              simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, nat_add_eq] at hExt
              rcases hExt with ⟨⟨⟨⟨hOff, hB1⟩, hB2⟩, hAdj⟩, hLt⟩
              subst b' b2 u0 off
              dsimp only [msMemInterp]; simp only [nat_add_eq, nat_sub_eq]
              refine AtomSep.Entails.trans (sepConj_mono_right _
                (sepConj_mono_left _ (pure_sepConj_of_entails (ptsToUninit_length_le _ _)))) ?_
              refine AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_comm _ _)) ?_
              refine AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_assoc _ _ _)) ?_
              refine pure_sepConj_elim_mid fun hLen64 => ?_
              have hSp : ptsToUninit (ctx.bases b + BitVec.ofNat 64 (ro + rLen)) uLen =
                  (ptsToUninit (ctx.bases b + BitVec.ofNat 64 (ro + rLen)) len ∗
                   ptsToUninit (ctx.bases b + BitVec.ofNat 64 (ro + rLen + len)) (uLen - len)) := by
                conv_lhs => rw [show uLen = len + (uLen - len) by omega]
                rw [ptsToUninit_split _ _ _ (by omega), bv64_add_ofNat_add]
              rw [show msRegionInterp ctx (.uninit b (ro + rLen) uLen) =
                    ptsToUninit (ctx.bases b + BitVec.ofNat 64 (ro + rLen)) uLen from rfl, hSp]
              refine AtomSep.Entails.trans (Q := ptsToUninit (ctx.bases b + BitVec.ofNat 64 (ro + rLen)) len ∗
                  (msRegionInterp ctx (.rw b ro rLen slots) ∗
                   ptsToUninit (ctx.bases b + BitVec.ofNat 64 (ro + rLen + len)) (uLen - len) ∗
                   msMemInterp ctx rest2)) (by sep_perm) (sepConj_mono (bupd_intro _) (sepImp_intro ?_))
              have hCoal := msCoalesceTwo_sound ctx b ro rLen len slots newSlots
              have hS' : ∀ ns : List (Nat × MSVal),
                  (match ns with | [] => slots | _ => slots ++ ns.map (fun p => (p.1 + rLen, p.2))) =
                  slots ++ ns.map (fun p => (p.1 + rLen, p.2)) := fun ns => by cases ns <;> simp
              rw [hS' newSlots]
              refine AtomSep.Entails.trans (Q := (msRegionInterp ctx (.rw b ro rLen slots) ∗
                  ptsTo (ctx.bases b + BitVec.ofNat 64 (ro + rLen)) .full patch) ∗
                  (ptsToUninit (ctx.bases b + BitVec.ofNat 64 (ro + rLen + len)) (uLen - len) ∗ msMemInterp ctx rest2))
                (by sep_perm) ?_
              refine AtomSep.Entails.trans (sepConj_mono_left _ (AtomSep.Entails.trans
                  (sepConj_mono_right _ (msRw_intro patch hPLen hNew)) hCoal)) ?_
              rw [show msRegionInterp ctx (.uninit b (ro + rLen + len) (uLen - len)) =
                    ptsToUninit (ctx.bases b + BitVec.ofNat 64 (ro + rLen + len)) (uLen - len) from rfl]
              sep_perm
            · exact hSkip h

private def msStepKeccakCall (outLen maxLen : Nat) (bDesc : Nat) (oDesc : BitVec 64)
    (bOut1 : Nat) (oOut1 : BitVec 64) (bOut2 : Nat) (oOut2 : BitVec 64) (mem : List MSRegion) :
    Option (List MSVal × List MSRegion) := do
  let rem1 ← msCarveUninit bOut1 oOut1.toNat outLen mem
  let rem2 ← msCarveUninit bOut2 oOut2.toNat outLen rem1
  let (dSlots, rem3) ← msPopRwExact bDesc oDesc.toNat 32 (msSplitAt bDesc (Nat.add oDesc.toNat 32) (msSplitAt bDesc oDesc.toNat rem2))
  match lookupNat dSlots 0, lookupNat dSlots 8, lookupNat dSlots 16, lookupNat dSlots 24 with
  | some (.ptr bSrc oSrc), some (.val (.int .w64 lenSrc)),
    some (.ptr bSrc2 oSrc2), some (.val (.int .w64 lenSrc2)) =>
      match Nat.beq bSrc bSrc2 && Nat.beq oSrc.toNat oSrc2.toNat && Nat.beq lenSrc.toNat lenSrc2.toNat &&
          Nat.blt lenSrc.toNat maxLen && msCheckReadable bSrc oSrc.toNat lenSrc.toNat rem3 with
      | true =>
        let mBack := msAddRw bDesc oDesc.toNat 32 dSlots rem3
        some ([.any], msAddRw bOut2 oOut2.toNat outLen [] (msAddRw bOut1 oOut1.toNat outLen [] mBack))
      | false => none
  | _, _, _, _ => none

private def msStepCall (sym cc : Nat) (args : List MSVal) (mem : List MSRegion) :
    Option (List MSVal × List MSRegion) :=
  match Nat.beq cc 1 with
  | false => none
  | true => match sym, args with
    | 2, [.ptr bd od, _, .val (.int .w64 n)] =>
        (msCarveUninit bd od.toNat n.toNat mem).map fun rem => ([.ptr bd od], msAddRw bd od.toNat n.toNat [] rem)
    | 4, [.ptr bd od, .ptr bs os, .val (.int .w64 n)] =>
        match msCarveUninit bd od.toNat n.toNat mem with
        | some rem => match msCheckReadable bs os.toNat n.toNat rem with
          | true => some ([.ptr bd od], msAddRw bd od.toNat n.toNat [] rem)
          | false => none
        | none => none
    | 0, [.ptr bDesc oDesc, .ptr bOut1 oOut1, .ptr bOut2 oOut2] =>
        msStepKeccakCall 32 (2 ^ 32) bDesc oDesc bOut1 oOut1 bOut2 oOut2 mem
    | 1, [.ptr bDesc oDesc, .ptr bOut1 oOut1, .ptr bOut2 oOut2] =>
        msStepKeccakCall 64 72 bDesc oDesc bOut1 oOut1 bOut2 oOut2 mem
    | _, _ => none

private theorem list_getD_matches {bases : Nat → BitVec 64} :
    ∀ {senv : List MSVal} {env : List Val} (i : VarId),
      List.Forall₂ (MSVal.Matches bases) senv env → (senv.getD i .any).Matches bases (envGet env i)
  | [], [], _, .nil => trivial
  | _ :: _, _ :: _, 0, .cons hm _ => hm
  | _ :: _, _ :: _, i + 1, .cons _ hr => list_getD_matches i hr

private theorem chunkEnv_getD_matches {bases : Nat → BitVec 64} {fe : ChunkEnv MSVal} {env : List Val}
    (i : VarId) (hEnv : List.Forall₂ (MSVal.Matches bases) fe.toList env) :
    (fe.getD i .any).Matches bases (envGet env i) := by
  rw [ChunkEnv.equiv_getD (rfl : fe.Equiv fe.toList)]
  exact list_getD_matches i hEnv

private theorem chunkEnv_getDList_matches {bases : Nat → BitVec 64} {fe : ChunkEnv MSVal} {env : List Val}
    (hEnv : List.Forall₂ (MSVal.Matches bases) fe.toList env) (vs : List VarId) :
    List.Forall₂ (MSVal.Matches bases) (vs.map fun i => fe.getD i .any) (envGetList env vs) := by
  induction vs with
  | nil => exact .nil
  | cons i _ ih => exact .cons (chunkEnv_getD_matches i hEnv) ih

private def msStoreSlots (w : MemW) (sv : MSVal) : List (Nat × MSVal) :=
  match w with
  | .w64 => match sv.isTrackable with | true => [(0, sv)] | false => []
  | .w128 =>
      match sv with
      | .val (.v128 v) => [(0, .val (.int .w64 (v.truncate 64))), (8, .val (.int .w64 ((v >>> 64).truncate 64)))]
      | _ => []
  | _ => []

private def strictChunkEnv {α β : Type} (fe : ChunkEnv α) (k : ChunkEnv α → β) : β :=
  match fe with
  | .c0 r => k (.c0 r) | .c1 a0 r => k (.c1 a0 r)
  | .c2 a0 a1 r => k (.c2 a0 a1 r) | .c3 a0 a1 a2 r => k (.c3 a0 a1 a2 r)
  | .c4 a0 a1 a2 a3 r => k (.c4 a0 a1 a2 a3 r) | .c5 a0 a1 a2 a3 a4 r => k (.c5 a0 a1 a2 a3 a4 r)
  | .c6 a0 a1 a2 a3 a4 a5 r => k (.c6 a0 a1 a2 a3 a4 a5 r)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => k (.c7 a0 a1 a2 a3 a4 a5 a6 r)

private theorem strictChunkEnv_eq {α β : Type} (fe : ChunkEnv α) (k : ChunkEnv α → β) :
    strictChunkEnv fe k = k fe := by
  cases fe <;> rfl

private theorem encForceTrie_eq {α β : Type} (t : NatTrie α) (k : NatTrie α → β) :
    MlKemV5RejKeccak.forceTrie t k = k t := by
  cases t <;> rfl

private theorem enc_land7_eq_mod8 (n : Nat) : Nat.land n 7 = n % 8 :=
  Nat.and_two_pow_sub_one_eq_mod n 3

private def msStepOpsFast (rawTrie : NatTrie Unit) :
    List Op → ChunkEnv MSVal → List MSRegion → Option (ChunkEnv MSVal × List MSRegion)
  | [], fe, mem => some (fe, mem)
  | .pure pOp argVars :: rest, fe, mem =>
      strictChunkEnv (fe.push (evalMSPure pOp (fe.getList .any argVars))) fun fe' =>
        msStepOpsFast rawTrie rest fe' mem
  | .undef _ :: rest, fe, mem =>
      strictChunkEnv (fe.push .any) fun fe' =>
        msStepOpsFast rawTrie rest fe' mem
  | .load w addrVar :: rest, fe, mem =>
      match fe.getD addrVar .any with
      | .ptr b off =>
          match msLookupLoad b off.toNat w mem with
          | none => none
          | some sv =>
              strictChunkEnv (fe.push sv) fun fe' =>
                msStepOpsFast rawTrie rest fe' mem
      | _ => none
  | .store w addrVar valVar :: rest, fe, mem =>
      match fe.getD addrVar .any with
      | .ptr b off =>
          let slots := msStoreSlots w (fe.getD valVar .any)
          match msFastStore b off.toNat w.bytes slots mem with
          | some mem' => msStepOpsFast rawTrie rest fe mem'
          | none =>
              match msCarveUninit b off.toNat w.bytes mem with
              | none => none
              | some rem => msStepOpsFast rawTrie rest fe (msAddRw b off.toNat w.bytes slots rem)
      | _ => none
  | .isaRaw id _ :: rest, fe, mem =>
      match rawTrie.get? id with
      | some () =>
          strictChunkEnv (fe.push .any) fun fe' =>
            msStepOpsFast rawTrie rest fe' mem
      | none =>
          match msRawRetCount id with
          | none => none
          | some 1 =>
              strictChunkEnv (fe.push .any) fun fe' =>
                msStepOpsFast rawTrie rest fe' mem
          | some n => msStepOpsFast rawTrie rest (fe.pushList (List.replicate n .any)) mem
  | .call sym cc argVars :: rest, fe, mem =>
      match msStepCall sym cc (fe.getList .any argVars) mem with
      | none => none
      | some (rets, mem') => msStepOpsFast rawTrie rest (fe.pushList rets) mem'
  | _ :: _, _, _ => none

private def msRunFast (blkTree : IdxTree V4Block) (rawTrie : NatTrie Unit) (stopBlk : BlockId) :
    Nat → BlockId → List MSVal → List MSRegion → Option (List MSVal × List MSRegion)
  | 0, _, _, _ => none
  | fuel + 1, bid, sargs, mem =>
      match Nat.beq bid stopBlk with
      | true => some (sargs, mem)
      | false => match blkTree.get? bid with
        | none => none
        | some blk =>
            match msStepOpsFast rawTrie blk.ops (ChunkEnv.ofArgs sargs) mem with
            | none => none
            | some (fe', mem') =>
                match blk.term with
                | .br tgt argVars => msRunFast blkTree rawTrie stopBlk fuel tgt (fe'.getList .any argVars) mem'
                | .condBr cond tBlk tArgs fBlk fArgs =>
                    match fe'.getD cond .any with
                    | .val (.bool true) => msRunFast blkTree rawTrie stopBlk fuel tBlk (fe'.getList .any tArgs) mem'
                    | .val (.bool false) => msRunFast blkTree rawTrie stopBlk fuel fBlk (fe'.getList .any fArgs) mem'
                    | _ => none
                | _ => none

private theorem sepConj_pure_false_right {P Q : SepProp} : (P ∗ ⌜False⌝) ⊢ Q :=
  AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left False.elim)

private theorem wpOps_call_abiRet1 {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {sym : SymId} {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {abi : AbiSpec} {F P : SepProp} {v0 v1 v2 : Val}
    (hArgs : envGetList env argVars = [v0, v1, v2])
    (hHas : (kyberEncDivEnvCtx pl).calls sym 1
      (ofAbiSpecRet1 1 (aapcs64CallConv 3 1 0 0 false) (bupdPreAbi abi)))
    (hPre : P ⊢ (|==> abi.pre (writeCallConvLocs {} (aapcs64CallConv 3 1 0 0 false).argLocs [v0, v1, v2])) ∗ F)
    (hPost : ∀ x : BitVec 64,
      (F ∗ abi.post (writeCallConvLocs {} (aapcs64CallConv 3 1 0 0 false).argLocs [v0, v1, v2])
        (writeCallConvLocs {} (aapcs64CallConv 3 1 0 0 false).retLocs [.int .w64 x])) ⊢
      wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab
        (fun _ _ => False) rest (.int .w64 x :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab
      (fun _ _ => False) (.call sym 1 argVars :: rest) env k := by
  let spec := ofAbiSpecRet1 1 (aapcs64CallConv 3 1 0 0 false) (bupdPreAbi abi)
  refine AtomSep.Entails.trans (Q := spec.pre (envGetList env argVars) ∗ F)
    (by dsimp only [spec, ofAbiSpecRet1, bupdPreAbi]; rw [hArgs]; exact hPre)
    (wpOps_cons_call_erased hHas fun retVals => ?_)
  dsimp only [spec, ofAbiSpecRet1, bupdPreAbi]; rw [hArgs]
  cases retVals with
  | nil => exact sepConj_pure_false_right
  | cons rv restR => cases restR with
    | cons _ _ => exact sepConj_pure_false_right
    | nil => cases rv with
      | int w x => cases w with
        | w64 => exact hPost x
        | w8 | w16 | w32 => exact sepConj_pure_false_right
      | v128 _ | bool _ => exact sepConj_pure_false_right

private theorem msStepKeccakCall_sound (pl : LinkPlacement) (ctx : MSCtx) (ab : AllocaId → BitVec 64)
    (sym : SymId) (outLen maxLen : Nat) (mkSpec : Dfrac → Dfrac → BitVec 64 → List (BitVec 8) → AbiSpec)
    (hashFn : List (BitVec 8) → List (BitVec 8))
    (hHashLen : ∀ msg, (hashFn msg).length = outLen)
    (hSpecCall : ∀ dqDesc dq p msg, (kyberEncDivEnvCtx pl).calls sym 1
      (ofAbiSpecRet1 1 (aapcs64CallConv 3 1 0 0 false) (bupdPreAbi (mkSpec dqDesc dq p msg))))
    (hSpecPre : ∀ dqDesc dq p msg r, (mkSpec dqDesc dq p msg).pre r =
      (⌜msg.length < maxLen ∧ p.toNat + msg.length ≤ 2 ^ 64⌝ ∗
       ptsTo r.x0 dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
       ptsTo p dq msg ∗ ptsToUninit r.x1 outLen ∗ ptsToUninit r.x2 outLen))
    (hSpecPost : ∀ dqDesc dq p msg r r', (mkSpec dqDesc dq p msg).post r r' =
      (ptsTo r.x0 dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
       ptsTo p dq msg ∗ ptsTo r.x1 .full (hashFn msg) ∗ ptsTo r.x2 .full (hashFn msg)))
    {argVars : List VarId} {rest : List Op} {env : List Val} {mem mem' : List MSRegion} {rets : List MSVal}
    {bDesc bOut1 bOut2 : Nat} {oDesc oOut1 oOut2 : BitVec 64} {k : List Val → SepProp}
    (hArgs : envGetList env argVars =
      [.int .w64 (ctx.bases bDesc + oDesc), .int .w64 (ctx.bases bOut1 + oOut1), .int .w64 (ctx.bases bOut2 + oOut2)])
    (hStep : msStepKeccakCall outLen maxLen bDesc oDesc bOut1 oOut1 bOut2 oOut2 mem = some (rets, mem'))
    (hCont : ∀ retVals : List Val, List.Forall₂ (MSVal.Matches ctx.bases) rets retVals →
      msMemInterp ctx mem' ⊢ wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab
        (fun _ _ => False) rest (retVals.reverse ++ env) k) :
    msMemInterp ctx mem ⊢ wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab
      (fun _ _ => False) (.call sym 1 argVars :: rest) env k := by
  simp only [msStepKeccakCall, bind, Option.bind_eq_some_iff] at hStep
  rcases hStep with ⟨rem1, hC1, rem2, hC2, ⟨dSlots, rem3⟩, hPop, hStep⟩
  cases hL0 : lookupNat dSlots 0 with | none => simp [hL0] at hStep | some sv0 =>
  cases hL8 : lookupNat dSlots 8 with | none => simp [hL0, hL8] at hStep | some sv8 =>
  cases hL16 : lookupNat dSlots 16 with | none => simp [hL0, hL8, hL16] at hStep | some sv16 =>
  cases hL24 : lookupNat dSlots 24 with | none => simp [hL0, hL8, hL16, hL24] at hStep | some sv24 =>
  rw [hL0, hL8, hL16, hL24] at hStep
  cases sv0 with
  | ptr bSrc oSrc =>
    cases sv8 with
    | val v8 =>
      cases v8 with
      | int wd8 lenSrc =>
        cases wd8 with
        | w64 =>
          cases sv16 with
          | ptr bSrc2 oSrc2 =>
            cases sv24 with
            | val v24 =>
              cases v24 with
              | int wd24 lenSrc2 =>
                cases wd24 with
                | w64 =>
                  dsimp only [] at hStep; split at hStep
                  · rename_i hCond; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, bv_toNat_eq_iff] at hCond
                    rcases hCond with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hLenMax⟩, hRd⟩; cases hStep
                    have hP1 := msCarveUninit_sound ctx bOut1 oOut1.toNat outLen hC1
                    have hP2 := msCarveUninit_sound ctx bOut2 oOut2.toNat outLen hC2
                    have hSp := AtomSep.Entails.trans (msSplitAt_sound ctx bDesc oDesc.toNat rem2) (msSplitAt_sound ctx bDesc (Nat.add oDesc.toNat 32) _)
                    obtain ⟨hPopL, _⟩ := msPopRwExact_sound ctx bDesc oDesc.toNat 32 hPop
                    have hRdS := msCheckReadable_sound ctx bSrc oSrc.toNat lenSrc.toNat hRd
                    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hP1 hP2 hRdS
                    refine AtomSep.Entails.trans hP1 (AtomSep.Entails.trans (sepConj_mono_right _ hP2)
                      (AtomSep.Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.Entails.trans hSp hPopL)))
                        (AtomSep.Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hRdS))) ?_)))
                    dsimp only [msRegionInterp]; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
                    refine AtomSep.Entails.trans (Q := (∃ₛ descBs, ⌜descBs.length = 32 ∧ MSSlotsMatch ctx.bases descBs dSlots⌝ ∗
                        ptsTo (ctx.bases bDesc + oDesc) .full descBs) ∗
                        ((|==> ptsToUninit (ctx.bases bOut1 + oOut1) outLen) ∗ (|==> ptsToUninit (ctx.bases bOut2 + oOut2) outLen) ∗
                         (∃ₛ dq, ∃ₛ msg, ⌜msg.length = lenSrc.toNat⌝ ∗ ptsTo (ctx.bases bSrc + oSrc) dq msg ∗
                           (ptsTo (ctx.bases bSrc + oSrc) dq msg -∗ msMemInterp ctx rem3)))) (by sep_perm) ?_
                    refine sepExists_sepConj_elim_left fun descBs => AtomSep.Entails.trans (Q :=
                        ⌜descBs.length = 32 ∧ MSSlotsMatch ctx.bases descBs dSlots⌝ ∗
                        ((∃ₛ dq, ∃ₛ msg, ⌜msg.length = lenSrc.toNat⌝ ∗ ptsTo (ctx.bases bSrc + oSrc) dq msg ∗
                          (ptsTo (ctx.bases bSrc + oSrc) dq msg -∗ msMemInterp ctx rem3)) ∗
                         (ptsTo (ctx.bases bDesc + oDesc) .full descBs ∗
                          (|==> ptsToUninit (ctx.bases bOut1 + oOut1) outLen) ∗ (|==> ptsToUninit (ctx.bases bOut2 + oOut2) outLen))))
                      (by sep_perm) (pure_sepConj_elim_left fun ⟨hDescLen, hDescSlots⟩ =>
                        sepExists_sepConj_elim_left fun dq => sepExists_sepConj_elim_left fun msg => ?_)
                    refine AtomSep.Entails.trans (Q := ⌜msg.length = lenSrc.toNat⌝ ∗
                        (((ptsTo (ctx.bases bDesc + oDesc) .full descBs ∗ ptsTo (ctx.bases bSrc + oSrc) dq msg) ∗
                          ((|==> ptsToUninit (ctx.bases bOut1 + oOut1) outLen) ∗ (|==> ptsToUninit (ctx.bases bOut2 + oOut2) outLen))) ∗
                         (ptsTo (ctx.bases bSrc + oSrc) dq msg -∗ msMemInterp ctx rem3))) (by sep_perm)
                      (pure_sepConj_elim_left fun hMsgLen => ?_)
                    have hDescEq : descBs = keccakSlicePairBytes (ctx.bases bSrc + oSrc) msg.length (ctx.bases bSrc + oSrc) msg.length := by
                      rw [hMsgLen]
                      simpa [BitVec.ofNat_toNat, BitVec.setWidth_eq] using keccakSlicePairBytes_of_4slots (bases := ctx.bases)
                        (bSrc := bSrc) (oSrc := oSrc.toNat) (lenSrc := lenSrc.toNat) hDescLen hDescSlots
                        (by simpa [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hL0)
                        (by simpa [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hL8)
                        (by simpa [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hL16)
                        (by simpa [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hL24)
                    refine wpOps_call_abiRet1 (F := ptsTo (ctx.bases bSrc + oSrc) dq msg -∗ msMemInterp ctx rem3)
                      hArgs (hSpecCall .full dq (ctx.bases bSrc + oSrc) msg) ?_ fun x => ?_
                    · rw [hSpecPre, ← hDescEq]; refine sepConj_mono_left _ ?_
                      refine AtomSep.Entails.trans (sepConj_mono_right _ (bupd_sepConj_pair _ _))
                        (AtomSep.Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono ?_))
                      refine AtomSep.Entails.trans (Q := ptsTo (ctx.bases bSrc + oSrc) dq msg ∗
                          (ptsTo (ctx.bases bDesc + oDesc) .full descBs ∗
                           ptsToUninit (ctx.bases bOut1 + oOut1) outLen ∗ ptsToUninit (ctx.bases bOut2 + oOut2) outLen)) (by sep_perm) ?_
                      refine AtomSep.Entails.trans (sepConj_mono_left _ (ProofLib.Arm64.V4.Bridges.shallow_ptsTo_noWrap _ _ _))
                        (pure_sepConj_elim_mid fun hNoWrap => pure_sepConj_intro_left ⟨by omega, hNoWrap⟩ (by sep_perm))
                    · rw [hSpecPost, ← hDescEq]
                      refine AtomSep.Entails.trans ?_ (hCont [.int .w64 x] (.cons trivial .nil))
                      refine AtomSep.Entails.trans ?_ (msAddRw_sound ctx bOut2 oOut2.toNat outLen [] _)
                      refine AtomSep.Entails.trans ?_ (sepConj_mono_right _ (msAddRw_sound ctx bOut1 oOut1.toNat outLen [] _))
                      refine AtomSep.Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (msAddRw_sound ctx bDesc oDesc.toNat 32 dSlots rem3)))
                      refine AtomSep.Entails.trans (Q := ptsTo (ctx.bases bOut2 + oOut2) .full (hashFn msg) ∗
                          ptsTo (ctx.bases bOut1 + oOut1) .full (hashFn msg) ∗
                          ptsTo (ctx.bases bDesc + oDesc) .full descBs ∗
                          ((ptsTo (ctx.bases bSrc + oSrc) dq msg -∗ msMemInterp ctx rem3) ∗ ptsTo (ctx.bases bSrc + oSrc) dq msg))
                        (by sep_perm) (sepConj_mono ?_ (sepConj_mono ?_ (sepConj_mono ?_ (sepImp_elim (AtomSep.Entails.refl _)))))
                      · simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using msRw_intro (ctx := ctx) (b := bOut2) (off := oOut2.toNat) (len := outLen) (slots := []) (hashFn msg) (hHashLen msg) (fun _ h => by cases h)
                      · simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using msRw_intro (ctx := ctx) (b := bOut1) (off := oOut1.toNat) (len := outLen) (slots := []) (hashFn msg) (hHashLen msg) (fun _ h => by cases h)
                      · simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using msRw_intro (ctx := ctx) (b := bDesc) (off := oDesc.toNat) (len := 32) (slots := dSlots) descBs hDescLen hDescSlots
                  · cases hStep
                | _ => cases hStep
              | _ => cases hStep
            | _ => cases hStep
          | _ => cases hStep
        | _ => cases hStep
      | _ => cases hStep
    | _ => cases hStep
  | _ => cases hStep

private theorem msStepCall_sound (pl : LinkPlacement) (ctx : MSCtx) (ab : AllocaId → BitVec 64)
    (sym cc : Nat) (argVars : List VarId) (rest : List Op)
    {fe : ChunkEnv MSVal} {env : List Val} {mem mem' : List MSRegion} {rets : List MSVal} {k : List Val → SepProp}
    (hEnv : List.Forall₂ (MSVal.Matches ctx.bases) fe.toList env)
    (hStep : msStepCall sym cc (argVars.map fun i => fe.getD i .any) mem = some (rets, mem'))
    (hCont : ∀ retVals : List Val, List.Forall₂ (MSVal.Matches ctx.bases) rets retVals →
      msMemInterp ctx mem' ⊢ wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab
        (fun _ _ => False) rest (retVals.reverse ++ env) k) :
    msMemInterp ctx mem ⊢ wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab
      (fun _ _ => False) (.call sym cc argVars :: rest) env k := by
  have hArgs := chunkEnv_getDList_matches hEnv argVars
  dsimp only [msStepCall] at hStep
  split at hStep
  · cases hStep
  rename_i hCcEq
  have hCc : cc = 1 := Nat.beq_eq.mp hCcEq
  subst hCc
  split at hStep
  · rename_i _ bd od _ n hEqArgs; rw [hEqArgs] at hArgs
    simp only [Option.map_eq_some_iff] at hStep; rcases hStep with ⟨rem, hC, hEq⟩; cases hEq
    generalize hArgList : envGetList env argVars = argVals at hArgs
    match argVals, hArgs, hArgList with
    | [_, v1, _], .cons hm0 (.cons _ (.cons hm2 .nil)), hArgList =>
    dsimp only [MSVal.Matches] at hm0 hm2; subst hm0; subst hm2
    have hPre0 := msCarveUninit_sound ctx bd od.toNat n.toNat hC
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hPre0
    have hW3 : ∀ a0 a1 a2 : Val,
        let r := writeCallConvLocs {} (aapcs64CallConv 3 1 0 0 false).argLocs [a0, a1, a2]
        r.x0 = a0.as64 ∧ r.x1 = a1.as64 ∧ r.x2 = a2.as64 := fun _ _ _ => ⟨rfl, rfl, rfl⟩
    have hWR : ∀ x : BitVec 64,
        (writeCallConvLocs {} (aapcs64CallConv 3 1 0 0 false).retLocs [.int .w64 x]).x0 = x := fun _ => rfl
    obtain ⟨hx0, hx1, hx2⟩ := hW3 (.int .w64 (ctx.bases bd + od)) v1 (.int .w64 n)
    refine wpOps_call_abiRet1 hArgList (Or.inl rfl)
      (AtomSep.Entails.trans hPre0 (sepConj_mono_left _ (bupd_mono (by
        dsimp only [memsetUninitSpec]; rw [hx0, hx2]; dsimp only [Val.as64]
        exact ProofLib.Arm64.V4.Bridges.shallow_ptsToUninit_noWrap _ _))))
      fun x => ?_
    dsimp only [memsetUninitSpec]
    rw [hx0, hx1, hx2, hWR]; dsimp only [Val.as64]
    refine AtomSep.Entails.trans (Q := ⌜x = ctx.bases bd + od⌝ ∗
        (ptsTo (ctx.bases bd + od) .full (List.replicate n.toNat (v1.as64.truncate 8)) ∗ msMemInterp ctx rem))
      (by sep_perm) (pure_sepConj_elim_left fun hRetEq => AtomSep.Entails.trans ?_
        (hCont [.int .w64 x] (.cons (by dsimp only [MSVal.Matches]; rw [hRetEq]) .nil)))
    refine AtomSep.Entails.trans (sepConj_mono_left _ ?_) (msAddRw_sound ctx bd od.toNat n.toNat [] rem)
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using
      msRw_intro (ctx := ctx) (b := bd) (off := od.toNat) (len := n.toNat) (slots := []) _ (by simp) (fun _ h => by simp at h)
  · rename_i _ bd od bs os n hEqArgs; rw [hEqArgs] at hArgs
    cases hC : msCarveUninit bd od.toNat n.toNat mem with
    | none => rw [hC] at hStep; cases hStep
    | some rem =>
      rw [hC] at hStep; dsimp only [] at hStep; split at hStep
      · rename_i hRd; cases hStep
        generalize hArgList : envGetList env argVars = argVals at hArgs
        rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | ⟨hm2, hN⟩⟩⟩; cases hN
        dsimp only [MSVal.Matches] at hm0 hm1 hm2; subst hm0; subst hm1; subst hm2
        have hPre0 := msCarveUninit_sound ctx bd od.toNat n.toNat hC
        have hRdS := msCheckReadable_sound ctx bs os.toNat n.toNat hRd
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hPre0 hRdS
        refine AtomSep.Entails.trans hPre0 (AtomSep.Entails.trans (sepConj_mono_right _ hRdS)
          (AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_comm _ _)) (sepExists_sepConj_elim_left fun dq =>
            sepExists_sepConj_elim_left fun srcBs => ?_)))
        refine AtomSep.Entails.trans (Q := ⌜srcBs.length = n.toNat⌝ ∗
            (ptsTo (ctx.bases bs + os) dq srcBs ∗ (ptsTo (ctx.bases bs + os) dq srcBs -∗ msMemInterp ctx rem) ∗
             |==> ptsToUninit (ctx.bases bd + od) n.toNat)) (by sep_perm) (pure_sepConj_elim_left fun hSrcLen => ?_)
        have hW3 : ∀ v0 v1 v2 : Val,
            let r := writeCallConvLocs {} (aapcs64CallConv 3 1 0 0 false).argLocs [v0, v1, v2]
            r.x0 = v0.as64 ∧ r.x1 = v1.as64 ∧ r.x2 = v2.as64 := fun _ _ _ => ⟨rfl, rfl, rfl⟩
        have hWR : ∀ x : BitVec 64,
            (writeCallConvLocs {} (aapcs64CallConv 3 1 0 0 false).retLocs [.int .w64 x]).x0 = x := fun _ => rfl
        rcases hW3 (.int .w64 (ctx.bases bd + od)) (.int .w64 (ctx.bases bs + os)) (.int .w64 n) with ⟨hx0, hx1, hx2⟩
        refine wpOps_call_abiRet1 (F := ptsTo (ctx.bases bs + os) dq srcBs -∗ msMemInterp ctx rem) hArgList (Or.inl ⟨dq, srcBs, rfl⟩) ?_ fun x => ?_
        · dsimp only [memcpyUninitSpec]; rw [hx0, hx1, hx2]
          refine AtomSep.Entails.trans (Q := ((|==> ptsToUninit (ctx.bases bd + od) n.toNat) ∗ ptsTo (ctx.bases bs + os) dq srcBs) ∗ _)
            (by sep_perm) (sepConj_mono_left _ (AtomSep.Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
          refine AtomSep.Entails.trans (sepConj_mono (ProofLib.Arm64.V4.Bridges.shallow_ptsToUninit_noWrap _ _)
              (ProofLib.Arm64.V4.Bridges.shallow_ptsTo_noWrap _ _ _))
            (pure_sepConj_elim_mid fun hW1 => AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_comm _ _))
              (pure_sepConj_elim_mid fun hW2 => pure_sepConj_intro_left ⟨hSrcLen, hW1, by rw [← hSrcLen]; exact hW2⟩
                (AtomSep.Entails.of_eq (sepConj_comm _ _))))
        · dsimp only [memcpyUninitSpec]; rw [hx0, hx1, hWR]
          refine AtomSep.Entails.trans (Q := ⌜x = ctx.bases bd + od⌝ ∗ (ptsTo (ctx.bases bd + od) .full srcBs ∗
              ((ptsTo (ctx.bases bs + os) dq srcBs -∗ msMemInterp ctx rem) ∗ ptsTo (ctx.bases bs + os) dq srcBs)))
            (by sep_perm) (pure_sepConj_elim_left fun hRetEq => AtomSep.Entails.trans ?_
              (hCont [.int .w64 x] (.cons (by dsimp only [MSVal.Matches]; rw [hRetEq]) .nil)))
          refine AtomSep.Entails.trans (sepConj_mono ?_ (sepImp_elim (AtomSep.Entails.refl _))) (msAddRw_sound ctx bd od.toNat n.toNat [] rem)
          simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using
            msRw_intro (ctx := ctx) (b := bd) (off := od.toNat) (len := n.toNat) (slots := []) srcBs hSrcLen (fun _ h => by simp at h)
      · cases hStep
  · rename_i _ bDesc oDesc bOut1 oOut1 bOut2 oOut2 hEqArgs; rw [hEqArgs] at hArgs
    generalize hArgList : envGetList env argVars = argVals at hArgs
    rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | ⟨hm2, hN⟩⟩⟩; cases hN
    dsimp only [MSVal.Matches] at hm0 hm1 hm2; subst hm0; subst hm1; subst hm2
    exact msStepKeccakCall_sound pl ctx ab 0 32 (2 ^ 32) keccak2_136_06SingleSpec sha3_256List
      (fun _ => by simp [sha3_256List, keccakSponge]) (fun dqDesc dq p msg => ⟨dqDesc, dq, p, msg, rfl⟩)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) hArgList hStep hCont
  · rename_i _ bDesc oDesc bOut1 oOut1 bOut2 oOut2 hEqArgs; rw [hEqArgs] at hArgs
    generalize hArgList : envGetList env argVars = argVals at hArgs
    rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | ⟨hm2, hN⟩⟩⟩; cases hN
    dsimp only [MSVal.Matches] at hm0 hm1 hm2; subst hm0; subst hm1; subst hm2
    exact msStepKeccakCall_sound pl ctx ab 1 64 72 keccak2_72_06SingleSpec sha3_512List
      (fun _ => by simp [sha3_512List, keccakSponge]) (fun dqDesc dq p msg => ⟨dqDesc, dq, p, msg, rfl⟩)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) hArgList hStep hCont
  · cases hStep

private theorem forall2_replicate_any {bases : Nat → BitVec 64} :
    ∀ {n : Nat} {vs : List Val}, vs.length = n → List.Forall₂ (MSVal.Matches bases) (List.replicate n .any) vs
  | 0, [], _ => .nil
  | _ + 1, _ :: _, h => .cons trivial (forall2_replicate_any (by simpa using h))

private theorem forall2_append {α β : Type} {R : α → β → Prop} :
    ∀ {l1 l2 : List α} {r1 r2 : List β}, List.Forall₂ R l1 r1 → List.Forall₂ R l2 r2 → List.Forall₂ R (l1 ++ l2) (r1 ++ r2)
  | [], _, [], _, .nil, h2 => h2
  | _ :: _, _, _ :: _, _, .cons h1 h1s, h2 => .cons h1 (forall2_append h1s h2)

private theorem forall2_reverse {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {r : List β}, List.Forall₂ R l r → List.Forall₂ R l.reverse r.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => by simpa only [List.reverse_cons] using forall2_append (forall2_reverse hs) (.cons h .nil)

private theorem msStepOpsFast_sound (pl : LinkPlacement) (ctx : MSCtx) (ab : AllocaId → BitVec 64)
    (rawTrie : NatTrie Unit) (hRaw : ∀ id, rawTrie.get? id = some () → msRawRetCount id = some 1)
    (hAb0 : ctx.bases 0 = ab 0)
    (hSym : ∀ s b o, msSymMap s = some (.ptr b o) → ctx.bases b + o = (kyberEncDivEnvCtx pl).symAddr s) :
    ∀ (ops : List Op) {fe fe' : ChunkEnv MSVal} {env : List Val} {mem mem' : List MSRegion} {k : List Val → SepProp},
      List.Forall₂ (MSVal.Matches ctx.bases) fe.toList env → msStepOpsFast rawTrie ops fe mem = some (fe', mem') →
      (∀ env' : List Val, List.Forall₂ (MSVal.Matches ctx.bases) fe'.toList env' → msMemInterp ctx mem' ⊢ k env') →
      msMemInterp ctx mem ⊢ wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False) ops env k := by
  intro ops
  induction ops with
  | nil =>
    intro fe fe' env mem mem' k hEnv hStep hCont
    cases hStep; exact wpOps_nil_erased (hCont env hEnv)
  | cons op rest ih =>
    intro fe fe' env mem mem' k hEnv hStep hCont
    cases op with
    | pure pOp argVars =>
      dsimp only [msStepOpsFast] at hStep; rw [ChunkEnv.getList_eq, strictChunkEnv_eq] at hStep
      exact wpOps_cons_pure_erased (ih
        ((ChunkEnv.toList_push fe _).symm ▸
          .cons (evalMSPure_sound (tls := 0#64) hAb0 hSym pOp (chunkEnv_getDList_matches hEnv argVars)) hEnv) hStep hCont)
    | undef _ =>
      dsimp only [msStepOpsFast] at hStep; rw [strictChunkEnv_eq] at hStep
      exact ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_undef_erased _ _ _ _ _ _ _ _ _ fun _ _ =>
        ih ((ChunkEnv.toList_push fe .any).symm ▸ .cons (a := MSVal.any) trivial hEnv) hStep hCont
    | load w addrVar =>
      dsimp only [msStepOpsFast] at hStep
      cases hA : fe.getD addrVar .any with
      | ptr b off =>
        rw [hA] at hStep; dsimp only [] at hStep; cases hLk : msLookupLoad b off.toNat w mem with
        | none => rw [hLk] at hStep; cases hStep
        | some sv =>
          rw [hLk] at hStep; dsimp only [] at hStep; rw [strictChunkEnv_eq] at hStep
          have hAddrM := chunkEnv_getD_matches addrVar hEnv; rw [hA] at hAddrM; dsimp only [MSVal.Matches] at hAddrM
          have hLkS := msLookupLoad_sound ctx b off.toNat w hLk; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hLkS
          refine AtomSep.Entails.trans hLkS (sepExists_elim fun _ => sepExists_elim fun _ => pure_sepConj_elim_left fun ⟨hLen, hValM⟩ => ?_)
          refine ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_load_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [hAddrM]) hLen ?_
          exact AtomSep.Entails.trans (sepImp_elim (AtomSep.Entails.refl _))
            (ih ((ChunkEnv.toList_push fe sv).symm ▸ .cons hValM hEnv) hStep hCont)
      | _ => rw [hA] at hStep; cases hStep
    | store w addrVar valVar =>
      dsimp only [msStepOpsFast] at hStep
      cases hA : fe.getD addrVar .any with
      | ptr b off =>
        rw [hA] at hStep; dsimp only [] at hStep
        have hAddrM := chunkEnv_getD_matches addrVar hEnv; rw [hA] at hAddrM; dsimp only [MSVal.Matches] at hAddrM
        have hStoreSlots : MSSlotsMatch ctx.bases (Val.encodeLE w (envGet env valVar)) (msStoreSlots w (fe.getD valVar .any)) := by
          dsimp only [msStoreSlots]
          cases w with
          | w64 =>
            dsimp only []; split
            · rename_i hTrack
              intro p hp; simp only [List.mem_singleton] at hp; subst hp
              exact ⟨by simp [Val.encodeLE_length], hTrack, envGet env valVar, chunkEnv_getD_matches valVar hEnv,
                by simp [List.take_of_length_le (Val.encodeLE_length .w64 _).le]⟩
            · intro _ hp; cases hp
          | w128 =>
            dsimp only []
            cases hSv : fe.getD valVar .any with
            | val vv => cases vv with
              | v128 v =>
                have hVm := chunkEnv_getD_matches valVar hEnv; rw [hSv] at hVm; dsimp only [MSVal.Matches] at hVm; rw [hVm]
                obtain ⟨hT, hD⟩ := leBytes128_take8_drop8 v
                intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl
                · exact ⟨by simp [Val.encodeLE_length, MemW.bytes], rfl, .int .w64 (v.truncate 64), rfl, hT⟩
                · exact ⟨by simp [Val.encodeLE_length, MemW.bytes], rfl, .int .w64 ((v >>> 64).truncate 64), rfl, hD⟩
              | _ => intro _ hp; cases hp
            | _ => intro _ hp; cases hp
          | w8 | w16 | w32 => intro _ hp; cases hp
        cases hFast : msFastStore b off.toNat w.bytes (msStoreSlots w (fe.getD valVar .any)) mem with
        | some mem' =>
          rw [hFast] at hStep
          have hStore := msFastStore_sound ctx b off.toNat w.bytes (Val.encodeLE w (envGet env valVar))
            (msStoreSlots w (fe.getD valVar .any)) (Val.encodeLE_length w _) hStoreSlots hFast
          simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hStore
          refine wpOps_cons_store_bupd_uninit_erased (by rw [hAddrM]) (AtomSep.Entails.trans hStore (bupd_frame_r _ _)) ?_
          exact AtomSep.Entails.trans (sepImp_elim (AtomSep.Entails.refl _)) (ih hEnv hStep hCont)
        | none =>
          rw [hFast] at hStep
          cases hC : msCarveUninit b off.toNat w.bytes mem with
          | none => rw [hC] at hStep; cases hStep
          | some rem =>
            rw [hC] at hStep
            have hCarve := msCarveUninit_sound ctx b off.toNat w.bytes hC; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hCarve
            refine wpOps_cons_store_bupd_uninit_erased (by rw [hAddrM]) (AtomSep.Entails.trans hCarve (bupd_frame_r _ _)) ?_
            refine AtomSep.Entails.trans ?_ (ih hEnv hStep hCont)
            refine AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_comm _ _)) (AtomSep.Entails.trans (sepConj_mono_left _ ?_) (msAddRw_sound ctx b off.toNat w.bytes _ rem))
            simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using
              msRw_intro (ctx := ctx) (b := b) (off := off.toNat) (len := w.bytes) (Val.encodeLE w (envGet env valVar)) (Val.encodeLE_length w _) hStoreSlots
      | _ => rw [hA] at hStep; cases hStep
    | isaRaw id _ =>
      dsimp only [msStepOpsFast] at hStep
      cases hRt : rawTrie.get? id with
      | some u =>
        cases u; rw [hRt] at hStep; dsimp only [] at hStep; rw [strictChunkEnv_eq] at hStep
        have hRc := hRaw id hRt; dsimp only [msRawRetCount] at hRc
        cases hTab : arm64RawTable id with
        | none => simp [hTab] at hRc
        | some triple =>
          rcases triple with ⟨eff, timing, retTys⟩
          simp only [hTab, Option.map_some, Option.some.injEq] at hRc
          exact wpOps_cons_isaRaw_erased hTab fun outs _ hOutLen =>
            ih ((ChunkEnv.toList_push fe .any).symm ▸
              forall2_append (forall2_replicate_any (n := 1) (by simpa [hRc] using hOutLen)) hEnv) hStep hCont
      | none =>
        rw [hRt] at hStep; dsimp only [msRawRetCount] at hStep
        cases hTab : arm64RawTable id with
        | none => simp [hTab] at hStep
        | some triple =>
          rcases triple with ⟨eff, timing, retTys⟩; simp only [hTab, Option.map_some] at hStep
          cases hL : retTys.length with
          | zero =>
            simp only [hL] at hStep
            exact wpOps_cons_isaRaw_erased hTab fun outs _ hOutLen =>
              ih (((ChunkEnv.toList_pushList fe (List.replicate 0 .any)).trans
                (by rw [List.reverse_replicate])).symm ▸
                forall2_append (forall2_replicate_any (n := 0) (by simpa [hL] using hOutLen)) hEnv) hStep hCont
          | succ k => cases k with
            | zero =>
              simp only [hL] at hStep; rw [strictChunkEnv_eq] at hStep
              exact wpOps_cons_isaRaw_erased hTab fun outs _ hOutLen =>
                ih ((ChunkEnv.toList_push fe .any).symm ▸
                  forall2_append (forall2_replicate_any (n := 1) (by simpa [hL] using hOutLen)) hEnv) hStep hCont
            | succ m =>
              simp only [hL] at hStep
              exact wpOps_cons_isaRaw_erased hTab fun outs _ hOutLen =>
                ih (((ChunkEnv.toList_pushList fe (List.replicate (m + 2) .any)).trans
                  (by rw [List.reverse_replicate])).symm ▸
                  forall2_append (forall2_replicate_any (by simpa [hL] using hOutLen)) hEnv) hStep hCont
    | call sym cc argVars =>
      dsimp only [msStepOpsFast] at hStep; rw [ChunkEnv.getList_eq] at hStep
      cases hCall : msStepCall sym cc (argVars.map fun i => fe.getD i .any) mem with
      | none => rw [hCall] at hStep; cases hStep
      | some p =>
        rcases p with ⟨rets, memMid⟩; rw [hCall] at hStep
        exact msStepCall_sound pl ctx ab sym cc argVars rest hEnv hCall fun retVals hRetM =>
          ih ((ChunkEnv.toList_pushList fe rets).symm ▸ forall2_append (forall2_reverse hRetM) hEnv) hStep hCont
    | _ => cases hStep

private theorem msRunFast_sound (pl : LinkPlacement) (ctx : MSCtx) (ab : AllocaId → BitVec 64)
    (rawTrie : NatTrie Unit) (hRaw : ∀ id, rawTrie.get? id = some () → msRawRetCount id = some 1)
    (jump : BlockId → List Val → SepProp)
    (hStepJ : ∀ b vs, wpPStep (kyberEncDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    (hAb0 : ctx.bases 0 = ab 0)
    (hSym : ∀ s b o, msSymMap s = some (.ptr b o) → ctx.bases b + o = (kyberEncDivEnvCtx pl).symAddr s)
    (stopBlk : BlockId) :
    ∀ (fuel : Nat) (bid : BlockId) {sargs sargs' : List MSVal} {args : List Val} {mem mem' : List MSRegion},
      List.Forall₂ (MSVal.Matches ctx.bases) sargs args →
      msRunFast kyberEncBlocksTree rawTrie stopBlk fuel bid sargs mem = some (sargs', mem') →
      (∀ args' : List Val, List.Forall₂ (MSVal.Matches ctx.bases) sargs' args' → msMemInterp ctx mem' ⊢ jump stopBlk args') →
      msMemInterp ctx mem ⊢ jump bid args
  | 0, _, _, _, _, _, _, _, hRun, _ => by cases hRun
  | fuel + 1, bid, sargs, sargs', args, mem, mem', hArgs, hRun, hCont => by
    dsimp only [msRunFast] at hRun; split at hRun
    · rename_i hEq; simp only [Nat.beq_eq] at hEq; subst hEq; cases hRun; exact hCont args hArgs
    · rw [kyberEncBlocksTree_get?] at hRun
      cases hBlk : mlkemV5KyberEnc_l1.blocks[bid]? with
      | none => rw [hBlk] at hRun; cases hRun
      | some blk =>
        rw [hBlk] at hRun; dsimp only [] at hRun
        cases hOps : msStepOpsFast rawTrie blk.ops (ChunkEnv.ofArgs sargs) mem with
        | none => rw [hOps] at hRun; cases hRun
        | some p =>
          rcases p with ⟨fe', memMid⟩; rw [hOps] at hRun; dsimp only [] at hRun
          refine AtomSep.Entails.trans ?_ (hStepJ bid args)
          dsimp only [wpPStep, wpBlockStep]; rw [hBlk]
          change msMemInterp ctx mem ⊢ emp ∗ wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False) blk.ops args.reverse _
          rw [emp_sepConj]
          refine msStepOpsFast_sound pl ctx ab rawTrie hRaw hAb0 hSym blk.ops
            (by rw [ChunkEnv.equiv_ofArgs]; exact forall2_reverse hArgs) hOps fun env' hEnv' => ?_
          cases hTerm : blk.term with
          | br tgt argVars =>
            rw [hTerm] at hRun; dsimp only [] at hRun; rw [ChunkEnv.getList_eq] at hRun
            exact wpTerm_br_erased (msRunFast_sound pl ctx ab rawTrie hRaw jump hStepJ hAb0 hSym stopBlk fuel tgt
              (chunkEnv_getDList_matches hEnv' argVars) hRun hCont)
          | condBr cond tBlk tArgs fBlk fArgs =>
            rw [hTerm] at hRun; dsimp only [] at hRun
            cases hC : fe'.getD cond .any with
            | val cv => cases cv with
              | bool b =>
                rw [hC] at hRun
                have hCondM := chunkEnv_getD_matches cond hEnv'; rw [hC] at hCondM; dsimp only [MSVal.Matches] at hCondM
                cases b with
                | true =>
                  dsimp only [] at hRun; rw [ChunkEnv.getList_eq] at hRun
                  exact wpTerm_condBr_true_erased (by rw [hCondM]) (msRunFast_sound pl ctx ab rawTrie hRaw jump hStepJ hAb0 hSym stopBlk fuel tBlk (chunkEnv_getDList_matches hEnv' tArgs) hRun hCont)
                | false =>
                  dsimp only [] at hRun; rw [ChunkEnv.getList_eq] at hRun
                  exact wpTerm_condBr_false_erased (by rw [hCondM]) (msRunFast_sound pl ctx ab rawTrie hRaw jump hStepJ hAb0 hSym stopBlk fuel fBlk (chunkEnv_getDList_matches hEnv' fArgs) hRun hCont)
              | _ => rw [hC] at hRun; cases hRun
            | _ => rw [hC] at hRun; cases hRun
          | _ => rw [hTerm] at hRun; cases hRun

/-! ## Section 3D: Milestone 3 — Phase 1 (`b0 → b11 → b13`), `b12` Dispatch, & Row Epilogue (`b152 → b12`) -/

private theorem wpOps_cons_load_materialize_uninit {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {off len : Nat} {R : SepProp} (hBnd : len ≤ 2 ^ 64)
    (hCont : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo (base + BitVec.ofNat 64 off) .full bs ∗ R) ⊢
        wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab (fun _ _ => False) (.load w addrVar :: rest) env k) :
    (ptsToUninit (base + BitVec.ofNat 64 off) len ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab (fun _ _ => False) (.load w addrVar :: rest) env k := by
  refine AtomSep.Entails.trans (Q := interpStackSegs base [.uninit off len] ∗ R)
    (by dsimp only [interpStackSegs, StackSeg.interp]; sep_perm) ?_
  exact materializeStackSegs base (lo := off) (hi := off + len) (segs := [.uninit off len])
    ⟨rfl, hBnd, rfl⟩ (by omega) fun bs hLen _ => hCont bs (by omega)

private def msCheckB0Span (cur target : Nat) : List MSRegion → Bool
  | [] => cur == target
  | .rw 0 off len _ :: rest | .uninit 0 off len :: rest =>
      off == cur && cur + len ≤ target && msCheckB0Span (cur + len) target rest
  | _ :: _ => false

private theorem msMem_materialize_b0_at_load
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {ctx : MSCtx}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (hBase0 : ctx.bases 0 = ab 0) :
    ∀ {regs : List MSRegion} {cur target : Nat} {R : SepProp},
      target ≤ 2 ^ 64 → msCheckB0Span cur target regs = true →
      (∀ bs : List (BitVec 8), bs.length = target - cur →
        (ptsTo (ab 0 + BitVec.ofNat 64 cur) .full bs ∗ R) ⊢
          wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab (fun _ _ => False) (.load w addrVar :: rest) env k) →
      (msMemInterp ctx regs ∗ R) ⊢
        wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab (fun _ _ => False) (.load w addrVar :: rest) env k
  | [], cur, target, R, _, hChk, hCont => by
    simp only [msCheckB0Span, beq_iff_eq] at hChk; subst hChk; dsimp only [msMemInterp]; rw [emp_sepConj]
    have h0 := hCont [] (by simp); rw [ptsTo_nil, emp_sepConj] at h0; exact h0
  | .rw 0 off len slots :: tail, cur, target, R, hTgt, hChk, hCont => by
    simp only [msCheckB0Span, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hChk
    obtain ⟨⟨rfl, hLe⟩, hTail⟩ := hChk; dsimp only [msMemInterp, msRegionInterp]; rw [hBase0]
    refine AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_assoc _ _ _)) (sepExists_sepConj_elim_left fun bs1 =>
      pure_sepConj_elim_mid fun ⟨hLen1, _⟩ => ?_)
    refine AtomSep.Entails.trans (Q := msMemInterp ctx tail ∗ (ptsTo (ab 0 + BitVec.ofNat 64 off) .full bs1 ∗ R))
      (by sep_perm) (msMem_materialize_b0_at_load hBase0 hTgt hTail fun bs2 hLen2 => ?_)
    refine AtomSep.Entails.trans (Q := (ptsTo (ab 0 + BitVec.ofNat 64 off) .full bs1 ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (off + len)) .full bs2) ∗ R) (by sep_perm) ?_
    have hM := ptsTo_append (addr := ab 0 + BitVec.ofNat 64 off) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)
    rw [hLen1, bv64_add_ofNat_add] at hM; rw [← hM]
    exact hCont (bs1 ++ bs2) (by simp [hLen1, hLen2]; omega)
  | .uninit 0 off len :: tail, cur, target, R, hTgt, hChk, hCont => by
    simp only [msCheckB0Span, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hChk
    obtain ⟨⟨rfl, hLe⟩, hTail⟩ := hChk; dsimp only [msMemInterp, msRegionInterp]; rw [hBase0]
    refine AtomSep.Entails.trans (Q := ptsToUninit (ab 0 + BitVec.ofNat 64 off) len ∗ (msMemInterp ctx tail ∗ R)) (by sep_perm) ?_
    refine wpOps_cons_load_materialize_uninit (by omega) fun bs1 hLen1 => ?_
    refine AtomSep.Entails.trans (Q := msMemInterp ctx tail ∗ (ptsTo (ab 0 + BitVec.ofNat 64 off) .full bs1 ∗ R))
      (by sep_perm) (msMem_materialize_b0_at_load hBase0 hTgt hTail fun bs2 hLen2 => ?_)
    refine AtomSep.Entails.trans (Q := (ptsTo (ab 0 + BitVec.ofNat 64 off) .full bs1 ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (off + len)) .full bs2) ∗ R) (by sep_perm) ?_
    have hM := ptsTo_append (addr := ab 0 + BitVec.ofNat 64 off) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)
    rw [hLen1, bv64_add_ofNat_add] at hM; rw [← hM]
    exact hCont (bs1 ++ bs2) (by simp [hLen1, hLen2]; omega)
  | .ro _ _ _ :: _, _, _, _, _, hChk, _ | .rw (_ + 1) _ _ _ :: _, _, _, _, _, hChk, _
  | .uninit (_ + 1) _ _ :: _, _, _, _, _, hChk, _ => by cases hChk

private theorem msMem_partition_b0 (ctx : MSCtx) :
    ∀ (regs : List MSRegion),
      msMemInterp ctx regs ⊢
        msMemInterp ctx (regs.filter fun | .rw 0 _ _ _ | .uninit 0 _ _ => true | _ => false) ∗
        msMemInterp ctx (regs.filter fun | .rw 0 _ _ _ | .uninit 0 _ _ => false | _ => true)
  | [] => by dsimp only [msMemInterp]; exact AtomSep.Entails.of_eq (emp_sepConj emp).symm
  | r :: tail => by
    have ih := msMem_partition_b0 ctx tail
    cases r with
    | rw b _ _ _ | uninit b _ _ =>
      cases b <;> simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte, msMemInterp] <;>
        exact AtomSep.Entails.trans (sepConj_mono_right _ ih) (by sep_perm)
    | ro _ _ _ =>
      simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte, msMemInterp]
      exact AtomSep.Entails.trans (sepConj_mono_right _ ih) (by sep_perm)

private def kyberDivB12Args (pl : LinkPlacement) (ab0 : BitVec 64) (row : Nat) : List Val :=
  [.int .w64 (BitVec.ofNat 64 row), .int .w64 (ab0 + 2608#64), .int .w64 (pl.atomAddr keccakRcAtom.id),
   .int .w64 (ab0 + 27080#64), .int .w64 (ab0 + 33056#64), .int .w64 (ab0 + 24768#64), .int .w64 544#64]

private def kyberDivB13Args (pl : LinkPlacement) (ab0 : BitVec 64) (row : Nat) : List Val :=
  [.int .w64 (BitVec.ofNat 64 row), .int .w64 (ab0 + 2608#64), .int .w64 (pl.atomAddr keccakRcAtom.id),
   .int .w64 (ab0 + 26816#64), .int .w64 (ab0 + 26827#64), .int .w64 (ab0 + 27080#64),
   .int .w64 (ab0 + 33056#64), .int .w64 (ab0 + 24768#64), .int .w64 256#64, .int .w64 544#64]

private def kyberDivB152Args (pl : LinkPlacement) (ab0 : BitVec 64) (row : Nat) : List Val :=
  [.int .w64 (BitVec.ofNat 64 (row + 1)), .int .w64 (ab0 + 2608#64), .int .w64 (BitVec.ofNat 64 row),
   .int .w64 (pl.atomAddr keccakRcAtom.id), .int .w64 (ab0 + 27080#64), .int .w64 (ab0 + 33056#64),
   .int .w64 (ab0 + 24768#64), .int .w64 544#64]

private def decodeW128 (bs : List (BitVec 8)) : BitVec 128 :=
  match Val.decodeLE .w128 bs with | .v128 v => v | _ => 0#128

private theorem leBytes128_decodeW128 {bs : List (BitVec 8)} (hLen : bs.length = 16) :
    leBytes128 (decodeW128 bs) = bs := by
  have hE : Val.encodeLE .w128 (Val.decodeLE .w128 bs) = bs := Val.encodeLE_decodeLE .w128 hLen
  unfold decodeW128
  cases hD : Val.decodeLE .w128 bs with
  | v128 v => rw [hD] at hE; exact hE
  | int _ _ | bool _ => have hTy := Val.decodeLE_ty .w128 bs; rw [hD] at hTy; cases hTy

private def RowStackInv (ab0 : BitVec 64) (rhoLo rhoHi : BitVec 128) (stack : List (BitVec 8)) : Prop :=
  stack.length = 32992 ∧
  (stack.drop 144).take 16 = cst16_off2590Atom.bytes ∧
  (stack.drop 160).take 16 = cst16_off2580Atom.bytes ∧
  (stack.drop 176).take 16 = cst16_off2570Atom.bytes ∧
  (stack.drop 192).take 16 = cst16_off2560Atom.bytes ∧
  (stack.drop 216).take 8 = leBytes64 (ab0 + 26827#64) ∧
  (stack.drop 224).take 8 = leBytes64 (ab0 + 28907#64) ∧
  (stack.drop 272).take 16 = cst16_off2550Atom.bytes ∧
  (stack.drop 288).take 16 = leBytes128 (dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 rhoHi 1)) ∧
  (stack.drop 304).take 16 = leBytes128 (dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 rhoHi 0)) ∧
  (stack.drop 320).take 16 = leBytes128 (dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 rhoLo 1)) ∧
  (stack.drop 336).take 16 = leBytes128 (dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 rhoLo 0))

private theorem kyberEncDiv_symAddr_ro (pl : LinkPlacement) :
    (kyberEncDivEnvCtx pl).symAddr 3 = pl.atomAddr cst16_off2540Atom.id ∧
    (kyberEncDivEnvCtx pl).symAddr 5 = pl.atomAddr cst16_off2550Atom.id ∧
    (kyberEncDivEnvCtx pl).symAddr 6 = pl.atomAddr cst16_off2560Atom.id ∧
    (kyberEncDivEnvCtx pl).symAddr 7 = pl.atomAddr keccakRcAtom.id ∧
    (kyberEncDivEnvCtx pl).symAddr 8 = pl.atomAddr cst16_off2570Atom.id ∧
    (kyberEncDivEnvCtx pl).symAddr 9 = pl.atomAddr cst16_off2590Atom.id ∧
    (kyberEncDivEnvCtx pl).symAddr 10 = pl.atomAddr cst16_off2580Atom.id := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : mlkemV5KyberEnc_hints.dataRefs.find? (fun d => d.sym == 3) =
        some { sym := 3, target := .atom cst16_off2540Atom.id 0, addend := 0, symAddend := 0 } := by decide
    simp [kyberEncDivEnvCtx, kyberEncDivSymAddr, h, AtomSep.ObjLink.LinkPlacement.resolveTarget]
  · have h : mlkemV5KyberEnc_hints.dataRefs.find? (fun d => d.sym == 5) =
        some { sym := 5, target := .atom cst16_off2550Atom.id 0, addend := 0, symAddend := 0 } := by decide
    simp [kyberEncDivEnvCtx, kyberEncDivSymAddr, h, AtomSep.ObjLink.LinkPlacement.resolveTarget]
  · have h : mlkemV5KyberEnc_hints.dataRefs.find? (fun d => d.sym == 6) =
        some { sym := 6, target := .atom cst16_off2560Atom.id 0, addend := 0, symAddend := 0 } := by decide
    simp [kyberEncDivEnvCtx, kyberEncDivSymAddr, h, AtomSep.ObjLink.LinkPlacement.resolveTarget]
  · have h1 : mlkemV5KyberEnc_hints.dataRefs.find? (fun d => d.sym == 7) = none := by decide
    have h2 : mlkemV5KyberEnc_hints.syms.find? (fun d => d.sym == 7) =
        some { sym := 7, target := .atom keccakRcAtom.id 0, addend := 0 } := by decide
    simp [kyberEncDivEnvCtx, kyberEncDivSymAddr, h1, h2, AtomSep.ObjLink.LinkPlacement.resolveTarget]
  · have h : mlkemV5KyberEnc_hints.dataRefs.find? (fun d => d.sym == 8) =
        some { sym := 8, target := .atom cst16_off2570Atom.id 0, addend := 0, symAddend := 0 } := by decide
    simp [kyberEncDivEnvCtx, kyberEncDivSymAddr, h, AtomSep.ObjLink.LinkPlacement.resolveTarget]
  · have h : mlkemV5KyberEnc_hints.dataRefs.find? (fun d => d.sym == 9) =
        some { sym := 9, target := .atom cst16_off2590Atom.id 0, addend := 0, symAddend := 0 } := by decide
    simp [kyberEncDivEnvCtx, kyberEncDivSymAddr, h, AtomSep.ObjLink.LinkPlacement.resolveTarget]
  · have h : mlkemV5KyberEnc_hints.dataRefs.find? (fun d => d.sym == 10) =
        some { sym := 10, target := .atom cst16_off2580Atom.id 0, addend := 0, symAddend := 0 } := by decide
    simp [kyberEncDivEnvCtx, kyberEncDivSymAddr, h, AtomSep.ObjLink.LinkPlacement.resolveTarget]

private theorem roDataAtomLoaded_to_ptsTo {atom : ObjDataAtom} {pl : LinkPlacement}
    (hRel : atom.relocs = []) (hSz : atom.bytes.length = atom.size) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  unfold RODataAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hS => ?_
  rw [dataAtomRealizesSlice_eq_for] at hS; rw [dataAtomRealizesSliceFor_noRelocs_eq hS hRel hSz]
  exact AtomSep.Entails.refl _

private theorem kyberCtx_rodata_ptsTo (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢
      ptsTo (pl.atomAddr cst16_off2540Atom.id) .discarded cst16_off2540Atom.bytes ∗
      ptsTo (pl.atomAddr cst16_off2550Atom.id) .discarded cst16_off2550Atom.bytes ∗
      ptsTo (pl.atomAddr cst16_off2560Atom.id) .discarded cst16_off2560Atom.bytes ∗
      ptsTo (pl.atomAddr keccakRcAtom.id) .discarded keccakRcAtom.bytes ∗
      ptsTo (pl.atomAddr cst16_off2570Atom.id) .discarded cst16_off2570Atom.bytes ∗
      ptsTo (pl.atomAddr cst16_off2590Atom.id) .discarded cst16_off2590Atom.bytes ∗
      ptsTo (pl.atomAddr cst16_off2580Atom.id) .discarded cst16_off2580Atom.bytes := by
  have hRo : Kyber1024LoadedCtx pl ⊢
      RODataAtomLoaded cst16_off2540Atom pl ∗ RODataAtomLoaded cst16_off2550Atom pl ∗
      RODataAtomLoaded cst16_off2560Atom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
      RODataAtomLoaded cst16_off2570Atom pl ∗ RODataAtomLoaded cst16_off2590Atom pl ∗
      RODataAtomLoaded cst16_off2580Atom pl := by
    unfold Kyber1024LoadedCtx KyberEncapsRodataCtx
    exact AtomSep.Entails.trans (by sep_perm) (sepConj_elim_left _ _)
  exact AtomSep.Entails.trans hRo (sepConj_mono (roDataAtomLoaded_to_ptsTo rfl rfl)
    (sepConj_mono (roDataAtomLoaded_to_ptsTo rfl rfl) (sepConj_mono (roDataAtomLoaded_to_ptsTo rfl rfl)
    (sepConj_mono (roDataAtomLoaded_to_ptsTo rfl rfl) (sepConj_mono (roDataAtomLoaded_to_ptsTo rfl rfl)
    (sepConj_mono (roDataAtomLoaded_to_ptsTo rfl rfl) (roDataAtomLoaded_to_ptsTo rfl rfl)))))))

private theorem wpPStep_frame_wand {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {jump : BlockId → List Val → SepProp} (F : SepProp)
    (hStepJ : ∀ b vs, wpPStep envCtx ab jump b vs ⊢ jump b vs) :
    ∀ b vs, wpPStep envCtx ab (fun b' vs' => F -∗ jump b' vs') b vs ⊢ (F -∗ jump b vs) := by
  intro b vs; refine sepImp_intro (AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_comm _ _)) ?_)
  let falsePost : List Val → SepProp := fun _ => |==> (allocaRes mlkemV5KyberEnc_l1.allocas ab ∗ ⌜False⌝)
  have hFalse : ∀ vs', (F ∗ falsePost vs') ⊢ falsePost vs' := fun _ =>
    AtomSep.Entails.trans (AtomSep.bupd_frame_l F _) (bupd_mono (AtomSep.Entails.trans (Q := ⌜False⌝ ∗ (F ∗ allocaRes mlkemV5KyberEnc_l1.allocas ab)) (by sep_perm) (pure_sepConj_elim_left False.elim)))
  refine AtomSep.Entails.trans (wpBlockStep_frame_l arm64V4Arch .erased envCtx { tlsBase := 0#64 }
    mlkemV5KyberEnc_l1 ab falsePost falsePost (fun _ _ => False) (arm64WpSyscall_frame_l .erased { tlsBase := 0#64 } _) _ F b vs) ?_
  refine AtomSep.Entails.trans (ProofLib.V4.wpBlockStep_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 }
    mlkemV5KyberEnc_l1 ab (jump1 := fun b' vs' => F ∗ (F -∗ jump b' vs')) (jump2 := jump)
    (post1 := fun vs' => F ∗ falsePost vs') (post2 := falsePost) (tailPost1 := fun vs' => F ∗ falsePost vs') (tailPost2 := falsePost)
    (onExit1 := fun _ _ => False) (onExit2 := fun _ _ => False)
    (fun _ _ => AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_comm _ _)) (sepImp_elim (AtomSep.Entails.refl _)))
    hFalse hFalse (fun _ _ h => h) b vs) (hStepJ b vs)

private theorem ab0_align16_of_frameChunks {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayout mlkemV5KyberEnc_hints.frameSize mlkemV5KyberEnc_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases hAb with ⟨sp0, hSp16, rfl⟩
  have hMod : (BitVec.ofInt 64 (frameChunkAllocaOff mlkemV5KyberEnc_hints.frameSize mlkemV5KyberEnc_hints.chunks 0)).toNat % 16 = 0 := by decide
  change (sp0 + BitVec.ofInt 64 (frameChunkAllocaOff mlkemV5KyberEnc_hints.frameSize mlkemV5KyberEnc_hints.chunks 0)).toNat % 16 = 0
  rw [BitVec.toNat_add]; omega

private def msInitMemB0 : List MSRegion :=
  [.uninit 0 0 32992, .ro 1 0 1568, .ro 2 0 32, .ro 4 0 16]

private def kdivBlk11 : V4Block := mlkemV5KyberEnc_l1.blocks[11]!

private def msB0ToB11Mem : List MSRegion :=
  [.uninit 0 0 8, .rw 0 8 136 [(0, .ptr 3 0#64)], .uninit 0 144 80,
   .rw 0 224 16 [(0, .val (.int .w64 0#64)), (8, .ptr 0 29160#64)],
   .uninit 0 240 2224, .rw 0 2464 656 [], .uninit 0 3120 1200,
   .rw 0 4320 8 [(0, .val (.int .w64 0#64))], .uninit 0 4328 4088,
   .rw 0 8416 8 [(0, .val (.int .w64 0#64))], .uninit 0 8424 4088,
   .rw 0 12512 8 [(0, .val (.int .w64 0#64))], .uninit 0 12520 360,
   .rw 0 12880 10272 [(10240, .val (.int .w64 0#64)), (10248, .val (.int .w64 0#64)),
                      (10256, .val (.int .w64 0#64)), (10264, .val (.int .w64 0#64))],
   .uninit 0 23152 1648, .rw 0 24800 8 [(0, .val (.int .w64 0#64))], .uninit 0 24808 4088,
   .rw 0 28896 32 [(0, .ptr 0 2480#64), (8, .val (.int .w64 64#64)),
                   (16, .ptr 0 2480#64), (24, .val (.int .w64 64#64))],
   .uninit 0 28928 4016, .rw 0 32944 32 [], .uninit 0 32976 16,
   .ro 1 0 1568, .ro 2 0 32, .ro 4 0 16]

private def msB11Pre11Env : List MSVal :=
  [.ptr 0 22608#64, .ptr 0 22608#64, .ptr 0 2608#64, .val (.int .w64 512#64),
   .val (.int .w32 512#32), .ptr 0 12880#64, .val (.int .w64 592#64), .ptr 0 2608#64,
   .val (.int .w64 9728#64), .val (.int .w32 9728#32), .ptr 0 12288#64,
   .ptr 0 33056#64, .ptr 0 27080#64, .ptr 0 26816#64, .ptr 1 0#64]

private def msB11Pre11Res : List MSVal × List MSRegion :=
  (msB11Pre11Env, msB0ToB11Mem)

private def msCheckRunRes (wantSa : List MSVal) (wantMem : List MSRegion)
    (res : Option (List MSVal × List MSRegion)) : Bool :=
  match res with
  | some (sa, mem) => msValListBeq sa wantSa && msRegionListBeq mem wantMem
  | none => false

private theorem msCheckRunRes_spec {wantSa : List MSVal} {wantMem : List MSRegion}
    {res : Option (List MSVal × List MSRegion)} (h : msCheckRunRes wantSa wantMem res = true) :
    res = some (wantSa, wantMem) := by
  cases res with
  | none => cases h
  | some p =>
    simp only [msCheckRunRes, Bool.and_eq_true, msValListBeq_iff, msRegionListBeq_iff] at h
    rcases p with ⟨sa, mem⟩; rcases h with ⟨rfl, rfl⟩; rfl

private def msB5Sargs : List MSVal :=
  [.ptr 1 384#64, .ptr 1 0#64, .ptr 1 384#64, .ptr 0 26816#64,
   .ptr 0 27080#64, .ptr 0 33056#64, .ptr 0 12880#64, .any]

private def msB5Mem : List MSRegion :=
  [.uninit 0 0 8, .rw 0 8 136 [(0, .ptr 3 0#64)], .uninit 0 144 80,
   .rw 0 224 16 [(0, .val (.int .w64 0#64)), (8, .ptr 0 29160#64)],
   .uninit 0 240 2240, .rw 0 2480 640 []] ++ msB0ToB11Mem.drop 6

private def msB7Sargs : List MSVal :=
  [.ptr 1 384#64, .ptr 1 0#64, .ptr 0 26816#64, .ptr 1 768#64, .ptr 0 27080#64, .ptr 0 33056#64]

private def msB9Sargs : List MSVal :=
  [.ptr 1 1152#64, .ptr 1 0#64, .ptr 0 26816#64, .ptr 0 27080#64, .ptr 0 33056#64]

private def msB11Sargs : List MSVal :=
  [.ptr 1 0#64, .ptr 0 26816#64, .ptr 0 27080#64, .ptr 0 33056#64]

private theorem ms_b0_to_b11_all :
    msCheckRunRes msB5Sargs msB5Mem (msRunFast kyberEncBlocksTree msRawRet1Trie 5 30 0 [.ptr 3 0#64, .ptr 1 0#64, .ptr 2 0#64] msInitMemB0) = true ∧
    msCheckRunRes msB7Sargs msB0ToB11Mem (msRunFast kyberEncBlocksTree msRawRet1Trie 7 25 5 msB5Sargs msB5Mem) = true ∧
    msCheckRunRes msB9Sargs msB0ToB11Mem (msRunFast kyberEncBlocksTree msRawRet1Trie 9 25 7 msB7Sargs msB0ToB11Mem) = true ∧
    msCheckRunRes msB11Sargs msB0ToB11Mem (msRunFast kyberEncBlocksTree msRawRet1Trie 11 25 9 msB9Sargs msB0ToB11Mem) = true :=
  have hAll : (let bt := kyberEncBlocksTree; let rt := msRawRet1Trie
      msCheckRunRes msB5Sargs msB5Mem (msRunFast bt rt 5 30 0 [.ptr 3 0#64, .ptr 1 0#64, .ptr 2 0#64] msInitMemB0) &&
      msCheckRunRes msB7Sargs msB0ToB11Mem (msRunFast bt rt 7 25 5 msB5Sargs msB5Mem) &&
      msCheckRunRes msB9Sargs msB0ToB11Mem (msRunFast bt rt 9 25 7 msB7Sargs msB0ToB11Mem) &&
      msCheckRunRes msB11Sargs msB0ToB11Mem (msRunFast bt rt 11 25 9 msB9Sargs msB0ToB11Mem)) = true := by
    decide +kernel
  by
    dsimp only [] at hAll
    simp only [Bool.and_eq_true] at hAll
    exact ⟨hAll.1.1.1, hAll.1.1.2, hAll.1.2, hAll.2⟩

private theorem ms_b0_to_b5_ok :
    msRunFast kyberEncBlocksTree msRawRet1Trie 5 30 0 [.ptr 3 0#64, .ptr 1 0#64, .ptr 2 0#64] msInitMemB0 =
      some (msB5Sargs, msB5Mem) :=
  msCheckRunRes_spec ms_b0_to_b11_all.1

private theorem ms_b5_to_b7_ok :
    msRunFast kyberEncBlocksTree msRawRet1Trie 7 25 5 msB5Sargs msB5Mem = some (msB7Sargs, msB0ToB11Mem) :=
  msCheckRunRes_spec ms_b0_to_b11_all.2.1

private theorem ms_b7_to_b9_ok :
    msRunFast kyberEncBlocksTree msRawRet1Trie 9 25 7 msB7Sargs msB0ToB11Mem = some (msB9Sargs, msB0ToB11Mem) :=
  msCheckRunRes_spec ms_b0_to_b11_all.2.2.1

private theorem ms_b9_to_b11_ok :
    msRunFast kyberEncBlocksTree msRawRet1Trie 11 25 9 msB9Sargs msB0ToB11Mem = some (msB11Sargs, msB0ToB11Mem) :=
  msCheckRunRes_spec ms_b0_to_b11_all.2.2.2

private theorem ms_b11_take11_step :
    ∃ fe : ChunkEnv MSVal,
      msStepOpsFast .empty (kdivBlk11.ops.take 11) (ChunkEnv.ofArgs msB11Sargs) msB0ToB11Mem = some (fe, msB0ToB11Mem) ∧
      fe.toList = msB11Pre11Env := by
  have h : msCheckRunRes msB11Pre11Env msB0ToB11Mem
      ((msStepOpsFast .empty (kdivBlk11.ops.take 11) (ChunkEnv.ofArgs msB11Sargs) msB0ToB11Mem).map fun p => (p.1.toList, p.2)) = true := by
    decide +kernel
  have hEq := msCheckRunRes_spec h
  cases hRes : msStepOpsFast .empty (kdivBlk11.ops.take 11) (ChunkEnv.ofArgs msB11Sargs) msB0ToB11Mem with
  | none => rw [hRes] at hEq; cases hEq
  | some p =>
    rw [hRes] at hEq
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hEq)
    rw [← h2]; exact ⟨p.1, rfl, h1⟩

private theorem ms_b11_take11_mem : msB11Pre11Res.2 = msB0ToB11Mem := rfl

private theorem kdivBlk11_eq : mlkemV5KyberEnc_l1.blocks[11]? = some kdivBlk11 := rfl

private theorem msSymCtx_ok (pl : LinkPlacement) (bases : Nat → BitVec 64)
    (h4 : bases 4 = pl.atomAddr cst16_off2540Atom.id)
    (h5 : bases 5 = pl.atomAddr cst16_off2550Atom.id)
    (h6 : bases 6 = pl.atomAddr cst16_off2560Atom.id)
    (h7 : bases 7 = pl.atomAddr keccakRcAtom.id)
    (h8 : bases 8 = pl.atomAddr cst16_off2570Atom.id)
    (h9 : bases 9 = pl.atomAddr cst16_off2590Atom.id)
    (h10 : bases 10 = pl.atomAddr cst16_off2580Atom.id) :
    ∀ s b o, msSymMap s = some (.ptr b o) → bases b + o = (kyberEncDivEnvCtx pl).symAddr s := by
  have hRo := kyberEncDiv_symAddr_ro pl
  intro s b o hs
  match s, hs with
  | 3, hs => simp [msSymMap] at hs; obtain ⟨rfl, rfl⟩ := hs; simp [h4, hRo.1]
  | 5, hs => simp [msSymMap] at hs; obtain ⟨rfl, rfl⟩ := hs; simp [h5, hRo.2.1]
  | 6, hs => simp [msSymMap] at hs; obtain ⟨rfl, rfl⟩ := hs; simp [h6, hRo.2.2.1]
  | 7, hs => simp [msSymMap] at hs; obtain ⟨rfl, rfl⟩ := hs; simp [h7, hRo.2.2.2.1]
  | 8, hs => simp [msSymMap] at hs; obtain ⟨rfl, rfl⟩ := hs; simp [h8, hRo.2.2.2.2.1]
  | 9, hs => simp [msSymMap] at hs; obtain ⟨rfl, rfl⟩ := hs; simp [h9, hRo.2.2.2.2.2.1]
  | 10, hs => simp [msSymMap] at hs; obtain ⟨rfl, rfl⟩ := hs; simp [h10, hRo.2.2.2.2.2.2]
  | 0, hs | 1, hs | 2, hs | 4, hs | _ + 11, hs => simp [msSymMap] at hs

private def RowStackInv232 (ab0 : BitVec 64) (rhoLo rhoHi : BitVec 128) (stack : List (BitVec 8)) : Prop :=
  RowStackInv ab0 rhoLo rhoHi stack ∧ (stack.drop 232).take 8 = leBytes64 (ab0 + 29160#64)

private def kdivExtSymBase : SymId → Option ExtVal
  | 5 => some (.ptr 2 0) | 6 => some (.ptr 3 0) | 7 => some (.ptr 4 0)
  | 8 => some (.ptr 5 0) | 9 => some (.ptr 6 0) | 10 => some (.ptr 7 0)
  | _ => none

private def kdivExtAllocaBase : AllocaId → Option ExtVal
  | 0 => some (.ptr 0 0) | _ => none

private theorem extBuf_slot64_ptr_eq {bases : Nat → BitVec 64} {eb : ExtBuf} {base : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {off i dst : Nat} (hM : eb.Matches bases (.init base dq bs))
    (hLk : lookupSlot off .w64 eb.slots = some (.ptr i dst)) :
    (bs.drop off).take 8 = leBytes64 (bases i + BitVec.ofNat 64 dst) := by
  obtain ⟨hBnd, hEv⟩ := ExtBuf.Matches.get_slot hM hLk
  simp only [MemW.bytes] at hBnd
  have hLen : bs.length = eb.len := by rcases hM with ⟨_, hEq, hLen, _⟩; cases hEq; exact hLen
  have hEnc := Val.encodeLE_decodeLE .w64 (bs := (bs.drop off).take 8) (by simp [MemW.bytes, hLen]; omega)
  rw [← hEnc, hEv]; rfl

section
set_option maxRecDepth 4000
private theorem kyberEncDiv_phase1_to_b13_ok {pl : LinkPlacement}
    {sretPtr pkPtr coinsPtr : BitVec 64} {dqPk dqCoins : Dfrac}
    {pkBs coinsBs : List (BitVec 8)}
    (hpk_len : pkBs.length = 1568) (hcoins_len : coinsBs.length = 32)
    (ab : AllocaId → BitVec 64)
    (hAb : FrameChunksAbLayout mlkemV5KyberEnc_hints.frameSize mlkemV5KyberEnc_hints.chunks ab)
    (hCont : ∀ stack : List (BitVec 8),
      RowStackInv232 (ab 0) (decodeW128 ((pkBs.drop 1536).take 16))
        (decodeW128 ((pkBs.drop 1552).take 16)) stack →
      (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack) ⊢
        wpP (kyberEncDivEnvCtx pl) ab 13 (kyberDivB13Args pl (ab 0) 0)) :
    (Kyber1024LoadedCtx pl ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs ∗
      allocaRes mlkemV5KyberEnc_l1.allocas ab) ⊢
    wpP (kyberEncDivEnvCtx pl) ab 0 [.int .w64 sretPtr, .int .w64 pkPtr, .int .w64 coinsPtr] := by
  have hAlign16 := ab0_align16_of_frameChunks hAb
  have hRoAddrs := kyberEncDiv_symAddr_ro pl
  refine AtomSep.Entails.trans (sepConj_mono_left _ (AtomSep.Entails.of_eq (pers_dup (Kyber1024LoadedCtx pl)))) ?_
  refine AtomSep.Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (kyberCtx_rodata_ptsTo pl))) ?_
  let ctx : MSCtx := {
    bases := fun
      | 0 => ab 0 | 1 => pkPtr | 2 => coinsPtr | 3 => sretPtr
      | 4 => pl.atomAddr cst16_off2540Atom.id | 5 => pl.atomAddr cst16_off2550Atom.id
      | 6 => pl.atomAddr cst16_off2560Atom.id | 7 => pl.atomAddr keccakRcAtom.id
      | 8 => pl.atomAddr cst16_off2570Atom.id | 9 => pl.atomAddr cst16_off2590Atom.id
      | 10 => pl.atomAddr cst16_off2580Atom.id | _ => 0#64
    roDq := fun | 1 => dqPk | 2 => dqCoins | _ => .discarded
    roBytes := fun | 1 => pkBs | 2 => coinsBs | 4 => cst16_off2540Atom.bytes | _ => []
  }
  have hSymCtx := msSymCtx_ok pl ctx.bases rfl rfl rfl rfl rfl rfl rfl
  let Frame := Kyber1024LoadedCtx pl ∗
    ptsTo (pl.atomAddr cst16_off2550Atom.id) .discarded cst16_off2550Atom.bytes ∗
    ptsTo (pl.atomAddr cst16_off2560Atom.id) .discarded cst16_off2560Atom.bytes ∗
    ptsTo (pl.atomAddr keccakRcAtom.id) .discarded keccakRcAtom.bytes ∗
    ptsTo (pl.atomAddr cst16_off2570Atom.id) .discarded cst16_off2570Atom.bytes ∗
    ptsTo (pl.atomAddr cst16_off2590Atom.id) .discarded cst16_off2590Atom.bytes ∗
    ptsTo (pl.atomAddr cst16_off2580Atom.id) .discarded cst16_off2580Atom.bytes
  have hAlloca0 : allocaRes mlkemV5KyberEnc_l1.allocas ab ⊢ ptsToUninit (ab 0) 32992 := by
    have hAl : mlkemV5KyberEnc_l1.allocas = [{ size := 32992, align := 16 }] := rfl
    rw [hAl]; dsimp only [allocaRes, allocaResAux]
    exact AtomSep.Entails.trans (by sep_perm) (sepConj_elim_left _ _)
  refine AtomSep.Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hAlloca0))) ?_
  refine AtomSep.Entails.trans (Q := msMemInterp ctx msInitMemB0 ∗ Frame) ?_ ?_
  · dsimp only [msInitMemB0, msMemInterp, msRegionInterp, ctx]; simp only [BitVec.add_zero]
    refine AtomSep.Entails.trans (Q := (ptsToUninit (ab 0) 32992 ∗ ptsTo pkPtr dqPk pkBs ∗
        ptsTo coinsPtr dqCoins coinsBs ∗ ptsTo (pl.atomAddr cst16_off2540Atom.id) .discarded cst16_off2540Atom.bytes) ∗ Frame)
      (by dsimp only [Frame]; sep_perm) (sepConj_mono_left _ (sepConj_mono_right _ ?_))
    refine sepConj_mono (pure_sepConj_intro_left hpk_len (AtomSep.Entails.refl _))
      (sepConj_mono (pure_sepConj_intro_left hcoins_len (AtomSep.Entails.refl _))
        (AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_left _ (pure_sepConj_intro_left (by decide) (AtomSep.Entails.refl _)))))
  have hMain : msMemInterp ctx msInitMemB0 ⊢
      Frame -∗ wpP (kyberEncDivEnvCtx pl) ab 0 [.int .w64 sretPtr, .int .w64 pkPtr, .int .w64 coinsPtr] := by
    have hStepJ := wpPStep_frame_wand Frame (fun b' vs' => wpBlockPartial_fold arm64V4Arch .erased
      (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } mlkemV5KyberEnc_l1 ab _ _ _ b' vs')
    refine msRunFast_sound pl ctx ab msRawRet1Trie msRawRet1Trie_sound _ hStepJ rfl hSymCtx 5 30 0
      (sargs := [.ptr 3 0#64, .ptr 1 0#64, .ptr 2 0#64])
      (.cons (by simp [MSVal.Matches, ctx]) (.cons (by simp [MSVal.Matches, ctx]) (.cons (by simp [MSVal.Matches, ctx]) .nil)))
      ms_b0_to_b5_ok fun args5 hArgs5 =>
      msRunFast_sound pl ctx ab msRawRet1Trie msRawRet1Trie_sound _ hStepJ rfl hSymCtx 7 25 5 hArgs5 ms_b5_to_b7_ok fun args7 hArgs7 =>
      msRunFast_sound pl ctx ab msRawRet1Trie msRawRet1Trie_sound _ hStepJ rfl hSymCtx 9 25 7 hArgs7 ms_b7_to_b9_ok fun args9 hArgs9 =>
      msRunFast_sound pl ctx ab msRawRet1Trie msRawRet1Trie_sound _ hStepJ rfl hSymCtx 11 25 9 hArgs9 ms_b9_to_b11_ok fun args11 hArgs11 => ?_
    refine sepImp_intro (AtomSep.Entails.trans ?_ (wpBlockPartial_fold arm64V4Arch .erased (kyberEncDivEnvCtx pl)
      { tlsBase := 0#64 } mlkemV5KyberEnc_l1 ab _ _ _ 11 args11))
    dsimp only [wpBlockStep]; rw [kdivBlk11_eq]
    let kTerm11 : List Val → SepProp := fun envEnd =>
      wpTerm arm64V4Arch .erased (kyberEncDivEnvCtx pl) 11 (wpP (kyberEncDivEnvCtx pl) ab)
        (fun _ => |==> (allocaRes mlkemV5KyberEnc_l1.allocas ab ∗ ⌜False⌝))
        (fun _ => |==> (allocaRes mlkemV5KyberEnc_l1.allocas ab ∗ ⌜False⌝)) kdivBlk11.term envEnd
    change (msMemInterp ctx msB0ToB11Mem ∗ Frame) ⊢ emp ∗ wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl)
      { tlsBase := 0#64 } ab (fun _ _ => False) kdivBlk11.ops args11.reverse kTerm11
    rw [emp_sepConj, show kdivBlk11.ops = kdivBlk11.ops.take 11 ++ kdivBlk11.ops.drop 11 from (List.take_append_drop 11 _).symm,
      ProofLib.V4.wpOps_append arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False)]
    obtain ⟨fe11, hStep11, hFe11⟩ := ms_b11_take11_step
    refine AtomSep.Entails.trans (Q := Frame ∗ msMemInterp ctx msB0ToB11Mem) (by sep_perm)
      (AtomSep.Entails.trans (sepConj_mono_right _ (msStepOpsFast_sound pl ctx ab .empty (fun _ h => by cases h) rfl hSymCtx (kdivBlk11.ops.take 11)
        (fe' := fe11) (mem' := msB11Pre11Res.2) (by rw [ChunkEnv.equiv_ofArgs]; exact forall2_reverse hArgs11) hStep11
        (k := fun env11 => Frame -∗ wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab
          (fun _ _ => False) (kdivBlk11.ops.drop 11) env11 kTerm11) ?_)) ?_)
    · intro env11 hEnv11
      rw [hFe11] at hEnv11
      change List.Forall₂ (MSVal.Matches ctx.bases) msB11Pre11Res.1 env11 at hEnv11
      refine sepImp_intro (AtomSep.Entails.trans (sepConj_mono_left _ (msMem_partition_b0 ctx msB11Pre11Res.2)) ?_)
      have hDrop11 : kdivBlk11.ops.drop 11 =
          [.pure (.const .w64 0x600#64) [], .pure (.bin .add .w64) [15, 0]] ++ (.load .w128 0 :: kdivBlk11.ops.drop 14) := rfl
      rw [hDrop11]; dsimp only [List.cons_append, List.nil_append]
      refine wpOps_cons_pure_erased (wpOps_cons_pure_erased ?_)
      let b0Pre : List MSRegion := [.uninit 0 0 8, .rw 0 8 136 [(0, .ptr 3 0#64)], .uninit 0 144 80]
      let b0Mid : MSRegion := .rw 0 224 16 [(0, .val (.int .w64 0#64)), (8, .ptr 0 29160#64)]
      let b0Post : List MSRegion :=
        [.uninit 0 240 2224, .rw 0 2464 656 [], .uninit 0 3120 1200,
         .rw 0 4320 8 [(0, .val (.int .w64 0#64))], .uninit 0 4328 4088,
         .rw 0 8416 8 [(0, .val (.int .w64 0#64))], .uninit 0 8424 4088,
         .rw 0 12512 8 [(0, .val (.int .w64 0#64))], .uninit 0 12520 360,
         .rw 0 12880 10272 [(10240, .val (.int .w64 0#64)), (10248, .val (.int .w64 0#64)),
                            (10256, .val (.int .w64 0#64)), (10264, .val (.int .w64 0#64))],
         .uninit 0 23152 1648, .rw 0 24800 8 [(0, .val (.int .w64 0#64))], .uninit 0 24808 4088,
         .rw 0 28896 32 [(0, .ptr 0 2480#64), (8, .val (.int .w64 64#64)),
                         (16, .ptr 0 2480#64), (24, .val (.int .w64 64#64))],
         .uninit 0 28928 4016, .rw 0 32944 32 [], .uninit 0 32976 16]
      have hB0Split : (msB11Pre11Res.2.filter fun | .rw 0 _ _ _ | .uninit 0 _ _ => true | _ => false) = b0Pre ++ b0Mid :: b0Post := by
        rw [ms_b11_take11_mem]; rfl
      rw [hB0Split, msMemInterp_append]; dsimp only [msMemInterp, msRegionInterp, b0Mid]
      refine AtomSep.Entails.trans (Q := msMemInterp ctx b0Pre ∗ _) (by sep_perm) (msMem_materialize_b0_at_load (ctx := ctx) (ab := ab) (cur := 0) (target := 224)
        rfl (by decide) (by decide) fun sPre hPreLen => ?_)
      simp only [Nat.sub_zero, BitVec.add_zero] at hPreLen ⊢
      refine AtomSep.Entails.trans (Q := msMemInterp ctx b0Post ∗
          ((∃ₛ bs, ⌜bs.length = 16 ∧ MSSlotsMatch ctx.bases bs [(0, .val (.int .w64 0#64)), (8, .ptr 0 29160#64)]⌝ ∗
            ptsTo (ctx.bases 0 + 224#64) .full bs) ∗ ptsTo (ab 0) .full sPre ∗
           msMemInterp ctx (msB11Pre11Res.2.filter fun | .rw 0 _ _ _ | .uninit 0 _ _ => false | _ => true) ∗ Frame))
        (by sep_perm) (msMem_materialize_b0_at_load (ctx := ctx) (ab := ab) (cur := 240) (target := 32992)
          rfl (by decide) (by decide) fun sPost hPostLen => ?_)
      change sPost.length = 32752 at hPostLen
      refine AtomSep.Entails.trans (Q := (∃ₛ bs, ⌜bs.length = 16 ∧ MSSlotsMatch ctx.bases bs [(0, .val (.int .w64 0#64)), (8, .ptr 0 29160#64)]⌝ ∗
          ptsTo (ctx.bases 0 + 224#64) .full bs) ∗ (ptsTo (ab 0) .full sPre ∗ ptsTo (ab 0 + 240#64) .full sPost ∗
          msMemInterp ctx (msB11Pre11Res.2.filter fun | .rw 0 _ _ _ | .uninit 0 _ _ => false | _ => true) ∗ Frame))
        (by sep_perm) (sepExists_sepConj_elim_left fun sMid => ?_)
      refine AtomSep.Entails.trans (Q := ⌜sMid.length = 16 ∧ MSSlotsMatch ctx.bases sMid [(0, .val (.int .w64 0#64)), (8, .ptr 0 29160#64)]⌝ ∗
          (ptsTo (ab 0) .full sPre ∗ ptsTo (ab 0 + 224#64) .full sMid ∗ ptsTo (ab 0 + 240#64) .full sPost) ∗
          (msMemInterp ctx (msB11Pre11Res.2.filter fun | .rw 0 _ _ _ | .uninit 0 _ _ => false | _ => true) ∗ Frame))
        (by dsimp only [ctx]; sep_perm) (pure_sepConj_elim_left fun ⟨hMidLen, hMidSlots⟩ => ?_)
      have hMid232 : (sMid.drop 8).take 8 = leBytes64 (ab 0 + 29160#64) := by
        obtain ⟨_, _, _, hVm, hSl⟩ := hMidSlots (8, .ptr 0 29160#64) (by simp)
        dsimp only [MSVal.Matches, ctx] at hVm; subst hVm; exact hSl
      let stack : List (BitVec 8) := sPre ++ sMid ++ sPost
      have hStackLen : stack.length = 32992 := by simp [stack, hPreLen, hMidLen, hPostLen]
      have hStack232 : (stack.drop 232).take 8 = leBytes64 (ab 0 + 29160#64) := by
        dsimp only [stack]
        rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hPreLen,
          show (232 - 224 : Nat) = 8 from rfl, List.drop_append, List.take_append_of_le_length (by simp [hMidLen])]
        exact hMid232
      have hStackMerge : (ptsTo (ab 0) .full sPre ∗ ptsTo (ab 0 + 224#64) .full sMid ∗ ptsTo (ab 0 + 240#64) .full sPost) ⊢
          ptsTo (ab 0) .full stack := by
        dsimp only [stack]; rw [ptsTo_append (by simp [hPreLen, hMidLen, hPostLen]), ptsTo_append (by simp [hPreLen, hMidLen])]
        simp only [List.length_append, hPreLen, hMidLen]; exact AtomSep.Entails.of_eq (by sep_perm)
      refine AtomSep.Entails.trans (sepConj_mono_left _ hStackMerge) ?_
      have hNonB0 : (msB11Pre11Res.2.filter fun | .rw 0 _ _ _ | .uninit 0 _ _ => false | _ => true) = [.ro 1 0 1568, .ro 2 0 32, .ro 4 0 16] := rfl
      rw [hNonB0]; dsimp only [msMemInterp, msRegionInterp, ctx]; simp only [BitVec.add_zero]
      -- Step ALL of kdivBlk11.ops.drop 13 in ONE MlKemV5SymEngine.stepExtOpsFast call (align0 := true handles .or 11#64!)
      let rhoLo := decodeW128 ((pkBs.drop 1536).take 16)
      let rhoHi := decodeW128 ((pkBs.drop 1552).take 16)
      let bases : Nat → BitVec 64 := fun
        | 0 => ab 0 | 1 => pkPtr | 2 => pl.atomAddr cst16_off2550Atom.id | 3 => pl.atomAddr cst16_off2560Atom.id
        | 4 => pl.atomAddr keccakRcAtom.id | 5 => pl.atomAddr cst16_off2570Atom.id
        | 6 => pl.atomAddr cst16_off2590Atom.id | 7 => pl.atomAddr cst16_off2580Atom.id | _ => 0#64
      let ebufs0 : List ExtBuf := [
        { base := ab 0, len := 32992, readConst := false, slots := [(232, .w64, .ptr 0 29160)] },
        { base := pkPtr, len := 1568, dq := dqPk, readConst := false, slots := [(1536, .w128, .val (.v128 rhoLo)), (1552, .w128, .val (.v128 rhoHi))] },
        { base := pl.atomAddr cst16_off2550Atom.id, len := 16, dq := .discarded, constBytes := some cst16_off2550Atom.bytes },
        { base := pl.atomAddr cst16_off2560Atom.id, len := 16, dq := .discarded, constBytes := some cst16_off2560Atom.bytes },
        { base := pl.atomAddr keccakRcAtom.id, len := 192, dq := .discarded, constBytes := some keccakRcAtom.bytes },
        { base := pl.atomAddr cst16_off2570Atom.id, len := 16, dq := .discarded, constBytes := some cst16_off2570Atom.bytes },
        { base := pl.atomAddr cst16_off2590Atom.id, len := 16, dq := .discarded, constBytes := some cst16_off2590Atom.bytes },
        { base := pl.atomAddr cst16_off2580Atom.id, len := 16, dq := .discarded, constBytes := some cst16_off2580Atom.bytes }
      ]
      let m0 : BufMem := [
        .init (ab 0) .full stack, .init pkPtr dqPk pkBs,
        .init (pl.atomAddr cst16_off2550Atom.id) .discarded cst16_off2550Atom.bytes,
        .init (pl.atomAddr cst16_off2560Atom.id) .discarded cst16_off2560Atom.bytes,
        .init (pl.atomAddr keccakRcAtom.id) .discarded keccakRcAtom.bytes,
        .init (pl.atomAddr cst16_off2570Atom.id) .discarded cst16_off2570Atom.bytes,
        .init (pl.atomAddr cst16_off2590Atom.id) .discarded cst16_off2590Atom.bytes,
        .init (pl.atomAddr cst16_off2580Atom.id) .discarded cst16_off2580Atom.bytes
      ]
      have hBases0 : ∀ i eb, ebufs0[i]? = some eb → eb.base = bases i := by
        intro i eb h; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [ebufs0] at h <;> subst h <;> rfl
      have hSym0 := symMapOfBase_sound (bases := bases) (symAddr := (kyberEncDivEnvCtx pl).symAddr) (f := kdivExtSymBase) (by
        intro s ev hs; match s, hs with
        | 5, hs => simp [kdivExtSymBase] at hs; subst hs; simp [ExtVal.Matches, bases, hRoAddrs.2.1]
        | 6, hs => simp [kdivExtSymBase] at hs; subst hs; simp [ExtVal.Matches, bases, hRoAddrs.2.2.1]
        | 7, hs => simp [kdivExtSymBase] at hs; subst hs; simp [ExtVal.Matches, bases, hRoAddrs.2.2.2.1]
        | 8, hs => simp [kdivExtSymBase] at hs; subst hs; simp [ExtVal.Matches, bases, hRoAddrs.2.2.2.2.1]
        | 9, hs => simp [kdivExtSymBase] at hs; subst hs; simp [ExtVal.Matches, bases, hRoAddrs.2.2.2.2.2.1]
        | 10, hs => simp [kdivExtSymBase] at hs; subst hs; simp [ExtVal.Matches, bases, hRoAddrs.2.2.2.2.2.2]
        | 0, hs | 1, hs | 2, hs | 3, hs | 4, hs | _ + 11, hs => simp [kdivExtSymBase] at hs)
      have hAlloca0' := allocaMapOfBase_sound (bases := bases) (ab := ab) (f := kdivExtAllocaBase) (by
        intro slot ev hs; cases slot with
        | zero => simp [kdivExtAllocaBase] at hs; subst hs; simp [ExtVal.Matches, bases]
        | succ _ => simp [kdivExtAllocaBase] at hs)
      have hMatch0 : ExtBufsMatch bases ebufs0 m0 := by
        refine extBufsMatch_cons (by simpa [hStackLen] using (ExtBuf.Matches.init_slots (bases := bases) (base := ab 0) (dq := .full) (bs := stack)
          (slots := [(232, .w64, .ptr 0 29160)]) (by omega) (fun o w ev hm => by
            simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
            exact ⟨by rw [hStackLen]; decide, by simp [ExtVal.Matches, bases, hStack232, ProofLib.V4.Tactics.val_decodeLE_w64]⟩) false)) ?_
        refine extBufsMatch_cons (by simpa [hpk_len] using (ExtBuf.Matches.init_slots (bases := bases) (base := pkPtr) (dq := dqPk) (bs := pkBs)
          (slots := [(1536, .w128, .val (.v128 rhoLo)), (1552, .w128, .val (.v128 rhoHi))]) (by omega) (fun o w ev hm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · exact ⟨by rw [hpk_len]; decide, by
                dsimp only [ExtVal.Matches]
                rw [← leBytes128_decodeW128 (bs := (pkBs.drop 1536).take 16) (by rw [List.length_take, List.length_drop, hpk_len]; decide),
                  ProofLib.V4.Tactics.val_decodeLE_w128]⟩
            · exact ⟨by rw [hpk_len]; decide, by
                dsimp only [ExtVal.Matches]
                rw [← leBytes128_decodeW128 (bs := (pkBs.drop 1552).take 16) (by rw [List.length_take, List.length_drop, hpk_len]; decide),
                  ProofLib.V4.Tactics.val_decodeLE_w128]⟩) false)) ?_
        exact extBufsMatch_cons (ExtBuf.Matches.init_constBytes (by decide))
          (extBufsMatch_cons (ExtBuf.Matches.init_constBytes (by decide))
          (extBufsMatch_cons (ExtBuf.Matches.init_constBytes (by rw [keccakRcAtom_bytes_len]; decide))
          (extBufsMatch_cons (ExtBuf.Matches.init_constBytes (by decide))
          (extBufsMatch_cons (ExtBuf.Matches.init_constBytes (by decide))
          (extBufsMatch_cons (ExtBuf.Matches.init_constBytes (by decide)) (extBufsMatch_nil bases))))))
      have hEnv11Eq : msB11Pre11Res.1 =
          [.ptr 0 22608#64, .ptr 0 22608#64, .ptr 0 2608#64, .val (.int .w64 512#64),
           .val (.int .w32 512#32), .ptr 0 12880#64, .val (.int .w64 592#64), .ptr 0 2608#64,
           .val (.int .w64 9728#64), .val (.int .w32 9728#32), .ptr 0 12288#64,
           .ptr 0 33056#64, .ptr 0 27080#64, .ptr 0 26816#64, .ptr 1 0#64] := rfl
      rw [hEnv11Eq] at hEnv11
      rcases hEnv11 with _ | ⟨hm0, _ | ⟨hm1, _ | ⟨hm2, _ | ⟨hm3, _ | ⟨hm4, _ | ⟨hm5, _ | ⟨hm6, _ | ⟨hm7,
        _ | ⟨hm8, _ | ⟨hm9, _ | ⟨hm10, _ | ⟨hm11, _ | ⟨hm12, _ | ⟨hm13, _ | ⟨hm14, hNil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      cases hNil
      simp only [MSVal.Matches, ctx, BitVec.add_zero] at hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 hm13 hm14
      subst hm0; subst hm1; subst hm2; subst hm3; subst hm4; subst hm5; subst hm6; subst hm7
      subst hm8; subst hm9; subst hm10; subst hm11; subst hm12; subst hm13; subst hm14
      let senv13 : List ExtVal :=
        [.ptr 1 1536, .val (.int .w64 0x600#64), .ptr 0 22608, .ptr 0 22608, .ptr 0 2608, .val (.int .w64 512#64),
         .val (.int .w32 512#32), .ptr 0 12880, .val (.int .w64 592#64), .ptr 0 2608, .val (.int .w64 9728#64),
         .val (.int .w32 9728#32), .ptr 0 12288, .ptr 0 33056, .ptr 0 27080, .ptr 0 26816, .ptr 1 0]
      let env11C : List Val :=
        [.int .w64 (ab 0 + 22608#64), .int .w64 (ab 0 + 22608#64), .int .w64 (ab 0 + 2608#64),
         .int .w64 512#64, .int .w32 512#32, .int .w64 (ab 0 + 12880#64), .int .w64 592#64,
         .int .w64 (ab 0 + 2608#64), .int .w64 9728#64, .int .w32 9728#32, .int .w64 (ab 0 + 12288#64),
         .int .w64 (ab 0 + 33056#64), .int .w64 (ab 0 + 27080#64), .int .w64 (ab 0 + 26816#64), .int .w64 pkPtr]
      have hEnv13Eq :
          (evalCorePureOp (kyberEncDivEnvCtx pl).symAddr ab 0#64 (.bin .add .w64)
            (envGetList (evalCorePureOp (kyberEncDivEnvCtx pl).symAddr ab 0#64 (.const .w64 0x600#64) (envGetList env11C []) :: env11C) [15, 0]) ::
           evalCorePureOp (kyberEncDivEnvCtx pl).symAddr ab 0#64 (.const .w64 0x600#64) (envGetList env11C []) :: env11C) =
          senv13.map (ExtVal.eval bases) := by
        simp [env11C, senv13, ExtVal.eval, bases, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet]
      have hRwEnv : ∀ {e1 e2 : List Val} {ops : List Op} {P : SepProp} {k : List Val → SepProp},
          e1 = e2 → (P ⊢ wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False) ops e2 k) →
          (P ⊢ wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False) ops e1 k) := by
        intro _ _ _ _ _ h; subst h; exact id
      refine hRwEnv hEnv13Eq ?_
      rw [show (.load .w128 0 :: kdivBlk11.ops.drop 14) = kdivBlk11.ops.drop 13 ++ [] from rfl]
      refine AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic m0 ∗ Kyber1024LoadedCtx pl) ?_ ?_
      · change _ ⊢ (ptsTo (ab 0) .full stack ∗ ptsTo pkPtr dqPk pkBs ∗
            ptsTo (pl.atomAddr cst16_off2550Atom.id) .discarded cst16_off2550Atom.bytes ∗
            ptsTo (pl.atomAddr cst16_off2560Atom.id) .discarded cst16_off2560Atom.bytes ∗
            ptsTo (pl.atomAddr keccakRcAtom.id) .discarded keccakRcAtom.bytes ∗
            ptsTo (pl.atomAddr cst16_off2570Atom.id) .discarded cst16_off2570Atom.bytes ∗
            ptsTo (pl.atomAddr cst16_off2590Atom.id) .discarded cst16_off2590Atom.bytes ∗
            ptsTo (pl.atomAddr cst16_off2580Atom.id) .discarded cst16_off2580Atom.bytes ∗ emp) ∗ Kyber1024LoadedCtx pl
        dsimp only [Frame]
        exact AtomSep.Entails.trans (Q := ((ptsTo (ab 0) .full stack ∗ ptsTo pkPtr dqPk pkBs ∗
            ptsTo (pl.atomAddr cst16_off2550Atom.id) .discarded cst16_off2550Atom.bytes ∗
            ptsTo (pl.atomAddr cst16_off2560Atom.id) .discarded cst16_off2560Atom.bytes ∗
            ptsTo (pl.atomAddr keccakRcAtom.id) .discarded keccakRcAtom.bytes ∗
            ptsTo (pl.atomAddr cst16_off2570Atom.id) .discarded cst16_off2570Atom.bytes ∗
            ptsTo (pl.atomAddr cst16_off2590Atom.id) .discarded cst16_off2590Atom.bytes ∗
            ptsTo (pl.atomAddr cst16_off2580Atom.id) .discarded cst16_off2580Atom.bytes ∗ emp) ∗
            Kyber1024LoadedCtx pl) ∗ (⌜pkBs.length = 1568⌝ ∗ (⌜coinsBs.length = 32⌝ ∗ ptsTo coinsPtr dqCoins coinsBs) ∗
             (⌜cst16_off2540Atom.bytes.length = 16⌝ ∗ ptsTo (pl.atomAddr cst16_off2540Atom.id) .discarded cst16_off2540Atom.bytes) ∗ emp))
          (by sep_perm) (sepConj_elim_left _ _)
      let r13 := (stepExtOpsFast { align0 := true, allowAny := false } (symMapOfBase kdivExtSymBase)
        (allocaMapOfBase kdivExtAllocaBase) (kdivBlk11.ops.drop 13) senv13 ebufs0).getD ([], [])
      have hStep13 : stepExtOpsFast { align0 := true, allowAny := false } (symMapOfBase kdivExtSymBase)
          (allocaMapOfBase kdivExtAllocaBase) (kdivBlk11.ops.drop 13) senv13 ebufs0 = some (r13.1, r13.2) := rfl
      refine wpOps_of_stepExtOpsFast (fun _ => hAlign16) hBases0 hSym0 hAlloca0' rfl rfl hStep13 hMatch0 fun mEnd hMEnd => ?_
      refine wpOps_nil_erased ?_
      dsimp only [kTerm11]; rw [show kdivBlk11.term = .br 13 [50, 86, 49, 97, 66, 96, 95, 47, 43, 45] from rfl]
      refine wpTerm_br_erased ?_
      have hArgs13Eq : envGetList (r13.1.map (ExtVal.eval bases)) [50, 86, 49, 97, 66, 96, 95, 47, 43, 45] =
          kyberDivB13Args pl (ab 0) 0 := by
        have h10 : [50, 86, 49, 97, 66, 96, 95, 47, 43, 45].map (fun i => r13.1[i]?) =
            [some (.val (.int .w64 0#64)), some (.ptr 0 2608), some (.ptr 4 0), some (.ptr 0 26816),
             some (.ptr 0 26827), some (.ptr 0 27080), some (.ptr 0 33056), some (.ptr 0 24768),
             some (.val (.int .w64 256#64)), some (.val (.int .w64 544#64))] := rfl
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h10
        rcases h10 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        simp [kyberDivB13Args, envGetList, envGet, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ExtVal.eval, bases]
      rw [hArgs13Eq]
      have hEbCons : ∃ eb0 ebRest, r13.2 = eb0 :: ebRest ∧ eb0.base = ab 0 ∧ eb0.dq = .full ∧ eb0.len = 32992 ∧
          lookupSlot 144 .w128 eb0.slots = some (.val (.v128 (decodeW128 cst16_off2590Atom.bytes))) ∧
          lookupSlot 160 .w128 eb0.slots = some (.val (.v128 (decodeW128 cst16_off2580Atom.bytes))) ∧
          lookupSlot 176 .w128 eb0.slots = some (.val (.v128 (decodeW128 cst16_off2570Atom.bytes))) ∧
          lookupSlot 192 .w128 eb0.slots = some (.val (.v128 (decodeW128 cst16_off2560Atom.bytes))) ∧
          lookupSlot 216 .w64 eb0.slots = some (.ptr 0 26827) ∧
          lookupSlot 224 .w64 eb0.slots = some (.ptr 0 28907) ∧
          lookupSlot 232 .w64 eb0.slots = some (.ptr 0 29160) ∧
          lookupSlot 272 .w128 eb0.slots = some (.val (.v128 (decodeW128 cst16_off2550Atom.bytes))) ∧
          lookupSlot 288 .w128 eb0.slots = some (.val (.v128 (dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 rhoHi 1)))) ∧
          lookupSlot 304 .w128 eb0.slots = some (.val (.v128 (dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 rhoHi 0)))) ∧
          lookupSlot 320 .w128 eb0.slots = some (.val (.v128 (dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 rhoLo 1)))) ∧
          lookupSlot 336 .w128 eb0.slots = some (.val (.v128 (dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 rhoLo 0)))) :=
        ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rcases hEbCons with ⟨eb0, ebRest, hEbEq, hB0, hDq0, hL0, hc144, hc160, hc176, hc192, hc216, hc224, hc232, hc272, hc288, hc304, hc320, hc336⟩
      rw [hEbEq] at hMEnd
      obtain ⟨c0, mRest, rfl, hMc0, _⟩ := extBufsMatch_cons_elim hMEnd
      rcases hMc0 with ⟨stack', hC0, hLen', hBnd', hConst', hCh', hSl'⟩
      rw [hB0, hDq0] at hC0; rw [hL0] at hLen'; subst hC0
      have hM0' : eb0.Matches bases (.init (ab 0) .full stack') := ⟨stack', by rw [hB0, hDq0], by rw [hL0]; exact hLen', hBnd', hConst', hCh', hSl'⟩
      have hRowInv : RowStackInv232 (ab 0) rhoLo rhoHi stack' :=
        ⟨⟨hLen',
          ((ExtBuf.Matches.get_slot128 hM0' hc144).2).trans (leBytes128_decodeW128 (by decide)),
          ((ExtBuf.Matches.get_slot128 hM0' hc160).2).trans (leBytes128_decodeW128 (by decide)),
          ((ExtBuf.Matches.get_slot128 hM0' hc176).2).trans (leBytes128_decodeW128 (by decide)),
          ((ExtBuf.Matches.get_slot128 hM0' hc192).2).trans (leBytes128_decodeW128 (by decide)),
          by simpa [bases] using extBuf_slot64_ptr_eq (bases := bases) hM0' hc216,
          by simpa [bases] using extBuf_slot64_ptr_eq (bases := bases) hM0' hc224,
          ((ExtBuf.Matches.get_slot128 hM0' hc272).2).trans (leBytes128_decodeW128 (by decide)),
          (ExtBuf.Matches.get_slot128 hM0' hc288).2, (ExtBuf.Matches.get_slot128 hM0' hc304).2,
          (ExtBuf.Matches.get_slot128 hM0' hc320).2, (ExtBuf.Matches.get_slot128 hM0' hc336).2⟩,
         by simpa [bases] using extBuf_slot64_ptr_eq (bases := bases) hM0' hc232⟩
      exact AtomSep.Entails.trans (Q := (Kyber1024LoadedCtx pl ∗ ptsTo (ab 0) .full stack') ∗ interpBufMem arm64V4Arch.logic mRest)
        (by change (ptsTo (ab 0) .full stack' ∗ interpBufMem arm64V4Arch.logic mRest) ∗ Kyber1024LoadedCtx pl ⊢ _; sep_perm)
        (AtomSep.Entails.trans (sepConj_elim_left _ _) (hCont stack' hRowInv))
    · refine AtomSep.Entails.trans (wpOps_frame_l arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab
        (fun _ _ => False) (arm64WpSyscall_frame_l .erased { tlsBase := 0#64 } _) Frame (kdivBlk11.ops.take 11) args11.reverse _) ?_
      exact wpOps_mono arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ h => h) _ _
        (fun _ => AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_comm _ _)) (sepImp_elim (AtomSep.Entails.refl _)))
  exact AtomSep.Entails.trans (sepConj_mono_left _ hMain) (sepImp_elim (AtomSep.Entails.refl _))
end

private def kdivBlk12 : V4Block := mlkemV5KyberEnc_l1.blocks[12]!

private theorem kdivBlk12_eq : mlkemV5KyberEnc_l1.blocks[12]? = some kdivBlk12 := rfl

private theorem kyberEncDiv_b12_step_ok {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {rhoLo rhoHi : BitVec 128} {stack : List (BitVec 8)} {row : Nat} {F : SepProp}
    (hRow : row < 4) (hInv : RowStackInv (ab 0) rhoLo rhoHi stack)
    (hCont : (ptsTo (ab 0) .full stack ∗ F) ⊢ wpP (kyberEncDivEnvCtx pl) ab 13 (kyberDivB13Args pl (ab 0) row)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ wpP (kyberEncDivEnvCtx pl) ab 12 (kyberDivB12Args pl (ab 0) row) := by
  refine AtomSep.Entails.trans ?_ (wpBlockPartial_fold arm64V4Arch .erased (kyberEncDivEnvCtx pl)
    { tlsBase := 0#64 } mlkemV5KyberEnc_l1 ab _ _ _ 12 (kyberDivB12Args pl (ab 0) row))
  dsimp only [wpBlockStep]; rw [kdivBlk12_eq]
  change (ptsTo (ab 0) .full stack ∗ F) ⊢ emp ∗ wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl)
    { tlsBase := 0#64 } ab (fun _ _ => False) kdivBlk12.ops (kyberDivB12Args pl (ab 0) row).reverse _
  rw [emp_sepConj, show kdivBlk12.ops = kdivBlk12.ops ++ [] from (List.append_nil _).symm]
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | 1 => pl.atomAddr keccakRcAtom.id | _ => 0#64
  let ebufs : List ExtBuf := [{ base := ab 0, len := 32992, constBytes := some stack, readConst := false, slots := [(216, .w64, .ptr 0 26827)] }]
  let senv0 (r : Nat) : List ExtVal :=
    [.val (.int .w64 544#64), .ptr 0 24768, .ptr 0 33056, .ptr 0 27080, .ptr 1 0, .ptr 0 2608, .val (.int .w64 (BitVec.ofNat 64 r))]
  rw [show (kyberDivB12Args pl (ab 0) row).reverse = (senv0 row).map (ExtVal.eval bases) by simp [kyberDivB12Args, senv0, ExtVal.eval, bases]]
  have hBases : ∀ i eb, ebufs[i]? = some eb → eb.base = bases i := by intro i eb h; rcases i with _ | _ <;> simp [ebufs] at h; subst h; rfl
  have hAlloca := allocaMapOfBase_sound (bases := bases) (ab := ab) (f := kdivExtAllocaBase) (by
    intro slot ev h; cases slot with | zero => simp [kdivExtAllocaBase] at h; subst h; simp [ExtVal.Matches, bases] | succ _ => simp [kdivExtAllocaBase] at h)
  have hMatch : ExtBufsMatch bases ebufs [.init (ab 0) .full stack] :=
    extBufsMatch_cons (by simpa [hInv.1] using (ExtBuf.Matches.init_slots (bases := bases) (base := ab 0) (dq := .full) (bs := stack)
      (slots := [(216, .w64, .ptr 0 26827)]) (by rw [hInv.1]; decide) (fun o w ev hm => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
        exact ⟨by rw [hInv.1]; decide, by simp [ExtVal.Matches, bases, hInv.2.2.2.2.2.1, ProofLib.V4.Tactics.val_decodeLE_w64]⟩) true)) (extBufsMatch_nil bases)
  have hStepB12 : ∃ se12, stepExtOpsFast { align0 := false, allowAny := false } (fun _ _ => none) (allocaMapOfBase kdivExtAllocaBase)
      kdivBlk12.ops (senv0 row) ebufs = some (se12, ebufs) ∧
      extEnvAllExact se12 = true ∧ se12[6]? = some (.val (.bool false)) ∧
      [20, 19, 18, 0, 12, 17, 16, 15, 2, 14].map (fun i => se12[i]?) =
        [some (.val (.int .w64 (BitVec.ofNat 64 row))), some (.ptr 0 2608), some (.ptr 1 0), some (.ptr 0 26816),
         some (.ptr 0 26827), some (.ptr 0 27080), some (.ptr 0 33056), some (.ptr 0 24768),
         some (.val (.int .w64 256#64)), some (.val (.int .w64 544#64))] := by
    interval_cases row <;> exact ⟨_, rfl, rfl, rfl, rfl⟩
  rcases hStepB12 with ⟨se12, hSe12, hEx12, hCond6, hOut13⟩
  refine AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗ F)
    (by rw [interpBufMem_singleton_init]; exact AtomSep.Entails.refl _)
    (wpOps_of_stepExtOpsFast (fun h => by cases h) hBases (fun _ _ _ h => by cases h) hAlloca
      (by interval_cases row <;> rfl) hEx12 hSe12 hMatch fun m' hM' => ?_)
  refine wpOps_nil_erased ?_
  rw [show kdivBlk12.term = .condBr 6 161 [0, 16] 13 [20, 19, 18, 0, 12, 17, 16, 15, 2, 14] from rfl]
  refine wpTerm_condBr_false_erased (by simp [envGet, hCond6, ExtVal.eval, Val.asBool]) ?_
  have hArgs13 : envGetList (se12.map (ExtVal.eval bases)) [20, 19, 18, 0, 12, 17, 16, 15, 2, 14] = kyberDivB13Args pl (ab 0) row := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hOut13
    rcases hOut13 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    simp [kyberDivB13Args, envGetList, envGet, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ExtVal.eval, bases]
  rw [hArgs13]
  obtain ⟨c0, mR, rfl, hMc0, hMR⟩ := extBufsMatch_cons_elim hM'
  have hMRnil := extBufsMatch_nil_elim hMR; subst hMRnil
  rcases hMc0 with ⟨bs', rfl, hLen', _, hConst', _, _⟩
  dsimp only [ebufs] at hLen'
  have hEqStack : bs' = stack := by
    have h := hConst' stack 0 32992 rfl rfl
    simpa [List.take_of_length_le (Nat.le_of_eq hLen'), List.take_of_length_le (Nat.le_of_eq hInv.1)] using h
  subst hEqStack; rw [interpBufMem_singleton_init]; exact hCont

private def msInitMemB152 : List MSRegion :=
  [.rw 0 144 16 [(0, .val (.int .w64 0#64)), (8, .val (.int .w64 4#64))], .rw 0 352 32640 []]

private def msB152Sargs (row : Nat) : List MSVal :=
  [.val (.int .w64 (BitVec.ofNat 64 (row + 1))), .ptr 0 2608#64, .val (.int .w64 (BitVec.ofNat 64 row)),
   .ptr 7 0#64, .ptr 0 27080#64, .ptr 0 33056#64, .ptr 0 24768#64, .val (.int .w64 544#64)]

private def msB12Sargs (row : Nat) : List MSVal :=
  [.val (.int .w64 (BitVec.ofNat 64 row)), .ptr 0 2608#64, .ptr 7 0#64,
   .ptr 0 27080#64, .ptr 0 33056#64, .ptr 0 24768#64, .val (.int .w64 544#64)]

private def msCheckB152Res (row : Nat) (res : Option (List MSVal × List MSRegion)) : Bool :=
  match res with
  | some (sargs', [.rw 0 144 16 s144, .rw 0 352 32640 _]) =>
      msValListBeq sargs' (msB12Sargs (row + 1)) &&
      optMsValBeq (lookupNat s144 0) (some (.val (.int .w64 0#64))) &&
      optMsValBeq (lookupNat s144 8) (some (.val (.int .w64 4#64)))
  | _ => false

private theorem msCheckB152Res_spec {row : Nat} {res : Option (List MSVal × List MSRegion)}
    (h : msCheckB152Res row res = true) :
    ∃ s144 s352,
      res = some (msB12Sargs (row + 1), [.rw 0 144 16 s144, .rw 0 352 32640 s352]) ∧
      lookupNat s144 0 = some (.val (.int .w64 0#64)) ∧
      lookupNat s144 8 = some (.val (.int .w64 4#64)) := by
  unfold msCheckB152Res at h; split at h
  · simp only [Bool.and_eq_true, msValListBeq_iff, optMsValBeq_iff] at h
    obtain ⟨⟨rfl, h0⟩, h8⟩ := h
    exact ⟨_, _, rfl, h0, h8⟩
  · cases h

private def msCheckB152Out (row : Nat) : Bool :=
  msCheckB152Res row (msRunFast kyberEncBlocksTree msRawRet1Trie 12 100 152 (msB152Sargs row) msInitMemB152)

private theorem msCheckB152Out_all :
    msCheckB152Out 0 = true ∧ msCheckB152Out 1 = true ∧ msCheckB152Out 2 = true ∧ msCheckB152Out 3 = true :=
  have hAll : (let bt := kyberEncBlocksTree; let rt := msRawRet1Trie
      msCheckB152Res 0 (msRunFast bt rt 12 100 152 (msB152Sargs 0) msInitMemB152) &&
      msCheckB152Res 1 (msRunFast bt rt 12 100 152 (msB152Sargs 1) msInitMemB152) &&
      msCheckB152Res 2 (msRunFast bt rt 12 100 152 (msB152Sargs 2) msInitMemB152) &&
      msCheckB152Res 3 (msRunFast bt rt 12 100 152 (msB152Sargs 3) msInitMemB152)) = true := by
    decide +kernel
  by
    dsimp only [] at hAll
    simp only [Bool.and_eq_true] at hAll
    exact ⟨hAll.1.1.1, hAll.1.1.2, hAll.1.2, hAll.2⟩

private theorem cst2590_eq_2u64 : cst16_off2590Atom.bytes = leBytes64 0#64 ++ leBytes64 4#64 := by decide

private theorem kyberEncDiv_rowEpilogue_ok {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {rhoLo rhoHi : BitVec 128} {stack : List (BitVec 8)} {row : Nat} {F : SepProp}
    (hRow : row < 4) (hInv232 : RowStackInv232 (ab 0) rhoLo rhoHi stack)
    (hCont : ∀ stack' : List (BitVec 8), RowStackInv232 (ab 0) rhoLo rhoHi stack' →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢ wpP (kyberEncDivEnvCtx pl) ab 12 (kyberDivB12Args pl (ab 0) (row + 1))) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ wpP (kyberEncDivEnvCtx pl) ab 152 (kyberDivB152Args pl (ab 0) row) := by
  have hInv := hInv232.1
  let ctx : MSCtx := {
    bases := fun
      | 0 => ab 0 | 4 => pl.atomAddr cst16_off2540Atom.id | 5 => pl.atomAddr cst16_off2550Atom.id
      | 6 => pl.atomAddr cst16_off2560Atom.id | 7 => pl.atomAddr keccakRcAtom.id
      | 8 => pl.atomAddr cst16_off2570Atom.id | 9 => pl.atomAddr cst16_off2590Atom.id
      | 10 => pl.atomAddr cst16_off2580Atom.id | _ => 0#64
    roDq := fun _ => .discarded
    roBytes := fun _ => []
  }
  have hSymCtx := msSymCtx_ok pl ctx.bases rfl rfl rfl rfl rfl rfl rfl
  have hChk : msCheckB152Out row = true := by
    interval_cases row; exact msCheckB152Out_all.1; exact msCheckB152Out_all.2.1; exact msCheckB152Out_all.2.2.1; exact msCheckB152Out_all.2.2.2
  obtain ⟨s144, s352, hRunF, hLk0, hLk8⟩ := msCheckB152Res_spec hChk
  let s0 := stack.take 144; let s1 := (stack.drop 144).take 16; let s2 := (stack.drop 160).take 192; let s3 := stack.drop 352
  have hL0 : s0.length = 144 := by simp [s0, hInv.1]
  have hL1 : s1.length = 16 := by simp [s1, hInv.1]
  have hL2 : s2.length = 192 := by simp [s2, hInv.1]
  have hL3 : s3.length = 32640 := by simp [s3, hInv.1]
  have hStEq : stack = s0 ++ s1 ++ s2 ++ s3 := by
    dsimp only [s0, s1, s2, s3]
    rw [List.append_assoc, List.append_assoc, show (352 : Nat) = 160 + 192 from rfl, ← List.drop_drop, List.take_append_drop,
      show (160 : Nat) = 144 + 16 from rfl, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  let F' := ptsTo (ab 0) .full s0 ∗ ptsTo (ab 0 + 160#64) .full s2 ∗ F
  have hPtsSplit : ptsTo (ab 0) .full stack ⊢
      ptsTo (ab 0) .full s0 ∗ ptsTo (ab 0 + 144#64) .full s1 ∗ ptsTo (ab 0 + 160#64) .full s2 ∗ ptsTo (ab 0 + 352#64) .full s3 := by
    rw [hStEq, ptsTo_append (by simp [hL0, hL1, hL2, hL3]), ptsTo_append (by simp [hL0, hL1, hL2]), ptsTo_append (by simp [hL0, hL1])]
    simp only [List.length_append, hL0, hL1, hL2]; exact AtomSep.Entails.of_eq (by sep_perm)
  refine AtomSep.Entails.trans (sepConj_mono_left _ hPtsSplit) (AtomSep.Entails.trans (Q := msMemInterp ctx msInitMemB152 ∗ F') ?_ ?_)
  · refine AtomSep.Entails.trans (Q := (ptsTo (ab 0 + 144#64) .full s1 ∗ ptsTo (ab 0 + 352#64) .full s3) ∗ F') (by dsimp only [F']; sep_perm)
      (sepConj_mono_left _ (AtomSep.Entails.trans (Q := ptsTo (ab 0 + 144#64) .full s1 ∗ (ptsTo (ab 0 + 352#64) .full s3 ∗ emp)) (by sep_perm) ?_))
    dsimp only [msInitMemB152, msMemInterp]
    refine sepConj_mono (msRw_intro (ctx := ctx) (b := 0) (off := 144) (len := 16) s1 hL1 fun p hp => ?_)
      (sepConj_mono_left _ (msRw_intro (ctx := ctx) (b := 0) (off := 352) (len := 32640) (slots := []) s3 hL3 fun _ h => by simp at h))
    have hS1 : s1 = leBytes64 0#64 ++ leBytes64 4#64 := by dsimp only [s1]; rw [hInv.2.1, cst2590_eq_2u64]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by omega, rfl, _, rfl, by rw [hS1]; rfl⟩
  have hMain := msRunFast_sound pl ctx ab msRawRet1Trie msRawRet1Trie_sound (fun b vs => F' -∗ wpP (kyberEncDivEnvCtx pl) ab b vs)
    (wpPStep_frame_wand F' (fun b' vs' => wpBlockPartial_fold arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } mlkemV5KyberEnc_l1 ab _ _ _ b' vs'))
    rfl hSymCtx 12 100 152 (args := kyberDivB152Args pl (ab 0) row)
    (by simp [kyberDivB152Args, msB152Sargs, MSVal.Matches, ctx])
    hRunF fun args12 hArgs12 => by
      rcases hArgs12 with _ | ⟨ha0, _ | ⟨ha1, _ | ⟨ha2, _ | ⟨ha3, _ | ⟨ha4, _ | ⟨ha5, _ | ⟨ha6, hN⟩⟩⟩⟩⟩⟩⟩; cases hN
      dsimp only [MSVal.Matches, ctx] at ha0 ha1 ha2 ha3 ha4 ha5 ha6; simp only [BitVec.add_zero] at ha2
      subst ha0; subst ha1; subst ha2; subst ha3; subst ha4; subst ha5; subst ha6
      refine sepImp_intro ?_; dsimp only [msMemInterp, msRegionInterp, ctx]
      refine AtomSep.Entails.trans (Q := (∃ₛ bs144, ⌜bs144.length = 16 ∧ MSSlotsMatch ctx.bases bs144 s144⌝ ∗ ptsTo (ab 0 + 144#64) .full bs144) ∗
          ((∃ₛ bs352, ⌜bs352.length = 32640 ∧ MSSlotsMatch ctx.bases bs352 s352⌝ ∗ ptsTo (ab 0 + 352#64) .full bs352) ∗ F')) (by sep_perm)
        (sepExists_sepConj_elim_left fun bs144 => AtomSep.Entails.trans (Q := (∃ₛ bs352, ⌜bs352.length = 32640 ∧ MSSlotsMatch ctx.bases bs352 s352⌝ ∗ ptsTo (ab 0 + 352#64) .full bs352) ∗
            ((⌜bs144.length = 16 ∧ MSSlotsMatch ctx.bases bs144 s144⌝ ∗ ptsTo (ab 0 + 144#64) .full bs144) ∗ F')) (by sep_perm) (sepExists_sepConj_elim_left fun bs352 => ?_))
      refine AtomSep.Entails.trans (Q := ⌜bs144.length = 16 ∧ MSSlotsMatch ctx.bases bs144 s144⌝ ∗
          ⌜bs352.length = 32640 ∧ MSSlotsMatch ctx.bases bs352 s352⌝ ∗
          (ptsTo (ab 0) .full s0 ∗ ptsTo (ab 0 + 144#64) .full bs144 ∗ ptsTo (ab 0 + 160#64) .full s2 ∗ ptsTo (ab 0 + 352#64) .full bs352) ∗ F)
        (by dsimp only [F']; sep_perm) (pure_sepConj_elim_left fun ⟨hL144, hSl144⟩ => pure_sepConj_elim_left fun ⟨hL352, _⟩ => ?_)
      have hEq144 : bs144 = cst16_off2590Atom.bytes := by
        obtain ⟨_, _, _, hm0, hs0⟩ := hSl144 (0, _) (lookupNat_mem hLk0)
        obtain ⟨_, _, _, hm8, hs8⟩ := hSl144 (8, _) (lookupNat_mem hLk8)
        dsimp only [MSVal.Matches] at hm0 hm8; subst hm0; subst hm8
        rw [cst2590_eq_2u64, show bs144 = (bs144.drop 0).take 8 ++ (bs144.drop 8).take 8 by
          rw [List.drop_zero, show (bs144.drop 8).take 8 = bs144.drop 8 from List.take_of_length_le (by simp [hL144])]; exact (List.take_append_drop 8 bs144).symm]
        exact congrArg₂ (· ++ ·) hs0 hs8
      let stack' := s0 ++ bs144 ++ s2 ++ bs352
      have hMerge : (ptsTo (ab 0) .full s0 ∗ ptsTo (ab 0 + 144#64) .full bs144 ∗ ptsTo (ab 0 + 160#64) .full s2 ∗ ptsTo (ab 0 + 352#64) .full bs352) ⊢
          ptsTo (ab 0) .full stack' := by
        dsimp only [stack']; rw [ptsTo_append (by simp [hL0, hL144, hL2, hL352]), ptsTo_append (by simp [hL0, hL144, hL2]), ptsTo_append (by simp [hL0, hL144])]
        simp only [List.length_append, hL0, hL144, hL2]; exact AtomSep.Entails.of_eq (by sep_perm)
      have hPre352 : stack'.take 352 = stack.take 352 := by
        have hS1eq : s1 = bs144 := by rw [hEq144]; exact hInv.2.1
        dsimp only [stack']; rw [hStEq, ← hS1eq, List.take_append_of_le_length (l₁ := s0 ++ s1 ++ s2) (by simp [hL0, hL1, hL2]),
          List.take_append_of_le_length (l₁ := s0 ++ s1 ++ s2) (by simp [hL0, hL1, hL2])]
      have hSlEq : ∀ off len, off + len ≤ 352 → (stack'.drop off).take len = (stack.drop off).take len := fun off len hB => by
        rw [show (stack'.drop off).take len = ((stack'.take 352).drop off).take len by rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)],
          show (stack.drop off).take len = ((stack.take 352).drop off).take len by rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)], hPre352]
      refine AtomSep.Entails.trans (sepConj_mono_left _ hMerge) (hCont stack' ⟨⟨by simp [stack', hL0, hL144, hL2, hL352],
        (hSlEq 144 16 (by decide)).trans hInv.2.1, (hSlEq 160 16 (by decide)).trans hInv.2.2.1,
        (hSlEq 176 16 (by decide)).trans hInv.2.2.2.1, (hSlEq 192 16 (by decide)).trans hInv.2.2.2.2.1,
        (hSlEq 216 8 (by decide)).trans hInv.2.2.2.2.2.1, (hSlEq 224 8 (by decide)).trans hInv.2.2.2.2.2.2.1,
        (hSlEq 272 16 (by decide)).trans hInv.2.2.2.2.2.2.2.1, (hSlEq 288 16 (by decide)).trans hInv.2.2.2.2.2.2.2.2.1,
        (hSlEq 304 16 (by decide)).trans hInv.2.2.2.2.2.2.2.2.2.1, (hSlEq 320 16 (by decide)).trans hInv.2.2.2.2.2.2.2.2.2.2.1,
        (hSlEq 336 16 (by decide)).trans hInv.2.2.2.2.2.2.2.2.2.2.2⟩, (hSlEq 232 8 (by decide)).trans hInv232.2⟩)
  exact AtomSep.Entails.trans (sepConj_mono_left _ hMain) (sepImp_elim (AtomSep.Entails.refl _))


/-! ## Section 3E: Verified `KeccakLoopCfg` Specs (`K1..K8`) via `MlKemV5RejKeccak` -/

private theorem kDivLt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := by
  simpa [Nat.blt] using h

private def kdivK1Ext : KeccakLoopCfg := {
  params := [.rcOff, .pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .lane 0, .pass 6, .pass 7, .pass 8, .lane 3, .lane 19, .lane 22, .lane 13, .lane 9, .lane 8, .lane 15, .lane 4, .lane 14, .lane 23, .lane 5, .lane 24, .lane 10, .lane 11, .lane 6, .lane 1, .lane 20, .lane 18, .lane 12, .lane 21, .lane 2, .lane 17, .lane 16],
  slots := [(1680, some 7, some 7), (2096, none, some 3), (1712, none, none), (1728, none, none), (1696, none, none), (1600, none, none), (1584, none, none), (2464, none, none), (1552, none, some 1), (1568, none, some 2)],
  exitArgs := [.pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .lane 0, .pass 6, .pass 7, .pass 8, .lane 19, .lane 22, .lane 13, .lane 9, .lane 8, .lane 15, .lane 4, .lane 14, .lane 23, .lane 5, .lane 24, .lane 10, .lane 11, .lane 6, .lane 20, .lane 18, .lane 12, .lane 21, .lane 17, .lane 16] }

private def kdivK2Ext : KeccakLoopCfg := {
  params := [.rcOff, .pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .lane 0, .pass 7, .pass 8, .lane 3, .lane 8, .lane 18, .lane 14, .lane 11, .lane 10, .lane 19, .lane 24, .lane 5, .lane 6, .lane 1, .lane 15, .lane 13, .lane 21, .lane 2, .lane 16, .lane 12, .lane 22, .lane 17, .lane 20, .lane 23],
  slots := [(1504, some 7, some 7), (1520, none, none), (1664, none, none), (1536, some 9, some 9), (2064, none, none), (1920, some 4, some 4), (1648, none, none), (2368, none, none), (2464, none, none), (1488, none, some 1)],
  exitArgs := [.pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .lane 0, .pass 7, .pass 8, .lane 3, .lane 8, .lane 18, .lane 14, .lane 11, .lane 10, .lane 19, .lane 24, .lane 5, .lane 6, .lane 15, .lane 13, .lane 21, .lane 2, .lane 16, .lane 12, .lane 22, .lane 17, .lane 20, .lane 23] }

private def kdivK3Ext : KeccakLoopCfg := {
  params := [.rcOff, .pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .lane 1, .lane 19, .pass 7, .pass 8, .lane 2, .lane 8, .lane 9, .lane 15, .lane 14, .lane 17, .lane 0, .lane 13, .lane 24, .lane 22, .lane 10, .lane 6, .lane 20, .lane 16, .lane 11, .lane 21, .lane 7, .lane 12, .lane 3, .lane 18, .lane 23, .lane 5],
  slots := [(1456, none, none), (1472, none, none), (1360, none, none), (1632, some 4, some 4), (2400, none, none), (1344, none, none), (2080, none, none), (2464, none, none), (1312, none, some 2), (1296, none, some 1), (1328, none, some 3)],
  exitArgs := [.pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .lane 1, .lane 19, .pass 7, .pass 8, .lane 2, .lane 8, .lane 9, .lane 15, .lane 14, .lane 17, .lane 0, .lane 13, .lane 24, .lane 22, .lane 10, .lane 6, .lane 20, .lane 16, .lane 11, .lane 21, .lane 7, .lane 12, .lane 3, .lane 18, .lane 23, .lane 5] }

private def kdivK4Ext : KeccakLoopCfg := {
  params := [.rcOff, .pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .lane 0, .pass 7, .pass 8, .lane 2, .lane 1, .lane 9, .lane 10, .lane 14, .lane 17, .lane 6, .lane 13, .lane 24, .lane 22, .lane 18, .lane 7, .lane 4, .lane 12, .lane 16, .lane 19, .lane 21, .lane 20, .lane 8, .lane 15, .lane 3, .lane 11, .lane 23, .lane 5],
  slots := [(2384, none, some 3), (1824, none, none), (1888, none, none), (2400, none, none), (1872, none, none), (2080, none, none), (2352, none, none), (1856, none, none), (2416, none, none), (2432, none, none), (2448, none, some 2), (1760, none, some 5), (2464, none, some 4), (1840, none, some 6)],
  exitArgs := [.pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .lane 0, .pass 7, .pass 8, .lane 1, .lane 9, .lane 10, .lane 14, .lane 17, .lane 13, .lane 24, .lane 22, .lane 18, .lane 7, .lane 12, .lane 16, .lane 19, .lane 21, .lane 20, .lane 8, .lane 15, .lane 11, .lane 23] }

private def kdivK5Ext : KeccakLoopCfg := {
  params := [.rcOff, .pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7, .pass 8, .lane 2, .lane 7, .lane 12, .lane 11, .lane 0, .lane 1, .lane 19, .lane 16, .lane 22, .lane 6, .lane 21, .lane 13, .lane 23, .lane 18, .lane 17, .lane 10, .lane 20, .lane 15, .lane 14, .lane 24, .lane 5],
  slots := [(2000, some 9, some 9), (1424, none, none), (1616, some 3, some 3), (1440, none, none), (1904, some 8, some 8), (1376, none, none), (2032, some 4, some 4), (1392, none, none), (1408, none, none), (2416, none, none), (2432, none, none), (2368, none, none), (1280, none, some 1)],
  exitArgs := [.pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7, .pass 8, .lane 2, .lane 7, .lane 12, .lane 11, .lane 0, .lane 1, .lane 19, .lane 16, .lane 22, .lane 6, .lane 21, .lane 13, .lane 23, .lane 18, .lane 17, .lane 10, .lane 20, .lane 15, .lane 14, .lane 24, .lane 5] }

private def kdivK6Ext : KeccakLoopCfg := {
  params := [.rcOff, .pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .lane 9, .lane 0, .lane 17, .pass 7, .pass 8, .lane 1, .lane 14, .lane 8, .lane 2, .lane 10, .lane 11, .lane 21, .lane 18, .lane 23, .lane 19, .lane 20, .lane 22, .lane 24, .lane 16],
  slots := [(2320, some 6, some 6), (1968, some 7, some 7), (1792, some 12, some 12), (1952, none, none), (2256, some 3, some 3), (2288, some 13, some 13), (2432, some 4, some 4), (1936, some 15, some 15), (1808, none, none), (2272, some 5, some 5), (1984, none, none), (2304, none, none), (1776, none, none), (2064, none, none), (2336, none, none), (2416, none, none), (2368, none, none)],
  exitArgs := [.pass 0, .pass 1, .rcBase, .pass 2, .pass 3, .pass 4, .pass 5, .pass 6, .lane 9, .lane 0, .lane 17, .pass 7, .pass 8, .lane 1, .lane 14, .lane 8, .lane 2, .lane 10, .lane 11, .lane 21, .lane 18, .lane 23, .lane 19, .lane 20, .lane 22, .lane 24, .lane 16] }

private def kdivK7Ext : KeccakLoopCfg := {
  params := [.pass 0, .rcOff, .pass 1, .pass 2, .rcBase, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7, .lane 0, .lane 5, .lane 23, .pass 8, .pass 9, .lane 1, .lane 8, .lane 3, .lane 16, .lane 24, .lane 13, .lane 2, .lane 14, .lane 7, .lane 19, .lane 22, .lane 11, .lane 12, .lane 6, .lane 18, .lane 21, .lane 9, .lane 10, .lane 20, .lane 17, .lane 4],
  slots := [(2208, none, none), (2464, none, some 4), (2240, none, none), (2192, none, none), (2128, some 15, some 15), (2400, none, none), (2352, none, none), (2448, none, some 2), (2224, none, none), (2384, none, none), (2096, none, none), (2144, none, some 1)],
  exitArgs := [.pass 0, .pass 1, .pass 2, .rcBase, .pass 3, .pass 4, .pass 5, .pass 6, .pass 7, .lane 0, .lane 5, .lane 23, .pass 8, .pass 9, .lane 1, .lane 8, .lane 3, .lane 16, .lane 24, .lane 13, .lane 2, .lane 14, .lane 7, .lane 19, .lane 22, .lane 11, .lane 12, .lane 6, .lane 18, .lane 21, .lane 9, .lane 10, .lane 20, .lane 17, .lane 4] }

private def kdivK8Ext : KeccakLoopCfg := {
  params := [.pass 0, .pass 1, .pass 2, .rcOff, .pass 3, .pass 4, .rcBase, .pass 5, .pass 6, .pass 7, .pass 8, .pass 9, .pass 10, .pass 11, .lane 14, .lane 21, .lane 18, .lane 7, .lane 16, .lane 23, .lane 24, .lane 0, .lane 12, .lane 22, .lane 15, .lane 19, .lane 13, .lane 11, .lane 6, .lane 17, .lane 8, .lane 20],
  slots := [(2176, some 1, some 1), (2112, some 2, some 2), (2256, some 3, some 3), (2288, none, none), (2416, some 9, some 9), (2272, some 5, some 5), (2160, some 10, some 10), (2336, none, none), (2432, some 4, some 4), (2320, none, none), (2304, none, none), (2368, none, none), (2096, none, none)],
  exitArgs := [.pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .rcBase, .pass 5, .pass 6, .pass 7, .pass 8, .pass 9, .pass 10, .pass 11, .lane 14, .lane 21, .lane 18, .lane 7, .lane 16, .lane 23, .lane 24, .lane 0, .lane 12, .lane 22, .lane 15, .lane 19, .lane 13, .lane 11, .lane 6, .lane 17, .lane 8, .lane 20] }

private theorem kdivK1_ok : checkKeccak24Flat mlkemV5KyberEnc_l1 14 18 32992 kdivK1Ext = true := by decide +kernel
private theorem kdivK2_ok : checkKeccak24Flat mlkemV5KyberEnc_l1 19 22 32992 kdivK2Ext = true := by decide +kernel
private theorem kdivK3_ok : checkKeccak24Flat mlkemV5KyberEnc_l1 23 27 32992 kdivK3Ext = true := by decide +kernel
private theorem kdivK4_ok : checkKeccak24Flat mlkemV5KyberEnc_l1 28 32 32992 kdivK4Ext = true := by decide +kernel
private theorem kdivK5_ok : checkKeccak24Flat mlkemV5KyberEnc_l1 33 37 32992 kdivK5Ext = true := by decide +kernel
private theorem kdivK6_ok : checkKeccak24Flat mlkemV5KyberEnc_l1 38 42 32992 kdivK6Ext = true := by decide +kernel
private theorem kdivK7_ok : checkKeccak24Flat mlkemV5KyberEnc_l1 97 101 32992 kdivK7Ext = true := by decide +kernel
private theorem kdivK8_ok : checkKeccak24Flat mlkemV5KyberEnc_l1 103 107 32992 kdivK8Ext = true := by decide +kernel

/-! ### Section 3E.2b: `GSim` Symbolic 8-Byte-Slot Evaluator for All Glue Blocks & `K1..K8` Pipeline -/

private inductive G64 where
  | const (v : BitVec 64) | ptr (off : Nat) | rcBase | row | rowPlus1 | rho (idx : Nat)
  | lane (st : Nat) (k : Nat) | cnt (j : Nat) | clampedCnt (j : Nat)
  | subCnt (j : Nat) (c : BitVec 64) | subClampedCnt255 (j : Nat)
  | ins8_0 (d x : G64) | orr (a b : G64) | bsl (d n m : G64) | bit (d n m : G64) | fneg (a : G64)
  deriving DecidableEq

private def g64Beq : G64 → G64 → Bool
  | .const a, .const b => Nat.beq a.toNat b.toNat
  | .ptr a, .ptr b => Nat.beq a b
  | .rcBase, .rcBase | .row, .row | .rowPlus1, .rowPlus1 => true
  | .rho a, .rho b => Nat.beq a b
  | .lane s1 k1, .lane s2 k2 => Nat.beq s1 s2 && Nat.beq k1 k2
  | .cnt a, .cnt b => Nat.beq a b
  | .clampedCnt a, .clampedCnt b => Nat.beq a b
  | .subCnt j1 c1, .subCnt j2 c2 => Nat.beq j1 j2 && Nat.beq c1.toNat c2.toNat
  | .subClampedCnt255 a, .subClampedCnt255 b => Nat.beq a b
  | .ins8_0 d1 x1, .ins8_0 d2 x2 => g64Beq d1 d2 && g64Beq x1 x2
  | .orr a1 b1, .orr a2 b2 => g64Beq a1 a2 && g64Beq b1 b2
  | .bsl d1 n1 m1, .bsl d2 n2 m2 => g64Beq d1 d2 && g64Beq n1 n2 && g64Beq m1 m2
  | .bit d1 n1 m1, .bit d2 n2 m2 => g64Beq d1 d2 && g64Beq n1 n2 && g64Beq m1 m2
  | .fneg a, .fneg b => g64Beq a b
  | _, _ => false

private theorem g64Beq_iff (a b : G64) : g64Beq a b = true ↔ a = b := by
  induction a generalizing b with
  | ins8_0 d1 x1 ih1 ih2 => cases b <;> simp [g64Beq, ih1, ih2]
  | orr a1 b1 ih1 ih2 => cases b <;> simp [g64Beq, ih1, ih2]
  | bsl d1 n1 m1 ih1 ih2 ih3 => cases b <;> simp [g64Beq, ih1, ih2, ih3, and_assoc]
  | bit d1 n1 m1 ih1 ih2 ih3 => cases b <;> simp [g64Beq, ih1, ih2, ih3, and_assoc]
  | fneg a1 ih1 => cases b <;> simp [g64Beq, ih1]
  | _ => cases b <;> simp [g64Beq, Nat.beq_eq, bv_toNat_eq_iff]

private theorem g64Beq_eq_beq (a b : G64) : g64Beq a b = (a == b) :=
  Bool.eq_iff_iff.mpr ((g64Beq_iff a b).trans beq_iff_eq.symm)

private structure GCtx where
  ab0 : BitVec 64
  rcBase : BitVec 64
  row : Nat
  rhoW : Nat → BitVec 64
  states : Nat → KeccakState
  cnts : Nat → Nat

private def G64.eval (ctx : GCtx) : G64 → BitVec 64
  | .const v => v
  | .ptr off => ctx.ab0 + BitVec.ofNat 64 off
  | .rcBase => ctx.rcBase
  | .row => BitVec.ofNat 64 ctx.row
  | .rowPlus1 => BitVec.ofNat 64 (ctx.row + 1)
  | .rho idx => ctx.rhoW idx
  | .lane st k => (ctx.states st).getD k 0#64
  | .cnt j => BitVec.ofNat 64 (ctx.cnts j)
  | .clampedCnt j => if 256 ≤ ctx.cnts j then 256#64 else BitVec.ofNat 64 (ctx.cnts j)
  | .subCnt j c => BitVec.ofNat 64 (ctx.cnts j) - c
  | .subClampedCnt255 j => (if 256 ≤ ctx.cnts j then 256#64 else BitVec.ofNat 64 (ctx.cnts j)) - 255#64
  | .ins8_0 d x => (d.eval ctx &&& 0xffffffffffffff00#64) ||| (x.eval ctx &&& 0xff#64)
  | .orr a b => a.eval ctx ||| b.eval ctx
  | .bsl d n m => ((n.eval ctx ^^^ m.eval ctx) &&& d.eval ctx) ^^^ m.eval ctx
  | .bit d n m => d.eval ctx ^^^ ((d.eval ctx ^^^ n.eval ctx) &&& m.eval ctx)
  | .fneg a => a.eval ctx ^^^ 0x8000000000000000#64

private def g64Orr (a b : G64) : G64 :=
  if g64Beq a b then a
  else match a, b with
  | .const 0#64, y => y | x, .const 0#64 => x | .const x, .const y => .const (x ||| y) | x, y => .orr x y

private def g64Bsl (d n m : G64) : G64 :=
  match d, n, m with
  | .const 0#64, _, y => y | .const 0xffffffffffffffff#64, x, _ => x
  | .const dv, .const nv, .const mv => .const (((nv ^^^ mv) &&& dv) ^^^ mv) | dv, nv, mv => .bsl dv nv mv

private def g64Bit (d n m : G64) : G64 :=
  match d, n, m with
  | x, _, .const 0#64 => x | _, y, .const 0xffffffffffffffff#64 => y
  | .const dv, .const nv, .const mv => .const (dv ^^^ ((dv ^^^ nv) &&& mv)) | dv, nv, mv => .bit dv nv mv

private def g64Fneg : G64 → G64
  | .const v => .const (v ^^^ 0x8000000000000000#64) | x => .fneg x

private def g64Ins8_0 : G64 → G64 → G64
  | .const dv, .const xv => .const ((dv &&& 0xffffffffffffff00#64) ||| (xv &&& 0xff#64)) | dv, xv => .ins8_0 dv xv

private theorem g64Orr_eval (ctx : GCtx) (a b : G64) : (g64Orr a b).eval ctx = a.eval ctx ||| b.eval ctx := by
  unfold g64Orr; split
  · rename_i h; rw [(g64Beq_iff a b).mp h]; simp
  · split <;> simp [G64.eval]

private theorem g64Bsl_eval (ctx : GCtx) (d n m : G64) :
    (g64Bsl d n m).eval ctx = ((n.eval ctx ^^^ m.eval ctx) &&& d.eval ctx) ^^^ m.eval ctx := by
  have hAll : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  unfold g64Bsl; split <;> simp [G64.eval, hAll]

private theorem g64Bit_eval (ctx : GCtx) (d n m : G64) :
    (g64Bit d n m).eval ctx = d.eval ctx ^^^ ((d.eval ctx ^^^ n.eval ctx) &&& m.eval ctx) := by
  have hAll : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  unfold g64Bit; split
  · simp [G64.eval]
  · simp only [G64.eval, hAll, BitVec.and_allOnes]; rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · rfl
  · rfl

private theorem g64Fneg_eval (ctx : GCtx) (a : G64) : (g64Fneg a).eval ctx = a.eval ctx ^^^ 0x8000000000000000#64 := by
  cases a <;> rfl

private theorem g64Ins8_0_eval (ctx : GCtx) (d x : G64) :
    (g64Ins8_0 d x).eval ctx = (d.eval ctx &&& 0xffffffffffffff00#64) ||| (x.eval ctx &&& 0xff#64) := by
  cases d <;> cases x <;> rfl

private inductive GVal where
  | i64 (e : G64) | i32 (v : BitVec 32) | bool (b : Bool) | v128 (lo : G64) (hi : Option G64)
  | cmpEqCnt (j : Nat) (c : BitVec 64) | cmpNeCnt (j : Nat) (c : BitVec 64) | cmpUgeCnt (j : Nat) (c : BitVec 64)
  | geBit (j : Nat) | notGeBit (j : Nat)
  | any
  deriving DecidableEq

private def optG64Beq : Option G64 → Option G64 → Bool
  | none, none => true
  | some a, some b => g64Beq a b
  | _, _ => false

private theorem optG64Beq_iff (a b : Option G64) : optG64Beq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [optG64Beq, g64Beq_iff]

private theorem optG64Beq_eq_beq (a b : Option G64) : optG64Beq a b = (a == b) :=
  Bool.eq_iff_iff.mpr ((optG64Beq_iff a b).trans beq_iff_eq.symm)

private def gValBeq : GVal → GVal → Bool
  | .i64 a, .i64 b => g64Beq a b
  | .i32 a, .i32 b => Nat.beq a.toNat b.toNat
  | .bool true, .bool true | .bool false, .bool false => true
  | .v128 l1 h1, .v128 l2 h2 => g64Beq l1 l2 && optG64Beq h1 h2
  | .cmpEqCnt j1 c1, .cmpEqCnt j2 c2 => Nat.beq j1 j2 && Nat.beq c1.toNat c2.toNat
  | .cmpNeCnt j1 c1, .cmpNeCnt j2 c2 => Nat.beq j1 j2 && Nat.beq c1.toNat c2.toNat
  | .cmpUgeCnt j1 c1, .cmpUgeCnt j2 c2 => Nat.beq j1 j2 && Nat.beq c1.toNat c2.toNat
  | .geBit j1, .geBit j2 => Nat.beq j1 j2
  | .notGeBit j1, .notGeBit j2 => Nat.beq j1 j2
  | .any, .any => true
  | _, _ => false

private theorem gValBeq_iff (a b : GVal) : gValBeq a b = true ↔ a = b := by
  cases a with
  | bool x => cases x <;> cases b with | bool y => cases y <;> simp [gValBeq] | _ => simp [gValBeq]
  | _ => cases b <;> simp [gValBeq, g64Beq_iff, optG64Beq_iff, Nat.beq_eq, bv_toNat_eq_iff]

private def gValListBeq : List GVal → List GVal → Bool
  | [], [] => true
  | a :: ar, b :: br => gValBeq a b && gValListBeq ar br
  | _, _ => false

private theorem gValListBeq_iff : ∀ a b : List GVal, gValListBeq a b = true ↔ a = b
  | [], [] => by simp [gValListBeq]
  | [], _ :: _ | _ :: _, [] => by simp [gValListBeq]
  | a :: ar, b :: br => by simp [gValListBeq, gValBeq_iff, gValListBeq_iff ar br]

private theorem gValListBeq_eq_beq (a b : List GVal) : gValListBeq a b = (a == b) :=
  Bool.eq_iff_iff.mpr ((gValListBeq_iff a b).trans beq_iff_eq.symm)

private def GVal.Matches (ctx : GCtx) : GVal → Val → Prop
  | .i64 e, .int .w64 x => x = e.eval ctx
  | .i32 c, .int .w32 x => x = c
  | .bool b, .bool x => x = b
  | .v128 lo (some hi), .v128 v =>
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 0 = lo.eval ctx ∧
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 1 = hi.eval ctx
  | .v128 lo none, .v128 v => LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 0 = lo.eval ctx
  | .cmpEqCnt j c, .bool x => x = (BitVec.ofNat 64 (ctx.cnts j) == c)
  | .cmpNeCnt j c, .bool x => x = (BitVec.ofNat 64 (ctx.cnts j) != c)
  | .cmpUgeCnt j c, .bool x => x = decide (c.toNat ≤ (BitVec.ofNat 64 (ctx.cnts j)).toNat)
  | .geBit j, .bool x => j < 4 ∧ x = decide (256 ≤ ctx.cnts j)
  | .notGeBit j, .bool x => j < 4 ∧ x = !decide (256 ≤ ctx.cnts j)
  | .any, _ => True
  | _, _ => False

private theorem gM_i64 {ctx : GCtx} {e : G64} {v : Val} (h : (GVal.i64 e).Matches ctx v) : v = .int .w64 (e.eval ctx) := by
  cases v with | int w _ => (cases w with | w64 => cases h; rfl | _ => cases h) | _ => cases h

private theorem gM_i32 {ctx : GCtx} {c : BitVec 32} {v : Val} (h : (GVal.i32 c).Matches ctx v) : v = .int .w32 c := by
  cases v with | int w _ => (cases w with | w32 => cases h; rfl | _ => cases h) | _ => cases h

private theorem gM_bool {ctx : GCtx} {b : Bool} {v : Val} (h : (GVal.bool b).Matches ctx v) : v = .bool b := by
  cases v with | bool _ => cases h; rfl | _ => cases h

private theorem gM_cmpEq {ctx : GCtx} {j : Nat} {c : BitVec 64} {v : Val} (h : (GVal.cmpEqCnt j c).Matches ctx v) :
    v = .bool (BitVec.ofNat 64 (ctx.cnts j) == c) := by cases v with | bool _ => cases h; rfl | _ => cases h

private theorem gM_cmpNe {ctx : GCtx} {j : Nat} {c : BitVec 64} {v : Val} (h : (GVal.cmpNeCnt j c).Matches ctx v) :
    v = .bool (BitVec.ofNat 64 (ctx.cnts j) != c) := by cases v with | bool _ => cases h; rfl | _ => cases h

private theorem gM_cmpUge {ctx : GCtx} {j : Nat} {c : BitVec 64} {v : Val} (h : (GVal.cmpUgeCnt j c).Matches ctx v) :
    v = .bool (decide (c.toNat ≤ (BitVec.ofNat 64 (ctx.cnts j)).toNat)) := by cases v with | bool _ => cases h; rfl | _ => cases h

private theorem gM_v128 {ctx : GCtx} {lo : G64} {hi? : Option G64} {v : Val} (h : (GVal.v128 lo hi?).Matches ctx v) :
    ∃ w : BitVec 128, v = .v128 w ∧
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w 0 = lo.eval ctx ∧
      (∀ hi, hi? = some hi → LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w 1 = hi.eval ctx) := by
  cases v with
  | v128 w => cases hi? with
    | none => exact ⟨w, rfl, h, fun _ hc => by cases hc⟩
    | some hi => exact ⟨w, rfl, h.1, fun _ hc => by cases hc; exact h.2⟩
  | int _ _ | bool _ => cases hi? <;> cases h

private abbrev GMem := List (Nat × G64)

private def GMemMatches (ctx : GCtx) (gm : GMem) (stack : List (BitVec 8)) : Prop :=
  stack.length = 32992 ∧
  ∀ p ∈ gm, p.1 % 8 = 0 ∧ p.1 + 8 ≤ 32992 ∧ (stack.drop p.1).take 8 = leBytes64 (p.2.eval ctx)

private def gLookup8 : GMem → Nat → Option G64
  | [], _ => none
  | (o, v) :: rest, k => if o == k then some v else gLookup8 rest k

private theorem gLookup8_mem {gm : GMem} {k : Nat} {v : G64} (h : gLookup8 gm k = some v) : (k, v) ∈ gm := by
  induction gm with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨o, w⟩; simp only [gLookup8] at h; split at h
    · rename_i hEq; cases eq_of_beq hEq; cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

private def gMemWrite8 (gm : GMem) (off : Nat) (v : G64) : GMem := (off, v) :: gm.filter (fun p => p.1 != off)

private def gMemDropRange (gm : GMem) (lo hi : Nat) : GMem :=
  gm.filter (fun p => Nat.blt p.1 lo || Nat.ble hi p.1)

private def gMemWrite16 (gm : GMem) (off : Nat) (lo : G64) (hi? : Option G64) : GMem :=
  let gm1 := gMemWrite8 gm off lo
  match hi? with | some hi => gMemWrite8 gm1 (off + 8) hi | none => gm1.filter (fun p => p.1 != off + 8)

private def gMemZeroRange (gm : GMem) (dst len : Nat) : GMem :=
  let gm0 := gMemDropRange gm dst (dst + len)
  if Nat.ble len 1024 then ((List.range (len / 8)).map fun i => (dst + 8 * i, G64.const 0#64)) ++ gm0 else gm0

private theorem leBytes128_eq_append_lanes (v : BitVec 128) :
    leBytes128 v =
      leBytes64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 0) ++
      leBytes64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 1) := by
  simp only [leBytes128, leBytes64, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getElem_eq; intro k hk; simp [BitVec.extractLsb'])

private theorem gMemMatches_write8 {ctx : GCtx} {gm : GMem} {stack : List (BitVec 8)}
    {off : Nat} {v : G64} (hM : GMemMatches ctx gm stack) (hMod : off % 8 = 0) (hBnd : off + 8 ≤ 32992) :
    GMemMatches ctx (gMemWrite8 gm off v) (updateBytes stack off (leBytes64 (v.eval ctx))) := by
  have hLen8 : (leBytes64 (v.eval ctx)).length = 8 := rfl
  have hB : off + (leBytes64 (v.eval ctx)).length ≤ stack.length := by rw [hLen8, hM.1]; exact hBnd
  refine ⟨(updateBytes_length hB).trans hM.1, fun p hp => ?_⟩
  simp only [gMemWrite8, List.mem_cons, List.mem_filter, bne_iff_ne] at hp
  rcases hp with rfl | ⟨hpM, hNe⟩
  · exact ⟨hMod, hBnd, by simpa [hLen8] using updateBytes_slice_eq hB⟩
  · obtain ⟨hPMod, hPBnd, hPSl⟩ := hM.2 p hpM
    exact ⟨hPMod, hPBnd, by rw [updateBytes_slice_disjoint hB (by rw [hLen8]; omega), hPSl]⟩

private theorem gMemMatches_write16 {ctx : GCtx} {gm : GMem} {stack : List (BitVec 8)}
    {off : Nat} {lo : G64} {hi? : Option G64} {v : BitVec 128}
    (hM : GMemMatches ctx gm stack) (hMod : off % 8 = 0) (hBnd : off + 16 ≤ 32992)
    (hVal : (GVal.v128 lo hi?).Matches ctx (.v128 v)) :
    GMemMatches ctx (gMemWrite16 gm off lo hi?) (updateBytes stack off (leBytes128 v)) := by
  have hLen16 : (leBytes128 v).length = 16 := rfl
  have hB : off + (leBytes128 v).length ≤ stack.length := by rw [hLen16, hM.1]; exact hBnd
  have hHit : ((updateBytes stack off (leBytes128 v)).drop off).take 16 =
      leBytes64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 0) ++
      leBytes64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 1) := by
    rw [← leBytes128_eq_append_lanes, ← hLen16]; exact updateBytes_slice_eq hB
  have hLo8 : ((updateBytes stack off (leBytes128 v)).drop off).take 8 =
      leBytes64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 0) := by
    have h1 := congrArg (List.take 8) hHit
    simpa [List.take_take, List.take_append_of_le_length, leBytes64] using h1
  have hHi8 : ((updateBytes stack off (leBytes128 v)).drop (off + 8)).take 8 =
      leBytes64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 1) := by
    have h1 := congrArg (List.drop 8) hHit
    simpa [List.drop_take, List.drop_drop, List.drop_append, leBytes64] using h1
  refine ⟨(updateBytes_length hB).trans hM.1, fun p hp => ?_⟩
  have hMiss : ∀ (hpM : p ∈ gm), p.1 ≠ off → p.1 ≠ off + 8 →
      p.1 % 8 = 0 ∧ p.1 + 8 ≤ 32992 ∧ ((updateBytes stack off (leBytes128 v)).drop p.1).take 8 = leBytes64 (p.2.eval ctx) := by
    intro hpM h0 h8; obtain ⟨hPMod, hPBnd, hPSl⟩ := hM.2 p hpM
    exact ⟨hPMod, hPBnd, by rw [updateBytes_slice_disjoint hB (by rw [hLen16]; omega), hPSl]⟩
  cases hi? with
  | none =>
    simp only [gMemWrite16, gMemWrite8, List.mem_filter, List.mem_cons, bne_iff_ne] at hp
    rcases hp with ⟨rfl | ⟨hpM, hNe0⟩, hNe8⟩
    · exact ⟨hMod, by omega, by rw [hLo8, hVal]⟩
    · exact hMiss hpM hNe0 hNe8
  | some hi =>
    simp only [gMemWrite16, gMemWrite8, List.mem_cons, List.mem_filter, bne_iff_ne] at hp
    rcases hp with rfl | ⟨rfl | ⟨hpM, hNe0⟩, hNe8⟩
    · exact ⟨by omega, by omega, by rw [hHi8, hVal.2]⟩
    · exact ⟨hMod, by omega, by rw [hLo8, hVal.1]⟩
    · exact hMiss hpM hNe0 hNe8

private theorem gMemMatches_zeroRange {ctx : GCtx} {gm : GMem} {stack : List (BitVec 8)}
    {dst len : Nat} (hM : GMemMatches ctx gm stack)
    (hDMod : dst % 8 = 0) (hLMod : len % 8 = 0) (hBnd : dst + len ≤ 32992) :
    GMemMatches ctx (gMemZeroRange gm dst len) (updateBytes stack dst (List.replicate len 0#8)) := by
  have hB : dst + (List.replicate len 0#8).length ≤ stack.length := by rw [List.length_replicate, hM.1]; exact hBnd
  have hHit := updateBytes_slice_eq hB; rw [List.length_replicate] at hHit
  refine ⟨(updateBytes_length hB).trans hM.1, fun p hp => ?_⟩
  have hDropCase : p ∈ gMemDropRange gm dst (dst + len) →
      p.1 % 8 = 0 ∧ p.1 + 8 ≤ 32992 ∧ ((updateBytes stack dst (List.replicate len 0#8)).drop p.1).take 8 = leBytes64 (p.2.eval ctx) := by
    intro hD; simp only [gMemDropRange, List.mem_filter, Bool.or_eq_true] at hD
    obtain ⟨hPMod, hPBnd, hPSl⟩ := hM.2 p hD.1
    have hDisj : p.1 + 8 ≤ dst ∨ dst + len ≤ p.1 := by
      rcases hD.2 with hLt | hGe
      · exact Or.inl (by have := kDivLt_of_blt hLt; omega)
      · exact Or.inr (Nat.le_of_ble_eq_true hGe)
    exact ⟨hPMod, hPBnd, by rw [updateBytes_slice_disjoint hB (by rw [List.length_replicate]; exact hDisj), hPSl]⟩
  unfold gMemZeroRange at hp; split at hp
  · simp only [List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨i, hi, rfl⟩ | hD
    · refine ⟨by omega, by omega, ?_⟩
      have hSl := congrArg (fun l => (l.drop (8 * i)).take 8) hHit
      rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at hSl
      rw [hSl, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]; simp [G64.eval, leBytes64]
    · exact hDropCase hD
  · exact hDropCase hp

private def gEnvGet (env : List GVal) (i : Nat) : GVal := env.getD i .any

private def gEvalCond (ge : Fin 4 → Bool) : GVal → Option Bool
  | .bool b => some b
  | .geBit j => if h : j < 4 then some (ge ⟨j, h⟩) else none
  | .notGeBit j => if h : j < 4 then some (!ge ⟨j, h⟩) else none
  | _ => none

private theorem gEvalCond_matches {ctx : GCtx} {ge : Fin 4 → Bool}
    (hGe : ∀ j : Fin 4, ge j = decide (256 ≤ ctx.cnts j.val))
    {sv : GVal} {v : Val} {b : Bool} (hM : sv.Matches ctx v) (hE : gEvalCond ge sv = some b) :
    v = .bool b := by
  cases sv with
  | bool b0 => simp only [gEvalCond, Option.some.injEq] at hE; subst hE; exact gM_bool hM
  | geBit j =>
    simp only [gEvalCond] at hE; split at hE
    · rename_i hj; simp only [Option.some.injEq] at hE; subst hE
      cases v with | bool x => simp only [GVal.Matches] at hM; rw [hM.2, hGe ⟨j, hj⟩] | _ => cases hM
    · cases hE
  | notGeBit j =>
    simp only [gEvalCond] at hE; split at hE
    · rename_i hj; simp only [Option.some.injEq] at hE; subst hE
      cases v with | bool x => simp only [GVal.Matches] at hM; rw [hM.2, hGe ⟨j, hj⟩] | _ => cases hM
    · cases hE
  | _ => cases hE

private def gSimPure (op : CorePureOp) (args : List GVal) : Option GVal :=
  match op, args with
  | .allocaAddr 0 off, [] =>
      match off with
      | .ofNat n => if Nat.blt n 65536 then some (.i64 (.ptr n)) else none
      | .negSucc _ => none
  | .const .w64 v, [] => some (.i64 (.const v))
  | .const .w32 v, [] => some (.i32 v)
  | .const128 v, [] =>
      some (.v128 (.const (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 0))
        (some (.const (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 1))))
  | .bin .add .w64, [.i64 (.ptr o), .i64 (.const c)]
  | .bin .add .w64, [.i64 (.const c), .i64 (.ptr o)] =>
      if Nat.blt (Nat.add o c.toNat) 65536 then some (.i64 (.ptr (Nat.add o c.toNat))) else none
  | .bin .add .w64, [.i64 (.const a), .i64 (.const b)] => some (.i64 (.const (a + b)))
  | .bin .add .w64, [.i64 .row, .i64 (.const 1#64)]
  | .bin .add .w64, [.i64 (.const 1#64), .i64 .row] => some (.i64 .rowPlus1)
  | .bin .or .w64, [.i64 (.const 0#64), .i64 e]
  | .bin .or .w64, [.i64 e, .i64 (.const 0#64)] => some (.i64 e)
  | .bin .or .w64, [.i64 (.const a), .i64 (.const b)] => some (.i64 (.const (a ||| b)))
  | .bin .or .w32, [.i32 a, .i32 b] => some (.i32 (a ||| b))
  | .zext .w32 .w64, [.i32 a] => some (.i64 (.const (a.zeroExtend 64)))
  | .insertLane128 64 64, [.v128 lo _, .v128 hi _] => some (.v128 lo (some hi))
  | .bin .sub .w64, [.i64 (.cnt j), .i64 (.const c)] => some (.i64 (.subCnt j c))
  | .bin .sub .w64, [.i64 (.clampedCnt j), .i64 (.const c)] =>
      if Nat.beq c.toNat 256 then some .any else if Nat.beq c.toNat 255 then some (.i64 (.subClampedCnt255 j)) else none
  | .cmp .slt .w64, [_, _] | .ovf .subS .w64, [_, _] | .cmp .eq .w64, [.any, .i64 (.const 0#64)] => some .any
  | .cmp .eq .w64, [.i64 (.subCnt j c), .i64 (.const 0#64)]
  | .cmp .eq .w64, [.i64 (.const 0#64), .i64 (.subCnt j c)] => some (.cmpEqCnt j c)
  | .cmp .eq .w64, [.i64 (.subClampedCnt255 j), .i64 (.const 0#64)]
  | .cmp .eq .w64, [.i64 (.const 0#64), .i64 (.subClampedCnt255 j)] =>
      if Nat.blt j 4 then some (.cmpEqCnt j 255#64) else none
  | .cmp .uge .w64, [.i64 (.cnt j), .i64 (.const c)] =>
      if Nat.beq c.toNat 256 then (if Nat.blt j 4 then some (.geBit j) else none) else some (.cmpUgeCnt j c)
  | .cmp .uge .w64, [.i64 (.clampedCnt j), .i64 (.const c)] =>
      if Nat.beq c.toNat 256 then (if Nat.blt j 4 then some (.geBit j) else none)
      else if Nat.beq c.toNat 255 then (if Nat.blt j 4 then some (.cmpUgeCnt j 255#64) else none) else none
  | .boolNot, [.cmpEqCnt j c] => some (.cmpNeCnt j c)
  | .boolNot, [.bool b] => some (.bool (!b))
  | .boolNot, [.geBit j] => some (.notGeBit j)
  | .boolNot, [.notGeBit j] => some (.geBit j)
  | .boolNot, [.any] => some .any
  | .boolAnd, [.cmpUgeCnt j 255#64, .cmpNeCnt j' 255#64]
  | .boolAnd, [.cmpNeCnt j' 255#64, .cmpUgeCnt j 255#64] =>
      if Nat.beq j j' && Nat.blt j 4 then some (.geBit j) else none
  | .select (.int .w64), [.geBit j, .i64 (.const 256#64), .i64 (.cnt j')] =>
      if Nat.beq j j' then some (.i64 (.clampedCnt j)) else none
  | _, _ => none

private def gOpt2 (f : G64 → G64 → G64) : Option G64 → Option G64 → Option G64
  | some a, some b => some (f a b) | _, _ => none

private def gOpt3 (f : G64 → G64 → G64 → G64) : Option G64 → Option G64 → Option G64 → Option G64
  | some a, some b, some c => some (f a b c) | _, _, _ => none

private def gSimRaw (r : RawId) (args : List GVal) : Option GVal :=
  match r, args with
  | 0x0107, [.v128 lo _] | 0x0111, [.v128 lo _] => some (.i64 lo)
  | 0x0118, [.v128 lo _] => some (.v128 lo none)
  | 0x0343, [.v128 aLo aHi, .v128 bLo bHi] => some (.v128 (g64Orr aLo bLo) (gOpt2 g64Orr aHi bHi))
  | 0x03a3, [.v128 dLo dHi, .v128 nLo nHi, .v128 mLo mHi] => some (.v128 (g64Bsl dLo nLo mLo) (gOpt3 g64Bsl dHi nHi mHi))
  | 0x03c3, [.v128 dLo dHi, .v128 nLo nHi, .v128 mLo mHi] => some (.v128 (g64Bit dLo nLo mLo) (gOpt3 g64Bit dHi nHi mHi))
  | 0x05ef, [.v128 aLo aHi] => some (.v128 (g64Fneg aLo) (aHi.map g64Fneg))
  | 0x083b, [.v128 aLo _, .v128 bLo _] => some (.v128 aLo (some bLo))
  | 0x083f, [.v128 _ (some aHi), .v128 _ (some bHi)] => some (.v128 aHi (some bHi))
  | 0x08b8, [.v128 _ (some aHi)] => some (.v128 aHi (some (.const 0#64)))
  | 0x1413, [.v128 dLo dHi, .i64 x] => some (.v128 (g64Ins8_0 dLo x) dHi)
  | 0x1587, [.v128 _ (some aHi)] => some (.i64 aHi)
  | _, _ => none

private def gSimOps : List Op → List GVal → GMem → Option (List GVal × GMem)
  | [], env, gm => some (env, gm)
  | op :: rest, env, gm =>
    match op with
    | .pure pOp argIdxs =>
        match gSimPure pOp (argIdxs.map (gEnvGet env)) with | some v => gSimOps rest (v :: env) gm | none => none
    | .isaRaw r argIdxs =>
        match gSimRaw r (argIdxs.map (gEnvGet env)) with | some v => gSimOps rest (v :: env) gm | none => none
    | .load .w64 addrIdx =>
        match gEnvGet env addrIdx with
        | .i64 (.ptr off) =>
            if off % 8 == 0 && Nat.ble (off + 8) 32992 then
              match gLookup8 gm off with | some v => gSimOps rest (.i64 v :: env) gm | none => none
            else none
        | _ => none
    | .load .w128 addrIdx =>
        match gEnvGet env addrIdx with
        | .i64 (.ptr off) =>
            if off % 8 == 0 && Nat.ble (off + 16) 32992 then
              match gLookup8 gm off with | some lo => gSimOps rest (.v128 lo (gLookup8 gm (off + 8)) :: env) gm | none => none
            else none
        | _ => none
    | .store .w64 addrIdx valIdx =>
        match gEnvGet env addrIdx, gEnvGet env valIdx with
        | .i64 (.ptr off), .i64 v =>
            if off % 8 == 0 && Nat.ble (off + 8) 32992 then gSimOps rest env (gMemWrite8 gm off v) else none
        | _, _ => none
    | .store .w128 addrIdx valIdx =>
        match gEnvGet env addrIdx, gEnvGet env valIdx with
        | .i64 (.ptr off), .v128 lo hi? =>
            if off % 8 == 0 && Nat.ble (off + 16) 32992 then gSimOps rest env (gMemWrite16 gm off lo hi?) else none
        | _, _ => none
    | .call 2 1 [dstIdx, byteIdx, lenIdx] =>
        match gEnvGet env dstIdx, gEnvGet env byteIdx, gEnvGet env lenIdx with
        | .i64 (.ptr dst), .i64 (.const bv), .i64 (.const lenBv) =>
            let len := lenBv.toNat
            if bv.truncate 8 == 0#8 && dst % 8 == 0 && len % 8 == 0 && Nat.ble (dst + len) 32992 then
              gSimOps rest (.any :: env) (gMemZeroRange gm dst len)
            else none
        | _, _, _ => none
    | _ => none

private def gSimChain (fn : V4Fn) (ge : Fin 4 → Bool) (targetBid : BlockId) :
    Nat → BlockId → List GVal → GMem → Option (List GVal × GMem)
  | 0, _, _, _ => none
  | fuel + 1, bid, sargs, gm =>
    if bid == targetBid then some (sargs, gm)
    else match fn.blocks[bid]? with
    | none => none
    | some blk => match gSimOps blk.ops sargs.reverse gm with
      | none => none
      | some (env', gm') => match blk.term with
        | .br tgt argIdxs => gSimChain fn ge targetBid fuel tgt (argIdxs.map (gEnvGet env')) gm'
        | .condBr cIdx tBid tArgs fBid fArgs => match gEvalCond ge (gEnvGet env' cIdx) with
          | some true => gSimChain fn ge targetBid fuel tBid (tArgs.map (gEnvGet env')) gm'
          | some false => gSimChain fn ge targetBid fuel fBid (fArgs.map (gEnvGet env')) gm'
          | none => none
        | _ => none

private abbrev GTrie := NatTrie G64

private def GTrieEquiv (gt : GTrie) (gm : GMem) : Prop :=
  (∀ p ∈ gm, p.1 % 8 = 0) ∧ ∀ off, off % 8 = 0 → gt.get? (off / 8) = gLookup8 gm off

private inductive GTrieOptRel : Option (List GVal × GTrie) → Option (List GVal × GMem) → Prop where
  | none : GTrieOptRel none none
  | some {sa : List GVal} {gt : GTrie} {gm : GMem} : GTrieEquiv gt gm → GTrieOptRel (some (sa, gt)) (some (sa, gm))

private inductive GTriePipeRel : Option (BlockId × List GVal × GTrie) → Option (BlockId × List GVal × GMem) → Prop where
  | none : GTriePipeRel none none
  | some {bid : BlockId} {sa : List GVal} {gt : GTrie} {gm : GMem} : GTrieEquiv gt gm → GTriePipeRel (some (bid, sa, gt)) (some (bid, sa, gm))

private theorem nat_shr3_eq (a : Nat) : Nat.shiftRight a 3 = a / 8 := by
  simp [Nat.shiftRight_eq_div_pow]

private theorem gLookup8_filter (gm : GMem) (pred : Nat → Bool) (k : Nat) :
    gLookup8 (gm.filter fun p => pred p.1) k = if pred k then gLookup8 gm k else none := by
  induction gm with
  | nil => simp [gLookup8]
  | cons p rest ih =>
    rcases p with ⟨o, v⟩; simp only [List.filter_cons]
    cases hp : pred o with
    | true =>
      by_cases hEq : o = k
      · subst hEq; simp [gLookup8, hp]
      · have hNe : (o == k) = false := beq_eq_false_iff_ne.mpr hEq
        simp only [gLookup8, hNe, Bool.false_eq_true, ↓reduceIte]; exact ih
    | false =>
      by_cases hEq : o = k
      · subst hEq; simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact ih.trans (by simp [hp])
      · have hNe : (o == k) = false := beq_eq_false_iff_ne.mpr hEq
        simp only [gLookup8, hNe, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem gLookup8_append (a b : GMem) (k : Nat) :
    gLookup8 (a ++ b) k = match gLookup8 a k with | some v => some v | none => gLookup8 b k := by
  induction a with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨o, v⟩; simp only [List.cons_append, gLookup8]
    split <;> [rfl; exact ih]

private theorem gLookup8_write8 (gm : GMem) (off : Nat) (v : G64) (k : Nat) :
    gLookup8 (gMemWrite8 gm off v) k = if off = k then some v else gLookup8 gm k := by
  unfold gMemWrite8; dsimp only [gLookup8]
  by_cases h : off = k
  · subst h; simp
  · have hNe : (off == k) = false := beq_eq_false_iff_ne.mpr h
    simp only [hNe, Bool.false_eq_true, ↓reduceIte, h]
    rw [gLookup8_filter (pred := fun o => o != off)]
    simp [bne_iff_ne, Ne.symm h]

private theorem gLookup8_zeroRange_prefix (dst : Nat) (n k : Nat) (hDMod : dst % 8 = 0) (hKMod : k % 8 = 0) :
    gLookup8 ((List.range n).map fun i => (dst + 8 * i, G64.const 0#64)) k =
      if dst ≤ k ∧ k < dst + 8 * n then some (.const 0#64) else none := by
  induction n with
  | zero => simp [gLookup8]
  | succ n ih =>
    rw [List.range_succ, List.map_append, gLookup8_append, ih]
    simp only [List.map_cons, List.map_nil, gLookup8]
    by_cases h1 : dst ≤ k ∧ k < dst + 8 * n
    · have h2 : dst ≤ k ∧ k < dst + 8 * (n + 1) := ⟨h1.1, by omega⟩
      simp [h1, h2]
    · by_cases hEq : dst + 8 * n = k
      · have h2 : dst ≤ k ∧ k < dst + 8 * (n + 1) := by omega
        simp [h2, hEq]
      · have h2 : ¬(dst ≤ k ∧ k < dst + 8 * (n + 1)) := by omega
        simp [h1, h2, beq_eq_false_iff_ne.mpr hEq]

private def gTrieOfMem : GMem → GTrie
  | [] => .empty
  | (o, v) :: rest => (gTrieOfMem rest).set (Nat.shiftRight o 3) (some v)

private theorem gTrieOfMem_equiv : ∀ {gm : GMem}, (∀ p ∈ gm, p.1 % 8 = 0) → GTrieEquiv (gTrieOfMem gm) gm
  | [], _ => ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
  | (o, v) :: rest, hAl => by
    have ho : o % 8 = 0 := hAl (o, v) (List.mem_cons_self ..)
    have hRest := gTrieOfMem_equiv (fun p hp => hAl p (List.mem_cons_of_mem _ hp))
    refine ⟨hAl, fun off hOff => ?_⟩
    simp only [gTrieOfMem, NatTrie.get?_set, nat_shr3_eq, gLookup8]
    by_cases hEq : o = off
    · subst hEq; simp
    · have hNe : off / 8 ≠ o / 8 := by omega
      simp [hNe, beq_eq_false_iff_ne.mpr hEq, hRest.2 off hOff]

private def gLookup8T (gt : GTrie) (off : Nat) : Option G64 := gt.get? (Nat.shiftRight off 3)

private theorem gLookup8T_eq {gt : GTrie} {gm : GMem} (hEq : GTrieEquiv gt gm) {off : Nat} (hMod : off % 8 = 0) :
    gLookup8T gt off = gLookup8 gm off := by
  simp only [gLookup8T, nat_shr3_eq]; exact hEq.2 off hMod

private def gMemWrite8T (gt : GTrie) (off : Nat) (v : G64) : GTrie :=
  gt.set (Nat.shiftRight off 3) (some v)

private theorem gMemWrite8T_equiv {gt : GTrie} {gm : GMem} (hEq : GTrieEquiv gt gm)
    {off : Nat} (hMod : off % 8 = 0) (v : G64) :
    GTrieEquiv (gMemWrite8T gt off v) (gMemWrite8 gm off v) := by
  refine ⟨fun p hp => ?_, fun k hk => ?_⟩
  · simp only [gMemWrite8, List.mem_cons, List.mem_filter] at hp
    rcases hp with rfl | ⟨hpM, _⟩
    · exact hMod
    · exact hEq.1 p hpM
  · simp only [gMemWrite8T, NatTrie.get?_set, nat_shr3_eq, gLookup8_write8]
    by_cases h : off = k
    · subst h; simp
    · have hNe : k / 8 ≠ off / 8 := by omega
      simp [hNe, h, hEq.2 k hk]

private def gMemWrite16T (gt : GTrie) (off : Nat) (lo : G64) (hi? : Option G64) : GTrie :=
  (gMemWrite8T gt off lo).set (Nat.add (Nat.shiftRight off 3) 1) hi?

private theorem gMemWrite16T_equiv {gt : GTrie} {gm : GMem} (hEq : GTrieEquiv gt gm)
    {off : Nat} (hMod : off % 8 = 0) (lo : G64) (hi? : Option G64) :
    GTrieEquiv (gMemWrite16T gt off lo hi?) (gMemWrite16 gm off lo hi?) := by
  have h1 := gMemWrite8T_equiv hEq hMod lo
  have hMod8 : (off + 8) % 8 = 0 := by omega
  have hDiv8 : (off + 8) / 8 = Nat.add (off / 8) 1 := by change (off + 8) / 8 = off / 8 + 1; omega
  cases hi? with
  | some hi =>
    have h2 := gMemWrite8T_equiv h1 hMod8 hi
    refine ⟨h2.1, fun k hk => ?_⟩
    simpa only [gMemWrite16, gMemWrite16T, gMemWrite8T, NatTrie.get?_set, nat_shr3_eq, ← hDiv8] using h2.2 k hk
  | none =>
    refine ⟨fun p hp => h1.1 p (List.mem_filter.mp hp).1, fun k hk => ?_⟩
    simp only [gMemWrite16T, gMemWrite16, NatTrie.get?_set, nat_shr3_eq, ← hDiv8]
    rw [gLookup8_filter (pred := fun o => o != off + 8), h1.2 k hk]
    by_cases h : k = off + 8
    · subst h; simp
    · have hNe : k / 8 ≠ off / 8 + 1 := by omega
      have hBne : (k != off + 8) = true := bne_iff_ne.mpr h
      simp [hNe, hBne]

private def gMemDropRangeT (gt : GTrie) (lo hi : Nat) : GTrie :=
  let loK := Nat.shiftRight lo 3
  let hiK := Nat.shiftRight hi 3
  gt.filterKey fun k => Nat.blt k loK || Nat.ble hiK k

private theorem gMemDropRangeT_equiv {gt : GTrie} {gm : GMem} (hEq : GTrieEquiv gt gm)
    {lo hi : Nat} (hLo : lo % 8 = 0) (hHi : hi % 8 = 0) :
    GTrieEquiv (gMemDropRangeT gt lo hi) (gMemDropRange gm lo hi) := by
  refine ⟨fun p hp => hEq.1 p (List.mem_filter.mp hp).1, fun k hk => ?_⟩
  simp only [gMemDropRangeT, gMemDropRange, NatTrie.get?_filterKey, nat_shr3_eq, hEq.2 k hk]
  rw [gLookup8_filter (pred := fun o => Nat.blt o lo || Nat.ble hi o)]
  have hPred : (Nat.blt (k / 8) (lo / 8) || Nat.ble (hi / 8) (k / 8)) = (Nat.blt k lo || Nat.ble hi k) := by
    apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq]; omega
  rw [hPred]

private def gSetZeroWordsT (base : Nat) : Nat → GTrie → GTrie
  | 0, gt => gt
  | n + 1, gt => gSetZeroWordsT base n (gt.set (Nat.add base n) (some (.const 0#64)))

private theorem gSetZeroWordsT_get? (base : Nat) :
    ∀ (n : Nat) (gt : GTrie) (k : Nat),
      (gSetZeroWordsT base n gt).get? k = if base ≤ k ∧ k < base + n then some (.const 0#64) else gt.get? k
  | 0, gt, k => by simp [gSetZeroWordsT]
  | n + 1, gt, k => by
    rw [gSetZeroWordsT, gSetZeroWordsT_get? base n _ k, NatTrie.get?_set]
    change (if base ≤ k ∧ k < base + n then some (.const 0#64) else if k = base + n then some (.const 0#64) else gt.get? k) = _
    by_cases h1 : base ≤ k ∧ k < base + n
    · have h2 : base ≤ k ∧ k < base + (n + 1) := ⟨h1.1, by omega⟩
      simp [h1, h2]
    · by_cases hEq : k = base + n
      · have h2 : base ≤ k ∧ k < base + (n + 1) := by omega
        simp [hEq]
      · have h2 : ¬(base ≤ k ∧ k < base + (n + 1)) := by omega
        simp [h1, h2, hEq]

private def gMemZeroRangeT (gt : GTrie) (dst len : Nat) : GTrie :=
  let gt0 := gMemDropRangeT gt dst (Nat.add dst len)
  if Nat.ble len 1024 then gSetZeroWordsT (Nat.shiftRight dst 3) (Nat.shiftRight len 3) gt0 else gt0

private theorem gMemZeroRangeT_equiv {gt : GTrie} {gm : GMem} (hEq : GTrieEquiv gt gm)
    {dst len : Nat} (hD : dst % 8 = 0) (hL : len % 8 = 0) :
    GTrieEquiv (gMemZeroRangeT gt dst len) (gMemZeroRange gm dst len) := by
  have hDrop := gMemDropRangeT_equiv hEq hD (show (dst + len) % 8 = 0 by omega)
  dsimp only [gMemZeroRangeT, gMemZeroRange]
  split
  · refine ⟨fun p hp => ?_, fun k hk => ?_⟩
    · simp only [List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨i, _, rfl⟩ | hM
      · omega
      · exact hDrop.1 p hM
    · rw [gSetZeroWordsT_get?, nat_shr3_eq, nat_shr3_eq, gLookup8_append, gLookup8_zeroRange_prefix dst (len / 8) k hD hk]
      have hRng : (dst / 8 ≤ k / 8 ∧ k / 8 < dst / 8 + len / 8) ↔ (dst ≤ k ∧ k < dst + 8 * (len / 8)) := by omega
      by_cases hIn : dst ≤ k ∧ k < dst + 8 * (len / 8)
      · simp [hRng.mpr hIn, hIn]
      · simp [mt hRng.mp hIn, hIn, hDrop.2 k hk]
  · exact hDrop

private def gSimOpsT : List Op → ChunkEnv GVal → GTrie → Option (ChunkEnv GVal × GTrie)
  | [], fe, gt => some (fe, gt)
  | op :: rest, fe, gt =>
    match op with
    | .pure pOp argIdxs =>
        match gSimPure pOp (fe.getList .any argIdxs) with
        | some v => strictChunkEnv (fe.push v) fun fe' => gSimOpsT rest fe' gt
        | none => none
    | .isaRaw r argIdxs =>
        match gSimRaw r (fe.getList .any argIdxs) with
        | some v => strictChunkEnv (fe.push v) fun fe' => gSimOpsT rest fe' gt
        | none => none
    | .load .w64 addrIdx =>
        match fe.getD addrIdx .any with
        | .i64 (.ptr off) =>
            match Nat.beq (Nat.land off 7) 0 && Nat.ble (Nat.add off 8) 32992 with
            | true => match gLookup8T gt off with | some v => strictChunkEnv (fe.push (.i64 v)) fun fe' => gSimOpsT rest fe' gt | none => none
            | false => none
        | _ => none
    | .load .w128 addrIdx =>
        match fe.getD addrIdx .any with
        | .i64 (.ptr off) =>
            match Nat.beq (Nat.land off 7) 0 && Nat.ble (Nat.add off 16) 32992 with
            | true => match gLookup8T gt off with | some lo => strictChunkEnv (fe.push (.v128 lo (gLookup8T gt (Nat.add off 8)))) fun fe' => gSimOpsT rest fe' gt | none => none
            | false => none
        | _ => none
    | .store .w64 addrIdx valIdx =>
        match fe.getD addrIdx .any, fe.getD valIdx .any with
        | .i64 (.ptr off), .i64 v =>
            match Nat.beq (Nat.land off 7) 0 && Nat.ble (Nat.add off 8) 32992 with
            | true => MlKemV5RejKeccak.forceTrie (gMemWrite8T gt off v) fun gt' => gSimOpsT rest fe gt'
            | false => none
        | _, _ => none
    | .store .w128 addrIdx valIdx =>
        match fe.getD addrIdx .any, fe.getD valIdx .any with
        | .i64 (.ptr off), .v128 lo hi? =>
            match Nat.beq (Nat.land off 7) 0 && Nat.ble (Nat.add off 16) 32992 with
            | true => MlKemV5RejKeccak.forceTrie (gMemWrite16T gt off lo hi?) fun gt' => gSimOpsT rest fe gt'
            | false => none
        | _, _ => none
    | .call 2 1 [dstIdx, byteIdx, lenIdx] =>
        match fe.getD dstIdx .any, fe.getD byteIdx .any, fe.getD lenIdx .any with
        | .i64 (.ptr dst), .i64 (.const bv), .i64 (.const lenBv) =>
            let len := lenBv.toNat
            match Nat.beq (bv.truncate 8).toNat 0 && Nat.beq (Nat.land dst 7) 0 && Nat.beq (Nat.land len 7) 0 && Nat.ble (Nat.add dst len) 32992 with
            | true =>
                strictChunkEnv (fe.push .any) fun fe' =>
                  MlKemV5RejKeccak.forceTrie (gMemZeroRangeT gt dst len) fun gt' =>
                    gSimOpsT rest fe' gt'
            | false => none
        | _, _, _ => none
    | _ => none

private theorem gSimOpsT_sound :
    ∀ (ops : List Op) {fe : ChunkEnv GVal} {env : List GVal} {gt : GTrie} {gm : GMem},
      ChunkEnv.Equiv fe env → GTrieEquiv gt gm →
      match gSimOpsT ops fe gt, gSimOps ops env gm with
      | none, none => True
      | some (fe', gt'), some (env', gm') => ChunkEnv.Equiv fe' env' ∧ GTrieEquiv gt' gm'
      | _, _ => False
  | [], _, _, _, _, hE, hM => ⟨hE, hM⟩
  | op :: rest, fe, env, gt, gm, hE, hM => by
    have hGet : ∀ i, fe.getD i .any = gEnvGet env i := fun i => ChunkEnv.equiv_getD hE i .any
    have hMap : ∀ xs : List VarId, xs.map (fun i => fe.getD i .any) = xs.map (gEnvGet env) :=
      fun xs => List.map_congr_left fun i _ => hGet i
    cases op with
    | pure pOp argIdxs =>
      simp only [gSimOpsT, gSimOps, ChunkEnv.getList_eq, hMap]
      cases gSimPure pOp (argIdxs.map (gEnvGet env)) with
      | none => trivial
      | some v => dsimp only; rw [strictChunkEnv_eq]; exact gSimOpsT_sound rest (ChunkEnv.equiv_push hE v) hM
    | isaRaw r argIdxs =>
      simp only [gSimOpsT, gSimOps, ChunkEnv.getList_eq, hMap]
      cases gSimRaw r (argIdxs.map (gEnvGet env)) with
      | none => trivial
      | some v => dsimp only; rw [strictChunkEnv_eq]; exact gSimOpsT_sound rest (ChunkEnv.equiv_push hE v) hM
    | load w addrIdx =>
      cases w with
      | w64 =>
        simp only [gSimOpsT, gSimOps, hGet]
        cases gEnvGet env addrIdx with
        | i64 e => cases e with
          | ptr off =>
            dsimp only []
            have hC : (Nat.beq (Nat.land off 7) 0 && Nat.ble (Nat.add off 8) 32992) = (off % 8 == 0 && Nat.ble (off + 8) 32992) := by
              rw [enc_land7_eq_mod8]; rfl
            rw [hC]; cases hc : (off % 8 == 0 && Nat.ble (off + 8) 32992) with
            | true =>
              simp only [↓reduceIte]
              have hMod : off % 8 = 0 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hc).1
              rw [gLookup8T_eq hM hMod]
              cases gLookup8 gm off with
              | none => trivial
              | some v => dsimp only []; rw [strictChunkEnv_eq]; exact gSimOpsT_sound rest (ChunkEnv.equiv_push hE (.i64 v)) hM
            | false => simp only [Bool.false_eq_true, ↓reduceIte]
          | _ => trivial
        | _ => trivial
      | w128 =>
        simp only [gSimOpsT, gSimOps, hGet]
        cases gEnvGet env addrIdx with
        | i64 e => cases e with
          | ptr off =>
            dsimp only []
            have hC : (Nat.beq (Nat.land off 7) 0 && Nat.ble (Nat.add off 16) 32992) = (off % 8 == 0 && Nat.ble (off + 16) 32992) := by
              rw [enc_land7_eq_mod8]; rfl
            rw [hC]; cases hc : (off % 8 == 0 && Nat.ble (off + 16) 32992) with
            | true =>
              simp only [↓reduceIte]
              have hMod : off % 8 = 0 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hc).1
              rw [gLookup8T_eq hM hMod, gLookup8T_eq hM (show (off + 8) % 8 = 0 by omega)]
              cases gLookup8 gm off with
              | none => trivial
              | some lo => dsimp only []; rw [strictChunkEnv_eq]; exact gSimOpsT_sound rest (ChunkEnv.equiv_push hE (.v128 lo (gLookup8 gm (off + 8)))) hM
            | false => simp only [Bool.false_eq_true, ↓reduceIte]
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | store w addrIdx valIdx =>
      cases w with
      | w64 =>
        simp only [gSimOpsT, gSimOps, hGet]
        cases gEnvGet env addrIdx with
        | i64 e => cases e with
          | ptr off => cases gEnvGet env valIdx with
            | i64 v =>
              dsimp only []
              have hC : (Nat.beq (Nat.land off 7) 0 && Nat.ble (Nat.add off 8) 32992) = (off % 8 == 0 && Nat.ble (off + 8) 32992) := by
                rw [enc_land7_eq_mod8]; rfl
              rw [hC]; cases hc : (off % 8 == 0 && Nat.ble (off + 8) 32992) with
              | true =>
                simp only [↓reduceIte, encForceTrie_eq]
                have hMod : off % 8 = 0 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hc).1
                exact gSimOpsT_sound rest hE (gMemWrite8T_equiv hM hMod v)
              | false => simp only [Bool.false_eq_true, ↓reduceIte]
            | _ => trivial
          | _ => trivial
        | _ => trivial
      | w128 =>
        simp only [gSimOpsT, gSimOps, hGet]
        cases gEnvGet env addrIdx with
        | i64 e => cases e with
          | ptr off => cases gEnvGet env valIdx with
            | v128 lo hi? =>
              dsimp only []
              have hC : (Nat.beq (Nat.land off 7) 0 && Nat.ble (Nat.add off 16) 32992) = (off % 8 == 0 && Nat.ble (off + 16) 32992) := by
                rw [enc_land7_eq_mod8]; rfl
              rw [hC]; cases hc : (off % 8 == 0 && Nat.ble (off + 16) 32992) with
              | true =>
                simp only [↓reduceIte, encForceTrie_eq]
                have hMod : off % 8 = 0 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hc).1
                exact gSimOpsT_sound rest hE (gMemWrite16T_equiv hM hMod lo hi?)
              | false => simp only [Bool.false_eq_true, ↓reduceIte]
            | _ => trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | call sym ret args =>
      cases sym with | zero => trivial | succ s1 => cases s1 with | zero => trivial | succ s2 => cases s2 with | succ _ => trivial | zero =>
      cases ret with | zero => trivial | succ r1 => cases r1 with | succ _ => trivial | zero =>
      rcases args with _ | ⟨dstIdx, _ | ⟨byteIdx, _ | ⟨lenIdx, _ | _⟩⟩⟩ <;> try trivial
      simp only [gSimOpsT, gSimOps, hGet]
      cases gEnvGet env dstIdx with
      | i64 e1 => cases e1 with
        | ptr dst => cases gEnvGet env byteIdx with
          | i64 e2 => cases e2 with
            | const bv => cases gEnvGet env lenIdx with
              | i64 e3 => cases e3 with
                | const lenBv =>
                  dsimp only []
                  have hBv0 : Nat.beq (bv.truncate 8).toNat 0 = (bv.truncate 8 == 0#8) :=
                    Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq, beq_iff_eq, ← bv_toNat_eq_iff])
                  have hC : (Nat.beq (bv.truncate 8).toNat 0 && Nat.beq (Nat.land dst 7) 0 && Nat.beq (Nat.land lenBv.toNat 7) 0 && Nat.ble (Nat.add dst lenBv.toNat) 32992) =
                      (bv.truncate 8 == 0#8 && dst % 8 == 0 && lenBv.toNat % 8 == 0 && Nat.ble (dst + lenBv.toNat) 32992) := by
                    rw [hBv0, enc_land7_eq_mod8, enc_land7_eq_mod8]; rfl
                  rw [hC]; cases hc : (bv.truncate 8 == 0#8 && dst % 8 == 0 && lenBv.toNat % 8 == 0 && Nat.ble (dst + lenBv.toNat) 32992) with
                  | true =>
                    simp only [↓reduceIte, strictChunkEnv_eq, encForceTrie_eq]
                    simp only [Bool.and_eq_true, beq_iff_eq] at hc
                    exact gSimOpsT_sound rest (ChunkEnv.equiv_push hE .any) (gMemZeroRangeT_equiv hM hc.1.1.2 hc.1.2)
                  | false => simp only [Bool.false_eq_true, ↓reduceIte]
                | _ => trivial
              | _ => trivial
            | _ => trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial

private def gSimChainT (blkTree : IdxTree V4Block) (ge : Fin 4 → Bool) (targetBid : BlockId) :
    Nat → BlockId → List GVal → GTrie → Option (List GVal × GTrie)
  | 0, _, _, _ => none
  | fuel + 1, bid, sargs, gt =>
    match Nat.beq bid targetBid with
    | true => some (sargs, gt)
    | false => match blkTree.get? bid with
      | none => none
      | some blk => match gSimOpsT blk.ops (ChunkEnv.ofArgs sargs) gt with
        | none => none
        | some (fe', gt') => match blk.term with
          | .br tgt argIdxs => gSimChainT blkTree ge targetBid fuel tgt (argIdxs.map fun i => fe'.getD i .any) gt'
          | .condBr cIdx tBid tArgs fBid fArgs => match gEvalCond ge (fe'.getD cIdx .any) with
            | some true => gSimChainT blkTree ge targetBid fuel tBid (tArgs.map fun i => fe'.getD i .any) gt'
            | some false => gSimChainT blkTree ge targetBid fuel fBid (fArgs.map fun i => fe'.getD i .any) gt'
            | none => none
          | _ => none

private theorem gSimChainT_sound (fn : V4Fn) (ge : Fin 4 → Bool) (targetBid : BlockId) :
    ∀ (fuel : Nat) (bid : BlockId) (sargs : List GVal) {gt : GTrie} {gm : GMem},
      GTrieEquiv gt gm →
      GTrieOptRel (gSimChainT (idxTreeOfList fn.blocks) ge targetBid fuel bid sargs gt) (gSimChain fn ge targetBid fuel bid sargs gm)
  | 0, _, _, _, _, _ => .none
  | fuel + 1, bid, sargs, gt, gm, hM => by
    simp only [gSimChainT, gSimChain, get?_idxTreeOfList]
    by_cases hEq : bid = targetBid
    · subst hEq; simp only [Nat.beq_refl, beq_self_eq_true, ↓reduceIte]; exact .some hM
    · have hB : Nat.beq bid targetBid = false := Bool.eq_false_iff.mpr (by simp [Nat.beq_eq, hEq])
      have hBeq : (bid == targetBid) = false := beq_eq_false_iff_ne.mpr hEq
      simp only [hB, hBeq, Bool.false_eq_true, ↓reduceIte]
      cases fn.blocks[bid]? with
      | none => exact .none
      | some blk =>
        dsimp only []
        have hOps := gSimOpsT_sound blk.ops (ChunkEnv.equiv_ofArgs sargs) hM
        cases hT : gSimOpsT blk.ops (ChunkEnv.ofArgs sargs) gt with
        | none =>
          cases hL : gSimOps blk.ops sargs.reverse gm with
          | none => exact .none
          | some _ => rw [hT, hL] at hOps; exact False.elim hOps
        | some pT =>
          cases hL : gSimOps blk.ops sargs.reverse gm with
          | none => rw [hT, hL] at hOps; exact False.elim hOps
          | some pL =>
            rw [hT, hL] at hOps; rcases pT with ⟨feT, gt'⟩; rcases pL with ⟨envL, gm'⟩
            obtain ⟨hEqE, hEqM⟩ := hOps
            have hGet : ∀ i, feT.getD i .any = gEnvGet envL i := fun i => ChunkEnv.equiv_getD hEqE i .any
            have hMap : ∀ xs : List VarId, xs.map (fun i => feT.getD i .any) = xs.map (gEnvGet envL) :=
              fun xs => List.map_congr_left fun i _ => hGet i
            cases blk.term with
            | br tgt argIdxs => simp only [hMap]; exact gSimChainT_sound fn ge targetBid fuel tgt _ hEqM
            | condBr cIdx tBid tArgs fBid fArgs =>
              simp only [hGet]
              cases gEvalCond ge (gEnvGet envL cIdx) with
              | some b => cases b <;> exact gSimChainT_sound fn ge targetBid fuel _ _ hEqM
              | none => exact .none
            | _ => exact .none

private theorem gEnvGet_matches {ctx : GCtx} {senv : List GVal} {env : List Val}
    (hEnv : List.Forall₂ (GVal.Matches ctx) senv env) (i : Nat) : (gEnvGet senv i).Matches ctx (envGet env i) := by
  induction hEnv generalizing i with
  | nil => simp [gEnvGet, envGet, GVal.Matches]
  | cons hm _ ih => cases i with | zero => exact hm | succ j => exact ih j

private theorem gEnvGetList_matches {ctx : GCtx} {senv : List GVal} {env : List Val}
    (hEnv : List.Forall₂ (GVal.Matches ctx) senv env) (idxs : List VarId) :
    List.Forall₂ (GVal.Matches ctx) (idxs.map (gEnvGet senv)) (envGetList env idxs) := by
  induction idxs with | nil => exact .nil | cons i _ ih => exact .cons (gEnvGet_matches hEnv i) ih

private theorem gSimPure_sound (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ctx : GCtx) (hAb0 : ab 0 = ctx.ab0)
    (hCntBnd : ∀ j : Fin 4, ctx.cnts j.val ≤ 271)
    {op : CorePureOp} {sargs : List GVal} {args : List Val} {res : GVal}
    (hArgs : List.Forall₂ (GVal.Matches ctx) sargs args) (hSim : gSimPure op sargs = some res) :
    res.Matches ctx (evalCorePureOp symAddr ab tls op args) := by
  have hSub0 : ∀ a c : BitVec 64, (a - c == 0#64) = (a == c) := fun a c => by
    by_cases he : a = c
    · subst he; simp
    · have hne : a - c ≠ 0#64 := fun h0 => he (by have := congrArg (· + c) h0; simpa [BitVec.sub_add_cancel] using this)
      simp [he, hne]
  have hSub0' : ∀ a c : BitVec 64, (0#64 == a - c) = (a == c) := fun a c => by
    by_cases he : a = c
    · subst he; simp
    · have hne : a - c ≠ 0#64 := fun h0 => he (by have := congrArg (· + c) h0; simpa [BitVec.sub_add_cancel] using this)
      simp [he, Ne.symm hne]
  have hClamped255 : ∀ j : Fin 4,
      ((if 256 ≤ ctx.cnts j.val then 256#64 else BitVec.ofNat 64 (ctx.cnts j.val)) == 255#64) =
      (BitVec.ofNat 64 (ctx.cnts j.val) == 255#64) := fun j => by
    have hB := hCntBnd j; by_cases h256 : 256 ≤ ctx.cnts j.val
    · have hNe : BitVec.ofNat 64 (ctx.cnts j.val) ≠ 255#64 := fun hEq => by
        have := congrArg BitVec.toNat hEq; simp only [BitVec.toNat_ofNat] at this; omega
      simp [h256, hNe]
    · simp [h256]
  have hClampedUge255 : ∀ j : Fin 4,
      decide (255 ≤ (if 256 ≤ ctx.cnts j.val then 256#64 else BitVec.ofNat 64 (ctx.cnts j.val)).toNat) =
      decide (255 ≤ (BitVec.ofNat 64 (ctx.cnts j.val)).toNat) := fun j => by
    have hB := hCntBnd j; by_cases h256 : 256 ≤ ctx.cnts j.val
    · simp [h256, BitVec.toNat_ofNat]; omega
    · simp [h256]
  have hAnd255 : ∀ j : Fin 4,
      (decide (255 ≤ (BitVec.ofNat 64 (ctx.cnts j.val)).toNat) && !(BitVec.ofNat 64 (ctx.cnts j.val) == 255#64)) =
      decide (256 ≤ ctx.cnts j.val) := fun j => by
    have hB := hCntBnd j; simp only [BitVec.toNat_ofNat]; by_cases h256 : 256 ≤ ctx.cnts j.val
    · have hNe : BitVec.ofNat 64 (ctx.cnts j.val) ≠ 255#64 := fun hEq => by
        have := congrArg BitVec.toNat hEq; simp only [BitVec.toNat_ofNat] at this; omega
      simp [h256, hNe]; omega
    · by_cases h255 : ctx.cnts j.val = 255 <;> simp [h256, h255]; omega
  unfold gSimPure at hSim; split at hSim
  · rename_i off; cases off with
    | ofNat n =>
      dsimp only [] at hSim; split at hSim
      · cases hSim; cases hArgs; simp [GVal.Matches, G64.eval, evalCorePureOp, hAb0]
      · cases hSim
    | negSucc _ => cases hSim
  · cases hSim; cases hArgs; rfl
  · cases hSim; cases hArgs; rfl
  · cases hSim; cases hArgs; exact ⟨rfl, rfl⟩
  · rename_i o c; split at hSim
    · cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_i64 hm0; obtain rfl := gM_i64 hm1
      have hC : BitVec.ofNat 64 c.toNat = c := BitVec.eq_of_toNat_eq (by simp)
      simp [GVal.Matches, G64.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.ofNat_add, hC, BitVec.add_assoc]
    · cases hSim
  · rename_i c o; split at hSim
    · cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_i64 hm0; obtain rfl := gM_i64 hm1
      have hC : BitVec.ofNat 64 c.toNat = c := BitVec.eq_of_toNat_eq (by simp)
      simp [GVal.Matches, G64.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.ofNat_add, hC, BitVec.add_comm c, BitVec.add_assoc]
    · cases hSim
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_i64 hm0; obtain rfl := gM_i64 hm1; rfl
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_i64 hm0; obtain rfl := gM_i64 hm1
    simp [GVal.Matches, G64.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.ofNat_add]
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_i64 hm0; obtain rfl := gM_i64 hm1
    simp [GVal.Matches, G64.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.add_comm, BitVec.ofNat_add]
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_i64 hm0; obtain rfl := gM_i64 hm1
    simp [GVal.Matches, G64.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt]
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_i64 hm0; obtain rfl := gM_i64 hm1
    simp [GVal.Matches, G64.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt]
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_i64 hm0; obtain rfl := gM_i64 hm1; rfl
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_i32 hm0; obtain rfl := gM_i32 hm1; rfl
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | _⟩; obtain rfl := gM_i32 hm0; rfl
  · rename_i lo hi0? hi hi1?; cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩
    obtain ⟨w0, rfl, hLo, _⟩ := gM_v128 hm0; obtain ⟨w1, rfl, hHi, _⟩ := gM_v128 hm1
    rw [ProofLib.Core.V5.evalCorePureOp_insertLane128]; dsimp only [GVal.Matches]; constructor
    · rw [← hLo]; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64, BitVec.getLsbD_extractLsb',
        Fin.val_zero, Nat.mul_zero, Nat.zero_add, hk, decide_true, Bool.true_and]
      rw [bvInsertBits_getLsbD 64 64 w0 w1 (by omega)]; simp [show ¬ (64 ≤ k ∧ k < 128) by omega]
    · rw [← hHi]; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64, BitVec.getLsbD_extractLsb',
        Fin.val_one, Nat.mul_one, Fin.val_zero, Nat.mul_zero, Nat.zero_add, hk, decide_true, Bool.true_and]
      rw [bvInsertBits_getLsbD 64 64 w0 w1 (by omega)]; simp [show 64 ≤ 64 + k ∧ 64 + k < 128 by omega]
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_i64 hm0; obtain rfl := gM_i64 hm1; rfl
  · rename_i j c; split at hSim
    · cases hSim; trivial
    · split at hSim
      · rename_i h255; have hc255 : c = 255#64 := bv_toNat_eq_iff.mp (Nat.eq_of_beq_eq_true h255)
        subst hc255; cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩
        obtain rfl := gM_i64 hm0; obtain rfl := gM_i64 hm1; rfl
      · cases hSim
  · cases hSim; trivial
  · cases hSim; trivial
  · cases hSim; trivial
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_i64 hm0; obtain rfl := gM_i64 hm1
    simp [GVal.Matches, G64.eval, evalCorePureOp, evalCmpPred, argAt, Val.asInt, hSub0]
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_i64 hm0; obtain rfl := gM_i64 hm1
    simp [GVal.Matches, G64.eval, evalCorePureOp, evalCmpPred, argAt, Val.asInt, hSub0']
  · rename_i j; split at hSim
    · rename_i hj; have hj : j < 4 := Nat.blt_eq.mp hj; cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_i64 hm0; obtain rfl := gM_i64 hm1
      simp [GVal.Matches, G64.eval, evalCorePureOp, evalCmpPred, argAt, Val.asInt, hSub0, hClamped255 ⟨j, hj⟩]
    · cases hSim
  · rename_i j; split at hSim
    · rename_i hj; have hj : j < 4 := Nat.blt_eq.mp hj; cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_i64 hm0; obtain rfl := gM_i64 hm1
      simp [GVal.Matches, G64.eval, evalCorePureOp, evalCmpPred, argAt, Val.asInt, hSub0', hClamped255 ⟨j, hj⟩]
    · cases hSim
  · rename_i j c; split at hSim
    · rename_i hc; have hc256 : c = 256#64 := bv_toNat_eq_iff.mp (Nat.eq_of_beq_eq_true hc); subst hc256
      split at hSim
      · rename_i hj; have hj : j < 4 := Nat.blt_eq.mp hj; cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_i64 hm0; obtain rfl := gM_i64 hm1
        have hB : ctx.cnts j ≤ 271 := hCntBnd ⟨j, hj⟩
        simp only [GVal.Matches, G64.eval, evalCorePureOp, evalCmpPred, argAt, Val.asInt, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, BitVec.ule,
          show (256#64 : BitVec 64).toNat = 256 from rfl, BitVec.toNat_ofNat,
          show ctx.cnts j % 2 ^ 64 = ctx.cnts j by omega]
        exact ⟨hj, trivial⟩
      · cases hSim
    · cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_i64 hm0; obtain rfl := gM_i64 hm1
      simp only [GVal.Matches, G64.eval, evalCorePureOp, evalCmpPred, argAt, Val.asInt, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, BitVec.ule]
  · rename_i j c; split at hSim
    · rename_i hc; have hc256 : c = 256#64 := bv_toNat_eq_iff.mp (Nat.eq_of_beq_eq_true hc); subst hc256
      split at hSim
      · rename_i hj; have hj : j < 4 := Nat.blt_eq.mp hj; cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_i64 hm0; obtain rfl := gM_i64 hm1
        have hB : ctx.cnts j ≤ 271 := hCntBnd ⟨j, hj⟩
        simp only [GVal.Matches, G64.eval, evalCorePureOp, evalCmpPred, argAt, Val.asInt, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, BitVec.ule]
        refine ⟨hj, ?_⟩
        by_cases h256 : 256 ≤ ctx.cnts j
        · simp [h256]
        · simp only [h256, ↓reduceIte, decide_false, show (256#64 : BitVec 64).toNat = 256 from rfl,
            BitVec.toNat_ofNat, W.bits, decide_eq_false_iff_not]; omega
      · cases hSim
    · split at hSim
      · rename_i hc; have hc255 : c = 255#64 := bv_toNat_eq_iff.mp (Nat.eq_of_beq_eq_true hc); subst hc255
        split at hSim
        · rename_i hj; have hj : j < 4 := Nat.blt_eq.mp hj; cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_i64 hm0; obtain rfl := gM_i64 hm1
          simpa only [GVal.Matches, G64.eval, evalCorePureOp, evalCmpPred, argAt, Val.asInt, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, BitVec.ule, show (255#64 : BitVec 64).toNat = 255 from rfl] using hClampedUge255 ⟨j, hj⟩
        · cases hSim
      · cases hSim
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | _⟩; obtain rfl := gM_cmpEq hm0; simp [GVal.Matches, evalCorePureOp, argAt, Val.asBool, bne]
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | _⟩; obtain rfl := gM_bool hm0; rfl
  · rename_i j; cases hSim
    exact match args, hArgs with
    | [v0], .cons hm0 .nil => by
      cases v0 with
      | bool b0 => simp only [GVal.Matches] at hm0; exact ⟨hm0.1, by simp [argAt, Val.asBool, hm0.2]⟩
      | _ => cases hm0
  · rename_i j; cases hSim
    exact match args, hArgs with
    | [v0], .cons hm0 .nil => by
      cases v0 with
      | bool b0 => simp only [GVal.Matches] at hm0; exact ⟨hm0.1, by simp [argAt, Val.asBool, hm0.2]⟩
      | _ => cases hm0
  · cases hSim; trivial
  · rename_i j j'; split at hSim
    · rename_i hjj; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hjj; obtain ⟨rfl, hj⟩ := hjj
      cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_cmpUge hm0; obtain rfl := gM_cmpNe hm1
      exact ⟨hj, by simpa [evalCorePureOp, argAt, Val.asBool, bne] using hAnd255 ⟨j, hj⟩⟩
    · cases hSim
  · rename_i j' j; split at hSim
    · rename_i hjj; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hjj; obtain ⟨rfl, hj⟩ := hjj
      cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain rfl := gM_cmpNe hm0; obtain rfl := gM_cmpUge hm1
      exact ⟨hj, by simpa [evalCorePureOp, argAt, Val.asBool, bne, Bool.and_comm] using hAnd255 ⟨j, hj⟩⟩
    · cases hSim
  · rename_i j j'; split at hSim
    · rename_i hjj; have hjj : j = j' := Nat.eq_of_beq_eq_true hjj; subst hjj; cases hSim
      exact match args, hArgs with
      | [v0, v1, v2], .cons hm0 (.cons hm1 (.cons hm2 .nil)) => by
        cases v0 with
        | bool b0 =>
          simp only [GVal.Matches] at hm0
          obtain rfl := gM_i64 hm1; obtain rfl := gM_i64 hm2
          simp only [GVal.Matches, G64.eval, evalCorePureOp, argAt, Val.asBool, hm0.2]
          by_cases h256 : 256 ≤ ctx.cnts j <;> simp [h256, G64.eval]
        | _ => cases hm0
    · cases hSim
  · cases hSim

private theorem gLane64_truncate64 (v : BitVec 128) :
    v.truncate 64 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 0 := by
  apply BitVec.eq_of_getElem_eq; intro k hk
  simp [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64, BitVec.extractLsb']

private theorem gLane64_bitops (v w : BitVec 128) (i : Fin 2) :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (v ||| w) i =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v i |||
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w i ∧
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (v ^^^ w) i =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v i ^^^
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w i ∧
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (v &&& w) i =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v i &&&
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w i := by
  refine ⟨?_, ?_, ?_⟩ <;> (fin_cases i <;> (apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64, hk]))

private theorem gLane64_fneg2d (v : BitVec 128) (i : Fin 2) :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.simdFneg2d v) i =
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v i ^^^ 0x8000000000000000#64 := by
  fin_cases i <;> simp [LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.simdFneg2d]

private theorem gPack16x8_getLsbD (f : Fin 16 → BitVec 8) (k : Nat) (hk : k < 128) :
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack16x8 f).getLsbD k =
      (f ⟨k / 8, by omega⟩).getLsbD (k % 8) := by
  have h := congrArg (fun b : BitVec 8 => b.getLsbD (k % 8))
    (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine.lane8_pack16x8 f ⟨k / 8, by omega⟩)
  simpa [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8,
    Nat.mod_lt k (by decide : 0 < 8), Nat.div_add_mod] using h

private theorem gLane64_ins8_0 (v : BitVec 128) (x : BitVec 64) :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.simdIns8 v 0 (x.truncate 8)) 0 =
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 0 &&& 0xffffffffffffff00#64) ||| (x &&& 0xff#64) ∧
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.simdIns8 v 0 (x.truncate 8)) 1 =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 1 := by
  have hMaskLo : ∀ k : Fin 8, (0xffffffffffffff00#64 : BitVec 64).getLsbD k.val = false ∧ (0xff#64 : BitVec 64).getLsbD k.val = true := by decide
  have hMaskHi : ∀ k : Fin 64, 8 ≤ k.val → (0xffffffffffffff00#64 : BitVec 64).getLsbD k.val = true ∧ (0xff#64 : BitVec 64).getLsbD k.val = false := by decide
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.simdIns8, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, Fin.val_zero, Nat.mul_zero, Nat.zero_add, hk, decide_true, Bool.true_and]
    rw [gPack16x8_getLsbD _ k (by omega)]
    by_cases h8 : k < 8
    · have hm := hMaskLo ⟨k, h8⟩; simp [Nat.div_eq_of_lt h8, Nat.mod_eq_of_lt h8, h8, hm.1, hm.2]
    · have hm := hMaskHi ⟨k, hk⟩ (show 8 ≤ k by omega)
      simp [show k / 8 ≠ 0 by omega, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8,
        hm.1, hm.2, Nat.mod_lt k (by decide : 0 < 8), Nat.div_add_mod]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.simdIns8, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64,
      BitVec.getLsbD_extractLsb', Fin.val_one, Nat.mul_one, hk, decide_true, Bool.true_and]
    rw [gPack16x8_getLsbD _ (64 + k) (by omega)]
    simp [show (64 + k) / 8 ≠ 0 by omega, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8,
      Nat.mod_lt (64 + k) (by decide : 0 < 8), Nat.div_add_mod]

private theorem arm64RawTable_isSome {r : RawId} (h : (arm64RawTable r).isSome = true) :
    ∃ eff timing retTys, arm64RawTable r = some (eff, timing, retTys) := by
  cases hT : arm64RawTable r with | none => rw [hT] at h; cases h | some x => exact ⟨x.1, x.2.1, x.2.2, rfl⟩

private theorem gSimRaw_sound (ctx : GCtx) {r : RawId} {sargs : List GVal} {args : List Val} {res : GVal}
    (hNe118 : r ≠ 0x0118) (hArgs : List.Forall₂ (GVal.Matches ctx) sargs args) (hSim : gSimRaw r sargs = some res) :
    0x100 ≤ r ∧ (∃ eff timing retTys, arm64RawTable r = some (eff, timing, retTys)) ∧
    ∃ outV : Val, arm64RawSimdEval r args = some [outV] ∧ res.Matches ctx outV := by
  unfold gSimRaw at hSim; split at hSim
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | _⟩; obtain ⟨w0, rfl, hLo, _⟩ := gM_v128 hm0
    exact ⟨by decide, arm64RawTable_isSome (by decide), _, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesExt.arm64RawSimdEval_v128ToScalar_w64 w0,
      by simp [GVal.Matches, gLane64_truncate64, hLo]⟩
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | _⟩; obtain ⟨w0, rfl, hLo, _⟩ := gM_v128 hm0
    exact ⟨by decide, arm64RawTable_isSome (by decide), _, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesExt.arm64RawSimdEval_fmovXFromD w0,
      by simp [GVal.Matches, gLane64_truncate64, hLo]⟩
  · exact absurd rfl hNe118
  · rename_i aLo aHi bLo bHi; cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩
    obtain ⟨w0, rfl, hL0, hH0⟩ := gM_v128 hm0; obtain ⟨w1, rfl, hL1, hH1⟩ := gM_v128 hm1
    refine ⟨by decide, arm64RawTable_isSome (by decide), _, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridges.arm64RawSimdEval_orr16b w0 w1, ?_⟩
    have hLo : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (w0 ||| w1) 0 = (g64Orr aLo bLo).eval ctx := by
      rw [(gLane64_bitops w0 w1 0).1, g64Orr_eval, hL0, hL1]
    cases aHi <;> cases bHi <;> try exact hLo
    exact ⟨hLo, by rw [(gLane64_bitops w0 w1 1).1, g64Orr_eval, hH0 _ rfl, hH1 _ rfl]⟩
  · rename_i dLo dHi nLo nHi mLo mHi; cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | ⟨hm2, _ | _⟩⟩⟩
    obtain ⟨w0, rfl, hL0, hH0⟩ := gM_v128 hm0; obtain ⟨w1, rfl, hL1, hH1⟩ := gM_v128 hm1; obtain ⟨w2, rfl, hL2, hH2⟩ := gM_v128 hm2
    refine ⟨by decide, arm64RawTable_isSome (by decide), _, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesExt.arm64RawSimdEval_bsl16b w0 w1 w2, ?_⟩
    have hLo : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (((w1 ^^^ w2) &&& w0) ^^^ w2) 0 = (g64Bsl dLo nLo mLo).eval ctx := by
      simp only [g64Bsl_eval, (gLane64_bitops ..).2.1, (gLane64_bitops ..).2.2, hL0, hL1, hL2]
    cases dHi <;> cases nHi <;> cases mHi <;> try exact hLo
    exact ⟨hLo, by simp only [g64Bsl_eval, (gLane64_bitops ..).2.1, (gLane64_bitops ..).2.2, hH0 _ rfl, hH1 _ rfl, hH2 _ rfl]⟩
  · rename_i dLo dHi nLo nHi mLo mHi; cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | ⟨hm2, _ | _⟩⟩⟩
    obtain ⟨w0, rfl, hL0, hH0⟩ := gM_v128 hm0; obtain ⟨w1, rfl, hL1, hH1⟩ := gM_v128 hm1; obtain ⟨w2, rfl, hL2, hH2⟩ := gM_v128 hm2
    refine ⟨by decide, arm64RawTable_isSome (by decide), _, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesExt.arm64RawSimdEval_bit16b w0 w1 w2, ?_⟩
    have hLo : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (w0 ^^^ ((w0 ^^^ w1) &&& w2)) 0 = (g64Bit dLo nLo mLo).eval ctx := by
      simp only [g64Bit_eval, (gLane64_bitops ..).2.1, (gLane64_bitops ..).2.2, hL0, hL1, hL2]
    cases dHi <;> cases nHi <;> cases mHi <;> try exact hLo
    exact ⟨hLo, by simp only [g64Bit_eval, (gLane64_bitops ..).2.1, (gLane64_bitops ..).2.2, hH0 _ rfl, hH1 _ rfl, hH2 _ rfl]⟩
  · rename_i aLo aHi; cases hSim; rcases hArgs with _ | ⟨hm0, _ | _⟩; obtain ⟨w0, rfl, hL0, hH0⟩ := gM_v128 hm0
    refine ⟨by decide, arm64RawTable_isSome (by decide), .v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.simdFneg2d w0),
      LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesExt.arm64RawSimdEval_fneg2d w0, ?_⟩
    cases aHi with
    | none => dsimp only [GVal.Matches, Option.map_none]; rw [g64Fneg_eval, gLane64_fneg2d, hL0]
    | some hi => exact ⟨by rw [g64Fneg_eval, gLane64_fneg2d, hL0], by rw [g64Fneg_eval, gLane64_fneg2d, hH0 hi rfl]⟩
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain ⟨w0, rfl, h0, _⟩ := gM_v128 hm0; obtain ⟨w1, rfl, h1, _⟩ := gM_v128 hm1
    exact ⟨by decide, arm64RawTable_isSome (by decide), .v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.simdZip1_2d w0 w1),
      LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridges.arm64RawSimdEval_zip1_2d w0 w1, ⟨by simp [h0], by simp [h1]⟩⟩
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain ⟨w0, rfl, _, hH0⟩ := gM_v128 hm0; obtain ⟨w1, rfl, _, hH1⟩ := gM_v128 hm1
    exact ⟨by decide, arm64RawTable_isSome (by decide), .v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.simdZip2_2d w0 w1),
      LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridges.arm64RawSimdEval_zip2_2d w0 w1, ⟨by simp [hH0 _ rfl], by simp [hH1 _ rfl]⟩⟩
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | _⟩; obtain ⟨w0, rfl, _, hH0⟩ := gM_v128 hm0
    refine ⟨by decide, arm64RawTable_isSome (by decide), .v128 ((LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w0 1).zeroExtend 128),
      LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesExt.arm64RawSimdEval_dupScalar_d1 w0, ?_, ?_⟩
    · rw [← hH0 _ rfl]; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64, hk, show k < 128 by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [G64.eval, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64]
  · rename_i dLo dHi x; cases hSim; rcases hArgs with _ | ⟨hm0, _ | ⟨hm1, _ | _⟩⟩; obtain ⟨w0, rfl, hL0, hH0⟩ := gM_v128 hm0; rw [gM_i64 hm1]
    refine ⟨by decide, arm64RawTable_isSome (by decide), .v128 (LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base.simdIns8 w0 0 ((x.eval ctx).truncate 8)),
      LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4.arm64RawSimdEval_ins8_0 w0 (x.eval ctx), ?_⟩
    cases dHi with
    | none => simp [GVal.Matches, g64Ins8_0_eval, gLane64_ins8_0, hL0]
    | some hi => exact ⟨by simp [g64Ins8_0_eval, gLane64_ins8_0, hL0], by simp [gLane64_ins8_0, hH0 hi rfl]⟩
  · cases hSim; rcases hArgs with _ | ⟨hm0, _ | _⟩; obtain ⟨w0, rfl, _, hH0⟩ := gM_v128 hm0
    exact ⟨by decide, arm64RawTable_isSome (by decide), _, LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesExt.arm64RawSimdEval_umov64_1 w0, hH0 _ rfl⟩
  · cases hSim

private theorem leBytes64_inj {a b : BitVec 64} (h : leBytes64 a = leBytes64 b) : a = b := by
  have h1 := congrArg (Val.decodeLE .w64) h
  rw [ProofLib.V4.Tactics.val_decodeLE_w64, ProofLib.V4.Tactics.val_decodeLE_w64] at h1; cases h1; rfl

private theorem wpOps_load_flat {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {w : MemW}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {stack : List (BitVec 8)} {off : Nat} {F : SepProp}
    (hLen : stack.length = 32992) (hOff : off + w.bytes ≤ 32992)
    (hAddr : (envGet env addrVar).as64 = ab 0 + BitVec.ofNat 64 off)
    (hCont : (ptsTo (ab 0) .full stack ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False)
        rest (Val.decodeLE w ((stack.drop off).take w.bytes) :: env) k) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False)
        (.load w addrVar :: rest) env k := by
  have hSp := ptsTo_split_slice (base := ab 0) (dq := .full) (bs := stack) (off := off) (len := w.bytes) (by omega) (by omega)
  refine AtomSep.Entails.trans (Q := ptsTo (ab 0 + BitVec.ofNat 64 off) .full ((stack.drop off).take w.bytes) ∗
      (ptsTo (ab 0) .full (stack.take off) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (off + w.bytes)) .full (stack.drop (off + w.bytes)) ∗ F))
    (by rw [hSp]; sep_perm) ?_
  refine wpOps_cons_load_erased hAddr (by rw [List.length_take, List.length_drop, hLen]; omega) ?_
  refine AtomSep.Entails.trans (Q := ptsTo (ab 0) .full stack ∗ F) (by rw [hSp]; sep_perm) hCont

private theorem wpOps_load64_flat {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {stack : List (BitVec 8)} {off : Nat} {v : BitVec 64} {F : SepProp}
    (hLen : stack.length = 32992) (hOff : off + 8 ≤ 32992)
    (hAddr : (envGet env addrVar).as64 = ab 0 + BitVec.ofNat 64 off)
    (hVal : (stack.drop off).take 8 = leBytes64 v)
    (hCont : (ptsTo (ab 0) .full stack ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False)
        rest (.int .w64 v :: env) k) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False)
        (.load .w64 addrVar :: rest) env k :=
  wpOps_load_flat hLen hOff hAddr (by simpa [MemW.bytes, hVal, ProofLib.V4.Tactics.val_decodeLE_w64] using hCont)

private theorem wpOps_store_flat {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {w : MemW}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {stack : List (BitVec 8)} {off : Nat} {patch : List (BitVec 8)} {F : SepProp}
    (hLen : stack.length = 32992) (hOff : off + w.bytes ≤ 32992)
    (hAddr : (envGet env addrVar).as64 = ab 0 + BitVec.ofNat 64 off)
    (hEnc : Val.encodeLE w (envGet env valVar) = patch) (hPLen : patch.length = w.bytes)
    (hCont : (ptsTo (ab 0) .full (updateBytes stack off patch) ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False) rest env k) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False)
        (.store w addrVar valVar :: rest) env k := by
  have hSp := ptsTo_split_slice (base := ab 0) (dq := .full) (bs := stack) (off := off) (len := w.bytes) (by omega) (by omega)
  have hMg := ptsTo_merge_slice (base := ab 0) (dq := .full) (bs := stack) (patch := patch) (off := off) (len := w.bytes) (by omega) (by omega) hPLen
  refine AtomSep.Entails.trans (Q := ptsTo (ab 0 + BitVec.ofNat 64 off) .full ((stack.drop off).take w.bytes) ∗
      (ptsTo (ab 0) .full (stack.take off) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (off + w.bytes)) .full (stack.drop (off + w.bytes)) ∗ F))
    (by rw [hSp]; sep_perm) ?_
  refine wpOps_cons_store_full_erased hAddr (by rw [List.length_take, List.length_drop, hLen]; omega) ?_
  rw [hEnc]; exact AtomSep.Entails.trans (Q := ptsTo (ab 0) .full (updateBytes stack off patch) ∗ F) (by rw [← hMg]; sep_perm) hCont

private theorem wpOps_store64_flat {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {stack : List (BitVec 8)} {off : Nat} {v : BitVec 64} {F : SepProp}
    (hLen : stack.length = 32992) (hOff : off + 8 ≤ 32992)
    (hAddr : (envGet env addrVar).as64 = ab 0 + BitVec.ofNat 64 off) (hVal : envGet env valVar = .int .w64 v)
    (hCont : (ptsTo (ab 0) .full (updateBytes stack off (leBytes64 v)) ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False) rest env k) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False)
        (.store .w64 addrVar valVar :: rest) env k :=
  wpOps_store_flat hLen hOff hAddr (by rw [hVal, ProofLib.V4.Tactics.val_encodeLE_w64]) rfl hCont

private theorem wpOps_memset0_flat {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {dstIdx byteIdx lenIdx : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {stack : List (BitVec 8)} {dst : Nat} {bv lenBv : BitVec 64} {F : SepProp}
    (hLen : stack.length = 32992) (hBnd : dst + lenBv.toNat ≤ 32992) (hByte0 : bv.truncate 8 = 0#8)
    (hArgs : envGetList env [dstIdx, byteIdx, lenIdx] = [.int .w64 (ab 0 + BitVec.ofNat 64 dst), .int .w64 bv, .int .w64 lenBv])
    (hCont : ∀ x : BitVec 64, (ptsTo (ab 0) .full (updateBytes stack dst (List.replicate lenBv.toNat 0#8)) ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False) rest (.int .w64 x :: env) k) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False)
        (.call 2 1 [dstIdx, byteIdx, lenIdx] :: rest) env k := by
  let oldSlice := (stack.drop dst).take lenBv.toNat
  have hOldLen : oldSlice.length = lenBv.toNat := by rw [List.length_take, List.length_drop, hLen]; omega
  have hSp := ptsTo_split_slice (base := ab 0) (dq := .full) (bs := stack) (off := dst) (len := lenBv.toNat) (by omega) (by omega)
  have hMg := ptsTo_merge_slice (base := ab 0) (dq := .full) (bs := stack) (patch := List.replicate lenBv.toNat 0#8) (off := dst) (len := lenBv.toNat) (by omega) (by omega) List.length_replicate
  let F2 := ptsTo (ab 0) .full (stack.take dst) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (dst + lenBv.toNat)) .full (stack.drop (dst + lenBv.toNat)) ∗ F
  have hW3 : ∀ v0 v1 v2 : Val, let rb := writeCallConvLocs {} (aapcs64CallConv 3 1 0 0 false).argLocs [v0, v1, v2]; rb.x0 = v0.as64 ∧ rb.x1 = v1.as64 ∧ rb.x2 = v2.as64 := fun _ _ _ => ⟨rfl, rfl, rfl⟩
  have hWR : ∀ x : BitVec 64, (writeCallConvLocs {} (aapcs64CallConv 3 1 0 0 false).retLocs [.int .w64 x]).x0 = x := fun _ => rfl
  obtain ⟨hx0, hx1, hx2⟩ := hW3 (.int .w64 (ab 0 + BitVec.ofNat 64 dst)) (.int .w64 bv) (.int .w64 lenBv)
  refine AtomSep.Entails.trans (Q := (ofAbiSpecRet1 1 (aapcs64CallConv 3 1 0 0 false) (memsetSpec oldSlice)).pre (envGetList env [dstIdx, byteIdx, lenIdx]) ∗ F2) ?_
    (wpOps_cons_call_erased (Or.inr ⟨oldSlice, rfl⟩) fun retVals => ?_)
  · rw [hArgs]; dsimp only [ofAbiSpecRet1, memsetSpec]; rw [hx0, hx2]
    refine AtomSep.Entails.trans (Q := ptsTo (ab 0 + BitVec.ofNat 64 dst) .full oldSlice ∗ F2) (by dsimp only [F2, oldSlice]; rw [hSp]; sep_perm)
      (sepConj_mono_left _ (AtomSep.Entails.trans (ProofLib.Arm64.V4.Bridges.shallow_ptsTo_noWrap _ _ _)
        (pure_sepConj_elim_left fun hNW => pure_sepConj_intro_left ⟨hOldLen, by rw [← hOldLen]; exact hNW⟩ (AtomSep.Entails.refl _))))
  · rw [hArgs]; dsimp only [ofAbiSpecRet1, memsetSpec]
    rcases retVals with _ | ⟨rv, _ | _⟩ <;> try exact sepConj_pure_false_right
    rcases rv with ⟨ww, x⟩ | _ | _ <;> try exact sepConj_pure_false_right
    cases ww <;> try exact sepConj_pure_false_right
    dsimp only []; rw [hx0, hx1, hx2, hWR]; dsimp only [Val.as64]; rw [hByte0]
    refine AtomSep.Entails.trans (Q := ⌜x = ab 0 + BitVec.ofNat 64 dst⌝ ∗
        (ptsTo (ab 0 + BitVec.ofNat 64 dst) .full (List.replicate lenBv.toNat 0#8) ∗ F2)) (by sep_perm) (pure_sepConj_elim_left fun _ => ?_)
    exact AtomSep.Entails.trans (Q := ptsTo (ab 0) .full (updateBytes stack dst (List.replicate lenBv.toNat 0#8)) ∗ F) (by dsimp only [F2]; rw [← hMg]; sep_perm) (hCont x)

private theorem gSimOps_sound (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (ctx : GCtx) (hAb0 : ab 0 = ctx.ab0)
    (hCntBnd : ∀ j : Fin 4, ctx.cnts j.val ≤ 271)
    {ops : List Op} {senv senv' : List GVal} {gm gm' : GMem} {env : List Val} {stack : List (BitVec 8)} {F : SepProp} {k : List Val → SepProp}
    (hSim : gSimOps ops senv gm = some (senv', gm'))
    (hEnv : List.Forall₂ (GVal.Matches ctx) senv env) (hMem : GMemMatches ctx gm stack)
    (hCont : ∀ env' stack', List.Forall₂ (GVal.Matches ctx) senv' env' → GMemMatches ctx gm' stack' → (ptsTo (ab 0) .full stack' ∗ F) ⊢ k env') :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False) ops env k := by
  induction ops generalizing senv gm env stack with
  | nil => cases hSim; exact wpOps_nil_erased (hCont env stack hEnv hMem)
  | cons op rest ih =>
    cases op with
    | pure pOp argIdxs =>
      simp only [gSimOps] at hSim
      cases hP : gSimPure pOp (argIdxs.map (gEnvGet senv)) with
      | none => rw [hP] at hSim; cases hSim
      | some sv =>
        rw [hP] at hSim; refine wpOps_cons_pure_erased ?_
        exact ih hSim (.cons (gSimPure_sound (kyberEncDivEnvCtx pl).symAddr ab 0#64 ctx hAb0 hCntBnd (gEnvGetList_matches hEnv argIdxs) hP) hEnv) hMem
    | isaRaw r argIdxs =>
      simp only [gSimOps] at hSim
      cases hR : gSimRaw r (argIdxs.map (gEnvGet senv)) with
      | none => rw [hR] at hSim; cases hSim
      | some sv =>
        rw [hR] at hSim
        by_cases h118 : r = 0x0118
        · subst h118
          rcases argIdxs with _ | ⟨a0, _ | _⟩ <;> try (simp [gSimRaw] at hR; done)
          simp only [List.map_cons, List.map_nil] at hR
          cases h0 : gEnvGet senv a0 with
          | v128 lo hi? =>
            rw [h0] at hR; simp only [gSimRaw] at hR; cases hR
            have hM0 := gEnvGet_matches hEnv a0; rw [h0] at hM0
            obtain ⟨w0, hE0, hLo, _⟩ := gM_v128 hM0
            refine ProofLib.Arm64.V5.wpOps_isaRaw_preserveLow64 (by rw [ProofLib.Core.V5.envGetList_cons, ProofLib.Core.V5.envGetList_nil, hE0]) fun v' hTrunc => ?_
            exact ih hSim (.cons (by dsimp only [GVal.Matches]; rw [← gLane64_truncate64, hTrunc, gLane64_truncate64, hLo]) hEnv) hMem
          | _ => rw [h0] at hR; simp [gSimRaw] at hR
        · obtain ⟨hGeR, ⟨_, _, _, hTab⟩, outV, hEv, hOutM⟩ := gSimRaw_sound ctx h118 (gEnvGetList_matches hEnv argIdxs) hR
          refine wpOps_cons_isaRaw_erased hTab fun outs hRel _ => ?_
          have hOuts := ProofLib.Arm64.V4.arm64RawRel_simd_eq_of_eval { tlsBase := 0#64 } hGeR hRel hEv; subst hOuts
          exact ih hSim (.cons hOutM hEnv) hMem
    | load w addrIdx =>
      cases w with
      | w64 =>
        simp only [gSimOps] at hSim; split at hSim; swap; · cases hSim
        rename_i off hA; split at hSim; swap; · cases hSim
        cases hL : gLookup8 gm off with
        | none => rw [hL] at hSim; cases hSim
        | some gv =>
          rw [hL] at hSim; obtain ⟨_, hOBnd, hOSl⟩ := hMem.2 (off, gv) (gLookup8_mem hL)
          have hAddrM := gEnvGet_matches hEnv addrIdx; rw [hA] at hAddrM
          refine wpOps_load64_flat hMem.1 hOBnd (by rw [gM_i64 hAddrM]; simp [Val.as64, G64.eval, hAb0]) hOSl ?_
          exact ih hSim (.cons rfl hEnv) hMem
      | w128 =>
        simp only [gSimOps] at hSim; split at hSim; swap; · cases hSim
        rename_i off hA; split at hSim; swap; · cases hSim
        rename_i hCond; simp only [Bool.and_eq_true, beq_iff_eq] at hCond; have hOBnd : off + 16 ≤ 32992 := Nat.le_of_ble_eq_true hCond.2
        cases hL : gLookup8 gm off with
        | none => rw [hL] at hSim; cases hSim
        | some lo =>
          rw [hL] at hSim; obtain ⟨_, _, hLoSl⟩ := hMem.2 (off, lo) (gLookup8_mem hL)
          have hAddrM := gEnvGet_matches hEnv addrIdx; rw [hA] at hAddrM
          refine wpOps_load_flat (w := .w128) hMem.1 hOBnd (by rw [gM_i64 hAddrM]; simp [Val.as64, G64.eval, hAb0]) ?_
          have hSlLen : ((stack.drop off).take 16).length = 16 := by rw [List.length_take, List.length_drop, hMem.1]; omega
          let w128 := decodeW128 ((stack.drop off).take 16)
          have hEnc : leBytes128 w128 = (stack.drop off).take 16 := leBytes128_decodeW128 hSlLen
          rw [show Val.decodeLE .w128 ((stack.drop off).take 16) = .v128 w128 by rw [← hEnc, ProofLib.V4.Tactics.val_decodeLE_w128]]
          have hLanes : leBytes64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w128 0) ++
              leBytes64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w128 1) = (stack.drop off).take 16 := by
            rw [← leBytes128_eq_append_lanes, hEnc]
          have hLane0 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w128 0 = lo.eval ctx := by
            apply leBytes64_inj; have h1 := congrArg (List.take 8) hLanes
            simpa [List.take_append_of_le_length, leBytes64, List.take_take, hLoSl] using h1
          have hVM : (GVal.v128 lo (gLookup8 gm (off + 8))).Matches ctx (.v128 w128) := by
            cases hL2 : gLookup8 gm (off + 8) with
            | none => exact hLane0
            | some hi =>
              obtain ⟨_, _, hHiSl⟩ := hMem.2 (off + 8, hi) (gLookup8_mem hL2)
              refine ⟨hLane0, leBytes64_inj ?_⟩; have h1 := congrArg (List.drop 8) hLanes
              have hD8 : (stack.drop off).drop 8 = stack.drop (off + 8) := by rw [List.drop_drop, Nat.add_comm]
              rw [List.drop_append_of_le_length (by simp [leBytes64]), List.drop_take, hD8, show 16 - 8 = 8 by decide, hHiSl] at h1
              simpa [leBytes64] using h1
          exact ih hSim (.cons hVM hEnv) hMem
      | w8 | w16 | w32 => simp [gSimOps] at hSim
    | store w addrIdx valIdx =>
      cases w with
      | w64 =>
        simp only [gSimOps] at hSim; split at hSim; swap; · cases hSim
        rename_i off gv hA hV; split at hSim; swap; · cases hSim
        rename_i hCond; simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        have hAddrM := gEnvGet_matches hEnv addrIdx; rw [hA] at hAddrM
        have hValM := gEnvGet_matches hEnv valIdx; rw [hV] at hValM
        refine wpOps_store64_flat hMem.1 (Nat.le_of_ble_eq_true hCond.2)
          (by rw [gM_i64 hAddrM]; simp [Val.as64, G64.eval, hAb0]) (gM_i64 hValM) ?_
        exact ih hSim hEnv (gMemMatches_write8 hMem hCond.1 (Nat.le_of_ble_eq_true hCond.2))
      | w128 =>
        simp only [gSimOps] at hSim; split at hSim; swap; · cases hSim
        rename_i off lo hi? hA hV; split at hSim; swap; · cases hSim
        rename_i hCond; simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        have hOBnd : off + 16 ≤ 32992 := Nat.le_of_ble_eq_true hCond.2
        have hAddrM := gEnvGet_matches hEnv addrIdx; rw [hA] at hAddrM
        have hValM := gEnvGet_matches hEnv valIdx; rw [hV] at hValM
        obtain ⟨w128, hEV, _⟩ := gM_v128 hValM; rw [hEV] at hValM
        refine wpOps_store_flat (w := .w128) hMem.1 hOBnd (by rw [gM_i64 hAddrM]; simp [Val.as64, G64.eval, hAb0])
          (by rw [hEV, ProofLib.V4.Tactics.val_encodeLE_w128]) rfl ?_
        exact ih hSim hEnv (gMemMatches_write16 hMem hCond.1 hOBnd hValM)
      | w8 | w16 | w32 => simp [gSimOps] at hSim
    | call sym ccId argIdxs =>
      by_cases hSym : sym = 2
      · subst hSym
        by_cases hCc : ccId = 1
        · subst hCc
          rcases argIdxs with _ | ⟨dstIdx, _ | ⟨byteIdx, _ | ⟨lenIdx, _ | _⟩⟩⟩ <;> try (simp [gSimOps] at hSim; done)
          simp only [gSimOps] at hSim
          cases hD : gEnvGet senv dstIdx with
          | i64 d64 =>
            cases d64 with
            | ptr dst =>
              cases hB : gEnvGet senv byteIdx with
              | i64 b64 =>
                cases b64 with
                | const bv =>
                  cases hL : gEnvGet senv lenIdx with
                  | i64 l64 =>
                    cases l64 with
                    | const lenBv =>
                      rw [hD, hB, hL] at hSim; dsimp only [] at hSim; split at hSim; swap; · cases hSim
                      rename_i hCond; simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                      have hDM := gEnvGet_matches hEnv dstIdx; rw [hD] at hDM
                      have hBM := gEnvGet_matches hEnv byteIdx; rw [hB] at hBM
                      have hLM := gEnvGet_matches hEnv lenIdx; rw [hL] at hLM
                      have hArgList : envGetList env [dstIdx, byteIdx, lenIdx] = [.int .w64 (ab 0 + BitVec.ofNat 64 dst), .int .w64 bv, .int .w64 lenBv] := by
                        dsimp only [envGetList, List.map]; rw [gM_i64 hDM, gM_i64 hBM, gM_i64 hLM, hAb0]; rfl
                      refine wpOps_memset0_flat hMem.1 (Nat.le_of_ble_eq_true hCond.2) hCond.1.1.1 hArgList fun _ => ?_
                      exact ih hSim (.cons trivial hEnv) (gMemMatches_zeroRange hMem hCond.1.1.2 hCond.1.2 (Nat.le_of_ble_eq_true hCond.2))
                    | _ => rw [hD, hB, hL] at hSim; cases hSim
                  | _ => rw [hD, hB, hL] at hSim; cases hSim
                | _ => rw [hD, hB] at hSim; cases hSim
              | _ => rw [hD, hB] at hSim; cases hSim
            | _ => rw [hD] at hSim; cases hSim
          | _ => rw [hD] at hSim; cases hSim
        · simp [gSimOps, hCc] at hSim
      · simp [gSimOps, hSym] at hSim
    | _ => simp [gSimOps] at hSim

private theorem gSimChain_step (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (ctx : GCtx) (ge : Fin 4 → Bool) (hAb0 : ab 0 = ctx.ab0)
    (hCntBnd : ∀ j : Fin 4, ctx.cnts j.val ≤ 271) (hGe : ∀ j : Fin 4, ge j = decide (256 ≤ ctx.cnts j.val))
    {jump : BlockId → List Val → SepProp} {targetBid : BlockId} {fuel : Nat} {bid : BlockId}
    {sargs sargs' : List GVal} {gm gm' : GMem} {args : List Val} {stack : List (BitVec 8)} {F : SepProp}
    (hNe : bid ≠ targetBid)
    (hSim : gSimChain mlkemV5KyberEnc_l1 ge targetBid (fuel + 1) bid sargs gm = some (sargs', gm'))
    (hArgs : List.Forall₂ (GVal.Matches ctx) sargs args) (hMem : GMemMatches ctx gm stack)
    (hNext : ∀ b' sa' gm1 a' st', gSimChain mlkemV5KyberEnc_l1 ge targetBid fuel b' sa' gm1 = some (sargs', gm') →
      List.Forall₂ (GVal.Matches ctx) sa' a' → GMemMatches ctx gm1 st' → (ptsTo (ab 0) .full st' ∗ F) ⊢ jump b' a') :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ wpPStep (kyberEncDivEnvCtx pl) ab jump bid args := by
  simp only [gSimChain, beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte] at hSim
  cases hBlk : mlkemV5KyberEnc_l1.blocks[bid]? with
  | none => rw [hBlk] at hSim; cases hSim
  | some blk =>
    rw [hBlk] at hSim; dsimp only at hSim
    cases hOps : gSimOps blk.ops sargs.reverse gm with
    | none => rw [hOps] at hSim; cases hSim
    | some p =>
      rcases p with ⟨env', gmMid⟩; rw [hOps] at hSim; dsimp only at hSim
      dsimp only [wpPStep, wpBlockStep]; rw [hBlk]
      change _ ⊢ emp ∗ wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False) blk.ops args.reverse _
      rw [emp_sepConj]
      refine gSimOps_sound pl ab ctx hAb0 hCntBnd hOps (forall2_reverse hArgs) hMem fun cenv' stackMid hEnv' hMemMid => ?_
      cases hTerm : blk.term with
      | br tgt argIdxs =>
        rw [hTerm] at hSim; exact wpTerm_br_erased (hNext tgt _ gmMid _ stackMid hSim (gEnvGetList_matches hEnv' argIdxs) hMemMid)
      | condBr cIdx tBid tArgs fBid fArgs =>
        rw [hTerm] at hSim; dsimp only at hSim
        cases hC : gEvalCond ge (gEnvGet env' cIdx) with
        | none => rw [hC] at hSim; cases hSim
        | some b =>
          rw [hC] at hSim
          have hCEq := gEvalCond_matches hGe (gEnvGet_matches hEnv' cIdx) hC
          cases b with
          | true => exact wpTerm_condBr_true_erased (by rw [hCEq]) (hNext tBid _ gmMid _ stackMid hSim (gEnvGetList_matches hEnv' tArgs) hMemMid)
          | false => exact wpTerm_condBr_false_erased (by rw [hCEq]) (hNext fBid _ gmMid _ stackMid hSim (gEnvGetList_matches hEnv' fArgs) hMemMid)
      | _ => rw [hTerm] at hSim; cases hSim

private theorem gSimChain_sound (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (ctx : GCtx) (ge : Fin 4 → Bool) (hAb0 : ab 0 = ctx.ab0)
    (hCntBnd : ∀ j : Fin 4, ctx.cnts j.val ≤ 271) (hGe : ∀ j : Fin 4, ge j = decide (256 ≤ ctx.cnts j.val))
    {jump : BlockId → List Val → SepProp} (hStepJ : ∀ b vs, wpPStep (kyberEncDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    {targetBid : BlockId} {fuel : Nat} {bid : BlockId}
    {sargs sargs' : List GVal} {gm gm' : GMem} {args : List Val} {stack : List (BitVec 8)} {F : SepProp}
    (hSim : gSimChain mlkemV5KyberEnc_l1 ge targetBid fuel bid sargs gm = some (sargs', gm'))
    (hArgs : List.Forall₂ (GVal.Matches ctx) sargs args) (hMem : GMemMatches ctx gm stack)
    (hCont : ∀ args' stack', List.Forall₂ (GVal.Matches ctx) sargs' args' → GMemMatches ctx gm' stack' → (ptsTo (ab 0) .full stack' ∗ F) ⊢ jump targetBid args') :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ jump bid args := by
  induction fuel generalizing bid sargs gm args stack with
  | zero => simp [gSimChain] at hSim
  | succ fuel ih =>
    by_cases hEq : bid = targetBid
    · subst hEq; simp only [gSimChain, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hSim
      rcases hSim with ⟨rfl, rfl⟩; exact hCont args stack hArgs hMem
    · exact AtomSep.Entails.trans (gSimChain_step pl ab ctx ge hAb0 hCntBnd hGe hEq hSim hArgs hMem
        fun _ _ _ _ _ hs ha hm => ih hs ha hm) (hStepJ bid args)

private theorem gSimChain_step1_sound (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (ctx : GCtx) (ge : Fin 4 → Bool) (hAb0 : ab 0 = ctx.ab0)
    (hCntBnd : ∀ j : Fin 4, ctx.cnts j.val ≤ 271) (hGe : ∀ j : Fin 4, ge j = decide (256 ≤ ctx.cnts j.val))
    {jump : BlockId → List Val → SepProp} (hStepJ : ∀ b vs, wpPStep (kyberEncDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    {targetBid : BlockId} {fuel : Nat} {bid : BlockId}
    {sargs sargs' : List GVal} {gm gm' : GMem} {args : List Val} {stack : List (BitVec 8)} {F : SepProp}
    (hNe : bid ≠ targetBid)
    (hSim : gSimChain mlkemV5KyberEnc_l1 ge targetBid (fuel + 1) bid sargs gm = some (sargs', gm'))
    (hArgs : List.Forall₂ (GVal.Matches ctx) sargs args) (hMem : GMemMatches ctx gm stack)
    (hCont : ∀ args' stack', List.Forall₂ (GVal.Matches ctx) sargs' args' → GMemMatches ctx gm' stack' → (ptsTo (ab 0) .full stack' ∗ F) ⊢ jump targetBid args') :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ wpPStep (kyberEncDivEnvCtx pl) ab jump bid args :=
  gSimChain_step pl ab ctx ge hAb0 hCntBnd hGe hNe hSim hArgs hMem
    fun _ _ _ _ _ hs ha hm => gSimChain_sound pl ab ctx ge hAb0 hCntBnd hGe hStepJ hs ha hm hCont

/-! ### Section 3E.3: `GSim` + `MlKemV5RejKeccak` Flat Keccak-24 Bridge (`wpGSimKLoop`) -/

private def gFindPass {α : Type} (idx : Nat) : List (KParamDesc × α) → Option α
  | [] => none
  | (.pass i, v) :: rest => if i == idx then some v else gFindPass idx rest
  | _ :: rest => gFindPass idx rest

private def gPassIdxList : List KParamDesc → List Nat
  | [] => []
  | .pass i :: rest => i :: gPassIdxList rest
  | _ :: rest => gPassIdxList rest

private def gNoDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && gNoDupNat xs

private def gCheckKParams (inLanes : Nat → G64 × G64) :
    List KParamDesc → List GVal → Bool
  | [], [] => true
  | .rcOff :: ps, .i64 (.const 0#64) :: vs => gCheckKParams inLanes ps vs
  | .rcBase :: ps, .i64 .rcBase :: vs => gCheckKParams inLanes ps vs
  | .lane k :: ps, .v128 lo (some hi) :: vs =>
      (lo == (inLanes k).1) && (hi == (inLanes k).2) &&
        Nat.blt k 25 && gCheckKParams inLanes ps vs
  | .pass _ :: ps, _ :: vs => gCheckKParams inLanes ps vs
  | _, _ => false

private def gCheckKSlots (inLanes : Nat → G64 × G64) (gm : GMem) :
    List (Nat × Option Nat × Option Nat) → Bool
  | [] => true
  | (o, inL, _) :: rest =>
      (o % 8 == 0) && Nat.ble (o + 16) 32992 &&
      (match inL with
       | none => true
       | some k =>
           Nat.blt k 25 &&
           (gLookup8 gm o == some (inLanes k).1) &&
           (gLookup8 gm (o + 8) == some (inLanes k).2)) &&
      gCheckKSlots inLanes gm rest

private def gApplyKSlotsOut (slots : List (Nat × Option Nat × Option Nat))
    (st0 st1 : Nat) (gm : GMem) : GMem :=
  let gmDrop := gm.filter fun p => slots.all fun s =>
    Nat.ble (p.1 + 8) s.1 || Nat.ble (s.1 + 16) p.1
  let gmNew := slots.flatMap fun (o, _, outL) =>
    match outL with
    | none => []
    | some k => [(o, G64.lane st0 k), (o + 8, G64.lane st1 k)]
  gmNew ++ gmDrop

private def gEvalKExitArgs (passSargs : List GVal) (st0 st1 : Nat) : List KExitDesc → List GVal
  | [] => []
  | .lane k :: rest => .v128 (.lane st0 k) (some (.lane st1 k)) :: gEvalKExitArgs passSargs st0 st1 rest
  | .rcBase :: rest => .i64 .rcBase :: gEvalKExitArgs passSargs st0 st1 rest
  | .abOff off :: rest => .i64 (.ptr off.toNat) :: gEvalKExitArgs passSargs st0 st1 rest
  | .pass i :: rest => passSargs.getD i .any :: gEvalKExitArgs passSargs st0 st1 rest

private def gStepKLoop (spec : KeccakLoopCfg) (inLanes : Nat → G64 × G64) (st0 st1 : Nat)
    (sargs : List GVal) (gm : GMem) : Option (List GVal × GMem) :=
  let pairs := spec.params.zip sargs
  let maxPass := spec.params.foldl (fun m p => match p with | .pass i => max m (i + 1) | _ => m) 0
  let passSargs := (List.range maxPass).map fun i => (gFindPass i pairs).getD .any
  if gNoDupNat (gPassIdxList spec.params) &&
     gCheckKParams inLanes spec.params sargs &&
     gCheckKSlots inLanes gm spec.slots &&
     spec.params.all (fun | .pass i => Nat.blt i maxPass | _ => true) &&
     spec.exitArgs.all (fun | .pass i => Nat.blt i maxPass | .abOff _ => false | _ => true) then
    some (gEvalKExitArgs passSargs st0 st1 spec.exitArgs, gApplyKSlotsOut spec.slots st0 st1 gm)
  else none

private def gCheckKParamsFast (inLanes : Nat → G64 × G64) : List KParamDesc → List GVal → Bool
  | [], [] => true
  | .rcOff :: ps, .i64 (.const 0#64) :: vs => gCheckKParamsFast inLanes ps vs
  | .rcBase :: ps, .i64 .rcBase :: vs => gCheckKParamsFast inLanes ps vs
  | .lane k :: ps, .v128 lo (some hi) :: vs =>
      g64Beq lo (inLanes k).1 && g64Beq hi (inLanes k).2 && Nat.blt k 25 && gCheckKParamsFast inLanes ps vs
  | .pass _ :: ps, _ :: vs => gCheckKParamsFast inLanes ps vs
  | _, _ => false

private theorem gCheckKParamsFast_eq (inLanes : Nat → G64 × G64) :
    ∀ (ps : List KParamDesc) (vs : List GVal), gCheckKParamsFast inLanes ps vs = gCheckKParams inLanes ps vs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | p :: _, [] => by cases p <;> rfl
  | p :: ps, v :: vs => by
    cases p with
    | rcOff =>
      cases v with
      | i64 e =>
        cases e with
        | const c =>
          by_cases hc : c = 0#64
          · subst hc; exact gCheckKParamsFast_eq inLanes ps vs
          · simp [gCheckKParamsFast, gCheckKParams, hc]
        | _ => rfl
      | _ => rfl
    | rcBase =>
      cases v with
      | i64 e => cases e with | rcBase => exact gCheckKParamsFast_eq inLanes ps vs | _ => rfl
      | _ => rfl
    | lane k =>
      cases v with
      | v128 lo hi => cases hi with | none => rfl | some hi => simp only [gCheckKParamsFast, gCheckKParams, g64Beq_eq_beq, gCheckKParamsFast_eq inLanes ps vs]
      | _ => rfl
    | pass _ => exact gCheckKParamsFast_eq inLanes ps vs
    | abOff _ => rfl

private def gCheckKSlotsT (inLanes : Nat → G64 × G64) (gt : GTrie) :
    List (Nat × Option Nat × Option Nat) → Bool
  | [] => true
  | (o, inL, _) :: rest =>
      Nat.beq (Nat.mod o 8) 0 && Nat.ble (Nat.add o 16) 32992 &&
      (match inL with
       | none => true
       | some k =>
           Nat.blt k 25 &&
           optG64Beq (gLookup8T gt o) (some (inLanes k).1) &&
           optG64Beq (gLookup8T gt (Nat.add o 8)) (some (inLanes k).2)) &&
      gCheckKSlotsT inLanes gt rest

private theorem gCheckKSlotsT_eq (inLanes : Nat → G64 × G64) {gt : GTrie} {gm : GMem} (hM : GTrieEquiv gt gm) :
    ∀ slots : List (Nat × Option Nat × Option Nat), gCheckKSlotsT inLanes gt slots = gCheckKSlots inLanes gm slots
  | [] => rfl
  | (o, inL, outL) :: rest => by
    simp only [gCheckKSlotsT, gCheckKSlots, gCheckKSlotsT_eq inLanes hM rest]
    have hModEq : Nat.beq (Nat.mod o 8) 0 = (o % 8 == 0) := rfl
    rw [hModEq]
    by_cases hMod : (o % 8 == 0) = true
    · have hM8 : o % 8 = 0 := beq_iff_eq.mp hMod
      have hM16 : (o + 8) % 8 = 0 := by omega
      cases inL with
      | none => simp [hMod]
      | some k => simp only [hMod, Bool.true_and, optG64Beq_eq_beq, gLookup8T_eq hM hM8, gLookup8T_eq hM hM16]
    · simp [hMod]

private def gDropKSlotsT (gt : GTrie) : List (Nat × Option Nat × Option Nat) → GTrie
  | [] => gt
  | (o, _, _) :: rest =>
      let k := Nat.shiftRight o 3
      gDropKSlotsT ((gt.set k none).set (Nat.add k 1) none) rest

private theorem gDropKSlotsT_get? :
    ∀ (slots : List (Nat × Option Nat × Option Nat)) (gt : GTrie) (k : Nat),
      (∀ s ∈ slots, s.1 % 8 = 0) →
      (gDropKSlotsT gt slots).get? k =
        if slots.all (fun s => Nat.ble (8 * k + 8) s.1 || Nat.ble (s.1 + 16) (8 * k)) then gt.get? k else none
  | [], gt, _, _ => by simp [gDropKSlotsT]
  | (o, inL, outL) :: rest, gt, k, hAl => by
    have ho : o % 8 = 0 := hAl (o, inL, outL) (List.mem_cons_self ..)
    have hRest := gDropKSlotsT_get? rest ((gt.set (Nat.shiftRight o 3) none).set (Nat.add (Nat.shiftRight o 3) 1) none) k
      (fun s hs => hAl s (List.mem_cons_of_mem _ hs))
    rw [gDropKSlotsT, hRest, NatTrie.get?_set, NatTrie.get?_set, nat_shr3_eq]
    have hDisj : (Nat.ble (8 * k + 8) o || Nat.ble (o + 16) (8 * k)) = true ↔ (k ≠ o / 8 ∧ k ≠ o / 8 + 1) := by
      simp only [Bool.or_eq_true, Nat.ble_eq]; omega
    simp only [List.all_cons, show Nat.add (o / 8) 1 = o / 8 + 1 from rfl]
    by_cases h1 : (Nat.ble (8 * k + 8) o || Nat.ble (o + 16) (8 * k)) = true
    · obtain ⟨hNe0, hNe1⟩ := hDisj.mp h1
      simp only [h1, Bool.true_and, hNe0, hNe1, ↓reduceIte]
    · have hOr : k = o / 8 ∨ k = o / 8 + 1 := by
        by_contra hN; push Not at hN; exact h1 (hDisj.mpr hN)
      rcases hOr with rfl | rfl <;> simp [h1]

private def gWriteKSlotsT (st0 st1 : Nat) (gt : GTrie) : List (Nat × Option Nat × Option Nat) → GTrie
  | [] => gt
  | (o, _, outL) :: rest =>
      let gt' := gWriteKSlotsT st0 st1 gt rest
      match outL with
      | none => gt'
      | some k =>
          let ok := Nat.shiftRight o 3
          (gt'.set (Nat.add ok 1) (some (.lane st1 k))).set ok (some (.lane st0 k))

private theorem gWriteKSlotsT_get? (st0 st1 : Nat) (gt : GTrie) :
    ∀ (slots : List (Nat × Option Nat × Option Nat)) (off : Nat),
      (∀ s ∈ slots, s.1 % 8 = 0) → off % 8 = 0 →
      (gWriteKSlotsT st0 st1 gt slots).get? (off / 8) =
        match gLookup8 (slots.flatMap fun (o, _, outL) => match outL with | none => [] | some k => [(o, G64.lane st0 k), (o + 8, G64.lane st1 k)]) off with
        | some v => some v
        | none => gt.get? (off / 8)
  | [], _, _, _ => rfl
  | (o, inL, outL) :: rest, off, hAl, hOff => by
    have ho : o % 8 = 0 := hAl (o, inL, outL) (List.mem_cons_self ..)
    have hRest := gWriteKSlotsT_get? st0 st1 gt rest off (fun s hs => hAl s (List.mem_cons_of_mem _ hs)) hOff
    cases outL with
    | none => simpa only [gWriteKSlotsT, List.flatMap_cons, List.nil_append] using hRest
    | some k =>
      simp only [gWriteKSlotsT, List.flatMap_cons, List.cons_append, List.nil_append, gLookup8, NatTrie.get?_set, nat_shr3_eq]
      by_cases h0 : o = off
      · subst h0; simp
      · have hNe0 : off / 8 ≠ o / 8 := by omega
        by_cases h8 : o + 8 = off
        · have hEq1 : off / 8 = Nat.add (o / 8) 1 := by change off / 8 = o / 8 + 1; omega
          simp [hEq1, beq_eq_false_iff_ne.mpr h0, h8]
        · have hNe1 : off / 8 ≠ Nat.add (o / 8) 1 := by change off / 8 ≠ o / 8 + 1; omega
          simp [hNe0, hNe1, beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h8, hRest]

private def gApplyKSlotsOutT (slots : List (Nat × Option Nat × Option Nat)) (st0 st1 : Nat) (gt : GTrie) : GTrie :=
  gWriteKSlotsT st0 st1 (gDropKSlotsT gt slots) slots

private theorem gApplyKSlotsOutT_equiv {slots : List (Nat × Option Nat × Option Nat)}
    (hAl : ∀ s ∈ slots, s.1 % 8 = 0) (st0 st1 : Nat) {gt : GTrie} {gm : GMem} (hM : GTrieEquiv gt gm) :
    GTrieEquiv (gApplyKSlotsOutT slots st0 st1 gt) (gApplyKSlotsOut slots st0 st1 gm) := by
  refine ⟨fun p hp => ?_, fun off hOff => ?_⟩
  · simp only [gApplyKSlotsOut, List.mem_append, List.mem_flatMap, List.mem_filter] at hp
    rcases hp with ⟨⟨o, inL, outL⟩, hs, hpS⟩ | ⟨hpM, _⟩
    · have ho := hAl (o, inL, outL) hs
      cases outL with
      | none => cases hpS
      | some k => simp only [List.mem_cons, List.not_mem_nil, or_false] at hpS; rcases hpS with rfl | rfl <;> omega
    · exact hM.1 p hpM
  · simp only [gApplyKSlotsOutT, gApplyKSlotsOut]
    rw [gWriteKSlotsT_get? st0 st1 _ slots off hAl hOff, gDropKSlotsT_get? slots gt (off / 8) hAl,
      gLookup8_append, gLookup8_filter (pred := fun o => slots.all fun s => Nat.ble (o + 8) s.1 || Nat.ble (s.1 + 16) o),
      hM.2 off hOff, show 8 * (off / 8) = off by omega]

private def gStepKLoopT (spec : KeccakLoopCfg) (inLanes : Nat → G64 × G64) (st0 st1 : Nat)
    (sargs : List GVal) (gt : GTrie) : Option (List GVal × GTrie) :=
  let pairs := spec.params.zip sargs
  let maxPass := spec.params.foldl (fun m p => match p with | .pass i => max m (i + 1) | _ => m) 0
  let passSargs := (List.range maxPass).map fun i => (gFindPass i pairs).getD .any
  if gNoDupNat (gPassIdxList spec.params) &&
     gCheckKParamsFast inLanes spec.params sargs &&
     gCheckKSlotsT inLanes gt spec.slots &&
     spec.params.all (fun | .pass i => Nat.blt i maxPass | _ => true) &&
     spec.exitArgs.all (fun | .pass i => Nat.blt i maxPass | .abOff _ => false | _ => true) then
    some (gEvalKExitArgs passSargs st0 st1 spec.exitArgs, gApplyKSlotsOutT spec.slots st0 st1 gt)
  else none

private theorem gCheckKSlots_align {inLanes : Nat → G64 × G64} {gm : GMem} :
    ∀ {sl : List (Nat × Option Nat × Option Nat)}, gCheckKSlots inLanes gm sl = true → ∀ s ∈ sl, s.1 % 8 = 0
  | [], _, _, h => by cases h
  | (o, inL, outL) :: rest, hChk, s, hs => by
    simp only [gCheckKSlots, Bool.and_eq_true, beq_iff_eq] at hChk
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact hChk.1.1.1
    · exact gCheckKSlots_align hChk.2 s hs'

private theorem gStepKLoopT_sound (spec : KeccakLoopCfg) (inLanes : Nat → G64 × G64) (st0 st1 : Nat)
    (sargs : List GVal) {gt : GTrie} {gm : GMem} (hM : GTrieEquiv gt gm) :
    GTrieOptRel (gStepKLoopT spec inLanes st0 st1 sargs gt) (gStepKLoop spec inLanes st0 st1 sargs gm) := by
  simp only [gStepKLoopT, gStepKLoop, gCheckKParamsFast_eq, gCheckKSlotsT_eq inLanes hM]
  set maxPass := spec.params.foldl (fun m p => match p with | .pass i => max m (i + 1) | _ => m) 0
  by_cases hCond : (gNoDupNat (gPassIdxList spec.params) &&
     gCheckKParams inLanes spec.params sargs &&
     gCheckKSlots inLanes gm spec.slots &&
     spec.params.all (fun | .pass i => Nat.blt i maxPass | _ => true) &&
     spec.exitArgs.all (fun | .pass i => Nat.blt i maxPass | .abOff _ => false | _ => true)) = true
  · simp only [hCond, ↓reduceIte]
    have hSlOk : gCheckKSlots inLanes gm spec.slots = true := by
      simp only [Bool.and_eq_true] at hCond; exact hCond.1.1.2
    exact .some (gApplyKSlotsOutT_equiv (gCheckKSlots_align hSlOk) st0 st1 hM)
  · have hF := Bool.eq_false_iff.mpr hCond
    simp only [hF, Bool.false_eq_true, ↓reduceIte]; exact .none

private theorem gFindPass_not_mem {α : Type} (i : Nat) :
    ∀ (ps : List KParamDesc) (vs : List α),
      (gPassIdxList ps).contains i = false →
      gFindPass i (ps.zip vs) = none
  | [], _, _ => rfl
  | _, [], _ => by cases ‹List KParamDesc› <;> rfl
  | .pass j :: ps, v :: vs, hNot => by
      simp only [gPassIdxList, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hNot
      simp only [List.zip_cons_cons, gFindPass, beq_iff_eq, show j ≠ i from Ne.symm hNot.1, ↓reduceIte]
      exact gFindPass_not_mem i ps vs hNot.2
  | .lane _ :: ps, _ :: vs, hNot | .rcBase :: ps, _ :: vs, hNot
  | .rcOff :: ps, _ :: vs, hNot | .abOff _ :: ps, _ :: vs, hNot => gFindPass_not_mem i ps vs hNot

private theorem gFindPass_matches {ctx : GCtx} (i : Nat) :
    ∀ {ps : List KParamDesc} {sargs : List GVal} {args : List Val},
      List.Forall₂ (GVal.Matches ctx) sargs args →
      ((gFindPass i (ps.zip sargs)).getD .any).Matches ctx
        ((gFindPass i (ps.zip args)).getD (.int .w64 0#64))
  | [], _, _, _ => by simp [gFindPass, GVal.Matches]
  | _ :: _, [], [], _ => by simp [gFindPass, GVal.Matches]
  | p :: ps, sv :: sargs, v :: args, .cons hm hRest => by
      cases p with
      | pass j =>
        simp only [List.zip_cons_cons, gFindPass]
        split
        · exact hm
        · exact gFindPass_matches i hRest
      | lane _ | rcBase | rcOff | abOff _ =>
        simp only [List.zip_cons_cons, gFindPass]
        exact gFindPass_matches i hRest

private theorem gCheckKParams_sound_aux {ctx : GCtx} {s0 s1 : KeccakState}
    {inLanes : Nat → G64 × G64}
    (hS0 : ∀ k < 25, (inLanes k).1.eval ctx = s0.getD k 0#64)
    (hS1 : ∀ k < 25, (inLanes k).2.eval ctx = s1.getD k 0#64)
    (passVals : List Val) :
    ∀ {ps : List KParamDesc} {sargs : List GVal} {args : List Val},
      gCheckKParams inLanes ps sargs = true →
      List.Forall₂ (GVal.Matches ctx) sargs args →
      (∀ i v, gFindPass i (ps.zip args) = some v → passVals.getD i (.int .w64 0#64) = v) →
      gNoDupNat (gPassIdxList ps) = true →
      args = evalLoopParams ctx.ab0 s0 s1 ctx.rcBase 0#64 passVals ps
  | [], [], [], _, _, _, _ => rfl
  | .rcOff :: ps, sv :: sargs, v :: args, hChk, .cons hm hRest, hPV, hND => by
      cases sv with
      | i64 e =>
        cases e with
        | const c =>
          by_cases hc : c = 0#64
          · subst hc; simp only [gCheckKParams] at hChk; rw [gM_i64 hm]
            exact congrArg _ (gCheckKParams_sound_aux hS0 hS1 passVals hChk hRest hPV hND)
          · unfold gCheckKParams at hChk; split at hChk <;> simp_all
        | _ => simp [gCheckKParams] at hChk
      | _ => simp [gCheckKParams] at hChk
  | .rcBase :: ps, sv :: sargs, v :: args, hChk, .cons hm hRest, hPV, hND => by
      cases sv with
      | i64 e =>
        cases e with
        | rcBase =>
          simp only [gCheckKParams] at hChk; rw [gM_i64 hm]
          exact congrArg _ (gCheckKParams_sound_aux hS0 hS1 passVals hChk hRest hPV hND)
        | _ => simp [gCheckKParams] at hChk
      | _ => simp [gCheckKParams] at hChk
  | .lane k :: ps, sv :: sargs, v :: args, hChk, .cons hm hRest, hPV, hND => by
      cases sv with
      | v128 lo hi? =>
        cases hi? with
        | none => simp [gCheckKParams] at hChk
        | some hi =>
          simp only [gCheckKParams, Bool.and_eq_true, beq_iff_eq] at hChk
          obtain ⟨⟨⟨hLoEq, hHiEq⟩, hkLt⟩, hRestChk⟩ := hChk
          have hk : k < 25 := kDivLt_of_blt hkLt
          cases v with
          | v128 w =>
            have hW : w = dualLane s0 s1 k := by
              apply BitVec.eq_of_getLsbD_eq; intro bit hBit
              have h0 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w 0 =
                  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (dualLane s0 s1 k) 0 := by
                rw [hm.1, hLoEq, hS0 k hk, lane64_dualLane]; rfl
              have h1 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 w 1 =
                  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (dualLane s0 s1 k) 1 := by
                rw [hm.2, hHiEq, hS1 k hk, lane64_dualLane]; rfl
              by_cases h64 : bit < 64
              · simpa [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64, h64] using
                  congrArg (fun x : BitVec 64 => x.getLsbD bit) h0
              · have h64' : bit - 64 < 64 := by omega
                have hAdd : 64 + (bit - 64) = bit := by omega
                simpa [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64, h64', hAdd] using
                  congrArg (fun x : BitVec 64 => x.getLsbD (bit - 64)) h1
            rw [hW]
            exact congrArg _ (gCheckKParams_sound_aux hS0 hS1 passVals hRestChk hRest hPV hND)
          | int _ _ | bool _ => cases hm
      | _ => simp [gCheckKParams] at hChk
  | .pass i :: ps, _ :: sargs, v :: args, hChk, .cons _ hRest, hPV, hND => by
      simp only [gCheckKParams] at hChk
      simp only [gPassIdxList, gNoDupNat, Bool.and_eq_true, Bool.not_eq_true'] at hND
      have hHead : passVals.getD i (.int .w64 0#64) = v := by apply hPV i v; simp [gFindPass]
      rw [← hHead]
      refine congrArg _ (gCheckKParams_sound_aux hS0 hS1 passVals hChk hRest ?_ hND.2)
      intro j w hFw
      apply hPV j w
      by_cases hij : i = j
      · subst hij; rw [gFindPass_not_mem i ps args hND.1] at hFw; cases hFw
      · simp [gFindPass, hij, hFw]
  | p :: _, [], _, hChk, _, _, _ => by cases p <;> simp [gCheckKParams] at hChk
  | [], _ :: _, _, hChk, _, _, _ => by simp [gCheckKParams] at hChk
  | _ :: _, _ :: _, [], _, hM, _, _ => by cases hM
  | .abOff _ :: _, _ :: _, _ :: _, hChk, _, _, _ => by simp [gCheckKParams] at hChk

private theorem forall₂_getElem_of {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), R xs[i] ys[i]
  | _ :: _, _ :: _, .cons hr _, 0, _, _ => hr
  | _ :: _, _ :: _, .cons _ hrest, i + 1, h1, h2 =>
      forall₂_getElem_of hrest i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem forall₂_of_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      (∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), R xs[i] ys[i]) →
      List.Forall₂ R xs ys
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hLen, h =>
      .cons (h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
        (forall₂_of_getElem (Nat.succ.inj hLen) fun i h1 h2 =>
          h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))

private theorem list_getD_eq_getElem {α : Type} (xs : List α) (d : α) {i : Nat} (h : i < xs.length) :
    xs.getD i d = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem gEvalKExitArgs_matches {ctx : GCtx} {s0' s1' : KeccakState} {st0 st1 : Nat}
    (hOut0 : ctx.states st0 = s0') (hOut1 : ctx.states st1 = s1')
    {passSargs : List GVal} {passVals : List Val}
    (hPass : List.Forall₂ (GVal.Matches ctx) passSargs passVals) :
    ∀ {ex : List KExitDesc},
      ex.all (fun | .pass i => Nat.blt i passSargs.length | .abOff _ => false | _ => true) = true →
      List.Forall₂ (GVal.Matches ctx)
        (gEvalKExitArgs passSargs st0 st1 ex)
        (evalLoopExitArgs ctx.ab0 s0' s1' ctx.rcBase passVals ex)
  | [], _ => .nil
  | .lane k :: rest, hAll => by
      simp only [List.all_cons, Bool.true_and] at hAll
      exact .cons (by simp [GVal.Matches, G64.eval, hOut0, hOut1]) (gEvalKExitArgs_matches hOut0 hOut1 hPass hAll)
  | .rcBase :: rest, hAll => by
      simp only [List.all_cons, Bool.true_and] at hAll
      exact .cons rfl (gEvalKExitArgs_matches hOut0 hOut1 hPass hAll)
  | .abOff _ :: _, hAll => by simp at hAll
  | .pass i :: rest, hAll => by
      simp only [List.all_cons, Bool.and_eq_true] at hAll
      have hi : i < passSargs.length := kDivLt_of_blt hAll.1
      have hiV : i < passVals.length := by rw [← hPass.length_eq]; exact hi
      refine .cons ?_ (gEvalKExitArgs_matches hOut0 hOut1 hPass hAll.2)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiV, Option.getD_some]
      exact forall₂_getElem_of hPass i hi hiV

private theorem gCheckKSlots_mem {inLanes : Nat → G64 × G64} {gm : GMem} :
    ∀ {sl : List (Nat × Option Nat × Option Nat)},
      gCheckKSlots inLanes gm sl = true →
      ∀ s ∈ sl, s.1 % 8 = 0 ∧ s.1 + 16 ≤ 32992 ∧
        (∀ k, s.2.1 = some k → k < 25 ∧ gLookup8 gm s.1 = some (inLanes k).1 ∧ gLookup8 gm (s.1 + 8) = some (inLanes k).2)
  | [], _, _, h => nomatch h
  | (o, inL, outL) :: rest, hChk, s, hs => by
      simp only [gCheckKSlots, Bool.and_eq_true, beq_iff_eq] at hChk
      rcases List.mem_cons.mp hs with rfl | hs'
      · refine ⟨hChk.1.1.1, Nat.le_of_ble_eq_true hChk.1.1.2, fun k hk => ?_⟩
        dsimp only at hk; rw [hk] at hChk
        simp only [Bool.and_eq_true, beq_iff_eq] at hChk
        exact ⟨kDivLt_of_blt hChk.1.2.1.1, hChk.1.2.1.2, hChk.1.2.2⟩
      · exact gCheckKSlots_mem hChk.2 s hs'

private theorem wpGSimKLoop_sound {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {ctx : GCtx} (hAb0 : ab 0 = ctx.ab0) (hRcBase : pl.atomAddr keccakRcAtom.id = ctx.rcBase)
    {jump : BlockId → List Val → SepProp}
    (hStepJ : ∀ b vs, wpPStep (kyberEncDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    {bid exitBid : BlockId} {fuel : Nat}
    {spec : KeccakLoopCfg} (hchk : checkKeccak24Flat mlkemV5KyberEnc_l1 bid exitBid 32992 spec fuel = true)
    {inLanes : Nat → G64 × G64} {s0 s1 : KeccakState} {st0 st1 : Nat}
    (hS0 : ∀ k < 25, (inLanes k).1.eval ctx = s0.getD k 0#64)
    (hS1 : ∀ k < 25, (inLanes k).2.eval ctx = s1.getD k 0#64)
    (hOut0 : ctx.states st0 = keccakF1600 s0)
    (hOut1 : ctx.states st1 = keccakF1600 s1)
    {sargs sargsOut : List GVal} {gm gmOut : GMem}
    {args : List Val} {stack : List (BitVec 8)} {F : SepProp}
    (hStep : gStepKLoop spec inLanes st0 st1 sargs gm = some (sargsOut, gmOut))
    (hArgs : List.Forall₂ (GVal.Matches ctx) sargs args)
    (hMem : GMemMatches ctx gm stack)
    (hCont : ∀ args' stack',
      List.Forall₂ (GVal.Matches ctx) sargsOut args' →
      GMemMatches ctx gmOut stack' →
      (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full stack' ∗ F) ⊢ jump exitBid args') :
    (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full stack ∗ F) ⊢ jump bid args := by
  unfold gStepKLoop at hStep
  dsimp only at hStep
  split at hStep
  · rename_i hCond; cases hStep
    simp only [Bool.and_eq_true] at hCond
    obtain ⟨⟨⟨⟨hND, hPChk⟩, hSChk⟩, hParBnd⟩, hExBnd⟩ := hCond
    let maxPass := spec.params.foldl (fun m p => match p with | .pass i => max m (i + 1) | _ => m) 0
    let passSargs := (List.range maxPass).map fun i => (gFindPass i (spec.params.zip sargs)).getD .any
    let passVals := (List.range maxPass).map fun i => (gFindPass i (spec.params.zip args)).getD (.int .w64 0#64)
    have hPassLen : passSargs.length = maxPass := by simp [passSargs]
    have hPassM : List.Forall₂ (GVal.Matches ctx) passSargs passVals := by
      refine forall₂_of_getElem (by simp [passSargs, passVals]) fun i hi1 hi2 => ?_
      simp only [passSargs, passVals, List.getElem_map, List.getElem_range]
      exact gFindPass_matches i hArgs
    have hPV : ∀ i v, gFindPass i (spec.params.zip args) = some v → passVals.getD i (.int .w64 0#64) = v := by
      intro i v hFw
      have hiLt : i < maxPass := by
        have hMemP : KParamDesc.pass i ∈ spec.params := by
          have hAux : ∀ (ps : List KParamDesc) (vs : List Val),
              gFindPass i (ps.zip vs) = some v → KParamDesc.pass i ∈ ps := by
            intro ps; induction ps with
            | nil => intro _ h; cases h
            | cons p rest ih =>
              intro vs h; cases vs with
              | nil => cases h
              | cons _ vs' =>
                cases p with
                | pass j =>
                  simp only [List.zip_cons_cons, gFindPass] at h
                  split at h
                  · rename_i hEq; have := eq_of_beq hEq; subst this; exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (ih vs' h)
                | _ => exact List.mem_cons_of_mem _ (ih vs' h)
          exact hAux spec.params args hFw
        exact kDivLt_of_blt (List.all_eq_true.mp hParBnd (KParamDesc.pass i) hMemP)
      have hiV : i < passVals.length := by simp [passVals, hiLt]
      rw [list_getD_eq_getElem _ _ hiV]; simp [passVals, hFw]
    have hArgsEq : args = evalLoopParams (ab 0) s0 s1 (pl.atomAddr keccakRcAtom.id) 0#64 passVals spec.params := by
      rw [hAb0, hRcBase]; exact gCheckKParams_sound_aux hS0 hS1 passVals hPChk hArgs hPV hND
    have hInSlots : ∀ p ∈ spec.inSlots, ∀ k, p.2 = some k →
        (stack.drop p.1.toNat).take 16 = leBytes128 (dualLane s0 s1 k) := by
      intro p hp k hk
      rcases List.mem_map.mp hp with ⟨⟨o, inL, outL⟩, hsMem, rfl⟩
      obtain ⟨_, hOBnd, hInInfo⟩ := gCheckKSlots_mem hSChk (o, inL, outL) hsMem
      obtain ⟨hkLt, hLk0, hLk1⟩ := hInInfo k hk
      have hToNat : (BitVec.ofNat 64 o).toNat = o := by rw [BitVec.toNat_ofNat]; omega
      rw [hToNat]
      obtain ⟨_, _, hSl0⟩ := hMem.2 (o, (inLanes k).1) (gLookup8_mem hLk0)
      obtain ⟨_, _, hSl1⟩ := hMem.2 (o + 8, (inLanes k).2) (gLookup8_mem hLk1)
      have hSplit : (stack.drop o).take 16 = (stack.drop o).take 8 ++ (stack.drop (o + 8)).take 8 := by
        have h1 := List.take_append_drop 8 ((stack.drop o).take 16)
        simpa [List.take_take, List.drop_take, List.drop_drop, Nat.add_comm] using h1.symm
      rw [hSplit, hSl0, hSl1, hS0 k hkLt, hS1 k hkLt, leBytes128_eq_append_lanes, lane64_dualLane, lane64_dualLane]
      rfl
    have hRcDup : RODataAtomLoaded keccakRcAtom pl ⊢
        RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (pl.atomAddr keccakRcAtom.id) .discarded keccakRcAtom.bytes :=
      AtomSep.Entails.trans (AtomSep.Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (roDataAtomLoaded_to_ptsTo rfl rfl))
    rw [hArgsEq]
    refine AtomSep.Entails.trans (sepConj_mono_left _ hRcDup) ?_
    refine AtomSep.Entails.trans (Q := ptsTo (ab 0) .full stack ∗
        ptsTo (pl.atomAddr keccakRcAtom.id) .discarded keccakRcAtom.bytes ∗
        (RODataAtomLoaded keccakRcAtom pl ∗ F)) (by sep_perm) ?_
    refine jump_keccak24_flat_of_check hStepJ spec hchk (by decide) hMem.1 hInSlots
      fun stack' hSt'Len hOutSlots hUntouched => ?_
    have hMem' : GMemMatches ctx (gApplyKSlotsOut spec.slots st0 st1 gm) stack' := by
      refine ⟨hSt'Len, fun p hp => ?_⟩
      simp only [gApplyKSlotsOut, List.mem_append] at hp
      rcases hp with hNew | hOld
      · rcases List.mem_flatMap.mp hNew with ⟨⟨o, inL, outL⟩, hsMem, hpIn⟩
        cases outL with
        | none => simp at hpIn
        | some k =>
          obtain ⟨hMod, hOBnd, _⟩ := gCheckKSlots_mem hSChk (o, inL, some k) hsMem
          have hOutMem : (BitVec.ofNat 64 o, some k) ∈ spec.outSlots :=
            List.mem_map.mpr ⟨(o, inL, some k), hsMem, rfl⟩
          have hHit := hOutSlots (BitVec.ofNat 64 o, some k) hOutMem k rfl
          have hToNat : (BitVec.ofNat 64 o).toNat = o := by rw [BitVec.toNat_ofNat]; omega
          rw [hToNat, leBytes128_eq_append_lanes, lane64_dualLane, lane64_dualLane] at hHit
          dsimp only [Fin.val_zero, Fin.val_one, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hHit
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpIn
          rcases hpIn with rfl | rfl
          · refine ⟨hMod, by omega, ?_⟩
            have h8 := congrArg (List.take 8) hHit
            rw [List.take_take, Nat.min_eq_left (by decide)] at h8
            conv at h8 => rhs; rw [List.take_append_of_le_length (by simp [leBytes64]), List.take_of_length_le (by simp [leBytes64])]
            simpa [G64.eval, hOut0] using h8
          · refine ⟨by omega, by omega, ?_⟩
            have h8 := congrArg (List.drop 8) hHit
            rw [List.drop_append_of_le_length (by simp [leBytes64])] at h8
            have hD8 : (stack'.drop o).drop 8 = stack'.drop (o + 8) := by rw [List.drop_drop, Nat.add_comm]
            rw [List.drop_take, hD8, show 16 - 8 = 8 by decide] at h8
            simpa [G64.eval, hOut1, leBytes64] using h8
      · simp only [List.mem_filter, List.all_eq_true, Bool.or_eq_true] at hOld
        obtain ⟨hpMem, hDisj⟩ := hOld
        obtain ⟨hMod, hBnd, hOldSl⟩ := hMem.2 p hpMem
        refine ⟨hMod, hBnd, ?_⟩
        have hEqSl : (stack'.drop p.1).take 8 = (stack.drop p.1).take 8 := by
          refine list_slice_eq_of_getElem? fun j hjLo hjHi => hUntouched j fun o ho => ?_
          rcases List.mem_map.mp ho with ⟨s, hs, rfl⟩
          rcases hDisj s hs with hL | hR
          · exact Or.inl (by have := Nat.le_of_ble_eq_true hL; omega)
          · exact Or.inr (by have := Nat.le_of_ble_eq_true hR; omega)
        rw [hEqSl, hOldSl]
    have hExM : List.Forall₂ (GVal.Matches ctx)
        (gEvalKExitArgs passSargs st0 st1 spec.exitArgs)
        (evalLoopExitArgs (ab 0) (keccakF1600 s0) (keccakF1600 s1) (pl.atomAddr keccakRcAtom.id) passVals spec.exitArgs) := by
      rw [hAb0, hRcBase]
      exact gEvalKExitArgs_matches hOut0 hOut1 hPassM (by simpa [hPassLen] using hExBnd)
    refine AtomSep.Entails.trans (Q := (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full stack' ∗ F) ∗
        ptsTo (pl.atomAddr keccakRcAtom.id) .discarded keccakRcAtom.bytes) (by sep_perm) ?_
    exact AtomSep.Entails.trans (sepConj_elim_left _ _) (hCont _ stack' hExM hMem')
  · cases hStep

/-! ### Section 3E.4: Rejection-Sampling DAG Engine (`RejSim`) & Outer/Inner Loops (`b51..b89`, `b110..b148`) -/

private def RejCountInv (candsLen sampled : Nat) : Prop :=
  sampled ≤ 271 ∧ (256 ≤ sampled ↔ 256 ≤ candsLen) ∧ (sampled < 256 → sampled = candsLen)

private def rejCountStep (sampled : Nat) (chunk24 : List (BitVec 8)) : Nat :=
  if 256 ≤ sampled then sampled else sampled + (parseRej12Chunk24 chunk24).length

private def rejCountFold (buf : List (BitVec 8)) : Nat → Nat → Nat
  | 0, c => c
  | n + 1, c => rejCountFold (buf.drop 24) n (rejCountStep c (buf.take 24))

private theorem rejCountInv_zero : RejCountInv 0 0 := by
  simp [RejCountInv]

private theorem rejCountInv_clamp {candsLen sampled : Nat} (h : RejCountInv candsLen sampled) :
    RejCountInv candsLen (if 256 ≤ sampled then 256 else sampled) := by
  obtain ⟨hLe, hIff, hLt⟩ := h
  by_cases h256 : 256 ≤ sampled
  · simp only [h256, ↓reduceIte, RejCountInv]
    exact ⟨by omega, ⟨fun _ => hIff.mp h256, fun _ => Nat.le_refl _⟩, fun h => by omega⟩
  · simp only [h256, ↓reduceIte]; exact ⟨hLe, hIff, hLt⟩

private theorem rejCountInv_step {candsLen sampled : Nat} (h : RejCountInv candsLen sampled)
    (chunk24 : List (BitVec 8)) :
    RejCountInv (candsLen + (parseRej12Chunk24 chunk24).length) (rejCountStep sampled chunk24) := by
  obtain ⟨hLe, hIff, hLt⟩ := h
  have hCL : (parseRej12Chunk24 chunk24).length ≤ 16 := parseRej12Chunk24_length_le_16 chunk24
  unfold rejCountStep
  by_cases h256 : 256 ≤ sampled
  · simp only [h256, ↓reduceIte, RejCountInv]
    have hc : 256 ≤ candsLen := hIff.mp h256
    exact ⟨hLe, ⟨fun _ => by omega, fun _ => trivial⟩, fun h => by omega⟩
  · simp only [h256, ↓reduceIte, RejCountInv]
    have hEq : sampled = candsLen := hLt (by omega)
    exact ⟨by omega, by omega, fun _ => by omega⟩

private theorem rejCountInv_fold (buf : List (BitVec 8)) :
    ∀ (n candsLen sampled : Nat),
      RejCountInv candsLen sampled →
      24 * n ≤ buf.length →
      RejCountInv (candsLen + (parseRej12Candidates (buf.take (24 * n))).length) (rejCountFold buf n sampled)
  | 0, candsLen, sampled, hInv, _ => by simpa [rejCountFold] using hInv
  | n + 1, candsLen, sampled, hInv, hLen => by
      simp only [rejCountFold]
      have hSplit : buf.take (24 * (n + 1)) = buf.take 24 ++ (buf.drop 24).take (24 * n) := by
        have h1 := List.take_append_drop 24 (buf.take (24 * (n + 1)))
        rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at h1
        have hSub : 24 * (n + 1) - 24 = 24 * n := by omega
        rw [hSub] at h1; exact h1.symm
      have hTakeLen : (buf.take 24).length = 24 := by rw [List.length_take]; omega
      have hCandSplit : parseRej12Candidates (buf.take (24 * (n + 1))) =
          parseRej12Chunk24 (buf.take 24) ++ parseRej12Candidates ((buf.drop 24).take (24 * n)) := by
        rw [hSplit, parseRej12Candidates_append (by omega), parseRej12Candidates_eq_chunk24 hTakeLen]
      rw [hCandSplit, List.length_append, ← Nat.add_assoc]
      exact rejCountInv_fold (buf.drop 24) n (candsLen + (parseRej12Chunk24 (buf.take 24)).length)
        (rejCountStep sampled (buf.take 24)) (rejCountInv_step hInv (buf.take 24))
        (by rw [List.length_drop]; omega)

private theorem exists_packHalfwordsLE :
    ∀ (n : Nat) (bs : List (BitVec 8)), bs.length = 2 * n →
      ∃ hws : List (BitVec 16), hws.length = n ∧ packHalfwordsLE hws = bs
  | 0, [], _ => ⟨[], rfl, rfl⟩
  | n + 1, b0 :: b1 :: rest, hLen => by
      obtain ⟨hws, hL, hP⟩ := exists_packHalfwordsLE n rest (by simp at hLen; omega)
      refine ⟨(b1.zeroExtend 16 <<< 8 ||| b0.zeroExtend 16) :: hws, by simp [hL], ?_⟩
      simp only [packHalfwordsLE_cons, List.cons_append, List.nil_append, hP]
      congr 1; · apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp
      congr 1; · apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp

private def mkRejInitEnv (np slotIdx sampledIdx bufIdx : Nat) : List RVal :=
  (List.range np).map fun i =>
    if i == slotIdx then .slotPtr
    else if i == sampledIdx then .sampled
    else if i == bufIdx then .ldAddr 11
    else .pass i

private def rej1InitEnv : List RVal := mkRejInitEnv 32 29 4 30
private def rej2InitEnv : List RVal := mkRejInitEnv 33 30 4 31

private def encRejTopoOffs : List Nat :=
  [0, 1, 2, 3, 4, 5, 20, 6, 21, 7, 22, 8, 23, 9, 24, 10, 25, 11, 26, 12, 27, 13, 28,
   14, 29, 15, 30, 16, 31, 17, 32, 18, 19, 33]

private theorem rej1_ladder_ok :
    checkRejLadderWith mlkemV5KyberEnc_l1 55 52 rej1InitEnv (rej1InitEnv ++ [RVal.acc 0])
      (encRejTopoOffs.map (55 + ·)) = true := by decide +kernel

private theorem rej2_ladder_ok :
    checkRejLadderWith mlkemV5KyberEnc_l1 114 111 rej2InitEnv (rej2InitEnv ++ [RVal.acc 0])
      (encRejTopoOffs.map (114 + ·)) = true := by decide +kernel

private theorem jump_rejLadderWith_flat_of_check
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {jump : BlockId → List Val → SepProp}
    (hStep : ∀ b vs, wpBlockStep arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit jump b vs ⊢ jump b vs)
    {base exitBid : BlockId} {initEnv exitEnv : List RVal} {topoBids : List BlockId}
    (hLadder : checkRejLadderWith fn base exitBid initEnv exitEnv topoBids = true)
    {passVals : List Val} {sampled : Nat} (hSamp : sampled < 256)
    {stkBase : BitVec 64} {slotOff rateOff stkLen : Nat}
    {stkBs : List (BitVec 8)} {hws : List (BitVec 16)} {F : SepProp}
    (hSlotOff : slotOff + 544 ≤ stkLen) (hRateOff : rateOff + 24 ≤ stkLen)
    (hDisj : slotOff + 544 ≤ rateOff ∨ rateOff + 24 ≤ slotOff)
    (hStkLen : stkBs.length = stkLen) (hStkLen64 : stkLen ≤ 2 ^ 64)
    (hHwsLen : hws.length = 272) (hSlot : (stkBs.drop slotOff).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws)
    (hCont : ∀ stkBsFinal : List (BitVec 8),
      stkBsFinal.length = stkLen →
      (stkBsFinal.drop slotOff).take 544 =
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.rejWriteCandidates hws sampled (parseRej12Chunk24 ((stkBs.drop rateOff).take 24))) →
      (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → stkBsFinal[i]? = stkBs[i]?) →
      (ptsTo stkBase .full stkBsFinal ∗ F) ⊢ jump exitBid
        (exitEnv.map (RVal.denote passVals sampled (stkBase + BitVec.ofNat 64 slotOff)
          (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24)
          (parseRej12Chunk24 ((stkBs.drop rateOff).take 24)).length))) :
    (ptsTo stkBase .full stkBs ∗ F) ⊢ jump base
      (initEnv.map (RVal.denote passVals sampled (stkBase + BitVec.ofNat 64 slotOff)
        (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24) 0)) := by
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ stkBsFinal : List (BitVec 8),
      stkBsFinal.length = stkLen ∧
      (stkBsFinal.drop slotOff).take 544 =
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.rejWriteCandidates hws sampled (parseRej12Chunk24 ((stkBs.drop rateOff).take 24))) ∧
      (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → stkBsFinal[i]? = stkBs[i]?) ∧
      out = .jump exitBid
        (exitEnv.map (RVal.denote passVals sampled (stkBase + BitVec.ofNat 64 slotOff)
          (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24)
          (parseRej12Chunk24 ((stkBs.drop rateOff).take 24)).length)) [] ∧
      m' = [.init stkBase .full stkBsFinal]
  have hReach := bufReaches_rejLadderWith_flat_of_check (symAddr := envCtx.symAddr) (ab := ab)
    (tls := cfg.tlsBase) (Stop := Stop) hLadder hSamp hSlotOff hRateOff hDisj hStkLen hStkLen64
    hHwsLen hSlot (stkIdx := 0) (m := [.init stkBase .full stkBs]) rfl fun stkBsFinal hL hS hO =>
      BufReaches.done _ _ _ _ ⟨stkBsFinal, hL, hS, hO, rfl, rfl⟩
  have hEmp : ∀ bs : List (BitVec 8),
      (interpBufMem arm64V4Arch.logic [.init stkBase .full bs] ∗ F) = (ptsTo stkBase .full bs ∗ F) :=
    fun bs => by simp [interpBufMem, ProofLib.Core.V5.interpBufCell]
  have hLift := jump_of_bufReaches (F := F) hStep hReach
    (fun _ _ _ _ ⟨pF, hL, hS, hO, hOut, hM'⟩ => by cases hOut; subst hM'; rw [hEmp]; exact hCont pF hL hS hO)
    (fun _ _ _ ⟨_, _, _, _, hOut, _⟩ => by cases hOut)
  rwa [hEmp] at hLift

private theorem mkRejInitEnv_denote {np slotIdx sampledIdx bufIdx sampled acc : Nat}
    {slotPtr chunkBase : BitVec 64} {chunk : List (BitVec 8)} {args : List Val}
    (hLen : args.length = np)
    (hSlot : args[slotIdx]? = some (.int .w64 slotPtr))
    (hSamp : args[sampledIdx]? = some (.int .w64 (BitVec.ofNat 64 sampled)))
    (hBuf : args[bufIdx]? = some (.int .w64 (chunkBase + 11#64))) :
    (mkRejInitEnv np slotIdx sampledIdx bufIdx).map
      (RVal.denote args sampled slotPtr chunkBase chunk acc) = args := by
  refine List.ext_getElem (by simp [mkRejInitEnv, hLen]) fun i hi1 hi2 => ?_
  simp only [mkRejInitEnv, List.getElem_map, List.getElem_range]
  split
  · rename_i h1; have hEq := eq_of_beq h1; subst hEq
    rw [List.getElem?_eq_getElem hi2, Option.some.injEq] at hSlot
    simpa [RVal.denote] using hSlot.symm
  · split
    · rename_i h2; have hEq := eq_of_beq h2; subst hEq
      rw [List.getElem?_eq_getElem hi2, Option.some.injEq] at hSamp
      simpa [RVal.denote] using hSamp.symm
    · split
      · rename_i h3; have hEq := eq_of_beq h3; subst hEq
        rw [List.getElem?_eq_getElem hi2, Option.some.injEq] at hBuf
        simpa [RVal.denote] using hBuf.symm
      · dsimp only [RVal.denote]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]; rfl

private def evalPureOps (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) :
    List Op → List Val → Option (List Val)
  | [], env => some env
  | .pure pOp argIdxs :: rest, env =>
      evalPureOps symAddr ab rest (evalCorePureOp symAddr ab 0#64 pOp (envGetList env argIdxs) :: env)
  | _, _ => none

private theorem wpOps_evalPureOps {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {ops : List Op} {env env' : List Val} {P : SepProp} {k : List Val → SepProp}
    (hEv : evalPureOps (kyberEncDivEnvCtx pl).symAddr ab ops env = some env')
    (hCont : P ⊢ k env') :
    P ⊢ wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False) ops env k := by
  induction ops generalizing env with
  | nil => simp only [evalPureOps, Option.some.injEq] at hEv; subst hEv; exact wpOps_nil_erased hCont
  | cons op rest ih =>
      cases op with
      | pure pOp argIdxs => exact wpOps_cons_pure_erased (ih hEv)
      | _ => simp [evalPureOps] at hEv

private theorem wpOps_evalPureOps_prefix {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {ops1 ops2 : List Op} {env env' : List Val} {P : SepProp} {k : List Val → SepProp}
    (hEv : evalPureOps (kyberEncDivEnvCtx pl).symAddr ab ops1 env = some env')
    (hCont : P ⊢ wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False) ops2 env' k) :
    P ⊢ wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False) (ops1 ++ ops2) env k := by
  induction ops1 generalizing env with
  | nil => simp only [evalPureOps, Option.some.injEq] at hEv; subst hEv; exact hCont
  | cons op rest ih =>
      cases op with
      | pure pOp argIdxs => exact wpOps_cons_pure_erased (ih hEv)
      | _ => simp [evalPureOps] at hEv

private def kdivBlk50 : V4Block := mlkemV5KyberEnc_l1.blocks[50]!
private def kdivBlk51 : V4Block := mlkemV5KyberEnc_l1.blocks[51]!
private def kdivBlk52 : V4Block := mlkemV5KyberEnc_l1.blocks[52]!
private def kdivBlk53 : V4Block := mlkemV5KyberEnc_l1.blocks[53]!
private def kdivBlk54 : V4Block := mlkemV5KyberEnc_l1.blocks[54]!
private def kdivBlk109 : V4Block := mlkemV5KyberEnc_l1.blocks[109]!
private def kdivBlk110 : V4Block := mlkemV5KyberEnc_l1.blocks[110]!
private def kdivBlk111 : V4Block := mlkemV5KyberEnc_l1.blocks[111]!
private def kdivBlk112 : V4Block := mlkemV5KyberEnc_l1.blocks[112]!
private def kdivBlk113 : V4Block := mlkemV5KyberEnc_l1.blocks[113]!

private theorem kdivBlk50_eq : mlkemV5KyberEnc_l1.blocks[50]? = some kdivBlk50 := rfl
private theorem kdivBlk51_eq : mlkemV5KyberEnc_l1.blocks[51]? = some kdivBlk51 := rfl
private theorem kdivBlk52_eq : mlkemV5KyberEnc_l1.blocks[52]? = some kdivBlk52 := rfl
private theorem kdivBlk53_eq : mlkemV5KyberEnc_l1.blocks[53]? = some kdivBlk53 := rfl
private theorem kdivBlk54_eq : mlkemV5KyberEnc_l1.blocks[54]? = some kdivBlk54 := rfl
private theorem kdivBlk109_eq : mlkemV5KyberEnc_l1.blocks[109]? = some kdivBlk109 := rfl
private theorem kdivBlk110_eq : mlkemV5KyberEnc_l1.blocks[110]? = some kdivBlk110 := rfl
private theorem kdivBlk111_eq : mlkemV5KyberEnc_l1.blocks[111]? = some kdivBlk111 := rfl
private theorem kdivBlk112_eq : mlkemV5KyberEnc_l1.blocks[112]? = some kdivBlk112 := rfl
private theorem kdivBlk113_eq : mlkemV5KyberEnc_l1.blocks[113]? = some kdivBlk113 := rfl

private theorem rejFoldStep_eq {stack : List (BitVec 8)} {chunkOff rem' sampled : Nat} :
    rejCountFold ((stack.drop chunkOff).take (24 * (rem' + 1))) (rem' + 1) sampled =
      rejCountFold ((stack.drop (chunkOff + 24)).take (24 * rem')) rem'
        (rejCountStep sampled ((stack.drop chunkOff).take 24)) := by
  simp only [rejCountFold, List.take_take, Nat.min_eq_left (show 24 ≤ 24 * (rem' + 1) by omega),
    List.drop_take, List.drop_drop, show 24 * (rem' + 1) - 24 = 24 * rem' by omega]

private theorem bv64_cnt_addr (ab0 : BitVec 64) {j : Nat} (_hj : j < 4) :
    (ab0 + 24768#64) + (BitVec.ofNat 64 j <<< 3#64) = ab0 + BitVec.ofNat 64 (24768 + 8 * j) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

private theorem bv64_slot_addr (ab0 : BitVec 64) {j : Nat} (_hj : j < 4) :
    (ab0 + 2608#64) + BitVec.ofNat 64 j * 544#64 = ab0 + BitVec.ofNat 64 (2608 + 544 * j) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega

private theorem wpStep_of_blk {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {jump : BlockId → List Val → SepProp} (hStepJ : ∀ b vs, wpPStep (kyberEncDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    {bid : BlockId} {blk : V4Block} {args : List Val} {P : SepProp}
    (hBlk : mlkemV5KyberEnc_l1.blocks[bid]? = some blk)
    (hOps : P ⊢ wpOps arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } ab (fun _ _ => False)
      blk.ops args.reverse (fun env' => wpTerm arm64V4Arch .erased (kyberEncDivEnvCtx pl) bid jump
        (fun _ => |==> (allocaRes mlkemV5KyberEnc_l1.allocas ab ∗ (⌜False⌝ : SepProp)))
        (fun _ => |==> (allocaRes mlkemV5KyberEnc_l1.allocas ab ∗ (⌜False⌝ : SepProp))) blk.term env')) :
    P ⊢ jump bid args := by
  refine AtomSep.Entails.trans ?_ (hStepJ bid args)
  dsimp only [wpPStep, wpBlockStep]; rw [hBlk]
  change P ⊢ emp ∗ _; rw [emp_sepConj]; exact hOps

private theorem wpRejLoop_core {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {jump : BlockId → List Val → SepProp}
    (hStepJ : ∀ b vs, wpPStep (kyberEncDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    {bStore bHdr bAdd bLatch bCheck bLadder bExit : BlockId}
    {numChunks colStride bufBase : Nat} {initEnv : List RVal} {topoBids : List BlockId}
    {hdrArgs : Nat → List Val} {bodyPre : Nat → Nat → List Val} {exitArgs : List Val}
    {stack : List (BitVec 8)} {cnts : Fin 4 → Nat} {F : SepProp}
    (hNumPos : 1 ≤ numChunks) (hStride : 24 * numChunks = colStride)
    (hBufLo : 24800 ≤ bufBase) (hBufHi : bufBase + 4 * colStride ≤ 32992)
    (hLadder : checkRejLadderWith mlkemV5KyberEnc_l1 bLadder bAdd initEnv (initEnv ++ [RVal.acc 0]) topoBids = true)
    (hInitDenote : ∀ (j done sampled rem acc : Nat) (chunk : List (BitVec 8)), j < 4 →
      let a := bodyPre j sampled ++
        [.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 544 * j)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (bufBase + 11 + colStride * j + 24 * done)),
         .int .w64 (BitVec.ofNat 64 rem)]
      initEnv.map (RVal.denote a sampled (ab 0 + BitVec.ofNat 64 (2608 + 544 * j))
        (ab 0 + BitVec.ofNat 64 (bufBase + colStride * j + 24 * done)) chunk acc) = a)
    (hStepCheck : ∀ (j done sampled rem : Nat) (P : SepProp),
      (256 ≤ sampled → P ⊢ jump bLatch (bodyPre j sampled ++
        [.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 544 * j)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (bufBase + 11 + colStride * j + 24 * done)),
         .int .w64 (BitVec.ofNat 64 rem)])) →
      (sampled < 256 → P ⊢ jump bLadder (bodyPre j sampled ++
        [.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 544 * j)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (bufBase + 11 + colStride * j + 24 * done)),
         .int .w64 (BitVec.ofNat 64 rem)])) →
      sampled ≤ 271 →
      P ⊢ jump bCheck (bodyPre j sampled ++
        [.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 544 * j)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (bufBase + 11 + colStride * j + 24 * done)),
         .int .w64 (BitVec.ofNat 64 rem)]))
    (hStepAdd : ∀ (j done sampled rem acc : Nat) (P : SepProp),
      (P ⊢ jump bLatch (bodyPre j (sampled + acc) ++
        [.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 544 * j)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (bufBase + 11 + colStride * j + 24 * done)),
         .int .w64 (BitVec.ofNat 64 rem)])) →
      P ⊢ jump bAdd (bodyPre j sampled ++
        [.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 544 * j)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (bufBase + 11 + colStride * j + 24 * done)),
         .int .w64 (BitVec.ofNat 64 rem),
         .int .w64 (BitVec.ofNat 64 acc)]))
    (hStepLatch : ∀ (j done sampled rem' : Nat) (P : SepProp),
      j < 4 → done + (rem' + 1) = numChunks →
      (rem' = 0 → P ⊢ jump bStore (bodyPre j sampled)) →
      (∀ rem'', rem' = rem'' + 1 → P ⊢ jump bCheck (bodyPre j sampled ++
        [.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 544 * j)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (bufBase + 11 + colStride * j + 24 * (done + 1))),
         .int .w64 (BitVec.ofNat 64 rem')])) →
      P ⊢ jump bLatch (bodyPre j sampled ++
        [.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 544 * j)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (bufBase + 11 + colStride * j + 24 * done)),
         .int .w64 (BitVec.ofNat 64 (rem' + 1))]))
    (hStepHdr : ∀ (j : Nat), j < 4 → ∀ (st : List (BitVec 8)) (c : Nat),
      st.length = 32992 → (st.drop (24768 + 8 * j)).take 8 = leBytes64 (BitVec.ofNat 64 c) →
      ((ptsTo (ab 0) .full st ∗ F) ⊢ jump bCheck (bodyPre j c ++
        [.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 544 * j)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (bufBase + 11 + colStride * j + 24 * 0)),
         .int .w64 (BitVec.ofNat 64 numChunks)])) →
      (ptsTo (ab 0) .full st ∗ F) ⊢ jump bHdr (hdrArgs j))
    (hStepStore : ∀ (j : Nat), j < 4 → ∀ (st : List (BitVec 8)) (newCnt : Nat),
      st.length = 32992 →
      (let st2 := updateBytes st (24768 + 8 * j) (leBytes64 (BitVec.ofNat 64 newCnt))
       (j = 3 → (ptsTo (ab 0) .full st2 ∗ F) ⊢ jump bExit exitArgs) ∧
       (j < 3 → (ptsTo (ab 0) .full st2 ∗ F) ⊢ jump bHdr (hdrArgs (j + 1)))) →
      (ptsTo (ab 0) .full st ∗ F) ⊢ jump bStore (bodyPre j newCnt))
    (hStackLen : stack.length = 32992)
    (hCntsBnd : ∀ j : Fin 4, cnts j ≤ 256)
    (hCntsMem : ∀ j : Fin 4, (stack.drop (24768 + 8 * j.val)).take 8 = leBytes64 (BitVec.ofNat 64 (cnts j)))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 32992 →
      stack'.take 2608 = stack.take 2608 →
      (stack'.drop 4784).take 19984 = (stack.drop 4784).take 19984 →
      stack'.drop 24800 = stack.drop 24800 →
      (∀ j : Fin 4, (stack'.drop (24768 + 8 * j.val)).take 8 =
        leBytes64 (BitVec.ofNat 64 (rejCountFold ((stack.drop (bufBase + colStride * j.val)).take colStride) numChunks (cnts j)))) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢ jump bExit exitArgs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ jump bHdr (hdrArgs 0) := by
  have hInner : ∀ (rem j : Nat) (hj : j < 4) (done sampled : Nat) (st : List (BitVec 8)),
      rem ≥ 1 → done + rem = numChunks → sampled ≤ 271 → st.length = 32992 →
      (∀ i, 24800 ≤ i → st[i]? = stack[i]?) →
      (ptsTo (ab 0) .full st ∗
       (∀ₛ st' : List (BitVec 8),
         ⌜st'.length = 32992 ∧ (∀ i, (i < 2608 ∨ 4784 ≤ i) → st'[i]? = st[i]?)⌝ -∗
         (ptsTo (ab 0) .full st' ∗ F) -∗
         jump bStore (bodyPre j (rejCountFold ((stack.drop (bufBase + colStride * j + 24 * done)).take (24 * rem)) rem sampled))) ∗ F) ⊢
      jump bCheck (bodyPre j sampled ++
        [.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 544 * j)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (bufBase + 11 + colStride * j + 24 * done)),
         .int .w64 (BitVec.ofNat 64 rem)]) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ h1; omega
    | succ rem' ih =>
      intro j hj done sampled st _ hSum hSampLe hStLen hStEq
      let chunkOff := bufBase + colStride * j + 24 * done
      let chunk24 := (stack.drop chunkOff).take 24
      have hChunkEq : (st.drop chunkOff).take 24 = chunk24 :=
        list_slice_eq_of_getElem? fun idx hLo _ => hStEq idx (by omega)
      have hFromLatch : ∀ (sampled' : Nat) (st1 : List (BitVec 8)),
          sampled' = rejCountStep sampled chunk24 → st1.length = 32992 →
          (∀ i, (i < 2608 ∨ 4784 ≤ i) → st1[i]? = st[i]?) →
          (ptsTo (ab 0) .full st1 ∗
           (∀ₛ st' : List (BitVec 8),
             ⌜st'.length = 32992 ∧ (∀ i, (i < 2608 ∨ 4784 ≤ i) → st'[i]? = st[i]?)⌝ -∗
             (ptsTo (ab 0) .full st' ∗ F) -∗
             jump bStore (bodyPre j (rejCountFold ((stack.drop chunkOff).take (24 * (rem' + 1))) (rem' + 1) sampled))) ∗ F) ⊢
          jump bLatch (bodyPre j sampled' ++
            [.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 544 * j)),
             .int .w64 (ab 0 + BitVec.ofNat 64 (bufBase + 11 + colStride * j + 24 * done)),
             .int .w64 (BitVec.ofNat 64 (rem' + 1))]) := by
        intro sampled' st1 hS' hSt1Len hSt1Eq
        refine hStepLatch j done sampled' rem' _ hj hSum (fun hZ => ?_) (fun rem'' hR => ?_)
        · subst hZ; rw [rejFoldStep_eq, ← hS']; simp only [rejCountFold]
          refine AtomSep.Entails.trans ((show ∀ (A B C : SepProp), (A ∗ B ∗ C) ⊢ (B ∗ (A ∗ C)) from fun _ _ _ => by sep_perm) _ _ _) ?_
          exact AtomSep.Entails.trans (sepConj_mono_left _ (sepForall_elim _ st1)) (sepImp_pure_mp ⟨hSt1Len, hSt1Eq⟩)
        · subst hR
          have hSamp'Le : sampled' ≤ 271 := by
            rw [hS']; unfold rejCountStep; have := parseRej12Chunk24_length_le_16 chunk24; split <;> omega
          have hNext := ih j hj (done + 1) sampled' st1 (by omega) (by omega) hSamp'Le hSt1Len
            (fun i hi => (hSt1Eq i (Or.inr (by omega))).trans (hStEq i hi))
          rw [hS', show bufBase + colStride * j + 24 * (done + 1) = chunkOff + 24 by omega, ← rejFoldStep_eq, ← hS'] at hNext
          refine AtomSep.Entails.trans ?_ hNext
          refine sepConj_mono_right _ (sepConj_mono_left _ (sepForall_intro fun st' =>
            sepImp_intro (pure_sepConj_elim_right fun ⟨hL', hEq'⟩ => sepImp_intro ?_)))
          exact AtomSep.Entails.trans (sepConj_mono_left _ (sepForall_elim _ st'))
            (sepImp_pure_mp ⟨hL', fun i hi => (hEq' i hi).trans (hSt1Eq i hi)⟩)
      refine hStepCheck j done sampled (rem' + 1) _ (fun h256 => ?_) (fun hLt256 => ?_) hSampLe
      · exact hFromLatch sampled st (by simp [rejCountStep, h256]) hStLen (fun _ _ => rfl)
      · obtain ⟨hws, hHwsLen, hSlot⟩ := exists_packHalfwordsLE 272 ((st.drop (2608 + 544 * j)).take 544)
          (by rw [List.length_take, List.length_drop, hStLen]; omega)
        let passA := bodyPre j sampled ++
          [.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 544 * j)),
           .int .w64 (ab 0 + BitVec.ofNat 64 (bufBase + 11 + colStride * j + 24 * done)),
           .int .w64 (BitVec.ofNat 64 (rem' + 1))]
        have hInEq := hInitDenote j done sampled (rem' + 1) 0 ((st.drop chunkOff).take 24) hj
        have hOutEq : (initEnv ++ [RVal.acc 0]).map (RVal.denote passA sampled (ab 0 + BitVec.ofNat 64 (2608 + 544 * j))
            (ab 0 + BitVec.ofNat 64 chunkOff) ((st.drop chunkOff).take 24) (parseRej12Chunk24 ((st.drop chunkOff).take 24)).length) =
            (bodyPre j sampled ++
              [.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 544 * j)),
               .int .w64 (ab 0 + BitVec.ofNat 64 (bufBase + 11 + colStride * j + 24 * done)),
               .int .w64 (BitVec.ofNat 64 (rem' + 1)),
               .int .w64 (BitVec.ofNat 64 (parseRej12Chunk24 chunk24).length)]) := by
          rw [List.map_append, hChunkEq, show bodyPre j sampled ++
              [.int .w64 (ab 0 + BitVec.ofNat 64 (2608 + 544 * j)),
               .int .w64 (ab 0 + BitVec.ofNat 64 (bufBase + 11 + colStride * j + 24 * done)),
               .int .w64 (BitVec.ofNat 64 (rem' + 1)),
               .int .w64 (BitVec.ofNat 64 (parseRej12Chunk24 chunk24).length)] =
              passA ++ [.int .w64 (BitVec.ofNat 64 (parseRej12Chunk24 chunk24).length)] by simp [passA]]
          exact congrArg₂ (· ++ ·) (hInitDenote j done sampled (rem' + 1) (parseRej12Chunk24 chunk24).length chunk24 hj) (by simp [RVal.denote])
        have hChunkHi : chunkOff + 24 ≤ 32992 := by
          have h1 : colStride * (j + 1) ≤ colStride * 4 := Nat.mul_le_mul_left colStride (by omega)
          rw [Nat.mul_add, Nat.mul_one] at h1
          have h2 : 24 * done + 24 ≤ colStride := by omega
          dsimp only [chunkOff]; omega
        rw [← hInEq]
        refine jump_rejLadderWith_flat_of_check hStepJ hLadder (by omega)
          (slotOff := 2608 + 544 * j) (rateOff := chunkOff) (stkLen := 32992)
          (by omega) hChunkHi (Or.inl (by omega)) hStLen (by decide) hHwsLen hSlot.symm
          fun st1 hSt1Len _ hSt1Out => ?_
        rw [hOutEq]
        exact hStepAdd j done sampled (rem' + 1) (parseRej12Chunk24 chunk24).length _
          (hFromLatch (sampled + (parseRej12Chunk24 chunk24).length) st1
            (by simp [rejCountStep, show ¬ 256 ≤ sampled by omega]) hSt1Len (fun i hi => hSt1Out i (by omega)))
  have hOuter : ∀ (remJ j : Nat) (st : List (BitVec 8)),
      j + remJ = 4 → remJ ≥ 1 → st.length = 32992 →
      (∀ i, (i < 2608 ∨ (4784 ≤ i ∧ i < 24768) ∨ 24800 ≤ i) → st[i]? = stack[i]?) →
      (∀ k : Fin 4, k.val < j → (st.drop (24768 + 8 * k.val)).take 8 =
        leBytes64 (BitVec.ofNat 64 (rejCountFold ((stack.drop (bufBase + colStride * k.val)).take colStride) numChunks (cnts k)))) →
      (∀ k : Fin 4, j ≤ k.val → (st.drop (24768 + 8 * k.val)).take 8 = leBytes64 (BitVec.ofNat 64 (cnts k))) →
      (ptsTo (ab 0) .full st ∗ F) ⊢ jump bHdr (hdrArgs j) := by
    intro remJ; induction remJ with
    | zero => intro _ _ h1; omega
    | succ remJ' ihJ =>
      intro j st hSumJ _ hStLen hPres hDoneC hTodoC
      have hjLt : j < 4 := by omega
      refine hStepHdr j hjLt st (cnts ⟨j, hjLt⟩) hStLen (hTodoC ⟨j, hjLt⟩ (Nat.le_refl _)) ?_
      have hInnerUse := hInner numChunks j hjLt 0 (cnts ⟨j, hjLt⟩) st hNumPos (by omega)
        (by have := hCntsBnd ⟨j, hjLt⟩; omega) hStLen (fun i hi => hPres i (Or.inr (Or.inr hi)))
      simp only [Nat.mul_zero, Nat.add_zero, hStride] at hInnerUse
      refine AtomSep.Entails.trans (Q := ptsTo (ab 0) .full st ∗ emp ∗ F) (by sep_perm)
        (AtomSep.Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ ?_)) hInnerUse)
      refine sepForall_intro fun st1 => sepImp_intro (pure_sepConj_elim_right fun ⟨hSt1Len, hSt1Eq⟩ => sepImp_intro ?_)
      rw [emp_sepConj]
      let newCnt := rejCountFold ((stack.drop (bufBase + colStride * j)).take colStride) numChunks (cnts ⟨j, hjLt⟩)
      refine hStepStore j hjLt st1 newCnt hSt1Len ?_
      let st2 := updateBytes st1 (24768 + 8 * j) (leBytes64 (BitVec.ofNat 64 newCnt))
      have hSt2Len : st2.length = 32992 := (updateBytes_length (by rw [hSt1Len]; simp [leBytes64]; omega)).trans hSt1Len
      have hPres2 : ∀ i, (i < 2608 ∨ (4784 ≤ i ∧ i < 24768) ∨ 24800 ≤ i) → st2[i]? = stack[i]? := fun i hi =>
        (LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine.updateBytes_getElem?_outside
          (by rw [hSt1Len]; simp [leBytes64]; omega) (by simp [leBytes64]; omega)).trans ((hSt1Eq i (by omega)).trans (hPres i hi))
      have hCnt2 : ∀ k : Fin 4, (st2.drop (24768 + 8 * k.val)).take 8 =
          if k.val = j then leBytes64 (BitVec.ofNat 64 newCnt) else (st.drop (24768 + 8 * k.val)).take 8 := fun k => by
        by_cases hkj : k.val = j
        · simp only [hkj, ↓reduceIte]
          simpa [st2, leBytes64] using updateBytes_slice_eq (bs := st1) (off := 24768 + 8 * j) (patch := leBytes64 (BitVec.ofNat 64 newCnt)) (by rw [hSt1Len]; simp [leBytes64]; omega)
        · simp only [hkj, ↓reduceIte]
          exact (updateBytes_slice_disjoint (by rw [hSt1Len]; simp [leBytes64]; omega) (by simp [leBytes64]; omega)).trans
            (list_slice_eq_of_getElem? fun idx hLo hHi => hSt1Eq idx (Or.inr (by omega)))
      constructor
      · intro hj3; subst hj3
        exact hCont st2 hSt2Len
          (by simpa [List.drop_zero] using list_slice_eq_of_getElem? (xs := st2) (ys := stack) (off := 0) (len := 2608) fun i _ hHi => hPres2 i (Or.inl hHi))
          (list_slice_eq_of_getElem? fun i hLo hHi => hPres2 i (Or.inr (Or.inl ⟨hLo, by omega⟩)))
          (by
            have hT : (st2.drop 24800).take 8192 = (stack.drop 24800).take 8192 :=
              list_slice_eq_of_getElem? fun i hLo _ => hPres2 i (Or.inr (Or.inr hLo))
            rwa [List.take_of_length_le (by rw [List.length_drop, hSt2Len]),
                 List.take_of_length_le (by rw [List.length_drop, hStackLen])] at hT)
          (fun k => by
            rw [hCnt2 k]; by_cases hk3 : k.val = 3
            · have : k = ⟨3, hjLt⟩ := Fin.ext hk3; subst this; simp [newCnt]
            · simp only [hk3, ↓reduceIte]; exact hDoneC k (by omega))
      · intro hj3
        cases remJ' with
        | zero => omega
        | succ _ =>
          exact ihJ (j + 1) st2 (by omega) (by omega) hSt2Len hPres2
            (fun k hk => by
              rw [hCnt2 k]; by_cases hkj : k.val = j
              · have : k = ⟨j, hjLt⟩ := Fin.ext hkj; subst this; simp [newCnt]
              · simp only [hkj, ↓reduceIte]; exact hDoneC k (by omega))
            (fun k hk => by rw [hCnt2 k]; simp only [show k.val ≠ j by omega, ↓reduceIte]; exact hTodoC k (by omega))
  exact hOuter 4 0 stack rfl (by decide) hStackLen (fun _ _ => rfl) (fun _ h => by omega) (fun k _ => hCntsMem k)

private theorem bv64_add_off_eq (ab0 : BitVec 64) {a b c : Nat} (h : a + b = c) :
    (ab0 + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = ab0 + BitVec.ofNat 64 c := by
  rw [bv64_add_ofNat_add, h]

private theorem bv64_sub1_eq {r : Nat} (_hr : r + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (r + 1) - 1#64 = BitVec.ofNat 64 r := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

private theorem bv64_sub4_ne0 {j : Nat} (hj : j < 3) :
    (BitVec.ofNat 64 (j + 1) - 4#64 == 0#64) = false :=
  beq_false_of_ne fun h => by
    have := congrArg (· + 4#64) h; simp only [BitVec.sub_add_cancel, BitVec.zero_add] at this
    have := congrArg BitVec.toNat this; simp only [BitVec.toNat_ofNat] at this; omega

private theorem wpRejLoop1_sound {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {jump : BlockId → List Val → SepProp}
    (hStepJ : ∀ b vs, wpPStep (kyberEncDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    {p0 : Val} {rest24 : List Val} {stack : List (BitVec 8)} {cnts : Fin 4 → Nat} {F : SepProp}
    (hRestLen : rest24.length = 24)
    (hSlot0 : rest24[0]? = some (.int .w64 (ab 0 + 2608#64)))
    (hCnt0 : rest24[8]? = some (.int .w64 (ab 0 + 24768#64)))
    (hStride : rest24[12]? = some (.int .w64 544#64))
    (hStackLen : stack.length = 32992)
    (hCntsBnd : ∀ j : Fin 4, cnts j ≤ 256)
    (hCntsMem : ∀ j : Fin 4, (stack.drop (24768 + 8 * j.val)).take 8 = leBytes64 (BitVec.ofNat 64 (cnts j)))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 32992 →
      stack'.take 2608 = stack.take 2608 →
      (stack'.drop 4784).take 19984 = (stack.drop 4784).take 19984 →
      stack'.drop 24800 = stack.drop 24800 →
      (∀ j : Fin 4, (stack'.drop (24768 + 8 * j.val)).take 8 =
        leBytes64 (BitVec.ofNat 64 (rejCountFold ((stack.drop (28896 + 504 * j.val)).take 504) 21 (cnts j)))) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢ jump 89 (p0 :: rest24)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      jump 51 (p0 :: .int .w64 0#64 :: .int .w64 (ab 0 + 28907#64) :: rest24) := by
  rcases rest24 with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7,
    _ | ⟨r8, _ | ⟨r9, _ | ⟨r10, _ | ⟨r11, _ | ⟨r12, _ | ⟨r13, _ | ⟨r14, _ | ⟨r15, _ | ⟨r16,
    _ | ⟨r17, _ | ⟨r18, _ | ⟨r19, _ | ⟨r20, _ | ⟨r21, _ | ⟨r22, _ | ⟨r23, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    <;> simp at hRestLen
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hSlot0 hCnt0 hStride
  subst hSlot0; subst hCnt0; subst hStride
  let tail : List Val := [.int .w64 (ab 0 + 2608#64), r1, r2, r3, r4, r5, r6, r7,
    .int .w64 (ab 0 + 24768#64), r9, r10, r11, .int .w64 544#64, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23]
  simpa [tail] using wpRejLoop_core hStepJ (bStore := 50) (bHdr := 51) (bAdd := 52) (bLatch := 53) (bCheck := 54) (bLadder := 55) (bExit := 89)
    (numChunks := 21) (colStride := 504) (bufBase := 28896) (initEnv := rej1InitEnv)
    (hdrArgs := fun j => [p0, .int .w64 (BitVec.ofNat 64 j), .int .w64 (ab 0 + BitVec.ofNat 64 (28907 + 504 * j))] ++ tail)
    (bodyPre := fun j s => [p0, .int .w64 (BitVec.ofNat 64 (j + 1)), .int .w64 (ab 0 + BitVec.ofNat 64 (28907 + 504 * j)),
      .int .w64 (BitVec.ofNat 64 j), .int .w64 (BitVec.ofNat 64 s)] ++ tail)
    (exitArgs := p0 :: tail) (by decide) (by decide) (by decide) (by decide) rej1_ladder_ok
    (fun j done sampled rem acc chunk hj => mkRejInitEnv_denote rfl rfl rfl (by
      simp [tail, show (ab 0 + BitVec.ofNat 64 (28896 + 504 * j + 24 * done)) + 11#64 =
        ab 0 + BitVec.ofNat 64 (28896 + 11 + 504 * j + 24 * done) from bv64_add_off_eq (ab 0) (by omega)]))
    (fun j done sampled rem P hGe hLt hLe => wpStep_of_blk hStepJ kdivBlk54_eq (wpOps_evalPureOps (by rfl) (by
      by_cases h256 : 256 ≤ sampled
      · exact wpTerm_condBr_true_erased (by simp [tail, envGet, evalCorePureOp, evalCmpPred, argAt, Val.asInt, Val.asBool,
          show BitVec.ule 256#64 (BitVec.ofNat 64 sampled) = true by simp [BitVec.ule]; omega]) (by simpa [tail, envGetList, envGet] using hGe h256)
      · exact wpTerm_condBr_false_erased (by simp [tail, envGet, evalCorePureOp, evalCmpPred, argAt, Val.asInt, Val.asBool,
          show BitVec.ule 256#64 (BitVec.ofNat 64 sampled) = false by simp [BitVec.ule]; omega]) (by simpa [tail, envGetList, envGet] using hLt (by omega)))))
    (fun j done sampled rem acc P hK => wpStep_of_blk hStepJ kdivBlk52_eq (wpOps_evalPureOps (by rfl) (wpTerm_br_erased (by
      simpa [tail, envGetList, envGet, evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.add_comm, BitVec.ofNat_add] using hK))))
    (fun j done sampled rem' P hj hSum hZ hS => wpStep_of_blk hStepJ kdivBlk53_eq (wpOps_evalPureOps (by rfl) (by
      have hSub1 := bv64_sub1_eq (r := rem') (by omega)
      cases rem' with
      | zero => exact wpTerm_condBr_true_erased (by simp [envGet, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool]) (by simpa [tail, envGetList, envGet] using hZ rfl)
      | succ rem'' =>
        have hCond : (BitVec.ofNat 64 (rem'' + 1 + 1) - 1#64 == 0#64) = false := by
          rw [hSub1]; exact beq_false_of_ne fun h => by have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        exact wpTerm_condBr_false_erased (by simp [envGet, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool, hCond]) (by
          simpa [tail, envGetList, envGet, evalCorePureOp, evalBinOp, argAt, Val.asInt, hSub1,
            bv64_add_off_eq (ab 0) (show (28907 + 504 * j + 24 * done) + 24 = 28907 + 504 * j + 24 * (done + 1) by omega)] using hS rem'' rfl))))
    (fun j hj st c hStLen hC hK => wpStep_of_blk hStepJ kdivBlk51_eq (by
      rw [show kdivBlk51.ops = kdivBlk51.ops.take 5 ++ (kdivBlk51.ops[5]'(by decide) :: kdivBlk51.ops.drop 6) from rfl]
      refine wpOps_evalPureOps_prefix (by rfl) (wpOps_load64_flat hStLen (by omega)
        (by simpa [tail, envGet, evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64, W.bits] using bv64_cnt_addr (ab 0) hj) hC
        (wpOps_evalPureOps (by rfl) (wpTerm_br_erased ?_)))
      simpa [tail, envGetList, envGet, evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.zero_or,
        bv64_slot_addr (ab 0) hj, BitVec.ofNat_add, show (21#32 : BitVec 32).zeroExtend 64 = BitVec.ofNat 64 21 from rfl] using hK))
    (fun j hj st newCnt hStLen hK => wpStep_of_blk hStepJ kdivBlk50_eq (by
      rw [show kdivBlk50.ops = kdivBlk50.ops.take 12 ++ [kdivBlk50.ops[12]'(by decide)] from rfl]
      refine wpOps_evalPureOps_prefix (by rfl) (wpOps_store64_flat (off := 24768 + 8 * j) (v := BitVec.ofNat 64 newCnt) hStLen (by omega)
        (by simpa [tail, envGet, evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64, W.bits] using bv64_cnt_addr (ab 0) hj) rfl
        (wpOps_nil_erased ?_))
      by_cases hj3 : j = 3
      · subst hj3; exact wpTerm_condBr_true_erased (by simp [tail, envGet, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool])
          (by simpa [tail, envGetList, envGet, evalCorePureOp, argAt] using hK.1 rfl)
      · exact wpTerm_condBr_false_erased (by simp [tail, envGet, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool, bv64_sub4_ne0 (j := j) (by omega)])
          (by simpa [tail, envGetList, envGet, evalCorePureOp, evalBinOp, argAt, Val.asInt,
            bv64_add_off_eq (ab 0) (show (28907 + 504 * j) + 504 = 28907 + 504 * (j + 1) by omega)] using hK.2 (by omega))))
    hStackLen hCntsBnd hCntsMem hCont

private theorem wpRejLoop2_sound {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {jump : BlockId → List Val → SepProp}
    (hStepJ : ∀ b vs, wpPStep (kyberEncDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    {p0 : Val} {rest25 : List Val} {stack : List (BitVec 8)} {cnts : Fin 4 → Nat} {F : SepProp}
    (hRestLen : rest25.length = 25)
    (hSlot0 : rest25[0]? = some (.int .w64 (ab 0 + 2608#64)))
    (hCnt0 : rest25[7]? = some (.int .w64 (ab 0 + 24768#64)))
    (hStride : rest25[11]? = some (.int .w64 544#64))
    (hStackLen : stack.length = 32992)
    (hCntsBnd : ∀ j : Fin 4, cnts j ≤ 256)
    (hCntsMem : ∀ j : Fin 4, (stack.drop (24768 + 8 * j.val)).take 8 = leBytes64 (BitVec.ofNat 64 (cnts j)))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 32992 →
      stack'.take 2608 = stack.take 2608 →
      (stack'.drop 4784).take 19984 = (stack.drop 4784).take 19984 →
      stack'.drop 24800 = stack.drop 24800 →
      (∀ j : Fin 4, (stack'.drop (24768 + 8 * j.val)).take 8 =
        leBytes64 (BitVec.ofNat 64 (rejCountFold ((stack.drop (26816 + 168 * j.val)).take 168) 7 (cnts j)))) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢ jump 148 (p0 :: rest25)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      jump 110 (p0 :: .int .w64 (ab 0 + 26827#64) :: .int .w64 0#64 :: rest25) := by
  rcases rest25 with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7,
    _ | ⟨r8, _ | ⟨r9, _ | ⟨r10, _ | ⟨r11, _ | ⟨r12, _ | ⟨r13, _ | ⟨r14, _ | ⟨r15, _ | ⟨r16,
    _ | ⟨r17, _ | ⟨r18, _ | ⟨r19, _ | ⟨r20, _ | ⟨r21, _ | ⟨r22, _ | ⟨r23, _ | ⟨r24, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    <;> simp at hRestLen
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hSlot0 hCnt0 hStride
  subst hSlot0; subst hCnt0; subst hStride
  let tail : List Val := [.int .w64 (ab 0 + 2608#64), r1, r2, r3, r4, r5, r6,
    .int .w64 (ab 0 + 24768#64), r8, r9, r10, .int .w64 544#64, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24]
  simpa [tail] using wpRejLoop_core hStepJ (bStore := 109) (bHdr := 110) (bAdd := 111) (bLatch := 112) (bCheck := 113) (bLadder := 114) (bExit := 148)
    (numChunks := 7) (colStride := 168) (bufBase := 26816) (initEnv := rej2InitEnv)
    (hdrArgs := fun j => [p0, .int .w64 (ab 0 + BitVec.ofNat 64 (26827 + 168 * j)), .int .w64 (BitVec.ofNat 64 j)] ++ tail)
    (bodyPre := fun j s => [p0, .int .w64 (ab 0 + BitVec.ofNat 64 (26827 + 168 * j)), .int .w64 (BitVec.ofNat 64 j),
      .int .w64 (BitVec.ofNat 64 (j + 1)), .int .w64 (BitVec.ofNat 64 s)] ++ tail)
    (exitArgs := p0 :: tail) (by decide) (by decide) (by decide) (by decide) rej2_ladder_ok
    (fun j done sampled rem acc chunk hj => mkRejInitEnv_denote rfl rfl rfl (by
      simp [tail, show (ab 0 + BitVec.ofNat 64 (26816 + 168 * j + 24 * done)) + 11#64 =
        ab 0 + BitVec.ofNat 64 (26816 + 11 + 168 * j + 24 * done) from bv64_add_off_eq (ab 0) (by omega)]))
    (fun j done sampled rem P hGe hLt hLe => wpStep_of_blk hStepJ kdivBlk113_eq (wpOps_evalPureOps (by rfl) (by
      by_cases h256 : 256 ≤ sampled
      · exact wpTerm_condBr_true_erased (by simp [tail, envGet, evalCorePureOp, evalCmpPred, argAt, Val.asInt, Val.asBool,
          show BitVec.ule 256#64 (BitVec.ofNat 64 sampled) = true by simp [BitVec.ule]; omega]) (by simpa [tail, envGetList, envGet] using hGe h256)
      · exact wpTerm_condBr_false_erased (by simp [tail, envGet, evalCorePureOp, evalCmpPred, argAt, Val.asInt, Val.asBool,
          show BitVec.ule 256#64 (BitVec.ofNat 64 sampled) = false by simp [BitVec.ule]; omega]) (by simpa [tail, envGetList, envGet] using hLt (by omega)))))
    (fun j done sampled rem acc P hK => wpStep_of_blk hStepJ kdivBlk111_eq (wpOps_evalPureOps (by rfl) (wpTerm_br_erased (by
      simpa [tail, envGetList, envGet, evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.add_comm, BitVec.ofNat_add] using hK))))
    (fun j done sampled rem' P hj hSum hZ hS => wpStep_of_blk hStepJ kdivBlk112_eq (wpOps_evalPureOps (by rfl) (by
      have hSub1 := bv64_sub1_eq (r := rem') (by omega)
      cases rem' with
      | zero => exact wpTerm_condBr_true_erased (by simp [envGet, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool]) (by simpa [tail, envGetList, envGet] using hZ rfl)
      | succ rem'' =>
        have hCond : (BitVec.ofNat 64 (rem'' + 1 + 1) - 1#64 == 0#64) = false := by
          rw [hSub1]; exact beq_false_of_ne fun h => by have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        exact wpTerm_condBr_false_erased (by simp [envGet, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool, hCond]) (by
          simpa [tail, envGetList, envGet, evalCorePureOp, evalBinOp, argAt, Val.asInt, hSub1,
            bv64_add_off_eq (ab 0) (show (26827 + 168 * j + 24 * done) + 24 = 26827 + 168 * j + 24 * (done + 1) by omega)] using hS rem'' rfl))))
    (fun j hj st c hStLen hC hK => wpStep_of_blk hStepJ kdivBlk110_eq (by
      rw [show kdivBlk110.ops = kdivBlk110.ops.take 5 ++ (kdivBlk110.ops[5]'(by decide) :: kdivBlk110.ops.drop 6) from rfl]
      refine wpOps_evalPureOps_prefix (by rfl) (wpOps_load64_flat hStLen (by omega)
        (by simpa [tail, envGet, evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64, W.bits] using bv64_cnt_addr (ab 0) hj) hC
        (wpOps_evalPureOps (by rfl) (wpTerm_br_erased ?_)))
      simpa [tail, envGetList, envGet, evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.zero_or,
        bv64_slot_addr (ab 0) hj, BitVec.ofNat_add, show (7#32 : BitVec 32).zeroExtend 64 = BitVec.ofNat 64 7 from rfl] using hK))
    (fun j hj st newCnt hStLen hK => wpStep_of_blk hStepJ kdivBlk109_eq (by
      rw [show kdivBlk109.ops = kdivBlk109.ops.take 12 ++ [kdivBlk109.ops[12]'(by decide)] from rfl]
      refine wpOps_evalPureOps_prefix (by rfl) (wpOps_store64_flat (off := 24768 + 8 * j) (v := BitVec.ofNat 64 newCnt) hStLen (by omega)
        (by simpa [tail, envGet, evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64, W.bits] using bv64_cnt_addr (ab 0) hj) rfl
        (wpOps_nil_erased ?_))
      by_cases hj3 : j = 3
      · subst hj3; exact wpTerm_condBr_true_erased (by simp [tail, envGet, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool])
          (by simpa [tail, envGetList, envGet, evalCorePureOp, argAt] using hK.1 rfl)
      · exact wpTerm_condBr_false_erased (by simp [tail, envGet, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, Val.asBool, bv64_sub4_ne0 (j := j) (by omega)])
          (by simpa [tail, envGetList, envGet, evalCorePureOp, evalBinOp, argAt, Val.asInt,
            bv64_add_off_eq (ab 0) (show (26827 + 168 * j) + 168 = 26827 + 168 * (j + 1) by omega)] using hK.2 (by omega))))
    hStackLen hCntsBnd hCntsMem hCont

/-! ### Section 3E.5: Pure SHAKE-128 Lemmas, Computable Row Certificates, & Row Induction/Coinduction -/

private def rowSeed (pkBs : List (BitVec 8)) (row j : Nat) : List (BitVec 8) :=
  (pkBs.drop 1536).take 32 ++ [BitVec.ofNat 8 row, BitVec.ofNat 8 j]

private def rowRhoW (pkBs : List (BitVec 8)) : Nat → BitVec 64
  | 0 => LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (decodeW128 ((pkBs.drop 1536).take 16)) 0
  | 1 => LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (decodeW128 ((pkBs.drop 1536).take 16)) 1
  | 2 => LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (decodeW128 ((pkBs.drop 1552).take 16)) 0
  | 3 => LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (decodeW128 ((pkBs.drop 1552).take 16)) 1
  | _ => 0#64

private def keccakInitRowState (pkBs : List (BitVec 8)) (row j : Nat) : KeccakState :=
  Array.ofFn (n := 25) fun ⟨idx, _⟩ =>
    if idx < 4 then rowRhoW pkBs idx
    else if idx = 4 then 0x1f0000#64 ||| (BitVec.ofNat 64 j <<< 8#64) ||| BitVec.ofNat 64 row
    else if idx = 20 then 0x8000000000000000#64
    else 0#64

private theorem unpackLane64_eq_leBytes64 (w : BitVec 64) : unpackLane64 w = leBytes64 w := by
  simp only [unpackLane64, leBytes64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_ushiftRight, hi, Nat.add_comm])

private theorem packLane64_leBytes64 (w : BitVec 64) : packLane64 (leBytes64 w) 0 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp [packLane64, leBytes64]

private theorem packLane64_congr {bs1 bs2 : List (BitVec 8)} {off1 off2 : Nat}
    (h : ∀ r < 8, bs1.getD (off1 + r) 0#8 = bs2.getD (off2 + r) 0#8) :
    packLane64 bs1 off1 = packLane64 bs2 off2 := by
  unfold packLane64
  rw [show bs1.getD off1 0#8 = bs2.getD off2 0#8 by simpa using h 0 (by decide),
    h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

private theorem rho32_eq_leBytes64 {pkBs : List (BitVec 8)} (hpk : pkBs.length = 1568) :
    (pkBs.drop 1536).take 32 =
      leBytes64 (rowRhoW pkBs 0) ++ leBytes64 (rowRhoW pkBs 1) ++ leBytes64 (rowRhoW pkBs 2) ++ leBytes64 (rowRhoW pkBs 3) := by
  have hSplit : (pkBs.drop 1536).take 32 = (pkBs.drop 1536).take 16 ++ (pkBs.drop 1552).take 16 := by
    have h1 := List.take_append_drop 16 ((pkBs.drop 1536).take 32)
    rw [List.take_take, Nat.min_eq_left (by decide), List.drop_take, List.drop_drop, Nat.add_comm] at h1; exact h1.symm
  rw [hSplit, ← leBytes128_decodeW128 (bs := (pkBs.drop 1536).take 16) (by rw [List.length_take, List.length_drop, hpk]; omega),
    ← leBytes128_decodeW128 (bs := (pkBs.drop 1552).take 16) (by rw [List.length_take, List.length_drop, hpk]; omega),
    leBytes128_eq_append_lanes, leBytes128_eq_append_lanes, ← List.append_assoc]; rfl

private theorem keccakAbsorb_rowSeed_eq {pkBs : List (BitVec 8)} (hpk : pkBs.length = 1568)
    {row j : Nat} (hRow : row < 4) (hj : j < 4) :
    keccakAbsorb 21 0x1f#8 (rowSeed pkBs row j) = keccakF1600 (keccakInitRowState pkBs row j) := by
  let seed := rowSeed pkBs row j
  have hSeedLen : seed.length = 34 := by simp [seed, rowSeed, List.length_append, List.length_take, List.length_drop, hpk]
  change keccakAbsorb 21 0x1f#8 seed = _
  unfold keccakAbsorb keccakPadBlocks
  simp only [show (8 * 21 : Nat) = 168 by decide, show (168 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
    hSeedLen, show 34 / 168 = 0 by decide, show 34 % 168 = 34 by decide, Nat.zero_mul, List.range_zero, List.map_nil,
    List.nil_append, List.drop_zero, List.foldl_cons, List.foldl_nil]
  unfold keccakAbsorbBlock; refine congrArg keccakF1600 (Array.ext (by simp [keccakInitRowState]) fun idx h1 h2 => ?_)
  simp only [Array.getElem_ofFn, keccakInitRowState, show keccakZeroState.getD idx 0#64 = 0#64 by simp [keccakZeroState, Array.getD], BitVec.zero_xor]
  let lastBlock := (List.range 168).map fun m =>
    let base : BitVec 8 := if m < 34 then seed.getD m 0#8 else if m == 34 then 0x1f#8 else 0#8
    if m == 167 then base ^^^ 0x80#8 else base
  have hLB : ∀ m < 168, lastBlock.getD m 0#8 =
      let base : BitVec 8 := if m < 34 then seed.getD m 0#8 else if m == 34 then 0x1f#8 else 0#8
      if m == 167 then base ^^^ 0x80#8 else base := fun m hm => by simp [lastBlock, List.getD, List.getElem?_range hm]
  by_cases h4 : idx < 4
  · simp only [show idx < 21 by omega, h4, ↓reduceIte]
    have hPack : packLane64 lastBlock (8 * idx) = packLane64 (leBytes64 (rowRhoW pkBs idx)) 0 :=
      packLane64_congr fun r hr => by
        rw [hLB (8 * idx + r) (by omega)]
        simp only [show 8 * idx + r < 34 by omega, show (8 * idx + r == 167) = false from beq_false_of_ne (by omega), Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hGet : seed.getD (8 * idx + r) 0#8 = ((pkBs.drop 1536).take 32).getD (8 * idx + r) 0#8 := by
          simp only [seed, rowSeed, List.getD]; rw [List.getElem?_append_left (by rw [List.length_take, List.length_drop, hpk]; omega)]
        rw [hGet, rho32_eq_leBytes64 hpk]; interval_cases idx <;> interval_cases r <;> simp [leBytes64]
    rw [hPack, packLane64_leBytes64]
  · by_cases hEq4 : idx = 4
    · subst hEq4; simp only [show (4 : Nat) < 21 by decide, show ¬ (4 : Nat) < 4 by decide, ↓reduceIte]
      have hS32 : seed[32]?.getD 0#8 = BitVec.ofNat 8 row := by
        simp only [seed, rowSeed]; rw [List.getElem?_append_right (by rw [List.length_take, List.length_drop, hpk]; omega)]; simp [List.length_take, List.length_drop, hpk]
      have hS33 : seed[33]?.getD 0#8 = BitVec.ofNat 8 j := by
        simp only [seed, rowSeed]; rw [List.getElem?_append_right (by rw [List.length_take, List.length_drop, hpk]; omega)]; simp [List.length_take, List.length_drop, hpk]
      have hPack : packLane64 lastBlock 32 = packLane64 [BitVec.ofNat 8 row, BitVec.ofNat 8 j, 0x1f#8, 0#8, 0#8, 0#8, 0#8, 0#8] 0 :=
        packLane64_congr fun r hr => by rw [hLB (32 + r) (by omega)]; interval_cases r <;> simp [List.getD] <;> first | exact hS32 | exact hS33
      rw [hPack]; interval_cases row <;> interval_cases j <;> decide
    · by_cases hEq20 : idx = 20
      · subst hEq20; simp only [show (20 : Nat) < 21 by decide, show ¬ (20 : Nat) < 4 by decide, show (20 : Nat) ≠ 4 by decide, ↓reduceIte]
        rw [packLane64_congr (bs2 := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0x80#8]) (off2 := 0) fun r hr => by rw [hLB (160 + r) (by omega)]; interval_cases r <;> simp]; decide
      · by_cases h21 : idx < 21
        · simp only [h21, h4, hEq4, hEq20, ↓reduceIte]
          rw [packLane64_congr (bs2 := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (off2 := 0) fun r hr => by
            rw [hLB (8 * idx + r) (by omega)]
            simp only [show ¬ (8 * idx + r < 34) by omega, show (8 * idx + r == 34) = false from beq_false_of_ne (by omega),
              show (8 * idx + r == 167) = false from beq_false_of_ne (by omega), Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            interval_cases r <;> rfl]; decide
        · simp only [h21, h4, hEq4, hEq20, ↓reduceIte]

private theorem keccakExtractRate_21_of_words {bs : List (BitVec 8)} {s : KeccakState}
    (hLen : bs.length = 168) (hW : ∀ k < 21, (bs.drop (8 * k)).take 8 = leBytes64 (s.getD k 0#64)) :
    bs = keccakExtractRate 21 s := by
  have hAux : ∀ n ≤ 21, bs.take (8 * n) = ((List.range n).map fun idx => unpackLane64 (s.getD idx 0#64)).flatten := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hSplit : bs.take (8 * (n + 1)) = bs.take (8 * n) ++ (bs.drop (8 * n)).take 8 := by
        have h1 := List.take_append_drop (8 * n) (bs.take (8 * (n + 1)))
        rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, show 8 * (n + 1) - 8 * n = 8 by omega] at h1; exact h1.symm
      rw [hSplit, ih (by omega), hW n (by omega), List.range_succ, List.map_append, List.flatten_append,
        List.map_singleton, List.flatten_singleton, unpackLane64_eq_leBytes64]
  have h21 := hAux 21 (Nat.le_refl _)
  rwa [show (8 * 21 : Nat) = 168 by decide, List.take_of_length_le (by omega)] at h21

private def RowTerminates (pkBs : List (BitVec 8)) (row : Nat) : Prop :=
  ∀ j < 4, Shake128SeedTerminates (rowSeed pkBs row j)

private theorem rowTerminates_budget {pkBs : List (BitVec 8)} {row : Nat} (h : RowTerminates pkBs row) :
    ∃ W : Nat, ∀ j < 4, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rowSeed pkBs row j) (W + 3))).length := by
  obtain ⟨w0, hw0⟩ := h 0 (by decide); obtain ⟨w1, hw1⟩ := h 1 (by decide)
  obtain ⟨w2, hw2⟩ := h 2 (by decide); obtain ⟨w3, hw3⟩ := h 3 (by decide)
  refine ⟨max w0 (max w1 (max w2 w3)), fun j hj => ?_⟩
  interval_cases j
  · exact Nat.le_trans hw0 (parseRej12Candidates_shake128_mono (by omega))
  · exact Nat.le_trans hw1 (parseRej12Candidates_shake128_mono (by omega))
  · exact Nat.le_trans hw2 (parseRej12Candidates_shake128_mono (by omega))
  · exact Nat.le_trans hw3 (parseRej12Candidates_shake128_mono (by omega))

private theorem exists_first_div_row {pkBs : List (BitVec 8)} (_hpk : pkBs.length = 1568)
    (hdiv : ¬ Kyber1024EncapsTerminates pkBs) :
    ∃ r₀ < 4, (∀ r < r₀, RowTerminates pkBs r) ∧ ¬ RowTerminates pkBs r₀ := by
  have hTake32 : ((pkBs.drop 1536).take 32).take 32 = (pkBs.drop 1536).take 32 := by rw [List.take_take, Nat.min_self]
  by_cases h0 : RowTerminates pkBs 0
  · by_cases h1 : RowTerminates pkBs 1
    · by_cases h2 : RowTerminates pkBs 2
      · by_cases h3 : RowTerminates pkBs 3
        · exfalso; apply hdiv; intro i j hi hj; rw [hTake32]
          interval_cases i
          · exact h0 j hj
          · exact h1 j hj
          · exact h2 j hj
          · exact h3 j hj
        · exact ⟨3, by decide, fun r hr => match r, hr with | 0, _ => h0 | 1, _ => h1 | 2, _ => h2, h3⟩
      · exact ⟨2, by decide, fun r hr => match r, hr with | 0, _ => h0 | 1, _ => h1, h2⟩
    · exact ⟨1, by decide, fun r hr => match r, hr with | 0, _ => h0, h1⟩
  · exact ⟨0, by decide, fun _ hr => by omega, h0⟩

private theorem cst16_off2590_bytes_eq : cst16_off2590Atom.bytes = leBytes64 0#64 ++ leBytes64 4#64 := by decide
private theorem cst16_off2580_bytes_eq : cst16_off2580Atom.bytes = leBytes64 0x1f0300#64 ++ leBytes64 0#64 := by decide
private theorem cst16_off2570_bytes_eq : cst16_off2570Atom.bytes = leBytes64 0x1f0200#64 ++ leBytes64 0#64 := by decide
private theorem cst16_off2560_bytes_eq : cst16_off2560Atom.bytes = leBytes64 0x1f0100#64 ++ leBytes64 0#64 := by decide
private theorem cst16_off2550_bytes_eq : cst16_off2550Atom.bytes = leBytes64 0xffffffffff0000ff#64 ++ leBytes64 0xffffffffffffffff#64 := by decide

private theorem slice16_to_8s {bs : List (BitVec 8)} {off : Nat} {a b : BitVec 64}
    (h : (bs.drop off).take 16 = leBytes64 a ++ leBytes64 b) :
    (bs.drop off).take 8 = leBytes64 a ∧ (bs.drop (off + 8)).take 8 = leBytes64 b :=
  ⟨by simpa [List.take_take, List.take_append_of_le_length, leBytes64] using congrArg (List.take 8) h,
   by simpa [List.drop_take, List.drop_drop, List.drop_append, leBytes64] using congrArg (List.drop 8) h⟩

private theorem slice16_of_8s {bs : List (BitVec 8)} {off : Nat} {a b : BitVec 64}
    (h0 : (bs.drop off).take 8 = leBytes64 a) (h1 : (bs.drop (off + 8)).take 8 = leBytes64 b) :
    (bs.drop off).take 16 = leBytes64 a ++ leBytes64 b := by
  have hSp := List.take_append_drop 8 ((bs.drop off).take 16)
  rw [List.take_take, Nat.min_eq_left (by decide), List.drop_take, List.drop_drop, show (16 : Nat) - 8 = 8 by decide, h0, h1] at hSp
  exact hSp.symm

private def gInitRowGm : GMem :=
  [(144, .const 0#64), (152, .const 4#64), (160, .const 0x1f0300#64), (168, .const 0#64),
   (176, .const 0x1f0200#64), (184, .const 0#64), (192, .const 0x1f0100#64), (200, .const 0#64),
   (216, .ptr 26827), (224, .ptr 28907), (232, .ptr 29160), (272, .const 0xffffffffff0000ff#64),
   (280, .const 0xffffffffffffffff#64), (288, .rho 3), (296, .rho 3), (304, .rho 2), (312, .rho 2),
   (320, .rho 1), (328, .rho 1), (336, .rho 0), (344, .rho 0)]

private def gB13Sargs : List GVal :=
  [.i64 .row, .i64 (.ptr 2608), .i64 .rcBase, .i64 (.ptr 26816), .i64 (.ptr 26827),
   .i64 (.ptr 27080), .i64 (.ptr 33056), .i64 (.ptr 24768), .i64 (.const 256#64), .i64 (.const 544#64)]

private def gB152Sargs : List GVal :=
  [.i64 .rowPlus1, .i64 (.ptr 2608), .i64 .row, .i64 .rcBase,
   .i64 (.ptr 27080), .i64 (.ptr 33056), .i64 (.ptr 24768), .i64 (.const 544#64)]

private theorem gB13Sargs_matches (ctx : GCtx) (pl : LinkPlacement) (ab0 : BitVec 64) (row : Nat)
    (hAb0 : ctx.ab0 = ab0) (hRc : ctx.rcBase = pl.atomAddr keccakRcAtom.id) (hRow : ctx.row = row) :
    List.Forall₂ (GVal.Matches ctx) gB13Sargs (kyberDivB13Args pl ab0 row) := by
  simp [gB13Sargs, kyberDivB13Args, GVal.Matches, G64.eval, hAb0, hRc, hRow]

private theorem kyberDivB152Args_of_matches (ctx : GCtx) (pl : LinkPlacement) (ab0 : BitVec 64) (row : Nat)
    (hAb0 : ctx.ab0 = ab0) (hRc : ctx.rcBase = pl.atomAddr keccakRcAtom.id) (hRow : ctx.row = row)
    {args : List Val} (hM : List.Forall₂ (GVal.Matches ctx) gB152Sargs args) : args = kyberDivB152Args pl ab0 row := by
  rcases hM with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  simp only [kyberDivB152Args, gM_i64 h0, gM_i64 h1, gM_i64 h2, gM_i64 h3, gM_i64 h4, gM_i64 h5, gM_i64 h6, gM_i64 h7, G64.eval, hAb0, hRc, hRow]

private theorem gMemMatches_initRowGm {ctx : GCtx} {pkBs stack : List (BitVec 8)}
    (hRho : ∀ k < 4, ctx.rhoW k = rowRhoW pkBs k)
    (hInv232 : RowStackInv232 ctx.ab0 (decodeW128 ((pkBs.drop 1536).take 16)) (decodeW128 ((pkBs.drop 1552).take 16)) stack) :
    GMemMatches ctx gInitRowGm stack := by
  rcases hInv232 with ⟨⟨hLen, h144, h160, h176, h192, h216, h224, h272, h288, h304, h320, h336⟩, h232⟩
  rw [cst16_off2590_bytes_eq] at h144; obtain ⟨h144a, h152a⟩ := slice16_to_8s h144
  rw [cst16_off2580_bytes_eq] at h160; obtain ⟨h160a, h168a⟩ := slice16_to_8s h160
  rw [cst16_off2570_bytes_eq] at h176; obtain ⟨h176a, h184a⟩ := slice16_to_8s h176
  rw [cst16_off2560_bytes_eq] at h192; obtain ⟨h192a, h200a⟩ := slice16_to_8s h192
  rw [cst16_off2550_bytes_eq] at h272; obtain ⟨h272a, h280a⟩ := slice16_to_8s h272
  rw [leBytes128_eq_append_lanes, lane64_dup2x64, lane64_dup2x64] at h288 h304 h320 h336
  obtain ⟨h288a, h296a⟩ := slice16_to_8s h288; obtain ⟨h304a, h312a⟩ := slice16_to_8s h304
  obtain ⟨h320a, h328a⟩ := slice16_to_8s h320; obtain ⟨h336a, h344a⟩ := slice16_to_8s h336
  refine ⟨hLen, fun p hp => ?_⟩
  simp only [gInitRowGm, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, by decide, ?_⟩ <;>
    simp [G64.eval, hRho 0 (by decide), hRho 1 (by decide), hRho 2 (by decide), hRho 3 (by decide), rowRhoW,
      h144a, h152a, h160a, h168a, h176a, h184a, h192a, h200a, h216, h224, h232,
      h272a, h280a, h288a, h296a, h304a, h312a, h320a, h328a, h336a, h344a]

private def gMemSub (sub sup : GMem) : Bool := sub.all fun p => gLookup8 sup p.1 == some p.2

private theorem gMemMatches_of_sub {ctx : GCtx} {sub sup : GMem} {stack : List (BitVec 8)}
    (hSub : gMemSub sub sup = true) (hSup : GMemMatches ctx sup stack) : GMemMatches ctx sub stack :=
  ⟨hSup.1, fun p hp => hSup.2 p (gLookup8_mem (beq_iff_eq.mp (List.all_eq_true.mp hSub p hp)))⟩

private theorem rowStackInv232_of_gMemMatches {ctx : GCtx} {gm : GMem} {pkBs stack : List (BitVec 8)}
    (hRho : ∀ k < 4, ctx.rhoW k = rowRhoW pkBs k) (hSub : gMemSub gInitRowGm gm = true) (hMem : GMemMatches ctx gm stack) :
    RowStackInv232 ctx.ab0 (decodeW128 ((pkBs.drop 1536).take 16)) (decodeW128 ((pkBs.drop 1552).take 16)) stack := by
  have hM := gMemMatches_of_sub hSub hMem
  have hAt : ∀ p ∈ gInitRowGm, (stack.drop p.1).take 8 = leBytes64 (p.2.eval ctx) := fun p hp => (hM.2 p hp).2.2
  have hR0 := hRho 0 (by decide); have hR1 := hRho 1 (by decide); have hR2 := hRho 2 (by decide); have hR3 := hRho 3 (by decide)
  refine ⟨⟨hM.1,
    by rw [cst16_off2590_bytes_eq]; exact slice16_of_8s (hAt (144, .const 0#64) (by decide)) (hAt (152, .const 4#64) (by decide)),
    by rw [cst16_off2580_bytes_eq]; exact slice16_of_8s (hAt (160, .const 0x1f0300#64) (by decide)) (hAt (168, .const 0#64) (by decide)),
    by rw [cst16_off2570_bytes_eq]; exact slice16_of_8s (hAt (176, .const 0x1f0200#64) (by decide)) (hAt (184, .const 0#64) (by decide)),
    by rw [cst16_off2560_bytes_eq]; exact slice16_of_8s (hAt (192, .const 0x1f0100#64) (by decide)) (hAt (200, .const 0#64) (by decide)),
    hAt (216, .ptr 26827) (by decide), hAt (224, .ptr 28907) (by decide),
    by rw [cst16_off2550_bytes_eq]; exact slice16_of_8s (hAt (272, .const 0xffffffffff0000ff#64) (by decide)) (hAt (280, .const 0xffffffffffffffff#64) (by decide)),
    by rw [leBytes128_eq_append_lanes, lane64_dup2x64, lane64_dup2x64]; exact slice16_of_8s (by simpa [G64.eval, hR3, rowRhoW] using hAt (288, .rho 3) (by decide)) (by simpa [G64.eval, hR3, rowRhoW] using hAt (296, .rho 3) (by decide)),
    by rw [leBytes128_eq_append_lanes, lane64_dup2x64, lane64_dup2x64]; exact slice16_of_8s (by simpa [G64.eval, hR2, rowRhoW] using hAt (304, .rho 2) (by decide)) (by simpa [G64.eval, hR2, rowRhoW] using hAt (312, .rho 2) (by decide)),
    by rw [leBytes128_eq_append_lanes, lane64_dup2x64, lane64_dup2x64]; exact slice16_of_8s (by simpa [G64.eval, hR1, rowRhoW] using hAt (320, .rho 1) (by decide)) (by simpa [G64.eval, hR1, rowRhoW] using hAt (328, .rho 1) (by decide)),
    by rw [leBytes128_eq_append_lanes, lane64_dup2x64, lane64_dup2x64]; exact slice16_of_8s (by simpa [G64.eval, hR0, rowRhoW] using hAt (336, .rho 0) (by decide)) (by simpa [G64.eval, hR0, rowRhoW] using hAt (344, .rho 0) (by decide))⟩,
   hAt (232, .ptr 29160) (by decide)⟩

private def k1InLanes (k : Nat) : G64 × G64 :=
  if k < 4 then (.rho k, .rho k)
  else if k == 4 then
    (.bsl (.const 0xffffffffff0000ff#64) (.ins8_0 (.const 0#64) .row) (.const 0x001f001f001f001f#64),
     .bsl (.const 0xffffffffff0000ff#64) (.ins8_0 (.const 0#64) .row) (.const 0x1f0100#64))
  else if k == 20 then (.const 0x8000000000000000#64, .const 0x8000000000000000#64)
  else (.const 0#64, .const 0#64)

private def k2InLanes (k : Nat) : G64 × G64 :=
  if k < 4 then (.rho k, .rho k)
  else if k == 4 then
    (.bit (.const 0x1f0200#64) (.ins8_0 (.const 0#64) .row) (.const 0xffffffffff0000ff#64),
     .bsl (.const 0xffffffffff0000ff#64) (.ins8_0 (.const 0#64) .row) (.const 0x1f0300#64))
  else if k == 20 then (.const 0x8000000000000000#64, .const 0x8000000000000000#64)
  else (.const 0#64, .const 0#64)

private def kPairInLanes (st0 st1 : Nat) (k : Nat) : G64 × G64 := (.lane st0 k, .lane st1 k)

private theorem kInitLane_eval {ctx : GCtx} {pkBs : List (BitVec 8)} {j : Nat} {e4 : G64}
    (hRho : ∀ k < 4, ctx.rhoW k = rowRhoW pkBs k)
    (h4Eq : e4.eval ctx = 0x1f0000#64 ||| (BitVec.ofNat 64 j <<< 8#64) ||| BitVec.ofNat 64 ctx.row) :
    ∀ k < 25, (if k < 4 then G64.rho k else if k == 4 then e4 else if k == 20 then .const 0x8000000000000000#64 else .const 0#64).eval ctx =
      (keccakInitRowState pkBs ctx.row j).getD k 0#64 := fun k hk => by
  simp only [keccakInitRowState, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some]
  by_cases h4 : k < 4
  · simp [h4, G64.eval, hRho k h4]
  · by_cases hE4 : k = 4
    · subst hE4; simp only [h4, beq_self_eq_true, ↓reduceIte]; exact h4Eq
    · by_cases hE20 : k = 20
      · subst hE20; simp [G64.eval]
      · simp [h4, hE4, hE20, G64.eval]

private theorem kInitPair_eval {ctx : GCtx} {pkBs : List (BitVec 8)} {j0 j1 : Nat} {e0 e1 : G64}
    (hRho : ∀ k < 4, ctx.rhoW k = rowRhoW pkBs k)
    (h0 : e0.eval ctx = 0x1f0000#64 ||| (BitVec.ofNat 64 j0 <<< 8#64) ||| BitVec.ofNat 64 ctx.row)
    (h1 : e1.eval ctx = 0x1f0000#64 ||| (BitVec.ofNat 64 j1 <<< 8#64) ||| BitVec.ofNat 64 ctx.row) :
    let f : Nat → G64 × G64 := fun k =>
      if k < 4 then (.rho k, .rho k) else if k == 4 then (e0, e1)
      else if k == 20 then (.const 0x8000000000000000#64, .const 0x8000000000000000#64) else (.const 0#64, .const 0#64)
    (∀ k < 25, (f k).1.eval ctx = (keccakInitRowState pkBs ctx.row j0).getD k 0#64) ∧
    (∀ k < 25, (f k).2.eval ctx = (keccakInitRowState pkBs ctx.row j1).getD k 0#64) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have hEq : (if k < 4 then (G64.rho k, G64.rho k) else if k == 4 then (e0, e1)
        else if k == 20 then (.const 0x8000000000000000#64, .const 0x8000000000000000#64) else (.const 0#64, .const 0#64)).1 =
        (if k < 4 then G64.rho k else if k == 4 then e0 else if k == 20 then .const 0x8000000000000000#64 else .const 0#64) := by
      split <;> [rfl; (split <;> [rfl; (split <;> rfl)])]
    dsimp only []; rw [hEq]; exact kInitLane_eval hRho h0 k hk
  · have hEq : (if k < 4 then (G64.rho k, G64.rho k) else if k == 4 then (e0, e1)
        else if k == 20 then (.const 0x8000000000000000#64, .const 0x8000000000000000#64) else (.const 0#64, .const 0#64)).2 =
        (if k < 4 then G64.rho k else if k == 4 then e1 else if k == 20 then .const 0x8000000000000000#64 else .const 0#64) := by
      split <;> [rfl; (split <;> [rfl; (split <;> rfl)])]
    dsimp only []; rw [hEq]; exact kInitLane_eval hRho h1 k hk

private theorem k1InLanes_eval {ctx : GCtx} {pkBs : List (BitVec 8)} (hRow : ctx.row < 4) (hRho : ∀ k < 4, ctx.rhoW k = rowRhoW pkBs k) :
    (∀ k < 25, (k1InLanes k).1.eval ctx = (keccakInitRowState pkBs ctx.row 0).getD k 0#64) ∧
    (∀ k < 25, (k1InLanes k).2.eval ctx = (keccakInitRowState pkBs ctx.row 1).getD k 0#64) := by
  unfold k1InLanes
  exact kInitPair_eval hRho
    (by rcases ctx with ⟨_, _, r, _, _, _⟩; dsimp only [G64.eval] at hRow ⊢; interval_cases r <;> decide)
    (by rcases ctx with ⟨_, _, r, _, _, _⟩; dsimp only [G64.eval] at hRow ⊢; interval_cases r <;> decide)

private theorem k2InLanes_eval {ctx : GCtx} {pkBs : List (BitVec 8)} (hRow : ctx.row < 4) (hRho : ∀ k < 4, ctx.rhoW k = rowRhoW pkBs k) :
    (∀ k < 25, (k2InLanes k).1.eval ctx = (keccakInitRowState pkBs ctx.row 2).getD k 0#64) ∧
    (∀ k < 25, (k2InLanes k).2.eval ctx = (keccakInitRowState pkBs ctx.row 3).getD k 0#64) := by
  unfold k2InLanes
  exact kInitPair_eval hRho
    (by rcases ctx with ⟨_, _, r, _, _, _⟩; dsimp only [G64.eval] at hRow ⊢; interval_cases r <;> decide)
    (by rcases ctx with ⟨_, _, r, _, _, _⟩; dsimp only [G64.eval] at hRow ⊢; interval_cases r <;> decide)

private def gGe0 : Fin 4 → Bool := fun _ => false
private def gGeAll : Fin 4 → Bool := fun _ => true
private def gGeFromMask (m : Nat) : Fin 4 → Bool := fun j => ((m >>> j.val) &&& 1) == 1

private theorem ge_eq_allTrue_or_mask (ge : Fin 4 → Bool) : ge = gGeAll ∨ ∃ m < 15, ge = gGeFromMask m := by
  let m : Nat := (if ge 0 then 1 else 0) + (if ge 1 then 2 else 0) + (if ge 2 then 4 else 0) + (if ge 3 then 8 else 0)
  have hm : m < 16 := by dsimp only [m]; cases ge 0 <;> cases ge 1 <;> cases ge 2 <;> cases ge 3 <;> decide
  have hEq : ge = gGeFromMask m := funext fun j => by
    fin_cases j <;> (dsimp only [m, gGeFromMask]; cases h0 : ge 0 <;> cases h1 : ge 1 <;> cases h2 : ge 2 <;> cases h3 : ge 3 <;> simp [h0, h1, h2, h3])
  by_cases h15 : m = 15
  · exact Or.inl (by rw [hEq, h15]; funext j; fin_cases j <;> decide)
  · exact Or.inr ⟨m, by omega, hEq⟩

private def gRemap64 (stMap : Nat → Nat) : G64 → G64
  | .lane st k => .lane (stMap st) k | .clampedCnt j => .cnt j | e => e

private def g64Remappable (stOk : Nat → Bool) : G64 → Bool
  | .const _ | .ptr _ | .rcBase | .row | .rowPlus1 | .rho _ | .clampedCnt _ => true | .lane st _ => stOk st | _ => false

private def gRemapVal (stMap : Nat → Nat) : GVal → GVal
  | .i64 e => .i64 (gRemap64 stMap e) | .v128 lo hi? => .v128 (gRemap64 stMap lo) (hi?.map (gRemap64 stMap)) | v => v

private def gValRemappable (stOk : Nat → Bool) : GVal → Bool
  | .i64 e => g64Remappable stOk e
  | .v128 lo hi? => g64Remappable stOk lo && (match hi? with | none => true | some hi => g64Remappable stOk hi)
  | .any => true | _ => false

private theorem gRemap64_eval {ctx ctx' : GCtx} {stOk : Nat → Bool} {stMap : Nat → Nat}
    (hAb : ctx'.ab0 = ctx.ab0) (hRc : ctx'.rcBase = ctx.rcBase) (hRow : ctx'.row = ctx.row) (hRho : ctx'.rhoW = ctx.rhoW)
    (hSt : ∀ st, stOk st = true → ctx'.states (stMap st) = ctx.states st)
    (hCnt : ∀ j, ctx'.cnts j = if 256 ≤ ctx.cnts j then 256 else ctx.cnts j)
    {e : G64} (hOk : g64Remappable stOk e = true) : (gRemap64 stMap e).eval ctx' = e.eval ctx := by
  cases e <;> simp only [g64Remappable] at hOk <;> try cases hOk
  all_goals simp only [gRemap64, G64.eval, hAb, hRc, hRow, hRho, hCnt]
  · rename_i st _; rw [hSt st hOk]
  · rename_i j; by_cases h256 : 256 ≤ ctx.cnts j <;> simp [h256]

private theorem gRemapVal_matches {ctx ctx' : GCtx} {stOk : Nat → Bool} {stMap : Nat → Nat}
    (hAb : ctx'.ab0 = ctx.ab0) (hRc : ctx'.rcBase = ctx.rcBase) (hRow : ctx'.row = ctx.row) (hRho : ctx'.rhoW = ctx.rhoW)
    (hSt : ∀ st, stOk st = true → ctx'.states (stMap st) = ctx.states st)
    (hCnt : ∀ j, ctx'.cnts j = if 256 ≤ ctx.cnts j then 256 else ctx.cnts j)
    {sv : GVal} {v : Val} (hOk : gValRemappable stOk sv = true) (hM : sv.Matches ctx v) : (gRemapVal stMap sv).Matches ctx' v := by
  cases sv with
  | i64 e => rw [gM_i64 hM]; simp only [gRemapVal, GVal.Matches, gRemap64_eval hAb hRc hRow hRho hSt hCnt hOk]
  | v128 lo hi? =>
    simp only [gValRemappable, Bool.and_eq_true] at hOk; obtain ⟨w, rfl, hL0, hH0⟩ := gM_v128 hM
    cases hi? with
    | none => simp only [gRemapVal, Option.map_none, GVal.Matches, gRemap64_eval hAb hRc hRow hRho hSt hCnt hOk.1, hL0]
    | some hi => exact ⟨by rw [gRemap64_eval hAb hRc hRow hRho hSt hCnt hOk.1, hL0], by rw [gRemap64_eval hAb hRc hRow hRho hSt hCnt hOk.2, hH0 hi rfl]⟩
  | any => trivial
  | i32 _ | bool _ | cmpEqCnt _ _ | cmpNeCnt _ _ | cmpUgeCnt _ _ | geBit _ | notGeBit _ => cases hOk

private theorem gRemapVals_matches {ctx ctx' : GCtx} {stOk : Nat → Bool} {stMap : Nat → Nat}
    (hAb : ctx'.ab0 = ctx.ab0) (hRc : ctx'.rcBase = ctx.rcBase) (hRow : ctx'.row = ctx.row) (hRho : ctx'.rhoW = ctx.rhoW)
    (hSt : ∀ st, stOk st = true → ctx'.states (stMap st) = ctx.states st)
    (hCnt : ∀ j, ctx'.cnts j = if 256 ≤ ctx.cnts j then 256 else ctx.cnts j) :
    ∀ {sargs : List GVal} {args : List Val}, sargs.all (gValRemappable stOk) = true →
      List.Forall₂ (GVal.Matches ctx) sargs args → List.Forall₂ (GVal.Matches ctx') (sargs.map (gRemapVal stMap)) args
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hAll, .cons hm hRest => by
      simp only [List.all_cons, Bool.and_eq_true] at hAll
      exact .cons (gRemapVal_matches hAb hRc hRow hRho hSt hCnt hAll.1 hm) (gRemapVals_matches hAb hRc hRow hRho hSt hCnt hAll.2 hRest)

private def gMemSubRemap (stOk : Nat → Bool) (stMap : Nat → Nat) (sub sup : GMem) : Bool :=
  sub.all fun p => match gLookup8 sup p.1 with | none => false | some v => g64Remappable stOk v && (gRemap64 stMap v == p.2)

private theorem gMemMatches_of_subRemap {ctx ctx' : GCtx} {stOk : Nat → Bool} {stMap : Nat → Nat}
    (hAb : ctx'.ab0 = ctx.ab0) (hRc : ctx'.rcBase = ctx.rcBase) (hRow : ctx'.row = ctx.row) (hRho : ctx'.rhoW = ctx.rhoW)
    (hSt : ∀ st, stOk st = true → ctx'.states (stMap st) = ctx.states st)
    (hCnt : ∀ j, ctx'.cnts j = if 256 ≤ ctx.cnts j then 256 else ctx.cnts j)
    {sub sup : GMem} {stack : List (BitVec 8)} (hSub : gMemSubRemap stOk stMap sub sup = true) (hSup : GMemMatches ctx sup stack) :
    GMemMatches ctx' sub stack := by
  refine ⟨hSup.1, fun p hp => ?_⟩
  have hP := List.all_eq_true.mp hSub p hp
  cases hLk : gLookup8 sup p.1 with
  | none => rw [hLk] at hP; cases hP
  | some v =>
    rw [hLk] at hP; simp only [Bool.and_eq_true, beq_iff_eq] at hP
    obtain ⟨hMod, hBnd, hSl⟩ := hSup.2 (p.1, v) (gLookup8_mem hLk)
    exact ⟨hMod, hBnd, by rw [← hP.2, gRemap64_eval hAb hRc hRow hRho hSt hCnt hP.1]; exact hSl⟩

private def gMemAfterRej (gm : GMem) : GMem :=
  [(24768, .cnt 0), (24776, .cnt 1), (24784, .cnt 2), (24792, .cnt 3)] ++ gm.filter fun p => Nat.blt p.1 2608

private def g64NoCnt : G64 → Bool
  | .cnt _ | .clampedCnt _ | .subCnt _ _ | .subClampedCnt255 _ => false
  | .ins8_0 d x | .orr d x => g64NoCnt d && g64NoCnt x
  | .bsl d n m | .bit d n m => g64NoCnt d && g64NoCnt n && g64NoCnt m
  | .fneg a => g64NoCnt a | _ => true

private theorem g64NoCnt_eval {ctx : GCtx} {cnts' : Nat → Nat} :
    ∀ {e : G64}, g64NoCnt e = true → e.eval { ctx with cnts := cnts' } = e.eval ctx
  | .const _, _ | .ptr _, _ | .rcBase, _ | .row, _ | .rowPlus1, _ | .rho _, _ | .lane _ _, _ => rfl
  | .ins8_0 _ _, h | .orr _ _, h => by simp only [g64NoCnt, Bool.and_eq_true] at h; simp [G64.eval, g64NoCnt_eval h.1, g64NoCnt_eval h.2]
  | .bsl _ _ _, h | .bit _ _ _, h => by simp only [g64NoCnt, Bool.and_eq_true] at h; simp [G64.eval, g64NoCnt_eval h.1.1, g64NoCnt_eval h.1.2, g64NoCnt_eval h.2]
  | .fneg _, h => by simp only [g64NoCnt] at h; simp [G64.eval, g64NoCnt_eval h]
  | .cnt _, h | .clampedCnt _, h | .subCnt _ _, h | .subClampedCnt255 _, h => by cases h

private def gValNoCnt : GVal → Bool
  | .i64 e => g64NoCnt e | .v128 lo hi? => g64NoCnt lo && (match hi? with | none => true | some hi => g64NoCnt hi)
  | .any | .i32 _ | .bool _ => true | _ => false

private theorem gValNoCnt_matches {ctx : GCtx} {cnts' : Nat → Nat} {sv : GVal} {v : Val}
    (hNo : gValNoCnt sv = true) (hM : sv.Matches ctx v) : sv.Matches { ctx with cnts := cnts' } v := by
  cases sv with
  | i64 _ => rw [gM_i64 hM]; simp [GVal.Matches, g64NoCnt_eval hNo]
  | v128 _ hi? =>
    simp only [gValNoCnt, Bool.and_eq_true] at hNo; obtain ⟨_, rfl, hL0, hH0⟩ := gM_v128 hM
    cases hi? with
    | none => simp [GVal.Matches, g64NoCnt_eval hNo.1, hL0]
    | some hi => exact ⟨by rw [g64NoCnt_eval hNo.1, hL0], by rw [g64NoCnt_eval hNo.2, hH0 hi rfl]⟩
  | any => trivial
  | i32 _ | bool _ => cases v with | int w _ => cases w <;> exact hM | _ => exact hM
  | cmpEqCnt _ _ | cmpNeCnt _ _ | cmpUgeCnt _ _ | geBit _ | notGeBit _ => cases hNo

private theorem gValsNoCnt_matches {ctx : GCtx} {cnts' : Nat → Nat} :
    ∀ {sargs : List GVal} {args : List Val}, sargs.all gValNoCnt = true →
      List.Forall₂ (GVal.Matches ctx) sargs args → List.Forall₂ (GVal.Matches { ctx with cnts := cnts' }) sargs args
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hA, .cons hm hr => by
      simp only [List.all_cons, Bool.and_eq_true] at hA; exact .cons (gValNoCnt_matches hA.1 hm) (gValsNoCnt_matches hA.2 hr)

private def gSimChainNoGe (fn : V4Fn) (targetBid : BlockId) :
    Nat → BlockId → List GVal → GMem → Option (List GVal × GMem)
  | 0, _, _, _ => none
  | fuel + 1, bid, sargs, gm =>
    if bid == targetBid then some (sargs, gm)
    else match fn.blocks[bid]? with
    | none => none
    | some blk =>
        match gSimOps blk.ops sargs.reverse gm with
        | none => none
        | some (env', gm') => match blk.term with
          | .br tgt argIdxs => gSimChainNoGe fn targetBid fuel tgt (argIdxs.map (gEnvGet env')) gm'
          | .condBr cIdx tBid tArgs fBid fArgs => match gEnvGet env' cIdx with
            | .bool true => gSimChainNoGe fn targetBid fuel tBid (tArgs.map (gEnvGet env')) gm'
            | .bool false => gSimChainNoGe fn targetBid fuel fBid (fArgs.map (gEnvGet env')) gm'
            | _ => none
          | _ => none

private theorem gSimChainNoGe_eq (fn : V4Fn) (targetBid : BlockId) (ge : Fin 4 → Bool) :
    ∀ {fuel : Nat} {bid : BlockId} {sargs : List GVal} {gm : GMem} {res : List GVal × GMem},
      gSimChainNoGe fn targetBid fuel bid sargs gm = some res → gSimChain fn ge targetBid fuel bid sargs gm = some res
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, bid, sargs, gm, res, h => by
      simp only [gSimChainNoGe, gSimChain] at h ⊢; split at h
      · rename_i hEq; simp [hEq] at h ⊢; exact h
      · rename_i hNe; simp only [hNe, Bool.false_eq_true, ↓reduceIte]
        cases hBlk : fn.blocks[bid]? with
        | none => rw [hBlk] at h; cases h
        | some blk =>
          rw [hBlk] at h; dsimp only at h ⊢
          cases hOps : gSimOps blk.ops sargs.reverse gm with
          | none => rw [hOps] at h; cases h
          | some p =>
            rcases p with ⟨env', gm'⟩; rw [hOps] at h; dsimp only at h ⊢
            cases hTerm : blk.term with
            | br _ _ => rw [hTerm] at h; exact gSimChainNoGe_eq fn targetBid ge h
            | condBr cIdx _ _ _ _ =>
              rw [hTerm] at h; dsimp only at h ⊢
              cases hC : gEnvGet env' cIdx with
              | bool b => rw [hC] at h; cases b <;> exact gSimChainNoGe_eq fn targetBid ge h
              | _ => rw [hC] at h; cases h
            | _ => rw [hTerm] at h; cases h

private def gSimChainNoGeT (blkTree : IdxTree V4Block) (targetBid : BlockId) :
    Nat → BlockId → List GVal → GTrie → Option (List GVal × GTrie)
  | 0, _, _, _ => none
  | fuel + 1, bid, sargs, gt =>
    match Nat.beq bid targetBid with
    | true => some (sargs, gt)
    | false => match blkTree.get? bid with
      | none => none
      | some blk =>
          match gSimOpsT blk.ops (ChunkEnv.ofArgs sargs) gt with
          | none => none
          | some (fe', gt') => match blk.term with
            | .br tgt argIdxs => gSimChainNoGeT blkTree targetBid fuel tgt (argIdxs.map fun i => fe'.getD i .any) gt'
            | .condBr cIdx tBid tArgs fBid fArgs => match fe'.getD cIdx .any with
              | .bool true => gSimChainNoGeT blkTree targetBid fuel tBid (tArgs.map fun i => fe'.getD i .any) gt'
              | .bool false => gSimChainNoGeT blkTree targetBid fuel fBid (fArgs.map fun i => fe'.getD i .any) gt'
              | _ => none
            | _ => none

private theorem gSimChainNoGeT_sound (fn : V4Fn) (targetBid : BlockId) :
    ∀ (fuel : Nat) (bid : BlockId) (sargs : List GVal) {gt : GTrie} {gm : GMem},
      GTrieEquiv gt gm →
      GTrieOptRel (gSimChainNoGeT (idxTreeOfList fn.blocks) targetBid fuel bid sargs gt) (gSimChainNoGe fn targetBid fuel bid sargs gm)
  | 0, _, _, _, _, _ => .none
  | fuel + 1, bid, sargs, gt, gm, hM => by
    simp only [gSimChainNoGeT, gSimChainNoGe, get?_idxTreeOfList]
    by_cases hEq : bid = targetBid
    · subst hEq; simp only [Nat.beq_refl, beq_self_eq_true, ↓reduceIte]; exact .some hM
    · have hB : Nat.beq bid targetBid = false := Bool.eq_false_iff.mpr (by simp [Nat.beq_eq, hEq])
      have hBeq : (bid == targetBid) = false := beq_eq_false_iff_ne.mpr hEq
      simp only [hB, hBeq, Bool.false_eq_true, ↓reduceIte]
      cases fn.blocks[bid]? with
      | none => exact .none
      | some blk =>
        dsimp only []
        have hOps := gSimOpsT_sound blk.ops (ChunkEnv.equiv_ofArgs sargs) hM
        cases hT : gSimOpsT blk.ops (ChunkEnv.ofArgs sargs) gt with
        | none =>
          cases hL : gSimOps blk.ops sargs.reverse gm with
          | none => exact .none
          | some _ => rw [hT, hL] at hOps; exact False.elim hOps
        | some pT =>
          cases hL : gSimOps blk.ops sargs.reverse gm with
          | none => rw [hT, hL] at hOps; exact False.elim hOps
          | some pL =>
            rw [hT, hL] at hOps; rcases pT with ⟨feT, gt'⟩; rcases pL with ⟨envL, gm'⟩
            obtain ⟨hEqE, hEqM⟩ := hOps
            have hGet : ∀ i, feT.getD i .any = gEnvGet envL i := fun i => ChunkEnv.equiv_getD hEqE i .any
            have hMap : ∀ xs : List VarId, xs.map (fun i => feT.getD i .any) = xs.map (gEnvGet envL) :=
              fun xs => List.map_congr_left fun i _ => hGet i
            cases blk.term with
            | br tgt argIdxs => simp only [hMap]; exact gSimChainNoGeT_sound fn targetBid fuel tgt _ hEqM
            | condBr cIdx tBid tArgs fBid fArgs =>
              simp only [hGet]
              cases gEnvGet envL cIdx with
              | bool b => cases b <;> exact gSimChainNoGeT_sound fn targetBid fuel _ _ hEqM
              | _ => exact .none
            | _ => exact .none

private theorem gMemMatches_afterRej_sub {ctx : GCtx} {cnts' : Nat → Nat} {sub gm : GMem} {stack stack' : List (BitVec 8)}
    (hSub : gMemSub sub (gMemAfterRej gm) = true) (hNoCnt : (sub.filter fun p => Nat.blt p.1 2608).all (fun p => g64NoCnt p.2) = true)
    (hMem : GMemMatches ctx gm stack) (hLen' : stack'.length = 32992) (hTakeLo : stack'.take 2608 = stack.take 2608)
    (hCnts' : ∀ j : Fin 4, (stack'.drop (24768 + 8 * j.val)).take 8 = leBytes64 (BitVec.ofNat 64 (cnts' j.val))) :
    GMemMatches { ctx with cnts := cnts' } sub stack' := by
  refine ⟨hLen', fun ⟨off, e⟩ hp => ?_⟩
  have hIn := gLookup8_mem (beq_iff_eq.mp (List.all_eq_true.mp hSub (off, e) hp))
  simp only [gMemAfterRej, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_filter, Prod.mk.injEq] at hIn
  rcases hIn with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hpM, hpLt⟩
  · exact ⟨by decide, by decide, by simpa [G64.eval] using hCnts' 0⟩
  · exact ⟨by decide, by decide, by simpa [G64.eval] using hCnts' 1⟩
  · exact ⟨by decide, by decide, by simpa [G64.eval] using hCnts' 2⟩
  · exact ⟨by decide, by decide, by simpa [G64.eval] using hCnts' 3⟩
  · have hLt : off < 2608 := kDivLt_of_blt hpLt; obtain ⟨hMod, hBnd, hSl⟩ := hMem.2 (off, e) hpM
    have hEqSl : (stack'.drop off).take 8 = (stack.drop off).take 8 := by
      have h1 : ((stack'.take 2608).drop off).take 8 = ((stack.take 2608).drop off).take 8 := by rw [hTakeLo]
      simpa [List.drop_take, List.take_take, Nat.min_eq_left (show 8 ≤ 2608 - off by omega)] using h1
    exact ⟨hMod, hBnd, by rw [hEqSl, g64NoCnt_eval (ctx := ctx) (cnts' := cnts') (List.all_eq_true.mp hNoCnt (off, e) (List.mem_filter.mpr ⟨hp, hpLt⟩))]; exact hSl⟩

-- Literal symbolic states (zero nested kernel recomputation!)
private def gB51Sargs : List GVal :=
  [.i64 .rowPlus1, .i64 (.const 0x0#64), .i64 (.ptr 28907), .i64 (.ptr 2608), .i64 .row, .i64 .rcBase,
   .i64 (.ptr 26816), .i64 (.ptr 26827), .i64 (.ptr 27080), .i64 (.ptr 33056), .v128 (.lane 6 22) (some (.lane 7 22)),
   .i64 (.ptr 24768), .v128 (.lane 6 0) (some (.lane 7 0)), .v128 (.lane 10 12) (some (.lane 11 12)),
   .i64 (.const 0x100#64), .i64 (.const 0x220#64), .v128 (.lane 6 20) (some (.lane 7 20)), .v128 (.lane 6 1) (some (.lane 7 1)),
   .v128 (.lane 6 2) (some (.lane 7 2)), .v128 (.lane 6 16) (some (.lane 7 16)), .v128 (.lane 10 13) (some (.lane 11 13)),
   .v128 (.lane 10 19) (some (.lane 11 19)), .v128 (.lane 6 12) (some (.lane 7 12)), .v128 (.lane 6 18) (some (.lane 7 18)),
   .v128 (.lane 10 6) (some (.lane 11 6)), .v128 (.lane 6 17) (some (.lane 7 17)), .v128 (.lane 10 20) (some (.lane 11 20))]

private def gB89Sargs : List GVal := gB51Sargs.take 1 ++ gB51Sargs.drop 3

private def gB89Gm : GMem :=
  gInitRowGm ++
  [(1184, .lane 10 0), (1192, .lane 11 0), (1200, .lane 6 10), (1208, .lane 7 10), (1216, .lane 6 11), (1224, .lane 7 11),
   (1232, .lane 6 8), (1240, .lane 7 8), (1248, .lane 10 21), (1256, .lane 11 21), (1264, .lane 6 21), (1272, .lane 7 21),
   (1744, .lane 10 22), (1752, .lane 11 22), (1760, .lane 6 5), (1768, .lane 7 5), (1776, .lane 10 17), (1784, .lane 11 17),
   (1808, .lane 10 18), (1816, .lane 11 18), (1840, .lane 6 6), (1848, .lane 7 6), (1888, .lane 6 14), (1896, .lane 7 14),
   (1936, .lane 10 15), (1944, .lane 11 15), (1952, .lane 10 16), (1960, .lane 11 16), (1968, .lane 10 7), (1976, .lane 11 7),
   (1984, .lane 10 8), (1992, .lane 11 8), (2032, .lane 10 11), (2040, .lane 11 11), (2064, .lane 10 23), (2072, .lane 11 23),
   (2080, .lane 6 23), (2088, .lane 7 23), (2112, .lane 10 2), (2120, .lane 11 2), (2128, .lane 6 15), (2136, .lane 7 15),
   (2160, .lane 10 10), (2168, .lane 11 10), (2176, .lane 10 1), (2184, .lane 11 1), (2192, .lane 6 19), (2200, .lane 7 19),
   (2208, .lane 6 7), (2216, .lane 7 7), (2224, .lane 6 13), (2232, .lane 7 13), (2256, .lane 10 3), (2264, .lane 11 3),
   (2272, .lane 10 5), (2280, .lane 11 5), (2336, .lane 10 14), (2344, .lane 11 14), (2352, .lane 6 9), (2360, .lane 7 9),
   (2368, .lane 10 24), (2376, .lane 11 24), (2384, .lane 6 3), (2392, .lane 7 3), (2400, .lane 6 24), (2408, .lane 7 24),
   (2416, .lane 10 9), (2424, .lane 11 9), (2432, .lane 10 4), (2440, .lane 11 4), (2464, .lane 6 4), (2472, .lane 7 4),
   (24768, .cnt 0), (24776, .cnt 1), (24784, .cnt 2), (24792, .cnt 3)]

private def gB96Sargs : List GVal :=
  [.i64 .rowPlus1, .i64 (.ptr 2608), .i64 .row, .i64 .rcBase, .i64 (.ptr 26816), .i64 (.ptr 26827), .i64 (.ptr 27080),
   .i64 (.ptr 33056), .v128 (.lane 0 22) (some (.lane 1 22)), .i64 (.ptr 24768), .v128 (.lane 0 0) (some (.lane 1 0)),
   .v128 (.lane 2 12) (some (.lane 3 12)), .v128 (.lane 0 23) (some (.lane 1 23)), .i64 (.const 0x100#64), .i64 (.const 0x220#64),
   .v128 (.lane 0 20) (some (.lane 1 20)), .v128 (.lane 0 9) (some (.lane 1 9)), .v128 (.lane 0 1) (some (.lane 1 1)),
   .v128 (.lane 0 8) (some (.lane 1 8)), .v128 (.lane 2 14) (some (.lane 3 14)), .v128 (.lane 0 24) (some (.lane 1 24)),
   .v128 (.lane 0 13) (some (.lane 1 13)), .v128 (.lane 0 2) (some (.lane 1 2)), .v128 (.lane 0 16) (some (.lane 1 16)),
   .v128 (.lane 2 13) (some (.lane 3 13)), .v128 (.lane 2 19) (some (.lane 3 19)), .v128 (.lane 0 7) (some (.lane 1 7)),
   .v128 (.lane 2 22) (some (.lane 3 22)), .v128 (.lane 0 11) (some (.lane 1 11)), .v128 (.lane 0 12) (some (.lane 1 12)),
   .v128 (.lane 0 18) (some (.lane 1 18)), .v128 (.lane 0 21) (some (.lane 1 21)), .v128 (.lane 2 6) (some (.lane 3 6)),
   .v128 (.lane 2 21) (some (.lane 3 21)), .v128 (.lane 0 10) (some (.lane 1 10)), .v128 (.lane 0 17) (some (.lane 1 17)),
   .v128 (.lane 2 20) (some (.lane 3 20)), .v128 (.lane 0 4) (some (.lane 1 4))]

private def gB96Gm : GMem :=
  gInitRowGm ++
  [(1184, .lane 2 0), (1192, .lane 3 0), (1760, .lane 0 5), (1768, .lane 1 5), (1776, .lane 2 17), (1784, .lane 3 17),
   (1808, .lane 2 18), (1816, .lane 3 18), (1840, .lane 0 6), (1848, .lane 1 6), (1888, .lane 0 14), (1896, .lane 1 14),
   (1936, .lane 2 15), (1944, .lane 3 15), (1952, .lane 2 16), (1960, .lane 3 16), (1968, .lane 2 7), (1976, .lane 3 7),
   (1984, .lane 2 8), (1992, .lane 3 8), (2032, .lane 2 11), (2040, .lane 3 11), (2064, .lane 2 23), (2072, .lane 3 23),
   (2112, .lane 2 2), (2120, .lane 3 2), (2128, .lane 0 15), (2136, .lane 1 15), (2160, .lane 2 10), (2168, .lane 3 10),
   (2176, .lane 2 1), (2184, .lane 3 1), (2192, .lane 0 19), (2200, .lane 1 19), (2256, .lane 2 3), (2264, .lane 3 3),
   (2272, .lane 2 5), (2280, .lane 3 5), (2368, .lane 2 24), (2376, .lane 3 24), (2384, .lane 0 3), (2392, .lane 1 3),
   (2416, .lane 2 9), (2424, .lane 3 9), (2432, .lane 2 4), (2440, .lane 3 4),
   (24768, .cnt 0), (24776, .cnt 1), (24784, .cnt 2), (24792, .cnt 3)]

private def gB110Sargs : List GVal :=
  [.i64 .rowPlus1, .i64 (.ptr 26827), .i64 (.const 0x0#64), .i64 (.ptr 2608), .i64 .row, .i64 .rcBase,
   .i64 (.ptr 26816), .i64 (.ptr 26827), .i64 (.ptr 27080), .i64 (.ptr 33056), .i64 (.ptr 24768),
   .v128 (.lane 6 15) (some (.lane 7 15)), .v128 (.lane 6 12) (some (.lane 7 12)), .i64 (.const 0x100#64), .i64 (.const 0x220#64),
   .v128 (.lane 6 14) (some (.lane 7 14)), .v128 (.lane 6 18) (some (.lane 7 18)), .v128 (.lane 6 19) (some (.lane 7 19)),
   .v128 (.lane 6 13) (some (.lane 7 13)), .v128 (.lane 6 0) (some (.lane 7 0)), .v128 (.lane 6 21) (some (.lane 7 21)),
   .v128 (.lane 6 16) (some (.lane 7 16)), .v128 (.lane 6 11) (some (.lane 7 11)), .v128 (.lane 6 6) (some (.lane 7 6)),
   .v128 (.lane 6 24) (some (.lane 7 24)), .v128 (.lane 6 8) (some (.lane 7 8)), .v128 (.lane 6 23) (some (.lane 7 23)),
   .v128 (.lane 6 20) (some (.lane 7 20))]

private def gB148Sargs : List GVal := gB110Sargs.take 1 ++ gB110Sargs.drop 3

private def gB148Gm : GMem :=
  gInitRowGm ++
  [(1136, .lane 4 20), (1144, .lane 5 20), (1152, .lane 4 0), (1160, .lane 5 0), (1168, .lane 4 16), (1176, .lane 5 16),
   (1200, .lane 4 10), (1208, .lane 5 10), (1216, .lane 4 11), (1224, .lane 5 11), (1232, .lane 4 8), (1240, .lane 5 8),
   (1264, .lane 4 21), (1272, .lane 5 21), (1744, .lane 6 22), (1752, .lane 7 22), (1760, .lane 4 5), (1768, .lane 5 5),
   (1776, .lane 6 17), (1784, .lane 7 17), (1824, .lane 4 17), (1832, .lane 5 17), (1840, .lane 4 6), (1848, .lane 5 6),
   (1856, .lane 4 12), (1864, .lane 5 12), (1872, .lane 4 18), (1880, .lane 5 18), (1888, .lane 4 14), (1896, .lane 5 14),
   (1968, .lane 6 7), (1976, .lane 7 7), (2080, .lane 4 23), (2088, .lane 5 23), (2112, .lane 6 2), (2120, .lane 7 2),
   (2128, .lane 4 15), (2136, .lane 5 15), (2144, .lane 4 1), (2152, .lane 5 1), (2160, .lane 6 10), (2168, .lane 7 10),
   (2176, .lane 6 1), (2184, .lane 7 1), (2192, .lane 4 19), (2200, .lane 5 19), (2208, .lane 4 7), (2216, .lane 5 7),
   (2224, .lane 4 13), (2232, .lane 5 13), (2240, .lane 4 22), (2248, .lane 5 22), (2256, .lane 6 3), (2264, .lane 7 3),
   (2272, .lane 6 5), (2280, .lane 7 5), (2352, .lane 4 9), (2360, .lane 5 9), (2384, .lane 4 3), (2392, .lane 5 3),
   (2400, .lane 4 24), (2408, .lane 5 24), (2416, .lane 6 9), (2424, .lane 7 9), (2432, .lane 6 4), (2440, .lane 7 4),
   (2448, .lane 4 2), (2456, .lane 5 2), (2464, .lane 4 4), (2472, .lane 5 4),
   (24768, .cnt 0), (24776, .cnt 1), (24784, .cnt 2), (24792, .cnt 3)]

private def gInitStMap : Nat → Nat | 6 => 0 | 7 => 1 | 10 => 2 | 11 => 3 | st => st
private def gRefillStMap : Nat → Nat | 4 => 0 | 5 => 1 | 6 => 2 | 7 => 3 | st => st
private def gInitStOk (st : Nat) : Bool := st == 6 || st == 7 || st == 10 || st == 11
private def gRefillStOk (st : Nat) : Bool := st == 4 || st == 5 || st == 6 || st == 7

private def gCheckInitBuf (gm : GMem) : Bool :=
  let stOf : Nat → Nat → Nat := fun
    | 0, 0 => 0 | 0, 1 => 4 | 0, 2 => 6 | 1, 0 => 1 | 1, 1 => 5 | 1, 2 => 7
    | 2, 0 => 2 | 2, 1 => 8 | 2, 2 => 10 | _, 0 => 3 | _, 1 => 9 | _, _ => 11
  (List.range 4).all fun j =>
    (gLookup8 gm (24768 + 8 * j) == some (.const 0#64)) &&
    (List.range 3).all fun blk => (List.range 21).all fun k =>
      gLookup8 gm (28896 + 504 * j + 168 * blk + 8 * k) == some (.lane (stOf j blk) k)

private def gCheckRefillBuf (gm : GMem) : Bool :=
  (List.range 4).all fun j =>
    (gLookup8 gm (24768 + 8 * j) == some (.cnt j)) &&
    (List.range 21).all fun k => gLookup8 gm (26816 + 168 * j + 8 * k) == some (.lane (4 + j) k)

private def gMemSubAfterRejT (sub : GMem) (gt : GTrie) : Bool :=
  sub.all fun p =>
    match Nat.blt p.1 2608 with
    | true => optG64Beq (gLookup8T gt p.1) (some p.2)
    | false =>
      match Nat.beq p.1 24768 with
      | true => g64Beq (.cnt 0) p.2
      | false => match Nat.beq p.1 24776 with
        | true => g64Beq (.cnt 1) p.2
        | false => match Nat.beq p.1 24784 with
          | true => g64Beq (.cnt 2) p.2
          | false => Nat.beq p.1 24792 && g64Beq (.cnt 3) p.2

private theorem gMemSubAfterRejT_eq {sub sup : GMem} {gt : GTrie}
    (hAl : ∀ p ∈ sub, p.1 % 8 = 0) (hM : GTrieEquiv gt sup) :
    gMemSubAfterRejT sub gt = gMemSub sub (gMemAfterRej sup) := by
  induction sub with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨o, v⟩
    dsimp only [gMemSubAfterRejT, gMemSub]
    rw [List.all_cons, List.all_cons]
    have hTail := ih (fun q hq => hAl q (List.mem_cons_of_mem _ hq))
    dsimp only [gMemSubAfterRejT, gMemSub] at hTail
    rw [hTail]; congr 1
    have hpMod : o % 8 = 0 := hAl (o, v) List.mem_cons_self
    dsimp only [gMemAfterRej, List.cons_append, List.nil_append, gLookup8]
    cases hLt : Nat.blt o 2608 with
    | true =>
      have hpLt : o < 2608 := Nat.blt_eq.mp hLt
      have h0 : (24768 == o) = false := beq_eq_false_iff_ne.mpr (by omega)
      have h1 : (24776 == o) = false := beq_eq_false_iff_ne.mpr (by omega)
      have h2 : (24784 == o) = false := beq_eq_false_iff_ne.mpr (by omega)
      have h3 : (24792 == o) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte,
        gLookup8_filter (pred := fun k => Nat.blt k 2608), hLt, optG64Beq_eq_beq, gLookup8T_eq hM hpMod]
    | false =>
      rw [gLookup8_filter (pred := fun k => Nat.blt k 2608), hLt]
      by_cases h0 : o = 24768
      · subst h0; simp [g64Beq_eq_beq]
      · have hb0 : Nat.beq o 24768 = false := Bool.eq_false_iff.mpr (by simp [Nat.beq_eq, h0])
        have hc0 : (24768 == o) = false := beq_eq_false_iff_ne.mpr (Ne.symm h0)
        by_cases h1 : o = 24776
        · subst h1; simp [g64Beq_eq_beq]
        · have hb1 : Nat.beq o 24776 = false := Bool.eq_false_iff.mpr (by simp [Nat.beq_eq, h1])
          have hc1 : (24776 == o) = false := beq_eq_false_iff_ne.mpr (Ne.symm h1)
          by_cases h2 : o = 24784
          · subst h2; simp [g64Beq_eq_beq]
          · have hb2 : Nat.beq o 24784 = false := Bool.eq_false_iff.mpr (by simp [Nat.beq_eq, h2])
            have hc2 : (24784 == o) = false := beq_eq_false_iff_ne.mpr (Ne.symm h2)
            by_cases h3 : o = 24792
            · subst h3; simp [g64Beq_eq_beq]
            · have hb3 : Nat.beq o 24792 = false := Bool.eq_false_iff.mpr (by simp [Nat.beq_eq, h3])
              have hc3 : (24792 == o) = false := beq_eq_false_iff_ne.mpr (Ne.symm h3)
              simp [hb0, hb1, hb2, hb3, hc0, hc1, hc2, hc3]

private def gMemSubT (sub : GMem) (gt : GTrie) : Bool :=
  sub.all fun p => optG64Beq (gLookup8T gt p.1) (some p.2)

private theorem gMemSubT_eq {sub sup : GMem} {gt : GTrie} (hAl : ∀ p ∈ sub, p.1 % 8 = 0) (hM : GTrieEquiv gt sup) :
    gMemSubT sub gt = gMemSub sub sup := by
  induction sub with
  | nil => rfl
  | cons p rest ih =>
    dsimp only [gMemSubT, gMemSub]
    rw [List.all_cons, List.all_cons, optG64Beq_eq_beq, gLookup8T_eq hM (hAl p (List.mem_cons_self ..))]
    exact congrArg _ (ih (fun q hq => hAl q (List.mem_cons_of_mem _ hq)))

private def gMemSubRemapT (stOk : Nat → Bool) (stMap : Nat → Nat) (sub : GMem) (gt : GTrie) : Bool :=
  sub.all fun p => match gLookup8T gt p.1 with | none => false | some v => g64Remappable stOk v && g64Beq (gRemap64 stMap v) p.2

private theorem gMemSubRemapT_eq (stOk : Nat → Bool) (stMap : Nat → Nat) {sub sup : GMem} {gt : GTrie}
    (hAl : ∀ p ∈ sub, p.1 % 8 = 0) (hM : GTrieEquiv gt sup) :
    gMemSubRemapT stOk stMap sub gt = gMemSubRemap stOk stMap sub sup := by
  induction sub with
  | nil => rfl
  | cons p rest ih =>
    dsimp only [gMemSubRemapT, gMemSubRemap]
    rw [List.all_cons, List.all_cons, gLookup8T_eq hM (hAl p (List.mem_cons_self ..))]
    have hTail := ih (fun q hq => hAl q (List.mem_cons_of_mem _ hq))
    dsimp only [gMemSubRemapT, gMemSubRemap] at hTail
    rw [hTail]; cases gLookup8 sup p.1 <;> simp [g64Beq_eq_beq]

private def gCheckInitBufT (gt : GTrie) : Bool :=
  let stOf : Nat → Nat → Nat := fun
    | 0, 0 => 0 | 0, 1 => 4 | 0, 2 => 6 | 1, 0 => 1 | 1, 1 => 5 | 1, 2 => 7
    | 2, 0 => 2 | 2, 1 => 8 | 2, 2 => 10 | _, 0 => 3 | _, 1 => 9 | _, _ => 11
  (List.range 4).all fun j =>
    optG64Beq (gLookup8T gt (Nat.add 24768 (Nat.mul 8 j))) (some (.const 0#64)) &&
    (List.range 3).all fun blk => (List.range 21).all fun k =>
      optG64Beq (gLookup8T gt (Nat.add (Nat.add (Nat.add 28896 (Nat.mul 504 j)) (Nat.mul 168 blk)) (Nat.mul 8 k)))
        (some (.lane (stOf j blk) k))

private theorem gCheckInitBufT_eq {gt : GTrie} {gm : GMem} (hM : GTrieEquiv gt gm) :
    gCheckInitBufT gt = gCheckInitBuf gm := by
  dsimp only [gCheckInitBufT, gCheckInitBuf]
  congr 1; funext j
  have h1 : (Nat.add 24768 (Nat.mul 8 j)) % 8 = 0 := by change (24768 + 8 * j) % 8 = 0; omega
  rw [optG64Beq_eq_beq, gLookup8T_eq hM h1]
  congr 2; funext blk; congr 1; funext k
  have h2 : (Nat.add (Nat.add (Nat.add 28896 (Nat.mul 504 j)) (Nat.mul 168 blk)) (Nat.mul 8 k)) % 8 = 0 := by
    change (28896 + 504 * j + 168 * blk + 8 * k) % 8 = 0; omega
  rw [optG64Beq_eq_beq, gLookup8T_eq hM h2]; rfl

private def gCheckRefillBufT (gt : GTrie) : Bool :=
  (List.range 4).all fun j =>
    optG64Beq (gLookup8T gt (Nat.add 24768 (Nat.mul 8 j))) (some (.cnt j)) &&
    (List.range 21).all fun k =>
      optG64Beq (gLookup8T gt (Nat.add (Nat.add 26816 (Nat.mul 168 j)) (Nat.mul 8 k))) (some (.lane (Nat.add 4 j) k))

private theorem gCheckRefillBufT_eq {gt : GTrie} {gm : GMem} (hM : GTrieEquiv gt gm) :
    gCheckRefillBufT gt = gCheckRefillBuf gm := by
  dsimp only [gCheckRefillBufT, gCheckRefillBuf]
  congr 1; funext j
  have h1 : (Nat.add 24768 (Nat.mul 8 j)) % 8 = 0 := by change (24768 + 8 * j) % 8 = 0; omega
  rw [optG64Beq_eq_beq, gLookup8T_eq hM h1]
  congr 2; funext k
  have h2 : (Nat.add (Nat.add 26816 (Nat.mul 168 j)) (Nat.mul 8 k)) % 8 = 0 := by
    change (26816 + 168 * j + 8 * k) % 8 = 0; omega
  rw [optG64Beq_eq_beq, gLookup8T_eq hM h2]; rfl

private def gMemAlign (gm : GMem) : Bool := gm.all fun p => Nat.beq (Nat.mod p.1 8) 0

private theorem gMemAlign_sound {gm : GMem} (h : gMemAlign gm = true) : ∀ p ∈ gm, p.1 % 8 = 0 := by
  intro p hp; exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h p hp)

private theorem gInitRowGm_align : ∀ p ∈ gInitRowGm, p.1 % 8 = 0 := gMemAlign_sound (by decide)
private theorem gB89Gm_align : ∀ p ∈ gB89Gm, p.1 % 8 = 0 := gMemAlign_sound (by decide)
private theorem gB96Gm_align : ∀ p ∈ gB96Gm, p.1 % 8 = 0 := gMemAlign_sound (by decide)
private theorem gB148Gm_align : ∀ p ∈ gB148Gm, p.1 % 8 = 0 := gMemAlign_sound (by decide)

private inductive GPipeStep where
  | chain (targetBid fuel : Nat) (noGe : Bool := false)
  | kloop (bid exitBid : BlockId) (kIdx st0 st1 : Nat)

private def gKCfg : Nat → KeccakLoopCfg
  | 0 => kdivK1Ext | 1 => kdivK2Ext | 2 => kdivK3Ext | 3 => kdivK4Ext
  | 4 => kdivK5Ext | 5 => kdivK6Ext | 6 => kdivK7Ext | _ => kdivK8Ext

private def gKInLanes : Nat → Nat → G64 × G64
  | 0 => k1InLanes | 1 => k2InLanes | 2 => kPairInLanes 0 1 | 3 => kPairInLanes 4 5
  | 4 => kPairInLanes 2 3 | 5 => kPairInLanes 8 9 | 6 => kPairInLanes 0 1 | _ => kPairInLanes 2 3

private def gRunPipe (ge : Fin 4 → Bool) : List GPipeStep → BlockId → List GVal → GMem → Option (BlockId × List GVal × GMem)
  | [], bid, sa, gm => some (bid, sa, gm)
  | .chain targetBid fuel noGe :: rest, bid, sa, gm =>
      let r := if noGe then gSimChainNoGe mlkemV5KyberEnc_l1 targetBid fuel bid sa gm
               else gSimChain mlkemV5KyberEnc_l1 ge targetBid fuel bid sa gm
      match r with | none => none | some (sa', gm') => gRunPipe ge rest targetBid sa' gm'
  | .kloop bid' exitBid kIdx st0 st1 :: rest, bid, sa, gm =>
      if bid != bid' then none
      else match gStepKLoop (gKCfg kIdx) (gKInLanes kIdx) st0 st1 sa gm with
      | none => none | some (sa', gm') => gRunPipe ge rest exitBid sa' gm'

private def gInitSteps1 : List GPipeStep :=
  [.chain 14 5, .kloop 14 18 0 0 1, .chain 19 5, .kloop 19 22 1 2 3,
   .chain 23 5, .kloop 23 27 2 4 5]

private def gInitSteps2 : List GPipeStep :=
  [.chain 28 5, .kloop 28 32 3 6 7, .chain 33 5, .kloop 33 37 4 8 9,
   .chain 38 5, .kloop 38 42 5 10 11]

private def gInitSteps3 : List GPipeStep :=
  [.chain 44 5, .chain 46 5, .chain 48 5, .chain 51 5]

private def gRefillSteps : List GPipeStep :=
  [.kloop 97 101 6 4 5, .chain 103 5 true, .kloop 103 107 7 6 7, .chain 110 5 true]

private def gRunPipeT (blkTree : IdxTree V4Block) (ge : Fin 4 → Bool) :
    List GPipeStep → BlockId → List GVal → GTrie → Option (BlockId × List GVal × GTrie)
  | [], bid, sa, gt => some (bid, sa, gt)
  | .chain targetBid fuel noGe :: rest, bid, sa, gt =>
      let r := match noGe with
        | true => gSimChainNoGeT blkTree targetBid fuel bid sa gt
        | false => gSimChainT blkTree ge targetBid fuel bid sa gt
      match r with | none => none | some (sa', gt') => gRunPipeT blkTree ge rest targetBid sa' gt'
  | .kloop bid' exitBid kIdx st0 st1 :: rest, bid, sa, gt =>
      match Nat.beq bid bid' with
      | true =>
        match gStepKLoopT (gKCfg kIdx) (gKInLanes kIdx) st0 st1 sa gt with
        | none => none | some (sa', gt') => gRunPipeT blkTree ge rest exitBid sa' gt'
      | false => none

private theorem gRunPipeT_sound (ge : Fin 4 → Bool) :
    ∀ (steps : List GPipeStep) (bid : BlockId) (sa : List GVal) {gt : GTrie} {gm : GMem},
      GTrieEquiv gt gm →
      GTriePipeRel (gRunPipeT kyberEncBlocksTree ge steps bid sa gt) (gRunPipe ge steps bid sa gm)
  | [], _, _, _, _, hM => .some hM
  | .chain targetBid fuel noGe :: rest, bid, sa, gt, gm, hM => by
      dsimp only [gRunPipeT, gRunPipe]
      cases noGe with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hCh := gSimChainT_sound mlkemV5KyberEnc_l1 ge targetBid fuel bid sa hM
          cases hT : gSimChainT kyberEncBlocksTree ge targetBid fuel bid sa gt with
          | none =>
            cases hL : gSimChain mlkemV5KyberEnc_l1 ge targetBid fuel bid sa gm with
            | none => exact .none
            | some _ => rw [kyberEncBlocksTree] at hT; rw [hT, hL] at hCh; cases hCh
          | some pT =>
            cases hL : gSimChain mlkemV5KyberEnc_l1 ge targetBid fuel bid sa gm with
            | none => rw [kyberEncBlocksTree] at hT; rw [hT, hL] at hCh; cases hCh
            | some pL =>
              rw [kyberEncBlocksTree] at hT; rw [hT, hL] at hCh
              cases hCh with
              | some hEqM => exact gRunPipeT_sound ge rest targetBid _ hEqM
      | true =>
          simp only [↓reduceIte]
          have hCh := gSimChainNoGeT_sound mlkemV5KyberEnc_l1 targetBid fuel bid sa hM
          cases hT : gSimChainNoGeT kyberEncBlocksTree targetBid fuel bid sa gt with
          | none =>
            cases hL : gSimChainNoGe mlkemV5KyberEnc_l1 targetBid fuel bid sa gm with
            | none => exact .none
            | some _ => rw [kyberEncBlocksTree] at hT; rw [hT, hL] at hCh; cases hCh
          | some pT =>
            cases hL : gSimChainNoGe mlkemV5KyberEnc_l1 targetBid fuel bid sa gm with
            | none => rw [kyberEncBlocksTree] at hT; rw [hT, hL] at hCh; cases hCh
            | some pL =>
              rw [kyberEncBlocksTree] at hT; rw [hT, hL] at hCh
              cases hCh with
              | some hEqM => exact gRunPipeT_sound ge rest targetBid _ hEqM
  | .kloop bid' exitBid kIdx st0 st1 :: rest, bid, sa, gt, gm, hM => by
      dsimp only [gRunPipeT, gRunPipe]
      by_cases hEq : bid = bid'
      · subst hEq; simp only [Nat.beq_refl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hK := gStepKLoopT_sound (gKCfg kIdx) (gKInLanes kIdx) st0 st1 sa hM
        cases hT : gStepKLoopT (gKCfg kIdx) (gKInLanes kIdx) st0 st1 sa gt with
        | none =>
          cases hL : gStepKLoop (gKCfg kIdx) (gKInLanes kIdx) st0 st1 sa gm with
          | none => exact .none
          | some _ => rw [hT, hL] at hK; cases hK
        | some pT =>
          cases hL : gStepKLoop (gKCfg kIdx) (gKInLanes kIdx) st0 st1 sa gm with
          | none => rw [hT, hL] at hK; cases hK
          | some pL =>
            rw [hT, hL] at hK
            cases hK with
            | some hEqM => exact gRunPipeT_sound ge rest exitBid _ hEqM
      · have hB : Nat.beq bid bid' = false := Bool.eq_false_iff.mpr (by simp [Nat.beq_eq, hEq])
        have hNe : (bid != bid') = true := bne_iff_ne.mpr hEq
        simp only [hB, hNe, ↓reduceIte]; exact .none

private def gCheckInitPipeResT (res : Option (BlockId × List GVal × GTrie)) : Bool :=
  match res with
  | some (b, sa, gt) => Nat.beq b 51 && gValListBeq sa gB51Sargs && gCheckInitBufT gt && gMemSubAfterRejT gB89Gm gt
  | none => false

private theorem gCheckInitPipeResT_extract
    {resT : Option (BlockId × List GVal × GTrie)} {resL : Option (BlockId × List GVal × GMem)}
    (hMatch : GTriePipeRel resT resL) (hChk : gCheckInitPipeResT resT = true) :
    ∃ gm, resL = some (51, gB51Sargs, gm) ∧ gCheckInitBuf gm = true ∧ gMemSub gB89Gm (gMemAfterRej gm) = true := by
  cases hMatch with
  | none => cases hChk
  | some hEqM =>
    simp only [gCheckInitPipeResT, Bool.and_eq_true, Nat.beq_eq, gValListBeq_iff,
      gCheckInitBufT_eq hEqM, gMemSubAfterRejT_eq gB89Gm_align hEqM] at hChk
    obtain ⟨⟨⟨rfl, rfl⟩, hBuf⟩, hSub⟩ := hChk
    exact ⟨_, rfl, hBuf, hSub⟩

private def gCheckRefillPipeResT (s1 : Option (List GVal × GTrie)) : Bool :=
  match s1 with
  | none => false
  | some (sa97, gt97) =>
      match gRunPipeT kyberEncBlocksTree gGe0 gRefillSteps 97 sa97 gt97 with
      | some (b, sa, gt) => Nat.beq b 110 && gValListBeq sa gB110Sargs && gCheckRefillBufT gt && gMemSubAfterRejT gB148Gm gt
      | none => false

private theorem gCheckRefillPipeResT_extract
    {s1T : Option (List GVal × GTrie)} {s1L : Option (List GVal × GMem)}
    (hS1 : GTrieOptRel s1T s1L) (hChk : gCheckRefillPipeResT s1T = true) :
    ∃ sa97 gm97 gm110,
      s1L = some (sa97, gm97) ∧
      gRunPipe gGe0 gRefillSteps 97 sa97 gm97 = some (110, gB110Sargs, gm110) ∧
      gCheckRefillBuf gm110 = true ∧
      gMemSub gB148Gm (gMemAfterRej gm110) = true := by
  cases hS1 with
  | none => cases hChk
  | @some sa97 gt97 gm97 hEq97 =>
    dsimp only [gCheckRefillPipeResT] at hChk
    have hPipe := gRunPipeT_sound gGe0 gRefillSteps 97 sa97 hEq97
    cases hPT : gRunPipeT kyberEncBlocksTree gGe0 gRefillSteps 97 sa97 gt97 with
    | none => rw [hPT] at hChk; cases hChk
    | some qT =>
      cases hPL : gRunPipe gGe0 gRefillSteps 97 sa97 gm97 with
      | none => rw [hPT, hPL] at hPipe; cases hPipe
      | some qL =>
        rw [hPT, hPL] at hPipe; rw [hPT] at hChk
        cases hPipe with
        | some hEq110 =>
          simp only [Bool.and_eq_true, Nat.beq_eq, gValListBeq_iff,
            gCheckRefillBufT_eq hEq110, gMemSubAfterRejT_eq gB148Gm_align hEq110] at hChk
          obtain ⟨⟨⟨rfl, rfl⟩, hBuf⟩, hSub⟩ := hChk
          exact ⟨sa97, gm97, _, rfl, hPL, hBuf, hSub⟩

private def gCheckPipeMidResT (wantBid : BlockId) (wantSa : List GVal) (wantGm : GMem)
    (res : Option (BlockId × List GVal × GTrie)) : Bool :=
  match res with
  | some (b, sa, gt) => Nat.beq b wantBid && gValListBeq sa wantSa && gMemSubT wantGm gt
  | none => false

private theorem gCheckPipeMidResT_extract {wantBid : BlockId} {wantSa : List GVal} {wantGm : GMem}
    (hAl : ∀ p ∈ wantGm, p.1 % 8 = 0)
    {resT : Option (BlockId × List GVal × GTrie)} {resL : Option (BlockId × List GVal × GMem)}
    (hMatch : GTriePipeRel resT resL) (hChk : gCheckPipeMidResT wantBid wantSa wantGm resT = true) :
    ∃ gm, resL = some (wantBid, wantSa, gm) ∧ gMemSub wantGm gm = true := by
  cases hMatch with
  | none => cases hChk
  | some hEqM =>
    simp only [gCheckPipeMidResT, Bool.and_eq_true, Nat.beq_eq, gValListBeq_iff, gMemSubT_eq hAl hEqM] at hChk
    obtain ⟨⟨rfl, rfl⟩, hSub⟩ := hChk
    exact ⟨_, rfl, hSub⟩

private def gB27Sargs : List GVal :=
  [.i64 (.ptr 2608), .i64 .row, .i64 .rcBase,
   .i64 (.ptr 26816), .i64 (.ptr 26827), .i64 (.ptr 27080),
   .i64 (.ptr 33056), .i64 (.ptr 24768), .v128 (.lane 4 1) (some (.lane 5 1)),
   .v128 (.lane 4 19) (some (.lane 5 19)), .i64 (.const 256#64), .i64 (.const 544#64),
   .v128 (.lane 4 2) (some (.lane 5 2)), .v128 (.lane 4 8) (some (.lane 5 8)), .v128 (.lane 4 9) (some (.lane 5 9)),
   .v128 (.lane 4 15) (some (.lane 5 15)), .v128 (.lane 4 14) (some (.lane 5 14)), .v128 (.lane 4 17) (some (.lane 5 17)),
   .v128 (.lane 4 0) (some (.lane 5 0)), .v128 (.lane 4 13) (some (.lane 5 13)), .v128 (.lane 4 24) (some (.lane 5 24)),
   .v128 (.lane 4 22) (some (.lane 5 22)), .v128 (.lane 4 10) (some (.lane 5 10)), .v128 (.lane 4 6) (some (.lane 5 6)),
   .v128 (.lane 4 20) (some (.lane 5 20)), .v128 (.lane 4 16) (some (.lane 5 16)), .v128 (.lane 4 11) (some (.lane 5 11)),
   .v128 (.lane 4 21) (some (.lane 5 21)), .v128 (.lane 4 7) (some (.lane 5 7)), .v128 (.lane 4 12) (some (.lane 5 12)),
   .v128 (.lane 4 3) (some (.lane 5 3)), .v128 (.lane 4 18) (some (.lane 5 18)), .v128 (.lane 4 23) (some (.lane 5 23)),
   .v128 (.lane 4 5) (some (.lane 5 5))]

private def gB27Gm : GMem :=
  [(144, .const 0#64), (152, .const 4#64), (160, .const 2032384#64), (168, .const 0#64), (176, .const 2032128#64),
   (184, .const 0#64), (192, .const 2031872#64), (200, .const 0#64), (216, .ptr 26827), (224, .ptr 28907),
   (232, .ptr 29160), (272, .const 0xffffffffff0000ff#64), (280, .const 0xffffffffffffffff#64), (288, .rho 3), (296, .rho 3),
   (304, .rho 2), (312, .rho 2), (320, .rho 1), (328, .rho 1), (336, .rho 0),
   (344, .rho 0), (704, .lane 2 0), (712, .lane 3 0), (720, .lane 2 20), (728, .lane 3 20),
   (736, .lane 2 5), (744, .lane 3 5), (752, .lane 2 2), (760, .lane 3 2), (768, .lane 2 6),
   (776, .lane 3 6), (784, .lane 2 3), (792, .lane 3 3), (800, .lane 0 0), (808, .lane 1 0),
   (816, .lane 0 18), (824, .lane 1 18), (832, .lane 0 20), (840, .lane 1 20), (848, .lane 2 15),
   (856, .lane 3 15), (864, .lane 2 10), (872, .lane 3 10), (880, .lane 2 16), (888, .lane 3 16),
   (896, .lane 2 17), (904, .lane 3 17), (912, .lane 2 11), (920, .lane 3 11), (928, .lane 2 12),
   (936, .lane 3 12), (944, .lane 2 18), (952, .lane 3 18), (960, .lane 2 13), (968, .lane 3 13),
   (976, .lane 0 15), (984, .lane 1 15), (992, .lane 0 10), (1000, .lane 1 10), (1008, .lane 0 16),
   (1016, .lane 1 16), (1024, .lane 0 5), (1032, .lane 1 5), (1040, .lane 0 17), (1048, .lane 1 17),
   (1056, .lane 0 11), (1064, .lane 1 11), (1072, .lane 0 6), (1080, .lane 1 6), (1088, .lane 0 12),
   (1096, .lane 1 12), (1104, .lane 0 14), (1112, .lane 1 14), (1248, .lane 2 21), (1256, .lane 3 21),
   (1264, .lane 0 21), (1272, .lane 1 21), (1296, .lane 4 1), (1304, .lane 5 1), (1312, .lane 4 2),
   (1320, .lane 5 2), (1328, .lane 4 3), (1336, .lane 5 3), (1488, .lane 2 1), (1496, .lane 3 1),
   (1504, .lane 2 7), (1512, .lane 3 7), (1520, .lane 2 8), (1528, .lane 3 8), (1536, .lane 2 9),
   (1544, .lane 3 9), (1552, .lane 0 1), (1560, .lane 1 1), (1568, .lane 0 2), (1576, .lane 1 2),
   (1584, .lane 0 8), (1592, .lane 1 8), (1600, .lane 0 9), (1608, .lane 1 9), (1632, .lane 4 4),
   (1640, .lane 5 4), (1648, .lane 2 19), (1656, .lane 3 19), (1664, .lane 2 14), (1672, .lane 3 14),
   (1680, .lane 0 7), (1688, .lane 1 7), (1696, .lane 0 13), (1704, .lane 1 13), (1712, .lane 0 19),
   (1720, .lane 1 19), (1728, .lane 0 4), (1736, .lane 1 4), (1744, .lane 2 22), (1752, .lane 3 22),
   (1920, .lane 2 4), (1928, .lane 3 4), (2064, .lane 2 23), (2072, .lane 3 23), (2096, .lane 0 3),
   (2104, .lane 1 3), (2240, .lane 0 22), (2248, .lane 1 22), (2368, .lane 2 24), (2376, .lane 3 24),
   (2448, .ins8_0 (.const 0#64) .row), (2456, .const 0#64), (24768, .const 0#64), (24776, .const 0#64), (24784, .const 0#64),
   (24792, .const 0#64)]

private def gB42Sargs : List GVal :=
  [.i64 (.ptr 2608), .i64 .row, .i64 .rcBase,
   .i64 (.ptr 26816), .i64 (.ptr 26827), .i64 (.ptr 27080),
   .i64 (.ptr 33056), .i64 (.ptr 24768), .v128 (.lane 10 9) (some (.lane 11 9)),
   .v128 (.lane 10 0) (some (.lane 11 0)), .v128 (.lane 10 17) (some (.lane 11 17)), .i64 (.const 256#64),
   .i64 (.const 544#64), .v128 (.lane 10 1) (some (.lane 11 1)), .v128 (.lane 10 14) (some (.lane 11 14)),
   .v128 (.lane 10 8) (some (.lane 11 8)), .v128 (.lane 10 2) (some (.lane 11 2)), .v128 (.lane 10 10) (some (.lane 11 10)),
   .v128 (.lane 10 11) (some (.lane 11 11)), .v128 (.lane 10 21) (some (.lane 11 21)), .v128 (.lane 10 18) (some (.lane 11 18)),
   .v128 (.lane 10 23) (some (.lane 11 23)), .v128 (.lane 10 19) (some (.lane 11 19)), .v128 (.lane 10 20) (some (.lane 11 20)),
   .v128 (.lane 10 22) (some (.lane 11 22)), .v128 (.lane 10 24) (some (.lane 11 24)), .v128 (.lane 10 16) (some (.lane 11 16))]

private def gB42Gm : GMem :=
  [(144, .const 0#64), (152, .const 4#64), (160, .const 2032384#64), (168, .const 0#64), (176, .const 2032128#64),
   (184, .const 0#64), (192, .const 2031872#64), (200, .const 0#64), (216, .ptr 26827), (224, .ptr 28907),
   (232, .ptr 29160), (240, .lane 8 20), (248, .lane 9 20), (256, .lane 4 20), (264, .lane 5 20),
   (272, .const 0xffffffffff0000ff#64), (280, .const 0xffffffffffffffff#64), (288, .rho 3), (296, .rho 3), (304, .rho 2),
   (312, .rho 2), (320, .rho 1), (328, .rho 1), (336, .rho 0), (344, .rho 0),
   (352, .lane 8 0), (360, .lane 9 0), (368, .lane 8 10), (376, .lane 9 10), (384, .lane 8 5),
   (392, .lane 9 5), (400, .lane 8 15), (408, .lane 9 15), (416, .lane 8 16), (424, .lane 9 16),
   (432, .lane 8 6), (440, .lane 9 6), (448, .lane 8 11), (456, .lane 9 11), (464, .lane 8 2),
   (472, .lane 9 2), (480, .lane 8 7), (488, .lane 9 7), (496, .lane 8 13), (504, .lane 9 13),
   (512, .lane 4 0), (520, .lane 5 0), (528, .lane 4 10), (536, .lane 5 10), (544, .lane 4 5),
   (552, .lane 5 5), (560, .lane 4 15), (568, .lane 5 15), (576, .lane 4 16), (584, .lane 5 16),
   (592, .lane 4 6), (600, .lane 5 6), (608, .lane 4 11), (616, .lane 5 11), (624, .lane 4 12),
   (632, .lane 5 12), (640, .lane 4 7), (648, .lane 5 7), (656, .lane 4 18), (664, .lane 5 18),
   (672, .lane 4 13), (680, .lane 5 13), (688, .lane 4 14), (696, .lane 5 14), (704, .lane 2 0),
   (712, .lane 3 0), (720, .lane 2 20), (728, .lane 3 20), (736, .lane 2 5), (744, .lane 3 5),
   (752, .lane 2 2), (760, .lane 3 2), (768, .lane 2 6), (776, .lane 3 6), (784, .lane 2 3),
   (792, .lane 3 3), (800, .lane 0 0), (808, .lane 1 0), (816, .lane 0 18), (824, .lane 1 18),
   (832, .lane 0 20), (840, .lane 1 20), (848, .lane 2 15), (856, .lane 3 15), (864, .lane 2 10),
   (872, .lane 3 10), (880, .lane 2 16), (888, .lane 3 16), (896, .lane 2 17), (904, .lane 3 17),
   (912, .lane 2 11), (920, .lane 3 11), (928, .lane 2 12), (936, .lane 3 12), (944, .lane 2 18),
   (952, .lane 3 18), (960, .lane 2 13), (968, .lane 3 13), (976, .lane 0 15), (984, .lane 1 15),
   (992, .lane 0 10), (1000, .lane 1 10), (1008, .lane 0 16), (1016, .lane 1 16), (1024, .lane 0 5),
   (1032, .lane 1 5), (1040, .lane 0 17), (1048, .lane 1 17), (1056, .lane 0 11), (1064, .lane 1 11),
   (1072, .lane 0 6), (1080, .lane 1 6), (1088, .lane 0 12), (1096, .lane 1 12), (1104, .lane 0 14),
   (1112, .lane 1 14), (1136, .lane 6 20), (1144, .lane 7 20), (1152, .lane 6 0), (1160, .lane 7 0),
   (1168, .lane 6 16), (1176, .lane 7 16), (1200, .lane 6 10), (1208, .lane 7 10), (1216, .lane 6 11),
   (1224, .lane 7 11), (1232, .lane 6 8), (1240, .lane 7 8), (1248, .lane 2 21), (1256, .lane 3 21),
   (1264, .lane 6 21), (1272, .lane 7 21), (1280, .lane 8 1), (1288, .lane 9 1), (1296, .lane 4 1),
   (1304, .lane 5 1), (1312, .lane 4 2), (1320, .lane 5 2), (1328, .lane 4 3), (1336, .lane 5 3),
   (1344, .lane 4 8), (1352, .lane 5 8), (1360, .lane 4 9), (1368, .lane 5 9), (1376, .lane 8 17),
   (1384, .lane 9 17), (1392, .lane 8 12), (1400, .lane 9 12), (1408, .lane 8 18), (1416, .lane 9 18),
   (1424, .lane 8 19), (1432, .lane 9 19), (1440, .lane 8 14), (1448, .lane 9 14), (1456, .lane 4 17),
   (1464, .lane 5 17), (1472, .lane 4 19), (1480, .lane 5 19), (1488, .lane 2 1), (1496, .lane 3 1),
   (1504, .lane 2 7), (1512, .lane 3 7), (1520, .lane 2 8), (1528, .lane 3 8), (1536, .lane 2 9),
   (1544, .lane 3 9), (1552, .lane 0 1), (1560, .lane 1 1), (1568, .lane 0 2), (1576, .lane 1 2),
   (1584, .lane 0 8), (1592, .lane 1 8), (1600, .lane 0 9), (1608, .lane 1 9), (1616, .lane 8 3),
   (1624, .lane 9 3), (1632, .lane 4 4), (1640, .lane 5 4), (1648, .lane 2 19), (1656, .lane 3 19),
   (1664, .lane 2 14), (1672, .lane 3 14), (1680, .lane 0 7), (1688, .lane 1 7), (1696, .lane 0 13),
   (1704, .lane 1 13), (1712, .lane 0 19), (1720, .lane 1 19), (1728, .lane 0 4), (1736, .lane 1 4),
   (1744, .lane 2 22), (1752, .lane 3 22), (1760, .lane 6 5), (1768, .lane 7 5), (1792, .lane 10 12),
   (1800, .lane 11 12), (1824, .lane 6 17), (1832, .lane 7 17), (1840, .lane 6 6), (1848, .lane 7 6),
   (1856, .lane 6 12), (1864, .lane 7 12), (1872, .lane 6 18), (1880, .lane 7 18), (1888, .lane 6 14),
   (1896, .lane 7 14), (1904, .lane 8 8), (1912, .lane 9 8), (1920, .lane 2 4), (1928, .lane 3 4),
   (1936, .lane 10 15), (1944, .lane 11 15), (1968, .lane 10 7), (1976, .lane 11 7), (2000, .lane 8 9),
   (2008, .lane 9 9), (2032, .lane 8 4), (2040, .lane 9 4), (2080, .lane 6 23), (2088, .lane 7 23),
   (2096, .lane 0 3), (2104, .lane 1 3), (2128, .lane 6 15), (2136, .lane 7 15), (2144, .lane 6 1),
   (2152, .lane 7 1), (2192, .lane 6 19), (2200, .lane 7 19), (2208, .lane 6 7), (2216, .lane 7 7),
   (2224, .lane 6 13), (2232, .lane 7 13), (2240, .lane 6 22), (2248, .lane 7 22), (2256, .lane 10 3),
   (2264, .lane 11 3), (2272, .lane 10 5), (2280, .lane 11 5), (2288, .lane 10 13), (2296, .lane 11 13),
   (2320, .lane 10 6), (2328, .lane 11 6), (2352, .lane 6 9), (2360, .lane 7 9), (2384, .lane 6 3),
   (2392, .lane 7 3), (2400, .lane 6 24), (2408, .lane 7 24), (2432, .lane 10 4), (2440, .lane 11 4),
   (2448, .lane 6 2), (2456, .lane 7 2), (2464, .lane 6 4), (2472, .lane 7 4), (24768, .const 0#64),
   (24776, .const 0#64), (24784, .const 0#64), (24792, .const 0#64)]

private theorem gB27Gm_align : ∀ p ∈ gB27Gm, p.1 % 8 = 0 := gMemAlign_sound (by decide +kernel)
private theorem gB42Gm_align : ∀ p ∈ gB42Gm, p.1 % 8 = 0 := gMemAlign_sound (by decide +kernel)

private theorem gPipes_all_ok :
    gCheckPipeMidResT 27 gB27Sargs gB27Gm (gRunPipeT kyberEncBlocksTree gGe0 gInitSteps1 13 gB13Sargs (gTrieOfMem gInitRowGm)) = true ∧
    gCheckPipeMidResT 42 gB42Sargs gB42Gm (gRunPipeT kyberEncBlocksTree gGe0 gInitSteps2 27 gB27Sargs (gTrieOfMem gB27Gm)) = true ∧
    gCheckInitPipeResT (gRunPipeT kyberEncBlocksTree gGe0 gInitSteps3 42 gB42Sargs (gTrieOfMem gB42Gm)) = true ∧
    gCheckRefillPipeResT (gSimChainNoGeT kyberEncBlocksTree 97 5 96 gB96Sargs (gTrieOfMem gB96Gm)) = true :=
  have hAll : (let bt := kyberEncBlocksTree
      gCheckPipeMidResT 27 gB27Sargs gB27Gm (gRunPipeT bt gGe0 gInitSteps1 13 gB13Sargs (gTrieOfMem gInitRowGm)) &&
      gCheckPipeMidResT 42 gB42Sargs gB42Gm (gRunPipeT bt gGe0 gInitSteps2 27 gB27Sargs (gTrieOfMem gB27Gm)) &&
      gCheckInitPipeResT (gRunPipeT bt gGe0 gInitSteps3 42 gB42Sargs (gTrieOfMem gB42Gm)) &&
      gCheckRefillPipeResT (gSimChainNoGeT bt 97 5 96 gB96Sargs (gTrieOfMem gB96Gm))) = true := by
    decide +kernel
  by
    dsimp only [] at hAll
    simp only [Bool.and_eq_true] at hAll
    exact ⟨hAll.1.1.1, hAll.1.1.2, hAll.1.2, hAll.2⟩

private theorem gInitPipe1_ok :
    gCheckPipeMidResT 27 gB27Sargs gB27Gm (gRunPipeT kyberEncBlocksTree gGe0 gInitSteps1 13 gB13Sargs (gTrieOfMem gInitRowGm)) = true :=
  gPipes_all_ok.1

private theorem gInitPipe2_ok :
    gCheckPipeMidResT 42 gB42Sargs gB42Gm (gRunPipeT kyberEncBlocksTree gGe0 gInitSteps2 27 gB27Sargs (gTrieOfMem gB27Gm)) = true :=
  gPipes_all_ok.2.1

private theorem gInitPipe3_ok :
    gCheckInitPipeResT (gRunPipeT kyberEncBlocksTree gGe0 gInitSteps3 42 gB42Sargs (gTrieOfMem gB42Gm)) = true :=
  gPipes_all_ok.2.2.1

private theorem gRefillPipe_ok :
    gCheckRefillPipeResT (gSimChainNoGeT kyberEncBlocksTree 97 5 96 gB96Sargs (gTrieOfMem gB96Gm)) = true :=
  gPipes_all_ok.2.2.2

private theorem gRunPipe_noGe_eq (ge : Fin 4 → Bool) :
    ∀ (steps : List GPipeStep) (bid : BlockId) (sa : List GVal) (gm : GMem),
      steps.all (fun | .chain _ _ noGe => noGe | .kloop _ _ _ _ _ => true) = true →
      gRunPipe ge steps bid sa gm = gRunPipe gGe0 steps bid sa gm
  | [], _, _, _, _ => rfl
  | .chain targetBid fuel noGe :: rest, bid, sa, gm, hAll => by
      simp only [List.all_cons, Bool.and_eq_true] at hAll; rcases hAll with ⟨rfl, hRest⟩
      simp only [gRunPipe, ↓reduceIte]
      cases gSimChainNoGe mlkemV5KyberEnc_l1 targetBid fuel bid sa gm with
      | none => rfl | some res => exact gRunPipe_noGe_eq ge rest targetBid res.1 res.2 hRest
  | .kloop bid' exitBid kIdx st0 st1 :: rest, bid, sa, gm, hAll => by
      simp only [List.all_cons, Bool.true_and] at hAll; simp only [gRunPipe]; split
      · rfl
      · cases gStepKLoop (gKCfg kIdx) (gKInLanes kIdx) st0 st1 sa gm with
        | none => rfl | some res => exact gRunPipe_noGe_eq ge rest exitBid res.1 res.2 hAll

private theorem wpGPipe_sound {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {ctx : GCtx} {ge : Fin 4 → Bool} {jump : BlockId → List Val → SepProp}
    (hAb0 : ab 0 = ctx.ab0) (hRcBase : pl.atomAddr keccakRcAtom.id = ctx.rcBase)
    (hCntBnd : ∀ j : Fin 4, ctx.cnts j.val ≤ 271) (hGe : ∀ j : Fin 4, ge j = decide (256 ≤ ctx.cnts j.val))
    (hStepJ : ∀ b vs, wpPStep (kyberEncDivEnvCtx pl) ab jump b vs ⊢ jump b vs) {F : SepProp}
    {steps : List GPipeStep}
    (hKLoops : ∀ bid exitBid kIdx st0 st1, GPipeStep.kloop bid exitBid kIdx st0 st1 ∈ steps →
      ∃ s0 s1 : KeccakState, checkKeccak24Flat mlkemV5KyberEnc_l1 bid exitBid 32992 (gKCfg kIdx) = true ∧
        (∀ k < 25, (gKInLanes kIdx k).1.eval ctx = s0.getD k 0#64) ∧
        (∀ k < 25, (gKInLanes kIdx k).2.eval ctx = s1.getD k 0#64) ∧
        ctx.states st0 = keccakF1600 s0 ∧ ctx.states st1 = keccakF1600 s1) :
    ∀ {bid bidEnd : BlockId} {sa saEnd : List GVal} {gm gmEnd : GMem} {args : List Val} {st : List (BitVec 8)},
      gRunPipe ge steps bid sa gm = some (bidEnd, saEnd, gmEnd) →
      List.Forall₂ (GVal.Matches ctx) sa args → GMemMatches ctx gm st →
      (∀ args' st', List.Forall₂ (GVal.Matches ctx) saEnd args' → GMemMatches ctx gmEnd st' →
        (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st' ∗ F) ⊢ jump bidEnd args') →
      (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st ∗ F) ⊢ jump bid args := by
  induction steps with
  | nil =>
      intro bid bidEnd sa saEnd gm gmEnd args st hRun hA hM hCont
      simp only [gRunPipe, Option.some.injEq, Prod.mk.injEq] at hRun; rcases hRun with ⟨rfl, rfl, rfl⟩; exact hCont args st hA hM
  | cons step rest ih =>
      intro bid bidEnd sa saEnd gm gmEnd args st hRun hA hM hCont
      have hKRest := fun b e k s0 s1 hMem => hKLoops b e k s0 s1 (List.mem_cons_of_mem _ hMem)
      cases step with
      | chain targetBid fuel noGe =>
          dsimp only [gRunPipe] at hRun
          have hSim : ∃ sa1 gm1, gSimChain mlkemV5KyberEnc_l1 ge targetBid fuel bid sa gm = some (sa1, gm1) ∧
              gRunPipe ge rest targetBid sa1 gm1 = some (bidEnd, saEnd, gmEnd) := by
            cases noGe with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hRun
                cases hS : gSimChain mlkemV5KyberEnc_l1 ge targetBid fuel bid sa gm with | none => rw [hS] at hRun; cases hRun | some res => rw [hS] at hRun; exact ⟨res.1, res.2, rfl, hRun⟩
            | true =>
                simp only [↓reduceIte] at hRun
                cases hS : gSimChainNoGe mlkemV5KyberEnc_l1 targetBid fuel bid sa gm with | none => rw [hS] at hRun; cases hRun | some res => rw [hS] at hRun; exact ⟨res.1, res.2, gSimChainNoGe_eq _ _ ge hS, hRun⟩
          rcases hSim with ⟨sa1, gm1, hS, hNext⟩
          refine AtomSep.Entails.trans (Q := ptsTo (ab 0) .full st ∗ (RODataAtomLoaded keccakRcAtom pl ∗ F)) (by sep_perm) ?_
          refine gSimChain_sound pl ab ctx ge hAb0 hCntBnd hGe hStepJ hS hA hM fun a1 st1 hA1 hM1 => ?_
          refine AtomSep.Entails.trans (Q := RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st1 ∗ F) (by sep_perm) ?_
          exact ih hKRest hNext hA1 hM1 hCont
      | kloop bid' exitBid kIdx st0 st1 =>
          simp only [gRunPipe] at hRun; split at hRun
          · cases hRun
          · rename_i hNe; have hBidEq : bid = bid' := by simpa using hNe
            subst bid'
            cases hK : gStepKLoop (gKCfg kIdx) (gKInLanes kIdx) st0 st1 sa gm with
            | none => rw [hK] at hRun; cases hRun
            | some _ =>
                rw [hK] at hRun; obtain ⟨s0, s1, hChk, hIn0, hIn1, hOut0, hOut1⟩ := hKLoops bid exitBid kIdx st0 st1 (List.mem_cons_self ..)
                exact wpGSimKLoop_sound hAb0 hRcBase hStepJ hChk hIn0 hIn1 hOut0 hOut1 hK hA hM fun a1 st1 hA1 hM1 => ih hKRest hRun hA1 hM1 hCont

private def gCheckExit152 (bid : BlockId) (sa : List GVal) (gm : GMem) : Bool :=
  match gSimChain mlkemV5KyberEnc_l1 gGeAll 152 20 bid sa gm with
  | none => false | some (sa', gm') => (sa' == gB152Sargs) && gMemSub gInitRowGm gm'

private def gCheckExit96All (bid : BlockId) (sa : List GVal) (gm : GMem) (stOk : Nat → Bool) (stMap : Nat → Nat) : Bool :=
  (List.range 15).all fun m =>
    match gSimChain mlkemV5KyberEnc_l1 (gGeFromMask m) 96 20 bid sa gm with
    | none => false | some (sa', gm') => sa'.all (gValRemappable stOk) && (sa'.map (gRemapVal stMap) == gB96Sargs) && gMemSubRemap stOk stMap gB96Gm gm'

private def gCheckExitTreeT (blkTree : IdxTree V4Block) (stOk : Nat → Bool) (stMap : Nat → Nat) :
    Nat → BlockId → List GVal → GTrie → Bool → Bool → Bool → Bool → Bool → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | fuel + 1, bid, sargs, gt, s0, s1, s2, s3, hasFalse =>
      match Nat.beq bid 152 with
      | true => s0 && s1 && s2 && s3 && !hasFalse && gValListBeq sargs gB152Sargs && gMemSubT gInitRowGm gt
      | false => match Nat.beq bid 96 with
        | true =>
          hasFalse && sargs.all (gValRemappable stOk) &&
          gValListBeq (sargs.map (gRemapVal stMap)) gB96Sargs &&
          gMemSubRemapT stOk stMap gB96Gm gt
        | false => match blkTree.get? bid with
          | none => false
          | some blk =>
              match gSimOpsT blk.ops (ChunkEnv.ofArgs sargs) gt with
              | none => false
              | some (fe', gt') =>
                  match blk.term with
                  | .br tgt argIdxs =>
                      gCheckExitTreeT blkTree stOk stMap fuel tgt (argIdxs.map fun i => fe'.getD i .any) gt' s0 s1 s2 s3 hasFalse
                  | .condBr cIdx tBid tArgs fBid fArgs =>
                      let tS := tArgs.map fun i => fe'.getD i .any
                      let fS := fArgs.map fun i => fe'.getD i .any
                      match fe'.getD cIdx .any with
                      | .bool true => gCheckExitTreeT blkTree stOk stMap fuel tBid tS gt' s0 s1 s2 s3 hasFalse
                      | .bool false => gCheckExitTreeT blkTree stOk stMap fuel fBid fS gt' s0 s1 s2 s3 hasFalse
                      | .geBit 0 => gCheckExitTreeT blkTree stOk stMap fuel tBid tS gt' true s1 s2 s3 hasFalse &&
                                    gCheckExitTreeT blkTree stOk stMap fuel fBid fS gt' s0 s1 s2 s3 true
                      | .geBit 1 => gCheckExitTreeT blkTree stOk stMap fuel tBid tS gt' s0 true s2 s3 hasFalse &&
                                    gCheckExitTreeT blkTree stOk stMap fuel fBid fS gt' s0 s1 s2 s3 true
                      | .geBit 2 => gCheckExitTreeT blkTree stOk stMap fuel tBid tS gt' s0 s1 true s3 hasFalse &&
                                    gCheckExitTreeT blkTree stOk stMap fuel fBid fS gt' s0 s1 s2 s3 true
                      | .geBit 3 => gCheckExitTreeT blkTree stOk stMap fuel tBid tS gt' s0 s1 s2 true hasFalse &&
                                    gCheckExitTreeT blkTree stOk stMap fuel fBid fS gt' s0 s1 s2 s3 true
                      | .notGeBit 0 => gCheckExitTreeT blkTree stOk stMap fuel tBid tS gt' s0 s1 s2 s3 true &&
                                       gCheckExitTreeT blkTree stOk stMap fuel fBid fS gt' true s1 s2 s3 hasFalse
                      | .notGeBit 1 => gCheckExitTreeT blkTree stOk stMap fuel tBid tS gt' s0 s1 s2 s3 true &&
                                       gCheckExitTreeT blkTree stOk stMap fuel fBid fS gt' s0 true s2 s3 hasFalse
                      | .notGeBit 2 => gCheckExitTreeT blkTree stOk stMap fuel tBid tS gt' s0 s1 s2 s3 true &&
                                       gCheckExitTreeT blkTree stOk stMap fuel fBid fS gt' s0 s1 true s3 hasFalse
                      | .notGeBit 3 => gCheckExitTreeT blkTree stOk stMap fuel tBid tS gt' s0 s1 s2 s3 true &&
                                       gCheckExitTreeT blkTree stOk stMap fuel fBid fS gt' s0 s1 s2 true hasFalse
                      | _ => false
                  | _ => false

private theorem gCheckExitTreeT_sound (stOk : Nat → Bool) (stMap : Nat → Nat) :
    ∀ (fuel : Nat) (bid : BlockId) (sa : List GVal) {gt : GTrie} {gm : GMem}
      (s0 s1 s2 s3 hasFalse : Bool) (ge : Fin 4 → Bool),
      GTrieEquiv gt gm →
      (s0 = true → ge 0 = true) → (s1 = true → ge 1 = true) →
      (s2 = true → ge 2 = true) → (s3 = true → ge 3 = true) →
      (hasFalse = true → ge ≠ gGeAll) →
      gCheckExitTreeT kyberEncBlocksTree stOk stMap fuel bid sa gt s0 s1 s2 s3 hasFalse = true →
      (ge = gGeAll →
        match gSimChain mlkemV5KyberEnc_l1 ge 152 fuel bid sa gm with
        | none => False
        | some (sa', gm') => (sa' == gB152Sargs) = true ∧ gMemSub gInitRowGm gm' = true) ∧
      (ge ≠ gGeAll →
        match gSimChain mlkemV5KyberEnc_l1 ge 96 fuel bid sa gm with
        | none => False
        | some (sa', gm') =>
          sa'.all (gValRemappable stOk) = true ∧
          (sa'.map (gRemapVal stMap) == gB96Sargs) = true ∧
          gMemSubRemap stOk stMap gB96Gm gm' = true)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, bid, sa, gt, gm, s0, s1, s2, s3, hasFalse, ge, hM, h0, h1, h2, h3, hF, hTree => by
    unfold gCheckExitTreeT at hTree
    by_cases hB152 : bid = 152
    · subst hB152
      simp only [Bool.and_eq_true, Bool.not_eq_true',
        gValListBeq_eq_beq, gMemSubT_eq gInitRowGm_align hM] at hTree
      obtain ⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, _⟩, hSa⟩, hSub⟩ := hTree
      have hGeAll : ge = gGeAll := funext fun j => by
        fin_cases j <;> [exact h0 hs0; exact h1 hs1; exact h2 hs2; exact h3 hs3]
      refine ⟨fun _ => by simp only [gSimChain, beq_self_eq_true, ↓reduceIte]; exact ⟨hSa, hSub⟩,
        fun hNe => absurd hGeAll hNe⟩
    · have hB152F : Nat.beq bid 152 = false := Bool.eq_false_iff.mpr (by simp [Nat.beq_eq, hB152])
      simp only [hB152F] at hTree
      by_cases hB96 : bid = 96
      · subst hB96
        simp only [Bool.and_eq_true, gValListBeq_eq_beq,
          gMemSubRemapT_eq stOk stMap gB96Gm_align hM] at hTree
        obtain ⟨⟨⟨hHf, hRem⟩, hSa⟩, hSub⟩ := hTree
        refine ⟨fun hEq => absurd hEq (hF hHf),
          fun _ => by simp only [gSimChain, beq_self_eq_true, ↓reduceIte]; exact ⟨hRem, hSa, hSub⟩⟩
      · have hB96F : Nat.beq bid 96 = false := Bool.eq_false_iff.mpr (by simp [Nat.beq_eq, hB96])
        simp only [hB96F, kyberEncBlocksTree_get?] at hTree
        have hBeq152 : (bid == 152) = false := beq_eq_false_iff_ne.mpr hB152
        have hBeq96 : (bid == 96) = false := beq_eq_false_iff_ne.mpr hB96
        cases hBlk : mlkemV5KyberEnc_l1.blocks[bid]? with
        | none => rw [hBlk] at hTree; cases hTree
        | some blk =>
          rw [hBlk] at hTree; dsimp only [] at hTree
          have hOps := gSimOpsT_sound blk.ops (ChunkEnv.equiv_ofArgs sa) hM
          cases hT : gSimOpsT blk.ops (ChunkEnv.ofArgs sa) gt with
          | none => rw [hT] at hTree; cases hTree
          | some pT =>
            cases hL : gSimOps blk.ops sa.reverse gm with
            | none => rw [hT, hL] at hOps; exact False.elim hOps
            | some pL =>
              rw [hT, hL] at hOps; rw [hT] at hTree
              rcases pT with ⟨feT, gt'⟩; rcases pL with ⟨envL, gm'⟩
              obtain ⟨hEqE, hEqM⟩ := hOps
              have hGet : ∀ i, feT.getD i .any = gEnvGet envL i := fun i => ChunkEnv.equiv_getD hEqE i .any
              have hMap : ∀ xs : List VarId, xs.map (fun i => feT.getD i .any) = xs.map (gEnvGet envL) :=
                fun xs => List.map_congr_left fun i _ => hGet i
              cases hTm : blk.term with
              | br tgt argIdxs =>
                rw [hTm] at hTree; simp only [hMap] at hTree
                have ih := gCheckExitTreeT_sound stOk stMap fuel tgt (argIdxs.map (gEnvGet envL)) s0 s1 s2 s3 hasFalse ge hEqM h0 h1 h2 h3 hF hTree
                simpa only [gSimChain, hBeq152, hBeq96, Bool.false_eq_true, ↓reduceIte, hBlk, hL, hTm] using ih
              | condBr cIdx tBid tArgs fBid fArgs =>
                rw [hTm] at hTree; dsimp only [] at hTree
                simp only [hGet] at hTree
                have hGoalRewrite : ∀ (b : Bool), gEvalCond ge (gEnvGet envL cIdx) = some b →
                    ∀ (s0' s1' s2' s3' hf' : Bool),
                    (s0' = true → ge 0 = true) → (s1' = true → ge 1 = true) →
                    (s2' = true → ge 2 = true) → (s3' = true → ge 3 = true) →
                    (hf' = true → ge ≠ gGeAll) →
                    gCheckExitTreeT kyberEncBlocksTree stOk stMap fuel
                      (if b then tBid else fBid) ((if b then tArgs else fArgs).map fun i => gEnvGet envL i) gt' s0' s1' s2' s3' hf' = true →
                    (ge = gGeAll →
                      match gSimChain mlkemV5KyberEnc_l1 ge 152 (fuel + 1) bid sa gm with
                      | none => False
                      | some (sa', gm') => (sa' == gB152Sargs) = true ∧ gMemSub gInitRowGm gm' = true) ∧
                    (ge ≠ gGeAll →
                      match gSimChain mlkemV5KyberEnc_l1 ge 96 (fuel + 1) bid sa gm with
                      | none => False
                      | some (sa', gm') =>
                        sa'.all (gValRemappable stOk) = true ∧
                        (sa'.map (gRemapVal stMap) == gB96Sargs) = true ∧
                        gMemSubRemap stOk stMap gB96Gm gm' = true) :=
                  fun b hEv s0' s1' s2' s3' hf' h0' h1' h2' h3' hfP hNext => by
                    have ih := gCheckExitTreeT_sound stOk stMap fuel _ _ s0' s1' s2' s3' hf' ge hEqM h0' h1' h2' h3' hfP hNext
                    cases b <;> simpa only [gSimChain, hBeq152, hBeq96, Bool.false_eq_true, ↓reduceIte, hBlk, hL, hTm, hEv] using ih
                have hNeOf : ∀ j : Fin 4, ge j = false → ge ≠ gGeAll := fun j hj hEq => by
                  have := congrFun hEq j; simp [gGeAll, hj] at this
                cases hCv : gEnvGet envL cIdx with
                | bool b =>
                  rw [hCv] at hTree
                  cases b with
                  | true => exact hGoalRewrite true (by simp [hCv, gEvalCond]) s0 s1 s2 s3 hasFalse h0 h1 h2 h3 hF hTree
                  | false => exact hGoalRewrite false (by simp [hCv, gEvalCond]) s0 s1 s2 s3 hasFalse h0 h1 h2 h3 hF hTree
                | geBit j =>
                  rw [hCv] at hTree
                  rcases j with _ | _ | _ | _ | j
                  · simp only [Bool.and_eq_true] at hTree
                    cases hg : ge 0 with
                    | true => exact hGoalRewrite true (by simp [hCv, gEvalCond, hg]) true s1 s2 s3 hasFalse (fun _ => hg) h1 h2 h3 hF hTree.1
                    | false => exact hGoalRewrite false (by simp [hCv, gEvalCond, hg]) s0 s1 s2 s3 true h0 h1 h2 h3 (fun _ => hNeOf 0 hg) hTree.2
                  · simp only [Bool.and_eq_true] at hTree
                    cases hg : ge 1 with
                    | true => exact hGoalRewrite true (by simp [hCv, gEvalCond, hg]) s0 true s2 s3 hasFalse h0 (fun _ => hg) h2 h3 hF hTree.1
                    | false => exact hGoalRewrite false (by simp [hCv, gEvalCond, hg]) s0 s1 s2 s3 true h0 h1 h2 h3 (fun _ => hNeOf 1 hg) hTree.2
                  · simp only [Bool.and_eq_true] at hTree
                    cases hg : ge 2 with
                    | true => exact hGoalRewrite true (by simp [hCv, gEvalCond, hg]) s0 s1 true s3 hasFalse h0 h1 (fun _ => hg) h3 hF hTree.1
                    | false => exact hGoalRewrite false (by simp [hCv, gEvalCond, hg]) s0 s1 s2 s3 true h0 h1 h2 h3 (fun _ => hNeOf 2 hg) hTree.2
                  · simp only [Bool.and_eq_true] at hTree
                    cases hg : ge 3 with
                    | true => exact hGoalRewrite true (by simp [hCv, gEvalCond, hg]) s0 s1 s2 true hasFalse h0 h1 h2 (fun _ => hg) hF hTree.1
                    | false => exact hGoalRewrite false (by simp [hCv, gEvalCond, hg]) s0 s1 s2 s3 true h0 h1 h2 h3 (fun _ => hNeOf 3 hg) hTree.2
                  · cases hTree
                | notGeBit j =>
                  rw [hCv] at hTree
                  rcases j with _ | _ | _ | _ | j
                  · simp only [Bool.and_eq_true] at hTree
                    cases hg : ge 0 with
                    | false => exact hGoalRewrite true (by simp [hCv, gEvalCond, hg]) s0 s1 s2 s3 true h0 h1 h2 h3 (fun _ => hNeOf 0 hg) hTree.1
                    | true => exact hGoalRewrite false (by simp [hCv, gEvalCond, hg]) true s1 s2 s3 hasFalse (fun _ => hg) h1 h2 h3 hF hTree.2
                  · simp only [Bool.and_eq_true] at hTree
                    cases hg : ge 1 with
                    | false => exact hGoalRewrite true (by simp [hCv, gEvalCond, hg]) s0 s1 s2 s3 true h0 h1 h2 h3 (fun _ => hNeOf 1 hg) hTree.1
                    | true => exact hGoalRewrite false (by simp [hCv, gEvalCond, hg]) s0 true s2 s3 hasFalse h0 (fun _ => hg) h2 h3 hF hTree.2
                  · simp only [Bool.and_eq_true] at hTree
                    cases hg : ge 2 with
                    | false => exact hGoalRewrite true (by simp [hCv, gEvalCond, hg]) s0 s1 s2 s3 true h0 h1 h2 h3 (fun _ => hNeOf 2 hg) hTree.1
                    | true => exact hGoalRewrite false (by simp [hCv, gEvalCond, hg]) s0 s1 true s3 hasFalse h0 h1 (fun _ => hg) h3 hF hTree.2
                  · simp only [Bool.and_eq_true] at hTree
                    cases hg : ge 3 with
                    | false => exact hGoalRewrite true (by simp [hCv, gEvalCond, hg]) s0 s1 s2 s3 true h0 h1 h2 h3 (fun _ => hNeOf 3 hg) hTree.1
                    | true => exact hGoalRewrite false (by simp [hCv, gEvalCond, hg]) s0 s1 s2 true hasFalse h0 h1 h2 (fun _ => hg) hF hTree.2
                  · cases hTree
                | _ => rw [hCv] at hTree; cases hTree
              | _ => rw [hTm] at hTree; cases hTree

private theorem gGeFromMask_ne_all (m : Nat) (hm : m < 15) : gGeFromMask m ≠ gGeAll := by
  interval_cases m <;> intro h <;> first
    | exact absurd (congrFun h 0) (by decide)
    | exact absurd (congrFun h 1) (by decide)
    | exact absurd (congrFun h 2) (by decide)
    | exact absurd (congrFun h 3) (by decide)

private theorem gCheckExit_of_tree {bid : BlockId} {sa : List GVal} {gm : GMem}
    {stOk : Nat → Bool} {stMap : Nat → Nat} (hAl : ∀ p ∈ gm, p.1 % 8 = 0)
    (hTree : gCheckExitTreeT kyberEncBlocksTree stOk stMap 20 bid sa (gTrieOfMem gm) false false false false false = true) :
    gCheckExit152 bid sa gm = true ∧ gCheckExit96All bid sa gm stOk stMap = true := by
  have hM := gTrieOfMem_equiv hAl
  constructor
  · have h152 := (gCheckExitTreeT_sound stOk stMap 20 bid sa false false false false false gGeAll hM
      (by simp) (by simp) (by simp) (by simp) (by simp) hTree).1 rfl
    dsimp only [gCheckExit152]
    cases hS : gSimChain mlkemV5KyberEnc_l1 gGeAll 152 20 bid sa gm with
    | none => rw [hS] at h152; exact False.elim h152
    | some p => rw [hS] at h152; simp [h152.1, h152.2]
  · refine List.all_eq_true.mpr fun m hm => ?_
    have hLt : m < 15 := List.mem_range.mp hm
    have h96 := (gCheckExitTreeT_sound stOk stMap 20 bid sa false false false false false (gGeFromMask m) hM
      (by simp) (by simp) (by simp) (by simp) (by simp) hTree).2 (gGeFromMask_ne_all m hLt)
    cases hS : gSimChain mlkemV5KyberEnc_l1 (gGeFromMask m) 96 20 bid sa gm with
    | none => rw [hS] at h96; exact False.elim h96
    | some p => rw [hS] at h96; simp [h96.1, h96.2.1, h96.2.2]

private theorem gExitTrees_all_ok :
    gCheckExitTreeT kyberEncBlocksTree gInitStOk gInitStMap 20 89 gB89Sargs (gTrieOfMem gB89Gm) false false false false false = true ∧
    gCheckExitTreeT kyberEncBlocksTree gRefillStOk gRefillStMap 20 148 gB148Sargs (gTrieOfMem gB148Gm) false false false false false = true :=
  have hAll : (let bt := kyberEncBlocksTree
      gCheckExitTreeT bt gInitStOk gInitStMap 20 89 gB89Sargs (gTrieOfMem gB89Gm) false false false false false &&
      gCheckExitTreeT bt gRefillStOk gRefillStMap 20 148 gB148Sargs (gTrieOfMem gB148Gm) false false false false false) = true := by
    decide +kernel
  by
    dsimp only [] at hAll
    simp only [Bool.and_eq_true] at hAll
    exact hAll

private theorem gB89_exitTree_ok :
    gCheckExitTreeT kyberEncBlocksTree gInitStOk gInitStMap 20 89 gB89Sargs (gTrieOfMem gB89Gm) false false false false false = true :=
  gExitTrees_all_ok.1

private theorem gB148_exitTree_ok :
    gCheckExitTreeT kyberEncBlocksTree gRefillStOk gRefillStMap 20 148 gB148Sargs (gTrieOfMem gB148Gm) false false false false false = true :=
  gExitTrees_all_ok.2

private theorem gB89_nocnt_ok : (gB89Sargs.all gValNoCnt && (gB89Gm.filter fun p => Nat.blt p.1 2608).all (fun p => g64NoCnt p.2)) = true := by decide +kernel
private theorem gB89_exit152_ok : gCheckExit152 89 gB89Sargs gB89Gm = true :=
  (gCheckExit_of_tree gB89Gm_align gB89_exitTree_ok).1
private theorem gB89_exit96_ok : gCheckExit96All 89 gB89Sargs gB89Gm gInitStOk gInitStMap = true :=
  (gCheckExit_of_tree gB89Gm_align gB89_exitTree_ok).2
private theorem gB148_nocnt_ok : (gB148Sargs.all gValNoCnt && (gB148Gm.filter fun p => Nat.blt p.1 2608).all (fun p => g64NoCnt p.2)) = true := by decide +kernel
private theorem gB148_exit152_ok : gCheckExit152 148 gB148Sargs gB148Gm = true :=
  (gCheckExit_of_tree gB148Gm_align gB148_exitTree_ok).1
private theorem gB148_exit96_ok : gCheckExit96All 148 gB148Sargs gB148Gm gRefillStOk gRefillStMap = true :=
  (gCheckExit_of_tree gB148Gm_align gB148_exitTree_ok).2

private def initRowCtx (pl : LinkPlacement) (ab0 : BitVec 64) (pkBs : List (BitVec 8)) (row : Nat) : GCtx where
  ab0 := ab0; rcBase := pl.atomAddr keccakRcAtom.id; row := row; rhoW := rowRhoW pkBs
  states := fun
    | 0 => keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 0) | 1 => keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 1)
    | 2 => keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 2) | 3 => keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 3)
    | 4 => keccakPermuteN 1 (keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 0)) | 5 => keccakPermuteN 1 (keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 1))
    | 6 => keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 0)) | 7 => keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 1))
    | 8 => keccakPermuteN 1 (keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 2)) | 9 => keccakPermuteN 1 (keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 3))
    | 10 => keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 2)) | 11 => keccakPermuteN 2 (keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 3))
    | _ => keccakZeroState
  cnts := fun _ => 0

private def b96Ctx (pl : LinkPlacement) (ab0 : BitVec 64) (pkBs : List (BitVec 8)) (row extra : Nat) (cnts : Fin 4 → Nat) : GCtx where
  ab0 := ab0; rcBase := pl.atomAddr keccakRcAtom.id; row := row; rhoW := rowRhoW pkBs
  states := fun
    | 0 => keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 0)) | 1 => keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 1))
    | 2 => keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 2)) | 3 => keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 3))
    | 4 => keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 0)) | 5 => keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 1))
    | 6 => keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 2)) | 7 => keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 (rowSeed pkBs row 3))
    | _ => keccakZeroState
  cnts := fun j => if h : j < 4 then cnts ⟨j, h⟩ else 0

private theorem gVals_get_i64 {ctx : GCtx} {svs : List GVal} {vs : List Val}
    (hM : List.Forall₂ (GVal.Matches ctx) svs vs) {i : Nat} {e : G64} (hi : svs[i]? = some (.i64 e)) :
    vs[i]? = some (.int .w64 (e.eval ctx)) := by
  have hLt : i < svs.length := by by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
  have hLtV : i < vs.length := by rw [← hM.length_eq]; exact hLt
  rw [List.getElem?_eq_getElem hLt, Option.some.injEq] at hi
  rw [List.getElem?_eq_getElem hLtV, Option.some.injEq]
  have hEl : svs[i].Matches ctx vs[i] := forall₂_getElem_of hM i hLt hLtV
  rw [hi] at hEl; exact gM_i64 hEl

private theorem wpRowInit_to_b89 {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {jump : BlockId → List Val → SepProp}
    (hStepJ : ∀ b vs, wpPStep (kyberEncDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    {pkBs stack : List (BitVec 8)} {row : Nat} {F : SepProp} (hpk : pkBs.length = 1568) (hRow : row < 4)
    (hInv232 : RowStackInv232 (ab 0) (decodeW128 ((pkBs.drop 1536).take 16)) (decodeW128 ((pkBs.drop 1552).take 16)) stack)
    (hCont : ∀ (args89 : List Val) (stack' : List (BitVec 8)) (cnts' : Fin 4 → Nat),
      (∀ j : Fin 4, RejCountInv (parseRej12Candidates (shake128FirstBlocks (rowSeed pkBs row j.val) 3)).length (cnts' j)) →
      (∀ j : Fin 4, cnts' j ≤ 271) →
      List.Forall₂ (GVal.Matches { initRowCtx pl (ab 0) pkBs row with cnts := fun j => if h : j < 4 then cnts' ⟨j, h⟩ else 0 }) gB89Sargs args89 →
      GMemMatches { initRowCtx pl (ab 0) pkBs row with cnts := fun j => if h : j < 4 then cnts' ⟨j, h⟩ else 0 } gB89Gm stack' →
      (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full stack' ∗ F) ⊢ jump 89 args89) :
    (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full stack ∗ F) ⊢ jump 13 (kyberDivB13Args pl (ab 0) row) := by
  let ctx := initRowCtx pl (ab 0) pkBs row
  obtain ⟨gm27, hRun1, hSub27⟩ :=
    gCheckPipeMidResT_extract gB27Gm_align (gRunPipeT_sound gGe0 gInitSteps1 13 gB13Sargs (gTrieOfMem_equiv gInitRowGm_align)) gInitPipe1_ok
  obtain ⟨gm42, hRun2, hSub42⟩ :=
    gCheckPipeMidResT_extract gB42Gm_align (gRunPipeT_sound gGe0 gInitSteps2 27 gB27Sargs (gTrieOfMem_equiv gB27Gm_align)) gInitPipe2_ok
  obtain ⟨gm51, hRun3, hBufOk, hSub89⟩ :=
    gCheckInitPipeResT_extract (gRunPipeT_sound gGe0 gInitSteps3 42 gB42Sargs (gTrieOfMem_equiv gB42Gm_align)) gInitPipe3_ok
  have hK1In := k1InLanes_eval (ctx := ctx) (pkBs := pkBs) hRow (fun _ _ => rfl)
  have hK2In := k2InLanes_eval (ctx := ctx) (pkBs := pkBs) hRow (fun _ _ => rfl)
  refine wpGPipe_sound (ctx := ctx) (ge := gGe0) rfl rfl (fun _ => Nat.zero_le _) (fun _ => rfl) hStepJ
    (fun bid exitBid kIdx st0 st1 hMem => by
      simp only [gInitSteps1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at hMem
      rcases hMem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨_, _, kdivK1_ok, hK1In.1, hK1In.2, keccakAbsorb_rowSeed_eq hpk hRow (by decide), keccakAbsorb_rowSeed_eq hpk hRow (by decide)⟩
      · exact ⟨_, _, kdivK2_ok, hK2In.1, hK2In.2, keccakAbsorb_rowSeed_eq hpk hRow (by decide), keccakAbsorb_rowSeed_eq hpk hRow (by decide)⟩
      · exact ⟨ctx.states 0, ctx.states 1, kdivK3_ok, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩)
    hRun1 (gB13Sargs_matches ctx pl (ab 0) row rfl rfl rfl) (gMemMatches_initRowGm (fun _ _ => rfl) hInv232) fun a27 st27 hA27 hM27 =>
    wpGPipe_sound (ctx := ctx) (ge := gGe0) rfl rfl (fun _ => Nat.zero_le _) (fun _ => rfl) hStepJ
      (fun bid exitBid kIdx st0 st1 hMem => by
        simp only [gInitSteps2, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at hMem
        rcases hMem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨ctx.states 4, ctx.states 5, kdivK4_ok, fun _ _ => rfl, fun _ _ => rfl, keccakPermuteN_succ_right 1 _, keccakPermuteN_succ_right 1 _⟩
        · exact ⟨ctx.states 2, ctx.states 3, kdivK5_ok, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
        · exact ⟨ctx.states 8, ctx.states 9, kdivK6_ok, fun _ _ => rfl, fun _ _ => rfl, keccakPermuteN_succ_right 1 _, keccakPermuteN_succ_right 1 _⟩)
      hRun2 hA27 (gMemMatches_of_sub hSub27 hM27) fun a42 st42 hA42 hM42 =>
      wpGPipe_sound (ctx := ctx) (ge := gGe0) rfl rfl (fun _ => Nat.zero_le _) (fun _ => rfl) hStepJ
        (fun _ _ _ _ _ hMem => by simp only [gInitSteps3, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hMem)
        hRun3 hA42 (gMemMatches_of_sub hSub42 hM42) fun a51 st51 hA51 hM51 => ?_
  have hALen : a51.length = 27 := by rw [← hA51.length_eq]; rfl
  rcases hA51 with _ | ⟨hM0, _ | ⟨hM1, _ | ⟨hM2, hMRest⟩⟩⟩; rename_i v0 v1 v2 vrest
  have hv1 : v1 = .int .w64 0#64 := by simpa [G64.eval, ctx, initRowCtx] using gM_i64 hM1
  have hv2 : v2 = .int .w64 (ab 0 + 28907#64) := by simpa [G64.eval, ctx, initRowCtx] using gM_i64 hM2
  subst hv1; subst hv2
  have hBufAll := List.all_eq_true.mp hBufOk
  have hCnts0Mem : ∀ j : Fin 4, (st51.drop (24768 + 8 * j.val)).take 8 = leBytes64 (BitVec.ofNat 64 0) := fun j => by
    have hj := hBufAll j.val (List.mem_range.mpr j.isLt); simp only [Bool.and_eq_true, beq_iff_eq] at hj
    exact (hM51.2 _ (gLookup8_mem hj.1)).2.2
  have hShake504 : ∀ j : Fin 4, (st51.drop (28896 + 504 * j.val)).take 504 = shake128FirstBlocks (rowSeed pkBs row j.val) 3 := fun j => by
    have hj := hBufAll j.val (List.mem_range.mpr j.isLt); simp only [Bool.and_eq_true, beq_iff_eq] at hj
    have hBlks := List.all_eq_true.mp hj.2
    have hBlkEq : ∀ blk < 3, (st51.drop (28896 + 504 * j.val + 168 * blk)).take 168 = shake128BlockAt (rowSeed pkBs row j.val) blk := fun blk hblk =>
      keccakExtractRate_21_of_words (by rw [List.length_take, List.length_drop, hM51.1]; omega) fun k hk => by
        have hSl := (hM51.2 _ (gLookup8_mem (beq_iff_eq.mp (List.all_eq_true.mp (hBlks blk (List.mem_range.mpr hblk)) k (List.mem_range.mpr hk))))).2.2
        rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
        simp only [G64.eval] at hSl; rcases j with ⟨jv, hjv⟩; interval_cases jv <;> interval_cases blk <;> exact hSl
    have hSplit3 : (st51.drop (28896 + 504 * j.val)).take 504 =
        (st51.drop (28896 + 504 * j.val)).take 168 ++ (st51.drop (28896 + 504 * j.val + 168)).take 168 ++ (st51.drop (28896 + 504 * j.val + 336)).take 168 := by
      have hA := List.take_append_drop 336 ((st51.drop (28896 + 504 * j.val)).take 504)
      have hB := List.take_append_drop 168 ((st51.drop (28896 + 504 * j.val)).take 336)
      rw [List.take_take, Nat.min_eq_left (by decide), List.drop_take, List.drop_drop] at hA hB; rw [← hA, ← hB]
    rw [hSplit3, shake128FirstBlocks_three, ← hBlkEq 0 (by decide), ← hBlkEq 1 (by decide), ← hBlkEq 2 (by decide)]; simp
  refine AtomSep.Entails.trans (Q := ptsTo (ab 0) .full st51 ∗ (RODataAtomLoaded keccakRcAtom pl ∗ F)) (by sep_perm) ?_
  refine wpRejLoop1_sound hStepJ (by simp at hALen; omega)
    (gVals_get_i64 hMRest (i := 0) (e := .ptr 2608) rfl) (gVals_get_i64 hMRest (i := 8) (e := .ptr 24768) rfl)
    (gVals_get_i64 hMRest (i := 12) (e := .const 544#64) rfl)
    hM51.1 (fun _ => by decide) hCnts0Mem fun st89 hLen89 hTakeLo _ _ hCnts89 => ?_
  let cnts' : Fin 4 → Nat := fun j => rejCountFold (shake128FirstBlocks (rowSeed pkBs row j.val) 3) 21 0
  have hInvC : ∀ j : Fin 4, RejCountInv (parseRej12Candidates (shake128FirstBlocks (rowSeed pkBs row j.val) 3)).length (cnts' j) := fun j => by
    have hL : (shake128FirstBlocks (rowSeed pkBs row j.val) 3).length = 24 * 21 := by rw [shake128FirstBlocks_length]
    have hF := rejCountInv_fold (shake128FirstBlocks (rowSeed pkBs row j.val) 3) 21 0 0 rejCountInv_zero (by omega)
    rwa [Nat.zero_add, ← hL, List.take_length] at hF
  have hNoCntBoth := (Bool.and_eq_true _ _).mp gB89_nocnt_ok
  refine AtomSep.Entails.trans (Q := RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st89 ∗ F) (by sep_perm) ?_
  exact hCont (v0 :: vrest) st89 cnts' hInvC (fun j => (hInvC j).1) (gValsNoCnt_matches hNoCntBoth.1 (.cons hM0 hMRest))
    (gMemMatches_afterRej_sub hSub89 hNoCntBoth.2 hM51 hLen89 hTakeLo fun j => by simpa [j.isLt, cnts', hShake504 j] using hCnts89 j)

private theorem wpRefillStep_step1 {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {jump : BlockId → List Val → SepProp}
    (hStepJ : ∀ b vs, wpPStep (kyberEncDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    {pkBs stack : List (BitVec 8)} {row extra : Nat} {cnts : Fin 4 → Nat} {args96 : List Val} {F : SepProp}
    (hCntInv : ∀ j : Fin 4, RejCountInv (parseRej12Candidates (shake128FirstBlocks (rowSeed pkBs row j.val) (extra + 3))).length (cnts j))
    (hCntLe256 : ∀ j : Fin 4, cnts j ≤ 256)
    (hArgs96 : List.Forall₂ (GVal.Matches (b96Ctx pl (ab 0) pkBs row extra cnts)) gB96Sargs args96)
    (hMem96 : GMemMatches (b96Ctx pl (ab 0) pkBs row extra cnts) gB96Gm stack)
    (hCont : ∀ (args148 : List Val) (stack' : List (BitVec 8)) (cnts' : Fin 4 → Nat),
      (∀ j : Fin 4, RejCountInv (parseRej12Candidates (shake128FirstBlocks (rowSeed pkBs row j.val) (extra + 4))).length (cnts' j)) →
      (∀ j : Fin 4, cnts' j ≤ 271) →
      List.Forall₂ (GVal.Matches { b96Ctx pl (ab 0) pkBs row extra cnts with cnts := fun j => if h : j < 4 then cnts' ⟨j, h⟩ else 0 }) gB148Sargs args148 →
      GMemMatches { b96Ctx pl (ab 0) pkBs row extra cnts with cnts := fun j => if h : j < 4 then cnts' ⟨j, h⟩ else 0 } gB148Gm stack' →
      (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full stack' ∗ F) ⊢ jump 148 args148) :
    (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full stack ∗ F) ⊢ wpPStep (kyberEncDivEnvCtx pl) ab jump 96 args96 := by
  let ctx := b96Ctx pl (ab 0) pkBs row extra cnts
  let ge : Fin 4 → Bool := fun j => decide (256 ≤ ctx.cnts j.val)
  have hCntBnd : ∀ j : Fin 4, ctx.cnts j.val ≤ 271 := fun j => by simp only [ctx, b96Ctx, j.isLt, ↓reduceDIte, Fin.eta]; have := hCntLe256 j; omega
  obtain ⟨sa97, gm97, gm110, hS97, hRun, hBufOk, hSub148⟩ :=
    gCheckRefillPipeResT_extract (gSimChainNoGeT_sound mlkemV5KyberEnc_l1 97 5 96 gB96Sargs (gTrieOfMem_equiv gB96Gm_align)) gRefillPipe_ok
  refine AtomSep.Entails.trans (Q := ptsTo (ab 0) .full stack ∗ (RODataAtomLoaded keccakRcAtom pl ∗ F)) (by sep_perm) ?_
  refine gSimChain_step1_sound pl ab ctx ge rfl hCntBnd (fun _ => rfl) hStepJ (by decide) (gSimChainNoGe_eq _ _ ge hS97) hArgs96 hMem96 fun a1 st1 hA1 hM1 => ?_
  refine AtomSep.Entails.trans (Q := RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st1 ∗ F) (by sep_perm) ?_
  refine wpGPipe_sound (steps := gRefillSteps) (ctx := ctx) (ge := ge) rfl rfl hCntBnd (fun _ => rfl) hStepJ
    (fun bid exitBid kIdx st0 st1 hMem => by
      simp only [gRefillSteps, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at hMem
      rcases hMem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨ctx.states 0, ctx.states 1, kdivK7_ok, fun _ _ => rfl, fun _ _ => rfl, keccakPermuteN_succ_right (extra + 2) _, keccakPermuteN_succ_right (extra + 2) _⟩
      · exact ⟨ctx.states 2, ctx.states 3, kdivK8_ok, fun _ _ => rfl, fun _ _ => rfl, keccakPermuteN_succ_right (extra + 2) _, keccakPermuteN_succ_right (extra + 2) _⟩)
    (by rw [gRunPipe_noGe_eq ge gRefillSteps 97 sa97 gm97 rfl]; exact hRun) hA1 hM1 fun a110 st110 hA110 hM110 => ?_
  have hALen : a110.length = 28 := by rw [← hA110.length_eq]; rfl
  rcases hA110 with _ | ⟨hM0, _ | ⟨hM1, _ | ⟨hM2, hMRest⟩⟩⟩; rename_i v0 v1 v2 vrest
  have hv1 : v1 = .int .w64 (ab 0 + 26827#64) := by simpa [G64.eval, ctx, b96Ctx] using gM_i64 hM1
  have hv2 : v2 = .int .w64 0#64 := by simpa [G64.eval, ctx, b96Ctx] using gM_i64 hM2
  subst hv1; subst hv2
  have hBufAll := List.all_eq_true.mp hBufOk
  have hCntsMem : ∀ j : Fin 4, (st110.drop (24768 + 8 * j.val)).take 8 = leBytes64 (BitVec.ofNat 64 (cnts j)) := fun j => by
    have hj := hBufAll j.val (List.mem_range.mpr j.isLt); simp only [Bool.and_eq_true, beq_iff_eq] at hj
    simpa [G64.eval, ctx, b96Ctx, j.isLt] using (hM110.2 _ (gLookup8_mem hj.1)).2.2
  have hShake168 : ∀ j : Fin 4, (st110.drop (26816 + 168 * j.val)).take 168 = shake128BlockAt (rowSeed pkBs row j.val) (extra + 3) := fun j => by
    have hj := hBufAll j.val (List.mem_range.mpr j.isLt); simp only [Bool.and_eq_true, beq_iff_eq] at hj
    refine keccakExtractRate_21_of_words (by rw [List.length_take, List.length_drop, hM110.1]; omega) fun k hk => ?_
    have hSl := (hM110.2 _ (gLookup8_mem (beq_iff_eq.mp (List.all_eq_true.mp hj.2 k (List.mem_range.mpr hk))))).2.2
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
    have hStEq : ctx.states (4 + j.val) = keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 (rowSeed pkBs row j.val)) := by
      rcases j with ⟨jv, hjv⟩; interval_cases jv <;> rfl
    simpa [G64.eval, hStEq] using hSl
  refine AtomSep.Entails.trans (Q := ptsTo (ab 0) .full st110 ∗ (RODataAtomLoaded keccakRcAtom pl ∗ F)) (by sep_perm) ?_
  refine wpRejLoop2_sound hStepJ (by simp at hALen; omega)
    (gVals_get_i64 hMRest (i := 0) (e := .ptr 2608) rfl) (gVals_get_i64 hMRest (i := 7) (e := .ptr 24768) rfl)
    (gVals_get_i64 hMRest (i := 11) (e := .const 544#64) rfl)
    hM110.1 hCntLe256 hCntsMem fun st148 hLen148 hTakeLo _ _ hCnts148 => ?_
  let cnts' : Fin 4 → Nat := fun j => rejCountFold (shake128BlockAt (rowSeed pkBs row j.val) (extra + 3)) 7 (cnts j)
  have hInvC : ∀ j : Fin 4, RejCountInv (parseRej12Candidates (shake128FirstBlocks (rowSeed pkBs row j.val) (extra + 4))).length (cnts' j) := fun j => by
    have hL : (shake128BlockAt (rowSeed pkBs row j.val) (extra + 3)).length = 168 := shake128BlockAt_length _ _
    have hFold := rejCountInv_fold (shake128BlockAt (rowSeed pkBs row j.val) (extra + 3)) 7 _ (cnts j) (hCntInv j) (by omega)
    rw [show (24 : Nat) * 7 = 168 by decide, List.take_of_length_le (by omega)] at hFold
    rwa [show extra + 4 = (extra + 3) + 1 by omega, parseRej12Candidates_shake128FirstBlocks_succ, List.length_append]
  have hNoCntBoth := (Bool.and_eq_true _ _).mp gB148_nocnt_ok
  refine AtomSep.Entails.trans (Q := RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st148 ∗ F) (by sep_perm) ?_
  exact hCont (v0 :: vrest) st148 cnts' hInvC (fun j => (hInvC j).1) (gValsNoCnt_matches hNoCntBoth.1 (.cons hM0 hMRest))
    (gMemMatches_afterRej_sub hSub148 hNoCntBoth.2 hM110 hLen148 hTakeLo fun j => by simpa [j.isLt, cnts', hShake168 j] using hCnts148 j)

private theorem wpExitToB152 {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {jump : BlockId → List Val → SepProp}
    (hStepJ : ∀ b vs, wpPStep (kyberEncDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    {pkBs : List (BitVec 8)} {row : Nat} {bid : BlockId} {sa : List GVal} {gm : GMem}
    {ctxBase : GCtx} {cnts' : Fin 4 → Nat} {args : List Val} {st : List (BitVec 8)}
    (hAb : ctxBase.ab0 = ab 0) (hRc : ctxBase.rcBase = pl.atomAddr keccakRcAtom.id)
    (hRow : ctxBase.row = row) (hRho : ctxBase.rhoW = rowRhoW pkBs)
    (hChk : gCheckExit152 bid sa gm = true) (hAll : (fun j : Fin 4 => decide (256 ≤ cnts' j)) = gGeAll)
    (hBnd : ∀ j : Fin 4, cnts' j ≤ 271)
    (hA : List.Forall₂ (GVal.Matches { ctxBase with cnts := fun j => if h : j < 4 then cnts' ⟨j, h⟩ else 0 }) sa args)
    (hM : GMemMatches { ctxBase with cnts := fun j => if h : j < 4 then cnts' ⟨j, h⟩ else 0 } gm st)
    (hCont : ∀ st152, RowStackInv232 (ab 0) (decodeW128 ((pkBs.drop 1536).take 16)) (decodeW128 ((pkBs.drop 1552).take 16)) st152 →
      (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st152) ⊢ jump 152 (kyberDivB152Args pl (ab 0) row)) :
    (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st ∗ emp) ⊢ jump bid args := by
  unfold gCheckExit152 at hChk
  cases hSim : gSimChain mlkemV5KyberEnc_l1 gGeAll 152 20 bid sa gm with
  | none => rw [hSim] at hChk; cases hChk
  | some res =>
    rcases res with ⟨sa152, gm152⟩; rw [hSim] at hChk; simp only [Bool.and_eq_true, beq_iff_eq] at hChk
    rw [← hAll] at hSim
    let ctx' : GCtx := { ctxBase with cnts := fun j => if h : j < 4 then cnts' ⟨j, h⟩ else 0 }
    refine AtomSep.Entails.trans (Q := ptsTo (ab 0) .full st ∗ (RODataAtomLoaded keccakRcAtom pl ∗ emp)) (by sep_perm) ?_
    refine gSimChain_sound pl ab ctx' (fun j => decide (256 ≤ cnts' j)) hAb.symm (fun j => by simp [ctx', j.isLt]; exact hBnd j)
      (fun j => by simp [ctx', j.isLt]) hStepJ hSim hA hM fun args152 st152 hA152 hM152 => ?_
    rw [hChk.1] at hA152
    rw [kyberDivB152Args_of_matches ctx' pl (ab 0) row hAb hRc hRow hA152]
    refine AtomSep.Entails.trans (Q := RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st152) (by rw [sepConj_emp]; sep_perm) ?_
    exact hCont st152 (by simpa [ctx', hAb] using rowStackInv232_of_gMemMatches (ctx := ctx') (pkBs := pkBs) (by simp [ctx', hRho]) hChk.2 hM152)

private theorem wpExitToB96 {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {jump : BlockId → List Val → SepProp}
    (hStepJ : ∀ b vs, wpPStep (kyberEncDivEnvCtx pl) ab jump b vs ⊢ jump b vs)
    {pkBs : List (BitVec 8)} {row nextExtra m : Nat} {bid : BlockId} {sa : List GVal} {gm : GMem}
    {stOk : Nat → Bool} {stMap : Nat → Nat} {ctxBase : GCtx} {cnts' : Fin 4 → Nat} {args : List Val} {st : List (BitVec 8)}
    (hAb : ctxBase.ab0 = ab 0) (hRc : ctxBase.rcBase = pl.atomAddr keccakRcAtom.id)
    (hRow : ctxBase.row = row) (hRho : ctxBase.rhoW = rowRhoW pkBs)
    (hStMap : ∀ s, stOk s = true → (b96Ctx pl (ab 0) pkBs row nextExtra (fun j => if 256 ≤ cnts' j then 256 else cnts' j)).states (stMap s) = ctxBase.states s)
    (hChkAll : gCheckExit96All bid sa gm stOk stMap = true)
    (hm15 : m < 15) (hGeM : (fun j : Fin 4 => decide (256 ≤ cnts' j)) = gGeFromMask m)
    (hInv' : ∀ j : Fin 4, RejCountInv (parseRej12Candidates (shake128FirstBlocks (rowSeed pkBs row j.val) (nextExtra + 3))).length (cnts' j))
    (hBnd : ∀ j : Fin 4, cnts' j ≤ 271)
    (hA : List.Forall₂ (GVal.Matches { ctxBase with cnts := fun j => if h : j < 4 then cnts' ⟨j, h⟩ else 0 }) sa args)
    (hM : GMemMatches { ctxBase with cnts := fun j => if h : j < 4 then cnts' ⟨j, h⟩ else 0 } gm st)
    (hCont : let clamped : Fin 4 → Nat := fun j => if 256 ≤ cnts' j then 256 else cnts' j
      ∀ args96 st96, (∃ j : Fin 4, clamped j < 256) →
        (∀ j : Fin 4, RejCountInv (parseRej12Candidates (shake128FirstBlocks (rowSeed pkBs row j.val) (nextExtra + 3))).length (clamped j)) →
        (∀ j : Fin 4, clamped j ≤ 256) →
        List.Forall₂ (GVal.Matches (b96Ctx pl (ab 0) pkBs row nextExtra clamped)) gB96Sargs args96 →
        GMemMatches (b96Ctx pl (ab 0) pkBs row nextExtra clamped) gB96Gm st96 →
        (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st96) ⊢ jump 96 args96) :
    (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st ∗ emp) ⊢ jump bid args := by
  have hChk := List.all_eq_true.mp hChkAll m (List.mem_range.mpr hm15)
  cases hSim : gSimChain mlkemV5KyberEnc_l1 (gGeFromMask m) 96 20 bid sa gm with
  | none => rw [hSim] at hChk; cases hChk
  | some res =>
    rcases res with ⟨sa96, gm96⟩; rw [hSim] at hChk; simp only [Bool.and_eq_true, beq_iff_eq] at hChk
    obtain ⟨⟨hSaRem, hSaEq⟩, hGmSub⟩ := hChk; rw [← hGeM] at hSim
    let ctx' : GCtx := { ctxBase with cnts := fun j => if h : j < 4 then cnts' ⟨j, h⟩ else 0 }
    refine AtomSep.Entails.trans (Q := ptsTo (ab 0) .full st ∗ (RODataAtomLoaded keccakRcAtom pl ∗ emp)) (by sep_perm) ?_
    refine gSimChain_sound pl ab ctx' (fun j => decide (256 ≤ cnts' j)) hAb.symm (fun j => by simp [ctx', j.isLt]; exact hBnd j)
      (fun j => by simp [ctx', j.isLt]) hStepJ hSim hA hM fun args96 st96 hA96 hM96 => ?_
    let clamped : Fin 4 → Nat := fun j => if 256 ≤ cnts' j then 256 else cnts' j
    let ctxNext := b96Ctx pl (ab 0) pkBs row nextExtra clamped
    have hCntMap : ∀ j, ctxNext.cnts j = if 256 ≤ ctx'.cnts j then 256 else ctx'.cnts j :=
      fun j => by by_cases hj : j < 4 <;> simp [ctxNext, ctx', b96Ctx, clamped, hj]
    have hExLt : ∃ j : Fin 4, clamped j < 256 := by
      by_contra hNo
      have hAll256 : ∀ j : Fin 4, 256 ≤ cnts' j := fun j => by
        by_contra hLt; exact hNo ⟨j, by simp [clamped, hLt]; omega⟩
      have hAllT : gGeFromMask m = gGeAll := by rw [← hGeM]; funext j; simp [gGeAll, hAll256 j]
      have hM15 : ∀ j : Fin 4, ((m >>> j.val) &&& 1) = 1 := fun j => by have := congrFun hAllT j; simpa [gGeFromMask, gGeAll] using this
      have h0 := hM15 0; have h1 := hM15 1; have h2 := hM15 2; have h3 := hM15 3; interval_cases m <;> simp at h0 h1 h2 h3
    refine AtomSep.Entails.trans (Q := RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st96) (by rw [sepConj_emp]; sep_perm) ?_
    exact hCont args96 st96 hExLt (fun j => rejCountInv_clamp (hInv' j)) (fun j => by dsimp only [clamped]; split <;> omega)
      (by rw [← hSaEq]; exact gRemapVals_matches (ctx := ctx') (ctx' := ctxNext) hAb.symm hRc.symm hRow.symm hRho.symm hStMap hCntMap hSaRem hA96)
      (gMemMatches_of_subRemap (ctx := ctx') (ctx' := ctxNext) hAb.symm hRc.symm hRow.symm hRho.symm hStMap hCntMap hGmSub hM96)

private def b96LoopInv (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (pkBs : List (BitVec 8)) (row : Nat) (args : List Val) : SepProp :=
  ∃ₛ extra : Nat, ∃ₛ cnts : Fin 4 → Nat, ∃ₛ stack : List (BitVec 8),
    ⌜(∀ j : Fin 4, RejCountInv (parseRej12Candidates (shake128FirstBlocks (rowSeed pkBs row j.val) (extra + 3))).length (cnts j)) ∧
     (∀ j : Fin 4, cnts j ≤ 256) ∧
     List.Forall₂ (GVal.Matches (b96Ctx pl (ab 0) pkBs row extra cnts)) gB96Sargs args ∧
     GMemMatches (b96Ctx pl (ab 0) pkBs row extra cnts) gB96Gm stack⌝ ∗
    RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full stack

private theorem b96LoopInv_intro {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {pkBs : List (BitVec 8)} {row extra : Nat}
    {cnts : Fin 4 → Nat} {args : List Val} {st : List (BitVec 8)}
    (hInv : ∀ j : Fin 4, RejCountInv (parseRej12Candidates (shake128FirstBlocks (rowSeed pkBs row j.val) (extra + 3))).length (cnts j))
    (hLe : ∀ j : Fin 4, cnts j ≤ 256)
    (hA : List.Forall₂ (GVal.Matches (b96Ctx pl (ab 0) pkBs row extra cnts)) gB96Sargs args)
    (hM : GMemMatches (b96Ctx pl (ab 0) pkBs row extra cnts) gB96Gm st) :
    (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st) ⊢ b96LoopInv pl ab pkBs row args := by
  unfold b96LoopInv
  refine AtomSep.Entails.trans ?_ (sepExists_intro _ extra)
  refine AtomSep.Entails.trans ?_ (sepExists_intro _ cnts)
  refine AtomSep.Entails.trans ?_ (sepExists_intro _ st)
  exact pure_sepConj_intro_left ⟨hInv, hLe, hA, hM⟩ (AtomSep.Entails.refl _)

private theorem kyberEncDiv_row_diverges_ok {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {pkBs stack : List (BitVec 8)} {row : Nat} (hpk : pkBs.length = 1568) (hRow : row < 4) (hDiv : ¬ RowTerminates pkBs row)
    (hInv232 : RowStackInv232 (ab 0) (decodeW128 ((pkBs.drop 1536).take 16)) (decodeW128 ((pkBs.drop 1552).take 16)) stack) :
    (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full stack) ⊢ wpP (kyberEncDivEnvCtx pl) ab 13 (kyberDivB13Args pl (ab 0) row) := by
  have hStepWP : ∀ b vs, wpPStep (kyberEncDivEnvCtx pl) ab (wpP (kyberEncDivEnvCtx pl) ab) b vs ⊢ wpP (kyberEncDivEnvCtx pl) ab b vs :=
    fun b vs => wpBlockPartial_fold arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } mlkemV5KyberEnc_l1 ab _ _ _ b vs
  have hLoop : ∀ args, b96LoopInv pl ab pkBs row args ⊢ wpP (kyberEncDivEnvCtx pl) ab 96 args :=
    wpBlockPartial_loop arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } mlkemV5KyberEnc_l1 ab _ _ _ 96 (b96LoopInv pl ab pkBs row) fun jump hInv _ hStepJ vs => by
      refine sepExists_elim fun extra => sepExists_elim fun cnts => sepExists_elim fun st => pure_sepConj_elim_left fun ⟨hCntInv, hCntLe, hA96, hM96⟩ => ?_
      refine AtomSep.Entails.trans (Q := RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st ∗ emp) (by rw [sepConj_emp]; exact AtomSep.Entails.refl _) ?_
      refine wpRefillStep_step1 hStepJ hCntInv hCntLe hA96 hM96 fun args148 st148 cnts' hInv' hBnd' hA148 hM148 => ?_
      rcases ge_eq_allTrue_or_mask (fun j : Fin 4 => decide (256 ≤ cnts' j)) with hAll | ⟨m, hm15, hGeM⟩
      · exact False.elim (hDiv fun j hj => ⟨extra + 1, by rw [show extra + 1 + 3 = extra + 4 by omega]; exact (hInv' ⟨j, hj⟩).2.1.mp (of_decide_eq_true (congrFun hAll ⟨j, hj⟩))⟩)
      · exact wpExitToB96 hStepJ (pkBs := pkBs) (row := row) (nextExtra := extra + 1) rfl rfl rfl rfl
          (fun s hOk => by simp only [gRefillStOk, Bool.or_eq_true, beq_iff_eq] at hOk; rcases hOk with ((rfl | rfl) | rfl) | rfl <;> rfl)
          gB148_exit96_ok hm15 hGeM (by simpa [Nat.add_assoc] using hInv') hBnd' hA148 hM148
          fun args96' st96' _ hInvN hLeN hA96N hM96N => AtomSep.Entails.trans (b96LoopInv_intro hInvN hLeN hA96N hM96N) (hInv args96')
  refine AtomSep.Entails.trans (Q := RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full stack ∗ emp) (by rw [sepConj_emp]; exact AtomSep.Entails.refl _) ?_
  refine wpRowInit_to_b89 hStepWP hpk hRow hInv232 fun args89 st89 cnts0 hInv0 hBnd0 hA89 hM89 => ?_
  rcases ge_eq_allTrue_or_mask (fun j : Fin 4 => decide (256 ≤ cnts0 j)) with hAll | ⟨m, hm15, hGeM⟩
  · exact False.elim (hDiv fun j hj => ⟨0, by simpa using (hInv0 ⟨j, hj⟩).2.1.mp (of_decide_eq_true (congrFun hAll ⟨j, hj⟩))⟩)
  · exact wpExitToB96 hStepWP (pkBs := pkBs) (row := row) (nextExtra := 0) rfl rfl rfl rfl
      (fun s hOk => by simp only [gInitStOk, Bool.or_eq_true, beq_iff_eq] at hOk; rcases hOk with ((rfl | rfl) | rfl) | rfl <;> rfl)
      gB89_exit96_ok hm15 hGeM hInv0 hBnd0 hA89 hM89
      fun args96 st96 _ hInvN hLeN hA96N hM96N => AtomSep.Entails.trans (b96LoopInv_intro hInvN hLeN hA96N hM96N) (hLoop args96)

private theorem kyberEncDiv_row_terminates_ok {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {pkBs stack : List (BitVec 8)} {row : Nat} (hpk : pkBs.length = 1568) (hRow : row < 4) (hTerm : RowTerminates pkBs row)
    (hInv232 : RowStackInv232 (ab 0) (decodeW128 ((pkBs.drop 1536).take 16)) (decodeW128 ((pkBs.drop 1552).take 16)) stack)
    (hCont : ∀ stack' : List (BitVec 8),
      RowStackInv232 (ab 0) (decodeW128 ((pkBs.drop 1536).take 16)) (decodeW128 ((pkBs.drop 1552).take 16)) stack' →
      (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full stack') ⊢ wpP (kyberEncDivEnvCtx pl) ab 152 (kyberDivB152Args pl (ab 0) row)) :
    (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full stack) ⊢ wpP (kyberEncDivEnvCtx pl) ab 13 (kyberDivB13Args pl (ab 0) row) := by
  have hStepWP : ∀ b vs, wpPStep (kyberEncDivEnvCtx pl) ab (wpP (kyberEncDivEnvCtx pl) ab) b vs ⊢ wpP (kyberEncDivEnvCtx pl) ab b vs :=
    fun b vs => wpBlockPartial_fold arm64V4Arch .erased (kyberEncDivEnvCtx pl) { tlsBase := 0#64 } mlkemV5KyberEnc_l1 ab _ _ _ b vs
  obtain ⟨W, hW⟩ := rowTerminates_budget hTerm
  have hFrom96 : ∀ (rem extra : Nat) (cnts : Fin 4 → Nat) (args96 : List Val) (st96 : List (BitVec 8)),
      extra + rem = W → (∃ j : Fin 4, cnts j < 256) →
      (∀ j : Fin 4, RejCountInv (parseRej12Candidates (shake128FirstBlocks (rowSeed pkBs row j.val) (extra + 3))).length (cnts j)) →
      (∀ j : Fin 4, cnts j ≤ 256) →
      List.Forall₂ (GVal.Matches (b96Ctx pl (ab 0) pkBs row extra cnts)) gB96Sargs args96 →
      GMemMatches (b96Ctx pl (ab 0) pkBs row extra cnts) gB96Gm st96 →
      (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st96) ⊢ wpP (kyberEncDivEnvCtx pl) ab 96 args96 := by
    intro rem; induction rem with
    | zero => intro extra cnts _ _ hSum ⟨j0, hj0⟩ hInv _ _ _; have hW0 := hW j0.val j0.isLt; rw [show W = extra by omega] at hW0; have := (hInv j0).2.1.mpr hW0; omega
    | succ rem' ih =>
      intro extra cnts args96 st96 hSum _ hInv hLe hA96 hM96
      refine AtomSep.Entails.trans (AtomSep.Entails.trans (Q := RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st96 ∗ emp) (by rw [sepConj_emp]; exact AtomSep.Entails.refl _) ?_) (hStepWP 96 args96)
      refine wpRefillStep_step1 hStepWP hInv hLe hA96 hM96 fun args148 st148 cnts' hInv' hBnd' hA148 hM148 => ?_
      rcases ge_eq_allTrue_or_mask (fun j : Fin 4 => decide (256 ≤ cnts' j)) with hAll | ⟨m, hm15, hGeM⟩
      · exact wpExitToB152 hStepWP (pkBs := pkBs) (row := row) rfl rfl rfl rfl gB148_exit152_ok hAll hBnd' hA148 hM148 hCont
      · exact wpExitToB96 hStepWP (pkBs := pkBs) (row := row) (nextExtra := extra + 1) rfl rfl rfl rfl
          (fun s hOk => by simp only [gRefillStOk, Bool.or_eq_true, beq_iff_eq] at hOk; rcases hOk with ((rfl | rfl) | rfl) | rfl <;> rfl)
          gB148_exit96_ok hm15 hGeM (by simpa [Nat.add_assoc] using hInv') hBnd' hA148 hM148
          fun args96' st96' hExLt hInvN hLeN hA96N hM96N => ih (extra + 1) _ args96' st96' (by omega) hExLt hInvN hLeN hA96N hM96N
  refine AtomSep.Entails.trans (Q := RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full stack ∗ emp) (by rw [sepConj_emp]; exact AtomSep.Entails.refl _) ?_
  refine wpRowInit_to_b89 hStepWP hpk hRow hInv232 fun args89 st89 cnts0 hInv0 hBnd0 hA89 hM89 => ?_
  rcases ge_eq_allTrue_or_mask (fun j : Fin 4 => decide (256 ≤ cnts0 j)) with hAll | ⟨m, hm15, hGeM⟩
  · exact wpExitToB152 hStepWP (pkBs := pkBs) (row := row) rfl rfl rfl rfl gB89_exit152_ok hAll hBnd0 hA89 hM89 hCont
  · exact wpExitToB96 hStepWP (pkBs := pkBs) (row := row) (nextExtra := 0) rfl rfl rfl rfl
      (fun s hOk => by simp only [gInitStOk, Bool.or_eq_true, beq_iff_eq] at hOk; rcases hOk with ((rfl | rfl) | rfl) | rfl <;> rfl)
      gB89_exit96_ok hm15 hGeM hInv0 hBnd0 hA89 hM89
      fun args96 st96 hExLt hInvN hLeN hA96N hM96N => hFrom96 W 0 _ args96 st96 (by omega) hExLt hInvN hLeN hA96N hM96N

/-! ## Section 4: Top-Level Public Theorems (wired to `kyberEncDiv_wp_main`) -/

private theorem kyberEncDiv_wp_main {pl : LinkPlacement}
    (_hpl : Kyber1024Placement pl) (_hk : KeccakNeonContracts pl)
    {sretPtr pkPtr coinsPtr : BitVec 64} {dqPk dqCoins : Dfrac}
    {pkBs coinsBs : List (BitVec 8)}
    (hpk_len : pkBs.length = 1568) (hcoins_len : coinsBs.length = 32)
    (hdiv : ¬ Kyber1024EncapsTerminates pkBs)
    (ab : AllocaId → BitVec 64)
    (hAb : FrameChunksAbLayout mlkemV5KyberEnc_hints.frameSize mlkemV5KyberEnc_hints.chunks ab) :
    (Kyber1024LoadedCtx pl ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs ∗
      allocaRes mlkemV5KyberEnc_l1.allocas ab) ⊢
    wpP (kyberEncDivEnvCtx pl) ab 0 [.int .w64 sretPtr, .int .w64 pkPtr, .int .w64 coinsPtr] := by
  refine kyberEncDiv_phase1_to_b13_ok hpk_len hcoins_len ab hAb fun stack hInv232 => ?_
  refine AtomSep.Entails.trans (sepConj_mono_left _ (kyberCtx_keccakRc pl)) ?_
  obtain ⟨r₀, hr₀, hPrev, hDiv⟩ := exists_first_div_row hpk_len hdiv
  have hStepRow : ∀ (r : Nat) (st : List (BitVec 8)), r < 3 → RowTerminates pkBs r →
      RowStackInv232 (ab 0) (decodeW128 ((pkBs.drop 1536).take 16))
        (decodeW128 ((pkBs.drop 1552).take 16)) st →
      (∀ st', RowStackInv232 (ab 0) (decodeW128 ((pkBs.drop 1536).take 16))
          (decodeW128 ((pkBs.drop 1552).take 16)) st' →
        (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st') ⊢
          wpP (kyberEncDivEnvCtx pl) ab 13 (kyberDivB13Args pl (ab 0) (r + 1))) →
      (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st) ⊢
        wpP (kyberEncDivEnvCtx pl) ab 13 (kyberDivB13Args pl (ab 0) r) := by
    intro r st hr hTr hI hNext
    refine kyberEncDiv_row_terminates_ok hpk_len (by omega) hTr hI fun st152 hI152 => ?_
    refine AtomSep.Entails.trans (Q := ptsTo (ab 0) .full st152 ∗ RODataAtomLoaded keccakRcAtom pl) (by sep_perm) ?_
    refine kyberEncDiv_rowEpilogue_ok (by omega) hI152 fun st12 hI12 => ?_
    refine kyberEncDiv_b12_step_ok (by omega) hI12.1 ?_
    exact AtomSep.Entails.trans (Q := RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (ab 0) .full st12) (by sep_perm) (hNext st12 hI12)
  interval_cases r₀
  · exact kyberEncDiv_row_diverges_ok hpk_len (by decide) hDiv hInv232
  · refine hStepRow 0 stack (by decide) (hPrev 0 (by decide)) hInv232 fun st1 hI1 => ?_
    exact kyberEncDiv_row_diverges_ok hpk_len (by decide) hDiv hI1
  · refine hStepRow 0 stack (by decide) (hPrev 0 (by decide)) hInv232 fun st1 hI1 => ?_
    refine hStepRow 1 st1 (by decide) (hPrev 1 (by decide)) hI1 fun st2 hI2 => ?_
    exact kyberEncDiv_row_diverges_ok hpk_len (by decide) hDiv hI2
  · refine hStepRow 0 stack (by decide) (hPrev 0 (by decide)) hInv232 fun st1 hI1 => ?_
    refine hStepRow 1 st1 (by decide) (hPrev 1 (by decide)) hI1 fun st2 hI2 => ?_
    refine hStepRow 2 st2 (by decide) (hPrev 2 (by decide)) hI2 fun st3 hI3 => ?_
    exact kyberEncDiv_row_diverges_ok hpk_len (by decide) hDiv hI3

private theorem kyber1024_encaps_partial_execAt {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqPk dqCoins : Dfrac}
    {pkBs coinsBs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 34288 ≤ stackNeed)
    (hpk_len : pkBs.length = 1568) (hcoins_len : coinsBs.length = 32)
    (hdiv : ¬ Kyber1024EncapsTerminates pkBs) :
    (stopAllowedMon (partialStopMon (fun _ => False)) ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
       ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs ∗ ptsToUninit rb.x8 1600)) ⊢
      ExecAt (fun _ => False) (pl.symAddr kyberEncapsSym) := by
  rw [hpl.sym_kyber_encaps]
  have hk : KeccakNeonContracts pl := keccak_neon_holds hkeccak
  have hLower := kyberEncDiv_lowerSoundPartial hpl hk
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args =>
      ⌜args = [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1]⌝ ∗
        Kyber1024LoadedCtx pl ∗ ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs
    post := fun _ _ => ⌜False⌝
  }
  have hCallOk : AbiCallOk (fun _ => False) (pl.atomAddr kyberEncapsNeonAtom.id)
      (stopAllowedMon (partialStopMon (fun _ => False)) ∗ Kyber1024LoadedCtx pl)
      (V4CallSpec.toAbiSpec mlkemV5KyberEnc_cc 34288 v4Spec) .sysv := by
    refine abiCallOk_of_abiLowerSoundPartialMonNoTpidrWith hLower ?_
    intro args ab hAb
    dsimp only [v4Spec, wpFnPartial]
    change (stopAllowedMon (partialStopMon (fun _ => False)) ∗
      (⌜args = [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1]⌝ ∗
        Kyber1024LoadedCtx pl ∗ ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs) ∗
      allocaRes mlkemV5KyberEnc_l1.allocas ab) ⊢ wpP (kyberEncDivEnvCtx pl) ab 0 args
    refine AtomSep.Entails.trans (sep_drop_left _ _) ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hArgs => ?_
    subst hArgs
    simp only [sepConj_assoc]
    exact kyberEncDiv_wp_main hpl hk hpk_len hcoins_len hdiv ab hAb
  let ctxFull := stopAllowedMon (partialStopMon (fun _ => False)) ∗ Kyber1024LoadedCtx pl
  have hCtxCode : ctxFull ⊢ CodeAtomLoaded kyberEncapsAtom pl :=
    AtomSep.Entails.trans (sep_drop_left _ _) (kyberCtx_encaps_code pl)
  have hReachWrap : Reaches (fun _ => False) (pl.atomAddr kyberEncapsAtom.id)
      (ctxFull ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs ∗ ptsToUninit rb.x8 1600)
      (fun _ => ⌜False⌝) := by
    have h0 : Reaches (fun _ => False) (pl.atomAddr kyberEncapsAtom.id + 0#64)
        (ctxFull ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
          ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs ∗ ptsToUninit rb.x8 1600)
        (fun _ => ⌜False⌝) := by
      refine step_atom_pure_noReloc (atom := kyberEncapsAtom) (off := 0) (inst := .logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 1#5) .LSL 0)
        hCtxCode (by decide) (by decide) (by decide) (by decide) (by decide) rfl ?_
      simp only [applyOptPState, evalLogicalPure, shiftVal, shift64, AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readReg64,
        AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, Bool.false_eq_true, ↓reduceIte, BitVec.zero_or, Nat.zero_mod, BitVec.shiftLeft_zero]
      rw [show (pl.atomAddr kyberEncapsAtom.id + 0#64) + 4#64 = pl.atomAddr kyberEncapsAtom.id + 4#64 by bv_omega]
      refine step_atom_pure_noReloc (atom := kyberEncapsAtom) (off := 4) (inst := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 0#5) .LSL 0)
        hCtxCode (by decide) (by decide) (by decide) (by decide) (by decide) rfl ?_
      simp only [applyOptPState, evalLogicalPure, shiftVal, shift64, AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readReg64,
        AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, Bool.false_eq_true, ↓reduceIte, BitVec.zero_or, Nat.zero_mod, BitVec.shiftLeft_zero]
      rw [show (pl.atomAddr kyberEncapsAtom.id + 4#64) + 4#64 = pl.atomAddr kyberEncapsAtom.id + 8#64 by bv_omega]
      refine step_atom_pure_noReloc (atom := kyberEncapsAtom) (off := 8) (inst := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 8#5) .LSL 0)
        hCtxCode (by decide) (by decide) (by decide) (by decide) (by decide) rfl ?_
      simp only [applyOptPState, evalLogicalPure, shiftVal, shift64, AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readReg64,
        AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, Bool.false_eq_true, ↓reduceIte, BitVec.zero_or, Nat.zero_mod, BitVec.shiftLeft_zero]
      rw [show (pl.atomAddr kyberEncapsAtom.id + 8#64) + 4#64 = pl.atomAddr kyberEncapsAtom.id + 12#64 by bv_omega]
      let rb1 : MachineRegs := { rb with x0 := rb.x8, x1 := rb.x0, x2 := rb.x1 }
      rw [show ((rb.writeGpr 2#5 (rb.readGpr 1#5)).writeGpr 1#5 ((rb.writeGpr 2#5 (rb.readGpr 1#5)).readGpr 0#5)).writeGpr 0#5
          (((rb.writeGpr 2#5 (rb.readGpr 1#5)).writeGpr 1#5 ((rb.writeGpr 2#5 (rb.readGpr 1#5)).readGpr 0#5)).readGpr 8#5) = rb1 by cases rb; rfl]
      refine AtomSep.Reaches.conseq ?_ ?_ (step_atom_tail_jump26 (atom := kyberEncapsAtom) (off := 12)
        (r := ⟨12, .jump26, .atom kyberEncapsNeonAtom.id 0, 0⟩) (rb := rb1)
        (spec := V4CallSpec.toAbiSpec mlkemV5KyberEnc_cc 34288 v4Spec) (cap := stackNeed) (flavor := .sysv)
        hCtxCode (by decide) (by decide) (by decide) (by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget]) (by decide) (by decide)
        hsp hstack (by simpa [AtomSep.ObjLink.LinkPlacement.callTarget, hpl.ven_encaps_wrap, AtomSep.ObjLink.LinkPlacement.targetBase] using hCallOk))
      · have hDup : ctxFull ⊢ ctxFull ∗ Kyber1024LoadedCtx pl :=
          AtomSep.Entails.trans (sepConj_mono_right _ (AtomSep.Entails.of_eq (pers_dup _))) (by dsimp only [ctxFull]; sep_perm)
        dsimp only [V4CallSpec.toAbiSpec, v4Spec]
        rw [show readCallConvArgs mlkemV5KyberEnc_cc rb1 = [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1] from rfl]
        refine AtomSep.Entails.trans (sepConj_mono_left _ hDup)
          (AtomSep.Entails.trans (Q := (ctxFull ∗ regsOwn rb1 ∗ StackBelow rb.sp stackNeed ∗
            (Kyber1024LoadedCtx pl ∗ ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs)) ∗ ptsToUninit rb.x8 1600) (by sep_perm)
          (AtomSep.Entails.trans (sepConj_elim_left _ _)
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left rfl (AtomSep.Entails.refl _)))))))
      · intro _; dsimp only [V4CallSpec.toAbiSpec, v4Spec]
        exact pure_sepConj_elim_left fun _ => sepExists_elim fun rb2 => pure_sepConj_elim_left fun _ =>
          AtomSep.Entails.trans (Q := ⌜False⌝ ∗ (regsOwn rb2 ∗ StackBelow rb1.sp stackNeed)) (by sep_perm) (pure_sepConj_elim_left False.elim)
    simpa using h0
  refine AtomSep.Entails.trans (Q := ctxFull ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
    ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs ∗ ptsToUninit rb.x8 1600)
    (by dsimp only [ctxFull]; sep_perm) ?_
  exact hReachWrap.to_execAt (fun _ => pure_elim False.elim)

public section

theorem kyber1024_encaps_execAt_of_stop
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqPk dqCoins : Dfrac}
    {pkBs coinsBs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 34288 ≤ stackNeed)
    (hpk_len : pkBs.length = 1568) (hcoins_len : coinsBs.length = 32)
    (hdiv : ¬ Kyber1024EncapsTerminates pkBs) :
    (stopAllowed (SampleNttDivergesAtPl pl) ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
       ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs ∗ ptsToUninit rb.x8 1600)) ⊢
      ExecAt onExit (pl.symAddr kyberEncapsSym) := by
  refine AtomSep.ExecAt.stop_of_partial_false_mt
    (rb := rb) (ptr := rb.x0) (dq := dqPk) (bs := pkBs)
    (hobs := by
      refine AtomSep.Entails.trans (Q := (regsOwn rb ∗ ptsTo rb.x0 dqPk pkBs) ∗
        (Kyber1024LoadedCtx pl ∗ StackBelow rb.sp stackNeed ∗
          ptsTo rb.x1 dqCoins coinsBs ∗ ptsToUninit rb.x8 1600)) (by sep_perm) ?_
      exact sepConj_elim_left _ _)
    (hPart := kyber1024_encaps_partial_execAt hpl hkeccak hsp hstack hpk_len hcoins_len hdiv) ?_
  intro u hrun hpc hregs hmem hsteps
  refine ⟨hrun, Or.inl ⟨hpc, ?_⟩, hsteps⟩
  have hx0 : u.readReg64 .x0 = rb.x0 := by
    rw [← hregs]; rfl
  rw [hx0, ← hpk_len, hmem]
  exact hdiv

theorem kyber1024_encaps_sampleNttStuckPost
    {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqPk dqCoins : Dfrac}
    {pkBs coinsBs : List (BitVec 8)} (Frame : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 34288 ≤ stackNeed)
    (hpk_len : pkBs.length = 1568) (hcoins_len : coinsBs.length = 32)
    (hdiv : ¬ Kyber1024EncapsTerminates pkBs) :
    ((Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
      ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs ∗ ptsToUninit rb.x8 1600) ∗ Frame) ⊢
      SampleNttStuckPost pl (pl.symAddr kyberEncapsSym) := by
  refine AtomSep.Entails.trans (sepConj_elim_left _ _) ?_
  unfold SampleNttStuckPost
  let P_entry : SepProp := Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
    ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs ∗ ptsToUninit rb.x8 1600
  have hEx : ∀ onExit : ProcessOutcome → Prop,
      (stopAllowed (SampleNttDivergesAtPl pl) ∗ P_entry) ⊢ ExecAt onExit (pl.symAddr kyberEncapsSym) :=
    fun _ => kyber1024_encaps_execAt_of_stop hpl hkeccak hsp hstack hpk_len hcoins_len hdiv
  refine AtomSep.Entails.trans (pure_sepConj_intro_left hEx (AtomSep.Entails.refl P_entry)) ?_
  exact sepExists_intro
    (fun P : SepProp => ⌜∀ onExit, (stopAllowed (SampleNttDivergesAtPl pl) ∗ P) ⊢ ExecAt onExit (pl.symAddr kyberEncapsSym)⌝ ∗ P)
    P_entry

theorem kyber1024_encaps_stuck_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx Frame : SepProp}
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hctx : ctx ⊢ Kyber1024LoadedCtx pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqPk dqCoins : Dfrac}
    {pkBs coinsBs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 34288 ≤ stackNeed)
    (hpk_len : pkBs.length = 1568) (hcoins_len : coinsBs.length = 32)
    (hdiv : ¬ Kyber1024EncapsTerminates pkBs) :
    Reaches onExit (pl.symAddr kyberEncapsSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
       ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs ∗ ptsToUninit rb.x8 1600 ∗ Frame)
      (SampleNttStuckPost pl) := by
  refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.refl _) (AtomSep.Reaches.refl_post onExit (pl.symAddr kyberEncapsSym) (SampleNttStuckPost pl))
  refine AtomSep.Entails.trans (sepConj_mono_left _ hctx) ?_
  refine AtomSep.Entails.trans (Q := (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
    ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs ∗ ptsToUninit rb.x8 1600) ∗ Frame) (by sep_perm) ?_
  exact kyber1024_encaps_sampleNttStuckPost hpl hkeccak Frame hsp hstack hpk_len hcoins_len hdiv

@[expose] def kyber1024EncapsulateStuckSpec
    (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqCoins : Dfrac)
    (pkBs coinsBs : List (BitVec 8)) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pkPtr ∧ rb.x1 = coinsPtr ∧
      pkBs.length = 1568 ∧ coinsBs.length = 32 ∧
      ¬ Kyber1024EncapsTerminates pkBs⌝ ∗
    ptsToUninit sretPtr 1600 ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs
  post := fun _ _ => ⌜False⌝

theorem kyber1024_encaps_diverge_stuck_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (hpl : Kyber1024Placement pl) (hkeccak : KeccakNeonPlacement pl)
    (hctx : ctx ⊢ Kyber1024LoadedCtx pl)
    (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqCoins : Dfrac)
    (pkBs coinsBs : List (BitVec 8)) (stackNeed : Nat)
    (hstack : 34288 ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr kyberEncapsSym) ctx
      (kyber1024EncapsulateStuckSpec sretPtr pkPtr coinsPtr dqPk dqCoins pkBs coinsBs stackNeed) := by
  rw [AtomSep.AbiCallOk.def_iff]
  intro rb cap hsp hcap
  have hcap' : 34288 ≤ cap := Nat.le_trans hstack hcap
  simp only [kyber1024EncapsulateStuckSpec]
  refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.refl _)
    (AtomSep.Reaches.pure_left (φ := rb.x8 = sretPtr ∧ rb.x0 = pkPtr ∧ rb.x1 = coinsPtr ∧
        pkBs.length = 1568 ∧ coinsBs.length = 32 ∧ ¬ Kyber1024EncapsTerminates pkBs)
      (P := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 1600 ∗ ptsTo pkPtr dqPk pkBs ∗ ptsTo coinsPtr dqCoins coinsBs)
      fun ⟨hx8, hx0, hx1, hpk, hcoins, hdiv⟩ => ?_)
  · sep_perm
  · subst hx8; subst hx0; subst hx1
    refine reaches_of_sampleNttStuck (pl := pl) (R := emp) ?_
    have hDup : ctx ⊢ ctx ∗ ctx := AtomSep.Entails.of_eq (pers_dup ctx)
    refine AtomSep.Entails.trans (sepConj_mono_left _ hDup) ?_
    refine AtomSep.Entails.trans (sepConj_mono_left _ (sepConj_mono hexc hctx)) ?_
    refine AtomSep.Entails.trans (Q := SampleNttExcuseCtx onExit pl ∗
      ((Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 dqPk pkBs ∗ ptsTo rb.x1 dqCoins coinsBs ∗ ptsToUninit rb.x8 1600) ∗ emp))
      (by rw [sepConj_emp]; sep_perm) ?_
    refine AtomSep.Entails.trans (sepConj_mono_right _ (kyber1024_encaps_sampleNttStuckPost hpl hkeccak emp hsp hcap' hpk hcoins hdiv)) ?_
    exact AtomSep.Entails.of_eq (sepConj_emp _).symm

end

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyberV5Encaps
