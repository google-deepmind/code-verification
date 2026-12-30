/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.Core
public import ProofLib.Arm64.Logic.World
public import ProofLib.Arm64.Core.ObjUnit
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.Spec
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs

import ProofLib.Arm64.Logic.ABI
import ProofLib.Arm64.Logic.SepProp
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.ABI.V2.FnSpecAt
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.V4.Arm64AtomBridge
import ProofLib.Arm64.V4.Arm64WpSteps
import ProofLib.Arm64.V5.Arm64Bridge
import ProofLib.Core.V5.Tier1.Mem2Reg
import VerifiedLibraries.MuslRust
import GeneratedLean.CryptoAtoms
import GeneratedLean.VDec.MlKemV5GenKpDecomp
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux
import LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5Sample
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768V5GenKp

open AsmCore.Process (ProcessOutcome)
open Arm64 (State Steps Program)
open AtomSep (SepProp SepPersistent SepNoStop MachineRegs Dfrac
  stopAllowed partialStop regsOwn StackBelow ptsTo ptsToUninit ExecAt Reaches
  AbiSpec AbiCallOk emp Entails sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right sepConj_emp emp_sepConj sepConj_comm
  pure_intro pure_elim pure_sepConj_intro_left pure_sepConj_elim_left pure_sepConj_elim_right
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_trans ptsTo_uninit_of_full)
open AtomSep.ObjLink (LinkPlacement CodeAtom ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  step_atom_call26_addend)
open AtomSep.ABI.V2 (CallSig FnSpecAt fnSpecAt_of_abiCallOk_conseq)
open CryptoGames.MLKEM (Mlkem768FromSeedTerminates Shake128MatrixTerminates
  Shake128SeedTerminates parseRej12Candidates shake128FirstBlocks)
open CryptoGames.SHA3 (sha3_512List)
open LibsignalBinary.Proofs.Crypto.Spec (mlkemFromSeedSym)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (FromSeedPlacement FromSeedLoadedCtx
  FromSeedRoDataCtx FromSeedSampleRoCtx FromSeedCbdRoCtxA FromSeedCbdRoCtxB
  fromSeedAtom generateKeypairAtom zetaAtom
  ctx_fromSeed ctx_genKp ctx_memset ctx_memcpy ctx_keccak ctx_keccakRc ctx_sampleRo
  dup_ctx_roData)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72 (keccak2_72_06_single_atom_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonLoadedCtx
  keccakRcAtom keccak2_72_06Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccak2_72_06SingleSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5Sample (memsetUninitV4Spec
  memcpyUninitV4Spec keccak2_72_06FullV4Spec GenKpSampleCallsOk checkMem2Reg_genKp_sample)
open LibsignalBinary.Generated.Crypto (cst16_offbe0Atom cst16_offc00Atom
  cst16_offc10Atom cst16_offbf0Atom)
open GeneratedLean.VDec.MlKemV5GenKpDecomp (mlkemV5GenKp_cc mlkemV5GenKp_ccEntries
  mlkemV5GenKp_ccTable mlkemV5GenKp_hints mlkemV5GenKp_l1
  mlkemV5GenKp_atom_ok mlkemV5GenKp_no_tpidr)
open ProofLib.V4 (V4Fn V4Block Val W MemW Op Term CorePureOp AllocaId BlockId SymId
  CallConv CallConvTable CallConvId V4CallSpec wpBlockStep wpBlockPartial
  wpBlockPartial_fold wpBlockPartial_loop wpFnPartial)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64CallCfg Arm64AtomHints
  Arm64AtomCalleeDesc Arm64DataRefDesc FrameChunksAbLayout AtomLiveVeneersLoaded
  arm64V4Arch allocaRes callConvToCallSig? readCallConvArgs readCallConvRets
  checkArm64AtomPartialProgress atomLiveVeneersLoaded_of_relocs
  Arm64AbiLowerSoundPartialNoTpidrWith
  arm64AtomBridge_abiLowerSoundPartialNoTpidrWith_liveVeneers
  abiCallOk_of_abiLowerSoundPartialNoTpidrWith)
open ProofLib.Core.V5 (Mem2RegPlan BufMem BufRawSem BufReaches BufFuncMReaches
  StepOutcome promoteFn checkMem2Reg evalPromotedBlockStep
  interpBufMem wpFuncM wpFuncM_of_bufFuncMReaches mem2reg_blockStep_sound
  RegEnv RegEnvWf AbsEnvMatches entryAbsAt planFieldsRes)
open ProofLib.Arm64.V5 (arm64BufRawSem arm64WpSyscall_frame_l)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (keptAllocaPlan
  promoteFn_keptAllocaPlan_blocks bufReaches_of_blocks_eq)

/-! ### 1. `SepNoStop` for `FromSeedLoadedCtx` and tiny `SepProp` helpers -/

private theorem sep_to_emp (P : SepProp) : P ⊢ emp := by
  have h := sepConj_elim_left emp P
  rwa [emp_sepConj] at h

private theorem sepNoStop_fromSeedLoadedCtx (pl : LinkPlacement) :
    SepNoStop (FromSeedLoadedCtx pl) := by
  unfold FromSeedLoadedCtx KeccakNeonLoadedCtx FromSeedRoDataCtx
    FromSeedSampleRoCtx FromSeedCbdRoCtxA FromSeedCbdRoCtxB
  infer_instance

/-! ### 2. `BufReaches` → `wpBlockStep` / `wpBlockPartial` bridge -/

private theorem planFieldsRes_genKp_emp (ab : AllocaId → BitVec 64) (rs : RegEnv) :
    planFieldsRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab rs = emp := by
  have hAlloc : mlkemV5GenKp_l1.allocas = [{ size := 29968, align := 16 }] := rfl
  have hPart : ProofLib.Core.V5.allSlotPartitions [{ size := 29968, align := 16 }]
      (keptAllocaPlan 29968) = [(0, [.kept 0 0 29968])] := rfl
  rw [hAlloc]; unfold planFieldsRes; rw [hPart]
  simp [ProofLib.Core.V5.slotFieldsRes, arm64V4Arch]

private theorem wpBlockStep_of_bufFuncMReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem} {F : SepProp}
    {Q : StepOutcome → BufMem → Prop}
    (hWf : RegEnvWf (keptAllocaPlan 29968).fields rs)
    (hReach : BufFuncMReaches m
      (evalPromotedBlockStep (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968))
        envCtx.symAddr ab cfg.tlsBase b vs rs)
      Q arm64BufRawSem)
    (hJump : ∀ nb nvs nrs m', Q (.jump nb nvs nrs) m' →
      RegEnvWf (keptAllocaPlan 29968).fields nrs →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ jump nb nvs)
    (hRet : ∀ vals nrs m', Q (.ret vals nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ post vals) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      wpBlockStep arm64V4Arch .erased envCtx cfg mlkemV5GenKp_l1 ab
        post tailPost (fun o _ => onExit o) jump b vs := by
  have hStep := mem2reg_blockStep_sound (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (ab := ab) (onExit := fun o _ => onExit o)
    (arm64WpSyscall_frame_l .erased cfg (fun o _ => onExit o))
    mlkemV5GenKp_l1 (keptAllocaPlan 29968) checkMem2Reg_genKp_sample
    jump post tailPost b vs rs hWf (ProofLib.Core.V5.absEnvMatches_nil ab vs.reverse)
  refine Entails.trans ?_ hStep
  change (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
    planFieldsRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab rs ∗ _
  rw [planFieldsRes_genKp_emp, emp_sepConj]
  refine wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hReach fun out m' hQ => ?_
  cases out with
  | jump nb nvs nrs =>
    refine arm64V4Arch.logic.sepImp_intro (pure_sepConj_elim_right fun ⟨hWf', _⟩ =>
      arm64V4Arch.logic.sepImp_intro (Entails.trans (sepConj_elim_left _ _) (hJump nb nvs nrs m' hQ hWf')))
  | ret vals nrs =>
    exact arm64V4Arch.logic.sepImp_intro (Entails.trans (sepConj_elim_left _ _) (hRet vals nrs m' hQ))

private theorem wpJump_of_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp}
    (hFold : ∀ b vs, wpBlockStep arm64V4Arch .erased envCtx cfg mlkemV5GenKp_l1 ab
      post tailPost (fun o _ => onExit o) jump b vs ⊢ jump b vs)
    {Stop : StepOutcome → BufMem → Prop} {F : SepProp}
    {b : BlockId} {vs : List Val} {m : BufMem}
    (hReach : BufReaches (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968))
      envCtx.symAddr ab cfg.tlsBase Stop b vs [] m arm64BufRawSem)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ jump nb nvs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ post vals) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ jump b vs :=
  MlKemV5SymEngine.jump_of_bufReaches hFold
    (MlKemV5BufSim.bufReaches_of_blocks_eq
      (MlKemV5BufSim.promoteFn_keptAllocaPlan_blocks mlkemV5GenKp_l1 29968).symm hReach) hJump hRet

/-! ### 3. V5 Partial Lowering Soundness on `generateKeypairAtom` (`mlkemV5GenKp_l1`) -/

private def genKpDivSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match mlkemV5GenKp_hints.syms.find? (fun d => d.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none =>
    match mlkemV5GenKp_hints.dataRefs.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend - BitVec.ofInt 64 d.symAddend
    | none => 0#64

private def genKpDivEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := genKpDivSymAddr pl
  calls := fun sym ccId spec =>
    (sym = 0 ∧ ccId = 1 ∧
      (spec = { memsetUninitV4Spec 1 with
          pre := fun args => |==> (memsetUninitV4Spec 1).pre args } ∨
       ∃ dstBs : List (BitVec 8), spec = MlKemV5SymEngine.memsetFullV4Spec 1 dstBs)) ∨
    (sym = 1 ∧ ccId = 1 ∧
      ∃ srcBs : List (BitVec 8),
        (spec = { memcpyUninitV4Spec 1 .full srcBs with
            pre := fun args => |==> (memcpyUninitV4Spec 1 .full srcBs).pre args } ∨
         ∃ dstBs : List (BitVec 8), spec = MlKemV5SymEngine.memcpyFullV4Spec 1 .full dstBs srcBs)) ∨
    (sym = 2 ∧ ccId = 1 ∧
      ∃ (p : BitVec 64) (msg old0 old1 : List (BitVec 8)),
        spec = keccak2_72_06FullV4Spec 1 .full .full p msg old0 old1)
  callsInd := fun _ _ _ => False

private theorem mlkemV5GenKp_partialProgress :
    checkArm64AtomPartialProgress mlkemV5GenKp_hints mlkemV5GenKp_l1 = true := by
  decide +kernel

private theorem liveVeneers_genKp {pl : LinkPlacement} (hpl : FromSeedPlacement pl) :
    (emp : SepProp) ⊢ AtomLiveVeneersLoaded generateKeypairAtom mlkemV5GenKp_hints pl := by
  apply atomLiveVeneersLoaded_of_relocs; intro r hr hkind hlive
  let allowed : List Nat :=
    [264, 300, 340, 368, 404, 424, 532, 752,
      13216, 13240, 13264, 13312, 13336, 13360, 13408, 13432, 13456, 13692, 13744, 19936, 20160, 20212,
      27296, 27312, 27332, 27348, 27364, 27384, 27400, 27416, 27436, 27456, 27480,
      27788, 27812, 28108, 28136, 28400, 28428, 28476, 28524, 28580, 28632,
      28940, 28964, 29276, 29304, 29612, 29640, 29668, 30020, 30040, 30352, 30372, 30676, 30696, 30716]
  have hchk : generateKeypairAtom.relocs.all (fun r' =>
      if r'.kind == .call26 || r'.kind == .jump26 then
        if mlkemV5GenKp_hints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r'.offset) && decide (r'.offset < b.off + b.insnsLen * 4)) then
          allowed.contains r'.offset
        else true
      else true) = true := by decide +kernel
  have h1 := List.all_eq_true.mp hchk r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hkind with h | h <;> simp [h]
  have hliveB : mlkemV5GenKp_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hlive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hliveB, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at h1
  have hAll : ∀ o ∈ allowed, pl.veneerAt generateKeypairAtom.id o = none := by
    simp only [allowed, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hpl.ven_0108, hpl.ven_012c, hpl.ven_0154, hpl.ven_0170, hpl.ven_0194, hpl.ven_01a8,
      hpl.ven_0214, hpl.ven_02f0, hpl.ven_33a0, hpl.ven_33b8, hpl.ven_33d0, hpl.ven_3400,
      hpl.ven_3418, hpl.ven_3430, hpl.ven_3460, hpl.ven_3478, hpl.ven_3490, hpl.ven_357c,
      hpl.ven_35b0, hpl.ven_4de0, hpl.ven_4ec0, hpl.ven_4ef4, hpl.ven_6aa0, hpl.ven_6ab0,
      hpl.ven_6ac4, hpl.ven_6ad4, hpl.ven_6ae4, hpl.ven_6af8, hpl.ven_6b08, hpl.ven_6b18,
      hpl.ven_6b2c, hpl.ven_6b40, hpl.ven_6b58, hpl.ven_6c8c, hpl.ven_6ca4, hpl.ven_6dcc,
      hpl.ven_6de8, hpl.ven_6ef0, hpl.ven_6f0c, hpl.ven_6f3c, hpl.ven_6f6c, hpl.ven_6fa4,
      hpl.ven_6fd8, hpl.ven_710c, hpl.ven_7124, hpl.ven_725c, hpl.ven_7278, hpl.ven_73ac,
      hpl.ven_73c8, hpl.ven_73e4, hpl.ven_7544, hpl.ven_7558, hpl.ven_7690, hpl.ven_76a4,
      hpl.ven_77d4, hpl.ven_77e8, hpl.ven_77fc⟩
  exact hAll r.offset h1

private theorem fnSpecAt_of_abiCallOk_v4_cc1_bupd
    {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {sig : CallSig} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? (mlkemV5GenKp_ccEntries[1]!).2 1136 .sysv = some sig)
    (hStack : abiSpec.stackNeed ≤ 1136)
    (hPre : ∀ rb, v4Spec.pre [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] ⊢ |==> abiSpec.pre rb)
    (hPost : ∀ rb rb', abiSpec.post rb rb' ⊢
      v4Spec.post [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0])
    (hOk : AbiCallOk onExit addr ctx abiSpec) :
    ctx ⊢ FnSpecAt onExit addr (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig v4Spec) := by
  have hSigEq : sig = CallSig.c 3 1 1136 .sysv := by
    have hEval : callConvToCallSig? (mlkemV5GenKp_ccEntries[1]!).2 1136 .sysv =
        some (CallSig.c 3 1 1136 .sysv) := rfl
    rw [hEval] at hSig
    exact Option.some.inj hSig.symm
  subst hSigEq
  have hOkBupd : AbiCallOk onExit addr ctx { abiSpec with pre := fun rb => |==> abiSpec.pre rb } :=
    ProofLib.Arm64.V5.abiCallOk_bupd_pre hOk
  exact fnSpecAt_of_abiCallOk_conseq (by exact hStack)
    (fun rb => by
      change v4Spec.pre [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] ⊢ |==> abiSpec.pre rb
      exact hPre rb)
    (fun rb rb' _ => by
      change abiSpec.post rb rb' ⊢
        v4Spec.post [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0]
      exact hPost rb rb')
    hOkBupd

private theorem genKpDiv_lowerSound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (hpl : FromSeedPlacement pl) :
    Arm64AbiLowerSoundPartialNoTpidrWith onExit
      (pl.atomAddr generateKeypairAtom.id)
      (FromSeedLoadedCtx pl) (genKpDivEnvCtx pl)
      mlkemV5GenKp_cc 31264 .sysv
      (FrameChunksAbLayout mlkemV5GenKp_hints.frameSize mlkemV5GenKp_hints.chunks)
      mlkemV5GenKp_l1 := by
  have hDataRefs : ∀ desc ∈ mlkemV5GenKp_hints.dataRefs,
      (genKpDivEnvCtx pl).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.resolveTarget desc.target desc.addend := fun desc hmem => by
    have hfind : ∀ d ∈ mlkemV5GenKp_hints.dataRefs,
        mlkemV5GenKp_hints.syms.find? (fun s => s.sym == d.sym) = none ∧ mlkemV5GenKp_hints.dataRefs.find? (fun s => s.sym == d.sym) = some d := by decide +kernel
    obtain ⟨h1, h2⟩ := hfind desc hmem; simp only [genKpDivEnvCtx, genKpDivSymAddr, h1, h2]; bv_omega
  have hSyms : ∀ desc ∈ mlkemV5GenKp_hints.syms, (genKpDivEnvCtx pl).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := fun desc hmem => by
    have hfind : ∀ d ∈ mlkemV5GenKp_hints.syms, mlkemV5GenKp_hints.syms.find? (fun s => s.sym == d.sym) = some d := by decide +kernel
    simp only [genKpDivEnvCtx, genKpDivSymAddr, hfind desc hmem]
  exact arm64AtomBridge_abiLowerSoundPartialNoTpidrWith_liveVeneers
    onExit generateKeypairAtom pl (FromSeedLoadedCtx pl) mlkemV5GenKp_ccTable mlkemV5GenKp_cc mlkemV5GenKp_hints mlkemV5GenKp_l1
    (genKpDivEnvCtx pl) 1136 (fun _ => 1136) (by decide) (fun l hl => hl) (ctx_genKp pl)
    (Entails.trans (sep_to_emp _) (liveVeneers_genKp hpl)) mlkemV5GenKp_atom_ok mlkemV5GenKp_no_tpidr (by intro d _; omega)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      have hcallees : mlkemV5GenKp_hints.callees =
          [ { sym := 0, ccId := 1, stackNeed := 0, flavor := .sysv, target := .sym "memset" false, addend := 0 },
            { sym := 1, ccId := 1, stackNeed := 0, flavor := .sysv, target := .sym "memcpy" false, addend := 0 },
            { sym := 2, ccId := 1, stackNeed := 0, flavor := .sysv, target := .atom keccak2_72_06Atom.id 0, addend := 0 },
            { sym := 8, ccId := 2, stackNeed := 0, flavor := .sysv, target := .atom KeccakNeonDefs.keccak2_136_1fAtom.id 0, addend := 0 },
            { sym := 36, ccId := 1, stackNeed := 0, flavor := .sysv, target := .atom KeccakNeonDefs.keccak2_136_06Atom.id 0, addend := 0 } ] := by decide
      have hcc1 : mlkemV5GenKp_ccTable.lookup 1 = some (mlkemV5GenKp_ccEntries[1]!).2 := by decide
      rw [hcallees] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · rw [hcc1] at hcc; cases hcc; rcases hcall with ⟨_, _, hSpec⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> try cases h0
        refine ⟨rfl, Entails.trans (sepConj_elim_right _ _) (Entails.trans (ctx_memset pl) ?_)⟩
        rw [show pl.resolveTarget (.sym "memset" false) 0 = pl.symAddr "memset" by simp [LinkPlacement.resolveTarget]]
        have hOk := VerifiedLibraries.MuslRust.memset_uninit_sym_ok (onExit := onExit) hpl.sym_memset
        have hPost : ∀ (rb rb' : MachineRegs), (ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8)) ∗ ⌜rb'.x0 = rb.x0⌝) ⊢
            (ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8)) ∗ ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 rb.x0]⌝) :=
          fun _ _ => sepConj_mono (Entails.refl _) (pure_elim fun h => pure_intro (by simp [h]))
        rcases hSpec with rfl | ⟨dstBs, rfl⟩
        · exact fnSpecAt_of_abiCallOk_v4_cc1_bupd hsig (by decide) (fun _ => bupd_mono (Entails.refl _)) hPost hOk
        · exact fnSpecAt_of_abiCallOk_v4_cc1_bupd hsig (by decide) (fun rb => pure_sepConj_elim_left fun ⟨hLen, hBnd⟩ =>
            Entails.trans (by simpa [hLen] using ptsTo_uninit_of_full rb.x0 dstBs) (bupd_mono (pure_sepConj_intro_left hBnd (Entails.refl _)))) hPost hOk
      · rw [hcc1] at hcc; cases hcc; rcases hcall with ⟨h0, _⟩ | ⟨_, _, srcBs, hSpec⟩ | ⟨h0, _⟩ <;> try cases h0
        refine ⟨rfl, Entails.trans (sepConj_elim_right _ _) (Entails.trans (ctx_memcpy pl) ?_)⟩
        rw [show pl.resolveTarget (.sym "memcpy" false) 0 = pl.symAddr "memcpy" by simp [LinkPlacement.resolveTarget]]
        have hOk := VerifiedLibraries.MuslRust.memcpy_uninit_sym_ok (onExit := onExit) .full srcBs hpl.sym_memcpy
        have hPost : ∀ (rb rb' : MachineRegs), (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 .full srcBs ∗ ⌜rb'.x0 = rb.x0⌝) ⊢
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 .full srcBs ∗ ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 rb.x0]⌝) :=
          fun _ _ => sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (pure_elim fun h => pure_intro (by simp [h])))
        rcases hSpec with rfl | ⟨dstBs, rfl⟩
        · exact fnSpecAt_of_abiCallOk_v4_cc1_bupd hsig (by simp [VerifiedLibraries.MuslRust.memcpyUninitSpec]) (fun _ => bupd_mono (Entails.refl _)) hPost hOk
        · exact fnSpecAt_of_abiCallOk_v4_cc1_bupd hsig (by simp [VerifiedLibraries.MuslRust.memcpyUninitSpec])
            (fun rb => pure_sepConj_elim_left fun ⟨hDLen, hSLen, hDBnd, hSBnd⟩ =>
              Entails.trans (sepConj_mono_left _ (by simpa [hDLen] using ptsTo_uninit_of_full rb.x0 dstBs))
                (Entails.trans (bupd_frame_r _ _) (bupd_mono (pure_sepConj_intro_left ⟨hSLen, hDBnd, hSBnd⟩ (Entails.refl _))))) hPost hOk
      · rw [hcc1] at hcc; cases hcc; rcases hcall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, p, msg, old0, old1, rfl⟩ <;> try cases h0
        refine ⟨rfl, Entails.trans (sepConj_elim_right _ _) (Entails.trans (ctx_keccak pl) ?_)⟩
        rw [show pl.resolveTarget (.atom keccak2_72_06Atom.id 0) 0 = pl.atomAddr keccak2_72_06Atom.id by simp [LinkPlacement.resolveTarget]]
        exact fnSpecAt_of_abiCallOk_v4_cc1_bupd hsig (by simp [keccak2_72_06SingleSpec])
          (fun rb => by
            dsimp only [keccak2_72_06FullV4Spec, keccak2_72_06SingleSpec]
            refine pure_sepConj_elim_left fun ⟨hLen, hP, h0, h1⟩ => ?_
            have hPair : (ptsTo rb.x1 .full old0 ∗ ptsTo rb.x2 .full old1) ⊢ |==> (ptsToUninit rb.x1 64 ∗ ptsToUninit rb.x2 64) :=
              Entails.trans (sepConj_mono (h0 ▸ ptsTo_uninit_of_full rb.x1 old0) (h1 ▸ ptsTo_uninit_of_full rb.x2 old1))
                (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono (bupd_frame_l _ _)) (by rw [bupd_trans]; exact Entails.refl _)))
            exact Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ hPair) (bupd_frame_l _ _)))
              (Entails.trans (bupd_frame_l _ _) (bupd_mono (pure_sepConj_intro_left ⟨hLen, hP⟩ (Entails.refl _)))))
          (fun rb _ => by
            dsimp only [keccak2_72_06FullV4Spec, keccak2_72_06SingleSpec]
            refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_))
            rw [← sepConj_emp (ptsTo rb.x2 .full _)]; exact sepConj_mono (Entails.refl _) (pure_intro (by simp)))
          (keccak2_72_06_single_atom_ok hpl.toKeccak onExit .full .full p msg)
      · rcases hcall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
      · rcases hcall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0)
    hDataRefs (fun _ _ _ _ hm => by rw [(rfl : mlkemV5GenKp_hints.indCalls = [])] at hm; cases hm)
    (fun _ hm => by rw [(rfl : mlkemV5GenKp_hints.gotRefs = [])] at hm; cases hm)
    hSyms (by right; left; decide +kernel) (hProg := mlkemV5GenKp_partialProgress)

/-! ### 4. V5 Divergence Body Spec & Wrapper Stepping (`fromSeedAtom` → `generateKeypairAtom`) -/

private def genKpDivSampleRo (pl : LinkPlacement) : SepProp :=
  ptsTo (genKpDivSymAddr pl 3) .discarded keccakRcAtom.bytes ∗
  ptsTo (genKpDivSymAddr pl 4) .discarded cst16_offbe0Atom.bytes ∗
  ptsTo (genKpDivSymAddr pl 5) .discarded cst16_offc00Atom.bytes ∗
  ptsTo (genKpDivSymAddr pl 6) .discarded cst16_offc10Atom.bytes ∗
  ptsTo (genKpDivSymAddr pl 7) .discarded cst16_offbf0Atom.bytes

private theorem ro_from_sub {pl : LinkPlacement} {sub : SepProp}
    (atom : ObjDataAtom) (hSub : FromSeedLoadedCtx pl ⊢ sub)
    (hAtom : sub ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by decide +kernel)
    (hlen : atom.bytes.length = atom.size := by decide +kernel) :
    FromSeedLoadedCtx pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
  Entails.trans hSub (Entails.trans hAtom (AtomSep.ObjLink.roDataAtomLoaded_noRelocs hnorel hlen))

private theorem ctx_sep_pair {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B := by
  have h1 := dup_ctx_roData hA
  have h2 : (ctx ∗ A) ⊢ (A ∗ ctx) := by rw [sepConj_comm]; exact Entails.refl _
  exact Entails.trans h1 (Entails.trans h2 (sepConj_mono (Entails.refl _) hB))

private theorem genKpDivSymAddr_data (pl : LinkPlacement) {s : SymId} {atom : ObjDataAtom}
    (h1 : mlkemV5GenKp_hints.syms.find? (fun d => d.sym == s) = none := by decide +kernel)
    (h2 : mlkemV5GenKp_hints.dataRefs.find? (fun d => d.sym == s) = some { sym := s, symAddend := 0, target := .atom atom.id 0, addend := 0 } := by decide +kernel) :
    genKpDivSymAddr pl s = pl.atomAddr atom.id := by
  simp [genKpDivSymAddr, h1, h2, LinkPlacement.resolveTarget]

private theorem genKpDivSymAddr_3 (pl : LinkPlacement) : genKpDivSymAddr pl 3 = pl.atomAddr keccakRcAtom.id := by
  have h : mlkemV5GenKp_hints.syms.find? (fun d => d.sym == 3) = some { sym := 3, target := .atom keccakRcAtom.id 0, addend := 0 } := by decide +kernel
  simp [genKpDivSymAddr, h, LinkPlacement.resolveTarget]

private theorem fromSeedLoadedCtx_sampleRo (pl : LinkPlacement) :
    FromSeedLoadedCtx pl ⊢ genKpDivSampleRo pl := by
  unfold genKpDivSampleRo
  rw [genKpDivSymAddr_3, genKpDivSymAddr_data pl (s := 4) (atom := cst16_offbe0Atom),
    genKpDivSymAddr_data pl (s := 5) (atom := cst16_offc00Atom),
    genKpDivSymAddr_data pl (s := 6) (atom := cst16_offc10Atom),
    genKpDivSymAddr_data pl (s := 7) (atom := cst16_offbf0Atom)]
  exact ctx_sep_pair (ro_from_sub keccakRcAtom (Entails.refl _) (ctx_keccakRc pl))
    (ctx_sep_pair (ro_from_sub cst16_offbe0Atom (ctx_sampleRo pl) (by unfold FromSeedSampleRoCtx; exact sepConj_elim_left _ _))
    (ctx_sep_pair (ro_from_sub cst16_offc00Atom (ctx_sampleRo pl) (by unfold FromSeedSampleRoCtx; exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))))
    (ctx_sep_pair (ro_from_sub cst16_offc10Atom (ctx_sampleRo pl) (by unfold FromSeedSampleRoCtx; exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))))
      (ro_from_sub cst16_offbf0Atom (ctx_sampleRo pl) (by unfold FromSeedSampleRoCtx; exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))))))

private theorem frameChunksAbLayout_genKp_align {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout mlkemV5GenKp_hints.frameSize mlkemV5GenKp_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  have hFs : mlkemV5GenKp_hints.frameSize = 30128 := rfl
  have hOff : ProofLib.Arm64.V4.frameChunkAllocaOff mlkemV5GenKp_hints.frameSize
      mlkemV5GenKp_hints.chunks 0 = -(mlkemV5GenKp_hints.frameSize : Int) := by decide
  have hEq : ab 0 = ProofLib.Arm64.V4.frameChunksCallerSp mlkemV5GenKp_hints.frameSize
      mlkemV5GenKp_hints.chunks ab := h.ab_eq_callerSp_of_off hOff
  rcases h with ⟨sp0, hsp0, hAb⟩
  rw [hEq, hAb, ProofLib.Arm64.V4.frameChunksCallerSp_frameChunksAb, hFs]
  bv_omega

/-! ### 4a. Prologue, Phase 1A (`B0 → B1 → B2 → B4`), `B3` Loop Header, & Shared Slice Helpers -/

private theorem wpBlockStep_of_arm64WpFuncM
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp}
    {b : BlockId} {vs : List Val} {P : SepProp}
    (hWp : P ⊢ ProofLib.Arm64.V5.arm64WpFuncM envCtx cfg onExit
      (fun out => match out with | .jump nb nvs _ => jump nb nvs | .ret vals _ => post vals)
      tailPost
      (evalPromotedBlockStep (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968))
        envCtx.symAddr ab cfg.tlsBase b vs [])) :
    P ⊢ wpBlockStep arm64V4Arch .erased envCtx cfg mlkemV5GenKp_l1 ab
      post tailPost (fun o _ => onExit o) jump b vs := by
  have hStep := mem2reg_blockStep_sound (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (ab := ab) (onExit := fun o _ => onExit o)
    (arm64WpSyscall_frame_l .erased cfg (fun o _ => onExit o))
    mlkemV5GenKp_l1 (keptAllocaPlan 29968) checkMem2Reg_genKp_sample
    jump post tailPost b vs [] (by simp [RegEnvWf, keptAllocaPlan])
    (ProofLib.Core.V5.absEnvMatches_nil ab vs.reverse)
  refine Entails.trans ?_ hStep
  change P ⊢ planFieldsRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab [] ∗ _
  rw [planFieldsRes_genKp_emp, emp_sepConj]
  refine Entails.trans hWp (ProofLib.Core.V5.wpFuncM_mono arm64V4Arch envCtx cfg (fun o _ => onExit o) ?_ ?_ _)
  · intro out; cases out with
    | jump _ _ _ =>
      exact arm64V4Arch.logic.sepImp_intro (Entails.trans (sepConj_elim_left _ _)
        (arm64V4Arch.logic.sepImp_intro (sepConj_elim_left _ _)))
    | ret _ _ => exact arm64V4Arch.logic.sepImp_intro (sepConj_elim_left _ _)
  · intro _; exact arm64V4Arch.logic.sepForallT_intro fun _ => arm64V4Arch.logic.sepImp_intro (sepConj_elim_left _ _)

private theorem interpBufMem_cons_init (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (rest : ProofLib.Core.V5.BufMem) :
    ProofLib.Core.V5.interpBufMem arm64V4Arch.logic (.init a dq bs :: rest) =
      ptsTo a dq bs ∗ ProofLib.Core.V5.interpBufMem arm64V4Arch.logic rest := rfl

private theorem interpBufMem_nil :
    ProofLib.Core.V5.interpBufMem arm64V4Arch.logic [] = emp := rfl

private def decodeU128 (bs : List (BitVec 8)) (off : Nat) : BitVec 128 :=
  match ProofLib.V4.Val.decodeLE .w128 ((bs.drop off).take 16) with
  | .v128 v => v
  | _ => 0#128

private def decodeU64 (bs : List (BitVec 8)) (off : Nat) : BitVec 64 :=
  (ProofLib.V4.Val.decodeLE .w64 ((bs.drop off).take 8)).as64

private theorem encodeLE_w64_decodeU64 {bs : List (BitVec 8)} {off : Nat}
    (h : off + 8 ≤ bs.length) :
    ProofLib.V4.Val.encodeLE .w64 (.int .w64 (decodeU64 bs off)) = (bs.drop off).take 8 := by
  have hW : decodeU64 bs off = AsmCore.word64OfBytesLE ((bs.drop off).take 8) 0 := rfl
  rw [hW, ProofLib.V4.Tactics.val_encodeLE_w64]
  simpa [List.drop_zero, List.take_take] using
    AtomSep.Pure.leBytes64_word64OfBytesLE (xs := (bs.drop off).take 8) (off := 0) (by simp; omega)

private theorem encodeLE_w128_decodeU128 {bs : List (BitVec 8)} {off : Nat}
    (h : off + 16 ≤ bs.length) :
    ProofLib.V4.Val.encodeLE .w128 (.v128 (decodeU128 bs off)) = (bs.drop off).take 16 := by
  have hW : decodeU128 bs off = AsmCore.word128OfBytesLE ((bs.drop off).take 16) 0 := rfl
  rw [hW, ProofLib.V4.Tactics.val_encodeLE_w128]
  simpa [List.drop_zero, List.take_take] using
    AtomSep.Pure.leBytes128_word128OfBytesLE (xs := (bs.drop off).take 16) (off := 0) (by simp; omega)

private structure Phase1AStack (ab0 : BitVec 64) (rho : List (BitVec 8))
    (stack : List (BitVec 8)) : Prop where
  len : stack.length = 29968
  rhoLen : rho.length = 32
  slot56  : (stack.drop 56).take 8  = Val.encodeLE .w64 (.int .w64 (ab0 + 3792#64))
  slot64  : (stack.drop 64).take 8  = Val.encodeLE .w64 (.int .w64 (ab0 + 17440#64))
  slot72  : (stack.drop 72).take 8  = Val.encodeLE .w64 (.int .w64 (ab0 + 28152#64))
  slot136 : (stack.drop 136).take 8 = Val.encodeLE .w64 (.int .w64 (ab0 + 27899#64))
  slot144 : (stack.drop 144).take 8 = Val.encodeLE .w64 (.int .w64 (ab0 + 10043#64))
  slot152 : (stack.drop 152).take 8 = Val.encodeLE .w64 (.int .w64 (ab0 + 11336#64))
  slot160 : (stack.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab0 + 10296#64))
  slot80  : (stack.drop 80).take 16  = Val.encodeLE .w128 (.v128 (decodeU128 cst16_offc10Atom.bytes 0))
  slot96  : (stack.drop 96).take 16  = Val.encodeLE .w128 (.v128 (decodeU128 cst16_offc00Atom.bytes 0))
  slot112 : (stack.drop 112).take 16 = Val.encodeLE .w128 (.v128 (decodeU128 cst16_offbf0Atom.bytes 0))
  slot384 : (stack.drop 384).take 16 = Val.encodeLE .w128 (.v128 (decodeU128 cst16_offbe0Atom.bytes 0))
  slot400 : (stack.drop 400).take 16 = Val.encodeLE .w128 (.v128 (Ntt768SimdBase.dup2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (decodeU128 rho 16) 1)))
  slot416 : (stack.drop 416).take 16 = Val.encodeLE .w128 (.v128 (Ntt768SimdBase.dup2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (decodeU128 rho 16) 0)))
  slot432 : (stack.drop 432).take 16 = Val.encodeLE .w128 (.v128 (Ntt768SimdBase.dup2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (decodeU128 rho 0) 1)))
  slot448 : (stack.drop 448).take 16 = Val.encodeLE .w128 (.v128 (Ntt768SimdBase.dup2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (decodeU128 rho 0) 0)))

private theorem Phase1AStack.of_update {ab0 : BitVec 64} {rho stack patch : List (BitVec 8)}
    {off : Nat} (h : Phase1AStack ab0 rho stack) (hRange : off + patch.length ≤ 29968)
    (hDisj1 : off + patch.length ≤ 56 ∨ 168 ≤ off)
    (hDisj2 : off + patch.length ≤ 384 ∨ 464 ≤ off) :
    Phase1AStack ab0 rho (ProofLib.Core.V5.updateBytes stack off patch) := by
  have hS : ∀ o l, (o + l ≤ off ∨ off + patch.length ≤ o) →
      ((ProofLib.Core.V5.updateBytes stack off patch).drop o).take l = (stack.drop o).take l := fun o l hD =>
    MlKemV5SymEngine.updateBytes_slice_disjoint (by rw [h.len]; omega) hD
  exact
    { len := by rw [MlKemV5SymEngine.updateBytes_length (by rw [h.len]; omega), h.len], rhoLen := h.rhoLen,
      slot56 := (hS 56 8 (by omega)).trans h.slot56, slot64 := (hS 64 8 (by omega)).trans h.slot64,
      slot72 := (hS 72 8 (by omega)).trans h.slot72, slot136 := (hS 136 8 (by omega)).trans h.slot136,
      slot144 := (hS 144 8 (by omega)).trans h.slot144, slot152 := (hS 152 8 (by omega)).trans h.slot152,
      slot160 := (hS 160 8 (by omega)).trans h.slot160, slot80 := (hS 80 16 (by omega)).trans h.slot80,
      slot96 := (hS 96 16 (by omega)).trans h.slot96, slot112 := (hS 112 16 (by omega)).trans h.slot112,
      slot384 := (hS 384 16 (by omega)).trans h.slot384, slot400 := (hS 400 16 (by omega)).trans h.slot400,
      slot416 := (hS 416 16 (by omega)).trans h.slot416, slot432 := (hS 432 16 (by omega)).trans h.slot432,
      slot448 := (hS 448 16 (by omega)).trans h.slot448 }

private def b4Args (ab0 sym3Addr col : BitVec 64) : List Val :=
  [.int .w64 col, .int .w64 (ab0 + 27899#64), .int .w64 (ab0 + 28152#64),
   .int .w64 0x220#64, .int .w64 0x100#64, .int .w64 (ab0 + 27888#64),
   .int .w64 (ab0 + 30032#64), .int .w64 (ab0 + 29072#64), .int .w64 (ab0 + 17424#64),
   .int .w64 (ab0 + 8464#64), .int .w64 sym3Addr]

private def b3Args (ab0 sym3Addr col : BitVec 64) : List Val :=
  [.int .w64 col, .int .w64 0x220#64, .int .w64 (ab0 + 27888#64), .int .w64 (ab0 + 30032#64),
   .int .w64 (ab0 + 29072#64), .int .w64 (ab0 + 17424#64), .int .w64 (ab0 + 8464#64), .int .w64 sym3Addr]

private def b2Args (ab0 : BitVec 64) : List Val :=
  [.int .w64 (ab0 + 29072#64), .int .w64 (ab0 + 10032#64), .int .w64 (ab0 + 17424#64),
   .int .w64 0x21#64, .int .w64 (ab0 + 17424#64), .int .w64 (ab0 + 28152#64),
   .int .w64 (ab0 + 27888#64), .int .w64 (ab0 + 10032#64), .int .w64 (ab0 + 27888#64),
   .int .w64 (ab0 + 30032#64), .v128 0#128, .int .w64 (ab0 + 29072#64),
   .int .w64 (ab0 + 2256#64), .int .w64 (ab0 + 17424#64), .int .w64 (ab0 + 8464#64)]

private def uninitCfg : MlKemV5SymEngine.ExtCfg := { align0 := false, allowAny := false }
private def uninitAllocaMap : AllocaId → Int → Option MlKemV5SymEngine.ExtVal
  | 0, .ofNat n => some (.ptr 0 n)
  | _, _ => none

private theorem uninitAllocaMap_sound {ab : AllocaId → BitVec 64} {bases : Nat → BitVec 64} (hB0 : bases 0 = ab 0) :
    ∀ slot off ev, uninitAllocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)) := by
  intro slot off ev h
  cases slot with
  | zero => cases off with
    | ofNat n => dsimp only [uninitAllocaMap] at h; cases h; simp [MlKemV5SymEngine.ExtVal.Matches, hB0]
    | negSucc _ => dsimp only [uninitAllocaMap] at h; cases h
  | succ _ => dsimp only [uninitAllocaMap] at h; cases h

private theorem step_b3
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp}
    (hFold : ∀ b vs, wpBlockStep arm64V4Arch .erased (genKpDivEnvCtx pl) cfg mlkemV5GenKp_l1 ab
      post tailPost (fun o _ => onExit o) jump b vs ⊢ jump b vs)
    {rho stack : List (BitVec 8)} {col : BitVec 64} {F : SepProp}
    (hP1 : Phase1AStack (ab 0) rho stack) (hCol : col.toNat < 3)
    (hNext : (ptsTo (ab 0) .full stack ∗ F) ⊢ jump 4 (b4Args (ab 0) (genKpDivSymAddr pl 3) col)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ jump 3 (b3Args (ab 0) (genKpDivSymAddr pl 3) col) := by
  let eb0 : MlKemV5SymEngine.ExtBuf :=
    { base := ab 0, len := 29968, dq := .full, constBytes := some stack, readConst := false,
      slots := [(72, .w64, .ptr 0 28152), (136, .w64, .ptr 0 27899)] }
  let bases := MlKemV5SymEngine.extBases [eb0]
  let sargs : List MlKemV5SymEngine.ExtVal :=
    [.val (.int .w64 col), .val (.int .w64 0x220#64), .ptr 0 27888, .ptr 0 30032,
     .ptr 0 29072, .ptr 0 17424, .ptr 0 8464, .val (.int .w64 (genKpDivSymAddr pl 3))]
  let eSArgs : List MlKemV5SymEngine.ExtVal :=
    [.val (.int .w64 col), .ptr 0 27899, .ptr 0 28152, .val (.int .w64 0x220#64), .val (.int .w64 0x100#64),
     .ptr 0 27888, .ptr 0 30032, .ptr 0 29072, .ptr 0 17424, .ptr 0 8464, .val (.int .w64 (genKpDivSymAddr pl 3))]
  have hStep : MlKemV5SymEngine.stepExtCondBr uninitCfg (fun _ _ => none) uninitAllocaMap (mlkemV5GenKp_l1.blocks[3]!) sargs [eb0] =
      some (.val (.bool ((col - 3#64) == 0#64)), 146, [.ptr 0 30032, .ptr 0 8464], 4, eSArgs, [eb0]) := rfl
  have hNe : (col - 3#64 == 0#64) = false := beq_false_of_ne fun hEq => by
    have h3 : col = 3#64 := by bv_omega
    exact absurd (h3 ▸ hCol) (by decide)
  have hM0 : MlKemV5SymEngine.ExtBufsMatch bases [eb0] [.init (ab 0) .full stack] :=
    MlKemV5SymEngine.extBufsMatch_cons (by
      simpa only [hP1.len, ↓reduceIte] using MlKemV5SymEngine.ExtBuf.Matches.init_slots (bases := bases) (base := ab 0) (dq := .full)
        (bs := stack) (slots := [(72, .w64, .ptr 0 28152), (136, .w64, .ptr 0 27899)]) (by rw [hP1.len]; decide) (fun o w ev hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact ⟨by rw [hP1.len]; decide, by rw [hP1.slot72, Val.decodeLE_encodeLE .w64 rfl]; rfl⟩
          · exact ⟨by rw [hP1.len]; decide, by rw [hP1.slot136, Val.decodeLE_encodeLE .w64 rfl]; rfl⟩))
      (MlKemV5SymEngine.extBufsMatch_nil _)
  have hReach := MlKemV5SymEngine.bufReaches_condBr_of_stepExtOpsFast_rel
    (symAddr := (genKpDivEnvCtx pl).symAddr) (ab := ab) (tls := cfg.tlsBase) (fn := mlkemV5GenKp_l1) (b := 3) (cond := false) (rs := [])
    (Stop := fun out m' => out = .jump 4 (b4Args (ab 0) (genKpDivSymAddr pl 3) col) [] ∧ m' = [.init (ab 0) .full stack])
    (rfl : mlkemV5GenKp_l1.blocks[3]? = some (mlkemV5GenKp_l1.blocks[3]!))
    (fun h => by cases h) (MlKemV5SymEngine.extBases_agree _) (fun _ _ _ h => by cases h)
    (uninitAllocaMap_sound rfl) hStep (fun v hv => by simpa [MlKemV5SymEngine.ExtVal.Matches, hNe] using hv)
    (MlKemV5SymEngine.extEnvMatches_map_eval (senv := sargs) rfl) hM0 fun _ eArgs m' _ hEA hM' => by
      have hEA' : eArgs = b4Args (ab 0) (genKpDivSymAddr pl 3) col := MlKemV5SymEngine.extEnvMatches_eq_map_eval rfl hEA
      rcases MlKemV5SymEngine.extBufsMatch_cons_elim hM' with ⟨c, rest, rfl, hC, hR⟩
      cases MlKemV5SymEngine.extBufsMatch_nil_elim hR; rcases hC with ⟨bs', rfl, hLen', _, hCb, _, _⟩
      have hBsEq : bs' = stack := by
        have hEq := hCb stack 0 29968 rfl rfl
        have hL' : bs'.length = 29968 := hLen'
        simpa only [List.drop_zero, List.take_of_length_le (by omega : bs'.length ≤ 29968),
          List.take_of_length_le (by rw [hP1.len] : stack.length ≤ 29968)] using hEq
      subst hBsEq hEA'; exact ProofLib.Core.V5.BufReaches.done _ _ _ _ ⟨rfl, rfl⟩
  rw [show sargs.map (MlKemV5SymEngine.ExtVal.eval bases) = b3Args (ab 0) (genKpDivSymAddr pl 3) col from rfl] at hReach
  simpa only [MlKemV5SymEngine.interpBufMem_singleton_init] using
    MlKemV5SymEngine.jump_of_bufReaches (F := F) hFold hReach
      (fun nb nvs nrs m' ⟨hJ, hM'⟩ => by cases hJ; cases hM'; rw [MlKemV5SymEngine.interpBufMem_singleton_init]; exact hNext)
      (fun _ _ _ hS => by cases hS.1)

private inductive StackEvent
  | call (s : SymId) (cc : CallConvId) (args : List ProofLib.V4.VarId)
  | storeW64 (av vv : ProofLib.V4.VarId)

private def StackEvent.toOp : StackEvent → Op
  | .call s cc args => .call s cc args
  | .storeW64 av vv => .store .w64 av vv

private def splitFirstEvent : List Op → List Op × Option (StackEvent × List Op)
  | [] => ([], none)
  | .call s cc args :: rest => ([], some (.call s cc args, rest))
  | .store .w64 av vv :: rest => ([], some (.storeW64 av vv, rest))
  | op :: rest => let (pre, tail) := splitFirstEvent rest; (op :: pre, tail)

private theorem splitFirstEvent_none {ops pre : List Op} (h : splitFirstEvent ops = (pre, none)) : ops = pre := by
  induction ops generalizing pre with
  | nil => cases h; rfl
  | cons op rest ih =>
    cases op with
    | call _ _ _ => cases h
    | store w _ _ =>
      cases w <;> simp only [splitFirstEvent] at h
      all_goals try cases h
      all_goals (cases hs : splitFirstEvent rest; rw [hs] at h; cases h; exact congrArg (_ :: ·) (ih hs))
    | _ =>
      simp only [splitFirstEvent] at h
      cases hs : splitFirstEvent rest; rw [hs] at h; cases h; exact congrArg (_ :: ·) (ih hs)

private theorem splitFirstEvent_some {ops pre rest : List Op} {ev : StackEvent}
    (h : splitFirstEvent ops = (pre, some (ev, rest))) : ops = pre ++ ev.toOp :: rest := by
  induction ops generalizing pre with
  | nil => cases h
  | cons op tl ih =>
    cases op with
    | call _ _ _ => simp only [splitFirstEvent, Prod.mk.injEq, Option.some.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
    | store w _ _ =>
      cases w <;> simp only [splitFirstEvent] at h
      all_goals first
        | (simp only [Prod.mk.injEq, Option.some.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
        | (cases hs : splitFirstEvent tl; rw [hs] at h; cases h; exact congrArg (_ :: ·) (ih hs))
    | _ =>
      simp only [splitFirstEvent] at h
      cases hs : splitFirstEvent tl; rw [hs] at h; cases h; exact congrArg (_ :: ·) (ih hs)

private def isUninitCall : SymId → CallConvId → List ProofLib.V4.VarId →
    Option (Bool × ProofLib.V4.VarId × ProofLib.V4.VarId × ProofLib.V4.VarId)
  | 0, 1, [dv, chv, lv] => some (false, dv, chv, lv)
  | 1, 1, [dv, sv, lv] => some (true, dv, sv, lv)
  | _, _, _ => none

private def asPtr0 : MlKemV5SymEngine.ExtVal → Option Nat | .ptr 0 o => some o | _ => none
private def asU64 : MlKemV5SymEngine.ExtVal → Option (BitVec 64) | .val (.int .w64 v) => some v | _ => none

private def segsContigBool (lo : Nat) : List MlKemV5SymEngine.StackSeg → Nat → Bool
  | [], hi => lo == hi
  | s :: rest, hi => (s.startOff == lo) && segsContigBool s.endOff rest hi

private def segsAllZero : List MlKemV5SymEngine.StackSeg → Bool
  | [] => true
  | .zero _ _ :: rest => segsAllZero rest
  | .init _ _ bs :: rest => bs.all (· == 0#8) && segsAllZero rest
  | .uninit _ _ :: _ => false

private def stepConcreteOps : List Op → List MlKemV5SymEngine.ExtVal → List MlKemV5SymEngine.StackSeg →
    Option (List MlKemV5SymEngine.ExtVal × List MlKemV5SymEngine.StackSeg)
  | [], senv, segs => some (senv, segs)
  | op :: rest, senv, segs =>
    let ok := match op with
      | .store _ _ vv => match MlKemV5SymEngine.extEnvGet senv vv with | .val _ => true | _ => false
      | _ => true
    if ok then
      match MlKemV5SymEngine.stepUninitOp uninitCfg (fun _ => 0#64) (fun _ _ => none) uninitAllocaMap op senv segs with
      | some (s', sg') => MlKemV5SymEngine.strictExtHead s' fun s'' => MlKemV5SymEngine.strictExtList sg' fun sg'' => stepConcreteOps rest s'' sg''
      | none => none
    else none

private def interpPtrSlots (bases : Nat → BitVec 64) (ab0 : BitVec 64) : List (Nat × Nat × Nat) → SepProp
  | [] => emp
  | (d, bi, p) :: rest => ptsTo (ab0 + BitVec.ofNat 64 d) .full (Val.encodeLE .w64 (.int .w64 (bases bi + BitVec.ofNat 64 p))) ∗ interpPtrSlots bases ab0 rest

private def insertSeg (seg : MlKemV5SymEngine.StackSeg) : List MlKemV5SymEngine.StackSeg → List MlKemV5SymEngine.StackSeg
  | [] => [seg]
  | s :: rest => if seg.startOff ≤ s.startOff then seg :: s :: rest else s :: insertSeg seg rest

private def insertPtrSegs (bases : Nat → BitVec 64) (segs : List MlKemV5SymEngine.StackSeg) :
    List (Nat × Nat × Nat) → List MlKemV5SymEngine.StackSeg
  | [] => segs
  | (d, bi, p) :: rest =>
    insertPtrSegs bases (insertSeg (.init d 8 (Val.encodeLE .w64 (.int .w64 (bases bi + BitVec.ofNat 64 p)))) segs) rest

private def extValEq : MlKemV5SymEngine.ExtVal → MlKemV5SymEngine.ExtVal → Bool
  | .val v1, .val v2 => decide (v1 = v2)
  | .ptr b1 o1, .ptr b2 o2 => b1 == b2 && o1 == o2
  | .any, .any => true
  | _, _ => false

private def extEnvEq : List MlKemV5SymEngine.ExtVal → List MlKemV5SymEngine.ExtVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => extValEq x y && extEnvEq xs ys
  | _, _ => false

private def stepStackCallOps :
    Nat → List Op → List MlKemV5SymEngine.ExtVal → List MlKemV5SymEngine.StackSeg → List (Nat × Nat × Nat) →
    Option (List MlKemV5SymEngine.ExtVal × List MlKemV5SymEngine.StackSeg × List (Nat × Nat × Nat))
  | 0, _, _, _, _ => none
  | fuel + 1, ops, senv, segs, ptrs =>
    match splitFirstEvent ops with
    | (pre, none) => (stepConcreteOps pre senv segs).map fun (s', sg') => (s', sg', ptrs)
    | (pre, some (ev, rest)) =>
      match stepConcreteOps pre senv segs with
      | none => none
      | some (s1, segs1) =>
        match ev with
        | .storeW64 av vv =>
          match asPtr0 (MlKemV5SymEngine.extEnvGet s1 av), MlKemV5SymEngine.extEnvGet s1 vv with
          | some d, .ptr bi pOff =>
            if d + 8 ≤ 29968 then
              let pD := MlKemV5SymEngine.partitionSegs d (d + 8) segs1
              if segsContigBool d pD.2.1 (d + 8) then
                stepStackCallOps fuel rest s1 (pD.1 ++ pD.2.2) ((d, bi, pOff) :: ptrs)
              else none
            else none
          | _, .val _ =>
            match MlKemV5SymEngine.stepUninitOp uninitCfg (fun _ => 0#64) (fun _ _ => none) uninitAllocaMap (.store .w64 av vv) s1 segs1 with
            | some (s2, segs2) => stepStackCallOps fuel rest s2 segs2 ptrs
            | none => none
          | _, _ => none
        | .call sym cc args =>
          match isUninitCall sym cc args with
          | none => none
          | some (isCpy, dv, sv, lv) =>
            match asPtr0 (MlKemV5SymEngine.extEnvGet s1 dv), asU64 (MlKemV5SymEngine.extEnvGet s1 lv) with
            | some d, some n =>
              if !isCpy then
                match asU64 (MlKemV5SymEngine.extEnvGet s1 sv) with
                | some ch =>
                  if d + n.toNat ≤ 29968 && ch == 0#64 then
                    let pD := MlKemV5SymEngine.partitionSegs d (d + n.toNat) segs1
                    if segsContigBool d pD.2.1 (d + n.toNat) then
                      stepStackCallOps fuel rest (.ptr 0 d :: s1) (pD.1 ++ [.zero d n.toNat] ++ pD.2.2) ptrs
                    else none
                  else none
                | none => none
              else
                match asPtr0 (MlKemV5SymEngine.extEnvGet s1 sv) with
                | some s =>
                  if d + n.toNat ≤ 29968 && s + n.toNat ≤ 29968 && (d + n.toNat ≤ s || s + n.toNat ≤ d) then
                    let pD := MlKemV5SymEngine.partitionSegs d (d + n.toNat) segs1
                    let pS := MlKemV5SymEngine.partitionSegs s (s + n.toNat) (pD.1 ++ pD.2.2)
                    if segsContigBool d pD.2.1 (d + n.toNat) && segsContigBool s pS.2.1 (s + n.toNat) && segsAllZero pS.2.1 then
                      stepStackCallOps fuel rest (.ptr 0 d :: s1) (pD.1 ++ [.zero d n.toNat] ++ pD.2.2) ptrs
                    else none
                  else none
                | none => none
            | _, _ => none

private theorem spanSegs_wf (hi : Nat) : ∀ {segs : List MlKemV5SymEngine.StackSeg}, (∀ s ∈ segs, s.wf) →
    (∀ s ∈ (MlKemV5SymEngine.spanSegs hi segs).1, s.wf) ∧ (∀ s ∈ (MlKemV5SymEngine.spanSegs hi segs).2, s.wf)
  | [], _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | s :: rest, hWf => by
    simp only [MlKemV5SymEngine.spanSegs]; split_ifs
    · have ⟨h1, h2⟩ := spanSegs_wf hi (fun x hx => hWf x (List.mem_cons_of_mem _ hx))
      exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hWf _ List.mem_cons_self) (h1 x), h2⟩
    · exact ⟨(fun _ h => nomatch h), hWf⟩

private theorem partitionSegs_wf (lo hi : Nat) {segs : List MlKemV5SymEngine.StackSeg} (hWf : ∀ s ∈ segs, s.wf) :
    (∀ s ∈ (MlKemV5SymEngine.partitionSegs lo hi segs).1, s.wf) ∧
    (∀ s ∈ (MlKemV5SymEngine.partitionSegs lo hi segs).2.1, s.wf) ∧
    (∀ s ∈ (MlKemV5SymEngine.partitionSegs lo hi segs).2.2, s.wf) := by
  have ⟨h1, hR⟩ := spanSegs_wf lo (MlKemV5SymEngine.splitSegAt_wf hi (MlKemV5SymEngine.splitSegAt_wf lo hWf))
  have ⟨h2, h3⟩ := spanSegs_wf hi hR; exact ⟨h1, h2, h3⟩

private theorem segsContig_of_bool :
    ∀ {lo hi : Nat} {segs : List MlKemV5SymEngine.StackSeg}, (∀ s ∈ segs, s.wf) → segsContigBool lo segs hi = true →
      MlKemV5SymEngine.segsContig lo segs hi
  | lo, hi, [], _, h => by simpa [segsContigBool, MlKemV5SymEngine.segsContig] using h
  | lo, hi, s :: rest, hWf, h => by
    simp only [segsContigBool, Bool.and_eq_true, beq_iff_eq] at h
    have hS := hWf s List.mem_cons_self
    have hR := segsContig_of_bool (fun x hx => hWf x (List.mem_cons_of_mem _ hx)) h.2
    cases s with
    | uninit _ _ | zero _ _ => rcases h with ⟨rfl, _⟩; exact ⟨rfl, hS, hR⟩
    | init _ _ _ => rcases h with ⟨rfl, _⟩; exact ⟨rfl, hS.1, hS.2, hR⟩

private theorem interpStackSegs_of_allZero (base : BitVec 64) :
    ∀ {lo hi : Nat} {segs : List MlKemV5SymEngine.StackSeg},
      MlKemV5SymEngine.segsContig lo segs hi → segsAllZero segs = true → hi - lo ≤ 2 ^ 64 →
      MlKemV5SymEngine.interpStackSegs base segs = ptsTo (base + BitVec.ofNat 64 lo) .full (List.replicate (hi - lo) 0#8)
  | lo, hi, [], hC, _, _ => by have : lo = hi := hC; subst this; simp [MlKemV5SymEngine.interpStackSegs, AtomSep.ptsTo_nil]
  | _, _, .uninit _ _ :: _, _, hZ, _ => by cases hZ
  | lo, hi, .zero sOff sLen :: rest, hC, hZ, hBnd => by
    rcases hC with ⟨rfl, _, hR⟩; have hLe := MlKemV5SymEngine.segsContig_end_le hR
    rw [MlKemV5SymEngine.interpStackSegs, MlKemV5SymEngine.StackSeg.interp, interpStackSegs_of_allZero base hR hZ (by omega)]
    have hA := AtomSep.ptsTo_append (addr := base + BitVec.ofNat 64 sOff) (dq := .full)
      (bs1 := List.replicate sLen 0#8) (bs2 := List.replicate (hi - (sOff + sLen)) 0#8) (by simp; omega)
    rw [List.length_replicate, MlKemV5SymEngine.bv64_add_ofNat_add, ← List.replicate_add, show sLen + (hi - (sOff + sLen)) = hi - sOff by omega] at hA
    exact hA.symm
  | lo, hi, .init sOff sLen bs0 :: rest, hC, hZ, hBnd => by
    rcases hC with ⟨rfl, hL0, _, hR⟩; simp only [segsAllZero, Bool.and_eq_true] at hZ
    have hLe := MlKemV5SymEngine.segsContig_end_le hR
    have hBs0 : bs0 = List.replicate sLen 0#8 := by
      rw [← hL0]; exact List.eq_replicate_iff.mpr ⟨rfl, fun b hb => beq_iff_eq.mp (List.all_eq_true.mp hZ.1 b hb)⟩
    rw [MlKemV5SymEngine.interpStackSegs, MlKemV5SymEngine.StackSeg.interp, hBs0, interpStackSegs_of_allZero base hR hZ.2 (by omega)]
    have hA := AtomSep.ptsTo_append (addr := base + BitVec.ofNat 64 sOff) (dq := .full)
      (bs1 := List.replicate sLen 0#8) (bs2 := List.replicate (hi - (sOff + sLen)) 0#8) (by simp; omega)
    rw [List.length_replicate, MlKemV5SymEngine.bv64_add_ofNat_add, ← List.replicate_add, show sLen + (hi - (sOff + sLen)) = hi - sOff by omega] at hA
    exact hA.symm

private theorem stepSegStore_wf {bases : Nat → BitVec 64} {off : Nat} {w : MemW} {ev : MlKemV5SymEngine.ExtVal} :
    ∀ {segs segs' : List MlKemV5SymEngine.StackSeg}, (∀ s ∈ segs, s.wf) →
      MlKemV5SymEngine.stepSegStore bases segs off w ev = some segs' → ∀ s ∈ segs', s.wf
  | [], _, _, h => by cases h
  | .uninit sOff sLen :: rest, segs', hWf, h | .zero sOff sLen :: rest, segs', hWf, h => by
    simp only [MlKemV5SymEngine.stepSegStore] at h
    by_cases hC : (Nat.ble sOff off && Nat.ble (off + w.bytes) (sOff + sLen)) = true
    · simp only [hC, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, Nat.ble_eq] at hC; have hS := hWf _ List.mem_cons_self
      intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with ((h1 | rfl) | h3) | hTl
      · by_cases hEq : Nat.beq sOff off = true <;> simp [hEq] at h1
        subst h1; simp only [MlKemV5SymEngine.StackSeg.wf] at hS ⊢; omega
      · exact ⟨Val.encodeLE_length w _, by cases w <;> decide⟩
      · by_cases hEq : Nat.beq (off + w.bytes) (sOff + sLen) = true <;> simp [hEq] at h3
        subst h3; simp only [MlKemV5SymEngine.StackSeg.wf] at hS ⊢; omega
      · exact hWf x (List.mem_cons_of_mem _ hTl)
    · simp only [hC, Bool.false_eq_true, ↓reduceIte] at h
      cases hR : MlKemV5SymEngine.stepSegStore bases rest off w ev with
      | none => simp [hR] at h
      | some r =>
        simp [hR] at h; subst h
        exact fun x hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ hWf _ List.mem_cons_self)
          (fun hTl => stepSegStore_wf (fun y hy => hWf y (List.mem_cons_of_mem _ hy)) hR x hTl)
  | .init sOff sLen bs :: rest, segs', hWf, h => by
    simp only [MlKemV5SymEngine.stepSegStore] at h; split_ifs at h with hC
    · cases h; simp only [Bool.and_eq_true, Nat.ble_eq] at hC; have hS := hWf _ List.mem_cons_self
      exact fun x hx => (List.mem_cons.mp hx).elim
        (fun e => e.symm ▸ ⟨by rw [MlKemV5SymEngine.updateBytes_length (by rw [Val.encodeLE_length, hS.1]; omega), hS.1], hS.2⟩)
        (fun hTl => hWf x (List.mem_cons_of_mem _ hTl))
    · cases hR : MlKemV5SymEngine.stepSegStore bases rest off w ev with
      | none => simp [hR] at h
      | some r =>
        simp [hR] at h; subst h
        exact fun x hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ hWf _ List.mem_cons_self)
          (fun hTl => stepSegStore_wf (fun y hy => hWf y (List.mem_cons_of_mem _ hy)) hR x hTl)

private theorem stepSegLoad_exact :
    ∀ {segs : List MlKemV5SymEngine.StackSeg} {off : Nat} {w : MemW} {ev : MlKemV5SymEngine.ExtVal},
      MlKemV5SymEngine.stepSegLoad segs off w = some ev → MlKemV5SymEngine.extValIsExact ev = true
  | [], _, _, _, h => by cases h
  | .uninit _ _ :: rest, _, _, _, h => stepSegLoad_exact (segs := rest) h
  | .zero _ _ :: rest, _, _, _, h | .init _ _ _ :: rest, _, _, _, h => by
    simp only [MlKemV5SymEngine.stepSegLoad] at h; split_ifs at h
    · cases h; rfl
    · exact stepSegLoad_exact (segs := rest) h

private theorem stepUninitOpsFast_preserves (bases : Nat → BitVec 64) :
    ∀ {ops : List Op} {senv senv' : List MlKemV5SymEngine.ExtVal} {segs segs' : List MlKemV5SymEngine.StackSeg},
      MlKemV5SymEngine.extEnvAllExact senv = true → (∀ s ∈ segs, s.wf) →
      MlKemV5SymEngine.stepUninitOpsFast uninitCfg bases (fun _ _ => none) uninitAllocaMap ops senv segs = some (senv', segs') →
      MlKemV5SymEngine.extEnvAllExact senv' = true ∧ ∀ s ∈ segs', s.wf
  | [], _, _, _, _, hEx, hWf, h => by cases h; exact ⟨hEx, hWf⟩
  | op :: rest, senv, senv', segs, segs', hEx, hWf, h => by
    rw [MlKemV5SymEngine.stepUninitOpsFast_eq] at h
    simp only [MlKemV5SymEngine.stepUninitOps, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨s1, segs1⟩, hOp, hRest⟩; rw [← MlKemV5SymEngine.stepUninitOpsFast_eq] at hRest
    have ⟨hEx1, hWf1⟩ : MlKemV5SymEngine.extEnvAllExact s1 = true ∧ ∀ s ∈ segs1, s.wf := by
      cases op with
      | pure p avs =>
        simp only [MlKemV5SymEngine.stepUninitOp] at hOp
        cases hP : MlKemV5SymEngine.stepExtPure { uninitCfg with allowAny := false } (fun _ _ => none) uninitAllocaMap p
            (avs.map (MlKemV5SymEngine.extEnvGet senv)) <;> simp [hP] at hOp
        rename_i ev; rcases hOp with ⟨hE, rfl, rfl⟩
        exact ⟨by simp [MlKemV5SymEngine.extEnvAllExact, hE, hEx], hWf⟩
      | isaRaw id avs =>
        simp only [MlKemV5SymEngine.stepUninitOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hOp
        rcases hOp with ⟨vals, _, outs, _, hEq⟩; cases hEq
        have hExA : ∀ vs : List Val, MlKemV5SymEngine.extEnvAllExact (vs.map .val ++ senv) = true := fun vs => by
          induction vs with | nil => exact hEx | cons _ _ ih => simp [MlKemV5SymEngine.extEnvAllExact, MlKemV5SymEngine.extValIsExact, ih]
        exact ⟨hExA _, hWf⟩
      | load w av =>
        simp only [MlKemV5SymEngine.stepUninitOp] at hOp
        cases hG : MlKemV5SymEngine.extEnvGet senv av <;> simp [hG] at hOp
        rename_i i off; cases i with | succ _ => simp at hOp | zero =>
          simp only [Option.map_eq_some_iff] at hOp; rcases hOp with ⟨ev, hL, hEq⟩; cases hEq
          exact ⟨by simp [MlKemV5SymEngine.extEnvAllExact, stepSegLoad_exact hL, hEx], hWf⟩
      | store w av vv =>
        simp only [MlKemV5SymEngine.stepUninitOp] at hOp
        cases hG : MlKemV5SymEngine.extEnvGet senv av <;> simp [hG] at hOp
        rename_i i off; cases i with | succ _ => simp at hOp | zero =>
          split_ifs at hOp; simp only [Option.map_eq_some_iff] at hOp
          rcases hOp with ⟨sg', hSt, hEq⟩; cases hEq
          exact ⟨hEx, stepSegStore_wf hWf hSt⟩
      | _ => simp [MlKemV5SymEngine.stepUninitOp] at hOp
    exact stepUninitOpsFast_preserves bases hEx1 hWf1 hRest

private theorem stepSegStore_val_bases (b1 b2 : Nat → BitVec 64) (segs : List MlKemV5SymEngine.StackSeg) (off : Nat) (w : MemW) (v : Val) :
    MlKemV5SymEngine.stepSegStore b1 segs off w (.val v) = MlKemV5SymEngine.stepSegStore b2 segs off w (.val v) := by
  induction segs with
  | nil => rfl
  | cons s rest ih => cases s <;> simp [MlKemV5SymEngine.stepSegStore, MlKemV5SymEngine.ExtVal.eval, ih]

private theorem strictExtList_eq {α β : Type} : ∀ (xs : List α) (k : List α → β), MlKemV5SymEngine.strictExtList xs k = k xs
  | [], _ => rfl | _ :: xs, k => strictExtList_eq xs fun xs' => k (_ :: xs')

private theorem extEnvEq_sound : ∀ {xs ys : List MlKemV5SymEngine.ExtVal}, extEnvEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [extEnvEq, Bool.and_eq_true] at h
    have hxy : x = y := by cases x <;> cases y <;> simp [extValEq] at h ⊢; exact h.1; exact h.1
    exact congrArg₂ (· :: ·) hxy (extEnvEq_sound h.2)
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem stepConcreteOps_to_fast (bases : Nat → BitVec 64) :
    ∀ {ops : List Op} {senv senv' : List MlKemV5SymEngine.ExtVal} {segs segs' : List MlKemV5SymEngine.StackSeg},
      stepConcreteOps ops senv segs = some (senv', segs') →
      MlKemV5SymEngine.stepUninitOpsFast uninitCfg bases (fun _ _ => none) uninitAllocaMap ops senv segs = some (senv', segs')
  | [], _, _, _, _, h => by cases h; rfl
  | op :: rest, senv, senv', segs, segs', h => by
    rw [MlKemV5SymEngine.stepUninitOpsFast_eq]; simp only [stepConcreteOps] at h; split_ifs at h with hOk
    cases hOp : MlKemV5SymEngine.stepUninitOp uninitCfg (fun _ => 0#64) (fun _ _ => none) uninitAllocaMap op senv segs with
    | none => rw [hOp] at h; cases h
    | some p =>
      rcases p with ⟨s1, sg1⟩
      simp only [hOp, MlKemV5SymEngine.strictExtHead_eq, strictExtList_eq] at h
      have hOpB : MlKemV5SymEngine.stepUninitOp uninitCfg bases (fun _ _ => none) uninitAllocaMap op senv segs = some (s1, sg1) := by
        cases op with
        | store w av vv =>
          cases hv : MlKemV5SymEngine.extEnvGet senv vv <;> simp [hv] at hOk
          simp only [MlKemV5SymEngine.stepUninitOp, hv] at hOp ⊢
          cases ha : MlKemV5SymEngine.extEnvGet senv av with
          | ptr i off =>
            cases i with
            | zero => simp only [ha] at hOp ⊢; rw [stepSegStore_val_bases bases (fun _ => 0#64)]; exact hOp
            | succ _ => simp [ha] at hOp
          | _ => simp [ha] at hOp
        | _ => exact hOp
      simp only [MlKemV5SymEngine.stepUninitOps, hOpB, Option.bind_some]
      rw [← MlKemV5SymEngine.stepUninitOpsFast_eq]; exact stepConcreteOps_to_fast bases h

private theorem insertSeg_mem {seg x : MlKemV5SymEngine.StackSeg} :
    ∀ {segs : List MlKemV5SymEngine.StackSeg}, x ∈ insertSeg seg segs ↔ x = seg ∨ x ∈ segs
  | [] => by simp [insertSeg]
  | s :: rest => by
    unfold insertSeg; split_ifs
    · simp [List.mem_cons]
    · simp only [List.mem_cons, insertSeg_mem]; tauto

private theorem interpStackSegs_insertSeg (ab0 : BitVec 64) (seg : MlKemV5SymEngine.StackSeg) :
    ∀ segs, MlKemV5SymEngine.interpStackSegs ab0 (insertSeg seg segs) = seg.interp ab0 ∗ MlKemV5SymEngine.interpStackSegs ab0 segs
  | [] => by simp [insertSeg, MlKemV5SymEngine.interpStackSegs]
  | s :: rest => by
    unfold insertSeg; split_ifs
    · rfl
    · simp only [MlKemV5SymEngine.interpStackSegs, interpStackSegs_insertSeg ab0 seg rest]
      rw [← AtomSep.sepConj_assoc, sepConj_comm (s.interp ab0), AtomSep.sepConj_assoc]

private theorem insertPtrSegs_props (bases : Nat → BitVec 64) (ab0 : BitVec 64) :
    ∀ (ptrs : List (Nat × Nat × Nat)) (segs : List MlKemV5SymEngine.StackSeg),
      (∀ s ∈ segs, s.wf) →
      (∀ s ∈ insertPtrSegs bases segs ptrs, s.wf) ∧
      MlKemV5SymEngine.interpStackSegs ab0 (insertPtrSegs bases segs ptrs) =
        MlKemV5SymEngine.interpStackSegs ab0 segs ∗ interpPtrSlots bases ab0 ptrs ∧
      (∀ d bi p, (d, bi, p) ∈ ptrs →
        MlKemV5SymEngine.StackSeg.init d 8 (Val.encodeLE .w64 (.int .w64 (bases bi + BitVec.ofNat 64 p))) ∈ insertPtrSegs bases segs ptrs) ∧
      (insertPtrSegs bases segs ptrs).map (fun s => (s.startOff, s.endOff)) =
        (insertPtrSegs (fun _ => 0#64) segs ptrs).map (fun s => (s.startOff, s.endOff))
  | [], segs, hWf => ⟨hWf, by simp [insertPtrSegs, interpPtrSlots, sepConj_emp], (fun _ _ _ h => nomatch h), rfl⟩
  | (d, bi, p) :: rest, segs, hWf => by
    let segB := MlKemV5SymEngine.StackSeg.init d 8 (Val.encodeLE .w64 (.int .w64 (bases bi + BitVec.ofNat 64 p)))
    let seg0 := MlKemV5SymEngine.StackSeg.init d 8 (Val.encodeLE .w64 (.int .w64 ((0#64 : BitVec 64) + BitVec.ofNat 64 p)))
    have hWf1 : ∀ s ∈ insertSeg segB segs, s.wf := fun s hs =>
      (insertSeg_mem.mp hs).elim (fun h => h ▸ ⟨rfl, by decide⟩) (hWf s)
    have ⟨hW, hI, hM, hMap⟩ := insertPtrSegs_props bases ab0 rest (insertSeg segB segs) hWf1
    have hMapStep : ∀ (sA sB : MlKemV5SymEngine.StackSeg) (lA lB : List MlKemV5SymEngine.StackSeg),
        sA.startOff = sB.startOff → sA.endOff = sB.endOff →
        lA.map (fun s => (s.startOff, s.endOff)) = lB.map (fun s => (s.startOff, s.endOff)) →
        (insertSeg sA lA).map (fun s => (s.startOff, s.endOff)) = (insertSeg sB lB).map (fun s => (s.startOff, s.endOff)) := by
      intro sA sB lA lB hSt hEn hL
      induction lA generalizing lB with
      | nil => cases lB with | nil => simp [insertSeg, hSt, hEn] | cons _ _ => simp at hL
      | cons a xs ih =>
        cases lB with | nil => simp at hL | cons b bs =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hL
          simp only [insertSeg, hSt, hL.1.1]; split_ifs
          · simp [List.map_cons, hSt, hEn, hL.1.1, hL.1.2, hL.2]
          · simp [List.map_cons, hL.1.1, hL.1.2, ih bs hL.2]
    have hMapRest : ∀ (ps : List (Nat × Nat × Nat)) (lA lB : List MlKemV5SymEngine.StackSeg),
        lA.map (fun s => (s.startOff, s.endOff)) = lB.map (fun s => (s.startOff, s.endOff)) →
        (insertPtrSegs (fun _ => 0#64) lA ps).map (fun s => (s.startOff, s.endOff)) =
        (insertPtrSegs (fun _ => 0#64) lB ps).map (fun s => (s.startOff, s.endOff)) := by
      intro ps; induction ps with
      | nil => exact fun _ _ h => h
      | cons _ _ ih => exact fun _ _ h => ih _ _ (hMapStep _ _ _ _ rfl rfl h)
    refine ⟨hW, ?_, fun d' bi' p' hm => ?_, hMap.trans (hMapRest rest _ _ (hMapStep segB seg0 segs segs rfl rfl rfl))⟩
    · simp only [insertPtrSegs, hI, interpStackSegs_insertSeg, interpPtrSlots, segB, MlKemV5SymEngine.StackSeg.interp]
      rw [← AtomSep.sepConj_assoc, sepConj_comm (ptsTo _ .full _), AtomSep.sepConj_assoc]
    · rcases List.mem_cons.mp hm with hEq | hTl
      · rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩; rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
        have hKeep : ∀ (ps : List (Nat × Nat × Nat)) (l : List MlKemV5SymEngine.StackSeg), segB ∈ l → segB ∈ insertPtrSegs bases l ps := by
          intro ps; induction ps with | nil => exact fun _ h => h | cons _ _ ih => exact fun _ h => ih _ (insertSeg_mem.mpr (Or.inr h))
        exact hKeep rest _ (insertSeg_mem.mpr (Or.inl rfl))
      · exact hM d' bi' p' hTl

private theorem segsContigBool_of_map_eq : ∀ {lo hi : Nat} {l1 l2 : List MlKemV5SymEngine.StackSeg},
    l1.map (fun s => (s.startOff, s.endOff)) = l2.map (fun s => (s.startOff, s.endOff)) →
    segsContigBool lo l2 hi = segsContigBool lo l1 hi
  | _, _, [], [], _ => rfl
  | lo, hi, a :: xs, b :: bs, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    simp only [segsContigBool, h.1.1, h.1.2, segsContigBool_of_map_eq h.2]
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by simp at h

private theorem stackMatchesSegs_get_init {lo off len : Nat} {stack bs : List (BitVec 8)} :
    ∀ {segs : List MlKemV5SymEngine.StackSeg},
      MlKemV5SymEngine.stackMatchesSegs lo stack segs →
      MlKemV5SymEngine.StackSeg.init off len bs ∈ segs → (stack.drop (off - lo)).take len = bs
  | [], _, h => nomatch h
  | .uninit _ _ :: _, hM, hMem => (List.mem_cons.mp hMem).elim (fun h => by cases h) (stackMatchesSegs_get_init hM)
  | .zero _ _ :: _, hM, hMem => (List.mem_cons.mp hMem).elim (fun h => by cases h) (stackMatchesSegs_get_init hM.2)
  | .init _ _ _ :: _, hM, hMem => (List.mem_cons.mp hMem).elim (fun h => by cases h; exact hM.1) (stackMatchesSegs_get_init hM.2)

private theorem wpOps_of_stepStackCallOps
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {k : List Val → SepProp} {R : SepProp}
    {bases : Nat → BitVec 64} (hB0 : bases 0 = ab 0)
    (hab : (ab 0).toNat + 29968 ≤ 2 ^ 64) :
    ∀ (fuel : Nat) (ops tailOps : List Op)
      {senv senv' : List MlKemV5SymEngine.ExtVal} {segs segs' : List MlKemV5SymEngine.StackSeg}
      {ptrs ptrs' : List (Nat × Nat × Nat)},
      MlKemV5SymEngine.extEnvAllExact senv = true → (∀ s ∈ segs, s.wf) →
      stepStackCallOps fuel ops senv segs ptrs = some (senv', segs', ptrs') →
      (MlKemV5SymEngine.extEnvAllExact senv' = true → (∀ s ∈ segs', s.wf) →
        (MlKemV5SymEngine.interpStackSegs (ab 0) segs' ∗ interpPtrSlots bases (ab 0) ptrs' ∗ R) ⊢
          ProofLib.V4.wpOps arm64V4Arch .erased (genKpDivEnvCtx pl) cfg ab (fun o _ => onExit o)
            tailOps (senv'.map (MlKemV5SymEngine.ExtVal.eval bases)) k) →
      (MlKemV5SymEngine.interpStackSegs (ab 0) segs ∗ interpPtrSlots bases (ab 0) ptrs ∗ R) ⊢
        ProofLib.V4.wpOps arm64V4Arch .erased (genKpDivEnvCtx pl) cfg ab (fun o _ => onExit o)
          (ops ++ tailOps) (senv.map (MlKemV5SymEngine.ExtVal.eval bases)) k
  | 0, _, _, _, _, _, _, _, _, _, _, hStep, _ => by cases hStep
  | fuel + 1, ops, tailOps, senv, senv', segs, segs', ptrs, ptrs', hEx, hWf, hStep, hCont => by
    unfold stepStackCallOps at hStep
    cases hSp : splitFirstEvent ops with
    | mk pre tail =>
      rw [hSp] at hStep; dsimp only at hStep
      cases tail with
      | none =>
        rw [splitFirstEvent_none hSp]
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hStep
        rcases hStep with ⟨⟨s1, sg1⟩, hC, rfl, rfl, rfl⟩
        have hF := stepConcreteOps_to_fast bases hC
        have ⟨hEx', hWf'⟩ := stepUninitOpsFast_preserves bases hEx hWf hF
        rw [← hB0]
        exact MlKemV5SymEngine.wpOps_of_stepUninitOpsFast (ecfg := uninitCfg)
          (fun h => by cases h) (fun _ _ _ h => by cases h) (uninitAllocaMap_sound hB0)
          hEx hWf hF (by rw [hB0]; exact hCont hEx' hWf')
      | some evRest =>
        rcases evRest with ⟨ev, rest⟩
        rw [splitFirstEvent_some hSp, List.append_assoc, List.cons_append]
        cases hPreC : stepConcreteOps pre senv segs with | none => simp [hPreC] at hStep | some p1 =>
        rcases p1 with ⟨s1, segs1⟩; simp only [hPreC] at hStep
        have hPre := stepConcreteOps_to_fast bases hPreC
        have ⟨hEx1, hWf1⟩ := stepUninitOpsFast_preserves bases hEx hWf hPre
        rw [← hB0]
        refine MlKemV5SymEngine.wpOps_of_stepUninitOpsFast (ecfg := uninitCfg)
          (fun h => by cases h) (fun _ _ _ h => by cases h) (uninitAllocaMap_sound hB0) hEx hWf hPre ?_
        rw [hB0]
        have hAsPtr0 : ∀ {e : MlKemV5SymEngine.ExtVal} {o : Nat}, asPtr0 e = some o → e = .ptr 0 o := fun h => by unfold asPtr0 at h; split at h <;> cases h; rfl
        have hAsU64 : ∀ {e : MlKemV5SymEngine.ExtVal} {v : BitVec 64}, asU64 e = some v → e = .val (.int .w64 v) := fun h => by unfold asU64 at h; split at h <;> cases h; rfl
        have hM1 := MlKemV5SymEngine.extEnvMatches_map_eval hEx1 (bases := bases)
        cases ev with
        | storeW64 av vv =>
          simp only [StackEvent.toOp]
          have hValStore : ∀ (v : Val), MlKemV5SymEngine.extEnvGet s1 vv = .val v →
              (match MlKemV5SymEngine.stepUninitOp uninitCfg (fun _ => 0#64) (fun _ _ => none) uninitAllocaMap (.store .w64 av vv) s1 segs1 with
               | some (s2, segs2) => stepStackCallOps fuel rest s2 segs2 ptrs | none => none) = some (senv', segs', ptrs') →
              (MlKemV5SymEngine.interpStackSegs (ab 0) segs1 ∗ interpPtrSlots bases (ab 0) ptrs ∗ R) ⊢
                ProofLib.V4.wpOps arm64V4Arch .erased (genKpDivEnvCtx pl) cfg ab (fun o _ => onExit o)
                  (.store .w64 av vv :: (rest ++ tailOps)) (s1.map (MlKemV5SymEngine.ExtVal.eval bases)) k := by
            intro v hv0 hStM
            cases hSt : MlKemV5SymEngine.stepUninitOp uninitCfg (fun _ => 0#64) (fun _ _ => none) uninitAllocaMap (.store .w64 av vv) s1 segs1 with
            | none => simp [hSt] at hStM | some p2 =>
            simp only [hSt] at hStM; rcases p2 with ⟨s2, segs2⟩
            have hF1 := stepConcreteOps_to_fast bases (by simp [stepConcreteOps, hv0, hSt, MlKemV5SymEngine.strictExtHead_eq, strictExtList_eq] : stepConcreteOps [.store .w64 av vv] s1 segs1 = some (s2, segs2))
            have ⟨hEx2, hWf2⟩ := stepUninitOpsFast_preserves bases hEx1 hWf1 hF1
            rw [show (.store .w64 av vv :: (rest ++ tailOps)) = [.store .w64 av vv] ++ (rest ++ tailOps) from rfl, ← hB0]
            exact MlKemV5SymEngine.wpOps_of_stepUninitOpsFast (ecfg := uninitCfg) (fun h => by cases h) (fun _ _ _ h => by cases h)
              (uninitAllocaMap_sound hB0) hEx1 hWf1 hF1 (by rw [hB0]; exact wpOps_of_stepStackCallOps hB0 hab fuel rest tailOps hEx2 hWf2 hStM hCont)
          cases hd0 : asPtr0 (MlKemV5SymEngine.extEnvGet s1 av) with
          | none =>
            cases hv0 : MlKemV5SymEngine.extEnvGet s1 vv <;> simp [hd0, hv0] at hStep
            exact hValStore _ hv0 hStep
          | some d =>
            cases hv0 : MlKemV5SymEngine.extEnvGet s1 vv with
            | val v => simp only [hd0, hv0] at hStep; exact hValStore v hv0 hStep
            | ptr bi pOff =>
              simp only [hd0, hv0] at hStep; split_ifs at hStep with hDBnd hCtg
              have hd := hAsPtr0 hd0
              have hMd : (ProofLib.V4.envGet (s1.map (MlKemV5SymEngine.ExtVal.eval bases)) av).as64 = ab 0 + BitVec.ofNat 64 d := by
                have := MlKemV5SymEngine.extEnvGet_matches hM1 av; rw [hd] at this
                have hEq : ProofLib.V4.envGet (s1.map (MlKemV5SymEngine.ExtVal.eval bases)) av = .int .w64 (ab 0 + BitVec.ofNat 64 d) := by simpa [MlKemV5SymEngine.ExtVal.Matches, hB0] using this
                rw [hEq]
              have hMv : ProofLib.V4.envGet (s1.map (MlKemV5SymEngine.ExtVal.eval bases)) vv = .int .w64 (bases bi + BitVec.ofNat 64 pOff) := by
                have := MlKemV5SymEngine.extEnvGet_matches hM1 vv; rw [hv0] at this; exact this
              have ⟨hWfPre, hWfMid, hWfPost⟩ := partitionSegs_wf d (d + 8) hWf1
              have hPartEq := MlKemV5SymEngine.partitionSegs_interp (ab 0) d (d + 8) hWf1
              rcases hPD : MlKemV5SymEngine.partitionSegs d (d + 8) segs1 with ⟨preD, midD, postD⟩
              rw [hPD] at hStep hCtg hPartEq hWfPre hWfMid hWfPost; dsimp only at hStep hCtg hPartEq hWfPre hWfMid hWfPost
              have hToU := MlKemV5SymEngine.interpStackSegs_to_uninit (ab 0) (segsContig_of_bool hWfMid hCtg) (by omega)
              rw [show d + 8 - d = 8 from by omega] at hToU
              refine ProofLib.Arm64.V4.wpOps_cons_store_bupd_uninit_erased (w := .w64) (addr := ab 0 + BitVec.ofNat 64 d)
                (F := MlKemV5SymEngine.interpStackSegs (ab 0) (preD ++ postD) ∗ interpPtrSlots bases (ab 0) ptrs ∗ R) hMd ?_ ?_
              · rw [hPartEq, MlKemV5SymEngine.interpStackSegs_append]
                exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hToU) (arm64V4Arch.logic.bupd_frame_r _ _))
              · rw [hMv]
                refine Entails.trans ?_ (wpOps_of_stepStackCallOps hB0 hab fuel rest tailOps hEx1
                  (fun s hs => (List.mem_append.mp hs).elim (hWfPre s) (hWfPost s)) hStep hCont)
                simp only [interpPtrSlots]; sep_perm
            | _ => simp [hd0, hv0] at hStep
        | call sym cc args =>
          simp only [StackEvent.toOp]
          cases hUc : isUninitCall sym cc args with | none => simp [hUc] at hStep | some uc =>
          rcases uc with ⟨isCpy, dv, sv, lv⟩; simp only [hUc] at hStep
          cases hd0 : asPtr0 (MlKemV5SymEngine.extEnvGet s1 dv) with | none => simp [hd0] at hStep | some d =>
          cases hl0 : asU64 (MlKemV5SymEngine.extEnvGet s1 lv) with | none => simp [hd0, hl0] at hStep | some n =>
          simp only [hd0, hl0] at hStep
          have hd := hAsPtr0 hd0; have hl := hAsU64 hl0
          have hEnv2 : (.int .w64 (ab 0 + BitVec.ofNat 64 d) :: s1.map (MlKemV5SymEngine.ExtVal.eval bases)) =
              (.ptr 0 d :: s1).map (MlKemV5SymEngine.ExtVal.eval bases) := by simp only [List.map_cons, MlKemV5SymEngine.ExtVal.eval_ptr, hB0]
          have hMd : ProofLib.V4.envGet (s1.map (MlKemV5SymEngine.ExtVal.eval bases)) dv = .int .w64 (ab 0 + BitVec.ofNat 64 d) := by
            have := MlKemV5SymEngine.extEnvGet_matches hM1 dv; rw [hd] at this; simpa [MlKemV5SymEngine.ExtVal.Matches, hB0] using this
          have hMl : ProofLib.V4.envGet (s1.map (MlKemV5SymEngine.ExtVal.eval bases)) lv = .int .w64 n := by
            have := MlKemV5SymEngine.extEnvGet_matches hM1 lv; rw [hl] at this; exact this
          have hWfZero : ∀ {pre post : List MlKemV5SymEngine.StackSeg}, (∀ s ∈ pre, s.wf) → (∀ s ∈ post, s.wf) →
              ∀ x ∈ pre ++ [.zero d n.toNat] ++ post, x.wf := fun hP hQ x hx => by
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with (h1 | rfl) | h3
            · exact hP x h1
            · simp [MlKemV5SymEngine.StackSeg.wf]; omega
            · exact hQ x h3
          cases isCpy with
          | false =>
            simp only [Bool.not_false, ↓reduceIte] at hStep
            cases hc0 : asU64 (MlKemV5SymEngine.extEnvGet s1 sv) with | none => simp [hc0] at hStep | some ch =>
            simp only [hc0] at hStep; have hc := hAsU64 hc0
            have ⟨hS0, hC1, hA3⟩ : sym = 0 ∧ cc = 1 ∧ args = [dv, sv, lv] := by unfold isUninitCall at hUc; split at hUc <;> cases hUc; exact ⟨rfl, rfl, rfl⟩
            subst hS0 hC1 hA3; split_ifs at hStep with hCond hCtg
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond; rcases hCond with ⟨hDBnd, rfl⟩
            have hMc : ProofLib.V4.envGet (s1.map (MlKemV5SymEngine.ExtVal.eval bases)) sv = .int .w64 0#64 := by
              have := MlKemV5SymEngine.extEnvGet_matches hM1 sv; rw [hc] at this; exact this
            have hArgsEv : ProofLib.V4.envGetList (s1.map (MlKemV5SymEngine.ExtVal.eval bases)) [dv, sv, lv] = [.int .w64 (ab 0 + BitVec.ofNat 64 d), .int .w64 0#64, .int .w64 n] := by
              simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hMd, hMc, hMl]
            have ⟨hWfPre, hWfMid, hWfPost⟩ := partitionSegs_wf d (d + n.toNat) hWf1
            have hPartEq := MlKemV5SymEngine.partitionSegs_interp (ab 0) d (d + n.toNat) hWf1
            rcases hPD : MlKemV5SymEngine.partitionSegs d (d + n.toNat) segs1 with ⟨preD, midD, postD⟩
            rw [hPD] at hStep hCtg hPartEq hWfPre hWfMid hWfPost; dsimp only at hStep hCtg hPartEq hWfPre hWfMid hWfPost
            have hToUninit := MlKemV5SymEngine.interpStackSegs_to_uninit (ab 0) (segsContig_of_bool hWfMid hCtg) (by omega)
            rw [show d + n.toNat - d = n.toNat from by omega] at hToUninit
            refine MlKemV5SymEngine.wpOps_cons_call_arm64 { memsetUninitV4Spec 1 with pre := fun args => |==> (memsetUninitV4Spec 1).pre args }
              (Or.inl ⟨rfl, rfl, Or.inl rfl⟩) (F := MlKemV5SymEngine.interpStackSegs (ab 0) preD ∗ MlKemV5SymEngine.interpStackSegs (ab 0) postD ∗ interpPtrSlots bases (ab 0) ptrs ∗ R) ?_ ?_
            · rw [hArgsEv, hPartEq]
              refine Entails.trans (by sep_perm) (sepConj_mono_left _ (Entails.trans hToUninit (arm64V4Arch.logic.bupd_mono ?_)))
              simp only [memsetUninitV4Spec, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
              exact pure_sepConj_intro_left (MlKemV5SymEngine.bv64_add_toNat_le hab hDBnd) (Entails.refl _)
            · intro rets; rw [hArgsEv]
              simp only [memsetUninitV4Spec, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64, show (0#64 : BitVec 64).truncate 8 = 0#8 from rfl]
              refine Entails.trans (by sep_perm : _ ⊢ ⌜rets = [.int .w64 (ab 0 + BitVec.ofNat 64 d)]⌝ ∗ _) (pure_sepConj_elim_left fun hRets => ?_)
              subst hRets; simp only [List.reverse_singleton, List.singleton_append]; rw [hEnv2]
              refine Entails.trans ?_ (wpOps_of_stepStackCallOps hB0 hab fuel rest tailOps
                (by simp [MlKemV5SymEngine.extEnvAllExact, MlKemV5SymEngine.extValIsExact, hEx1]) (hWfZero hWfPre hWfPost) hStep hCont)
              simp only [MlKemV5SymEngine.interpStackSegs_append, MlKemV5SymEngine.interpStackSegs, MlKemV5SymEngine.StackSeg.interp, sepConj_emp]; sep_perm
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
            cases hs0 : asPtr0 (MlKemV5SymEngine.extEnvGet s1 sv) with | none => simp [hs0] at hStep | some s =>
            simp only [hs0] at hStep; have hs := hAsPtr0 hs0
            have ⟨hS1, hC1, hA3⟩ : sym = 1 ∧ cc = 1 ∧ args = [dv, sv, lv] := by unfold isUninitCall at hUc; split at hUc <;> cases hUc; exact ⟨rfl, rfl, rfl⟩
            subst hS1 hC1 hA3; split_ifs at hStep with hCond hCtg
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hCond hCtg; rcases hCond with ⟨⟨hDBnd, hSBnd⟩, _⟩
            have hMs : ProofLib.V4.envGet (s1.map (MlKemV5SymEngine.ExtVal.eval bases)) sv = .int .w64 (ab 0 + BitVec.ofNat 64 s) := by
              have := MlKemV5SymEngine.extEnvGet_matches hM1 sv; rw [hs] at this; simpa [MlKemV5SymEngine.ExtVal.Matches, hB0] using this
            have hArgsEv : ProofLib.V4.envGetList (s1.map (MlKemV5SymEngine.ExtVal.eval bases)) [dv, sv, lv] = [.int .w64 (ab 0 + BitVec.ofNat 64 d), .int .w64 (ab 0 + BitVec.ofNat 64 s), .int .w64 n] := by
              simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hMd, hMs, hMl]
            have ⟨hWfPreD, hWfMidD, hWfPostD⟩ := partitionSegs_wf d (d + n.toNat) hWf1
            have hPartD := MlKemV5SymEngine.partitionSegs_interp (ab 0) d (d + n.toNat) hWf1
            rcases hPD : MlKemV5SymEngine.partitionSegs d (d + n.toNat) segs1 with ⟨preD, midD, postD⟩
            rw [hPD] at hStep hCtg hPartD hWfPreD hWfMidD hWfPostD; dsimp only at hStep hCtg hPartD hWfPreD hWfMidD hWfPostD
            have hWfRestD : ∀ x ∈ preD ++ postD, x.wf := fun x hx => (List.mem_append.mp hx).elim (hWfPreD x) (hWfPostD x)
            have ⟨hWfPreS, hWfMidS, hWfPostS⟩ := partitionSegs_wf s (s + n.toNat) hWfRestD
            have hPartS := MlKemV5SymEngine.partitionSegs_interp (ab 0) s (s + n.toNat) hWfRestD
            rcases hPS : MlKemV5SymEngine.partitionSegs s (s + n.toNat) (preD ++ postD) with ⟨preS, midS, postS⟩
            rw [hPS] at hCtg hPartS hWfPreS hWfMidS hWfPostS; dsimp only at hCtg hPartS hWfPreS hWfMidS hWfPostS
            have hToUninit := MlKemV5SymEngine.interpStackSegs_to_uninit (ab 0) (segsContig_of_bool hWfMidD hCtg.1.1) (by omega)
            rw [show d + n.toNat - d = n.toNat from by omega] at hToUninit
            have hMidSEq := interpStackSegs_of_allZero (ab 0) (segsContig_of_bool hWfMidS hCtg.1.2) hCtg.2 (by omega)
            rw [show s + n.toNat - s = n.toNat from by omega] at hMidSEq
            let srcBs := List.replicate n.toNat (0#8 : BitVec 8)
            refine MlKemV5SymEngine.wpOps_cons_call_arm64 { memcpyUninitV4Spec 1 .full srcBs with pre := fun args => |==> (memcpyUninitV4Spec 1 .full srcBs).pre args }
              (Or.inr (Or.inl ⟨rfl, rfl, srcBs, Or.inl rfl⟩)) (F := MlKemV5SymEngine.interpStackSegs (ab 0) preS ∗ MlKemV5SymEngine.interpStackSegs (ab 0) postS ∗ interpPtrSlots bases (ab 0) ptrs ∗ R) ?_ ?_
            · rw [hArgsEv, hPartD]
              refine Entails.trans (show _ ⊢ MlKemV5SymEngine.interpStackSegs (ab 0) (preD ++ postD) ∗ (MlKemV5SymEngine.interpStackSegs (ab 0) midD ∗ interpPtrSlots bases (ab 0) ptrs ∗ R) by rw [MlKemV5SymEngine.interpStackSegs_append]; sep_perm) ?_
              rw [hPartS, hMidSEq]
              refine Entails.trans (by sep_perm) (sepConj_mono_left _ (Entails.trans (sepConj_mono_left (ptsTo (ab 0 + BitVec.ofNat 64 s) .full srcBs) hToUninit)
                (Entails.trans (arm64V4Arch.logic.bupd_frame_r _ _) (arm64V4Arch.logic.bupd_mono ?_))))
              simp only [memcpyUninitV4Spec, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
              exact pure_sepConj_intro_left ⟨by simp [srcBs], MlKemV5SymEngine.bv64_add_toNat_le hab hDBnd, MlKemV5SymEngine.bv64_add_toNat_le hab hSBnd⟩ (Entails.refl _)
            · intro rets; rw [hArgsEv]
              simp only [memcpyUninitV4Spec, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
              refine Entails.trans (by sep_perm : _ ⊢ ⌜rets = [.int .w64 (ab 0 + BitVec.ofNat 64 d)]⌝ ∗ _) (pure_sepConj_elim_left fun hRets => ?_)
              subst hRets; simp only [List.reverse_singleton, List.singleton_append]; rw [hEnv2]
              refine Entails.trans ?_ (wpOps_of_stepStackCallOps hB0 hab fuel rest tailOps
                (by simp [MlKemV5SymEngine.extEnvAllExact, MlKemV5SymEngine.extValIsExact, hEx1]) (hWfZero hWfPreD hWfPostD) hStep hCont)
              have hBack : (MlKemV5SymEngine.interpStackSegs (ab 0) preS ∗ ptsTo (ab 0 + BitVec.ofNat 64 s) .full srcBs ∗ MlKemV5SymEngine.interpStackSegs (ab 0) postS) =
                  (MlKemV5SymEngine.interpStackSegs (ab 0) preD ∗ MlKemV5SymEngine.interpStackSegs (ab 0) postD) := by rw [← hMidSEq, ← hPartS, MlKemV5SymEngine.interpStackSegs_append]
              simp only [MlKemV5SymEngine.interpStackSegs_append, MlKemV5SymEngine.interpStackSegs, MlKemV5SymEngine.StackSeg.interp, sepConj_emp]
              refine Entails.trans (by sep_perm : _ ⊢ (MlKemV5SymEngine.interpStackSegs (ab 0) preS ∗ ptsTo (ab 0 + BitVec.ofNat 64 s) .full srcBs ∗
                  MlKemV5SymEngine.interpStackSegs (ab 0) postS) ∗ (ptsTo (ab 0 + BitVec.ofNat 64 d) .full srcBs ∗ interpPtrSlots bases (ab 0) ptrs ∗ R)) ?_
              rw [hBack]; sep_perm

private def b1Env67 : List MlKemV5SymEngine.ExtVal := [
  .ptr 0 2256, .ptr 0 17424, .val (.int .w64 0x410#64), .val (.int .w64 6208#64),
  .val (.int .w32 0x1840#32), .ptr 0 2256, .ptr 0 16384, .ptr 0 8464,
  .ptr 0 8464, .ptr 0 168, .ptr 0 10032, .val (.int .w64 0x730#64),
  .ptr 0 8464, .ptr 0 8464, .val (.int .w64 1568#64), .val (.int .w32 0x620#32),
  .ptr 0 8192, .val (.int .w64 6208#64), .val (.int .w32 0x1840#32), .ptr 0 17424,
  .ptr 0 17424, .val (.int .w64 0x410#64), .ptr 0 16384, .ptr 0 17424,
  .val (.int .w64 0x410#64), .val (.int .w64 6176#64), .val (.int .w32 0x1820#32), .ptr 0 2256,
  .ptr 0 16384, .ptr 0 2256, .ptr 0 8400, .ptr 0 8416,
  .ptr 0 11584, .ptr 0 11568, .ptr 0 2256, .val (.int .w64 6144#64),
  .val (.int .w32 0x1800#32), .val (.int .w64 0#64), .val (.int .w32 0#32), .val (.int .w32 0#32),
  .val (.int .w32 0#32), .ptr 0 2256, .val (.v128 0#128), .ptr 0 10032,
  .ptr 0 23600, .ptr 0 23616, .val (.int .w64 1536#64), .val (.int .w32 0x600#32),
  .ptr 0 25200, .val (.int .w64 0x270#64), .ptr 0 10032, .val (.int .w64 0x730#64),
  .ptr 0 24576, .ptr 0 8192, .val (.v128 0#128), .ptr 0 25200,
  .ptr 0 26720, .ptr 0 160, .val (.v128 0#128), .ptr 0 30032,
  .ptr 0 27888, .ptr 0 10032, .ptr 0 27888, .ptr 0 28152,
  .ptr 1 0, .ptr 0 10296, .val (.int .w64 0x400#64), .val (.int .w64 0#64),
  .ptr 0 25200]

private def checkB0B1 (fn : V4Fn) : Bool :=
  match fn.blocks[0]?, fn.blocks[1]? with
  | some b0, some b1 =>
    match stepStackCallOps 60 b0.ops [.ptr 2 0, .ptr 1 0] [.uninit 0 29968] [], b0.term with
    | some (e0, s0, p0), .br 1 idxs =>
      let b1Args := idxs.map (MlKemV5SymEngine.extEnvGet e0)
      MlKemV5SymEngine.extEnvAllExact b1Args && MlKemV5SymEngine.extEnvAllExact b1Args.reverse &&
      match stepStackCallOps 60 (b1.ops.take 67) b1Args.reverse s0 p0 with
      | some (e1, s1, p1) =>
        extEnvEq e1 b1Env67 && p1.contains (160, 0, 10296) &&
        segsContigBool 0 (insertPtrSegs (fun _ => 0#64) s1 p1) 29968
      | none => false
    | _, _ => false
  | _, _ => false

private theorem checkB0B1_ok : checkB0B1 mlkemV5GenKp_l1 = true := by decide +kernel

private theorem step_b0_b1_calls
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp}
    (hFold : ∀ b vs, wpBlockStep arm64V4Arch .erased (genKpDivEnvCtx pl) cfg mlkemV5GenKp_l1 ab
      post tailPost (fun o _ => onExit o) jump b vs ⊢ jump b vs)
    {dqSeed : Dfrac} {seedPtr outPtr : BitVec 64} {seed : List.Vector (BitVec 8) 64} {F : SepProp}
    (hab : (ab 0).toNat + 29968 ≤ 2 ^ 64)
    (hNext : ∀ stack0 : List (BitVec 8), stack0.length = 29968 →
      (stack0.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)) →
      (ptsTo (ab 0) .full stack0 ∗ ptsTo seedPtr dqSeed seed.toList ∗ F) ⊢
        ProofLib.V4.wpOps arm64V4Arch .erased (genKpDivEnvCtx pl) cfg ab (fun o _ => onExit o)
          ((mlkemV5GenKp_l1.blocks[1]!).ops.drop 67)
          (b1Env67.map (MlKemV5SymEngine.ExtVal.eval (fun i => if i == 0 then ab 0 else if i == 1 then seedPtr else outPtr)))
          (fun env' => ProofLib.V4.wpTerm arm64V4Arch .erased (genKpDivEnvCtx pl) 1 jump post tailPost
            (mlkemV5GenKp_l1.blocks[1]!).term env')) :
    (ptsToUninit (ab 0) 29968 ∗ ptsTo seedPtr dqSeed seed.toList ∗ F) ⊢
      jump 0 [.int .w64 seedPtr, .int .w64 outPtr] := by
  let bases0 : Nat → BitVec 64 := fun i => if i == 0 then ab 0 else if i == 1 then seedPtr else outPtr
  have hChk := checkB0B1_ok; unfold checkB0B1 at hChk
  cases hB0 : mlkemV5GenKp_l1.blocks[0]? with | none => simp [hB0] at hChk | some b0 =>
  cases hB1 : mlkemV5GenKp_l1.blocks[1]? with | none => simp [hB0, hB1] at hChk | some b1 =>
  simp only [hB0, hB1] at hChk
  cases hB0S : stepStackCallOps 60 b0.ops [.ptr 2 0, .ptr 1 0] [.uninit 0 29968] [] with | none => simp [hB0S] at hChk | some r0 =>
  rcases r0 with ⟨e0, s0, p0⟩; cases hB0T : b0.term <;> simp [hB0S, hB0T] at hChk
  rename_i nb idxs; cases nb with | zero => simp at hChk | succ nb' => cases nb' with | succ _ => simp at hChk | zero =>
  simp only [Bool.and_eq_true] at hChk; rcases hChk with ⟨⟨hExA1, hExA1R⟩, hB1M⟩
  let b1SArgs := idxs.map (MlKemV5SymEngine.extEnvGet e0)
  cases hB1S : stepStackCallOps 60 (b1.ops.take 67) b1SArgs.reverse s0 p0 with | none => simp [hB1S, b1SArgs] at hB1M | some r1 =>
  rcases r1 with ⟨e1, s1, p1⟩; simp only [hB1S, b1SArgs, Bool.and_eq_true] at hB1M
  rcases hB1M with ⟨⟨hE1Eq, hHas160⟩, hCtg0⟩
  have hHas160Mem : (160, 0, 10296) ∈ p1 := List.contains_iff_mem.mp hHas160
  have hE1 := extEnvEq_sound hE1Eq; subst hE1
  have hB1Eq : mlkemV5GenKp_l1.blocks[1]! = b1 := by
    have hLt : 1 < mlkemV5GenKp_l1.blocks.length := (List.getElem?_eq_some_iff.mp hB1).1
    rw [getElem!_pos mlkemV5GenKp_l1.blocks 1 hLt]
    exact Option.some.inj (by rw [← List.getElem?_eq_getElem hLt]; exact hB1)
  have hDrop67 : b1.ops.drop 67 = .load .w128 64 :: b1.ops.drop 68 := by rw [← hB1Eq]; decide +kernel
  refine Entails.trans ?_ (hFold 0 [.int .w64 seedPtr, .int .w64 outPtr])
  refine MlKemV5SymEngine.wpBlockStep_enter_arm64 hB0 ?_
  refine Entails.trans (show _ ⊢ MlKemV5SymEngine.interpStackSegs (ab 0) [.uninit 0 29968] ∗ interpPtrSlots bases0 (ab 0) [] ∗
      (ptsTo seedPtr dqSeed seed.toList ∗ F) by simp [MlKemV5SymEngine.interpStackSegs, MlKemV5SymEngine.StackSeg.interp, interpPtrSlots, sepConj_emp]; sep_perm) ?_
  conv_rhs => arg 7; rw [show b0.ops = b0.ops ++ [] from (List.append_nil _).symm]
  rw [show ([.int .w64 seedPtr, .int .w64 outPtr] : List Val).reverse = ([.ptr 2 0, .ptr 1 0] : List MlKemV5SymEngine.ExtVal).map (MlKemV5SymEngine.ExtVal.eval bases0) from rfl]
  refine wpOps_of_stepStackCallOps (ab := ab) (bases := bases0) rfl hab 60 b0.ops [] rfl
    (fun s hs => by simp at hs; subst hs; simp [MlKemV5SymEngine.StackSeg.wf]) hB0S fun hEx0 hWf0 => ?_
  dsimp only [ProofLib.V4.wpOps]; rw [hB0T]; dsimp only [ProofLib.V4.wpTerm]
  have hEnvG : ProofLib.V4.envGetList (e0.map (MlKemV5SymEngine.ExtVal.eval bases0)) idxs =
      b1SArgs.map (MlKemV5SymEngine.ExtVal.eval bases0) :=
    MlKemV5SymEngine.extEnvMatches_eq_map_eval hExA1
      (MlKemV5SymEngine.extEnvGetList_matches (MlKemV5SymEngine.extEnvMatches_map_eval hEx0) _)
  rw [hEnvG]
  refine Entails.trans ?_ (hFold 1 (b1SArgs.map (MlKemV5SymEngine.ExtVal.eval bases0)))
  refine MlKemV5SymEngine.wpBlockStep_enter_arm64 hB1 ?_
  rw [← List.map_reverse]; conv_rhs => arg 7; rw [show b1.ops = b1.ops.take 67 ++ b1.ops.drop 67 from (List.take_append_drop 67 _).symm]
  refine wpOps_of_stepStackCallOps (ab := ab) (bases := bases0) rfl hab 60 (b1.ops.take 67) (b1.ops.drop 67)
    hExA1R hWf0 hB1S fun _ hWf1 => ?_
  have ⟨hWfAll, hInterpAll, hMemAll, hMapAll⟩ := insertPtrSegs_props bases0 (ab 0) p1 s1 hWf1
  have hCtgAll : MlKemV5SymEngine.segsContig 0 (insertPtrSegs bases0 s1 p1) 29968 :=
    segsContig_of_bool hWfAll ((segsContigBool_of_map_eq hMapAll).symm ▸ hCtg0)
  rw [hDrop67]
  refine Entails.trans (show _ ⊢ MlKemV5SymEngine.interpStackSegs (ab 0) (insertPtrSegs bases0 s1 p1) ∗
      (ptsTo seedPtr dqSeed seed.toList ∗ F) by rw [hInterpAll]; sep_perm) ?_
  refine MlKemV5SymEngine.materializeStackSegs (ab 0) hCtgAll (by decide) fun stack0 hLen0 hMatch0 => ?_
  rw [BitVec.add_zero, ← hDrop67, ← hB1Eq]
  exact hNext stack0 (by simpa using hLen0) (by simpa [bases0] using stackMatchesSegs_get_init hMatch0 (hMemAll 160 0 10296 hHas160Mem))

private theorem step_b1_post
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp}
    {dqSeed : Dfrac} {seedPtr outPtr : BitVec 64} {seed : List.Vector (BitVec 8) 64}
    {stack0 : List (BitVec 8)} {F : SepProp}
    (hStack0Len : stack0.length = 29968)
    (hS0_160 : (stack0.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)))
    (hNext : ∀ stack3 : List (BitVec 8),
      stack3.length = 29968 →
      (stack3.drop 27888).take 16 = seed.toList.take 16 →
      (stack3.drop 27904).take 16 = (seed.toList.drop 16).take 16 →
      (stack3.drop 27920).take 1 = [3#8] →
      (stack3.drop 29072).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 27888#64)) →
      (stack3.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)) →
      (ptsTo (ab 0) .full stack3 ∗ ptsTo seedPtr dqSeed seed.toList ∗ F) ⊢ jump 2 (b2Args (ab 0))) :
    (ptsTo (ab 0) .full stack0 ∗ ptsTo seedPtr dqSeed seed.toList ∗ F) ⊢
      ProofLib.V4.wpOps arm64V4Arch .erased (genKpDivEnvCtx pl) cfg ab (fun o _ => onExit o)
        ((mlkemV5GenKp_l1.blocks[1]!).ops.drop 67)
        (b1Env67.map (MlKemV5SymEngine.ExtVal.eval (fun i => if i == 0 then ab 0 else if i == 1 then seedPtr else outPtr)))
        (fun env' => ProofLib.V4.wpTerm arm64V4Arch .erased (genKpDivEnvCtx pl) 1 jump post tailPost
          (mlkemV5GenKp_l1.blocks[1]!).term env') := by
  have hSeedLen : seed.toList.length = 64 := seed.2
  obtain ⟨sLo, hSLo⟩ : ∃ v, v = decodeU128 seed.toList 0 := ⟨_, rfl⟩; obtain ⟨sHi, hSHi⟩ : ∃ v, v = decodeU128 seed.toList 16 := ⟨_, rfl⟩
  let ebSt : MlKemV5SymEngine.ExtBuf := { base := ab 0, len := 29968, dq := .full, readConst := false, slots := [(160, .w64, .ptr 0 10296)] }
  let ebSd : MlKemV5SymEngine.ExtBuf :=
    { base := seedPtr, len := 64, dq := dqSeed, constBytes := some seed.toList, readConst := false,
      slots := [(0, .w128, .val (.v128 sLo)), (16, .w128, .val (.v128 sHi))] }
  let bases1 : Nat → BitVec 64 := fun i => if i == 0 then ab 0 else if i == 1 then seedPtr else outPtr
  have hRes : ∃ e' ebSt', MlKemV5SymEngine.stepExtOpsFast uninitCfg (fun _ _ => none) uninitAllocaMap ((mlkemV5GenKp_l1.blocks[1]!).ops.drop 67) b1Env67 [ebSt, ebSd] = some (e', [ebSt', ebSd]) ∧
      ([21, 19, 15, 10, 2, 96, 95, 94, 93, 92, 17, 5, 67, 53, 41].map (MlKemV5SymEngine.extEnvGet e')) =
        [.ptr 0 29072, .ptr 0 10032, .ptr 0 17424, .val (.int .w64 0x21#64), .ptr 0 17424, .ptr 0 28152, .ptr 0 27888, .ptr 0 10032, .ptr 0 27888, .ptr 0 30032, .val (.v128 0#128), .ptr 0 29072, .ptr 0 2256, .ptr 0 17424, .ptr 0 8464] ∧
      ebSt'.base = ab 0 ∧ ebSt'.len = 29968 ∧ ebSt'.dq = .full ∧
      MlKemV5SymEngine.lookupSlot 27888 .w128 ebSt'.slots = some (.val (.v128 sLo)) ∧ MlKemV5SymEngine.lookupSlot 27904 .w128 ebSt'.slots = some (.val (.v128 sHi)) ∧
      MlKemV5SymEngine.lookupSlot 27920 .w8 ebSt'.slots = some (.val (.int .w8 3#8)) ∧ MlKemV5SymEngine.lookupSlot 29072 .w64 ebSt'.slots = some (.ptr 0 27888) ∧
      MlKemV5SymEngine.lookupSlot 160 .w64 ebSt'.slots = some (.ptr 0 10296) := ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hRes with ⟨e', ebSt', hStep, hOutArgs, hB0, hL0, hD0, hLkLo, hLkHi, hLkB3, hLkP, hLk160⟩
  have hM0 : MlKemV5SymEngine.ExtBufsMatch bases1 [ebSt, ebSd] [.init (ab 0) .full stack0, .init seedPtr dqSeed seed.toList] := by
    refine MlKemV5SymEngine.extBufsMatch_cons ?_ (MlKemV5SymEngine.extBufsMatch_cons ?_ (MlKemV5SymEngine.extBufsMatch_nil _))
    · simpa only [hStack0Len, Bool.false_eq_true, ↓reduceIte] using MlKemV5SymEngine.ExtBuf.Matches.init_slots (bases := bases1) (base := ab 0) (dq := .full)
        (bs := stack0) (slots := [(160, .w64, .ptr 0 10296)]) (keepOrig := false) (by rw [hStack0Len]; decide) (fun o w ev hm => by
          simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩; exact ⟨by rw [hStack0Len]; decide, by rw [hS0_160, Val.decodeLE_encodeLE .w64 rfl]; rfl⟩)
    · simpa only [hSeedLen, ↓reduceIte] using MlKemV5SymEngine.ExtBuf.Matches.init_slots (bases := bases1) (base := seedPtr) (dq := dqSeed)
        (bs := seed.toList) (slots := [(0, .w128, .val (.v128 sLo)), (16, .w128, .val (.v128 sHi))]) (by rw [hSeedLen]; decide) (fun o w ev hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact ⟨by rw [hSeedLen]; decide, by rw [hSLo, ← encodeLE_w128_decodeU128 (by omega), Val.decodeLE_encodeLE .w128 rfl]; rfl⟩
          · exact ⟨by rw [hSeedLen]; decide, by rw [hSHi, ← encodeLE_w128_decodeU128 (by omega), Val.decodeLE_encodeLE .w128 rfl]; rfl⟩)
  rw [show (mlkemV5GenKp_l1.blocks[1]!).ops.drop 67 = (mlkemV5GenKp_l1.blocks[1]!).ops.drop 67 ++ [] from (List.append_nil _).symm]
  refine Entails.trans (by rw [MlKemV5SymEngine.interpBufMem_pair_init]; sep_perm : _ ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack0, .init seedPtr dqSeed seed.toList] ∗ F) ?_
  refine MlKemV5SymEngine.wpOps_of_stepExtOpsFast_rel (ecfg := uninitCfg) (bases := bases1) (fun h => by cases h)
    (fun i eb hi => by match i with | 0 | 1 => simp at hi; subst hi; rfl | _ + 2 => simp at hi)
    (fun _ _ _ h => by cases h) (uninitAllocaMap_sound rfl) hStep (MlKemV5SymEngine.extEnvMatches_map_eval (senv := b1Env67) (by decide +kernel)) hM0 fun env' m' hEnv' hM' => ?_
  dsimp only [ProofLib.V4.wpOps]; rw [show (mlkemV5GenKp_l1.blocks[1]!).term = .br 2 [21, 19, 15, 10, 2, 96, 95, 94, 93, 92, 17, 5, 67, 53, 41] from rfl]; dsimp only [ProofLib.V4.wpTerm]
  rw [show ProofLib.V4.envGetList env' [21, 19, 15, 10, 2, 96, 95, 94, 93, 92, 17, 5, 67, 53, 41] = b2Args (ab 0) from by
    have hL := MlKemV5SymEngine.extEnvGetList_matches hEnv' [21, 19, 15, 10, 2, 96, 95, 94, 93, 92, 17, 5, 67, 53, 41]
    rw [hOutArgs] at hL; exact MlKemV5SymEngine.extEnvMatches_eq_map_eval rfl hL]
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hM' with ⟨cS, rest1, rfl, hCS, hR1⟩
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hR1 with ⟨cSd, nil1, rfl, hCSd, hNil⟩
  cases MlKemV5SymEngine.extBufsMatch_nil_elim hNil
  rcases hCS with ⟨stack3, hCS_eq, hLen3, hBnd3, _, _, hSlots3⟩; rw [hB0, hD0] at hCS_eq; rw [hL0] at hLen3; subst hCS_eq
  rcases hCSd with ⟨sd3, rfl, hSdL3, _, hSdCb, _, _⟩
  have hSdEq : sd3 = seed.toList := by
    have hEq := hSdCb seed.toList 0 64 rfl rfl; have hL' : sd3.length = 64 := hSdL3
    simpa only [List.drop_zero, List.take_of_length_le (by omega : sd3.length ≤ 64), List.take_of_length_le (by omega : seed.toList.length ≤ 64)] using hEq
  subst hSdEq
  have hGet : ∀ {o w ev}, MlKemV5SymEngine.lookupSlot o w ebSt'.slots = some ev → ev.Matches bases1 (Val.decodeLE w ((stack3.drop o).take w.bytes)) :=
    fun hLk => (hSlots3 _ _ _ (MlKemV5SymEngine.lookupSlot_mem hLk)).2
  have hDecEnc : ∀ {o : Nat} {w : MemW} {v : Val}, Val.decodeLE w ((stack3.drop o).take w.bytes) = v → o + w.bytes ≤ 29968 →
      (stack3.drop o).take w.bytes = Val.encodeLE w v := fun hEq hO => by rw [← hEq, Val.encodeLE_decodeLE _ (by simp [hLen3]; omega)]
  refine Entails.trans (by rw [MlKemV5SymEngine.interpBufMem_pair_init]; sep_perm)
    (hNext stack3 hLen3
      (by rw [hDecEnc (hGet hLkLo) (by decide), hSLo, encodeLE_w128_decodeU128 (by omega)]; simp)
      (by rw [hDecEnc (hGet hLkHi) (by decide), hSHi, encodeLE_w128_decodeU128 (by omega)])
      (by rw [hDecEnc (hGet hLkB3) (by decide)]; rfl)
      (hDecEnc (w := .w64) (by simpa [MlKemV5SymEngine.ExtVal.Matches, bases1] using hGet hLkP) (by decide))
      (hDecEnc (w := .w64) (by simpa [MlKemV5SymEngine.ExtVal.Matches, bases1] using hGet hLk160) (by decide)))

private theorem step_b2_to_b4
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp}
    (hFold : ∀ b vs, wpBlockStep arm64V4Arch .erased (genKpDivEnvCtx pl) cfg mlkemV5GenKp_l1 ab
      post tailPost (fun o _ => onExit o) jump b vs ⊢ jump b vs)
    {dqSeed : Dfrac} {seedPtr : BitVec 64} {seed : List.Vector (BitVec 8) 64}
    {stack3 : List (BitVec 8)}
    (hab : (ab 0).toNat + 29968 ≤ 2 ^ 64) (habAlign : (ab 0).toNat % 16 = 0)
    (hStack3Len : stack3.length = 29968)
    (hLo : (stack3.drop 27888).take 16 = seed.toList.take 16)
    (hHi : (stack3.drop 27904).take 16 = (seed.toList.drop 16).take 16)
    (hB3 : (stack3.drop 27920).take 1 = [3#8])
    (hP29072 : (stack3.drop 29072).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 27888#64)))
    (hP160 : (stack3.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)))
    (hCont : ∀ stack : List (BitVec 8),
      Phase1AStack (ab 0) ((sha3_512List (seed.toList.take 32 ++ [3#8])).take 32) stack →
      (ptsTo (ab 0) .full stack ∗ ptsTo seedPtr dqSeed seed.toList ∗ genKpDivSampleRo pl) ⊢
        jump 4 (b4Args (ab 0) (genKpDivSymAddr pl 3) 0#64)) :
    (ptsTo (ab 0) .full stack3 ∗ ptsTo seedPtr dqSeed seed.toList ∗ genKpDivSampleRo pl) ⊢
      jump 2 (b2Args (ab 0)) := by
  have hSeedLen : seed.toList.length = 64 := seed.2
  have hLen2 : 2 < mlkemV5GenKp_l1.blocks.length := by decide +kernel
  refine Entails.trans ?_ (hFold 2 (b2Args (ab 0)))
  refine MlKemV5SymEngine.wpBlockStep_enter_arm64 (blk := mlkemV5GenKp_l1.blocks[2]!)
    (by rw [List.getElem?_eq_getElem hLen2, getElem!_pos mlkemV5GenKp_l1.blocks 2 hLen2]) ?_
  rw [show (mlkemV5GenKp_l1.blocks[2]!).ops = (mlkemV5GenKp_l1.blocks[2]!).ops.take 10 ++ (.call 2 1 [19, 18, 17] :: (mlkemV5GenKp_l1.blocks[2]!).ops.drop 11) from rfl]
  let b2SArgsExt : List MlKemV5SymEngine.ExtVal :=
    [.ptr 0 29072, .ptr 0 10032, .ptr 0 17424, .val (.int .w64 0x21#64), .ptr 0 17424, .ptr 0 28152, .ptr 0 27888,
     .ptr 0 10032, .ptr 0 27888, .ptr 0 30032, .val (.v128 0#128), .ptr 0 29072, .ptr 0 2256, .ptr 0 17424, .ptr 0 8464]
  let ebSt3 : MlKemV5SymEngine.ExtBuf := { base := ab 0, len := 29968, dq := .full, constBytes := some stack3, readConst := false, slots := [(29072, .w64, .ptr 0 27888)] }
  let bases0 : Nat → BitVec 64 := fun _ => ab 0
  have hPre : ∃ ebSt3b, MlKemV5SymEngine.stepExtOpsFast uninitCfg (fun _ _ => none) uninitAllocaMap ((mlkemV5GenKp_l1.blocks[2]!).ops.take 10) b2SArgsExt.reverse [ebSt3] =
      some ([.ptr 0 29096, .ptr 0 29088, .ptr 0 29080, .ptr 0 10032, .ptr 0 10048] ++ b2SArgsExt.reverse, [ebSt3b]) ∧
      ebSt3b.base = ab 0 ∧ ebSt3b.len = 29968 ∧ ebSt3b.dq = .full ∧ ebSt3b.constBytes = some stack3 ∧
      MlKemV5SymEngine.allDisjoint ebSt3b.clobbered 27888 33 = true ∧ MlKemV5SymEngine.allDisjoint ebSt3b.clobbered 160 8 = true ∧
      MlKemV5SymEngine.lookupSlot 29072 .w64 ebSt3b.slots = some (.ptr 0 27888) ∧ MlKemV5SymEngine.lookupSlot 29080 .w64 ebSt3b.slots = some (.val (.int .w64 33#64)) ∧
      MlKemV5SymEngine.lookupSlot 29088 .w64 ebSt3b.slots = some (.ptr 0 27888) ∧ MlKemV5SymEngine.lookupSlot 29096 .w64 ebSt3b.slots = some (.val (.int .w64 33#64)) :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hPre with ⟨ebSt3b, hPreStep, h3bB, h3bL, h3bD, h3bCb, hDisjMsg, hDisj160, hLk72, hLk80, hLk88, hLk96⟩
  have hM3 : MlKemV5SymEngine.ExtBufsMatch bases0 [ebSt3] [.init (ab 0) .full stack3] :=
    MlKemV5SymEngine.extBufsMatch_cons (by
      simpa only [hStack3Len, ↓reduceIte] using MlKemV5SymEngine.ExtBuf.Matches.init_slots (bases := bases0) (base := ab 0) (dq := .full)
        (bs := stack3) (slots := [(29072, .w64, .ptr 0 27888)]) (by rw [hStack3Len]; decide) (fun o w ev hm => by
          simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩; exact ⟨by rw [hStack3Len]; decide, by rw [hP29072, Val.decodeLE_encodeLE .w64 rfl]; rfl⟩))
      (MlKemV5SymEngine.extBufsMatch_nil _)
  refine Entails.trans (by rw [MlKemV5SymEngine.interpBufMem_singleton_init]; sep_perm :
      _ ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack3] ∗ (ptsTo seedPtr dqSeed seed.toList ∗ genKpDivSampleRo pl)) ?_
  refine MlKemV5SymEngine.wpOps_of_stepExtOpsFast_rel (ecfg := uninitCfg) (bases := bases0)
    (fun h => by cases h) (fun i eb hi => by cases i with | zero => simp at hi; subst hi; rfl | succ _ => simp at hi)
    (fun _ _ _ h => by cases h) (uninitAllocaMap_sound rfl) hPreStep
    (MlKemV5SymEngine.extEnvMatches_map_eval (senv := b2SArgsExt.reverse) rfl) hM3 fun env1 m3b hEnv1 hM3b => ?_
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hM3b with ⟨c3b, nil3b, rfl, hC3b, hNil3b⟩
  cases MlKemV5SymEngine.extBufsMatch_nil_elim hNil3b
  rcases hC3b with ⟨stack3b, hC3bEq, hLen3b, _, hCb3b, _, hSlots3b⟩
  rw [h3bB, h3bD] at hC3bEq; rw [h3bL] at hLen3b; subst hC3bEq; rw [MlKemV5SymEngine.interpBufMem_singleton_init]
  have hS3b160 : (stack3b.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)) := (hCb3b stack3 160 8 h3bCb hDisj160).trans hP160
  let msg := seed.toList.take 32 ++ [3#8]
  have hMsgLen : msg.length = 33 := by simp [msg, hSeedLen]
  have hMsgEq : (stack3b.drop 27888).take 33 = msg := by
    rw [hCb3b stack3 27888 33 h3bCb hDisjMsg, ← MlKemV5SymEngine.slice_append_eq (l1 := 32) (l2 := 1) (by rw [hStack3Len]; decide),
      ← MlKemV5SymEngine.slice_append_eq (l1 := 16) (l2 := 16) (by rw [hStack3Len]; decide), hLo, hHi, hB3,
      show seed.toList.take 16 ++ (seed.toList.drop 16).take 16 = seed.toList.take 32 from (List.take_add (i := 16) (j := 16) (l := seed.toList)).symm]
  have hDescEq : (stack3b.drop 29072).take 32 = KeccakNeonSpec.keccakSlicePairBytes (ab 0 + 27888#64) msg.length (ab 0 + 27888#64) msg.length := by
    have hW : ∀ o v, MlKemV5SymEngine.lookupSlot o .w64 ebSt3b.slots = some v → MlKemV5SymEngine.extValIsExact v = true → o + 8 ≤ 29968 →
        (stack3b.drop o).take 8 = Val.encodeLE .w64 (v.eval bases0) := fun o v hLk hEx hO => by
      have hEq := MlKemV5SymEngine.ExtVal.eq_eval_of_matches hEx (hSlots3b _ _ _ (MlKemV5SymEngine.lookupSlot_mem hLk)).2
      rw [← hEq, Val.encodeLE_decodeLE .w64 (by simp [ProofLib.V4.MemW.bytes, hLen3b]; omega)]
    rw [← MlKemV5SymEngine.slice_append_eq (l1 := 24) (l2 := 8) (by rw [hLen3b]; decide),
      ← MlKemV5SymEngine.slice_append_eq (l1 := 16) (l2 := 8) (by rw [hLen3b]; decide),
      ← MlKemV5SymEngine.slice_append_eq (l1 := 8) (l2 := 8) (by rw [hLen3b]; decide),
      hW _ _ hLk72 rfl (by decide), hW _ _ hLk80 rfl (by decide), hW _ _ hLk88 rfl (by decide), hW _ _ hLk96 rfl (by decide), hMsgLen]
    simp [KeccakNeonSpec.keccakSlicePairBytes, ProofLib.V4.Tactics.val_encodeLE_w64, bases0, MlKemV5SymEngine.ExtVal.eval, List.append_assoc]
  have hEnv1Eq : env1 = (([.ptr 0 29096, .ptr 0 29088, .ptr 0 29080, .ptr 0 10032, .ptr 0 10048] : List MlKemV5SymEngine.ExtVal) ++ b2SArgsExt.reverse).map (MlKemV5SymEngine.ExtVal.eval bases0) :=
    MlKemV5SymEngine.extEnvMatches_eq_map_eval rfl hEnv1
  have hCall2Args : ProofLib.V4.envGetList env1 [19, 18, 17] = [.int .w64 (ab 0 + 29072#64), .int .w64 (ab 0 + 10032#64), .int .w64 (ab 0 + 17424#64)] := by rw [hEnv1Eq]; rfl
  let old0 := (stack3b.drop 10032).take 64; let old1 := (stack3b.drop 17424).take 64
  have hSplA := MlKemV5SymEngine.ptsTo_split_two_ordered (base := ab 0) (dq := .full) (bs := stack3b) (o1 := 10032) (l1 := 64) (o2 := 17424) (l2 := 64) (by decide) (by rw [hLen3b]; decide) (by rw [hLen3b]; decide)
  have hSplB := MlKemV5SymEngine.ptsTo_split_two_ordered (base := ab 0 + 17488#64) (dq := .full) (bs := stack3b.drop 17488) (o1 := 10400) (l1 := 33) (o2 := 11584) (l2 := 32) (by decide) (by simp [hLen3b]) (by simp [hLen3b])
  simp only [MlKemV5SymEngine.bv64_add_ofNat_add, List.drop_drop, show 17488 + 10400 = 27888 from rfl, show 17488 + 11584 = 29072 from rfl,
    show 17488 + (10400 + 33) = 27921 from rfl, show 17488 + (11584 + 32) = 29104 from rfl] at hSplB
  refine MlKemV5SymEngine.wpOps_cons_call_arm64 (keccak2_72_06FullV4Spec 1 .full .full (ab 0 + 27888#64) msg old0 old1) (Or.inr (Or.inr ⟨rfl, rfl, ab 0 + 27888#64, msg, old0, old1, rfl⟩))
    (F := ptsTo (ab 0) .full (stack3b.take 10032) ∗ ptsTo (ab 0 + 10096#64) .full ((stack3b.drop 10096).take (17424 - 10096)) ∗
          ptsTo (ab 0 + 17488#64) .full ((stack3b.drop 17488).take 10400) ∗ ptsTo (ab 0 + 27921#64) .full ((stack3b.drop 27921).take (11584 - (10400 + 33))) ∗
          ptsTo (ab 0 + 29104#64) .full (stack3b.drop 29104) ∗ ptsTo seedPtr dqSeed seed.toList ∗ genKpDivSampleRo pl) ?_ ?_
  · rw [hCall2Args, hSplA, hSplB, hMsgEq, hDescEq]
    simp only [keccak2_72_06FullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨by omega, MlKemV5SymEngine.bv64_add_toNat_le hab (by omega : 27888 + msg.length ≤ 29968), by simp [old0, hLen3b], by simp [old1, hLen3b]⟩ (Entails.refl _)))
    sep_perm
  · intro rets; rw [hCall2Args]
    simp only [keccak2_72_06FullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rets.length = 1⌝ ∗ _) (pure_sepConj_elim_left fun hRL => ?_)
    rcases rets with _ | ⟨retV, _ | _⟩ <;> simp at hRL
    let hash64 := sha3_512List msg
    have hHashLen : hash64.length = 64 := by simp [hash64, CryptoGames.SHA3.sha3_512List, CryptoGames.SHA3.keccakSponge]
    let stack4a := ProofLib.Core.V5.updateBytes stack3b 10032 hash64; let stack4 := ProofLib.Core.V5.updateBytes stack4a 17424 hash64
    have hLen4a : stack4a.length = 29968 := by rw [MlKemV5SymEngine.updateBytes_length (by rw [hLen3b, hHashLen]; decide), hLen3b]
    have hLen4 : stack4.length = 29968 := by rw [MlKemV5SymEngine.updateBytes_length (by rw [hLen4a, hHashLen]; decide), hLen4a]
    have hMergeBack : (ptsTo (ab 0) .full (stack3b.take 10032) ∗ ptsTo (ab 0 + 10032#64) .full hash64 ∗
        ptsTo (ab 0 + 10096#64) .full ((stack3b.drop 10096).take (17424 - 10096)) ∗ ptsTo (ab 0 + 17424#64) .full hash64 ∗
        ptsTo (ab 0 + 17488#64) .full ((stack3b.drop 17488).take 10400) ∗ ptsTo (ab 0 + 27888#64) .full msg ∗
        ptsTo (ab 0 + 27921#64) .full ((stack3b.drop 27921).take (11584 - (10400 + 33))) ∗
        ptsTo (ab 0 + 29072#64) .full (KeccakNeonSpec.keccakSlicePairBytes (ab 0 + 27888#64) msg.length (ab 0 + 27888#64) msg.length) ∗
        ptsTo (ab 0 + 29104#64) .full (stack3b.drop 29104)) ⊢ ptsTo (ab 0) .full stack4 := by
      have hDrop4a : stack4a.drop 17488 = stack3b.drop 17488 := by
        have hD := MlKemV5SymEngine.updateBytes_slice_disjoint (bs := stack3b) (patch := hash64) (off := 10032) (off' := 17488) (len' := 29968 - 17488) (by rw [hLen3b, hHashLen]; decide) (by rw [hHashLen]; decide)
        change (stack4a.drop 17488).take (29968 - 17488) = (stack3b.drop 17488).take (29968 - 17488) at hD
        rwa [List.take_of_length_le (by simp [hLen4a]), List.take_of_length_le (by simp [hLen3b])] at hD
      have hTake4a : stack4a.take 17424 = stack3b.take 10032 ++ hash64 ++ (stack3b.drop 10096).take (17424 - 10096) := by
        have h1 := MlKemV5SymEngine.updateBytes_slice_disjoint (bs := stack3b) (patch := hash64) (off := 10032) (off' := 0) (len' := 10032) (by rw [hLen3b, hHashLen]; decide) (by rw [hHashLen]; decide)
        have h2 := MlKemV5SymEngine.updateBytes_slice_eq (bs := stack3b) (patch := hash64) (off := 10032) (by rw [hLen3b, hHashLen]; decide)
        have h3 := MlKemV5SymEngine.updateBytes_slice_disjoint (bs := stack3b) (patch := hash64) (off := 10032) (off' := 10096) (len' := 17424 - 10096) (by rw [hLen3b, hHashLen]; decide) (by rw [hHashLen]; decide)
        rw [hHashLen] at h2; rw [show stack4a.take 17424 = (stack4a.drop 0).take 17424 from by simp,
          ← MlKemV5SymEngine.slice_append_eq (l1 := 10096) (l2 := 17424 - 10096) (by rw [hLen4a]; decide),
          ← MlKemV5SymEngine.slice_append_eq (l1 := 10032) (l2 := 64) (by rw [hLen4a]; decide), h1, h2, h3]; simp
      have hM1 : (ptsTo (ab 0) .full (stack3b.take 10032) ∗ ptsTo (ab 0 + 10032#64) .full hash64 ∗ ptsTo (ab 0 + 10096#64) .full ((stack3b.drop 10096).take (17424 - 10096))) = ptsTo (ab 0) .full (stack4a.take 17424) := by
        rw [hTake4a, ← MlKemV5SymEngine.ptsTo_join3 (n1 := 10032) (n2 := 64) (by simp [hLen3b]) hHashLen (by simp [hLen3b, hHashLen])]
      have hM2 := MlKemV5SymEngine.ptsTo_merge_slice (base := ab 0) (dq := .full) (bs := stack4a) (patch := hash64) (off := 17424) (len := 64) (by rw [hLen4a]; decide) (by rw [hLen4a]; decide) hHashLen
      rw [hDrop4a] at hM2
      refine Entails.trans (by sep_perm : _ ⊢ (ptsTo (ab 0) .full (stack3b.take 10032) ∗ ptsTo (ab 0 + 10032#64) .full hash64 ∗
          ptsTo (ab 0 + 10096#64) .full ((stack3b.drop 10096).take (17424 - 10096))) ∗ ptsTo (ab 0 + 17424#64) .full hash64 ∗
          (ptsTo (ab 0 + 17488#64) .full ((stack3b.drop 17488).take 10400) ∗ ptsTo (ab 0 + 27888#64) .full msg ∗
           ptsTo (ab 0 + 27921#64) .full ((stack3b.drop 27921).take (11584 - (10400 + 33))) ∗
           ptsTo (ab 0 + 29072#64) .full (KeccakNeonSpec.keccakSlicePairBytes (ab 0 + 27888#64) msg.length (ab 0 + 27888#64) msg.length) ∗
           ptsTo (ab 0 + 29104#64) .full (stack3b.drop 29104))) ?_
      rw [hM1, ← hDescEq, ← hMsgEq, hSplB.symm, hM2]; exact Entails.refl _
    have hHashSlice : (stack4.drop 10032).take 64 = hash64 := by
      rw [MlKemV5SymEngine.updateBytes_slice_disjoint (by rw [hLen4a, hHashLen]; decide) (by rw [hHashLen]; decide)]
      simpa [hHashLen] using MlKemV5SymEngine.updateBytes_slice_eq (bs := stack3b) (patch := hash64) (off := 10032) (by rw [hLen3b, hHashLen]; decide)
    have hS4_160 : (stack4.drop 160).take 8 = Val.encodeLE .w64 (.int .w64 (ab 0 + 10296#64)) := by
      rw [MlKemV5SymEngine.updateBytes_slice_disjoint (by rw [hLen4a, hHashLen]; decide) (by rw [hHashLen]; decide),
        MlKemV5SymEngine.updateBytes_slice_disjoint (by rw [hLen3b, hHashLen]; decide) (by rw [hHashLen]; decide), hS3b160]
    obtain ⟨h0, hh0⟩ : ∃ v, v = decodeU128 hash64 0 := ⟨_, rfl⟩; obtain ⟨h1, hh1⟩ : ∃ v, v = decodeU128 hash64 16 := ⟨_, rfl⟩
    obtain ⟨h2, hh2⟩ : ∃ v, v = decodeU128 hash64 32 := ⟨_, rfl⟩; obtain ⟨h3, hh3⟩ : ∃ v, v = decodeU128 hash64 48 := ⟨_, rfl⟩
    let ebSt4 : MlKemV5SymEngine.ExtBuf :=
      { base := ab 0, len := 29968, dq := .full, readConst := false,
        slots := [(10032, .w128, .val (.v128 h0)), (10048, .w128, .val (.v128 h1)), (10064, .w128, .val (.v128 h2)), (10080, .w128, .val (.v128 h3)), (160, .w64, .ptr 0 10296)] }
    let mkRo (s : SymId) (bs : List (BitVec 8)) : MlKemV5SymEngine.ExtBuf := { base := genKpDivSymAddr pl s, len := 16, dq := .discarded, constBytes := some bs }
    let eb4 := mkRo 4 cst16_offbe0Atom.bytes; let eb5 := mkRo 5 cst16_offc00Atom.bytes; let eb6 := mkRo 6 cst16_offc10Atom.bytes; let eb7 := mkRo 7 cst16_offbf0Atom.bytes
    let bases2 : Nat → BitVec 64 | 0 => ab 0 | 1 => genKpDivSymAddr pl 4 | 2 => genKpDivSymAddr pl 5 | 3 => genKpDivSymAddr pl 6 | 4 => genKpDivSymAddr pl 7 | _ => genKpDivSymAddr pl 3
    let symMap2 := MlKemV5SymEngine.symMapOfBase fun | 3 => some (.ptr 5 0) | 4 => some (.ptr 1 0) | 5 => some (.ptr 2 0) | 6 => some (.ptr 3 0) | 7 => some (.ptr 4 0) | _ => none
    let senv11 : List MlKemV5SymEngine.ExtVal := .val retV :: [.ptr 0 29096, .ptr 0 29088, .ptr 0 29080, .ptr 0 10032, .ptr 0 10048] ++ b2SArgsExt.reverse
    let alignCfg : MlKemV5SymEngine.ExtCfg := { align0 := true, allowAny := false }
    have hPost : ∃ e2 ebEnd, MlKemV5SymEngine.stepExtOpsFast alignCfg symMap2 uninitAllocaMap ((mlkemV5GenKp_l1.blocks[2]!).ops.drop 11) senv11 [ebSt4, eb4, eb5, eb6, eb7] = some (e2, [ebEnd, eb4, eb5, eb6, eb7]) ∧
        ebEnd.base = ab 0 ∧ ebEnd.len = 29968 ∧ ebEnd.dq = .full ∧
        MlKemV5SymEngine.lookupSlot 56 .w64 ebEnd.slots = some (.ptr 0 3792) ∧ MlKemV5SymEngine.lookupSlot 64 .w64 ebEnd.slots = some (.ptr 0 17440) ∧
        MlKemV5SymEngine.lookupSlot 72 .w64 ebEnd.slots = some (.ptr 0 28152) ∧ MlKemV5SymEngine.lookupSlot 136 .w64 ebEnd.slots = some (.ptr 0 27899) ∧
        MlKemV5SymEngine.lookupSlot 144 .w64 ebEnd.slots = some (.ptr 0 10043) ∧ MlKemV5SymEngine.lookupSlot 152 .w64 ebEnd.slots = some (.ptr 0 11336) ∧
        MlKemV5SymEngine.lookupSlot 160 .w64 ebEnd.slots = some (.ptr 0 10296) ∧ MlKemV5SymEngine.lookupSlot 80 .w128 ebEnd.slots = some (.val (.v128 (decodeU128 cst16_offc10Atom.bytes 0))) ∧
        MlKemV5SymEngine.lookupSlot 96 .w128 ebEnd.slots = some (.val (.v128 (decodeU128 cst16_offc00Atom.bytes 0))) ∧ MlKemV5SymEngine.lookupSlot 112 .w128 ebEnd.slots = some (.val (.v128 (decodeU128 cst16_offbf0Atom.bytes 0))) ∧
        MlKemV5SymEngine.lookupSlot 384 .w128 ebEnd.slots = some (.val (.v128 (decodeU128 cst16_offbe0Atom.bytes 0))) ∧
        MlKemV5SymEngine.lookupSlot 400 .w128 ebEnd.slots = some (.val (.v128 (Ntt768SimdBase.dup2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64 h1 1)))) ∧
        MlKemV5SymEngine.lookupSlot 416 .w128 ebEnd.slots = some (.val (.v128 (Ntt768SimdBase.dup2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64 h1 0)))) ∧
        MlKemV5SymEngine.lookupSlot 432 .w128 ebEnd.slots = some (.val (.v128 (Ntt768SimdBase.dup2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64 h0 1)))) ∧
        MlKemV5SymEngine.lookupSlot 448 .w128 ebEnd.slots = some (.val (.v128 (Ntt768SimdBase.dup2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64 h0 0)))) ∧
        ([67, 56, 100, 37, 35, 97, 96, 94, 92, 91, 58].map (MlKemV5SymEngine.extEnvGet e2)) =
          [.val (.int .w64 0#64), .ptr 0 27899, .ptr 0 28152, .val (.int .w64 0x220#64), .val (.int .w64 0x100#64), .ptr 0 27888, .ptr 0 30032, .ptr 0 29072, .ptr 0 17424, .ptr 0 8464, .ptr 5 0] :=
      by set_option maxRecDepth 4096 in exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases hPost with ⟨e2, ebEnd, hPostStep, hEB, hEL, hED, h56, h64, h72, h136, h144, h152, h160, h80, h96, h112, h384, h400, h416, h432, h448, hB4Out⟩
    have hM4 : MlKemV5SymEngine.ExtBufsMatch bases2 [ebSt4, eb4, eb5, eb6, eb7]
        [.init (ab 0) .full stack4, .init (genKpDivSymAddr pl 4) .discarded cst16_offbe0Atom.bytes, .init (genKpDivSymAddr pl 5) .discarded cst16_offc00Atom.bytes,
         .init (genKpDivSymAddr pl 6) .discarded cst16_offc10Atom.bytes, .init (genKpDivSymAddr pl 7) .discarded cst16_offbf0Atom.bytes] := by
      have hSl4 : ∀ k v, k + 16 ≤ 64 → v = decodeU128 hash64 k → 10032 + k + ProofLib.V4.MemW.w128.bytes ≤ stack4.length ∧
          MlKemV5SymEngine.ExtVal.Matches bases2 (.val (.v128 v)) (Val.decodeLE .w128 ((stack4.drop (10032 + k)).take 16)) := fun k v hk hv =>
        ⟨by rw [hLen4]; simp [ProofLib.V4.MemW.bytes]; omega, by rw [← MlKemV5SymEngine.slice_of_slice (o1 := 10032) (l1 := 64) hk, hHashSlice, hv, ← encodeLE_w128_decodeU128 (by omega), Val.decodeLE_encodeLE .w128 rfl]; rfl⟩
      refine MlKemV5SymEngine.extBufsMatch_cons ?_ (MlKemV5SymEngine.extBufsMatch_cons (MlKemV5SymEngine.ExtBuf.Matches.init_constBytes (by decide))
        (MlKemV5SymEngine.extBufsMatch_cons (MlKemV5SymEngine.ExtBuf.Matches.init_constBytes (by decide)) (MlKemV5SymEngine.extBufsMatch_cons (MlKemV5SymEngine.ExtBuf.Matches.init_constBytes (by decide))
        (MlKemV5SymEngine.extBufsMatch_cons (MlKemV5SymEngine.ExtBuf.Matches.init_constBytes (by decide)) (MlKemV5SymEngine.extBufsMatch_nil _)))))
      simpa only [hLen4, Bool.false_eq_true, ↓reduceIte] using MlKemV5SymEngine.ExtBuf.Matches.init_slots (bases := bases2) (base := ab 0) (dq := .full)
        (bs := stack4) (slots := ebSt4.slots) (keepOrig := false) (by rw [hLen4]; decide) (fun o w ev hm => by
          simp only [ebSt4, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact hSl4 0 h0 (by decide) hh0
          · exact hSl4 16 h1 (by decide) hh1
          · exact hSl4 32 h2 (by decide) hh2
          · exact hSl4 48 h3 (by decide) hh3
          · exact ⟨by rw [hLen4]; decide, by rw [hS4_160, Val.decodeLE_encodeLE .w64 rfl]; rfl⟩)
    rw [show (mlkemV5GenKp_l1.blocks[2]!).ops.drop 11 = (mlkemV5GenKp_l1.blocks[2]!).ops.drop 11 ++ [] from (List.append_nil _).symm]
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hMergeBack) ?_)
    refine Entails.trans (by simp only [genKpDivSampleRo, interpBufMem_cons_init, interpBufMem_nil, sepConj_emp]; sep_perm :
        _ ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack4, .init (genKpDivSymAddr pl 4) .discarded cst16_offbe0Atom.bytes,
          .init (genKpDivSymAddr pl 5) .discarded cst16_offc00Atom.bytes, .init (genKpDivSymAddr pl 6) .discarded cst16_offc10Atom.bytes,
          .init (genKpDivSymAddr pl 7) .discarded cst16_offbf0Atom.bytes] ∗ (ptsTo seedPtr dqSeed seed.toList ∗ ptsTo (genKpDivSymAddr pl 3) .discarded keccakRcAtom.bytes)) ?_
    refine MlKemV5SymEngine.wpOps_of_stepExtOpsFast_rel (ecfg := alignCfg) (bases := bases2) (fun _ => habAlign)
      (fun i eb hi => by match i with | 0 | 1 | 2 | 3 | 4 => simp at hi; subst hi; rfl | _ + 5 => simp at hi)
      (MlKemV5SymEngine.symMapOfBase_sound fun s ev h => by match s with | 3 | 4 | 5 | 6 | 7 => simp at h; subst h; simp [MlKemV5SymEngine.ExtVal.Matches, bases2, genKpDivEnvCtx] | 0 | 1 | 2 | _ + 8 => simp at h)
      (uninitAllocaMap_sound rfl) hPostStep (by rw [hEnv1Eq]; exact MlKemV5SymEngine.extEnvMatches_map_eval (senv := senv11) rfl) hM4 fun env2 mEnd hEnv2 hMEnd => ?_
    dsimp only [ProofLib.V4.wpOps]; rw [show (mlkemV5GenKp_l1.blocks[2]!).term = .br 4 [67, 56, 100, 37, 35, 97, 96, 94, 92, 91, 58] from rfl]; dsimp only [ProofLib.V4.wpTerm]
    rw [show ProofLib.V4.envGetList env2 [67, 56, 100, 37, 35, 97, 96, 94, 92, 91, 58] = b4Args (ab 0) (genKpDivSymAddr pl 3) 0#64 from by
      have hL := MlKemV5SymEngine.extEnvGetList_matches hEnv2 [67, 56, 100, 37, 35, 97, 96, 94, 92, 91, 58]
      rw [hB4Out] at hL; exact MlKemV5SymEngine.extEnvMatches_eq_map_eval rfl hL]
    rcases MlKemV5SymEngine.extBufsMatch_cons_elim hMEnd with ⟨cE, r4a, rfl, hCE, hMa⟩; rcases MlKemV5SymEngine.extBufsMatch_cons_elim hMa with ⟨c4, r4b, rfl, hC4, hMb⟩
    rcases MlKemV5SymEngine.extBufsMatch_cons_elim hMb with ⟨c5, r4c, rfl, hC5, hMc⟩; rcases MlKemV5SymEngine.extBufsMatch_cons_elim hMc with ⟨c6, r4d, rfl, hC6, hMd⟩
    rcases MlKemV5SymEngine.extBufsMatch_cons_elim hMd with ⟨c7, nil4, rfl, hC7, hNil4⟩; cases MlKemV5SymEngine.extBufsMatch_nil_elim hNil4
    rcases hCE with ⟨stackEnd, hCEEq, hLenEnd, _, _, _, hSlotsEnd⟩; rw [hEB, hED] at hCEEq; rw [hEL] at hLenEnd; subst hCEEq
    have hRoEq : ∀ (a : BitVec 64) (bs : List (BitVec 8)) (c : ProofLib.Core.V5.BufCell), bs.length = 16 →
        MlKemV5SymEngine.ExtBuf.Matches bases2 { base := a, len := 16, dq := .discarded, constBytes := some bs } c → c = .init a .discarded bs :=
      fun a bs c hL ⟨bs', hEq, hL', _, hCb, _, _⟩ => by
        dsimp only at hL' hEq; have hT := hCb bs 0 16 rfl rfl
        simp only [List.drop_zero, List.take_of_length_le (by omega : bs'.length ≤ 16), List.take_of_length_le (by omega : bs.length ≤ 16)] at hT; subst hT; exact hEq
    rw [hRoEq _ _ _ (by decide) hC4, hRoEq _ _ _ (by decide) hC5, hRoEq _ _ _ (by decide) hC6, hRoEq _ _ _ (by decide) hC7]
    have hSlot : ∀ {o : Nat} {w : MemW} {ev : MlKemV5SymEngine.ExtVal}, MlKemV5SymEngine.lookupSlot o w ebEnd.slots = some ev →
        MlKemV5SymEngine.extValIsExact ev = true → o + w.bytes ≤ 29968 → (stackEnd.drop o).take w.bytes = Val.encodeLE w (ev.eval bases2) := fun hLk hEx hO => by
      have hM := MlKemV5SymEngine.ExtVal.eq_eval_of_matches hEx (hSlotsEnd _ _ _ (MlKemV5SymEngine.lookupSlot_mem hLk)).2
      rw [← hM, Val.encodeLE_decodeLE _ (by simp [hLenEnd]; omega)]
    have hRho0 : h0 = decodeU128 (hash64.take 32) 0 := by rw [hh0]; simp [decodeU128, List.take_take]
    have hRho16 : h1 = decodeU128 (hash64.take 32) 16 := by rw [hh1]; simp [decodeU128, List.drop_take, List.take_take]
    refine Entails.trans (by simp only [genKpDivSampleRo, interpBufMem_cons_init, interpBufMem_nil, sepConj_emp]; sep_perm)
      (hCont stackEnd
        { len := hLenEnd, rhoLen := by simp,
          slot56 := hSlot h56 rfl (by decide), slot64 := hSlot h64 rfl (by decide), slot72 := hSlot h72 rfl (by decide),
          slot136 := hSlot h136 rfl (by decide), slot144 := hSlot h144 rfl (by decide), slot152 := hSlot h152 rfl (by decide), slot160 := hSlot h160 rfl (by decide),
          slot80 := hSlot h80 rfl (by decide), slot96 := hSlot h96 rfl (by decide), slot112 := hSlot h112 rfl (by decide), slot384 := hSlot h384 rfl (by decide),
          slot400 := hRho16 ▸ hSlot h400 rfl (by decide), slot416 := hRho16 ▸ hSlot h416 rfl (by decide),
          slot432 := hRho0 ▸ hSlot h432 rfl (by decide), slot448 := hRho0 ▸ hSlot h448 rfl (by decide) })

private theorem step_b0_to_b4
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp}
    (hFold : ∀ b vs, wpBlockStep arm64V4Arch .erased (genKpDivEnvCtx pl) cfg mlkemV5GenKp_l1 ab
      post tailPost (fun o _ => onExit o) jump b vs ⊢ jump b vs)
    {dqSeed : Dfrac} {seedPtr outPtr : BitVec 64} {seed : List.Vector (BitVec 8) 64}
    (hab : (ab 0).toNat + 29968 ≤ 2 ^ 64) (habAlign : (ab 0).toNat % 16 = 0)
    (hCont : ∀ stack : List (BitVec 8),
      Phase1AStack (ab 0) ((sha3_512List (seed.toList.take 32 ++ [3#8])).take 32) stack →
      (ptsTo (ab 0) .full stack ∗ ptsTo seedPtr dqSeed seed.toList ∗ genKpDivSampleRo pl) ⊢
        jump 4 (b4Args (ab 0) (genKpDivSymAddr pl 3) 0#64)) :
    (ptsToUninit (ab 0) 29968 ∗ ptsTo seedPtr dqSeed seed.toList ∗ genKpDivSampleRo pl) ⊢
      jump 0 [.int .w64 seedPtr, .int .w64 outPtr] :=
  step_b0_b1_calls hFold hab fun _ hLen0 hS0_160 =>
    step_b1_post hLen0 hS0_160 fun _ hLen hLo hHi hB3 hP29072 hP160 =>
      step_b2_to_b4 hFold hab habAlign hLen hLo hHi hB3 hP29072 hP160 hCont

/-! ### 4a. Keccak-f[1600] 24-Round Loop Specs (`K1`..`K6`, `KE1`, `KE2`) via `MlKemV5RejKeccak` -/

private def KPreservedOutside (written : List Nat) (stack0 stack1 : List (BitVec 8)) : Prop :=
  ∀ off len, off + len ≤ 29968 →
    (∀ w ∈ written, off + len ≤ w ∨ w + 16 ≤ off) →
    (stack1.drop off).take len = (stack0.drop off).take len

private structure KeccakLoopSpec where
  b0 : BlockId
  bExit : BlockId
  inArgs : List KeccakNeonPermute.KParamDesc
  exitArgs : List KeccakNeonPermute.KExitDesc
  inSlots : List (Nat × Nat)
  outSlots : List (Nat × Nat)
  written : List Nat

private def KeccakLoopSpec.toCfg (sp : KeccakLoopSpec) : MlKemV5RejKeccak.KeccakLoopCfg :=
  MlKemV5RejKeccak.KeccakLoopCfg.ofSpills sp.inArgs sp.inSlots sp.outSlots sp.written sp.exitArgs

private def checkKeccakLoop (fn : V4Fn) (sp : KeccakLoopSpec) : Bool :=
  let cfg := sp.toCfg
  MlKemV5RejKeccak.checkKeccak24Flat fn sp.b0 sp.bExit 29968 cfg 8 &&
  (cfg.slots.map Prod.fst).all (fun o => sp.written.contains o) &&
  sp.inSlots.all (fun p => p.1 % 16 == 0 && p.1 + 16 ≤ 29968 && p.2 < 25) &&
  sp.outSlots.all (fun p => p.1 % 16 == 0 && p.1 + 16 ≤ 29968 && p.2 < 25) &&
  sp.outSlots.all (fun p => (cfg.outSlots.any fun q => q.1 == BitVec.ofNat 64 p.1 && q.2 == some p.2))

private theorem bufReaches_keccakLoop
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {sp : KeccakLoopSpec} (hChk : checkKeccakLoop mlkemV5GenKp_l1 sp = true)
    (rcAddr : BitVec 64) (s0 s1 : CryptoGames.SHA3.KeccakState) (passVals : List Val) (stack : List (BitVec 8))
    (hLen : stack.length = 29968)
    (hInSlots : ∀ p ∈ sp.inSlots, p.1 % 16 = 0 ∧ p.1 + 16 ≤ 29968 ∧
      (stack.drop p.1).take 16 = Val.encodeLE .w128 (.v128 (KeccakNeonDefs.dualLane s0 s1 p.2)))
    (hCont : ∀ stack', stack'.length = 29968 → KPreservedOutside sp.written stack stack' →
      (∀ p ∈ sp.outSlots, p.1 % 16 = 0 ∧ p.1 + 16 ≤ 29968 ∧
        (stack'.drop p.1).take 16 = Val.encodeLE .w128 (.v128 (KeccakNeonDefs.dualLane (CryptoGames.SHA3.keccakF1600 s0) (CryptoGames.SHA3.keccakF1600 s1) p.2))) →
      BufReaches (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968)) symAddr ab tls Stop sp.bExit
        (KeccakNeonPermute.evalLoopExitArgs (ab 0) (CryptoGames.SHA3.keccakF1600 s0) (CryptoGames.SHA3.keccakF1600 s1) rcAddr passVals sp.exitArgs)
        [] [.init (ab 0) .full stack', .init rcAddr .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968)) symAddr ab tls Stop sp.b0
      (KeccakNeonPermute.evalLoopParams (ab 0) s0 s1 rcAddr 0#64 passVals sp.inArgs)
      [] [.init (ab 0) .full stack, .init rcAddr .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  simp only [checkKeccakLoop, Bool.and_eq_true] at hChk
  rcases hChk with ⟨⟨⟨⟨hFlat, hSubWr⟩, _⟩, hOutBnd⟩, hOutMem⟩
  refine MlKemV5BufSim.bufReaches_keptAllocaPlan
    (MlKemV5RejKeccak.bufReaches_keccak24_of_check (fn := mlkemV5GenKp_l1) (bid := sp.b0) (exitBid := sp.bExit)
      (stkLen := 29968) (fuel := 8) sp.toCfg hFlat (stkIdx := 0) (rcIdx := 1) (by decide) (by decide) hLen ?_ rfl rfl ?_)
  · intro p hp k hk
    simp only [KeccakLoopSpec.toCfg, MlKemV5RejKeccak.KeccakLoopCfg.inSlots, MlKemV5RejKeccak.KeccakLoopCfg.ofSpills, List.mem_map] at hp
    rcases hp with ⟨⟨o, _, _⟩, ⟨_, _, hEq⟩, rfl⟩; cases hEq; dsimp only at hk
    rcases Option.map_eq_some_iff.mp hk with ⟨⟨o2, k2⟩, hFind, rfl⟩
    have hOEq : o2 = o := by simpa using List.find?_some hFind
    subst hOEq; have ⟨_, hBnd, hSl⟩ := hInSlots (o2, k2) (List.mem_of_find?_eq_some hFind)
    rw [show (BitVec.ofNat 64 o2).toNat = o2 by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega), hSl, ProofLib.V4.Tactics.val_encodeLE_w128]
  · intro stack' hLen' hOutSlots' hPresIdx
    refine MlKemV5BufSim.bufReaches_of_blocks_eq (MlKemV5BufSim.promoteFn_keptAllocaPlan_blocks mlkemV5GenKp_l1 29968).symm
      (hCont stack' hLen'
        (fun off len _ hDisj => MlKemV5SymEngine.list_slice_eq_of_getElem? fun idx hLo hHi =>
          hPresIdx idx fun o ho => by rcases hDisj o (by simpa [List.contains_eq_mem] using List.all_eq_true.mp hSubWr o ho) with h | h <;> [left; right] <;> omega)
        fun p hp => by
          have hB := List.all_eq_true.mp hOutBnd p hp; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hB
          rcases List.any_eq_true.mp (List.all_eq_true.mp hOutMem p hp) with ⟨q, hqMem, hqEq⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hqEq
          have hSl := hOutSlots' q hqMem p.2 hqEq.2; rw [hqEq.1] at hSl
          rw [show (BitVec.ofNat 64 p.1).toNat = p.1 by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega), ← ProofLib.V4.Tactics.val_encodeLE_w128] at hSl
          exact ⟨hB.1.1, hB.1.2, hSl⟩)

private def mkKeccakInArgs (nP rIdx rcIdx : Nat) (argLanes : List (Nat × Nat)) : List KeccakNeonPermute.KParamDesc :=
  (List.range nP).map fun i => if i == rIdx then .rcOff else if i == rcIdx then .rcBase else (MlKemV5BufSim.lookupNat argLanes i).elim (.pass i) .lane

private def k1Spec : KeccakLoopSpec :=
  ⟨5, 9, mkKeccakInArgs 35 0 11 [(12,18),(13,19),(14,2),(15,7),(16,8),(17,11),(18,15),(19,0),(20,5),(21,10),(22,23),(23,22),(24,24),(25,12),(26,1),(27,21),(28,20),(29,17),(30,16),(31,6),(32,9),(33,14),(34,13)],
   [.pass 1,.pass 2,.pass 3,.pass 4,.pass 5,.pass 6,.pass 7,.pass 8,.pass 9,.pass 10,.rcBase,.lane 18,.lane 19,.lane 2,.lane 7,.lane 8,.lane 11,.lane 15,.lane 0,.lane 5,.lane 10,.lane 23,.lane 22,.lane 24,.lane 12,.lane 21,.lane 20,.lane 17,.lane 16,.lane 6,.lane 9,.lane 14,.lane 13],
   [(1648,3),(2208,4)], [(1600,1),(1648,3),(2208,4)], [1600,1616,1632,1648,1664,1680,2192,2208,2240]⟩

private def k2Spec : KeccakLoopSpec :=
  ⟨10, 14, mkKeccakInArgs 35 0 11 [(12,5),(13,8),(14,22),(15,10),(16,16),(17,11),(18,9),(19,14),(20,0),(21,24),(22,6),(23,20),(24,17),(25,12),(26,21),(27,2),(28,13),(29,15),(30,1),(31,19),(32,18),(33,3),(34,23)],
   [.pass 1,.pass 2,.pass 3,.pass 4,.pass 5,.pass 6,.pass 7,.pass 8,.pass 9,.pass 10,.rcBase,.lane 5,.lane 8,.lane 22,.lane 10,.lane 16,.lane 11,.lane 9,.lane 14,.lane 0,.lane 24,.lane 6,.lane 20,.lane 17,.lane 12,.lane 21,.lane 13,.lane 15,.lane 19,.lane 18,.lane 3,.lane 23],
   [(1520,7),(2224,4)], [(1408,1),(1424,2),(1520,7),(2224,4)], [1408,1424,1520,1536,1552,1568,1584,1936,2112,2160,2224,2240]⟩

private def k3Spec : KeccakLoopSpec :=
  ⟨15, 19, mkKeccakInArgs 35 0 11 [(12,10),(13,13),(14,18),(15,11),(16,6),(17,14),(18,7),(19,9),(20,20),(21,22),(22,24),(23,21),(24,16),(25,17),(26,12),(27,15),(28,1),(29,2),(30,19),(31,23),(32,5),(33,3),(34,0)],
   [.pass 1,.pass 2,.pass 3,.pass 4,.pass 5,.pass 6,.pass 7,.pass 8,.pass 9,.pass 10,.rcBase,.lane 10,.lane 13,.lane 18,.lane 11,.lane 6,.lane 14,.lane 7,.lane 9,.lane 20,.lane 22,.lane 24,.lane 21,.lane 16,.lane 17,.lane 12,.lane 15,.lane 1,.lane 2,.lane 19,.lane 23,.lane 5,.lane 3,.lane 0],
   [(1856,8),(1920,4)], [(1376,1),(1392,2),(1856,8),(1920,4)], [1376,1392,1456,1472,1488,1504,1856,1920,2192,2240]⟩

private def k4Spec : KeccakLoopSpec :=
  ⟨20, 24, mkKeccakInArgs 34 0 11 [(12,10),(13,8),(14,13),(15,15),(16,20),(17,14),(18,4),(19,22),(20,24),(21,9),(22,21),(23,16),(24,11),(25,18),(26,17),(27,12),(28,6),(29,19),(30,23),(31,5),(32,3),(33,0)],
   [.pass 1,.pass 2,.pass 3,.pass 4,.pass 5,.pass 6,.pass 7,.pass 8,.pass 9,.pass 10,.rcBase,.lane 10,.lane 8,.lane 13,.lane 15,.lane 20,.lane 14,.lane 4,.lane 22,.lane 24,.lane 9,.lane 21,.lane 16,.lane 11,.lane 18,.lane 17,.lane 12,.lane 6,.lane 19,.lane 23,.lane 0],
   [(1824,1),(1888,7),(2032,2)], [(1696,5),(1824,1),(1888,7),(2032,2),(2176,3)], [1696,1824,1872,1888,2032,2080,2096,2128,2176,2192,2240]⟩

private def k5Spec : KeccakLoopSpec :=
  ⟨25, 29, mkKeccakInArgs 35 0 11 [(12,2),(13,0),(14,22),(15,10),(16,18),(17,24),(18,8),(19,4),(20,13),(21,19),(22,16),(23,11),(24,5),(25,12),(26,20),(27,1),(28,21),(29,9),(30,15),(31,14),(32,23),(33,6),(34,17)],
   [.pass 1,.pass 2,.pass 3,.pass 4,.pass 5,.pass 6,.pass 7,.pass 8,.pass 9,.pass 10,.rcBase,.lane 2,.lane 0,.lane 22,.lane 10,.lane 18,.lane 24,.lane 8,.lane 4,.lane 13,.lane 19,.lane 16,.lane 11,.lane 5,.lane 12,.lane 20,.lane 1,.lane 21,.lane 9,.lane 15,.lane 14,.lane 23,.lane 6,.lane 17],
   [(1440,3),(1952,7)], [(1264,2),(1440,3),(1952,7)], [1264,1280,1296,1312,1328,1344,1360,1440,1952,2112,2144,2160]⟩

private def k6Spec : KeccakLoopSpec :=
  ⟨30, 34, mkKeccakInArgs 29 0 11 [(12,22),(13,15),(14,8),(15,24),(16,9),(17,0),(18,12),(19,16),(20,21),(21,3),(22,11),(23,20),(24,19),(25,23),(26,17),(27,18),(28,14)],
   [.pass 1,.pass 2,.pass 3,.pass 4,.pass 5,.pass 6,.pass 7,.pass 8,.pass 9,.pass 10,.rcBase,.lane 22,.lane 15,.lane 8,.lane 24,.lane 9,.lane 0,.lane 12,.lane 16,.lane 21,.lane 3,.lane 11,.lane 20,.lane 19,.lane 23,.lane 17,.lane 18,.lane 14],
   [(1712,10),(1728,5),(1760,1),(1776,6),(1792,2),(1808,7),(1904,13),(2144,4)],
   [(1712,10),(1728,5),(1760,1),(1776,6),(1792,2),(1808,7),(1904,13),(2144,4)], [1712,1728,1744,1760,1776,1792,1808,1904,2016,2048,2064,2112,2144,2160]⟩

private def ke1Spec : KeccakLoopSpec :=
  ⟨85, 89, mkKeccakInArgs 35 1 12 [(13,19),(14,21),(15,9),(16,12),(17,17),(18,8),(19,20),(20,15),(21,11),(22,1),(23,23),(24,24),(25,14),(26,16),(27,10),(28,13),(29,18),(30,22),(31,7),(32,5),(33,6),(34,0)],
   [.pass 0,.pass 2,.pass 3,.pass 4,.pass 5,.pass 6,.pass 7,.pass 8,.pass 9,.pass 10,.pass 11,.rcBase,.lane 19,.lane 21,.lane 9,.lane 12,.lane 17,.lane 8,.lane 20,.lane 15,.lane 11,.lane 1,.lane 23,.lane 24,.lane 14,.lane 16,.lane 10,.lane 13,.lane 18,.lane 22,.lane 7,.lane 5,.lane 6,.lane 0],
   [(2032,2),(2176,3),(2240,4)], [(2032,2),(2176,3),(2240,4)], [1968,1984,2000,2032,2080,2096,2128,2176,2192,2208,2240]⟩

private def ke2Spec : KeccakLoopSpec :=
  ⟨91, 95, mkKeccakInArgs 38 37 12 [(13,19),(14,1),(15,20),(16,11),(17,10),(18,15),(19,5),(20,9),(21,8),(22,22),(23,24),(24,12),(25,14),(26,18),(27,16),(28,17),(29,6),(30,7),(31,13),(32,21),(34,2),(35,23),(36,0)],
   [.pass 0,.pass 1,.pass 2,.pass 3,.pass 4,.pass 5,.pass 6,.pass 7,.pass 8,.pass 9,.pass 10,.pass 11,.rcBase,.lane 19,.lane 1,.lane 20,.lane 11,.lane 10,.lane 15,.lane 5,.lane 9,.lane 8,.lane 22,.lane 24,.lane 12,.lane 14,.lane 18,.lane 16,.lane 17,.lane 6,.lane 7,.lane 13,.lane 21,.pass 33,.lane 2,.lane 23,.lane 0],
   [(2144,4),(2224,3)], [(2144,4),(2224,3)], [1904,1920,1936,1952,2016,2048,2064,2112,2144,2160,2208,2224]⟩

private theorem checkKeccakLoop_k1 : checkKeccakLoop mlkemV5GenKp_l1 k1Spec = true := by decide +kernel
private theorem checkKeccakLoop_k2 : checkKeccakLoop mlkemV5GenKp_l1 k2Spec = true := by decide +kernel
private theorem checkKeccakLoop_k3 : checkKeccakLoop mlkemV5GenKp_l1 k3Spec = true := by decide +kernel
private theorem checkKeccakLoop_k4 : checkKeccakLoop mlkemV5GenKp_l1 k4Spec = true := by decide +kernel
private theorem checkKeccakLoop_k5 : checkKeccakLoop mlkemV5GenKp_l1 k5Spec = true := by decide +kernel
private theorem checkKeccakLoop_k6 : checkKeccakLoop mlkemV5GenKp_l1 k6Spec = true := by decide +kernel
private theorem checkKeccakLoop_ke1 : checkKeccakLoop mlkemV5GenKp_l1 ke1Spec = true := by decide +kernel
private theorem checkKeccakLoop_ke2 : checkKeccakLoop mlkemV5GenKp_l1 ke2Spec = true := by decide +kernel

/-! ### 4b. 8-Byte Reflective Shuffle Engine (`B4`, `B9`, `B14..B39`, `B84..B96`) -/

private def pack2x64 (lo hi : BitVec 64) : BitVec 128 := hi ++ lo

private theorem pack2x64_eq_dualLane (s0 s1 : CryptoGames.SHA3.KeccakState) (j : Nat) :
    pack2x64 (s0.getD j 0#64) (s1.getD j 0#64) = KeccakNeonDefs.dualLane s0 s1 j := rfl

private theorem pack2x64_truncate_lo (lo hi : BitVec 64) :
    (pack2x64 lo hi).truncate 64 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i h64
  simp only [pack2x64, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, h64, decide_true, Bool.true_and, ↓reduceIte]

private theorem lane64_pack2x64_0 (lo hi : BitVec 64) :
    HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (pack2x64 lo hi) 0 = lo :=
  HookDischarge.CryptoMlKem.Poly.Lane16.lane64_pack2x64 (fun i => if i = 0 then lo else hi) 0

private theorem lane64_pack2x64_1 (lo hi : BitVec 64) :
    HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (pack2x64 lo hi) 1 = hi :=
  HookDischarge.CryptoMlKem.Poly.Lane16.lane64_pack2x64 (fun i => if i = 0 then lo else hi) 1

private theorem pack2x64_of_v128 (v : BitVec 128) :
    pack2x64 (v.truncate 64) ((v >>> 64).truncate 64) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i h128
  simp only [pack2x64, BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h64 : i < 64
  · simp [h64]
  · simp [h64, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

private theorem encodeLE_w128_pack2x64 (lo hi : BitVec 64) :
    Val.encodeLE .w128 (.v128 (pack2x64 lo hi)) =
      Val.encodeLE .w64 (.int .w64 lo) ++ Val.encodeLE .w64 (.int .w64 hi) := by
  rw [ProofLib.V4.Tactics.val_encodeLE_w128, ProofLib.V4.Tactics.val_encodeLE_w64,
      ProofLib.V4.Tactics.val_encodeLE_w64]
  have h0 : BitVec.extractLsb' 0 64 (pack2x64 lo hi) = lo := lane64_pack2x64_0 lo hi
  have h1 : BitVec.extractLsb' 64 64 (pack2x64 lo hi) = hi := lane64_pack2x64_1 lo hi
  simp only [AsmCore.leBytes128, AsmCore.leBytes64, h0, h1, List.cons_append, List.nil_append]

private theorem sRaw_2107_eq (l1 h1 l2 h2 : BitVec 64) : Ntt768SimdBase.simdZip1_2d (pack2x64 l1 h1) (pack2x64 l2 h2) = pack2x64 l1 l2 := by
  simp only [Ntt768SimdBase.simdZip1_2d, HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64, lane64_pack2x64_0]; rfl

private theorem sRaw_2111_eq (l1 h1 l2 h2 : BitVec 64) : Ntt768SimdBase.simdZip2_2d (pack2x64 l1 h1) (pack2x64 l2 h2) = pack2x64 h1 h2 := by
  simp only [Ntt768SimdBase.simdZip2_2d, HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64, lane64_pack2x64_1]; rfl

private theorem sRaw_2232_eq (l h : BitVec 64) : (HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (pack2x64 l h) 1).zeroExtend 128 = pack2x64 h 0#64 := by
  rw [lane64_pack2x64_1]; apply BitVec.eq_of_getLsbD_eq; intro i h128
  simp only [pack2x64, BitVec.getLsbD_append, BitVec.getLsbD_setWidth, h128, decide_true, Bool.true_and]
  by_cases h64 : i < 64
  · simp [h64]
  · simp [h64, BitVec.getLsbD_of_ge h i (by omega)]

private theorem sRaw_5248_eq (l h : BitVec 64) : Ntt768SimdBase.dup2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (pack2x64 l h) 0) = pack2x64 l l := by
  rw [lane64_pack2x64_0]; rfl

private theorem sRaw_5504_eq (l h : BitVec 64) : Ntt768SimdBase.dup2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (pack2x64 l h) 1) = pack2x64 h h := by
  rw [lane64_pack2x64_1]; rfl

private theorem sRaw_1519_eq (l h : BitVec 64) :
    Ntt768SimdBase.simdFneg2d (pack2x64 l h) = pack2x64 (l ^^^ 0x8000000000000000#64) (h ^^^ 0x8000000000000000#64) := by
  have h1 := Ntt768SimdBase.lane64_simdFneg2d (pack2x64 l h) 0; rw [lane64_pack2x64_0] at h1
  have h2 := Ntt768SimdBase.lane64_simdFneg2d (pack2x64 l h) 1; rw [lane64_pack2x64_1] at h2
  apply BitVec.eq_of_getLsbD_eq; intro i h128; simp only [pack2x64, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simpa [pack2x64, HookDischarge.CryptoMlKem.Poly.Lane16.lane64, h64] using congrArg (·.getLsbD i) h1
  · simpa [pack2x64, HookDischarge.CryptoMlKem.Poly.Lane16.lane64, h64, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using congrArg (·.getLsbD (i - 64)) h2

private theorem sRaw_931_eq (ml mh al ah bl bh : BitVec 64) :
    (((pack2x64 al ah ^^^ pack2x64 bl bh) &&& pack2x64 ml mh) ^^^ pack2x64 bl bh) =
      pack2x64 ((ml &&& al) ||| (~~~ml &&& bl)) ((mh &&& ah) ||| (~~~mh &&& bh)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i h128
  simp only [pack2x64, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte, decide_true, Bool.true_and]; cases ml.getLsbD i <;> cases al.getLsbD i <;> cases bl.getLsbD i <;> rfl
  · simp only [h64, ↓reduceIte, show i - 64 < 64 by omega, decide_true, Bool.true_and]; cases mh.getLsbD (i - 64) <;> cases ah.getLsbD (i - 64) <;> cases bh.getLsbD (i - 64) <;> rfl

private theorem sRaw_5139_eq (l h x : BitVec 64) :
    Ntt768SimdBase.simdIns8 (pack2x64 l h) 0 (x.truncate 8) = pack2x64 ((l &&& 0xffffffffffffff00#64) ||| (x &&& 0xff#64)) h := by
  have hMask : ∀ j : Fin 64, (0xffffffffffffff00#64 : BitVec 64).getLsbD j.val = decide (8 ≤ j.val) := by decide
  have hFF : ∀ j : Fin 64, (0xff#64 : BitVec 64).getLsbD j.val = decide (j.val < 8) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i h128
  have hL1 : ∀ v : BitVec 128, (HookDischarge.CryptoMlKem.Poly.Lane16.lane8 v ⟨i / 8, by omega⟩).getLsbD (i % 8) = v.getLsbD i := fun v => by
    simp only [HookDischarge.CryptoMlKem.Poly.Lane16.lane8, BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (i / 8) + i % 8 = i by omega]
  rw [Ntt768SimdBase.simdIns8, ← hL1, MlKemV5SymEngine.lane8_pack16x8]
  by_cases h8 : i < 8
  · have h64 : i < 64 := by omega
    simp only [show i / 8 = 0 by omega, ↓reduceIte, show i % 8 = i by omega, BitVec.truncate, BitVec.getLsbD_setWidth, h8, decide_true, Bool.true_and,
      pack2x64, BitVec.getLsbD_append, h64, BitVec.getLsbD_or, BitVec.getLsbD_and,
      hMask ⟨i, h64⟩, show ¬(8 ≤ i) by omega, decide_false, Bool.and_false, Bool.false_or, hFF ⟨i, h64⟩, Bool.and_true]
  · simp only [show i / 8 ≠ 0 by omega, ↓reduceIte, hL1, pack2x64, BitVec.getLsbD_append]
    by_cases h64 : i < 64
    · simp only [h64, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and,
        hMask ⟨i, h64⟩, show 8 ≤ i by omega, decide_true, Bool.and_true, hFF ⟨i, h64⟩, h8, decide_false, Bool.and_false, Bool.or_false]
    · simp only [h64, ↓reduceIte]

private theorem insertLane128_64_64_pack2x64_v128
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (lo hi xl xh : BitVec 64) :
    ProofLib.V4.evalCorePureOp symAddr ab tls (.insertLane128 64 64) [.v128 (pack2x64 lo hi), .v128 (pack2x64 xl xh)] =
      .v128 (pack2x64 lo xl) := by
  simp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, Val.as128, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.v128.injEq]
  apply BitVec.eq_of_getLsbD_eq; intro i h128
  rw [ProofLib.V4.bvInsertBits_getLsbD 64 64 _ _ h128]
  by_cases h64 : i < 64
  · simp only [pack2x64, BitVec.getLsbD_append, h64, show ¬ (64 ≤ i) by omega, false_and, ↓reduceIte]
  · simp only [pack2x64, BitVec.getLsbD_append, h64, h128, show 64 ≤ i by omega,
      show i - 64 < 64 by omega, and_self, ↓reduceIte]

private def cst16Word (idx : Nat) : BitVec 64 :=
  match idx with
  | 0 => (decodeU128 cst16_offc10Atom.bytes 0).truncate 64
  | 1 => ((decodeU128 cst16_offc10Atom.bytes 0) >>> 64).truncate 64
  | 2 => (decodeU128 cst16_offc00Atom.bytes 0).truncate 64
  | 3 => ((decodeU128 cst16_offc00Atom.bytes 0) >>> 64).truncate 64
  | 4 => (decodeU128 cst16_offbf0Atom.bytes 0).truncate 64
  | 5 => ((decodeU128 cst16_offbf0Atom.bytes 0) >>> 64).truncate 64
  | 6 => (decodeU128 cst16_offbe0Atom.bytes 0).truncate 64
  | 7 => ((decodeU128 cst16_offbe0Atom.bytes 0) >>> 64).truncate 64
  | _ => 0#64

private inductive SWord where
  | c64 (v : BitVec 64)
  | colVal
  | colPlus1
  | rhoW (k : Nat)
  | cst16 (idx : Nat)
  | lane (st i : Nat)
  | ptr (off : Nat)
  | rcBase
  | insB0 (v b : SWord)
  | bsl (m a b : SWord)
  | fneg64 (v : SWord)
  | sub255 (idx : Nat)
  | clamp256 (idx : Nat)
  | any (tag : Nat)
  deriving DecidableEq

private inductive SBool where
  | eq255 (idx : Nat)
  | ne255 (idx : Nat)
  | ge255 (idx : Nat)
  | gt255 (idx : Nat)
  | ge256 (idx : Nat)
  | lt256 (idx : Nat)
  deriving DecidableEq

private inductive SVal where
  | w64 (w : SWord)
  | w32 (v : BitVec 32)
  | v128 (lo hi : SWord)
  | sb (b : SBool)
  | any (tag : Nat)
  | unk
  deriving DecidableEq

private def SWord.eval (ab0 rcAddr col : BitVec 64) (rho : List (BitVec 8))
    (states : Nat → CryptoGames.SHA3.KeccakState) (extraW : Nat → BitVec 64) : SWord → BitVec 64
  | .c64 v => v
  | .colVal => col
  | .colPlus1 => col + 1#64
  | .rhoW k => decodeU64 rho (8 * k)
  | .cst16 idx => cst16Word idx
  | .lane st i => (states st).getD i 0#64
  | .ptr off => ab0 + BitVec.ofNat 64 off
  | .rcBase => rcAddr
  | .insB0 v b =>
    let vx := v.eval ab0 rcAddr col rho states extraW
    let bx := b.eval ab0 rcAddr col rho states extraW
    (vx &&& 0xffffffffffffff00#64) ||| (bx &&& 0xff#64)
  | .bsl m a b =>
    let mx := m.eval ab0 rcAddr col rho states extraW
    let ax := a.eval ab0 rcAddr col rho states extraW
    let bx := b.eval ab0 rcAddr col rho states extraW
    (mx &&& ax) ||| (~~~mx &&& bx)
  | .fneg64 v => v.eval ab0 rcAddr col rho states extraW ^^^ 0x8000000000000000#64
  | .sub255 i => extraW i - 255#64
  | .clamp256 i => BitVec.ofNat 64 (min 256 (extraW i).toNat)
  | .any tag => extraW tag

private def SBool.eval (extraW : Nat → BitVec 64) : SBool → Bool
  | .eq255 i => extraW i - 255#64 == 0#64
  | .ne255 i => !(extraW i - 255#64 == 0#64)
  | .ge255 i => decide (255#64 ≤ extraW i)
  | .gt255 i => decide (255#64 ≤ extraW i) && !(extraW i - 255#64 == 0#64)
  | .ge256 i => decide (256#64 ≤ extraW i)
  | .lt256 i => !(decide (256#64 ≤ extraW i))

private def SVal.eval (ab0 rcAddr col : BitVec 64) (rho : List (BitVec 8))
    (states : Nat → CryptoGames.SHA3.KeccakState) (extraW : Nat → BitVec 64)
    (extraV : Nat → Val) : SVal → Val
  | .w64 w => .int .w64 (w.eval ab0 rcAddr col rho states extraW)
  | .w32 v => .int .w32 v
  | .v128 lo hi => .v128 (pack2x64 (lo.eval ab0 rcAddr col rho states extraW)
                                   (hi.eval ab0 rcAddr col rho states extraW))
  | .sb b => .bool (b.eval extraW)
  | .any tag => extraV tag
  | .unk => .int .w64 0#64

private def sEnvGet (env : List SVal) (v : ProofLib.V4.VarId) : SVal :=
  env[v]?.getD (.w64 (.c64 0#64))

private def SEnvMatches (ev : SVal → Val) (senv : List SVal) (cenv : List Val) : Prop :=
  cenv.length = senv.length ∧ ∀ v : Nat, sEnvGet senv v ≠ .unk →
    ProofLib.V4.envGet cenv v = ev (sEnvGet senv v)

private theorem sEnvMatches_map (ev : SVal → Val) (senv : List SVal)
    (h0 : ev (.w64 (.c64 0#64)) = .int .w64 0#64 := by rfl) :
    SEnvMatches ev senv (senv.map ev) := by
  refine ⟨by simp, fun v _ => ?_⟩
  simp only [ProofLib.V4.envGet, sEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases senv[v]? with
  | none => exact h0.symm
  | some _ => rfl

private theorem sEnvMatches_cons (ev : SVal → Val) {senv : List SVal} {cenv : List Val}
    (h : SEnvMatches ev senv cenv) (sv : SVal) :
    SEnvMatches ev (sv :: senv) (ev sv :: cenv) := by
  refine ⟨by simp [h.1], fun v hNe => ?_⟩
  cases v with
  | zero => rfl
  | succ k => exact h.2 k hNe

private theorem sEnvMatches_cons_unk (ev : SVal → Val) {senv : List SVal} {cenv : List Val}
    (h : SEnvMatches ev senv cenv) (val : Val) :
    SEnvMatches ev (.unk :: senv) (val :: cenv) := by
  refine ⟨by simp [h.1], fun v hNe => ?_⟩
  cases v with
  | zero => simp [sEnvGet] at hNe
  | succ k => exact h.2 k hNe

private theorem sEnvGetList_eq_map {ev : SVal → Val} {senv : List SVal} {cenv : List Val}
    (h : SEnvMatches ev senv cenv) {idxs : List ProofLib.V4.VarId}
    (hNoUnk : (idxs.map (sEnvGet senv)).all (· != .unk) = true) :
    ProofLib.V4.envGetList cenv idxs = (idxs.map (sEnvGet senv)).map ev := by
  rw [ProofLib.V4.envGetList, List.map_map]
  simp only [List.all_eq_true, List.mem_map, bne_iff_ne, ne_eq] at hNoUnk
  exact List.map_congr_left fun v hv => h.2 v (hNoUnk _ ⟨v, hv, rfl⟩)

private theorem bv64_gt255_iff (x : BitVec 64) :
    (decide (255#64 ≤ x) && !(x - 255#64 == 0#64)) = decide (256 ≤ x.toNat) := by
  have hSub : (x - 255#64 == 0#64) = (x == 255#64) := by
    by_cases h : x = 255#64
    · subst h; rfl
    · rw [beq_false_of_ne h, beq_false_of_ne (fun heq => h (by bv_omega))]
  rw [hSub, show decide (255#64 ≤ x) = decide (255 ≤ x.toNat) from by simp [BitVec.le_def],
    show (x == 255#64) = decide (x.toNat = 255) from by
      by_cases h : x.toNat = 255
      · have hx : x = 255#64 := BitVec.eq_of_toNat_eq (by simpa using h); simp [hx]
      · simp [h, beq_false_of_ne (fun heq : x = 255#64 => h (by subst heq; rfl))]]
  by_cases h1 : 255 ≤ x.toNat <;> by_cases h2 : x.toNat = 255 <;> by_cases h3 : 256 ≤ x.toNat <;>
    simp_all <;> omega

private theorem bv64_clamp256 (x : BitVec 64) :
    (if (decide (255#64 ≤ x) && !(x - 255#64 == 0#64)) then 256#64 else x) =
      BitVec.ofNat 64 (min 256 x.toNat) := by
  rw [bv64_gt255_iff]
  by_cases h : 256 ≤ x.toNat
  · simp [h]
  · simp [h, Nat.min_eq_right (by omega : x.toNat ≤ 256)]

private def sPut8 (slots : List (Nat × SWord)) (off : Nat) (w : SWord) : List (Nat × SWord) :=
  (off, w) :: slots.filter (fun p => p.1 != off)

private def sAddW8 (ws : List Nat) (off : Nat) : List Nat :=
  if ws.contains off then ws else off :: ws

private def stepSPure (allowUnk : Bool) (p : CorePureOp) (args : List SVal) : Option SVal :=
  match p, args with
  | .allocaAddr 0 off, [] => if 0 ≤ off then some (.w64 (.ptr off.toNat)) else none
  | .const .w64 c, [] => some (.w64 (.c64 c))
  | .const .w32 c, [] => some (.w32 c)
  | .const128 c, [] => some (.v128 (.c64 (c.truncate 64)) (.c64 ((c >>> 64).truncate 64)))
  | .zext .w32 .w64, [.w32 c] => some (.w64 (.c64 (c.zeroExtend 64)))
  | .bin .or .w32, [.w32 x, .w32 y] => some (.w32 (x ||| y))
  | .bin .or .w64, [.w64 (.c64 0#64), .w64 w] | .bin .or .w64, [.w64 w, .w64 (.c64 0#64)] => some (.w64 w)
  | .bin .or .w64, [.w64 (.c64 x), .w64 (.c64 y)] => some (.w64 (.c64 (x ||| y)))
  | .bin .add .w64, [.w64 (.ptr o), .w64 (.c64 c)] | .bin .add .w64, [.w64 (.c64 c), .w64 (.ptr o)] =>
    if o + c.toNat < 29968 then some (.w64 (.ptr (o + c.toNat))) else none
  | .bin .add .w64, [.w64 (.c64 x), .w64 (.c64 y)] => some (.w64 (.c64 (x + y)))
  | .bin .add .w64, [.w64 .colVal, .w64 (.c64 1#64)] | .bin .add .w64, [.w64 (.c64 1#64), .w64 .colVal] =>
    some (.w64 .colPlus1)
  | .insertLane128 64 64, [.v128 lo _, .v128 x _] => some (.v128 lo x)
  | .bin .sub .w64, [a, b] =>
    if !allowUnk then none else
    match a, b with
    | .w64 (.any i), .w64 (.c64 255#64) => some (.w64 (.sub255 i))
    | _, _ => some .unk
  | .cmp .slt .w64, [_, _] | .ovf .subS .w64, [_, _] => if allowUnk then some .unk else none
  | .cmp .eq .w64, [a, b] =>
    if !allowUnk then none else
    match a, b with
    | .w64 (.sub255 i), .w64 (.c64 0#64) => some (.sb (.eq255 i))
    | _, _ => some .unk
  | .cmp .uge .w64, [a, b] =>
    if !allowUnk then none else
    match a, b with
    | .w64 (.any i), .w64 (.c64 255#64) => some (.sb (.ge255 i))
    | .w64 (.any i), .w64 (.c64 256#64) => some (.sb (.ge256 i))
    | _, _ => some .unk
  | .boolNot, [a] =>
    if !allowUnk then none else
    match a with
    | .sb (.eq255 i) => some (.sb (.ne255 i))
    | .sb (.ge256 i) => some (.sb (.lt256 i))
    | _ => some .unk
  | .boolAnd, [a, b] =>
    if !allowUnk then none else
    match a, b with
    | .sb (.ge255 i), .sb (.ne255 j) | .sb (.ne255 i), .sb (.ge255 j) =>
      if i == j then some (.sb (.gt255 i)) else some .unk
    | _, _ => some .unk
  | .select (.int .w64), [.sb (.gt255 i), .w64 (.c64 256#64), .w64 (.any j)] =>
    if allowUnk && i == j then some (.w64 (.clamp256 i)) else none
  | _, _ => none

private def stepSRaw (id : Nat) (args : List SVal) : Option SVal :=
  match id, args with
  | 835, [.v128 l1 h1, .v128 l2 h2] => if l1 == l2 && h1 == h2 then some (.v128 l1 h1) else none
  | 2107, [.v128 l1 _, .v128 l2 _] => some (.v128 l1 l2)
  | 2111, [.v128 _ h1, .v128 _ h2] => some (.v128 h1 h2)
  | 2232, [.v128 _ h] => some (.v128 h (.c64 0#64))
  | 5248, [.v128 l _] => some (.v128 l l)
  | 5504, [.v128 _ h] => some (.v128 h h)
  | 263, [.v128 l _] | 273, [.v128 l _] => some (.w64 l)
  | 5511, [.v128 _ h] => some (.w64 h)
  | 1519, [.v128 l h] => some (.v128 (.fneg64 l) (.fneg64 h))
  | 931, [.v128 ml mh, .v128 al ah, .v128 bl bh] => some (.v128 (.bsl ml al bl) (.bsl mh ah bh))
  | 5139, [.v128 l h, .w64 x] => some (.v128 (.insB0 l x) h)
  | _, _ => none

private def stepSOpWith (allowUnk : Bool) (op : Op) (env : List SVal) (slots : List (Nat × SWord))
    (written : List Nat) : Option (List SVal × List (Nat × SWord) × List Nat) :=
  match op with
  | .pure p avs => (stepSPure allowUnk p (avs.map (sEnvGet env))).map fun sv => (sv :: env, slots, written)
  | .isaRaw id avs => (stepSRaw id (avs.map (sEnvGet env))).map fun sv => (sv :: env, slots, written)
  | .load .w64 av =>
    match sEnvGet env av with
    | .w64 (.ptr off) =>
      if off % 8 == 0 && off + 8 ≤ 29968 then
        (MlKemV5BufSim.lookupNat slots off).map fun w => (.w64 w :: env, slots, written)
      else none
    | _ => none
  | .load .w128 av =>
    match sEnvGet env av with
    | .w64 (.ptr off) =>
      if off % 8 == 0 && off + 16 ≤ 29968 then
        match MlKemV5BufSim.lookupNat slots off, MlKemV5BufSim.lookupNat slots (off + 8) with
        | some lo, some hi => some (.v128 lo hi :: env, slots, written)
        | _, _ => none
      else none
    | _ => none
  | .store .w64 av vv =>
    match sEnvGet env av, sEnvGet env vv with
    | .w64 (.ptr off), .w64 w =>
      if off % 8 == 0 && off + 8 ≤ 29968 then some (env, sPut8 slots off w, sAddW8 written off) else none
    | _, _ => none
  | .store .w128 av vv =>
    match sEnvGet env av, sEnvGet env vv with
    | .w64 (.ptr off), .v128 lo hi =>
      if off % 8 == 0 && off + 16 ≤ 29968 then
        some (env, sPut8 (sPut8 slots off lo) (off + 8) hi, sAddW8 (sAddW8 written off) (off + 8))
      else none
    | _, _ => none
  | _ => none

private def stepSOpsWith (allowUnk : Bool) : List Op → List SVal → List (Nat × SWord) → List Nat →
    Option (List SVal × List (Nat × SWord) × List Nat)
  | [], env, slots, w => some (env, slots, w)
  | op :: rest, env, slots, w =>
    match stepSOpWith allowUnk op env slots w with
    | none => none
    | some (e', s', w') => stepSOpsWith allowUnk rest e' s' w'

private abbrev stepSOps := stepSOpsWith false

private def SSlotsMatch8 (ab0 rcAddr col : BitVec 64) (rho : List (BitVec 8))
    (states : Nat → CryptoGames.SHA3.KeccakState) (extraW : Nat → BitVec 64)
    (slots : List (Nat × SWord)) (stack : List (BitVec 8)) : Prop :=
  stack.length = 29968 ∧
  ∀ off w, MlKemV5BufSim.lookupNat slots off = some w →
    off % 8 = 0 ∧ off + 8 ≤ 29968 ∧
    (stack.drop off).take 8 = Val.encodeLE .w64 (.int .w64 (w.eval ab0 rcAddr col rho states extraW))

private def SPreservedOutside8 (written : List Nat) (stack stack' : List (BitVec 8)) : Prop :=
  ∀ o l, o + l ≤ 29968 →
    (∀ w ∈ written, w + 8 ≤ o ∨ o + l ≤ w) →
    (stack'.drop o).take l = (stack.drop o).take l

private theorem sPreservedOutside8_refl (written : List Nat) (stack : List (BitVec 8)) :
    SPreservedOutside8 written stack stack := fun _ _ _ _ => rfl

private theorem sPreservedOutside8_trans {w1 w2 : List Nat} {s0 s1 s2 : List (BitVec 8)}
    (hSub : ∀ x ∈ w1, x ∈ w2)
    (h01 : SPreservedOutside8 w1 s0 s1) (h12 : SPreservedOutside8 w2 s1 s2) :
    SPreservedOutside8 w2 s0 s2 := fun o l hOL hDisj =>
  (h12 o l hOL hDisj).trans (h01 o l hOL fun w hw => hDisj w (hSub w hw))

private theorem sAddW8_mem {ws : List Nat} {off x : Nat} (hx : x ∈ ws) : x ∈ sAddW8 ws off := by
  unfold sAddW8; split_ifs <;> simp [hx]

private theorem sAddW8_self (ws : List Nat) (off : Nat) : off ∈ sAddW8 ws off := by
  unfold sAddW8; split_ifs with h
  · exact List.contains_iff_mem.mp h
  · simp

private theorem stepSOpWith_written_sub {allowUnk : Bool} {op : Op} {e e' : List SVal}
    {s s' : List (Nat × SWord)} {w w' : List Nat}
    (h : stepSOpWith allowUnk op e s w = some (e', s', w')) : ∀ x ∈ w, x ∈ w' := by
  unfold stepSOpWith at h; split at h
  · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, h⟩; cases h; exact fun _ hx => hx
  · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, h⟩; cases h; exact fun _ hx => hx
  · split at h
    · split_ifs at h; simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, h⟩; cases h; exact fun _ hx => hx
    · cases h
  · split at h
    · split_ifs at h; split at h <;> cases h; exact fun _ hx => hx
    · cases h
  · split at h
    · split_ifs at h; cases h; exact fun _ hx => sAddW8_mem hx
    · cases h
  · split at h
    · split_ifs at h; cases h; exact fun _ hx => sAddW8_mem (sAddW8_mem hx)
    · cases h
  · cases h

private theorem stepSOpsWith_written_sub {allowUnk : Bool} {ops : List Op} {e e' : List SVal}
    {s s' : List (Nat × SWord)} {w w' : List Nat}
    (h : stepSOpsWith allowUnk ops e s w = some (e', s', w')) : ∀ x ∈ w, x ∈ w' := by
  induction ops generalizing e s w with
  | nil => cases h; exact fun _ hx => hx
  | cons op rest ih =>
    simp only [stepSOpsWith] at h
    cases h1 : stepSOpWith allowUnk op e s w with
    | none => rw [h1] at h; cases h
    | some st => rw [h1] at h; exact fun x hx => ih h x (stepSOpWith_written_sub h1 x hx)

private theorem sSlotsMatch8_update {ab0 rcAddr col : BitVec 64} {rho : List (BitVec 8)}
    {states : Nat → CryptoGames.SHA3.KeccakState} {extraW : Nat → BitVec 64}
    {slots : List (Nat × SWord)} {stack : List (BitVec 8)} {off : Nat} {w : SWord}
    (hM : SSlotsMatch8 ab0 rcAddr col rho states extraW slots stack)
    (hMod : off % 8 = 0) (hBnd : off + 8 ≤ 29968) :
    SSlotsMatch8 ab0 rcAddr col rho states extraW (sPut8 slots off w)
      (ProofLib.Core.V5.updateBytes stack off (Val.encodeLE .w64 (.int .w64 (w.eval ab0 rcAddr col rho states extraW)))) := by
  have hEncLen : (Val.encodeLE .w64 (.int .w64 (w.eval ab0 rcAddr col rho states extraW))).length = 8 := rfl
  have hEnd : off + (Val.encodeLE .w64 (.int .w64 (w.eval ab0 rcAddr col rho states extraW))).length ≤ stack.length := by
    rw [hEncLen, hM.1]; exact hBnd
  refine ⟨by rw [MlKemV5SymEngine.updateBytes_length hEnd, hM.1], fun o v hLk => ?_⟩
  simp only [sPut8, MlKemV5BufSim.lookupNat] at hLk; split_ifs at hLk with hEq
  · cases hLk; cases Nat.eq_of_beq_eq_true hEq
    exact ⟨hMod, hBnd, by simpa [hEncLen] using MlKemV5SymEngine.updateBytes_slice_eq hEnd⟩
  · rw [MlKemV5SymEngine.lookupNat_filter_key (pred := (· != off))] at hLk; split_ifs at hLk with hNe
    have hNe' : o ≠ off := bne_iff_ne.mp hNe
    have ⟨hOMod, hOBnd, hOSlice⟩ := hM.2 o v hLk
    exact ⟨hOMod, hOBnd, (MlKemV5SymEngine.updateBytes_slice_disjoint hEnd (by rw [hEncLen]; omega)).trans hOSlice⟩

private theorem updateBytes_append_w128 (stack : List (BitVec 8)) (off : Nat) (lo hi : BitVec 64)
    (hLen : stack.length = 29968) (hBnd : off + 16 ≤ 29968) :
    ProofLib.Core.V5.updateBytes stack off (Val.encodeLE .w128 (.v128 (pack2x64 lo hi))) =
      ProofLib.Core.V5.updateBytes
        (ProofLib.Core.V5.updateBytes stack off (Val.encodeLE .w64 (.int .w64 lo)))
        (off + 8) (Val.encodeLE .w64 (.int .w64 hi)) := by
  rw [encodeLE_w128_pack2x64]
  have hLlo : (Val.encodeLE .w64 (.int .w64 lo)).length = 8 := rfl
  have hLhi : (Val.encodeLE .w64 (.int .w64 hi)).length = 8 := rfl
  simp only [ProofLib.Core.V5.updateBytes, hLlo, hLhi, List.length_append, show 8 + 8 = 16 from rfl]
  have hL : (stack.take off ++ Val.encodeLE .w64 (.int .w64 lo)).length = off + 8 := by simp [hLen, hLlo]; omega
  have hDropNil : (stack.take off ++ Val.encodeLE .w64 (.int .w64 lo)).drop (off + 8 + 8) = [] := List.drop_eq_nil_of_le (by rw [hL]; omega)
  rw [← List.append_assoc (stack.take off) (Val.encodeLE .w64 (.int .w64 lo)),
    List.take_append_of_le_length hL.ge, List.take_of_length_le hL.le, List.drop_append,
    hDropNil, List.nil_append, hL, List.drop_drop,
    show off + 8 + (off + 8 + 8 - (off + 8)) = off + 16 by omega]

private theorem sPreservedOutside8_update {stack : List (BitVec 8)} {off : Nat} {patch : List (BitVec 8)}
    {written : List Nat} (hLen : stack.length = 29968) (hPLen : patch.length = 8)
    (hBnd : off + 8 ≤ 29968) (hMem : off ∈ written) :
    SPreservedOutside8 written stack (ProofLib.Core.V5.updateBytes stack off patch) := fun o l _ hDisj =>
  MlKemV5SymEngine.updateBytes_slice_disjoint (by rw [hLen, hPLen]; exact hBnd)
    (by rw [hPLen]; rcases hDisj off hMem with h | h <;> [exact Or.inr h; exact Or.inl h])

private theorem stepSPure_sound
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcAddr col : BitVec 64}
    {rho : List (BitVec 8)} {states : Nat → CryptoGames.SHA3.KeccakState}
    {extraW : Nat → BitVec 64} {extraV : Nat → Val} {allowUnk : Bool}
    {p : CorePureOp} {avs : List ProofLib.V4.VarId} {senv : List SVal} {cenv : List Val} {sv : SVal}
    (hStep : stepSPure allowUnk p (avs.map (sEnvGet senv)) = some sv)
    (hM : SEnvMatches (SVal.eval (ab 0) rcAddr col rho states extraW extraV) senv cenv) :
    (allowUnk = true ∧ sv = .unk) ∨
      ProofLib.V4.evalCorePureOp symAddr ab tls p (ProofLib.V4.envGetList cenv avs) =
        sv.eval (ab 0) rcAddr col rho states extraW extraV := by
  let ev := SVal.eval (ab 0) rcAddr col rho states extraW extraV
  have hA0 : avs.map (sEnvGet senv) = [] → ProofLib.V4.envGetList cenv avs = [] := fun h => by cases avs <;> [rfl; simp at h]
  have hA1 : ∀ {x}, avs.map (sEnvGet senv) = [x] → x ≠ .unk → ProofLib.V4.envGetList cenv avs = [ev x] := fun h hx => by
    cases avs with | nil => cases h | cons a t => cases t with | cons _ _ => cases h | nil =>
      injection h with ha; simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hM.2 a (ha ▸ hx), ha, ev]
  have hA2 : ∀ {x y}, avs.map (sEnvGet senv) = [x, y] → x ≠ .unk → y ≠ .unk →
      ProofLib.V4.envGetList cenv avs = [ev x, ev y] := fun h hx hy => by
    cases avs with | nil => cases h | cons a t => cases t with | nil => cases h | cons b t2 => cases t2 with | cons _ _ => cases h | nil =>
      injection h with ha ht; injection ht with hb
      simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hM.2 a (ha ▸ hx), hM.2 b (hb ▸ hy), ha, hb, ev]
  have hA3 : ∀ {x y z}, avs.map (sEnvGet senv) = [x, y, z] → x ≠ .unk → y ≠ .unk → z ≠ .unk →
      ProofLib.V4.envGetList cenv avs = [ev x, ev y, ev z] := fun h hx hy hz => by
    cases avs with | nil => cases h | cons a t1 => cases t1 with | nil => cases h | cons b t2 => cases t2 with | nil => cases h | cons c t3 => cases t3 with | cons _ _ => cases h | nil =>
      injection h with ha ht1; injection ht1 with hb ht2; injection ht2 with hc
      simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hM.2 a (ha ▸ hx), hM.2 b (hb ▸ hy), hM.2 c (hc ▸ hz), ha, hb, hc, ev]
  unfold stepSPure at hStep; split at hStep
  · rename_i off hEq; split_ifs at hStep; cases hStep; rw [hA0 hEq]; right; cases off with | ofNat _ => rfl | negSucc _ => omega
  · rename_i _ hEq; cases hStep; rw [hA0 hEq]; exact Or.inr rfl
  · rename_i _ hEq; cases hStep; rw [hA0 hEq]; exact Or.inr rfl
  · rename_i _ hEq; cases hStep; rw [hA0 hEq]; exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, SVal.eval, SWord.eval, pack2x64_of_v128])
  · rename_i _ hEq; cases hStep; rw [hA1 hEq (by simp)]; exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, ev, SVal.eval, SWord.eval, Val.asInt])
  · rename_i _ _ hEq; cases hStep; rw [hA2 hEq (by simp) (by simp)]; exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ev, SVal.eval, Val.asInt])
  · rename_i _ hEq; cases hStep; rw [hA2 hEq (by simp) (by simp)]; exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ev, SVal.eval, SWord.eval, Val.asInt])
  · rename_i _ hEq; cases hStep; rw [hA2 hEq (by simp) (by simp)]; exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ev, SVal.eval, SWord.eval, Val.asInt])
  · rename_i _ _ hEq; cases hStep; rw [hA2 hEq (by simp) (by simp)]; exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ev, SVal.eval, SWord.eval, Val.asInt])
  · rename_i o c hEq; split_ifs at hStep; cases hStep; rw [hA2 hEq (by simp) (by simp)]
    exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ev, SVal.eval, SWord.eval, Val.asInt, BitVec.add_assoc, BitVec.ofNat_add])
  · rename_i c o hEq; split_ifs at hStep; cases hStep; rw [hA2 hEq (by simp) (by simp)]
    have hAdd : c + (ab 0 + BitVec.ofNat 64 o) = ab 0 + BitVec.ofNat 64 (o + c.toNat) := by rw [BitVec.ofNat_add]; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rw [BitVec.add_comm, BitVec.add_assoc]
    exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ev, SVal.eval, SWord.eval, Val.asInt, hAdd])
  · rename_i _ _ hEq; cases hStep; rw [hA2 hEq (by simp) (by simp)]; exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ev, SVal.eval, SWord.eval, Val.asInt])
  · rename_i hEq; cases hStep; rw [hA2 hEq (by simp) (by simp)]; exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ev, SVal.eval, SWord.eval, Val.asInt])
  · rename_i hEq; cases hStep; rw [hA2 hEq (by simp) (by simp)]; exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ev, SVal.eval, SWord.eval, Val.asInt, BitVec.add_comm])
  · rename_i _ _ _ _ hEq; cases hStep; rw [hA2 hEq (by simp) (by simp)]; exact Or.inr (insertLane128_64_64_pack2x64_v128 symAddr ab tls ..)
  · rename_i a b hEq; split_ifs at hStep with hA; have hAt : allowUnk = true := by simpa using hA
    split at hStep <;> cases hStep
    · rw [hA2 hEq (by simp) (by simp)]; exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ev, SVal.eval, SWord.eval, Val.asInt])
    · exact Or.inl ⟨hAt, rfl⟩
  · split_ifs at hStep with hA; cases hStep; exact Or.inl ⟨hA, rfl⟩
  · split_ifs at hStep with hA; cases hStep; exact Or.inl ⟨hA, rfl⟩
  · rename_i a b hEq; split_ifs at hStep with hA; have hAt : allowUnk = true := by simpa using hA
    split at hStep <;> cases hStep
    · rw [hA2 hEq (by simp) (by simp)]; exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ev, SVal.eval, SWord.eval, SBool.eval, Val.asInt])
    · exact Or.inl ⟨hAt, rfl⟩
  · rename_i a b hEq; split_ifs at hStep with hA; have hAt : allowUnk = true := by simpa using hA
    split at hStep <;> cases hStep
    · rw [hA2 hEq (by simp) (by simp)]; exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ev, SVal.eval, SWord.eval, SBool.eval, Val.asInt]; rw [Bool.eq_iff_iff]; simp [BitVec.ule, BitVec.le_def, W.bits])
    · rw [hA2 hEq (by simp) (by simp)]; exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred, ev, SVal.eval, SWord.eval, SBool.eval, Val.asInt]; rw [Bool.eq_iff_iff]; simp [BitVec.ule, BitVec.le_def, W.bits])
    · exact Or.inl ⟨hAt, rfl⟩
  · rename_i a hEq; split_ifs at hStep with hA; have hAt : allowUnk = true := by simpa using hA
    split at hStep <;> cases hStep
    · rw [hA1 hEq (by simp)]; exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, ev, SVal.eval, SBool.eval, Val.asBool])
    · rw [hA1 hEq (by simp)]; exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, ev, SVal.eval, SBool.eval, Val.asBool])
    · exact Or.inl ⟨hAt, rfl⟩
  · rename_i a b hEq; split_ifs at hStep with hA; have hAt : allowUnk = true := by simpa using hA
    split at hStep
    · rename_i i j; split_ifs at hStep with hIJ <;> cases hStep
      · cases Nat.eq_of_beq_eq_true hIJ; rw [hA2 hEq (by simp) (by simp)]; exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, ev, SVal.eval, SBool.eval, Val.asBool])
      · exact Or.inl ⟨hAt, rfl⟩
    · rename_i i j; split_ifs at hStep with hIJ <;> cases hStep
      · cases Nat.eq_of_beq_eq_true hIJ; rw [hA2 hEq (by simp) (by simp)]; exact Or.inr (by simp [ProofLib.V4.evalCorePureOp, ev, SVal.eval, SBool.eval, Val.asBool, Bool.and_comm])
      · exact Or.inl ⟨hAt, rfl⟩
    · cases hStep; exact Or.inl ⟨hAt, rfl⟩
  · rename_i i j hEq; split_ifs at hStep with hC; cases hStep
    cases Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp hC).2
    rw [hA3 hEq (by simp) (by simp) (by simp)]
    exact Or.inr (by simp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ev, SVal.eval, SWord.eval, SBool.eval, Val.asBool, ← bv64_clamp256]; split_ifs <;> first | rfl | (exfalso; simp_all [Val.ty]))
  · cases hStep

private theorem buf_step_sRaw
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcAddr col : BitVec 64}
    {rho : List (BitVec 8)} {states : Nat → CryptoGames.SHA3.KeccakState}
    {extraW : Nat → BitVec 64} {extraV : Nat → Val} {m : BufMem} {α : Type}
    {id : Nat} {avs : List ProofLib.V4.VarId} {rest : List ProofLib.Core.V5.PromotedOp}
    {senv : List SVal} {cenv : List Val} {sv : SVal}
    {k : List Val → RegEnv → ProofLib.Core.V5.FuncM α} {Q : α → BufMem → Prop}
    (hStep : stepSRaw id (avs.map (sEnvGet senv)) = some sv)
    (hM : SEnvMatches (SVal.eval (ab 0) rcAddr col rho states extraW extraV) senv cenv)
    (hCont : BufFuncMReaches m
      (ProofLib.Core.V5.evalPromotedOps symAddr ab tls rest (sv.eval (ab 0) rcAddr col rho states extraW extraV :: cenv) [] k) Q arm64BufRawSem) :
    BufFuncMReaches m (ProofLib.Core.V5.evalPromotedOps symAddr ab tls (.orig (.isaRaw id avs) :: rest) cenv [] k) Q arm64BufRawSem := by
  let ev := SVal.eval (ab 0) rcAddr col rho states extraW extraV
  let evW := SWord.eval (ab 0) rcAddr col rho states extraW
  have hDet : ∀ (id' : Nat) (ins : List Val) (out : Val), ProofLib.V4.envGetList cenv avs = ins →
      MlKemV5BufSim.evalMlKemRaw id' ins = some [out] → out = ev sv →
      BufFuncMReaches m (ProofLib.Core.V5.evalPromotedOps symAddr ab tls (.orig (.isaRaw id' avs) :: rest) cenv [] k) Q arm64BufRawSem := by
    intro id' ins out hIns hEv hOut
    rcases MlKemV5BufSim.evalMlKemRaw_sound id' ins [out] hEv with ⟨_, _, _, hTab, hD⟩
    exact ProofLib.Core.V5.BufFuncMReaches.isaRaw_det1 (out := out) hTab (fun outs' ⟨c, hRel⟩ => hD c outs' (hIns ▸ hRel)) (hOut ▸ hCont)
  have h1 : ∀ {x}, avs.map (sEnvGet senv) = [x] → x ≠ .unk → ProofLib.V4.envGetList cenv avs = [ev x] := fun h hx => by
    cases avs with | nil => cases h | cons a t => cases t with | cons _ _ => cases h | nil =>
      injection h with ha; simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hM.2 a (ha ▸ hx), ha, ev]
  have h2 : ∀ {x y}, avs.map (sEnvGet senv) = [x, y] → x ≠ .unk → y ≠ .unk → ProofLib.V4.envGetList cenv avs = [ev x, ev y] := fun h hx hy => by
    cases avs with | nil => cases h | cons a t => cases t with | nil => cases h | cons b t2 => cases t2 with | cons _ _ => cases h | nil =>
      injection h with ha ht; injection ht with hb
      simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hM.2 a (ha ▸ hx), hM.2 b (hb ▸ hy), ha, hb, ev]
  have h3 : ∀ {x y z}, avs.map (sEnvGet senv) = [x, y, z] → x ≠ .unk → y ≠ .unk → z ≠ .unk → ProofLib.V4.envGetList cenv avs = [ev x, ev y, ev z] := fun h hx hy hz => by
    cases avs with | nil => cases h | cons a t1 => cases t1 with | nil => cases h | cons b t2 => cases t2 with | nil => cases h | cons c t3 => cases t3 with | cons _ _ => cases h | nil =>
      injection h with ha ht1; injection ht1 with hb ht2; injection ht2 with hc
      simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hM.2 a (ha ▸ hx), hM.2 b (hb ▸ hy), hM.2 c (hc ▸ hz), ha, hb, hc, ev]
  unfold stepSRaw at hStep; split at hStep
  · rename_i l1 h1' l2 h2' hEq; split_ifs at hStep with hE; cases hStep
    have ⟨hl, hh⟩ : l1 = l2 ∧ h1' = h2' := by simpa [Bool.and_eq_true] using hE
    subst hl hh; exact hDet 835 _ _ (h2 hEq (by simp) (by simp)) rfl (by simp [BitVec.or_self, ev, SVal.eval])
  · rename_i _ _ _ _ hEq; cases hStep; exact hDet 2107 _ _ (h2 hEq (by simp) (by simp)) rfl (by simp [sRaw_2107_eq, ev, SVal.eval])
  · rename_i _ _ _ _ hEq; cases hStep; exact hDet 2111 _ _ (h2 hEq (by simp) (by simp)) rfl (by simp [sRaw_2111_eq, ev, SVal.eval])
  · rename_i _ _ hEq; cases hStep; exact hDet 2232 _ _ (h1 hEq (by simp)) rfl (by simp [sRaw_2232_eq, ev, SVal.eval, SWord.eval])
  · rename_i _ _ hEq; cases hStep; exact hDet 5248 _ _ (h1 hEq (by simp)) rfl (by simp [sRaw_5248_eq, ev, SVal.eval])
  · rename_i _ _ hEq; cases hStep; exact hDet 5504 _ _ (h1 hEq (by simp)) rfl (by simp [sRaw_5504_eq, ev, SVal.eval])
  · rename_i _ _ hEq; cases hStep; exact hDet 263 _ _ (h1 hEq (by simp)) rfl (by simp [pack2x64_truncate_lo, ev, SVal.eval])
  · rename_i _ _ hEq; cases hStep; exact hDet 273 _ _ (h1 hEq (by simp)) rfl (by simp [pack2x64_truncate_lo, ev, SVal.eval])
  · rename_i _ _ hEq; cases hStep; exact hDet 5511 _ _ (h1 hEq (by simp)) rfl (by simp [lane64_pack2x64_1, ev, SVal.eval])
  · rename_i _ _ hEq; cases hStep; exact hDet 1519 _ _ (h1 hEq (by simp)) rfl (by simp [sRaw_1519_eq, ev, SVal.eval, SWord.eval])
  · rename_i _ _ _ _ _ _ hEq; cases hStep; exact hDet 931 _ _ (h3 hEq (by simp) (by simp) (by simp)) rfl (by simp [sRaw_931_eq, ev, SVal.eval, SWord.eval])
  · rename_i l h x hEq; cases hStep
    refine MlKemV5SimdBridgesWave4.buf_step_isaRaw_ins8_0 (vd := pack2x64 (evW l) (evW h)) (xn := evW x)
      (h2 hEq (by simp) (by simp)) (by simpa [sRaw_5139_eq, ev, SVal.eval, SWord.eval, evW] using hCont)
  · cases hStep

private theorem bufFuncMReaches_of_stepSOps_rel
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcAddr col : BitVec 64}
    {rho : List (BitVec 8)} {states : Nat → CryptoGames.SHA3.KeccakState}
    {extraW : Nat → BitVec 64} {extraV : Nat → Val} {restCells : BufMem}
    {allowUnk : Bool} {ops : List Op} {senv senv' : List SVal} {cenv : List Val}
    {slots slots' : List (Nat × SWord)} {written written' : List Nat}
    {stack : List (BitVec 8)} {α : Type} {k : List Val → RegEnv → ProofLib.Core.V5.FuncM α}
    {Q : α → BufMem → Prop}
    (hStep : stepSOpsWith allowUnk ops senv slots written = some (senv', slots', written'))
    (hM : if allowUnk then SEnvMatches (SVal.eval (ab 0) rcAddr col rho states extraW extraV) senv cenv
          else cenv = senv.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV))
    (hSlots : SSlotsMatch8 (ab 0) rcAddr col rho states extraW slots stack)
    (hCont : ∀ stack' cenv',
      SSlotsMatch8 (ab 0) rcAddr col rho states extraW slots' stack' →
      SPreservedOutside8 written' stack stack' →
      (written' = [] → stack' = stack) →
      (if allowUnk then SEnvMatches (SVal.eval (ab 0) rcAddr col rho states extraW extraV) senv' cenv'
       else cenv' = senv'.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV)) →
      BufFuncMReaches (.init (ab 0) .full stack' :: restCells) (k cenv' []) Q arm64BufRawSem) :
    BufFuncMReaches (.init (ab 0) .full stack :: restCells)
      (ProofLib.Core.V5.evalPromotedOps symAddr ab tls (ops.map .orig) cenv [] k) Q arm64BufRawSem := by
  let ev := SVal.eval (ab 0) rcAddr col rho states extraW extraV
  have toRel : ∀ {se ce}, (if allowUnk then SEnvMatches ev se ce else ce = se.map ev) → SEnvMatches ev se ce := fun h => by
    cases allowUnk with | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; subst h; exact sEnvMatches_map ev _ | true => simpa using h
  have pushEnv : ∀ {se ce} (sv : SVal), (if allowUnk then SEnvMatches ev se ce else ce = se.map ev) →
      (if allowUnk then SEnvMatches ev (sv :: se) (ev sv :: ce) else ev sv :: ce = (sv :: se).map ev) := fun sv h => by
    cases allowUnk <;> [simp_all; exact sEnvMatches_cons ev h sv]
  induction ops generalizing senv cenv slots written stack with
  | nil => cases hStep; exact hCont stack cenv hSlots (sPreservedOutside8_refl _ _) (fun _ => rfl) hM
  | cons op rest ih =>
    simp only [stepSOpsWith] at hStep
    cases hOp : stepSOpWith allowUnk op senv slots written with | none => simp [hOp] at hStep | some st1 =>
    rw [hOp] at hStep; rcases st1 with ⟨senv1, slots1, written1⟩
    have hWSub : ∀ x ∈ written1, x ∈ written' := stepSOpsWith_written_sub hStep
    have hMRel := toRel hM
    unfold stepSOpWith at hOp; split at hOp
    · rename_i p avs; simp only [Option.map_eq_some_iff] at hOp; rcases hOp with ⟨sv, hP, hEq⟩; cases hEq
      simp only [List.map_cons, ProofLib.Core.V5.evalPromotedOps]
      rcases stepSPure_sound (symAddr := symAddr) (ab := ab) (tls := tls) hP hMRel with ⟨hA, rfl⟩ | hEv
      · exact ih hStep (by simp [hA]; exact sEnvMatches_cons_unk ev hMRel _) hSlots hCont
      · rw [hEv]; exact ih hStep (pushEnv sv hM) hSlots hCont
    · rename_i id avs; simp only [Option.map_eq_some_iff] at hOp; rcases hOp with ⟨sv, hR, hEq⟩; cases hEq
      exact buf_step_sRaw hR hMRel (ih hStep (pushEnv sv hM) hSlots hCont)
    · rename_i av; simp only [List.map_cons, ProofLib.Core.V5.evalPromotedOps]; split at hOp; swap; · cases hOp
      rename_i off ha; split_ifs at hOp; simp only [Option.map_eq_some_iff] at hOp; rcases hOp with ⟨w, hLk, hEq⟩; cases hEq
      have ⟨_, hBnd, hSlice⟩ := hSlots.2 off w hLk
      have hRead : (ProofLib.Core.V5.BufCell.init (ab 0) .full stack).read (ab 0 + BitVec.ofNat 64 off) .w64 = some (ev (.w64 w)) := by
        rw [ProofLib.Core.V5.BufCell.read_init_at (ab 0) .full stack off .w64 (by rw [hSlots.1]; decide) (by rw [hSlots.1]; simp [MemW.bytes]; omega), hSlice]
        exact congrArg some (ProofLib.V4.Val.decodeLE_encodeLE .w64 rfl)
      exact ProofLib.Core.V5.BufFuncMReaches.load_at (idx := 0) rfl
        (by rw [hMRel.2 av (by rw [ha]; simp), ha]; exact hRead) (ih hStep (pushEnv (.w64 w) hM) hSlots hCont)
    · rename_i av; simp only [List.map_cons, ProofLib.Core.V5.evalPromotedOps]; split at hOp; swap; · cases hOp
      rename_i off ha; split_ifs at hOp; split at hOp <;> cases hOp; rename_i lo hi hLo hHi
      have ⟨_, _, hSLo⟩ := hSlots.2 off lo hLo; have ⟨_, hBndHi, hSHi⟩ := hSlots.2 (off + 8) hi hHi
      have hRead : (ProofLib.Core.V5.BufCell.init (ab 0) .full stack).read (ab 0 + BitVec.ofNat 64 off) .w128 = some (ev (.v128 lo hi)) := by
        rw [ProofLib.Core.V5.BufCell.read_init_at (ab 0) .full stack off .w128 (by rw [hSlots.1]; decide) (by rw [hSlots.1]; simp [MemW.bytes]; omega),
          show MemW.w128.bytes = 8 + 8 from rfl, List.take_add, List.drop_drop, hSLo, hSHi, ← encodeLE_w128_pack2x64]
        exact congrArg some (ProofLib.V4.Val.decodeLE_encodeLE .w128 rfl)
      exact ProofLib.Core.V5.BufFuncMReaches.load_at (idx := 0) rfl
        (by rw [hMRel.2 av (by rw [ha]; simp), ha]; exact hRead) (ih hStep (pushEnv (.v128 lo hi) hM) hSlots hCont)
    · rename_i av vv; simp only [List.map_cons, ProofLib.Core.V5.evalPromotedOps]; split at hOp; swap; · cases hOp
      rename_i off w ha hv; split_ifs at hOp with hCond; cases hOp
      have hMod : off % 8 = 0 := by simp [Bool.and_eq_true] at hCond; omega
      have hBnd : off + 8 ≤ 29968 := by simp [Bool.and_eq_true] at hCond; omega
      let wV := w.eval (ab 0) rcAddr col rho states extraW
      let stack1 := ProofLib.Core.V5.updateBytes stack off (Val.encodeLE .w64 (.int .w64 wV))
      have hPres1 := sPreservedOutside8_update hSlots.1 (rfl : (Val.encodeLE .w64 (.int .w64 wV)).length = 8) hBnd (sAddW8_self written off)
      exact ProofLib.Core.V5.BufFuncMReaches.store_at (idx := 0) (cs' := [.init (ab 0) .full stack1]) rfl
        (by rw [hMRel.2 av (by rw [ha]; simp), hMRel.2 vv (by rw [hv]; simp), ha, hv]
            exact ProofLib.Core.V5.BufCell.write_init_at (ab 0) stack off .w64 (.int .w64 wV) (by rw [hSlots.1]; decide) (by rw [hSlots.1]; simp [MemW.bytes]; omega))
        (ih hStep hM (sSlotsMatch8_update (w := w) hSlots hMod hBnd) fun stack' cenv' hSl' hPr' _ hM' =>
          hCont stack' cenv' hSl' (sPreservedOutside8_trans hWSub hPres1 hPr')
            (fun hNil => by have hMem := hWSub off (sAddW8_self written off); rw [hNil] at hMem; cases hMem) hM')
    · rename_i av vv; simp only [List.map_cons, ProofLib.Core.V5.evalPromotedOps]; split at hOp; swap; · cases hOp
      rename_i off lo hi ha hv; split_ifs at hOp with hCond; cases hOp
      have hMod : off % 8 = 0 := by simp [Bool.and_eq_true] at hCond; omega
      have hBnd : off + 16 ≤ 29968 := by simp [Bool.and_eq_true] at hCond; omega
      let loV := lo.eval (ab 0) rcAddr col rho states extraW; let hiV := hi.eval (ab 0) rcAddr col rho states extraW
      let stack1 := ProofLib.Core.V5.updateBytes stack off (Val.encodeLE .w128 (.v128 (pack2x64 loV hiV)))
      have hStack1Eq := updateBytes_append_w128 stack off loV hiV hSlots.1 hBnd
      have hSlotsMid := sSlotsMatch8_update (w := lo) hSlots hMod (by omega)
      have hPres1 := sPreservedOutside8_trans (fun _ hx => hx)
        (sPreservedOutside8_update hSlots.1 (rfl : (Val.encodeLE .w64 (.int .w64 loV)).length = 8) (by omega) (sAddW8_mem (off := off + 8) (sAddW8_self written off)))
        (hStack1Eq ▸ sPreservedOutside8_update hSlotsMid.1 (rfl : (Val.encodeLE .w64 (.int .w64 hiV)).length = 8) hBnd (sAddW8_self _ (off + 8)))
      exact ProofLib.Core.V5.BufFuncMReaches.store_at (idx := 0) (cs' := [.init (ab 0) .full stack1]) rfl
        (by rw [hMRel.2 av (by rw [ha]; simp), hMRel.2 vv (by rw [hv]; simp), ha, hv]
            exact ProofLib.Core.V5.BufCell.write_init_at (ab 0) stack off .w128 (.v128 (pack2x64 loV hiV)) (by rw [hSlots.1]; decide) (by rw [hSlots.1]; simp [MemW.bytes]; omega))
        (ih hStep hM (show SSlotsMatch8 (ab 0) rcAddr col rho states extraW (sPut8 (sPut8 slots off lo) (off + 8) hi) stack1 by rw [show stack1 = _ from hStack1Eq]; exact sSlotsMatch8_update (w := hi) hSlotsMid (by omega) hBnd) fun stack' cenv' hSl' hPr' _ hM' =>
          hCont stack' cenv' hSl' (sPreservedOutside8_trans hWSub hPres1 hPr')
            (fun hNil => by have hMem := hWSub (off + 8) (sAddW8_self _ (off + 8)); rw [hNil] at hMem; cases hMem) hM')
    · cases hOp

private theorem sEnvGet_eval {ab0 rcAddr col : BitVec 64} {rho : List (BitVec 8)}
    {states : Nat → CryptoGames.SHA3.KeccakState} {extraW : Nat → BitVec 64} {extraV : Nat → Val}
    (senv : List SVal) (v : ProofLib.V4.VarId) :
    (Option.map (SVal.eval ab0 rcAddr col rho states extraW extraV) senv[v]?).getD (Val.int .w64 0#64) =
      (sEnvGet senv v).eval ab0 rcAddr col rho states extraW extraV := by
  simp only [sEnvGet]; cases senv[v]? <;> rfl

private theorem bufFuncMReaches_of_stepSOps
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcAddr col : BitVec 64}
    {rho : List (BitVec 8)} {states : Nat → CryptoGames.SHA3.KeccakState}
    {extraW : Nat → BitVec 64} {extraV : Nat → Val} {restCells : BufMem}
    {ops : List Op} {senv senv' : List SVal}
    {slots slots' : List (Nat × SWord)} {written written' : List Nat}
    {stack : List (BitVec 8)} {α : Type} {k : List Val → RegEnv → ProofLib.Core.V5.FuncM α}
    {Q : α → BufMem → Prop}
    (hStep : stepSOps ops senv slots written = some (senv', slots', written'))
    (hSlots : SSlotsMatch8 (ab 0) rcAddr col rho states extraW slots stack)
    (hCont : ∀ stack',
      SSlotsMatch8 (ab 0) rcAddr col rho states extraW slots' stack' →
      SPreservedOutside8 written' stack stack' →
      BufFuncMReaches (.init (ab 0) .full stack' :: restCells)
        (k (senv'.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV)) []) Q arm64BufRawSem) :
    BufFuncMReaches (.init (ab 0) .full stack :: restCells)
      (ProofLib.Core.V5.evalPromotedOps symAddr ab tls (ops.map .orig)
        (senv.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV)) [] k) Q arm64BufRawSem :=
  bufFuncMReaches_of_stepSOps_rel (allowUnk := false) hStep rfl hSlots
    fun stack' _ hSl' hPr' _ hEq => by subst hEq; exact hCont stack' hSl' hPr'

private def runShuffleBlocks (fn : V4Fn) : List BlockId → BlockId → List SVal →
    List (Nat × SWord) → List Nat →
    Option (BlockId × List SVal × List (Nat × SWord) × List Nat)
  | [], b, args, slots, w => some (b, args, slots, w)
  | b0 :: bs, b, args, slots, w =>
    if b0 != b then none
    else match fn.blocks[b0]? with
    | none => none
    | some blk =>
      match blk.term, stepSOps blk.ops args.reverse slots w with
      | .br nb idxs, some (e', s', w') =>
        runShuffleBlocks fn bs nb (idxs.map (sEnvGet e')) s' w'
      | _, _ => none

private theorem runShuffleBlocks_written_sub {fn : V4Fn} :
    ∀ {bs : List BlockId} {b bEnd : BlockId} {args outArgs : List SVal} {sl outSl : List (Nat × SWord)} {w0 wEnd : List Nat},
      runShuffleBlocks fn bs b args sl w0 = some (bEnd, outArgs, outSl, wEnd) → ∀ x ∈ w0, x ∈ wEnd
  | [], _, _, _, _, _, _, _, _, hEq, x, hx => by simp only [runShuffleBlocks, Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨_, _, _, rfl⟩; exact hx
  | r0 :: rs, b, bEnd, args, outArgs, sl, outSl, w0, wEnd, hEq, x, hx => by
    simp only [runShuffleBlocks] at hEq; split_ifs at hEq
    cases hB : fn.blocks[r0]? with | none => simp [hB] at hEq | some rb =>
    simp only [hB] at hEq; cases hT : rb.term <;> simp [hT] at hEq
    cases hO : stepSOps rb.ops args.reverse sl w0 with | none => simp [hO] at hEq | some st2 =>
    simp only [hO] at hEq; exact runShuffleBlocks_written_sub hEq x (stepSOpsWith_written_sub hO x hx)

private theorem bufReaches_shuffleChain
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcAddr col : BitVec 64}
    {rho : List (BitVec 8)} {states : Nat → CryptoGames.SHA3.KeccakState}
    {extraW : Nat → BitVec 64} {extraV : Nat → Val} {restCells : BufMem}
    {Stop : StepOutcome → BufMem → Prop} :
    ∀ {blocks : List BlockId} {bStart bEnd : BlockId} {inArgs outArgs : List SVal}
      {inSlots outSlots : List (Nat × SWord)} {w0 written : List Nat} {stack : List (BitVec 8)},
      runShuffleBlocks mlkemV5GenKp_l1 blocks bStart inArgs inSlots w0 = some (bEnd, outArgs, outSlots, written) →
      SSlotsMatch8 (ab 0) rcAddr col rho states extraW inSlots stack →
      (∀ stack', SSlotsMatch8 (ab 0) rcAddr col rho states extraW outSlots stack' →
        SPreservedOutside8 written stack stack' →
        BufReaches (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968)) symAddr ab tls Stop bEnd
          (outArgs.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV))
          [] (.init (ab 0) .full stack' :: restCells) arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968)) symAddr ab tls Stop bStart
        (inArgs.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV))
        [] (.init (ab 0) .full stack :: restCells) arm64BufRawSem
  | [], _, _, _, _, _, _, _, _, _, hR, hSl, hC => by
    simp only [runShuffleBlocks, Option.some.injEq, Prod.mk.injEq] at hR
    rcases hR with ⟨rfl, rfl, rfl, rfl⟩; exact hC _ hSl (sPreservedOutside8_refl _ _)
  | b0 :: rest, b, bEnd, args, outArgs, slots, outSlots, w0, written, st, hR, hSl, hC => by
    simp only [runShuffleBlocks] at hR; split_ifs at hR with hNe
    have hEqB : b0 = b := by simpa using hNe
    subst hEqB
    cases hBlk : mlkemV5GenKp_l1.blocks[b0]? with | none => simp [hBlk] at hR | some blk =>
    simp only [hBlk] at hR; cases hTerm : blk.term <;> simp [hTerm] at hR
    rename_i nb idxs
    cases hOps : stepSOps blk.ops args.reverse slots w0 with | none => simp [hOps] at hR | some res1 =>
    simp only [hOps] at hR; rcases res1 with ⟨e1, s1, w1⟩
    refine ProofLib.Core.V5.BufReaches.step_blk_eq hBlk
      (ProofLib.Core.V5.promoteBlock_ops_empty (keptAllocaPlan 29968) b0 blk rfl rfl) ?_
    rw [← List.map_reverse]
    refine bufFuncMReaches_of_stepSOps hOps hSl fun st1 hSl1 hPr1 => ?_
    simp only [hTerm, ProofLib.Core.V5.evalPromotedTerm]
    apply ProofLib.Core.V5.BufFuncMReaches.ret
    have hArgsEq : ProofLib.V4.envGetList (e1.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV)) idxs =
        (idxs.map (sEnvGet e1)).map (SVal.eval (ab 0) rcAddr col rho states extraW extraV) := by
      rw [ProofLib.V4.envGetList, List.map_map]
      exact List.map_congr_left fun v _ => by
        simpa [ProofLib.V4.envGet, List.getD_eq_getElem?_getD] using
          sEnvGet_eval (ab0 := ab 0) (rcAddr := rcAddr) (col := col) (rho := rho) (states := states) (extraW := extraW) (extraV := extraV) e1 v
    dsimp only; rw [hArgsEq]
    exact bufReaches_shuffleChain hR hSl1 fun st' hSl' hPr' =>
      hC st' hSl' (sPreservedOutside8_trans (runShuffleBlocks_written_sub hR) hPr1 hPr')

/-! ### 4b-ii. Initial 3×504-Byte Squeeze (`B4 → B41`) & Extra 3×168-Byte Squeeze (`B84 → B98`) -/

private theorem cst16Word_2 : cst16Word 2 = 0x00000000001f0200#64 := by decide
private theorem cst16Word_3 : cst16Word 3 = 0x0000000000000000#64 := by decide
private theorem cst16Word_4 : cst16Word 4 = 0x00000000001f0100#64 := by decide
private theorem cst16Word_6 : cst16Word 6 = 0xffffffffff0000ff#64 := by decide
private theorem cst16Word_7 : cst16Word 7 = 0xffffffffffffffff#64 := by decide

private theorem decodeU64_eq_word64OfBytesLE {bs : List (BitVec 8)} {off : Nat}
    (h : off + 8 ≤ bs.length) :
    decodeU64 bs off = AsmCore.word64OfBytesLE bs off := by
  have h1 : AsmCore.leBytes64 (decodeU64 bs off) = (bs.drop off).take 8 := by
    rw [← ProofLib.V4.Tactics.val_encodeLE_w64, encodeLE_w64_decodeU64 h]
  have h2 : AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs off) = (bs.drop off).take 8 :=
    AtomSep.Pure.leBytes64_word64OfBytesLE h
  have hEq : AsmCore.leBytes64 (decodeU64 bs off) = AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs off) :=
    h1.trans h2.symm
  have h3 := congrArg (fun xs => AsmCore.word64OfBytesLE xs 0) hEq
  simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using h3

private def initLane (r j : Nat) : SWord :=
  if j < 4 then .rhoW j
  else if j = 4 then .bsl (.cst16 6) (.insB0 (.c64 0#64) .colVal) (match r with | 0 => .c64 0x001f001f001f001f#64 | 1 => .cst16 4 | _ => .cst16 2)
  else if r = 2 && j = 5 then .bsl (.cst16 7) (.c64 0#64) (.cst16 3)
  else if j = 20 then .fneg64 (.c64 0#64)
  else .c64 0#64

private theorem bsl_col_lane4 (col : BitVec 64) (c : BitVec 64) (r : BitVec 8)
    (hMaskHi : (~~~0xffffffffff0000ff#64 &&& c) = (r.zeroExtend 64 <<< 8) ||| 0x00000000001f0000#64) :
    (0xffffffffff0000ff#64 &&& ((0#64 &&& 0xffffffffffffff00#64) ||| (col &&& 0xff#64))) |||
      (~~~0xffffffffff0000ff#64 &&& c) =
      (col.truncate 8).zeroExtend 64 ||| (r.zeroExtend 64 <<< 8) ||| 0x00000000001f0000#64 := by
  rw [hMaskHi, BitVec.or_assoc]; congr 1
  have hL : ∀ j : Fin 64, (0xffffffffff0000ff#64 : BitVec 64).getLsbD j.val = decide (j.val < 8 ∨ 24 ≤ j.val) := by decide
  have hFF : ∀ j : Fin 64, (0xff#64 : BitVec 64).getLsbD j.val = decide (j.val < 8) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.false_and, Bool.false_or,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, hL ⟨i, hi⟩, hFF ⟨i, hi⟩]
  by_cases h8 : i < 8 <;> simp [h8]

private theorem initLane_eval (ab0 rcAddr col : BitVec 64) {rho : List (BitVec 8)}
    (hrho : rho.length = 32) (states : Nat → CryptoGames.SHA3.KeccakState)
    (extraW : Nat → BitVec 64) {r j : Nat} (hr : r < 3) (hj : j < 25) :
    (initLane r j).eval ab0 rcAddr col rho states extraW =
      (SampleNttLoopDefs.shake128InitState rho (col.truncate 8) (BitVec.ofNat 8 r)).getD j 0#64 := by
  rw [SampleNttLoopDefs.shake128InitState_getD rho (col.truncate 8) (BitVec.ofNat 8 r) hj]
  unfold initLane; by_cases h4 : j < 4
  · simp only [h4, ↓reduceIte, SWord.eval]; exact decodeU64_eq_word64OfBytesLE (by omega)
  · by_cases he4 : j = 4
    · subst he4; interval_cases r
      · simpa [SWord.eval, cst16Word_6] using bsl_col_lane4 col 0x001f001f001f001f#64 0#8 (by decide)
      · simpa [SWord.eval, cst16Word_6, cst16Word_4] using bsl_col_lane4 col 0x00000000001f0100#64 1#8 (by decide)
      · simpa [SWord.eval, cst16Word_6, cst16Word_2] using bsl_col_lane4 col 0x00000000001f0200#64 2#8 (by decide)
    · by_cases hr5 : r = 2 ∧ j = 5
      · rcases hr5 with ⟨rfl, rfl⟩; simp [SWord.eval, cst16Word_7, cst16Word_3]
      · by_cases he20 : j = 20
        · subst he20; simp [h4, he4, SWord.eval]
        · simp [h4, he4, hr5, he20, SWord.eval]

private def phase1AInitSlots : List (Nat × SWord) :=
  [(56, .ptr 3792), (64, .ptr 17440), (72, .ptr 28152),
   (136, .ptr 27899), (144, .ptr 10043), (152, .ptr 11336), (160, .ptr 10296),
   (80, .cst16 0), (88, .cst16 1),
   (96, .cst16 2), (104, .cst16 3),
   (112, .cst16 4), (120, .cst16 5),
   (384, .cst16 6), (392, .cst16 7),
   (400, .rhoW 3), (408, .rhoW 3),
   (416, .rhoW 2), (424, .rhoW 2),
   (432, .rhoW 1), (440, .rhoW 1),
   (448, .rhoW 0), (456, .rhoW 0)]

private theorem slice16_lo_hi {stack : List (BitVec 8)} {off : Nat} {lo hi : BitVec 64}
    (h16 : (stack.drop off).take 16 = Val.encodeLE .w128 (.v128 (pack2x64 lo hi))) :
    (stack.drop off).take 8 = Val.encodeLE .w64 (.int .w64 lo) ∧ (stack.drop (off + 8)).take 8 = Val.encodeLE .w64 (.int .w64 hi) := by
  rw [encodeLE_w128_pack2x64] at h16
  have hLenLo : (Val.encodeLE .w64 (.int .w64 lo)).length = 8 := rfl
  exact ⟨by simpa [List.take_take, List.take_append_of_le_length (by rw [hLenLo]), List.take_of_length_le (by rw [hLenLo])] using congrArg (List.take 8) h16,
         by simpa [List.drop_take, List.drop_drop, List.drop_append_of_le_length (by rw [hLenLo]), List.drop_of_length_le (by rw [hLenLo])] using congrArg (List.drop 8) h16⟩

private theorem lane64_decodeU128_eq_decodeU64 {bs : List (BitVec 8)} {off : Nat}
    (h : off + 16 ≤ bs.length) :
    HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (decodeU128 bs off) 0 = decodeU64 bs off ∧
    HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (decodeU128 bs off) 1 = decodeU64 bs (off + 8) := by
  have h16 : (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 (decodeU128 bs off)) :=
    (encodeLE_w128_decodeU128 h).symm
  have hPack : decodeU128 bs off =
      pack2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (decodeU128 bs off) 0)
               (HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (decodeU128 bs off) 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [pack2x64, HookDischarge.CryptoMlKem.Poly.Lane16.lane64, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb']
    by_cases h64 : i < 64
    · simp [h64]
    · simp [h64, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
  rw [hPack] at h16
  have ⟨hLo, hHi⟩ := slice16_lo_hi h16
  have hEq0 : Val.encodeLE .w64 (.int .w64 (decodeU64 bs off)) =
      Val.encodeLE .w64 (.int .w64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (decodeU128 bs off) 0)) :=
    (encodeLE_w64_decodeU64 (by omega)).trans hLo
  have hEq1 : Val.encodeLE .w64 (.int .w64 (decodeU64 bs (off + 8))) =
      Val.encodeLE .w64 (.int .w64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (decodeU128 bs off) 1)) :=
    (encodeLE_w64_decodeU64 (by omega)).trans hHi
  rw [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w64] at hEq0 hEq1
  constructor
  · have := congrArg (fun xs => AsmCore.word64OfBytesLE xs 0) hEq0.symm
    simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using this
  · have := congrArg (fun xs => AsmCore.word64OfBytesLE xs 0) hEq1.symm
    simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using this

private theorem sSlotsMatch8_phase1AInit {ab0 rcAddr col : BitVec 64} {rho stack : List (BitVec 8)}
    {states : Nat → CryptoGames.SHA3.KeccakState} {extraW : Nat → BitVec 64}
    (hP : Phase1AStack ab0 rho stack) :
    SSlotsMatch8 ab0 rcAddr col rho states extraW phase1AInitSlots stack := by
  have h80 := slice16_lo_hi (by rw [pack2x64_of_v128]; exact hP.slot80)
  have h96 := slice16_lo_hi (by rw [pack2x64_of_v128]; exact hP.slot96)
  have h112 := slice16_lo_hi (by rw [pack2x64_of_v128]; exact hP.slot112)
  have h384 := slice16_lo_hi (by rw [pack2x64_of_v128]; exact hP.slot384)
  have hRhoLen := hP.rhoLen
  have hRho0 := lane64_decodeU128_eq_decodeU64 (bs := rho) (off := 0) (by omega)
  have hRho16 := lane64_decodeU128_eq_decodeU64 (bs := rho) (off := 16) (by omega)
  have h400 := slice16_lo_hi (by simpa [Ntt768SimdBase.dup2x64, HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64, pack2x64, hRho16.2] using hP.slot400)
  have h416 := slice16_lo_hi (by simpa [Ntt768SimdBase.dup2x64, HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64, pack2x64, hRho16.1] using hP.slot416)
  have h432 := slice16_lo_hi (by simpa [Ntt768SimdBase.dup2x64, HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64, pack2x64, hRho0.2] using hP.slot432)
  have h448 := slice16_lo_hi (by simpa [Ntt768SimdBase.dup2x64, HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64, pack2x64, hRho0.1] using hP.slot448)
  refine ⟨hP.len, fun off w hLk => ?_⟩
  have hm := MlKemV5SymEngine.lookupNat_mem hLk
  simp only [phase1AInitSlots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals refine ⟨by decide, by decide, ?_⟩
  · exact hP.slot56
  · exact hP.slot64
  · exact hP.slot72
  · exact hP.slot136
  · exact hP.slot144
  · exact hP.slot152
  · exact hP.slot160
  · exact h80.1
  · exact h80.2
  · exact h96.1
  · exact h96.2
  · exact h112.1
  · exact h112.2
  · exact h384.1
  · exact h384.2
  · exact h400.1
  · exact h400.2
  · exact h416.1
  · exact h416.2
  · exact h432.1
  · exact h432.2
  · exact h448.1
  · exact h448.2

private def disjointPhase1A8 (w : Nat) : Bool :=
  (168 ≤ w && w + 8 ≤ 384) || 464 ≤ w

private theorem phase1AStack_of_slices {ab0 : BitVec 64} {rho st st' : List (BitVec 8)}
    (hP : Phase1AStack ab0 rho st) (hLen' : st'.length = 29968)
    (hLo : ∀ off len, off + len ≤ 168 → (st'.drop off).take len = (st.drop off).take len)
    (hHi : ∀ off len, 384 ≤ off → off + len ≤ 464 → (st'.drop off).take len = (st.drop off).take len) :
    Phase1AStack ab0 rho st' :=
  { len := hLen', rhoLen := hP.rhoLen
    slot56  := (hLo 56 8 (by decide)).trans hP.slot56
    slot64  := (hLo 64 8 (by decide)).trans hP.slot64
    slot72  := (hLo 72 8 (by decide)).trans hP.slot72
    slot136 := (hLo 136 8 (by decide)).trans hP.slot136
    slot144 := (hLo 144 8 (by decide)).trans hP.slot144
    slot152 := (hLo 152 8 (by decide)).trans hP.slot152
    slot160 := (hLo 160 8 (by decide)).trans hP.slot160
    slot80  := (hLo 80 16 (by decide)).trans hP.slot80
    slot96  := (hLo 96 16 (by decide)).trans hP.slot96
    slot112 := (hLo 112 16 (by decide)).trans hP.slot112
    slot384 := (hHi 384 16 (by decide) (by decide)).trans hP.slot384
    slot400 := (hHi 400 16 (by decide) (by decide)).trans hP.slot400
    slot416 := (hHi 416 16 (by decide) (by decide)).trans hP.slot416
    slot432 := (hHi 432 16 (by decide) (by decide)).trans hP.slot432
    slot448 := (hHi 448 16 (by decide) (by decide)).trans hP.slot448 }

private theorem phase1AStack_of_sPreservedOutside8 {ab0 : BitVec 64} {rho st st' : List (BitVec 8)}
    {written : List Nat} (hP : Phase1AStack ab0 rho st) (hLen' : st'.length = 29968)
    (hPr : SPreservedOutside8 written st st') (hDisj : written.all disjointPhase1A8 = true) :
    Phase1AStack ab0 rho st' := by
  have hAll : ∀ w ∈ written, (168 ≤ w ∧ w + 8 ≤ 384) ∨ 464 ≤ w := fun w hw => by
    simpa [disjointPhase1A8] using List.all_eq_true.mp hDisj w hw
  exact phase1AStack_of_slices hP hLen'
    (fun off len hle => hPr off len (by omega) fun w hw => by rcases hAll w hw with ⟨_, _⟩ | _ <;> exact Or.inr (by omega))
    (fun off len hge hle => hPr off len (by omega) fun w hw => by rcases hAll w hw with ⟨_, _⟩ | _ <;> [exact Or.inl (by omega); exact Or.inr (by omega)])

private theorem phase1AStack_of_kPreservedOutside {ab0 : BitVec 64} {rho st st' : List (BitVec 8)}
    {written : List Nat} (hP : Phase1AStack ab0 rho st) (hLen' : st'.length = 29968)
    (hPr : KPreservedOutside written st st') (hDisj : written.all (fun w => 464 ≤ w) = true) :
    Phase1AStack ab0 rho st' := by
  have hAll : ∀ w ∈ written, 464 ≤ w := fun w hw => by simpa using List.all_eq_true.mp hDisj w hw
  have hSl : ∀ off len, off + len ≤ 464 → (st'.drop off).take len = (st.drop off).take len :=
    fun off len hle => hPr off len (by omega) fun w hw => Or.inl (by have := hAll w hw; omega)
  exact phase1AStack_of_slices hP hLen' (fun o l h => hSl o l (by omega)) (fun o l _ h => hSl o l h)

/-- Bridge one `KeccakLoopSpec` step inside the 8-byte `ShuffleEngine` symbolic state. -/
private def checkKeccakInArg (inLane0 inLane1 : Nat → SWord) (i : Nat)
    (ks : KeccakNeonPermute.KParamDesc) (sv : SVal) : Bool :=
  match ks with
  | .rcOff => sv == .w64 (.c64 0#64)
  | .rcBase => sv == .w64 .rcBase
  | .lane j => j < 25 && sv == .v128 (inLane0 j) (inLane1 j)
  | .pass k => k == i
  | .abOff _ => false

private def checkKeccakInArgs (inLane0 inLane1 : Nat → SWord) :
    Nat → List KeccakNeonPermute.KParamDesc → List SVal → Bool
  | _, [], [] => true
  | i, ks :: krs, sv :: svs =>
    checkKeccakInArg inLane0 inLane1 i ks sv && checkKeccakInArgs inLane0 inLane1 (i + 1) krs svs
  | _, _, _ => false

private def mapKeccakExitArg (inArgs : List SVal) (st0' st1' : Nat) :
    KeccakNeonPermute.KExitDesc → Option SVal
  | .pass k => inArgs[k]?
  | .rcBase => some (.w64 .rcBase)
  | .lane j => if j < 25 then some (.v128 (.lane st0' j) (.lane st1' j)) else none
  | .abOff _ => none

private def applyKeccakStep (sp : KeccakLoopSpec) (inLane0 inLane1 : Nat → SWord)
    (st0' st1' : Nat) (inArgs : List SVal) (slots : List (Nat × SWord)) :
    Option (List SVal × List (Nat × SWord)) :=
  if !checkKeccakInArgs inLane0 inLane1 0 sp.inArgs inArgs then none
  else if !sp.inSlots.all (fun p =>
      p.1 % 16 == 0 && p.1 + 16 ≤ 29968 && p.2 < 25 &&
      MlKemV5BufSim.lookupNat slots p.1 == some (inLane0 p.2) &&
      MlKemV5BufSim.lookupNat slots (p.1 + 8) == some (inLane1 p.2)) then none
  else if !sp.outSlots.all (fun p => p.1 % 16 == 0 && p.1 + 16 ≤ 29968 && p.2 < 25) then none
  else
    match sp.exitArgs.mapM (mapKeccakExitArg inArgs st0' st1') with
    | none => none
    | some outArgs =>
      let kept := slots.filter fun p => !sp.written.any fun w => w ≤ p.1 && p.1 < w + 16
      let outSlots := sp.outSlots.foldl
        (fun acc p => sPut8 (sPut8 acc p.1 (.lane st0' p.2)) (p.1 + 8) (.lane st1' p.2)) kept
      some (outArgs, outSlots)

private theorem checkKeccakInArgs_eval
    {ab0 rcAddr col : BitVec 64} {rho : List (BitVec 8)}
    {states : Nat → CryptoGames.SHA3.KeccakState} {extraW : Nat → BitVec 64} {extraV : Nat → Val}
    {s0 s1 : CryptoGames.SHA3.KeccakState} {inLane0 inLane1 : Nat → SWord} {inArgs : List SVal}
    (hIn0 : ∀ j < 25, (inLane0 j).eval ab0 rcAddr col rho states extraW = s0.getD j 0#64)
    (hIn1 : ∀ j < 25, (inLane1 j).eval ab0 rcAddr col rho states extraW = s1.getD j 0#64) :
    ∀ (base : Nat) (kss : List KeccakNeonPermute.KParamDesc) (svs : List SVal),
      (∀ t, t < svs.length → inArgs[base + t]? = svs[t]?) → checkKeccakInArgs inLane0 inLane1 base kss svs = true →
      svs.map (SVal.eval ab0 rcAddr col rho states extraW extraV) =
        KeccakNeonPermute.evalLoopParams ab0 s0 s1 rcAddr 0#64 (inArgs.map (SVal.eval ab0 rcAddr col rho states extraW extraV)) kss
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => by simp [checkKeccakInArgs] at h
  | base, ks :: krs, sv :: svr, hIdx, hChk => by
    simp only [checkKeccakInArgs, Bool.and_eq_true] at hChk; simp only [List.map_cons]
    have hTl := checkKeccakInArgs_eval (extraV := extraV) hIn0 hIn1 (base + 1) krs svr
      (fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1 t] using hIdx (t + 1) (by simp; omega)) hChk.2
    cases ks with
    | rcOff | rcBase => simp only [checkKeccakInArg, beq_iff_eq] at hChk; rw [hChk.1]; exact congrArg (_ :: ·) hTl
    | pass k =>
      simp only [checkKeccakInArg, beq_iff_eq] at hChk; rcases hChk with ⟨rfl, _⟩
      have h0 := hIdx 0 (by simp); simp only [Nat.add_zero, List.getElem?_cons_zero] at h0
      exact congrArg₂ (· :: ·) (by simp [List.getD_eq_getElem?_getD, h0]) hTl
    | lane j =>
      simp only [checkKeccakInArg, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hChk; rcases hChk.1 with ⟨hj, rfl⟩
      exact congrArg₂ (· :: ·) (by simp only [SVal.eval, hIn0 j hj, hIn1 j hj, pack2x64_eq_dualLane]) hTl
    | abOff _ => simp [checkKeccakInArg] at hChk

private theorem mapKeccakExitArgs_eval
    {ab0 rcAddr col : BitVec 64} {rho : List (BitVec 8)}
    {states : Nat → CryptoGames.SHA3.KeccakState} {extraW : Nat → BitVec 64} {extraV : Nat → Val}
    {s0' s1' : CryptoGames.SHA3.KeccakState} {inArgs : List SVal} {st0' st1' : Nat}
    (hOut0 : states st0' = s0') (hOut1 : states st1' = s1') :
    ∀ (kss : List KeccakNeonPermute.KExitDesc) (outA : List SVal),
      kss.mapM (mapKeccakExitArg inArgs st0' st1') = some outA →
      outA.map (SVal.eval ab0 rcAddr col rho states extraW extraV) =
        KeccakNeonPermute.evalLoopExitArgs ab0 s0' s1' rcAddr (inArgs.map (SVal.eval ab0 rcAddr col rho states extraW extraV)) kss
  | [], outA, hM => by simp at hM; subst hM; rfl
  | ks :: krs, outA, hM => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hM
    rcases hM with ⟨v, hv, rest, hRest, rfl⟩; simp only [List.map_cons]
    have hTl := mapKeccakExitArgs_eval (ab0 := ab0) (rcAddr := rcAddr) (col := col) (rho := rho) (extraW := extraW) (extraV := extraV) hOut0 hOut1 krs rest hRest
    cases ks with
    | pass k => simp only [mapKeccakExitArg] at hv; exact congrArg₂ (· :: ·) (by simp [List.getD_eq_getElem?_getD, hv]) hTl
    | rcBase => simp only [mapKeccakExitArg, Option.some.injEq] at hv; subst hv; exact congrArg (_ :: ·) hTl
    | lane j =>
      simp only [mapKeccakExitArg] at hv; split_ifs at hv; cases hv
      exact congrArg₂ (· :: ·) (by simp only [SVal.eval, SWord.eval, hOut0, hOut1, pack2x64_eq_dualLane]) hTl
    | abOff _ => simp [mapKeccakExitArg] at hv

private theorem sSlotsMatch8_sPut8 {ab0 rcAddr col : BitVec 64} {rho stack : List (BitVec 8)}
    {states : Nat → CryptoGames.SHA3.KeccakState} {extraW : Nat → BitVec 64}
    {slots : List (Nat × SWord)} {off : Nat} {w : SWord}
    (hSl : SSlotsMatch8 ab0 rcAddr col rho states extraW slots stack)
    (hMod : off % 8 = 0) (hBnd : off + 8 ≤ 29968)
    (hSlice : (stack.drop off).take 8 = Val.encodeLE .w64 (.int .w64 (w.eval ab0 rcAddr col rho states extraW))) :
    SSlotsMatch8 ab0 rcAddr col rho states extraW (sPut8 slots off w) stack := by
  refine ⟨hSl.1, fun o v hLk => ?_⟩
  simp only [sPut8, MlKemV5BufSim.lookupNat] at hLk; split_ifs at hLk with hEq
  · cases hLk; cases Nat.eq_of_beq_eq_true hEq; exact ⟨hMod, hBnd, hSlice⟩
  · rw [MlKemV5SymEngine.lookupNat_filter_key (pred := (· != off))] at hLk; split_ifs at hLk; exact hSl.2 o v hLk

private theorem sSlotsMatch8_keccakOut
    {ab0 rcAddr col : BitVec 64} {rho : List (BitVec 8)}
    {states : Nat → CryptoGames.SHA3.KeccakState} {extraW : Nat → BitVec 64}
    {s0' s1' : CryptoGames.SHA3.KeccakState} {st0' st1' : Nat}
    {written : List Nat} {slots : List (Nat × SWord)} {outSlots : List (Nat × Nat)}
    {stack stack' : List (BitVec 8)}
    (hOut0 : states st0' = s0') (hOut1 : states st1' = s1')
    (hWr16 : written.all (fun w => w % 16 == 0) = true) (hLen' : stack'.length = 29968)
    (hSl : SSlotsMatch8 ab0 rcAddr col rho states extraW slots stack) (hPres : KPreservedOutside written stack stack')
    (hOutSpec : ∀ p ∈ outSlots, p.1 % 16 = 0 ∧ p.1 + 16 ≤ 29968 ∧
      (stack'.drop p.1).take 16 = Val.encodeLE .w128 (.v128 (KeccakNeonDefs.dualLane s0' s1' p.2))) :
    SSlotsMatch8 ab0 rcAddr col rho states extraW
      (outSlots.foldl (fun acc p => sPut8 (sPut8 acc p.1 (.lane st0' p.2)) (p.1 + 8) (.lane st1' p.2))
        (slots.filter fun p => !written.any fun w => w ≤ p.1 && p.1 < w + 16))
      stack' := by
  have hKept : SSlotsMatch8 ab0 rcAddr col rho states extraW
      (slots.filter fun p => !written.any fun w => w ≤ p.1 && p.1 < w + 16) stack' := by
    refine ⟨hLen', fun off w hLk => ?_⟩
    rw [MlKemV5SymEngine.lookupNat_filter_key (pred := fun o => !written.any fun w => w ≤ o && o < w + 16)] at hLk
    split_ifs at hLk with hNotWrB
    have ⟨hMod, hBnd, hSlice⟩ := hSl.2 off w hLk
    refine ⟨hMod, hBnd, (hPres off 8 hBnd fun wr hwr => ?_).trans hSlice⟩
    have hNW : ¬(wr ≤ off ∧ off < wr + 16) := by
      rw [Bool.not_eq_true', List.any_eq_false] at hNotWrB; simpa [Bool.and_eq_true] using hNotWrB wr hwr
    have hWMod : wr % 16 = 0 := by simpa using List.all_eq_true.mp hWr16 wr hwr
    omega
  generalize hAcc : (slots.filter fun p => !written.any fun w => w ≤ p.1 && p.1 < w + 16) = acc at hKept ⊢
  clear hAcc hSl hPres
  induction outSlots generalizing acc with
  | nil => exact hKept
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have hp := hOutSpec p List.mem_cons_self
    have ⟨hLo, hHi⟩ := slice16_lo_hi (lo := s0'.getD p.2 0#64) (hi := s1'.getD p.2 0#64) hp.2.2
    exact ih (fun q hq => hOutSpec q (List.mem_cons_of_mem _ hq)) _
      (sSlotsMatch8_sPut8 (sSlotsMatch8_sPut8 hKept (by omega) (by omega) (by simpa [SWord.eval, hOut0] using hLo))
        (by omega) (by omega) (by simpa [SWord.eval, hOut1] using hHi))

private theorem bufReaches_applyKeccakStep
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls rcAddr col : BitVec 64} {rho : List (BitVec 8)}
    {states : Nat → CryptoGames.SHA3.KeccakState} {extraW : Nat → BitVec 64} {extraV : Nat → Val}
    {Stop : StepOutcome → BufMem → Prop} {sp : KeccakLoopSpec} {inLane0 inLane1 : Nat → SWord}
    {s0 s1 : CryptoGames.SHA3.KeccakState} {st0' st1' : Nat} {inArgs outArgs : List SVal}
    {slots outSlots : List (Nat × SWord)} {stack : List (BitVec 8)}
    (hChk : checkKeccakLoop mlkemV5GenKp_l1 sp = true) (hWr16 : sp.written.all (fun w => w % 16 == 0) = true)
    (hApp : applyKeccakStep sp inLane0 inLane1 st0' st1' inArgs slots = some (outArgs, outSlots))
    (hIn0 : ∀ j < 25, (inLane0 j).eval (ab 0) rcAddr col rho states extraW = s0.getD j 0#64)
    (hIn1 : ∀ j < 25, (inLane1 j).eval (ab 0) rcAddr col rho states extraW = s1.getD j 0#64)
    (hOut0 : states st0' = CryptoGames.SHA3.keccakF1600 s0) (hOut1 : states st1' = CryptoGames.SHA3.keccakF1600 s1)
    (hSl : SSlotsMatch8 (ab 0) rcAddr col rho states extraW slots stack)
    (hCont : ∀ stack', SSlotsMatch8 (ab 0) rcAddr col rho states extraW outSlots stack' → KPreservedOutside sp.written stack stack' →
      BufReaches (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968)) symAddr ab tls Stop sp.bExit
        (outArgs.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV))
        [] [.init (ab 0) .full stack', .init rcAddr .discarded keccakRcAtom.bytes] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968)) symAddr ab tls Stop sp.b0
      (inArgs.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV))
      [] [.init (ab 0) .full stack, .init rcAddr .discarded keccakRcAtom.bytes] arm64BufRawSem := by
  unfold applyKeccakStep at hApp; split_ifs at hApp with hInA hInS _
  cases hMap : sp.exitArgs.mapM (mapKeccakExitArg inArgs st0' st1') with | none => simp [hMap] at hApp | some oa =>
  simp only [hMap, Option.some.injEq, Prod.mk.injEq] at hApp; rcases hApp with ⟨rfl, rfl⟩
  rw [checkKeccakInArgs_eval (inArgs := inArgs) hIn0 hIn1 0 sp.inArgs inArgs (fun _ _ => by simp) (by simpa using hInA)]
  refine bufReaches_keccakLoop hChk rcAddr s0 s1 (inArgs.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV)) stack hSl.1
    (fun p hp => by
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hInS
      rcases hInS p hp with ⟨⟨⟨⟨hMod, hBnd⟩, hJ⟩, hLk0⟩, hLk1⟩
      exact ⟨hMod, hBnd, by rw [show (16 : Nat) = 8 + 8 from rfl, List.take_add, List.drop_drop, (hSl.2 p.1 _ hLk0).2.2, (hSl.2 (p.1 + 8) _ hLk1).2.2,
        hIn0 p.2 hJ, hIn1 p.2 hJ, ← pack2x64_eq_dualLane, encodeLE_w128_pack2x64]⟩)
    (fun stack' hLen' hPres hOutSpec => by
      rw [← mapKeccakExitArgs_eval hOut0 hOut1 sp.exitArgs oa hMap]
      exact hCont stack' (sSlotsMatch8_keccakOut hOut0 hOut1 hWr16 hLen' hSl hPres hOutSpec) hPres)

private theorem val_encodeLE_w64_eq_unpackLane64 (w : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 w) = CryptoGames.SHA3.unpackLane64 w := by
  rw [ProofLib.V4.Tactics.val_encodeLE_w64]
  have hB : ∀ k : Nat, BitVec.extractLsb' (8 * k) 8 w = (w >>> (8 * k)).truncate 8 := fun k => by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  simp only [AsmCore.leBytes64, CryptoGames.SHA3.unpackLane64, List.cons.injEq, and_true]
  exact ⟨hB 0, hB 1, hB 2, hB 3, hB 4, hB 5, hB 6, hB 7⟩

private theorem keccakExtractRate_21_of_words8 {stack : List (BitVec 8)} {base : Nat} {s : CryptoGames.SHA3.KeccakState}
    (hW : ∀ j < 21, (stack.drop (base + 8 * j)).take 8 = Val.encodeLE .w64 (.int .w64 (s.getD j 0#64))) :
    (stack.drop base).take 168 = CryptoGames.SHA3.keccakExtractRate 21 s := by
  rw [SampleNttLoopDefs.keccakExtractRate_21_eq]
  have hRec : ∀ k ≤ 21, (stack.drop base).take (8 * k) = ((List.range k).map fun j => CryptoGames.SHA3.unpackLane64 (s.getD j 0#64)).flatten := by
    intro k hk; induction k with
    | zero => simp
    | succ m ih =>
      rw [show 8 * (m + 1) = 8 * m + 8 by omega, List.take_add, List.drop_drop, ih (by omega), hW m (by omega),
        val_encodeLE_w64_eq_unpackLane64, List.range_succ, List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]
  simpa [List.range_succ, List.append_assoc] using hRec 21 (Nat.le_refl 21)

private theorem shake128FirstBlocks_3_of_extract {stack : List (BitVec 8)} {base : Nat}
    {seed34 : List (BitVec 8)} {s0 s1 s2 : CryptoGames.SHA3.KeccakState}
    (hs0 : s0 = CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 seed34) (hs1 : s1 = CryptoGames.SHA3.keccakF1600 s0) (hs2 : s2 = CryptoGames.SHA3.keccakF1600 s1)
    (h0 : (stack.drop base).take 168 = CryptoGames.SHA3.keccakExtractRate 21 s0)
    (h1 : (stack.drop (base + 168)).take 168 = CryptoGames.SHA3.keccakExtractRate 21 s1)
    (h2 : (stack.drop (base + 336)).take 168 = CryptoGames.SHA3.keccakExtractRate 21 s2) :
    (stack.drop base).take 504 = shake128FirstBlocks seed34 3 := by
  rw [show (504 : Nat) = 168 + (168 + 168) from rfl, List.take_add, List.drop_drop, List.take_add, List.drop_drop,
    show base + 168 + 168 = base + 336 by omega, h0, h1, h2, hs2, hs1, hs0,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.shake128FirstBlocks_three,
    SampleNttLoopDefs.shake128BlockAt_eq_extract seed34 0, SampleNttLoopDefs.shake128BlockAt_eq_extract seed34 1,
    SampleNttLoopDefs.shake128BlockAt_eq_extract seed34 2, List.append_assoc]; rfl

private def lanes01Slots : List (Nat × Nat) :=
  [(1072,20),(1088,0),(1104,15),(1120,10),(1136,16),(1152,11),(1168,12),(1184,13),(1200,17),(1216,6),(1248,21),
   (1696,5),(1824,1),(1872,22),(1888,7),(1968,8),(1984,14),(2000,9),(2032,2),(2080,18),(2096,19),(2128,24),(2176,3),(2192,23),(2240,4)]

private def lanes2NonArgSlots : List (Nat × Nat) :=
  [(1232,21),(1552,17),(1584,18),(1712,10),(1744,16),(1776,6),(1792,2),(1904,13),
   (1920,8),(1936,11),(2016,22),(2048,14),(2064,9),(2144,4),(2160,24),(2224,3)]

private def SqueezeLiveSlotsFor (l2 : List (Nat × Nat)) (s0 s1 s2 : CryptoGames.SHA3.KeccakState) (stack : List (BitVec 8)) : Prop :=
  stack.length = 29968 ∧
  (∀ p ∈ lanes01Slots,
    (stack.drop p.1).take 8 = Val.encodeLE .w64 (.int .w64 (s0.getD p.2 0#64)) ∧
    (stack.drop (p.1 + 8)).take 8 = Val.encodeLE .w64 (.int .w64 (s1.getD p.2 0#64))) ∧
  (∀ p ∈ l2,
    (stack.drop p.1).take 8 = Val.encodeLE .w64 (.int .w64 (s2.getD p.2 0#64)) ∧
    (stack.drop (p.1 + 8)).take 8 = Val.encodeLE .w64 (.int .w64 (s2.getD p.2 0#64)))

private abbrev SqueezeLiveSlots := SqueezeLiveSlotsFor lanes2NonArgSlots
private def lanes2AtB98 : List (Nat × Nat) := [(1584, 18), (1712, 10), (1792, 2), (2144, 4), (2224, 3)]
private abbrev SqueezeLiveSlotsAtB98 := SqueezeLiveSlotsFor lanes2AtB98

private def CounterSlots (c0 c1 c2 : BitVec 64) (stack : List (BitVec 8)) : Prop :=
  (stack.drop 29072).take 8 = Val.encodeLE .w64 (.int .w64 c0) ∧
  (stack.drop 29080).take 8 = Val.encodeLE .w64 (.int .w64 c1) ∧
  (stack.drop 29088).take 8 = Val.encodeLE .w64 (.int .w64 c2)

private def b4ArgsSym : List SVal :=
  [.w64 .colVal, .w64 (.ptr 27899), .w64 (.ptr 28152), .w64 (.c64 0x220#64),
   .w64 (.c64 0x100#64), .w64 (.ptr 27888), .w64 (.ptr 30032), .w64 (.ptr 29072),
   .w64 (.ptr 17424), .w64 (.ptr 8464), .w64 .rcBase]

private def b41ArgsSym (st0 st1 st2 : Nat) : List SVal :=
  [.w64 .colPlus1, .w64 (.c64 0#64), .w64 (.ptr 27899), .w64 (.ptr 28152), .w64 (.c64 0x220#64),
   .w64 (.c64 0x100#64), .w64 (.ptr 27888), .w64 (.ptr 30032), .w64 (.ptr 29072), .w64 .colVal,
   .w64 (.ptr 17424), .w64 (.ptr 8464), .w64 .rcBase,
   .v128 (.lane st2 12) (.lane st2 12), .v128 (.lane st2 0) (.lane st2 0), .v128 (.lane st2 20) (.lane st2 20),
   .v128 (.lane st0 12) (.lane st1 12), .v128 (.lane st0 8) (.lane st1 8), .v128 (.lane st2 19) (.lane st2 19),
   .v128 (.lane st0 11) (.lane st1 11), .v128 (.lane st0 1) (.lane st1 1), .v128 (.lane st2 15) (.lane st2 15),
   .v128 (.lane st0 16) (.lane st1 16), .v128 (.lane st0 10) (.lane st1 10), .v128 (.lane st0 13) (.lane st1 13),
   .v128 (.lane st0 19) (.lane st1 19), .v128 (.lane st0 18) (.lane st1 18), .v128 (.lane st0 9) (.lane st1 9),
   .v128 (.lane st0 14) (.lane st1 14), .v128 (.lane st0 7) (.lane st1 7), .v128 (.lane st0 5) (.lane st1 5),
   .w64 (.ptr 10043),
   .v128 (.lane st2 1) (.lane st2 1), .v128 (.lane st2 5) (.lane st2 5), .v128 (.lane st2 7) (.lane st2 7),
   .v128 (.lane st0 4) (.lane st1 4), .v128 (.lane st0 0) (.lane st1 0)]

private def b84ArgsSym (st0 st1 st2 : Nat) : List SVal :=
  [.w64 .colPlus1, .w64 (.ptr 27899), .w64 (.ptr 28152), .w64 (.c64 0x220#64),
   .w64 (.c64 0x100#64), .w64 (.ptr 27888), .w64 (.ptr 30032),
   .v128 (.lane st0 22) (.lane st1 22),
   .w64 (.ptr 29072), .w64 .colVal, .w64 (.ptr 17424), .w64 (.ptr 8464), .w64 .rcBase,
   .v128 (.lane st2 12) (.lane st2 12), .v128 (.lane st2 0) (.lane st2 0), .v128 (.lane st2 20) (.lane st2 20),
   .v128 (.lane st0 12) (.lane st1 12), .v128 (.lane st2 23) (.lane st2 23),
   .v128 (.lane st0 8) (.lane st1 8), .v128 (.lane st2 19) (.lane st2 19),
   .v128 (.lane st0 11) (.lane st1 11), .v128 (.lane st0 1) (.lane st1 1),
   .v128 (.lane st0 23) (.lane st1 23), .v128 (.lane st0 3) (.lane st1 3),
   .v128 (.lane st2 15) (.lane st2 15),
   .v128 (.lane st0 16) (.lane st1 16), .v128 (.lane st0 10) (.lane st1 10),
   .v128 (.lane st0 13) (.lane st1 13), .v128 (.lane st0 19) (.lane st1 19),
   .v128 (.lane st0 18) (.lane st1 18), .v128 (.lane st0 9) (.lane st1 9),
   .v128 (.lane st0 14) (.lane st1 14), .v128 (.lane st0 7) (.lane st1 7),
   .v128 (.lane st0 5) (.lane st1 5),
   .v128 (.lane st2 1) (.lane st2 1), .v128 (.lane st2 5) (.lane st2 5), .v128 (.lane st2 7) (.lane st2 7),
   .v128 (.lane st0 21) (.lane st1 21), .v128 (.lane st0 4) (.lane st1 4),
   .v128 (.lane st0 24) (.lane st1 24), .v128 (.lane st0 0) (.lane st1 0)]

private def b98ArgsSym (st2 : Nat) : List SVal :=
  [.w64 .colPlus1, .w64 (.ptr 27899), .w64 (.ptr 27899), .w64 (.ptr 28152),
   .w64 (.c64 0x220#64), .w64 (.c64 0x100#64), .w64 (.ptr 27888), .w64 (.ptr 30032),
   .v128 (.lane st2 9) (.lane st2 9),
   .w64 (.ptr 29072), .w64 .colVal, .w64 (.ptr 17424), .w64 (.ptr 8464), .w64 .rcBase,
   .v128 (.lane st2 19) (.lane st2 19), .v128 (.lane st2 0) (.lane st2 0), .v128 (.lane st2 20) (.lane st2 20),
   .v128 (.lane st2 23) (.lane st2 23), .v128 (.lane st2 11) (.lane st2 11), .v128 (.lane st2 22) (.lane st2 22),
   .v128 (.lane st2 24) (.lane st2 24), .v128 (.lane st2 12) (.lane st2 12), .v128 (.lane st2 15) (.lane st2 15),
   .v128 (.lane st2 16) (.lane st2 16), .v128 (.lane st2 17) (.lane st2 17), .v128 (.lane st2 7) (.lane st2 7),
   .v128 (.lane st2 13) (.lane st2 13), .v128 (.lane st2 21) (.lane st2 21), .v128 (.lane st2 1) (.lane st2 1),
   .v128 (.lane st2 5) (.lane st2 5), .v128 (.lane st2 8) (.lane st2 8), .v128 (.lane st2 6) (.lane st2 6),
   .v128 (.lane st2 14) (.lane st2 14), .w64 (.c64 0#64)]

private def b84InitSlots : List (Nat × SWord) :=
  [(29072, .any 0), (29080, .any 1), (29088, .any 2)] ++
  (lanes01Slots.flatMap fun p => [(p.1, .lane 0 p.2), (p.1 + 8, .lane 1 p.2)]) ++
  (lanes2NonArgSlots.flatMap fun p => [(p.1, .lane 2 p.2), (p.1 + 8, .lane 2 p.2)])

private def checkSqueezeOutSlots (st0 st1 st2 : Nat) (l2 : List (Nat × Nat)) (slots : List (Nat × SWord)) : Bool :=
  lanes01Slots.all (fun p =>
    MlKemV5BufSim.lookupNat slots p.1 == some (.lane st0 p.2) &&
    MlKemV5BufSim.lookupNat slots (p.1 + 8) == some (.lane st1 p.2)) &&
  l2.all (fun p =>
    MlKemV5BufSim.lookupNat slots p.1 == some (.lane st2 p.2) &&
    MlKemV5BufSim.lookupNat slots (p.1 + 8) == some (.lane st2 p.2))

private def checkInitShakeWords (slots : List (Nat × SWord)) : Bool :=
  (List.range 3).all fun r =>
    (List.range 3).all fun blk =>
      (List.range 21).all fun j =>
        MlKemV5BufSim.lookupNat slots (10032 + 504 * r + 168 * blk + 8 * j) ==
          some (.lane (3 + 3 * blk + r) j)

private def checkExtraShakeWords (slots : List (Nat × SWord)) : Bool :=
  (List.range 3).all fun r =>
    (List.range 21).all fun j =>
      MlKemV5BufSim.lookupNat slots (27888 + 168 * r + 8 * j) ==
        some (.lane (3 + r) j)

/-- Reflective pipeline certificate for `B4` pre-memset + post-memset + `K1..K6` + `B9..B39 → B41`.
    Returns `0` on full pass; nonzero identifies the first failing stage. -/
private inductive SqueezeStage where
  | shuffle (bs : List BlockId)
  | keccak (sp : KeccakLoopSpec) (in0 in1 : Nat → SWord) (o0 o1 : Nat)

private def runSqueezeStages (fn : V4Fn) : List SqueezeStage → BlockId → List SVal → List (Nat × SWord) →
    Option (BlockId × List SVal × List (Nat × SWord))
  | [], b, args, slots => some (b, args, slots)
  | .shuffle bs :: rest, b, args, slots =>
    match runShuffleBlocks fn bs b args slots [] with
    | some (b', args', slots', w) =>
      if w.all disjointPhase1A8 then runSqueezeStages fn rest b' args' slots' else none
    | none => none
  | .keccak sp in0 in1 o0 o1 :: rest, b, args, slots =>
    if b == sp.b0 && sp.written.all (fun w => w % 16 == 0 && 464 ≤ w) then
      match applyKeccakStep sp in0 in1 o0 o1 args slots with
      | some (args', slots') => runSqueezeStages fn rest sp.bExit args' slots'
      | none => none
    else none

private theorem bufReaches_squeezeStages
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls rcAddr col : BitVec 64} {rho : List (BitVec 8)}
    {states : Nat → CryptoGames.SHA3.KeccakState} {extraW : Nat → BitVec 64}
    {extraV : Nat → Val} {Stop : StepOutcome → BufMem → Prop} :
    ∀ {stages : List SqueezeStage} {b0 bEnd : BlockId} {a0 aEnd : List SVal}
      {s0 sEnd : List (Nat × SWord)} {stack : List (BitVec 8)},
      runSqueezeStages mlkemV5GenKp_l1 stages b0 a0 s0 = some (bEnd, aEnd, sEnd) →
      (∀ sp in0 in1 o0 o1, SqueezeStage.keccak sp in0 in1 o0 o1 ∈ stages →
        checkKeccakLoop mlkemV5GenKp_l1 sp = true ∧
        ∃ sA sB, (∀ j < 25, (in0 j).eval (ab 0) rcAddr col rho states extraW = sA.getD j 0#64) ∧
          (∀ j < 25, (in1 j).eval (ab 0) rcAddr col rho states extraW = sB.getD j 0#64) ∧
          states o0 = CryptoGames.SHA3.keccakF1600 sA ∧ states o1 = CryptoGames.SHA3.keccakF1600 sB) →
      Phase1AStack (ab 0) rho stack →
      SSlotsMatch8 (ab 0) rcAddr col rho states extraW s0 stack →
      (∀ stack', Phase1AStack (ab 0) rho stack' →
        SSlotsMatch8 (ab 0) rcAddr col rho states extraW sEnd stack' →
        BufReaches (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968)) symAddr ab tls Stop bEnd
          (aEnd.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV))
          [] [.init (ab 0) .full stack', .init rcAddr .discarded keccakRcAtom.bytes] arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968)) symAddr ab tls Stop b0
        (a0.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV))
        [] [.init (ab 0) .full stack, .init rcAddr .discarded keccakRcAtom.bytes] arm64BufRawSem
  | [], _, _, _, _, _, _, _, hRun, _, hP1, hSl, hCont => by
    cases hRun; exact hCont _ hP1 hSl
  | .shuffle bs :: rest, b0, bEnd, a0, aEnd, s0, sEnd, stack, hRun, hKS, hP1, hSl, hCont => by
    simp only [runSqueezeStages] at hRun
    cases hSh : runShuffleBlocks mlkemV5GenKp_l1 bs b0 a0 s0 [] with
    | none => rw [hSh] at hRun; cases hRun
    | some r =>
      rcases r with ⟨b', a', s', w⟩; rw [hSh] at hRun; dsimp only at hRun
      split_ifs at hRun with hW
      exact bufReaches_shuffleChain hSh hSl fun st1 hSl1 hPr1 =>
        bufReaches_squeezeStages hRun (fun sp i0 i1 o0 o1 hm => hKS sp i0 i1 o0 o1 (List.mem_cons_of_mem _ hm))
          (phase1AStack_of_sPreservedOutside8 hP1 hSl1.1 hPr1 hW) hSl1 hCont
  | .keccak sp in0 in1 o0 o1 :: rest, b0, bEnd, a0, aEnd, s0, sEnd, stack, hRun, hKS, hP1, hSl, hCont => by
    simp only [runSqueezeStages] at hRun
    split_ifs at hRun with hC
    cases hApp : applyKeccakStep sp in0 in1 o0 o1 a0 s0 with
    | none => rw [hApp] at hRun; cases hRun
    | some r =>
      rcases r with ⟨a', s'⟩; rw [hApp] at hRun; dsimp only at hRun
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hC
      rcases hC with ⟨rfl, hWr⟩
      have ⟨hChk, sA, sB, hI0, hI1, hO0, hO1⟩ := hKS sp in0 in1 o0 o1 List.mem_cons_self
      exact bufReaches_applyKeccakStep hChk
        (List.all_eq_true.mpr fun w hw => by simpa using (hWr w hw).1)
        hApp hI0 hI1 hO0 hO1 hSl fun st1 hSl1 hPr1 =>
          bufReaches_squeezeStages hRun (fun sp' i0 i1 o0' o1' hm => hKS sp' i0 i1 o0' o1' (List.mem_cons_of_mem _ hm))
            (phase1AStack_of_kPreservedOutside hP1 hSl1.1 hPr1
              (List.all_eq_true.mpr fun w hw => by simpa using (hWr w hw).2))
            hSl1 hCont

private def initSqueezeStages : List SqueezeStage :=
  [.keccak k1Spec (initLane 0) (initLane 1) 3 4, .shuffle [9],
   .keccak k2Spec (initLane 2) (initLane 2) 5 5, .shuffle [14],
   .keccak k3Spec (.lane 3) (.lane 4) 6 7, .shuffle [19],
   .keccak k4Spec (.lane 6) (.lane 7) 9 10, .shuffle [24],
   .keccak k5Spec (.lane 5) (.lane 5) 8 8, .shuffle [29],
   .keccak k6Spec (.lane 8) (.lane 8) 11 11,
   .shuffle [34], .shuffle [35], .shuffle [36], .shuffle [37], .shuffle [38], .shuffle [39]]

private def extraSqueezeStages : List SqueezeStage :=
  [.shuffle [84], .keccak ke1Spec (.lane 0) (.lane 1) 3 4, .shuffle [89, 90],
   .keccak ke2Spec (.lane 2) (.lane 2) 5 5, .shuffle [95, 96]]

private def checkInitSqueezeFn (fn : V4Fn) : Bool :=
  match fn.blocks[4]? with
  | some b4 =>
    match b4.ops[17]?, b4.term with
    | some (.call 0 1 [9, 5, 3]), .br 5 b5Idxs =>
      match stepSOps (b4.ops.take 17) b4ArgsSym.reverse phase1AInitSlots [] with
      | some (ePre, sPre, wPre) =>
        sEnvGet ePre 9 == .w64 (.ptr 17424) && sEnvGet ePre 5 == .w64 (.c64 0#64) &&
        sEnvGet ePre 3 == .w64 (.c64 0x660#64) && wPre.all disjointPhase1A8 &&
        sPre.all (fun p => p.1 + 8 ≤ 17424 || 19056 ≤ p.1) &&
        match stepSOps (b4.ops.drop 18) (.w64 (.ptr 17424) :: ePre) sPre [] with
        | some (ePost, s5, wPost) =>
          wPost.all disjointPhase1A8 &&
          match runSqueezeStages fn initSqueezeStages 5 (b5Idxs.map (sEnvGet ePost)) s5 with
          | some (41, a41, s41) =>
            a41 == b41ArgsSym 9 10 11 && checkInitShakeWords s41 &&
            checkSqueezeOutSlots 9 10 11 lanes2NonArgSlots s41 &&
            MlKemV5BufSim.lookupNat s41 29072 == some (.c64 0#64) &&
            MlKemV5BufSim.lookupNat s41 29080 == some (.c64 0#64) &&
            MlKemV5BufSim.lookupNat s41 29088 == some (.c64 0#64) &&
            MlKemV5BufSim.lookupNat s41 2112 == some (.lane 11 23) &&
            MlKemV5BufSim.lookupNat s41 2120 == some (.lane 11 23)
          | _ => false
        | none => false
      | none => false
    | _, _ => false
  | none => false

private def checkExtraSqueezeFn (fn : V4Fn) : Bool :=
  match runSqueezeStages fn extraSqueezeStages 84 (b84ArgsSym 0 1 2) b84InitSlots with
  | some (98, a98, s98) =>
    a98 == b98ArgsSym 5 && checkExtraShakeWords s98 &&
    checkSqueezeOutSlots 3 4 5 lanes2AtB98 s98 &&
    MlKemV5BufSim.lookupNat s98 29072 == some (.any 0) &&
    MlKemV5BufSim.lookupNat s98 29080 == some (.any 1) &&
    MlKemV5BufSim.lookupNat s98 29088 == some (.any 2)
  | _ => false

private theorem checkInitSqueezeFn_elim {fn : V4Fn} (h : checkInitSqueezeFn fn = true) :
    ∃ b4 b5Idxs ePre sPre wPre ePost s5 wPost a41 s41,
      fn.blocks[4]? = some b4 ∧ b4.ops[17]? = some (.call 0 1 [9, 5, 3]) ∧ b4.term = .br 5 b5Idxs ∧
      stepSOps (b4.ops.take 17) b4ArgsSym.reverse phase1AInitSlots [] = some (ePre, sPre, wPre) ∧
      sEnvGet ePre 9 = .w64 (.ptr 17424) ∧ sEnvGet ePre 5 = .w64 (.c64 0#64) ∧
      sEnvGet ePre 3 = .w64 (.c64 0x660#64) ∧ wPre.all disjointPhase1A8 = true ∧
      sPre.all (fun p => p.1 + 8 ≤ 17424 || 19056 ≤ p.1) = true ∧
      stepSOps (b4.ops.drop 18) (.w64 (.ptr 17424) :: ePre) sPre [] = some (ePost, s5, wPost) ∧
      wPost.all disjointPhase1A8 = true ∧
      runSqueezeStages fn initSqueezeStages 5 (b5Idxs.map (sEnvGet ePost)) s5 = some (41, a41, s41) ∧
      a41 = b41ArgsSym 9 10 11 ∧ checkInitShakeWords s41 = true ∧
      checkSqueezeOutSlots 9 10 11 lanes2NonArgSlots s41 = true ∧
      MlKemV5BufSim.lookupNat s41 29072 = some (.c64 0#64) ∧
      MlKemV5BufSim.lookupNat s41 29080 = some (.c64 0#64) ∧
      MlKemV5BufSim.lookupNat s41 29088 = some (.c64 0#64) ∧
      MlKemV5BufSim.lookupNat s41 2112 = some (.lane 11 23) ∧
      MlKemV5BufSim.lookupNat s41 2120 = some (.lane 11 23) := by
  unfold checkInitSqueezeFn at h
  split at h; swap; · cases h
  rename_i b4 hB4; split at h; swap; · cases h
  rename_i b5Idxs hOp17 hTerm4; split at h; swap; · cases h
  rename_i ePre sPre wPre hPre; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hE9, hE5⟩, hE3⟩, hWPre⟩, hSPre⟩, h⟩
  split at h; swap; · cases h
  rename_i ePost s5 wPost hPost; simp only [Bool.and_eq_true] at h; rcases h with ⟨hWPost, h⟩
  split at h; swap; · cases h
  rename_i a41 s41 hRun; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hA41, hSh⟩, hSl⟩, hC0⟩, hC1⟩, hC2⟩, hL0⟩, hL1⟩
  exact ⟨b4, b5Idxs, ePre, sPre, wPre, ePost, s5, wPost, a41, s41,
    hB4, hOp17, hTerm4, hPre, hE9, hE5, hE3, hWPre, hSPre, hPost, hWPost, hRun,
    hA41, hSh, hSl, hC0, hC1, hC2, hL0, hL1⟩

private theorem checkExtraSqueezeFn_elim {fn : V4Fn} (h : checkExtraSqueezeFn fn = true) :
    ∃ a98 s98,
      runSqueezeStages fn extraSqueezeStages 84 (b84ArgsSym 0 1 2) b84InitSlots = some (98, a98, s98) ∧
      a98 = b98ArgsSym 5 ∧ checkExtraShakeWords s98 = true ∧
      checkSqueezeOutSlots 3 4 5 lanes2AtB98 s98 = true ∧
      MlKemV5BufSim.lookupNat s98 29072 = some (.any 0) ∧
      MlKemV5BufSim.lookupNat s98 29080 = some (.any 1) ∧
      MlKemV5BufSim.lookupNat s98 29088 = some (.any 2) := by
  unfold checkExtraSqueezeFn at h
  split at h; swap; · cases h
  rename_i a98 s98 hRun; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hA98, hSh⟩, hSl⟩, hC0⟩, hC1⟩, hC2⟩
  exact ⟨a98, s98, hRun, hA98, hSh, hSl, hC0, hC1, hC2⟩

private def sWordBeq : SWord → SWord → Bool
  | .c64 a, b => match b with | .c64 c => Nat.beq a.toNat c.toNat | _ => false
  | .colVal, b => match b with | .colVal => true | _ => false
  | .colPlus1, b => match b with | .colPlus1 => true | _ => false
  | .rhoW a, b => match b with | .rhoW c => Nat.beq a c | _ => false
  | .cst16 a, b => match b with | .cst16 c => Nat.beq a c | _ => false
  | .lane s1 i1, b => match b with | .lane s2 i2 => Nat.beq s1 s2 && Nat.beq i1 i2 | _ => false
  | .ptr a, b => match b with | .ptr c => Nat.beq a c | _ => false
  | .rcBase, b => match b with | .rcBase => true | _ => false
  | .insB0 v1 b1, b => match b with | .insB0 v2 b2 => sWordBeq v1 v2 && sWordBeq b1 b2 | _ => false
  | .bsl m1 a1 b1, b => match b with | .bsl m2 a2 b2 => sWordBeq m1 m2 && sWordBeq a1 a2 && sWordBeq b1 b2 | _ => false
  | .fneg64 a, b => match b with | .fneg64 c => sWordBeq a c | _ => false
  | .sub255 a, b => match b with | .sub255 c => Nat.beq a c | _ => false
  | .clamp256 a, b => match b with | .clamp256 c => Nat.beq a c | _ => false
  | .any a, b => match b with | .any c => Nat.beq a c | _ => false

private theorem sWordBeq_iff : ∀ a b : SWord, sWordBeq a b = true ↔ a = b := by
  intro a
  induction a with
  | c64 a => intro b; cases b <;> simp [sWordBeq, Nat.beq_eq, BitVec.toNat_eq]
  | colVal => intro b; cases b <;> simp [sWordBeq]
  | colPlus1 => intro b; cases b <;> simp [sWordBeq]
  | rhoW a => intro b; cases b <;> simp [sWordBeq, Nat.beq_eq]
  | cst16 a => intro b; cases b <;> simp [sWordBeq, Nat.beq_eq]
  | lane s1 i1 => intro b; cases b <;> simp [sWordBeq, Nat.beq_eq]
  | ptr a => intro b; cases b <;> simp [sWordBeq, Nat.beq_eq]
  | rcBase => intro b; cases b <;> simp [sWordBeq]
  | insB0 v1 b1 ihv ihb => intro b; cases b <;> simp [sWordBeq, ihv, ihb]
  | bsl m1 a1 b1 ihm iha ihb => intro b; cases b <;> simp [sWordBeq, ihm, iha, ihb, and_assoc]
  | fneg64 a iha => intro b; cases b <;> simp [sWordBeq, iha]
  | sub255 a => intro b; cases b <;> simp [sWordBeq, Nat.beq_eq]
  | clamp256 a => intro b; cases b <;> simp [sWordBeq, Nat.beq_eq]
  | any a => intro b; cases b <;> simp [sWordBeq, Nat.beq_eq]

private theorem sWordBeq_eq_beq (a b : SWord) : sWordBeq a b = (a == b) :=
  Bool.eq_iff_iff.mpr ((sWordBeq_iff a b).trans beq_iff_eq.symm)

private def optSWordBeq : Option SWord → Option SWord → Bool
  | none, none => true
  | some a, some b => sWordBeq a b
  | _, _ => false

private theorem optSWordBeq_eq_beq (a b : Option SWord) : optSWordBeq a b = (a == b) := by
  cases a <;> cases b <;> simp [optSWordBeq, sWordBeq_eq_beq]

private def sBoolBeq : SBool → SBool → Bool
  | .eq255 a, .eq255 b => Nat.beq a b
  | .ne255 a, .ne255 b => Nat.beq a b
  | .ge255 a, .ge255 b => Nat.beq a b
  | .gt255 a, .gt255 b => Nat.beq a b
  | .ge256 a, .ge256 b => Nat.beq a b
  | .lt256 a, .lt256 b => Nat.beq a b
  | _, _ => false

private theorem sBoolBeq_eq_beq (a b : SBool) : sBoolBeq a b = (a == b) := by
  cases a <;> cases b <;> exact Bool.eq_iff_iff.mpr (by simp [sBoolBeq, Nat.beq_eq])

private def sValBeq : SVal → SVal → Bool
  | .w64 a, .w64 b => sWordBeq a b
  | .w32 a, .w32 b => Nat.beq a.toNat b.toNat
  | .v128 l1 h1, .v128 l2 h2 => sWordBeq l1 l2 && sWordBeq h1 h2
  | .sb a, .sb b => sBoolBeq a b
  | .any a, .any b => Nat.beq a b
  | .unk, .unk => true
  | _, _ => false

private theorem sValBeq_eq_beq (a b : SVal) : sValBeq a b = (a == b) := by
  cases a <;> cases b <;> exact Bool.eq_iff_iff.mpr (by simp [sValBeq, sWordBeq_iff, sBoolBeq_eq_beq, Nat.beq_eq, BitVec.toNat_eq])

private def sValListBeq : List SVal → List SVal → Bool
  | [], [] => true
  | a :: xs, b :: ys => sValBeq a b && sValListBeq xs ys
  | _, _ => false

private theorem sValListBeq_eq_beq : ∀ xs ys : List SVal, sValListBeq xs ys = (xs == ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: xs, b :: ys => by
      simp only [sValListBeq, sValBeq_eq_beq, sValListBeq_eq_beq xs ys]
      rfl

private def forceNatS {β : Type} (n : Nat) (k : Nat → β) : β :=
  match n with | 0 => k 0 | m + 1 => k (m + 1)

private theorem forceNatS_eq {β : Type} (n : Nat) (k : Nat → β) : forceNatS n k = k n := by
  cases n <;> rfl

private def forceBVS {w : Nat} {β : Type} (v : BitVec w) (k : BitVec w → β) : β :=
  match v.toNat with | 0 => k (BitVec.ofNat w 0) | m + 1 => k (BitVec.ofNat w (m + 1))

private theorem forceBVS_eq {w : Nat} {β : Type} (v : BitVec w) (k : BitVec w → β) : forceBVS v k = k v := by
  unfold forceBVS
  have h : BitVec.ofNat w v.toNat = v := by simp [BitVec.ofNat_toNat]
  cases hv : v.toNat with | zero => rw [hv] at h; exact congrArg k h | succ m => rw [hv] at h; exact congrArg k h

private def forceSWord {β : Type} : SWord → (SWord → β) → β
  | .c64 v, k => forceBVS v fun v' => k (.c64 v')
  | .colVal, k => k .colVal
  | .colPlus1, k => k .colPlus1
  | .rhoW n, k => forceNatS n fun n' => k (.rhoW n')
  | .cst16 n, k => forceNatS n fun n' => k (.cst16 n')
  | .lane s i, k => forceNatS s fun s' => forceNatS i fun i' => k (.lane s' i')
  | .ptr o, k => forceNatS o fun o' => k (.ptr o')
  | .rcBase, k => k .rcBase
  | .insB0 v b, k => forceSWord v fun v' => forceSWord b fun b' => k (.insB0 v' b')
  | .bsl m a b, k => forceSWord m fun m' => forceSWord a fun a' => forceSWord b fun b' => k (.bsl m' a' b')
  | .fneg64 v, k => forceSWord v fun v' => k (.fneg64 v')
  | .sub255 i, k => forceNatS i fun i' => k (.sub255 i')
  | .clamp256 i, k => forceNatS i fun i' => k (.clamp256 i')
  | .any t, k => forceNatS t fun t' => k (.any t')

private theorem forceSWord_eq {β : Type} : ∀ (w : SWord) (k : SWord → β), forceSWord w k = k w
  | .c64 v, k => forceBVS_eq v _
  | .colVal, _ | .colPlus1, _ | .rcBase, _ => rfl
  | .rhoW _, _ | .cst16 _, _ | .lane _ _, _ | .ptr _, _ | .sub255 _, _ | .clamp256 _, _ | .any _, _ => by
      simp only [forceSWord, forceNatS_eq]
  | .insB0 v b, k => by dsimp only [forceSWord]; rw [forceSWord_eq v, forceSWord_eq b]
  | .bsl m a b, k => by dsimp only [forceSWord]; rw [forceSWord_eq m, forceSWord_eq a, forceSWord_eq b]
  | .fneg64 v, k => by dsimp only [forceSWord]; rw [forceSWord_eq v]

private def forceSBool {β : Type} (b : SBool) (k : SBool → β) : β :=
  match b with
  | .eq255 i => forceNatS i fun i' => k (.eq255 i')
  | .ne255 i => forceNatS i fun i' => k (.ne255 i')
  | .ge255 i => forceNatS i fun i' => k (.ge255 i')
  | .gt255 i => forceNatS i fun i' => k (.gt255 i')
  | .ge256 i => forceNatS i fun i' => k (.ge256 i')
  | .lt256 i => forceNatS i fun i' => k (.lt256 i')

private theorem forceSBool_eq {β : Type} (b : SBool) (k : SBool → β) : forceSBool b k = k b := by
  cases b <;> simp only [forceSBool, forceNatS_eq]

private def forceSVal {β : Type} (v : SVal) (k : SVal → β) : β :=
  match v with
  | .w64 w => forceSWord w fun w' => k (.w64 w')
  | .w32 x => forceBVS x fun x' => k (.w32 x')
  | .v128 lo hi => forceSWord lo fun lo' => forceSWord hi fun hi' => k (.v128 lo' hi')
  | .sb b => forceSBool b fun b' => k (.sb b')
  | .any t => forceNatS t fun t' => k (.any t')
  | .unk => k .unk

private theorem forceSVal_eq {β : Type} (v : SVal) (k : SVal → β) : forceSVal v k = k v := by
  cases v with
  | w64 w => dsimp only [forceSVal]; exact forceSWord_eq w _
  | w32 x => dsimp only [forceSVal]; exact forceBVS_eq x _
  | v128 lo hi => dsimp only [forceSVal]; rw [forceSWord_eq lo, forceSWord_eq hi]
  | sb b => dsimp only [forceSVal]; exact forceSBool_eq b _
  | any t => dsimp only [forceSVal]; exact forceNatS_eq t _
  | unk => rfl

private def strictSValList {β : Type} : List SVal → (List SVal → β) → β
  | [], k => k []
  | v :: rest, k => forceSVal v fun v' => strictSValList rest fun rest' => k (v' :: rest')

private theorem strictSValList_eq {β : Type} : ∀ (l : List SVal) (k : List SVal → β), strictSValList l k = k l
  | [], _ => rfl
  | v :: rest, k => by dsimp only [strictSValList]; rw [forceSVal_eq, strictSValList_eq]

private def strictSSlots {β : Type} : List (Nat × SWord) → (List (Nat × SWord) → β) → β
  | [], k => k []
  | (o, w) :: rest, k => forceNatS o fun o' => forceSWord w fun w' => strictSSlots rest fun rest' => k ((o', w') :: rest')

private theorem strictSSlots_eq {β : Type} : ∀ (l : List (Nat × SWord)) (k : List (Nat × SWord) → β), strictSSlots l k = k l
  | [], _ => rfl
  | (o, w) :: rest, k => by dsimp only [strictSSlots]; rw [forceNatS_eq, forceSWord_eq, strictSSlots_eq]

private def strictNatListS {β : Type} : List Nat → (List Nat → β) → β
  | [], k => k []
  | n :: rest, k => forceNatS n fun n' => strictNatListS rest fun rest' => k (n' :: rest')

private theorem strictNatListS_eq {β : Type} : ∀ (l : List Nat) (k : List Nat → β), strictNatListS l k = k l
  | [], _ => rfl
  | n :: rest, k => by dsimp only [strictNatListS]; rw [forceNatS_eq, strictNatListS_eq]

private def sEnvGetFast : List SVal → Nat → SVal
  | [], _ => .w64 (.c64 0#64)
  | v :: _, 0 => v
  | _ :: rest, n + 1 => sEnvGetFast rest n

private theorem sEnvGetFast_eq : ∀ (env : List SVal) (n : Nat), sEnvGetFast env n = sEnvGet env n
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, n + 1 => sEnvGetFast_eq rest n

private def sPut8Fast (slots : List (Nat × SWord)) (off : Nat) (w : SWord) : List (Nat × SWord) :=
  let rec go : List (Nat × SWord) → List (Nat × SWord)
    | [] => []
    | p :: rest => if Nat.beq p.1 off then go rest else p :: go rest
  (off, w) :: go slots

private theorem sPut8Fast_go_eq (off : Nat) : ∀ slots : List (Nat × SWord),
    sPut8Fast.go off slots = slots.filter (fun p => p.1 != off)
  | [] => rfl
  | p :: rest => by
      dsimp only [sPut8Fast.go, List.filter]
      have h : (p.1 != off) = !Nat.beq p.1 off := rfl
      rw [h]
      cases Nat.beq p.1 off <;> simp [sPut8Fast_go_eq off rest]

private theorem sPut8Fast_eq (slots : List (Nat × SWord)) (off : Nat) (w : SWord) :
    sPut8Fast slots off w = sPut8 slots off w := by
  simp only [sPut8Fast, sPut8, sPut8Fast_go_eq]

private def sContainsNat (off : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => if Nat.beq x off then true else sContainsNat off xs

private theorem sContainsNat_eq (off : Nat) : ∀ ws : List Nat, sContainsNat off ws = ws.contains off
  | [] => rfl
  | x :: xs => by
      dsimp only [sContainsNat]
      rw [List.contains_cons]
      have h : (off == x) = Nat.beq x off :=
        Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, Nat.beq_eq, eq_comm])
      rw [h]
      cases Nat.beq x off <;> simp [sContainsNat_eq off xs]

private def sAddW8Fast (ws : List Nat) (off : Nat) : List Nat :=
  if sContainsNat off ws then ws else off :: ws

private theorem sAddW8Fast_eq (ws : List Nat) (off : Nat) : sAddW8Fast ws off = sAddW8 ws off := by
  simp only [sAddW8Fast, sAddW8, sContainsNat_eq]

private def stepSRawFast (id : Nat) (args : List SVal) : Option SVal :=
  match id with
  | 835 => match args with | [.v128 l1 h1, .v128 l2 h2] => if sWordBeq l1 l2 && sWordBeq h1 h2 then some (.v128 l1 h1) else none | _ => none
  | 2107 => match args with | [.v128 l1 _, .v128 l2 _] => some (.v128 l1 l2) | _ => none
  | 2111 => match args with | [.v128 _ h1, .v128 _ h2] => some (.v128 h1 h2) | _ => none
  | 2232 => match args with | [.v128 _ h] => some (.v128 h (.c64 0#64)) | _ => none
  | 5248 => match args with | [.v128 l _] => some (.v128 l l) | _ => none
  | 5504 => match args with | [.v128 _ h] => some (.v128 h h) | _ => none
  | 263 | 273 => match args with | [.v128 l _] => some (.w64 l) | _ => none
  | 5511 => match args with | [.v128 _ h] => some (.w64 h) | _ => none
  | 1519 => match args with | [.v128 l h] => some (.v128 (.fneg64 l) (.fneg64 h)) | _ => none
  | 931 => match args with | [.v128 ml mh, .v128 al ah, .v128 bl bh] => some (.v128 (.bsl ml al bl) (.bsl mh ah bh)) | _ => none
  | 5139 => match args with | [.v128 l h, .w64 x] => some (.v128 (.insB0 l x) h) | _ => none
  | _ => none

private theorem stepSRawFast_eq (id : Nat) (args : List SVal) : stepSRawFast id args = stepSRaw id args := by
  unfold stepSRawFast stepSRaw
  by_cases h1 : id = 835
  · subst h1; rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> (try cases a) <;> (try cases b) <;> simp [sWordBeq_eq_beq]
  by_cases h2 : id = 2107
  · subst h2; rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> (try cases a) <;> (try cases b) <;> rfl
  by_cases h3 : id = 2111
  · subst h3; rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> (try cases a) <;> (try cases b) <;> rfl
  by_cases h4 : id = 2232
  · subst h4; rcases args with _ | ⟨a, _ | _⟩ <;> (try cases a) <;> rfl
  by_cases h5 : id = 5248
  · subst h5; rcases args with _ | ⟨a, _ | _⟩ <;> (try cases a) <;> rfl
  by_cases h6 : id = 5504
  · subst h6; rcases args with _ | ⟨a, _ | _⟩ <;> (try cases a) <;> rfl
  by_cases h7 : id = 263
  · subst h7; rcases args with _ | ⟨a, _ | _⟩ <;> (try cases a) <;> rfl
  by_cases h8 : id = 273
  · subst h8; rcases args with _ | ⟨a, _ | _⟩ <;> (try cases a) <;> rfl
  by_cases h9 : id = 5511
  · subst h9; rcases args with _ | ⟨a, _ | _⟩ <;> (try cases a) <;> rfl
  by_cases h10 : id = 1519
  · subst h10; rcases args with _ | ⟨a, _ | _⟩ <;> (try cases a) <;> rfl
  by_cases h11 : id = 931
  · subst h11; rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;> (try cases c) <;> rfl
  by_cases h12 : id = 5139
  · subst h12; rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> (try cases a) <;> (try cases b) <;> rfl
  split <;> simp_all

private def stepSOpWithFast (allowUnk : Bool) (op : Op) (env : List SVal) (slots : List (Nat × SWord))
    (written : List Nat) : Option (List SVal × List (Nat × SWord) × List Nat) :=
  match op with
  | .pure p avs =>
    match stepSPure allowUnk p (avs.map (sEnvGetFast env)) with
    | some sv => some (sv :: env, slots, written)
    | none => none
  | .isaRaw id avs =>
    match stepSRawFast id (avs.map (sEnvGetFast env)) with
    | some sv => some (sv :: env, slots, written)
    | none => none
  | .load .w64 av =>
    match sEnvGetFast env av with
    | .w64 (.ptr off) =>
      if Nat.beq (off % 8) 0 && Nat.ble (off + 8) 29968 then
        match MlKemV5BufSim.lookupNat slots off with
        | some w => some (.w64 w :: env, slots, written)
        | none => none
      else none
    | _ => none
  | .load .w128 av =>
    match sEnvGetFast env av with
    | .w64 (.ptr off) =>
      if Nat.beq (off % 8) 0 && Nat.ble (off + 16) 29968 then
        match MlKemV5BufSim.lookupNat slots off, MlKemV5BufSim.lookupNat slots (off + 8) with
        | some lo, some hi => some (.v128 lo hi :: env, slots, written)
        | _, _ => none
      else none
    | _ => none
  | .store .w64 av vv =>
    match sEnvGetFast env av, sEnvGetFast env vv with
    | .w64 (.ptr off), .w64 w =>
      if Nat.beq (off % 8) 0 && Nat.ble (off + 8) 29968 then
        some (env, sPut8Fast slots off w, sAddW8Fast written off)
      else none
    | _, _ => none
  | .store .w128 av vv =>
    match sEnvGetFast env av, sEnvGetFast env vv with
    | .w64 (.ptr off), .v128 lo hi =>
      if Nat.beq (off % 8) 0 && Nat.ble (off + 16) 29968 then
        some (env, sPut8Fast (sPut8Fast slots off lo) (off + 8) hi, sAddW8Fast (sAddW8Fast written off) (off + 8))
      else none
    | _, _ => none
  | _ => none

private theorem stepSOpWithFast_eq (allowUnk : Bool) (op : Op) (env : List SVal) (slots : List (Nat × SWord))
    (written : List Nat) : stepSOpWithFast allowUnk op env slots written = stepSOpWith allowUnk op env slots written := by
  have hMap : ∀ avs : List Nat, avs.map (sEnvGetFast env) = avs.map (sEnvGet env) := fun avs =>
    List.map_congr_left fun v _ => sEnvGetFast_eq env v
  cases op with
  | pure p avs =>
      dsimp only [stepSOpWithFast, stepSOpWith]; rw [hMap]
      cases stepSPure allowUnk p (avs.map (sEnvGet env)) <;> rfl
  | isaRaw id avs =>
      dsimp only [stepSOpWithFast, stepSOpWith]; rw [hMap, stepSRawFast_eq]
      cases stepSRaw id (avs.map (sEnvGet env)) <;> rfl
  | load w av =>
      cases w <;> try rfl
      · dsimp only [stepSOpWithFast, stepSOpWith]; rw [sEnvGetFast_eq]
        cases sEnvGet env av with
        | w64 sw => cases sw with
          | ptr off =>
            dsimp only
            have hC : (Nat.beq (off % 8) 0 && Nat.ble (off + 8) 29968) = (off % 8 == 0 && decide (off + 8 ≤ 29968)) :=
              Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq, Nat.ble_eq])
            rw [hC]; split
            · cases MlKemV5BufSim.lookupNat slots off <;> rfl
            · rfl
          | _ => rfl
        | _ => rfl
      · dsimp only [stepSOpWithFast, stepSOpWith]; rw [sEnvGetFast_eq]
        cases sEnvGet env av with
        | w64 sw => cases sw with
          | ptr off =>
            dsimp only
            have hC : (Nat.beq (off % 8) 0 && Nat.ble (off + 16) 29968) = (off % 8 == 0 && decide (off + 16 ≤ 29968)) :=
              Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq, Nat.ble_eq])
            rw [hC]
          | _ => rfl
        | _ => rfl
  | store w av vv =>
      cases w <;> try rfl
      · dsimp only [stepSOpWithFast, stepSOpWith]; rw [sEnvGetFast_eq, sEnvGetFast_eq]
        cases sEnvGet env av <;> try rfl
        rename_i sw; cases sw <;> try rfl
        cases sEnvGet env vv <;> try rfl
        rename_i off w'; dsimp only
        have hC : (Nat.beq (off % 8) 0 && Nat.ble (off + 8) 29968) = (off % 8 == 0 && decide (off + 8 ≤ 29968)) :=
          Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq, Nat.ble_eq])
        rw [hC]; split
        · rw [sPut8Fast_eq, sAddW8Fast_eq]
        · rfl
      · dsimp only [stepSOpWithFast, stepSOpWith]; rw [sEnvGetFast_eq, sEnvGetFast_eq]
        cases sEnvGet env av <;> try rfl
        rename_i sw; cases sw <;> try rfl
        cases sEnvGet env vv <;> try rfl
        rename_i off lo hi; dsimp only
        have hC : (Nat.beq (off % 8) 0 && Nat.ble (off + 16) 29968) = (off % 8 == 0 && decide (off + 16 ≤ 29968)) :=
          Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq, Nat.ble_eq])
        rw [hC]; split
        · rw [sPut8Fast_eq, sPut8Fast_eq, sAddW8Fast_eq, sAddW8Fast_eq]
        · rfl
  | _ => rfl

private def stepSOpsWithFast (allowUnk : Bool) : List Op → List SVal → List (Nat × SWord) → List Nat →
    Option (List SVal × List (Nat × SWord) × List Nat)
  | [], env, slots, w => some (env, slots, w)
  | op :: rest, env, slots, w =>
    match stepSOpWithFast allowUnk op env slots w with
    | none => none
    | some (e', s', w') => stepSOpsWithFast allowUnk rest e' s' w'

private theorem stepSOpsWithFast_eq (allowUnk : Bool) : ∀ ops env slots w,
    stepSOpsWithFast allowUnk ops env slots w = stepSOpsWith allowUnk ops env slots w
  | [], _, _, _ => rfl
  | op :: rest, env, slots, w => by
      dsimp only [stepSOpsWithFast, stepSOpsWith]; rw [stepSOpWithFast_eq]
      cases stepSOpWith allowUnk op env slots w with
      | none => rfl
      | some r => exact stepSOpsWithFast_eq allowUnk rest r.1 r.2.1 r.2.2

private def runShuffleBlocksFast (fn : V4Fn) : List BlockId → BlockId → List SVal →
    List (Nat × SWord) → List Nat →
    Option (BlockId × List SVal × List (Nat × SWord) × List Nat)
  | [], b, args, slots, w => some (b, args, slots, w)
  | b0 :: bs, b, args, slots, w =>
    if !Nat.beq b0 b then none
    else match fn.blocks[b0]? with
    | none => none
    | some blk =>
      match blk.term, stepSOpsWithFast false blk.ops args.reverse slots w with
      | .br nb idxs, some (e', s', w') =>
        runShuffleBlocksFast fn bs nb (idxs.map (sEnvGetFast e')) s' w'
      | _, _ => none

private theorem runShuffleBlocksFast_eq (fn : V4Fn) : ∀ bs b args slots w,
    runShuffleBlocksFast fn bs b args slots w = runShuffleBlocks fn bs b args slots w
  | [], _, _, _, _ => rfl
  | b0 :: bs, b, args, slots, w => by
      dsimp only [runShuffleBlocksFast, runShuffleBlocks]
      have hB : (!Nat.beq b0 b) = (b0 != b) := rfl
      rw [hB]; split
      · rfl
      · cases fn.blocks[b0]? with
        | none => rfl
        | some blk =>
          dsimp only [stepSOps]; rw [stepSOpsWithFast_eq]
          cases blk.term <;> try rfl
          rename_i nb idxs
          cases stepSOpsWith false blk.ops args.reverse slots w with
          | none => rfl
          | some r =>
            dsimp only
            have hM : idxs.map (sEnvGetFast r.1) = idxs.map (sEnvGet r.1) :=
              List.map_congr_left fun v _ => sEnvGetFast_eq r.1 v
            rw [hM]; exact runShuffleBlocksFast_eq fn bs nb _ r.2.1 r.2.2

private def checkKeccakInArgFast (inLane0 inLane1 : Nat → SWord) (i : Nat)
    (ks : KeccakNeonPermute.KParamDesc) (sv : SVal) : Bool :=
  match ks with
  | .rcOff => sValBeq sv (.w64 (.c64 0#64))
  | .rcBase => sValBeq sv (.w64 .rcBase)
  | .lane j => Nat.blt j 25 && sValBeq sv (.v128 (inLane0 j) (inLane1 j))
  | .pass k => Nat.beq k i
  | .abOff _ => false

private theorem checkKeccakInArgFast_eq (inLane0 inLane1 : Nat → SWord) (i : Nat)
    (ks : KeccakNeonPermute.KParamDesc) (sv : SVal) :
    checkKeccakInArgFast inLane0 inLane1 i ks sv = checkKeccakInArg inLane0 inLane1 i ks sv := by
  cases ks with
  | rcOff | rcBase | abOff _ => simp [checkKeccakInArgFast, checkKeccakInArg, sValBeq_eq_beq]
  | lane j =>
    dsimp only [checkKeccakInArgFast, checkKeccakInArg]
    rw [sValBeq_eq_beq]
    exact Bool.eq_iff_iff.mpr (by simp [Nat.blt_eq])
  | pass k =>
    dsimp only [checkKeccakInArgFast, checkKeccakInArg]
    exact Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq])

private def checkKeccakInArgsFast (inLane0 inLane1 : Nat → SWord) :
    Nat → List KeccakNeonPermute.KParamDesc → List SVal → Bool
  | _, [], [] => true
  | i, ks :: krs, sv :: svs =>
    checkKeccakInArgFast inLane0 inLane1 i ks sv && checkKeccakInArgsFast inLane0 inLane1 (i + 1) krs svs
  | _, _, _ => false

private theorem checkKeccakInArgsFast_eq (inLane0 inLane1 : Nat → SWord) : ∀ i kss svs,
    checkKeccakInArgsFast inLane0 inLane1 i kss svs = checkKeccakInArgs inLane0 inLane1 i kss svs
  | _, [], [] | _, [], _ :: _ | _, _ :: _, [] => rfl
  | i, ks :: krs, sv :: svs => by
      dsimp only [checkKeccakInArgsFast, checkKeccakInArgs]
      rw [checkKeccakInArgFast_eq, checkKeccakInArgsFast_eq]

private def applyKeccakOutSlotsFast (st0' st1' : Nat) :
    List (Nat × Nat) → List (Nat × SWord) → List (Nat × SWord)
  | [], acc => acc
  | p :: rest, acc =>
    applyKeccakOutSlotsFast st0' st1' rest (sPut8Fast (sPut8Fast acc p.1 (.lane st0' p.2)) (p.1 + 8) (.lane st1' p.2))

private theorem applyKeccakOutSlotsFast_eq (st0' st1' : Nat) : ∀ outSlots acc,
    applyKeccakOutSlotsFast st0' st1' outSlots acc =
      outSlots.foldl (fun acc p => sPut8 (sPut8 acc p.1 (.lane st0' p.2)) (p.1 + 8) (.lane st1' p.2)) acc
  | [], _ => rfl
  | p :: rest, acc => by
      dsimp only [applyKeccakOutSlotsFast, List.foldl]
      rw [sPut8Fast_eq, sPut8Fast_eq]
      exact applyKeccakOutSlotsFast_eq st0' st1' rest _

private def applyKeccakStepFast (sp : KeccakLoopSpec) (inLane0 inLane1 : Nat → SWord)
    (st0' st1' : Nat) (inArgs : List SVal) (slots : List (Nat × SWord)) :
    Option (List SVal × List (Nat × SWord)) :=
  if !checkKeccakInArgsFast inLane0 inLane1 0 sp.inArgs inArgs then none
  else if !sp.inSlots.all (fun p =>
      Nat.beq (p.1 % 16) 0 && Nat.ble (p.1 + 16) 29968 && Nat.blt p.2 25 &&
      optSWordBeq (MlKemV5BufSim.lookupNat slots p.1) (some (inLane0 p.2)) &&
      optSWordBeq (MlKemV5BufSim.lookupNat slots (p.1 + 8)) (some (inLane1 p.2))) then none
  else if !sp.outSlots.all (fun p => Nat.beq (p.1 % 16) 0 && Nat.ble (p.1 + 16) 29968 && Nat.blt p.2 25) then none
  else
    match sp.exitArgs.mapM (mapKeccakExitArg inArgs st0' st1') with
    | none => none
    | some outArgs =>
      let kept := slots.filter fun p => !sp.written.any fun w => Nat.ble w p.1 && Nat.blt p.1 (w + 16)
      some (outArgs, applyKeccakOutSlotsFast st0' st1' sp.outSlots kept)

private theorem applyKeccakStepFast_eq (sp : KeccakLoopSpec) (inLane0 inLane1 : Nat → SWord)
    (st0' st1' : Nat) (inArgs : List SVal) (slots : List (Nat × SWord)) :
    applyKeccakStepFast sp inLane0 inLane1 st0' st1' inArgs slots =
      applyKeccakStep sp inLane0 inLane1 st0' st1' inArgs slots := by
  unfold applyKeccakStepFast applyKeccakStep
  rw [checkKeccakInArgsFast_eq]
  have hIn : (fun p : Nat × Nat =>
      Nat.beq (p.1 % 16) 0 && Nat.ble (p.1 + 16) 29968 && Nat.blt p.2 25 &&
      optSWordBeq (MlKemV5BufSim.lookupNat slots p.1) (some (inLane0 p.2)) &&
      optSWordBeq (MlKemV5BufSim.lookupNat slots (p.1 + 8)) (some (inLane1 p.2))) =
      (fun p : Nat × Nat =>
      p.1 % 16 == 0 && decide (p.1 + 16 ≤ 29968) && decide (p.2 < 25) &&
      (MlKemV5BufSim.lookupNat slots p.1 == some (inLane0 p.2)) &&
      (MlKemV5BufSim.lookupNat slots (p.1 + 8) == some (inLane1 p.2))) := by
    funext p; exact Bool.eq_iff_iff.mpr (by simp [optSWordBeq_eq_beq, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq])
  have hOut : (fun p : Nat × Nat => Nat.beq (p.1 % 16) 0 && Nat.ble (p.1 + 16) 29968 && Nat.blt p.2 25) =
      (fun p : Nat × Nat => p.1 % 16 == 0 && decide (p.1 + 16 ≤ 29968) && decide (p.2 < 25)) := by
    funext p; exact Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq, Nat.ble_eq, Nat.blt_eq])
  have hWr : (fun p : Nat × SWord => !sp.written.any fun w => Nat.ble w p.1 && Nat.blt p.1 (w + 16)) =
      (fun p : Nat × SWord => !sp.written.any fun w => decide (w ≤ p.1) && decide (p.1 < w + 16)) :=
    funext fun p => congrArg Bool.not (congrArg (List.any sp.written)
      (funext fun w => Bool.eq_iff_iff.mpr (by simp [Nat.ble_eq, Nat.blt_eq])))
  rw [hIn, hOut]
  split; · rfl
  split; · rfl
  split; · rfl
  cases sp.exitArgs.mapM (mapKeccakExitArg inArgs st0' st1') with
  | none => rfl
  | some outArgs =>
      dsimp only; rw [applyKeccakOutSlotsFast_eq, hWr]

private def runSqueezeStagesFast (fn : V4Fn) : List SqueezeStage → BlockId → List SVal → List (Nat × SWord) →
    Option (BlockId × List SVal × List (Nat × SWord))
  | [], b, args, slots => some (b, args, slots)
  | .shuffle bs :: rest, b, args, slots =>
    match runShuffleBlocksFast fn bs b args slots [] with
    | some (b', args', slots', w) =>
      if w.all disjointPhase1A8 then runSqueezeStagesFast fn rest b' args' slots' else none
    | none => none
  | .keccak sp in0 in1 o0 o1 :: rest, b, args, slots =>
    if Nat.beq b sp.b0 && sp.written.all (fun w => Nat.beq (w % 16) 0 && Nat.ble 464 w) then
      match applyKeccakStepFast sp in0 in1 o0 o1 args slots with
      | some (args', slots') => runSqueezeStagesFast fn rest sp.bExit args' slots'
      | none => none
    else none

private theorem runSqueezeStagesFast_eq (fn : V4Fn) : ∀ stages b args slots,
    runSqueezeStagesFast fn stages b args slots = runSqueezeStages fn stages b args slots
  | [], _, _, _ => rfl
  | .shuffle bs :: rest, b, args, slots => by
      dsimp only [runSqueezeStagesFast, runSqueezeStages]
      rw [runShuffleBlocksFast_eq]
      cases runShuffleBlocks fn bs b args slots [] with
      | none => rfl
      | some r => dsimp only; split <;> [exact runSqueezeStagesFast_eq fn rest _ _ _; rfl]
  | .keccak sp in0 in1 o0 o1 :: rest, b, args, slots => by
      dsimp only [runSqueezeStagesFast, runSqueezeStages]
      have hC : (Nat.beq b sp.b0 && sp.written.all (fun w => Nat.beq (w % 16) 0 && Nat.ble 464 w)) =
          (b == sp.b0 && sp.written.all (fun w => w % 16 == 0 && decide (464 ≤ w))) :=
        congrArg (Nat.beq b sp.b0 && ·) (congrArg (List.all sp.written)
          (funext fun w => Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq, Nat.ble_eq])))
      rw [hC]; split
      · rw [applyKeccakStepFast_eq]
        cases applyKeccakStep sp in0 in1 o0 o1 args slots with
        | none => rfl
        | some r => exact runSqueezeStagesFast_eq fn rest _ _ _
      · rfl

private def checkSqueezeOutSlotsFast (st0 st1 st2 : Nat) (l2 : List (Nat × Nat)) (slots : List (Nat × SWord)) : Bool :=
  lanes01Slots.all (fun p =>
    optSWordBeq (MlKemV5BufSim.lookupNat slots p.1) (some (.lane st0 p.2)) &&
    optSWordBeq (MlKemV5BufSim.lookupNat slots (p.1 + 8)) (some (.lane st1 p.2))) &&
  l2.all (fun p =>
    optSWordBeq (MlKemV5BufSim.lookupNat slots p.1) (some (.lane st2 p.2)) &&
    optSWordBeq (MlKemV5BufSim.lookupNat slots (p.1 + 8)) (some (.lane st2 p.2)))

private theorem checkSqueezeOutSlotsFast_eq (st0 st1 st2 : Nat) (l2 : List (Nat × Nat)) (slots : List (Nat × SWord)) :
    checkSqueezeOutSlotsFast st0 st1 st2 l2 slots = checkSqueezeOutSlots st0 st1 st2 l2 slots := by
  unfold checkSqueezeOutSlotsFast checkSqueezeOutSlots
  congr 1 <;> (congr 1; funext p; simp [optSWordBeq_eq_beq])

private def checkInitShakeWordsFast (slots : List (Nat × SWord)) : Bool :=
  (List.range 3).all fun r =>
    (List.range 3).all fun blk =>
      (List.range 21).all fun j =>
        optSWordBeq (MlKemV5BufSim.lookupNat slots (10032 + 504 * r + 168 * blk + 8 * j))
          (some (.lane (3 + 3 * blk + r) j))

private theorem checkInitShakeWordsFast_eq (slots : List (Nat × SWord)) :
    checkInitShakeWordsFast slots = checkInitShakeWords slots := by
  unfold checkInitShakeWordsFast checkInitShakeWords
  congr 1; funext r; congr 1; funext blk; congr 1; funext j; exact optSWordBeq_eq_beq _ _

private def checkExtraShakeWordsFast (slots : List (Nat × SWord)) : Bool :=
  (List.range 3).all fun r =>
    (List.range 21).all fun j =>
      optSWordBeq (MlKemV5BufSim.lookupNat slots (27888 + 168 * r + 8 * j))
        (some (.lane (3 + r) j))

private theorem checkExtraShakeWordsFast_eq (slots : List (Nat × SWord)) :
    checkExtraShakeWordsFast slots = checkExtraShakeWords slots := by
  unfold checkExtraShakeWordsFast checkExtraShakeWords
  congr 1; funext r; congr 1; funext j; exact optSWordBeq_eq_beq _ _

private def checkInitSqueezeFnFast (fn : V4Fn) : Bool :=
  match fn.blocks[4]? with
  | some b4 =>
    match b4.ops[17]?, b4.term with
    | some (.call 0 1 [9, 5, 3]), .br 5 b5Idxs =>
      match stepSOpsWithFast false (b4.ops.take 17) b4ArgsSym.reverse phase1AInitSlots [] with
      | some (ePre, sPre, wPre) =>
        sValBeq (sEnvGetFast ePre 9) (.w64 (.ptr 17424)) && sValBeq (sEnvGetFast ePre 5) (.w64 (.c64 0#64)) &&
        sValBeq (sEnvGetFast ePre 3) (.w64 (.c64 0x660#64)) && wPre.all disjointPhase1A8 &&
        sPre.all (fun p => Nat.ble (p.1 + 8) 17424 || Nat.ble 19056 p.1) &&
        match stepSOpsWithFast false (b4.ops.drop 18) (.w64 (.ptr 17424) :: ePre) sPre [] with
        | some (ePost, s5, wPost) =>
          wPost.all disjointPhase1A8 &&
            match runSqueezeStagesFast fn initSqueezeStages 5 (b5Idxs.map (sEnvGetFast ePost)) s5 with
            | some (41, a41, s41) =>
              sValListBeq a41 (b41ArgsSym 9 10 11) && checkInitShakeWordsFast s41 &&
              checkSqueezeOutSlotsFast 9 10 11 lanes2NonArgSlots s41 &&
              optSWordBeq (MlKemV5BufSim.lookupNat s41 29072) (some (.c64 0#64)) &&
              optSWordBeq (MlKemV5BufSim.lookupNat s41 29080) (some (.c64 0#64)) &&
              optSWordBeq (MlKemV5BufSim.lookupNat s41 29088) (some (.c64 0#64)) &&
              optSWordBeq (MlKemV5BufSim.lookupNat s41 2112) (some (.lane 11 23)) &&
              optSWordBeq (MlKemV5BufSim.lookupNat s41 2120) (some (.lane 11 23))
            | _ => false
        | none => false
      | none => false
    | _, _ => false
  | none => false

private theorem checkInitSqueezeFnFast_eq (fn : V4Fn) : checkInitSqueezeFnFast fn = checkInitSqueezeFn fn := by
  unfold checkInitSqueezeFnFast checkInitSqueezeFn
  cases fn.blocks[4]? with | none => rfl | some b4 =>
  dsimp only [stepSOps]
  split
  · rename_i b5Idxs _ _
    rw [stepSOpsWithFast_eq]
    cases stepSOpsWith false (b4.ops.take 17) b4ArgsSym.reverse phase1AInitSlots [] with
    | none => rfl
    | some rPre =>
      rcases rPre with ⟨ePre, sPre, wPre⟩; dsimp only
      rw [sEnvGetFast_eq, sEnvGetFast_eq, sEnvGetFast_eq, sValBeq_eq_beq, sValBeq_eq_beq, sValBeq_eq_beq]
      have hSP : (fun p : Nat × SWord => Nat.ble (p.1 + 8) 17424 || Nat.ble 19056 p.1) =
          (fun p : Nat × SWord => decide (p.1 + 8 ≤ 17424) || decide (19056 ≤ p.1)) := by
        funext p; exact Bool.eq_iff_iff.mpr (by simp [Nat.ble_eq])
      rw [hSP, stepSOpsWithFast_eq]
      cases stepSOpsWith false (b4.ops.drop 18) (.w64 (.ptr 17424) :: ePre) sPre [] with
      | none => rfl
      | some rPost =>
        rcases rPost with ⟨ePost, s5, wPost⟩; dsimp only
        rw [runSqueezeStagesFast_eq]
        have hM : b5Idxs.map (sEnvGetFast ePost) = b5Idxs.map (sEnvGet ePost) :=
          List.map_congr_left fun v _ => sEnvGetFast_eq ePost v
        rw [hM]
        cases runSqueezeStages fn initSqueezeStages 5 (b5Idxs.map (sEnvGet ePost)) s5 with
        | none => rfl
        | some rRun =>
          rcases rRun with ⟨bidEnd, a41, s41⟩
          by_cases hBid : bidEnd = 41
          · subst hBid
            simp only [sValListBeq_eq_beq, checkInitShakeWordsFast_eq, checkSqueezeOutSlotsFast_eq, optSWordBeq_eq_beq]
          · split
            · rename_i a' s' hEq; cases hEq; exact absurd rfl hBid
            · rfl
  · rfl

private def checkExtraSqueezeFnFast (fn : V4Fn) : Bool :=
  match runSqueezeStagesFast fn extraSqueezeStages 84 (b84ArgsSym 0 1 2) b84InitSlots with
  | some (98, a98, s98) =>
    sValListBeq a98 (b98ArgsSym 5) && checkExtraShakeWordsFast s98 &&
    checkSqueezeOutSlotsFast 3 4 5 lanes2AtB98 s98 &&
    optSWordBeq (MlKemV5BufSim.lookupNat s98 29072) (some (.any 0)) &&
    optSWordBeq (MlKemV5BufSim.lookupNat s98 29080) (some (.any 1)) &&
    optSWordBeq (MlKemV5BufSim.lookupNat s98 29088) (some (.any 2))
  | _ => false

private theorem checkExtraSqueezeFnFast_eq (fn : V4Fn) : checkExtraSqueezeFnFast fn = checkExtraSqueezeFn fn := by
  unfold checkExtraSqueezeFnFast checkExtraSqueezeFn
  rw [runSqueezeStagesFast_eq]
  cases runSqueezeStages fn extraSqueezeStages 84 (b84ArgsSym 0 1 2) b84InitSlots with
  | none => rfl
  | some r =>
    rcases r with ⟨bidEnd, a98, s98⟩
    by_cases hBid : bidEnd = 98
    · subst hBid
      simp only [sValListBeq_eq_beq, checkExtraShakeWordsFast_eq, checkSqueezeOutSlotsFast_eq, optSWordBeq_eq_beq]
    · split
      · rename_i a' s' hEq; cases hEq; exact absurd rfl hBid
      · rfl

private def sSlotsListBeq : List (Nat × SWord) → List (Nat × SWord) → Bool
  | [], [] => true
  | (k1, w1) :: r1, (k2, w2) :: r2 => Nat.beq k1 k2 && sWordBeq w1 w2 && sSlotsListBeq r1 r2
  | _, _ => false

private theorem sSlotsListBeq_eq : ∀ xs ys : List (Nat × SWord), sSlotsListBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (k1, w1) :: r1, (k2, w2) :: r2, h => by
      simp only [sSlotsListBeq, Bool.and_eq_true, Nat.beq_eq, sWordBeq_eq_beq, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hr⟩
      rw [sSlotsListBeq_eq r1 r2 hr]

private theorem runSqueezeStages_append (fn : V4Fn) : ∀ s1 s2 b a sl b1 a1 sl1,
    runSqueezeStages fn s1 b a sl = some (b1, a1, sl1) →
    runSqueezeStages fn (s1 ++ s2) b a sl = runSqueezeStages fn s2 b1 a1 sl1
  | [], _, _, _, _, _, _, _, h => by cases h; rfl
  | .shuffle bs :: rest, s2, b, a, sl, b1, a1, sl1, h => by
      dsimp only [List.cons_append, runSqueezeStages] at h ⊢
      cases hR : runShuffleBlocks fn bs b a sl [] with
      | none => rw [hR] at h; cases h
      | some r =>
        rw [hR] at h; dsimp only at h ⊢
        split at h
        · rename_i hW; simp only [hW, ↓reduceIte]; exact runSqueezeStages_append fn rest s2 r.1 r.2.1 r.2.2.1 b1 a1 sl1 h
        · cases h
  | .keccak sp in0 in1 o0 o1 :: rest, s2, b, a, sl, b1, a1, sl1, h => by
      dsimp only [List.cons_append, runSqueezeStages] at h ⊢
      split at h
      · rename_i hC; simp only [hC, ↓reduceIte]
        cases hK : applyKeccakStep sp in0 in1 o0 o1 a sl with
        | none => rw [hK] at h; cases h
        | some r => rw [hK] at h; exact runSqueezeStages_append fn rest s2 sp.bExit r.1 r.2 b1 a1 sl1 h
      · cases h

private def checkStageChunkFast (fn : V4Fn) (st : List SqueezeStage)
    (b0 : BlockId) (a0 : List SVal) (sl0 : List (Nat × SWord))
    (b1 : BlockId) (a1 : List SVal) (sl1 : List (Nat × SWord)) : Bool :=
  match runSqueezeStagesFast fn st b0 a0 sl0 with
  | some (b', a', sl') => Nat.beq b' b1 && sValListBeq a' a1 && sSlotsListBeq sl' sl1
  | none => false

private theorem runSqueezeStages_of_chunk {fn : V4Fn} {st : List SqueezeStage}
    {b0 b1 : BlockId} {a0 a1 : List SVal} {sl0 sl1 : List (Nat × SWord)}
    (h : checkStageChunkFast fn st b0 a0 sl0 b1 a1 sl1 = true) :
    runSqueezeStages fn st b0 a0 sl0 = some (b1, a1, sl1) := by
  unfold checkStageChunkFast at h; rw [runSqueezeStagesFast_eq] at h
  cases hR : runSqueezeStages fn st b0 a0 sl0 with
  | none => rw [hR] at h; cases h
  | some p =>
    rcases p with ⟨b', a', sl'⟩; rw [hR] at h
    simp only [Bool.and_eq_true, Nat.beq_eq, sValListBeq_eq_beq, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, hSl⟩
    rw [sSlotsListBeq_eq _ _ hSl]

private def checkInitPreFast (fn : V4Fn) (a0 : List SVal) (sl0 : List (Nat × SWord)) : Bool :=
  match fn.blocks[4]? with
  | some b4 =>
    match b4.ops[17]?, b4.term with
    | some (.call 0 1 [9, 5, 3]), .br 5 b5Idxs =>
      match stepSOpsWithFast false (b4.ops.take 17) b4ArgsSym.reverse phase1AInitSlots [] with
      | some (ePre, sPre, wPre) =>
        sValBeq (sEnvGetFast ePre 9) (.w64 (.ptr 17424)) && sValBeq (sEnvGetFast ePre 5) (.w64 (.c64 0#64)) &&
        sValBeq (sEnvGetFast ePre 3) (.w64 (.c64 0x660#64)) && wPre.all disjointPhase1A8 &&
        sPre.all (fun p => Nat.ble (p.1 + 8) 17424 || Nat.ble 19056 p.1) &&
        match stepSOpsWithFast false (b4.ops.drop 18) (.w64 (.ptr 17424) :: ePre) sPre [] with
        | some (ePost, s5, wPost) =>
          wPost.all disjointPhase1A8 && sValListBeq (b5Idxs.map (sEnvGetFast ePost)) a0 && sSlotsListBeq s5 sl0
        | none => false
      | none => false
    | _, _ => false
  | none => false

private def checkInitTailFast (fn : V4Fn) (st : List SqueezeStage)
    (b0 : BlockId) (a0 : List SVal) (sl0 : List (Nat × SWord)) : Bool :=
  match runSqueezeStagesFast fn st b0 a0 sl0 with
  | some (41, a41, s41) =>
    sValListBeq a41 (b41ArgsSym 9 10 11) && checkInitShakeWordsFast s41 &&
    checkSqueezeOutSlotsFast 9 10 11 lanes2NonArgSlots s41 &&
    optSWordBeq (MlKemV5BufSim.lookupNat s41 29072) (some (.c64 0#64)) &&
    optSWordBeq (MlKemV5BufSim.lookupNat s41 29080) (some (.c64 0#64)) &&
    optSWordBeq (MlKemV5BufSim.lookupNat s41 29088) (some (.c64 0#64)) &&
    optSWordBeq (MlKemV5BufSim.lookupNat s41 2112) (some (.lane 11 23)) &&
    optSWordBeq (MlKemV5BufSim.lookupNat s41 2120) (some (.lane 11 23))
  | _ => false

private theorem checkInitSqueezeFn_of_pre_and_tail (fn : V4Fn) (a0 : List SVal) (sl0 : List (Nat × SWord))
    (hPre : checkInitPreFast fn a0 sl0 = true)
    (hTail : checkInitTailFast fn initSqueezeStages 5 a0 sl0 = true) :
    checkInitSqueezeFn fn = true := by
  rw [← checkInitSqueezeFnFast_eq]
  unfold checkInitPreFast at hPre; unfold checkInitSqueezeFnFast
  cases hB4 : fn.blocks[4]? with | none => rw [hB4] at hPre; cases hPre | some b4 =>
  rw [hB4] at hPre; dsimp only at hPre ⊢
  revert hPre; split
  · intro hPre
    cases hS1 : stepSOpsWithFast false (b4.ops.take 17) b4ArgsSym.reverse phase1AInitSlots [] with
    | none => rw [hS1] at hPre; cases hPre
    | some rPre =>
      rcases rPre with ⟨ePre, sPre, wPre⟩; rw [hS1] at hPre; dsimp only at hPre ⊢
      simp only [Bool.and_eq_true] at hPre
      rcases hPre with ⟨hCPre, hDrop⟩
      cases hS2 : stepSOpsWithFast false (b4.ops.drop 18) (.w64 (.ptr 17424) :: ePre) sPre [] with
      | none => rw [hS2] at hDrop; cases hDrop
      | some rPost =>
        rcases rPost with ⟨ePost, s5, wPost⟩; rw [hS2] at hDrop; dsimp only at hDrop ⊢
        simp only [Bool.and_eq_true, sValListBeq_eq_beq, beq_iff_eq] at hDrop
        rcases hDrop with ⟨⟨hWPost, hA0⟩, hSl0⟩
        have hSlEq := sSlotsListBeq_eq _ _ hSl0
        simp only [hCPre, Bool.true_and, hWPost, hA0, hSlEq]
        exact hTail
  · intro hPre; exact hPre

private theorem checkInitTailFast_prepend {fn : V4Fn} {s1 s2 : List SqueezeStage}
    {b0 b1 : BlockId} {a0 a1 : List SVal} {sl0 sl1 : List (Nat × SWord)}
    (hChunk : checkStageChunkFast fn s1 b0 a0 sl0 b1 a1 sl1 = true)
    (hTail : checkInitTailFast fn s2 b1 a1 sl1 = true) :
    checkInitTailFast fn (s1 ++ s2) b0 a0 sl0 = true := by
  unfold checkInitTailFast at hTail ⊢
  rw [runSqueezeStagesFast_eq] at hTail ⊢
  rw [runSqueezeStages_append fn s1 s2 b0 a0 sl0 b1 a1 sl1 (runSqueezeStages_of_chunk hChunk)]
  exact hTail

private def initSqA0 : List SVal := [.w64 (.c64 0#64), .w64 (.ptr 27899), .w64 (.ptr 28152), .w64 (.c64 544#64), .w64 (.c64 256#64), .w64 (.ptr 27888), .w64 (.ptr 30032), .w64 (.ptr 29072), .w64 (.colVal), .w64 (.ptr 17424), .w64 (.ptr 8464), .w64 (.rcBase), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.rhoW 2) (.rhoW 2), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.rhoW 0) (.rhoW 0), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.rhoW 1) (.rhoW 1), .v128 (.c64 0#64) (.c64 0#64), .v128 (.fneg64 (.c64 0#64)) (.fneg64 (.c64 0#64)), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64)]
private def initSqSl0 : List (Nat × SWord) := [(2216, .bsl (.cst16 6) (.insB0 (.c64 0#64) (.colVal)) (.cst16 4)), (2208, .bsl (.cst16 6) (.insB0 (.c64 0#64) (.colVal)) (.c64 8725857424048159#64)), (1656, .rhoW 3), (1648, .rhoW 3), (2232, .c64 0#64), (2224, .insB0 (.c64 0#64) (.colVal)), (29080, .c64 0#64), (29072, .c64 0#64), (29088, .c64 0#64), (56, .ptr 3792), (64, .ptr 17440), (72, .ptr 28152), (136, .ptr 27899), (144, .ptr 10043), (152, .ptr 11336), (160, .ptr 10296), (80, .cst16 0), (88, .cst16 1), (96, .cst16 2), (104, .cst16 3), (112, .cst16 4), (120, .cst16 5), (384, .cst16 6), (392, .cst16 7), (400, .rhoW 3), (408, .rhoW 3), (416, .rhoW 2), (424, .rhoW 2), (432, .rhoW 1), (440, .rhoW 1), (448, .rhoW 0), (456, .rhoW 0)]
private def initSqA2 : List SVal := [.w64 (.c64 0#64), .w64 (.ptr 27899), .w64 (.ptr 28152), .w64 (.c64 544#64), .w64 (.c64 256#64), .w64 (.ptr 27888), .w64 (.ptr 30032), .w64 (.ptr 29072), .w64 (.colVal), .w64 (.ptr 17424), .w64 (.ptr 8464), .w64 (.rcBase), .v128 (.bsl (.cst16 7) (.c64 0#64) (.cst16 3)) (.bsl (.cst16 7) (.c64 0#64) (.cst16 3)), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.rhoW 0) (.rhoW 0), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.fneg64 (.c64 0#64)) (.fneg64 (.c64 0#64)), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.rhoW 2) (.rhoW 2), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.rhoW 1) (.rhoW 1), .v128 (.c64 0#64) (.c64 0#64), .v128 (.c64 0#64) (.c64 0#64), .v128 (.rhoW 3) (.rhoW 3), .v128 (.c64 0#64) (.c64 0#64)]
private def initSqSl2 : List (Nat × SWord) := [(2136, .lane 4 24), (2128, .lane 3 24), (1640, .lane 4 9), (1632, .lane 3 9), (1064, .lane 4 18), (1056, .lane 3 18), (1048, .lane 4 7), (1040, .lane 3 7), (2232, .bsl (.cst16 6) (.insB0 (.c64 0#64) (.colVal)) (.cst16 2)), (2224, .bsl (.cst16 6) (.insB0 (.c64 0#64) (.colVal)) (.cst16 2)), (2200, .lane 4 23), (2192, .lane 3 23), (1672, .lane 4 19), (1664, .lane 3 19), (1880, .lane 4 22), (1872, .lane 3 22), (1256, .lane 4 21), (1248, .lane 3 21), (1688, .lane 4 14), (1680, .lane 3 14), (952, .lane 4 13), (944, .lane 3 13), (1624, .lane 4 8), (1616, .lane 3 8), (1528, .c64 0#64), (1520, .c64 0#64), (1032, .lane 4 2), (1024, .lane 3 2), (1016, .lane 4 17), (1008, .lane 3 17), (1000, .lane 4 11), (992, .lane 3 11), (984, .lane 4 6), (976, .lane 3 6), (968, .lane 4 5), (960, .lane 3 5), (936, .lane 4 12), (928, .lane 3 12), (920, .lane 4 16), (912, .lane 3 16), (904, .lane 4 15), (896, .lane 3 15), (888, .lane 4 20), (880, .lane 3 20), (872, .lane 4 10), (864, .lane 3 10), (856, .lane 4 0), (848, .lane 3 0), (2216, .lane 4 4), (2208, .lane 3 4), (1656, .lane 4 3), (1648, .lane 3 3), (1608, .lane 4 1), (1600, .lane 3 1), (29080, .c64 0#64), (29072, .c64 0#64), (29088, .c64 0#64), (56, .ptr 3792), (64, .ptr 17440), (72, .ptr 28152), (136, .ptr 27899), (144, .ptr 10043), (152, .ptr 11336), (160, .ptr 10296), (80, .cst16 0), (88, .cst16 1), (96, .cst16 2), (104, .cst16 3), (112, .cst16 4), (120, .cst16 5), (384, .cst16 6), (392, .cst16 7), (400, .rhoW 3), (408, .rhoW 3), (416, .rhoW 2), (424, .rhoW 2), (432, .rhoW 1), (440, .rhoW 1), (448, .rhoW 0), (456, .rhoW 0)]
private def initSqA4 : List SVal := [.w64 (.c64 0#64), .w64 (.ptr 27899), .w64 (.ptr 28152), .w64 (.c64 544#64), .w64 (.c64 256#64), .w64 (.ptr 27888), .w64 (.ptr 30032), .w64 (.ptr 29072), .w64 (.colVal), .w64 (.ptr 17424), .w64 (.ptr 8464), .w64 (.rcBase), .v128 (.lane 3 10) (.lane 4 10), .v128 (.lane 3 13) (.lane 4 13), .v128 (.lane 3 18) (.lane 4 18), .v128 (.lane 3 11) (.lane 4 11), .v128 (.lane 3 6) (.lane 4 6), .v128 (.lane 3 14) (.lane 4 14), .v128 (.lane 3 7) (.lane 4 7), .v128 (.lane 3 9) (.lane 4 9), .v128 (.lane 3 20) (.lane 4 20), .v128 (.lane 3 22) (.lane 4 22), .v128 (.lane 3 24) (.lane 4 24), .v128 (.lane 3 21) (.lane 4 21), .v128 (.lane 3 16) (.lane 4 16), .v128 (.lane 3 17) (.lane 4 17), .v128 (.lane 3 12) (.lane 4 12), .v128 (.lane 3 15) (.lane 4 15), .v128 (.lane 3 1) (.lane 4 1), .v128 (.lane 3 2) (.lane 4 2), .v128 (.lane 3 19) (.lane 4 19), .v128 (.lane 3 23) (.lane 4 23), .v128 (.lane 3 5) (.lane 4 5), .v128 (.lane 3 3) (.lane 4 3), .v128 (.lane 3 0) (.lane 4 0)]
private def initSqSl4 : List (Nat × SWord) := [(11344, .c64 0#64), (11336, .c64 0#64), (11536, .c64 0#64), (11528, .c64 0#64), (11520, .c64 0#64), (11512, .c64 0#64), (11504, .c64 0#64), (11496, .c64 0#64), (11488, .c64 0#64), (11480, .c64 0#64), (11472, .c64 0#64), (11464, .c64 0#64), (11456, .c64 0#64), (11448, .c64 0#64), (11440, .c64 0#64), (11432, .c64 0#64), (11424, .c64 0#64), (11416, .c64 0#64), (11408, .c64 0#64), (11400, .c64 0#64), (11392, .c64 0#64), (11384, .c64 0#64), (11376, .c64 0#64), (11368, .c64 0#64), (11360, .c64 0#64), (11352, .c64 0#64), (1240, .lane 5 21), (1232, .lane 5 21), (1944, .lane 5 9), (1936, .lane 5 9), (1928, .lane 4 4), (1920, .lane 3 4), (2168, .lane 5 24), (2160, .lane 5 24), (1592, .lane 5 14), (1584, .lane 5 14), (1544, .lane 5 19), (1536, .lane 5 19), (840, .lane 5 3), (832, .lane 5 3), (824, .lane 5 18), (816, .lane 5 18), (744, .lane 5 16), (736, .lane 5 16), (728, .lane 5 10), (720, .lane 5 10), (2120, .lane 5 23), (2112, .lane 5 23), (2024, .lane 5 22), (2016, .lane 5 22), (1576, .lane 5 8), (1568, .lane 5 8), (1560, .lane 5 13), (1552, .lane 5 13), (808, .lane 5 12), (800, .lane 5 12), (792, .lane 5 6), (784, .lane 5 6), (776, .lane 5 11), (768, .lane 5 11), (760, .lane 5 17), (752, .lane 5 17), (1864, .lane 4 8), (1856, .lane 3 8), (712, .lane 5 5), (704, .lane 5 5), (696, .lane 5 15), (688, .lane 5 15), (680, .lane 5 20), (672, .lane 5 20), (664, .lane 5 0), (656, .lane 5 0), (2232, .lane 5 4), (2224, .lane 5 4), (1528, .lane 5 7), (1520, .lane 5 7), (1432, .lane 5 2), (1424, .lane 5 2), (1416, .lane 5 1), (1408, .lane 5 1), (2136, .lane 4 24), (2128, .lane 3 24), (1640, .lane 4 9), (1632, .lane 3 9), (1064, .lane 4 18), (1056, .lane 3 18), (1048, .lane 4 7), (1040, .lane 3 7), (2200, .lane 4 23), (2192, .lane 3 23), (1672, .lane 4 19), (1664, .lane 3 19), (1880, .lane 4 22), (1872, .lane 3 22), (1256, .lane 4 21), (1248, .lane 3 21), (1688, .lane 4 14), (1680, .lane 3 14), (952, .lane 4 13), (944, .lane 3 13), (1624, .lane 4 8), (1616, .lane 3 8), (1032, .lane 4 2), (1024, .lane 3 2), (1016, .lane 4 17), (1008, .lane 3 17), (1000, .lane 4 11), (992, .lane 3 11), (984, .lane 4 6), (976, .lane 3 6), (968, .lane 4 5), (960, .lane 3 5), (936, .lane 4 12), (928, .lane 3 12), (920, .lane 4 16), (912, .lane 3 16), (904, .lane 4 15), (896, .lane 3 15), (888, .lane 4 20), (880, .lane 3 20), (872, .lane 4 10), (864, .lane 3 10), (856, .lane 4 0), (848, .lane 3 0), (2216, .lane 4 4), (2208, .lane 3 4), (1656, .lane 4 3), (1648, .lane 3 3), (1608, .lane 4 1), (1600, .lane 3 1), (29080, .c64 0#64), (29072, .c64 0#64), (29088, .c64 0#64), (56, .ptr 3792), (64, .ptr 17440), (72, .ptr 28152), (136, .ptr 27899), (144, .ptr 10043), (152, .ptr 11336), (160, .ptr 10296), (80, .cst16 0), (88, .cst16 1), (96, .cst16 2), (104, .cst16 3), (112, .cst16 4), (120, .cst16 5), (384, .cst16 6), (392, .cst16 7), (400, .rhoW 3), (408, .rhoW 3), (416, .rhoW 2), (424, .rhoW 2), (432, .rhoW 1), (440, .rhoW 1), (448, .rhoW 0), (456, .rhoW 0)]
private def initSqA6 : List SVal := [.w64 (.c64 0#64), .w64 (.ptr 27899), .w64 (.ptr 28152), .w64 (.c64 544#64), .w64 (.c64 256#64), .w64 (.ptr 27888), .w64 (.ptr 30032), .w64 (.ptr 29072), .w64 (.colVal), .w64 (.ptr 17424), .w64 (.ptr 8464), .w64 (.rcBase), .v128 (.lane 6 10) (.lane 7 10), .v128 (.lane 6 8) (.lane 7 8), .v128 (.lane 6 13) (.lane 7 13), .v128 (.lane 6 15) (.lane 7 15), .v128 (.lane 6 20) (.lane 7 20), .v128 (.lane 6 14) (.lane 7 14), .v128 (.lane 6 4) (.lane 7 4), .v128 (.lane 6 22) (.lane 7 22), .v128 (.lane 6 24) (.lane 7 24), .v128 (.lane 6 9) (.lane 7 9), .v128 (.lane 6 21) (.lane 7 21), .v128 (.lane 6 16) (.lane 7 16), .v128 (.lane 6 11) (.lane 7 11), .v128 (.lane 6 18) (.lane 7 18), .v128 (.lane 6 17) (.lane 7 17), .v128 (.lane 6 12) (.lane 7 12), .v128 (.lane 6 6) (.lane 7 6), .v128 (.lane 6 19) (.lane 7 19), .v128 (.lane 6 23) (.lane 7 23), .v128 (.lane 6 5) (.lane 7 5), .v128 (.lane 6 3) (.lane 7 3), .v128 (.lane 6 0) (.lane 7 0)]
private def initSqSl6 : List (Nat × SWord) := [(472, .lane 7 0), (464, .lane 6 0), (1832, .lane 7 1), (1824, .lane 6 1), (2040, .lane 7 2), (2032, .lane 6 2), (1896, .lane 7 7), (1888, .lane 6 7), (632, .lane 7 3), (624, .lane 6 3), (616, .lane 7 7), (608, .lane 6 7), (1496, .lane 7 9), (1488, .lane 6 9), (1512, .lane 7 14), (1504, .lane 6 14), (648, .lane 7 18), (640, .lane 6 18), (1480, .lane 7 19), (1472, .lane 6 19), (376, .lane 7 20), (368, .lane 6 20), (600, .lane 7 12), (592, .lane 6 12), (584, .lane 7 17), (576, .lane 6 17), (536, .lane 7 6), (528, .lane 6 6), (520, .lane 7 15), (512, .lane 6 15), (568, .lane 7 11), (560, .lane 6 11), (552, .lane 7 16), (544, .lane 6 16), (504, .lane 7 5), (496, .lane 6 5), (488, .lane 7 10), (480, .lane 6 10), (1464, .lane 7 13), (1456, .lane 6 13), (1928, .lane 7 4), (1920, .lane 6 4), (1864, .lane 7 8), (1856, .lane 6 8), (1400, .lane 7 2), (1392, .lane 6 2), (1384, .lane 7 1), (1376, .lane 6 1), (11344, .c64 0#64), (11336, .c64 0#64), (11536, .c64 0#64), (11528, .c64 0#64), (11520, .c64 0#64), (11512, .c64 0#64), (11504, .c64 0#64), (11496, .c64 0#64), (11488, .c64 0#64), (11480, .c64 0#64), (11472, .c64 0#64), (11464, .c64 0#64), (11456, .c64 0#64), (11448, .c64 0#64), (11440, .c64 0#64), (11432, .c64 0#64), (11424, .c64 0#64), (11416, .c64 0#64), (11408, .c64 0#64), (11400, .c64 0#64), (11392, .c64 0#64), (11384, .c64 0#64), (11376, .c64 0#64), (11368, .c64 0#64), (11360, .c64 0#64), (11352, .c64 0#64), (1240, .lane 5 21), (1232, .lane 5 21), (1944, .lane 5 9), (1936, .lane 5 9), (2168, .lane 5 24), (2160, .lane 5 24), (1592, .lane 5 14), (1584, .lane 5 14), (1544, .lane 5 19), (1536, .lane 5 19), (840, .lane 5 3), (832, .lane 5 3), (824, .lane 5 18), (816, .lane 5 18), (744, .lane 5 16), (736, .lane 5 16), (728, .lane 5 10), (720, .lane 5 10), (2120, .lane 5 23), (2112, .lane 5 23), (2024, .lane 5 22), (2016, .lane 5 22), (1576, .lane 5 8), (1568, .lane 5 8), (1560, .lane 5 13), (1552, .lane 5 13), (808, .lane 5 12), (800, .lane 5 12), (792, .lane 5 6), (784, .lane 5 6), (776, .lane 5 11), (768, .lane 5 11), (760, .lane 5 17), (752, .lane 5 17), (712, .lane 5 5), (704, .lane 5 5), (696, .lane 5 15), (688, .lane 5 15), (680, .lane 5 20), (672, .lane 5 20), (664, .lane 5 0), (656, .lane 5 0), (2232, .lane 5 4), (2224, .lane 5 4), (1528, .lane 5 7), (1520, .lane 5 7), (1432, .lane 5 2), (1424, .lane 5 2), (1416, .lane 5 1), (1408, .lane 5 1), (2136, .lane 4 24), (2128, .lane 3 24), (1640, .lane 4 9), (1632, .lane 3 9), (1064, .lane 4 18), (1056, .lane 3 18), (1048, .lane 4 7), (1040, .lane 3 7), (1672, .lane 4 19), (1664, .lane 3 19), (1880, .lane 4 22), (1872, .lane 3 22), (1256, .lane 4 21), (1248, .lane 3 21), (1688, .lane 4 14), (1680, .lane 3 14), (952, .lane 4 13), (944, .lane 3 13), (1624, .lane 4 8), (1616, .lane 3 8), (1032, .lane 4 2), (1024, .lane 3 2), (1016, .lane 4 17), (1008, .lane 3 17), (1000, .lane 4 11), (992, .lane 3 11), (984, .lane 4 6), (976, .lane 3 6), (968, .lane 4 5), (960, .lane 3 5), (936, .lane 4 12), (928, .lane 3 12), (920, .lane 4 16), (912, .lane 3 16), (904, .lane 4 15), (896, .lane 3 15), (888, .lane 4 20), (880, .lane 3 20), (872, .lane 4 10), (864, .lane 3 10), (856, .lane 4 0), (848, .lane 3 0), (2216, .lane 4 4), (2208, .lane 3 4), (1656, .lane 4 3), (1648, .lane 3 3), (1608, .lane 4 1), (1600, .lane 3 1), (29080, .c64 0#64), (29072, .c64 0#64), (29088, .c64 0#64), (56, .ptr 3792), (64, .ptr 17440), (72, .ptr 28152), (136, .ptr 27899), (144, .ptr 10043), (152, .ptr 11336), (160, .ptr 10296), (80, .cst16 0), (88, .cst16 1), (96, .cst16 2), (104, .cst16 3), (112, .cst16 4), (120, .cst16 5), (384, .cst16 6), (392, .cst16 7), (400, .rhoW 3), (408, .rhoW 3), (416, .rhoW 2), (424, .rhoW 2), (432, .rhoW 1), (440, .rhoW 1), (448, .rhoW 0), (456, .rhoW 0)]
private def initSqA8 : List SVal := [.w64 (.c64 0#64), .w64 (.ptr 27899), .w64 (.ptr 28152), .w64 (.c64 544#64), .w64 (.c64 256#64), .w64 (.ptr 27888), .w64 (.ptr 30032), .w64 (.ptr 29072), .w64 (.colVal), .w64 (.ptr 17424), .w64 (.ptr 8464), .w64 (.rcBase), .v128 (.lane 5 2) (.lane 5 2), .v128 (.lane 5 0) (.lane 5 0), .v128 (.lane 5 22) (.lane 5 22), .v128 (.lane 5 10) (.lane 5 10), .v128 (.lane 5 18) (.lane 5 18), .v128 (.lane 5 24) (.lane 5 24), .v128 (.lane 5 8) (.lane 5 8), .v128 (.lane 5 4) (.lane 5 4), .v128 (.lane 5 13) (.lane 5 13), .v128 (.lane 5 19) (.lane 5 19), .v128 (.lane 5 16) (.lane 5 16), .v128 (.lane 5 11) (.lane 5 11), .v128 (.lane 5 5) (.lane 5 5), .v128 (.lane 5 12) (.lane 5 12), .v128 (.lane 5 20) (.lane 5 20), .v128 (.lane 5 1) (.lane 5 1), .v128 (.lane 5 21) (.lane 5 21), .v128 (.lane 5 9) (.lane 5 9), .v128 (.lane 5 15) (.lane 5 15), .v128 (.lane 5 14) (.lane 5 14), .v128 (.lane 5 23) (.lane 5 23), .v128 (.lane 5 6) (.lane 5 6), .v128 (.lane 5 17) (.lane 5 17)]
private def initSqSl8 : List (Nat × SWord) := [(1448, .lane 5 3), (1440, .lane 5 3), (2104, .lane 10 19), (2096, .lane 9 19), (1192, .lane 10 13), (1184, .lane 9 13), (1160, .lane 10 11), (1152, .lane 9 11), (1096, .lane 10 0), (1088, .lane 9 0), (1960, .lane 5 7), (1952, .lane 5 7), (2248, .lane 10 4), (2240, .lane 9 4), (1992, .lane 10 14), (1984, .lane 9 14), (2088, .lane 10 18), (2080, .lane 9 18), (1176, .lane 10 12), (1168, .lane 9 12), (1224, .lane 10 6), (1216, .lane 9 6), (1144, .lane 10 16), (1136, .lane 9 16), (1128, .lane 10 10), (1120, .lane 9 10), (1112, .lane 10 15), (1104, .lane 9 15), (1080, .lane 10 20), (1072, .lane 9 20), (2200, .lane 10 23), (2192, .lane 9 23), (2136, .lane 10 24), (2128, .lane 9 24), (1880, .lane 10 22), (1872, .lane 9 22), (1256, .lane 10 21), (1248, .lane 9 21), (2008, .lane 10 9), (2000, .lane 9 9), (1976, .lane 10 8), (1968, .lane 9 8), (1208, .lane 10 17), (1200, .lane 9 17), (2184, .lane 10 3), (2176, .lane 9 3), (2040, .lane 10 2), (2032, .lane 9 2), (1896, .lane 10 7), (1888, .lane 9 7), (1832, .lane 10 1), (1824, .lane 9 1), (1704, .lane 10 5), (1696, .lane 9 5), (472, .lane 7 0), (464, .lane 6 0), (632, .lane 7 3), (624, .lane 6 3), (616, .lane 7 7), (608, .lane 6 7), (1496, .lane 7 9), (1488, .lane 6 9), (1512, .lane 7 14), (1504, .lane 6 14), (648, .lane 7 18), (640, .lane 6 18), (1480, .lane 7 19), (1472, .lane 6 19), (376, .lane 7 20), (368, .lane 6 20), (600, .lane 7 12), (592, .lane 6 12), (584, .lane 7 17), (576, .lane 6 17), (536, .lane 7 6), (528, .lane 6 6), (520, .lane 7 15), (512, .lane 6 15), (568, .lane 7 11), (560, .lane 6 11), (552, .lane 7 16), (544, .lane 6 16), (504, .lane 7 5), (496, .lane 6 5), (488, .lane 7 10), (480, .lane 6 10), (1464, .lane 7 13), (1456, .lane 6 13), (1928, .lane 7 4), (1920, .lane 6 4), (1864, .lane 7 8), (1856, .lane 6 8), (1400, .lane 7 2), (1392, .lane 6 2), (1384, .lane 7 1), (1376, .lane 6 1), (11344, .c64 0#64), (11336, .c64 0#64), (11536, .c64 0#64), (11528, .c64 0#64), (11520, .c64 0#64), (11512, .c64 0#64), (11504, .c64 0#64), (11496, .c64 0#64), (11488, .c64 0#64), (11480, .c64 0#64), (11472, .c64 0#64), (11464, .c64 0#64), (11456, .c64 0#64), (11448, .c64 0#64), (11440, .c64 0#64), (11432, .c64 0#64), (11424, .c64 0#64), (11416, .c64 0#64), (11408, .c64 0#64), (11400, .c64 0#64), (11392, .c64 0#64), (11384, .c64 0#64), (11376, .c64 0#64), (11368, .c64 0#64), (11360, .c64 0#64), (11352, .c64 0#64), (1240, .lane 5 21), (1232, .lane 5 21), (1944, .lane 5 9), (1936, .lane 5 9), (2168, .lane 5 24), (2160, .lane 5 24), (1592, .lane 5 14), (1584, .lane 5 14), (1544, .lane 5 19), (1536, .lane 5 19), (840, .lane 5 3), (832, .lane 5 3), (824, .lane 5 18), (816, .lane 5 18), (744, .lane 5 16), (736, .lane 5 16), (728, .lane 5 10), (720, .lane 5 10), (2120, .lane 5 23), (2112, .lane 5 23), (2024, .lane 5 22), (2016, .lane 5 22), (1576, .lane 5 8), (1568, .lane 5 8), (1560, .lane 5 13), (1552, .lane 5 13), (808, .lane 5 12), (800, .lane 5 12), (792, .lane 5 6), (784, .lane 5 6), (776, .lane 5 11), (768, .lane 5 11), (760, .lane 5 17), (752, .lane 5 17), (712, .lane 5 5), (704, .lane 5 5), (696, .lane 5 15), (688, .lane 5 15), (680, .lane 5 20), (672, .lane 5 20), (664, .lane 5 0), (656, .lane 5 0), (2232, .lane 5 4), (2224, .lane 5 4), (1528, .lane 5 7), (1520, .lane 5 7), (1432, .lane 5 2), (1424, .lane 5 2), (1416, .lane 5 1), (1408, .lane 5 1), (1640, .lane 4 9), (1632, .lane 3 9), (1064, .lane 4 18), (1056, .lane 3 18), (1048, .lane 4 7), (1040, .lane 3 7), (1672, .lane 4 19), (1664, .lane 3 19), (1688, .lane 4 14), (1680, .lane 3 14), (952, .lane 4 13), (944, .lane 3 13), (1624, .lane 4 8), (1616, .lane 3 8), (1032, .lane 4 2), (1024, .lane 3 2), (1016, .lane 4 17), (1008, .lane 3 17), (1000, .lane 4 11), (992, .lane 3 11), (984, .lane 4 6), (976, .lane 3 6), (968, .lane 4 5), (960, .lane 3 5), (936, .lane 4 12), (928, .lane 3 12), (920, .lane 4 16), (912, .lane 3 16), (904, .lane 4 15), (896, .lane 3 15), (888, .lane 4 20), (880, .lane 3 20), (872, .lane 4 10), (864, .lane 3 10), (856, .lane 4 0), (848, .lane 3 0), (2216, .lane 4 4), (2208, .lane 3 4), (1656, .lane 4 3), (1648, .lane 3 3), (1608, .lane 4 1), (1600, .lane 3 1), (29080, .c64 0#64), (29072, .c64 0#64), (29088, .c64 0#64), (56, .ptr 3792), (64, .ptr 17440), (72, .ptr 28152), (136, .ptr 27899), (144, .ptr 10043), (152, .ptr 11336), (160, .ptr 10296), (80, .cst16 0), (88, .cst16 1), (96, .cst16 2), (104, .cst16 3), (112, .cst16 4), (120, .cst16 5), (384, .cst16 6), (392, .cst16 7), (400, .rhoW 3), (408, .rhoW 3), (416, .rhoW 2), (424, .rhoW 2), (432, .rhoW 1), (440, .rhoW 1), (448, .rhoW 0), (456, .rhoW 0)]
private def initSqA10 : List SVal := [.w64 (.c64 0#64), .w64 (.ptr 27899), .w64 (.ptr 28152), .w64 (.c64 544#64), .w64 (.c64 256#64), .w64 (.ptr 27888), .w64 (.ptr 30032), .w64 (.ptr 29072), .w64 (.colVal), .w64 (.ptr 17424), .w64 (.ptr 8464), .w64 (.rcBase), .v128 (.lane 8 22) (.lane 8 22), .v128 (.lane 8 15) (.lane 8 15), .v128 (.lane 8 8) (.lane 8 8), .v128 (.lane 8 24) (.lane 8 24), .v128 (.lane 8 9) (.lane 8 9), .v128 (.lane 8 0) (.lane 8 0), .v128 (.lane 8 12) (.lane 8 12), .v128 (.lane 8 16) (.lane 8 16), .v128 (.lane 8 21) (.lane 8 21), .v128 (.lane 8 3) (.lane 8 3), .v128 (.lane 8 11) (.lane 8 11), .v128 (.lane 8 20) (.lane 8 20), .v128 (.lane 8 19) (.lane 8 19), .v128 (.lane 8 23) (.lane 8 23), .v128 (.lane 8 17) (.lane 8 17), .v128 (.lane 8 18) (.lane 8 18), .v128 (.lane 8 14) (.lane 8 14)]
private def initSqSl10 : List (Nat × SWord) := [(1768, .lane 8 1), (1760, .lane 8 1), (1800, .lane 8 2), (1792, .lane 8 2), (1784, .lane 8 6), (1776, .lane 8 6), (1816, .lane 8 7), (1808, .lane 8 7), (360, .lane 8 8), (352, .lane 8 8), (1336, .lane 8 9), (1328, .lane 8 9), (1720, .lane 8 10), (1712, .lane 8 10), (296, .lane 8 6), (288, .lane 8 6), (280, .lane 8 16), (272, .lane 8 16), (232, .lane 8 15), (224, .lane 8 15), (216, .lane 8 10), (208, .lane 8 10), (1288, .lane 8 17), (1280, .lane 8 17), (200, .lane 8 0), (192, .lane 8 0), (184, .lane 8 20), (176, .lane 8 20), (1736, .lane 8 5), (1728, .lane 8 5), (312, .lane 8 11), (304, .lane 8 11), (1912, .lane 8 13), (1904, .lane 8 13), (1304, .lane 8 13), (1296, .lane 8 13), (1352, .lane 8 14), (1344, .lane 8 14), (344, .lane 8 18), (336, .lane 8 18), (328, .lane 8 12), (320, .lane 8 12), (264, .lane 8 1), (256, .lane 8 1), (248, .lane 8 5), (240, .lane 8 5), (2152, .lane 8 4), (2144, .lane 8 4), (1368, .lane 8 4), (1360, .lane 8 4), (1320, .lane 8 19), (1312, .lane 8 19), (1960, .lane 8 7), (1952, .lane 8 7), (1448, .lane 8 3), (1440, .lane 8 3), (1272, .lane 8 2), (1264, .lane 8 2), (2104, .lane 10 19), (2096, .lane 9 19), (1192, .lane 10 13), (1184, .lane 9 13), (1160, .lane 10 11), (1152, .lane 9 11), (1096, .lane 10 0), (1088, .lane 9 0), (2248, .lane 10 4), (2240, .lane 9 4), (1992, .lane 10 14), (1984, .lane 9 14), (2088, .lane 10 18), (2080, .lane 9 18), (1176, .lane 10 12), (1168, .lane 9 12), (1224, .lane 10 6), (1216, .lane 9 6), (1144, .lane 10 16), (1136, .lane 9 16), (1128, .lane 10 10), (1120, .lane 9 10), (1112, .lane 10 15), (1104, .lane 9 15), (1080, .lane 10 20), (1072, .lane 9 20), (2200, .lane 10 23), (2192, .lane 9 23), (2136, .lane 10 24), (2128, .lane 9 24), (1880, .lane 10 22), (1872, .lane 9 22), (1256, .lane 10 21), (1248, .lane 9 21), (2008, .lane 10 9), (2000, .lane 9 9), (1976, .lane 10 8), (1968, .lane 9 8), (1208, .lane 10 17), (1200, .lane 9 17), (2184, .lane 10 3), (2176, .lane 9 3), (2040, .lane 10 2), (2032, .lane 9 2), (1896, .lane 10 7), (1888, .lane 9 7), (1832, .lane 10 1), (1824, .lane 9 1), (1704, .lane 10 5), (1696, .lane 9 5), (472, .lane 7 0), (464, .lane 6 0), (632, .lane 7 3), (624, .lane 6 3), (616, .lane 7 7), (608, .lane 6 7), (1496, .lane 7 9), (1488, .lane 6 9), (1512, .lane 7 14), (1504, .lane 6 14), (648, .lane 7 18), (640, .lane 6 18), (1480, .lane 7 19), (1472, .lane 6 19), (376, .lane 7 20), (368, .lane 6 20), (600, .lane 7 12), (592, .lane 6 12), (584, .lane 7 17), (576, .lane 6 17), (536, .lane 7 6), (528, .lane 6 6), (520, .lane 7 15), (512, .lane 6 15), (568, .lane 7 11), (560, .lane 6 11), (552, .lane 7 16), (544, .lane 6 16), (504, .lane 7 5), (496, .lane 6 5), (488, .lane 7 10), (480, .lane 6 10), (1464, .lane 7 13), (1456, .lane 6 13), (1928, .lane 7 4), (1920, .lane 6 4), (1864, .lane 7 8), (1856, .lane 6 8), (1400, .lane 7 2), (1392, .lane 6 2), (1384, .lane 7 1), (1376, .lane 6 1), (11344, .c64 0#64), (11336, .c64 0#64), (11536, .c64 0#64), (11528, .c64 0#64), (11520, .c64 0#64), (11512, .c64 0#64), (11504, .c64 0#64), (11496, .c64 0#64), (11488, .c64 0#64), (11480, .c64 0#64), (11472, .c64 0#64), (11464, .c64 0#64), (11456, .c64 0#64), (11448, .c64 0#64), (11440, .c64 0#64), (11432, .c64 0#64), (11424, .c64 0#64), (11416, .c64 0#64), (11408, .c64 0#64), (11400, .c64 0#64), (11392, .c64 0#64), (11384, .c64 0#64), (11376, .c64 0#64), (11368, .c64 0#64), (11360, .c64 0#64), (11352, .c64 0#64), (1240, .lane 5 21), (1232, .lane 5 21), (1944, .lane 5 9), (1936, .lane 5 9), (1592, .lane 5 14), (1584, .lane 5 14), (1544, .lane 5 19), (1536, .lane 5 19), (840, .lane 5 3), (832, .lane 5 3), (824, .lane 5 18), (816, .lane 5 18), (744, .lane 5 16), (736, .lane 5 16), (728, .lane 5 10), (720, .lane 5 10), (2024, .lane 5 22), (2016, .lane 5 22), (1576, .lane 5 8), (1568, .lane 5 8), (1560, .lane 5 13), (1552, .lane 5 13), (808, .lane 5 12), (800, .lane 5 12), (792, .lane 5 6), (784, .lane 5 6), (776, .lane 5 11), (768, .lane 5 11), (760, .lane 5 17), (752, .lane 5 17), (712, .lane 5 5), (704, .lane 5 5), (696, .lane 5 15), (688, .lane 5 15), (680, .lane 5 20), (672, .lane 5 20), (664, .lane 5 0), (656, .lane 5 0), (2232, .lane 5 4), (2224, .lane 5 4), (1528, .lane 5 7), (1520, .lane 5 7), (1432, .lane 5 2), (1424, .lane 5 2), (1416, .lane 5 1), (1408, .lane 5 1), (1640, .lane 4 9), (1632, .lane 3 9), (1064, .lane 4 18), (1056, .lane 3 18), (1048, .lane 4 7), (1040, .lane 3 7), (1672, .lane 4 19), (1664, .lane 3 19), (1688, .lane 4 14), (1680, .lane 3 14), (952, .lane 4 13), (944, .lane 3 13), (1624, .lane 4 8), (1616, .lane 3 8), (1032, .lane 4 2), (1024, .lane 3 2), (1016, .lane 4 17), (1008, .lane 3 17), (1000, .lane 4 11), (992, .lane 3 11), (984, .lane 4 6), (976, .lane 3 6), (968, .lane 4 5), (960, .lane 3 5), (936, .lane 4 12), (928, .lane 3 12), (920, .lane 4 16), (912, .lane 3 16), (904, .lane 4 15), (896, .lane 3 15), (888, .lane 4 20), (880, .lane 3 20), (872, .lane 4 10), (864, .lane 3 10), (856, .lane 4 0), (848, .lane 3 0), (2216, .lane 4 4), (2208, .lane 3 4), (1656, .lane 4 3), (1648, .lane 3 3), (1608, .lane 4 1), (1600, .lane 3 1), (29080, .c64 0#64), (29072, .c64 0#64), (29088, .c64 0#64), (56, .ptr 3792), (64, .ptr 17440), (72, .ptr 28152), (136, .ptr 27899), (144, .ptr 10043), (152, .ptr 11336), (160, .ptr 10296), (80, .cst16 0), (88, .cst16 1), (96, .cst16 2), (104, .cst16 3), (112, .cst16 4), (120, .cst16 5), (384, .cst16 6), (392, .cst16 7), (400, .rhoW 3), (408, .rhoW 3), (416, .rhoW 2), (424, .rhoW 2), (432, .rhoW 1), (440, .rhoW 1), (448, .rhoW 0), (456, .rhoW 0)]

private theorem initSq_pre_ok : checkInitPreFast mlkemV5GenKp_l1 initSqA0 initSqSl0 = true := by decide +kernel
private theorem initSq_c0_ok :
    checkStageChunkFast mlkemV5GenKp_l1 [.keccak k1Spec (initLane 0) (initLane 1) 3 4, .shuffle [9]]
      5 initSqA0 initSqSl0 10 initSqA2 initSqSl2 = true := by decide +kernel
private theorem initSq_c1_ok :
    checkStageChunkFast mlkemV5GenKp_l1 [.keccak k2Spec (initLane 2) (initLane 2) 5 5, .shuffle [14]]
      10 initSqA2 initSqSl2 15 initSqA4 initSqSl4 = true := by decide +kernel
private theorem initSq_c2_ok :
    checkStageChunkFast mlkemV5GenKp_l1 [.keccak k3Spec (.lane 3) (.lane 4) 6 7, .shuffle [19]]
      15 initSqA4 initSqSl4 20 initSqA6 initSqSl6 = true := by decide +kernel
private theorem initSq_c3_ok :
    checkStageChunkFast mlkemV5GenKp_l1 [.keccak k4Spec (.lane 6) (.lane 7) 9 10, .shuffle [24]]
      20 initSqA6 initSqSl6 25 initSqA8 initSqSl8 = true := by decide +kernel
private theorem initSq_c4_ok :
    checkStageChunkFast mlkemV5GenKp_l1 [.keccak k5Spec (.lane 5) (.lane 5) 8 8, .shuffle [29]]
      25 initSqA8 initSqSl8 30 initSqA10 initSqSl10 = true := by decide +kernel
private def initSqA_k6 : List SVal := [.w64 (.ptr 27899), .w64 (.ptr 28152), .w64 (.c64 544#64), .w64 (.c64 256#64), .w64 (.ptr 27888), .w64 (.ptr 30032), .w64 (.ptr 29072), .w64 (.colVal), .w64 (.ptr 17424), .w64 (.ptr 8464), .w64 (.rcBase), .v128 (.lane 11 22) (.lane 11 22), .v128 (.lane 11 15) (.lane 11 15), .v128 (.lane 11 8) (.lane 11 8), .v128 (.lane 11 24) (.lane 11 24), .v128 (.lane 11 9) (.lane 11 9), .v128 (.lane 11 0) (.lane 11 0), .v128 (.lane 11 12) (.lane 11 12), .v128 (.lane 11 16) (.lane 11 16), .v128 (.lane 11 21) (.lane 11 21), .v128 (.lane 11 3) (.lane 11 3), .v128 (.lane 11 11) (.lane 11 11), .v128 (.lane 11 20) (.lane 11 20), .v128 (.lane 11 19) (.lane 11 19), .v128 (.lane 11 23) (.lane 11 23), .v128 (.lane 11 17) (.lane 11 17), .v128 (.lane 11 18) (.lane 11 18), .v128 (.lane 11 14) (.lane 11 14)]
private def initSqSl_k6 : List (Nat × SWord) := [(2152, .lane 11 4), (2144, .lane 11 4), (1912, .lane 11 13), (1904, .lane 11 13), (1816, .lane 11 7), (1808, .lane 11 7), (1800, .lane 11 2), (1792, .lane 11 2), (1784, .lane 11 6), (1776, .lane 11 6), (1768, .lane 11 1), (1760, .lane 11 1), (1736, .lane 11 5), (1728, .lane 11 5), (1720, .lane 11 10), (1712, .lane 11 10), (360, .lane 8 8), (352, .lane 8 8), (1336, .lane 8 9), (1328, .lane 8 9), (296, .lane 8 6), (288, .lane 8 6), (280, .lane 8 16), (272, .lane 8 16), (232, .lane 8 15), (224, .lane 8 15), (216, .lane 8 10), (208, .lane 8 10), (1288, .lane 8 17), (1280, .lane 8 17), (200, .lane 8 0), (192, .lane 8 0), (184, .lane 8 20), (176, .lane 8 20), (312, .lane 8 11), (304, .lane 8 11), (1304, .lane 8 13), (1296, .lane 8 13), (1352, .lane 8 14), (1344, .lane 8 14), (344, .lane 8 18), (336, .lane 8 18), (328, .lane 8 12), (320, .lane 8 12), (264, .lane 8 1), (256, .lane 8 1), (248, .lane 8 5), (240, .lane 8 5), (1368, .lane 8 4), (1360, .lane 8 4), (1320, .lane 8 19), (1312, .lane 8 19), (1960, .lane 8 7), (1952, .lane 8 7), (1448, .lane 8 3), (1440, .lane 8 3), (1272, .lane 8 2), (1264, .lane 8 2), (2104, .lane 10 19), (2096, .lane 9 19), (1192, .lane 10 13), (1184, .lane 9 13), (1160, .lane 10 11), (1152, .lane 9 11), (1096, .lane 10 0), (1088, .lane 9 0), (2248, .lane 10 4), (2240, .lane 9 4), (1992, .lane 10 14), (1984, .lane 9 14), (2088, .lane 10 18), (2080, .lane 9 18), (1176, .lane 10 12), (1168, .lane 9 12), (1224, .lane 10 6), (1216, .lane 9 6), (1144, .lane 10 16), (1136, .lane 9 16), (1128, .lane 10 10), (1120, .lane 9 10), (1112, .lane 10 15), (1104, .lane 9 15), (1080, .lane 10 20), (1072, .lane 9 20), (2200, .lane 10 23), (2192, .lane 9 23), (2136, .lane 10 24), (2128, .lane 9 24), (1880, .lane 10 22), (1872, .lane 9 22), (1256, .lane 10 21), (1248, .lane 9 21), (2008, .lane 10 9), (2000, .lane 9 9), (1976, .lane 10 8), (1968, .lane 9 8), (1208, .lane 10 17), (1200, .lane 9 17), (2184, .lane 10 3), (2176, .lane 9 3), (2040, .lane 10 2), (2032, .lane 9 2), (1896, .lane 10 7), (1888, .lane 9 7), (1832, .lane 10 1), (1824, .lane 9 1), (1704, .lane 10 5), (1696, .lane 9 5), (472, .lane 7 0), (464, .lane 6 0), (632, .lane 7 3), (624, .lane 6 3), (616, .lane 7 7), (608, .lane 6 7), (1496, .lane 7 9), (1488, .lane 6 9), (1512, .lane 7 14), (1504, .lane 6 14), (648, .lane 7 18), (640, .lane 6 18), (1480, .lane 7 19), (1472, .lane 6 19), (376, .lane 7 20), (368, .lane 6 20), (600, .lane 7 12), (592, .lane 6 12), (584, .lane 7 17), (576, .lane 6 17), (536, .lane 7 6), (528, .lane 6 6), (520, .lane 7 15), (512, .lane 6 15), (568, .lane 7 11), (560, .lane 6 11), (552, .lane 7 16), (544, .lane 6 16), (504, .lane 7 5), (496, .lane 6 5), (488, .lane 7 10), (480, .lane 6 10), (1464, .lane 7 13), (1456, .lane 6 13), (1928, .lane 7 4), (1920, .lane 6 4), (1864, .lane 7 8), (1856, .lane 6 8), (1400, .lane 7 2), (1392, .lane 6 2), (1384, .lane 7 1), (1376, .lane 6 1), (11344, .c64 0#64), (11336, .c64 0#64), (11536, .c64 0#64), (11528, .c64 0#64), (11520, .c64 0#64), (11512, .c64 0#64), (11504, .c64 0#64), (11496, .c64 0#64), (11488, .c64 0#64), (11480, .c64 0#64), (11472, .c64 0#64), (11464, .c64 0#64), (11456, .c64 0#64), (11448, .c64 0#64), (11440, .c64 0#64), (11432, .c64 0#64), (11424, .c64 0#64), (11416, .c64 0#64), (11408, .c64 0#64), (11400, .c64 0#64), (11392, .c64 0#64), (11384, .c64 0#64), (11376, .c64 0#64), (11368, .c64 0#64), (11360, .c64 0#64), (11352, .c64 0#64), (1240, .lane 5 21), (1232, .lane 5 21), (1944, .lane 5 9), (1936, .lane 5 9), (1592, .lane 5 14), (1584, .lane 5 14), (1544, .lane 5 19), (1536, .lane 5 19), (840, .lane 5 3), (832, .lane 5 3), (824, .lane 5 18), (816, .lane 5 18), (744, .lane 5 16), (736, .lane 5 16), (728, .lane 5 10), (720, .lane 5 10), (1576, .lane 5 8), (1568, .lane 5 8), (1560, .lane 5 13), (1552, .lane 5 13), (808, .lane 5 12), (800, .lane 5 12), (792, .lane 5 6), (784, .lane 5 6), (776, .lane 5 11), (768, .lane 5 11), (760, .lane 5 17), (752, .lane 5 17), (712, .lane 5 5), (704, .lane 5 5), (696, .lane 5 15), (688, .lane 5 15), (680, .lane 5 20), (672, .lane 5 20), (664, .lane 5 0), (656, .lane 5 0), (2232, .lane 5 4), (2224, .lane 5 4), (1528, .lane 5 7), (1520, .lane 5 7), (1432, .lane 5 2), (1424, .lane 5 2), (1416, .lane 5 1), (1408, .lane 5 1), (1640, .lane 4 9), (1632, .lane 3 9), (1064, .lane 4 18), (1056, .lane 3 18), (1048, .lane 4 7), (1040, .lane 3 7), (1672, .lane 4 19), (1664, .lane 3 19), (1688, .lane 4 14), (1680, .lane 3 14), (952, .lane 4 13), (944, .lane 3 13), (1624, .lane 4 8), (1616, .lane 3 8), (1032, .lane 4 2), (1024, .lane 3 2), (1016, .lane 4 17), (1008, .lane 3 17), (1000, .lane 4 11), (992, .lane 3 11), (984, .lane 4 6), (976, .lane 3 6), (968, .lane 4 5), (960, .lane 3 5), (936, .lane 4 12), (928, .lane 3 12), (920, .lane 4 16), (912, .lane 3 16), (904, .lane 4 15), (896, .lane 3 15), (888, .lane 4 20), (880, .lane 3 20), (872, .lane 4 10), (864, .lane 3 10), (856, .lane 4 0), (848, .lane 3 0), (2216, .lane 4 4), (2208, .lane 3 4), (1656, .lane 4 3), (1648, .lane 3 3), (1608, .lane 4 1), (1600, .lane 3 1), (29080, .c64 0#64), (29072, .c64 0#64), (29088, .c64 0#64), (56, .ptr 3792), (64, .ptr 17440), (72, .ptr 28152), (136, .ptr 27899), (144, .ptr 10043), (152, .ptr 11336), (160, .ptr 10296), (80, .cst16 0), (88, .cst16 1), (96, .cst16 2), (104, .cst16 3), (112, .cst16 4), (120, .cst16 5), (384, .cst16 6), (392, .cst16 7), (400, .rhoW 3), (408, .rhoW 3), (416, .rhoW 2), (424, .rhoW 2), (432, .rhoW 1), (440, .rhoW 1), (448, .rhoW 0), (456, .rhoW 0)]
private def initSqA_b34 : List SVal := [.w64 (.colPlus1), .w64 (.c64 0#64), .w64 (.ptr 27899), .w64 (.ptr 28152), .w64 (.c64 544#64), .w64 (.c64 256#64), .w64 (.ptr 27888), .w64 (.ptr 30032), .v128 (.lane 5 19) (.lane 5 19), .w64 (.ptr 29072), .w64 (.colVal), .w64 (.ptr 17424), .w64 (.ptr 8464), .w64 (.rcBase), .v128 (.lane 3 6) (.lane 4 6), .v128 (.lane 3 12) (.lane 4 12), .v128 (.lane 9 12) (.lane 10 12), .v128 (.lane 9 14) (.lane 10 14), .v128 (.lane 11 8) (.lane 11 8), .v128 (.lane 9 8) (.lane 10 8), .v128 (.lane 11 9) (.lane 11 9), .v128 (.lane 9 11) (.lane 10 11), .v128 (.lane 9 1) (.lane 10 1), .v128 (.lane 11 16) (.lane 11 16), .v128 (.lane 5 15) (.lane 5 15), .v128 (.lane 3 10) (.lane 4 10), .v128 (.lane 11 3) (.lane 11 3), .v128 (.lane 9 16) (.lane 10 16), .v128 (.lane 11 20) (.lane 11 20), .v128 (.lane 9 13) (.lane 10 13), .v128 (.lane 3 9) (.lane 4 9), .v128 (.lane 9 18) (.lane 10 18), .v128 (.lane 9 9) (.lane 10 9), .v128 (.lane 3 13) (.lane 4 13), .v128 (.lane 11 19) (.lane 11 19), .v128 (.lane 9 5) (.lane 10 5), .w64 (.ptr 10032), .v128 (.lane 8 2) (.lane 8 2), .v128 (.lane 3 5) (.lane 4 5), .v128 (.lane 9 15) (.lane 10 15), .v128 (.lane 5 14) (.lane 5 14), .v128 (.lane 3 0) (.lane 4 0), .v128 (.lane 9 0) (.lane 10 0)]
private def initSqSl_b34 : List (Nat × SWord) := [(1416, .lane 5 13), (1408, .lane 5 12), (1592, .lane 11 18), (1584, .lane 11 18), (11128, .lane 5 11), (11120, .lane 5 10), (11112, .lane 5 9), (11104, .lane 5 8), (1560, .lane 11 17), (1552, .lane 11 17), (11096, .lane 5 7), (11088, .lane 5 6), (1528, .lane 11 0), (1520, .lane 11 0), (1944, .lane 11 11), (1936, .lane 11 11), (1544, .lane 11 15), (1536, .lane 11 15), (11080, .lane 5 5), (11072, .lane 5 4), (11064, .lane 5 3), (11056, .lane 5 2), (11368, .lane 8 20), (11048, .lane 5 1), (11040, .lane 5 0), (2168, .lane 11 24), (2160, .lane 11 24), (2120, .lane 11 23), (2112, .lane 11 23), (2056, .lane 11 14), (2048, .lane 11 14), (1576, .lane 11 12), (1568, .lane 11 12), (2024, .lane 11 22), (2016, .lane 11 22), (1240, .lane 11 21), (1232, .lane 11 21), (11200, .lane 5 20), (2152, .lane 11 4), (2144, .lane 11 4), (1912, .lane 11 13), (1904, .lane 11 13), (1816, .lane 11 7), (1808, .lane 11 7), (1800, .lane 11 2), (1792, .lane 11 2), (1784, .lane 11 6), (1776, .lane 11 6), (1768, .lane 11 1), (1760, .lane 11 1), (1736, .lane 11 5), (1728, .lane 11 5), (1720, .lane 11 10), (1712, .lane 11 10), (360, .lane 8 8), (352, .lane 8 8), (1336, .lane 8 9), (1328, .lane 8 9), (296, .lane 8 6), (288, .lane 8 6), (280, .lane 8 16), (272, .lane 8 16), (232, .lane 8 15), (224, .lane 8 15), (216, .lane 8 10), (208, .lane 8 10), (1288, .lane 8 17), (1280, .lane 8 17), (200, .lane 8 0), (192, .lane 8 0), (184, .lane 8 20), (176, .lane 8 20), (312, .lane 8 11), (304, .lane 8 11), (1304, .lane 8 13), (1296, .lane 8 13), (1352, .lane 8 14), (1344, .lane 8 14), (344, .lane 8 18), (336, .lane 8 18), (328, .lane 8 12), (320, .lane 8 12), (264, .lane 8 1), (256, .lane 8 1), (248, .lane 8 5), (240, .lane 8 5), (1368, .lane 8 4), (1360, .lane 8 4), (1320, .lane 8 19), (1312, .lane 8 19), (1960, .lane 8 7), (1952, .lane 8 7), (1448, .lane 8 3), (1440, .lane 8 3), (1272, .lane 8 2), (1264, .lane 8 2), (2104, .lane 10 19), (2096, .lane 9 19), (1192, .lane 10 13), (1184, .lane 9 13), (1160, .lane 10 11), (1152, .lane 9 11), (1096, .lane 10 0), (1088, .lane 9 0), (2248, .lane 10 4), (2240, .lane 9 4), (1992, .lane 10 14), (1984, .lane 9 14), (2088, .lane 10 18), (2080, .lane 9 18), (1176, .lane 10 12), (1168, .lane 9 12), (1224, .lane 10 6), (1216, .lane 9 6), (1144, .lane 10 16), (1136, .lane 9 16), (1128, .lane 10 10), (1120, .lane 9 10), (1112, .lane 10 15), (1104, .lane 9 15), (1080, .lane 10 20), (1072, .lane 9 20), (2200, .lane 10 23), (2192, .lane 9 23), (2136, .lane 10 24), (2128, .lane 9 24), (1880, .lane 10 22), (1872, .lane 9 22), (1256, .lane 10 21), (1248, .lane 9 21), (2008, .lane 10 9), (2000, .lane 9 9), (1976, .lane 10 8), (1968, .lane 9 8), (1208, .lane 10 17), (1200, .lane 9 17), (2184, .lane 10 3), (2176, .lane 9 3), (2040, .lane 10 2), (2032, .lane 9 2), (1896, .lane 10 7), (1888, .lane 9 7), (1832, .lane 10 1), (1824, .lane 9 1), (1704, .lane 10 5), (1696, .lane 9 5), (472, .lane 7 0), (464, .lane 6 0), (632, .lane 7 3), (624, .lane 6 3), (616, .lane 7 7), (608, .lane 6 7), (1496, .lane 7 9), (1488, .lane 6 9), (1512, .lane 7 14), (1504, .lane 6 14), (648, .lane 7 18), (640, .lane 6 18), (1480, .lane 7 19), (1472, .lane 6 19), (376, .lane 7 20), (368, .lane 6 20), (600, .lane 7 12), (592, .lane 6 12), (584, .lane 7 17), (576, .lane 6 17), (536, .lane 7 6), (528, .lane 6 6), (520, .lane 7 15), (512, .lane 6 15), (568, .lane 7 11), (560, .lane 6 11), (552, .lane 7 16), (544, .lane 6 16), (504, .lane 7 5), (496, .lane 6 5), (488, .lane 7 10), (480, .lane 6 10), (1464, .lane 7 13), (1456, .lane 6 13), (1928, .lane 7 4), (1920, .lane 6 4), (1864, .lane 7 8), (1856, .lane 6 8), (1400, .lane 7 2), (1392, .lane 6 2), (1384, .lane 7 1), (1376, .lane 6 1), (11344, .c64 0#64), (11336, .c64 0#64), (11536, .c64 0#64), (11528, .c64 0#64), (11520, .c64 0#64), (11512, .c64 0#64), (11504, .c64 0#64), (11496, .c64 0#64), (11488, .c64 0#64), (11480, .c64 0#64), (11472, .c64 0#64), (11464, .c64 0#64), (11456, .c64 0#64), (11448, .c64 0#64), (11440, .c64 0#64), (11432, .c64 0#64), (11424, .c64 0#64), (11416, .c64 0#64), (11408, .c64 0#64), (11400, .c64 0#64), (11392, .c64 0#64), (11384, .c64 0#64), (11376, .c64 0#64), (11360, .c64 0#64), (11352, .c64 0#64), (840, .lane 5 3), (832, .lane 5 3), (824, .lane 5 18), (816, .lane 5 18), (744, .lane 5 16), (736, .lane 5 16), (728, .lane 5 10), (720, .lane 5 10), (808, .lane 5 12), (800, .lane 5 12), (792, .lane 5 6), (784, .lane 5 6), (776, .lane 5 11), (768, .lane 5 11), (760, .lane 5 17), (752, .lane 5 17), (712, .lane 5 5), (704, .lane 5 5), (696, .lane 5 15), (688, .lane 5 15), (680, .lane 5 20), (672, .lane 5 20), (664, .lane 5 0), (656, .lane 5 0), (2232, .lane 5 4), (2224, .lane 5 4), (1432, .lane 5 2), (1424, .lane 5 2), (1640, .lane 4 9), (1632, .lane 3 9), (1064, .lane 4 18), (1056, .lane 3 18), (1048, .lane 4 7), (1040, .lane 3 7), (1672, .lane 4 19), (1664, .lane 3 19), (1688, .lane 4 14), (1680, .lane 3 14), (952, .lane 4 13), (944, .lane 3 13), (1624, .lane 4 8), (1616, .lane 3 8), (1032, .lane 4 2), (1024, .lane 3 2), (1016, .lane 4 17), (1008, .lane 3 17), (1000, .lane 4 11), (992, .lane 3 11), (984, .lane 4 6), (976, .lane 3 6), (968, .lane 4 5), (960, .lane 3 5), (936, .lane 4 12), (928, .lane 3 12), (920, .lane 4 16), (912, .lane 3 16), (904, .lane 4 15), (896, .lane 3 15), (888, .lane 4 20), (880, .lane 3 20), (872, .lane 4 10), (864, .lane 3 10), (856, .lane 4 0), (848, .lane 3 0), (2216, .lane 4 4), (2208, .lane 3 4), (1656, .lane 4 3), (1648, .lane 3 3), (1608, .lane 4 1), (1600, .lane 3 1), (29080, .c64 0#64), (29072, .c64 0#64), (29088, .c64 0#64), (56, .ptr 3792), (64, .ptr 17440), (72, .ptr 28152), (136, .ptr 27899), (144, .ptr 10043), (152, .ptr 11336), (160, .ptr 10296), (80, .cst16 0), (88, .cst16 1), (96, .cst16 2), (104, .cst16 3), (112, .cst16 4), (120, .cst16 5), (384, .cst16 6), (392, .cst16 7), (400, .rhoW 3), (408, .rhoW 3), (416, .rhoW 2), (424, .rhoW 2), (432, .rhoW 1), (440, .rhoW 1), (448, .rhoW 0), (456, .rhoW 0)]
private def initSqA_b35 : List SVal := [.w64 (.colPlus1), .w64 (.c64 0#64), .w64 (.ptr 27899), .w64 (.ptr 28152), .w64 (.c64 544#64), .w64 (.c64 256#64), .w64 (.ptr 27888), .w64 (.ptr 30032), .v128 (.lane 3 1) (.lane 4 1), .w64 (.ptr 29072), .w64 (.colVal), .w64 (.ptr 17424), .w64 (.ptr 8464), .w64 (.rcBase), .v128 (.lane 3 6) (.lane 4 6), .v128 (.lane 3 16) (.lane 4 16), .v128 (.lane 3 12) (.lane 4 12), .v128 (.lane 9 12) (.lane 10 12), .v128 (.lane 9 14) (.lane 10 14), .v128 (.lane 11 8) (.lane 11 8), .v128 (.lane 9 8) (.lane 10 8), .v128 (.lane 11 15) (.lane 11 15), .v128 (.lane 9 11) (.lane 10 11), .v128 (.lane 9 1) (.lane 10 1), .v128 (.lane 3 1) (.lane 4 1), .v128 (.lane 9 3) (.lane 10 3), .v128 (.lane 3 10) (.lane 4 10), .v128 (.lane 9 19) (.lane 10 19), .v128 (.lane 9 16) (.lane 10 16), .v128 (.lane 9 10) (.lane 10 10), .v128 (.lane 9 13) (.lane 10 13), .v128 (.lane 3 9) (.lane 4 9), .v128 (.lane 9 18) (.lane 10 18), .v128 (.lane 9 9) (.lane 10 9), .v128 (.lane 3 13) (.lane 4 13), .v128 (.lane 9 7) (.lane 10 7), .v128 (.lane 9 5) (.lane 10 5), .w64 (.ptr 10032), .v128 (.lane 3 2) (.lane 3 3), .v128 (.lane 3 4) (.lane 3 5), .v128 (.lane 3 7) (.lane 4 7), .v128 (.lane 9 15) (.lane 10 15), .v128 (.lane 3 18) (.lane 4 18), .v128 (.lane 3 15) (.lane 4 15), .v128 (.lane 3 0) (.lane 4 0), .v128 (.lane 9 0) (.lane 10 0)]
private def initSqSl_b35 : List (Nat × SWord) := [(1336, .lane 8 19), (1328, .lane 8 18), (1352, .lane 8 17), (1344, .lane 8 16), (760, .lane 8 15), (752, .lane 8 14), (744, .lane 8 11), (736, .lane 8 10), (1304, .lane 8 13), (1296, .lane 8 12), (792, .lane 8 7), (784, .lane 8 6), (776, .lane 8 9), (768, .lane 8 8), (1960, .lane 11 19), (1952, .lane 11 19), (1368, .lane 8 5), (1360, .lane 8 4), (1272, .lane 8 3), (1264, .lane 8 2), (1448, .lane 11 20), (1440, .lane 11 20), (1432, .lane 8 1), (1424, .lane 8 0), (824, .lane 5 19), (816, .lane 5 18), (808, .lane 5 17), (800, .lane 5 16), (840, .lane 5 15), (832, .lane 5 14), (2072, .lane 11 9), (2064, .lane 11 9), (2232, .lane 11 3), (2224, .lane 11 3), (1752, .lane 11 16), (1744, .lane 11 16), (1416, .lane 5 13), (1408, .lane 5 12), (1592, .lane 11 18), (1584, .lane 11 18), (11128, .lane 5 11), (11120, .lane 5 10), (11112, .lane 5 9), (11104, .lane 5 8), (1560, .lane 11 17), (1552, .lane 11 17), (11096, .lane 5 7), (11088, .lane 5 6), (1528, .lane 11 0), (1520, .lane 11 0), (1944, .lane 11 11), (1936, .lane 11 11), (1544, .lane 11 15), (1536, .lane 11 15), (11080, .lane 5 5), (11072, .lane 5 4), (11064, .lane 5 3), (11056, .lane 5 2), (11368, .lane 8 20), (11048, .lane 5 1), (11040, .lane 5 0), (2168, .lane 11 24), (2160, .lane 11 24), (2120, .lane 11 23), (2112, .lane 11 23), (2056, .lane 11 14), (2048, .lane 11 14), (1576, .lane 11 12), (1568, .lane 11 12), (2024, .lane 11 22), (2016, .lane 11 22), (1240, .lane 11 21), (1232, .lane 11 21), (11200, .lane 5 20), (2152, .lane 11 4), (2144, .lane 11 4), (1912, .lane 11 13), (1904, .lane 11 13), (1816, .lane 11 7), (1808, .lane 11 7), (1800, .lane 11 2), (1792, .lane 11 2), (1784, .lane 11 6), (1776, .lane 11 6), (1768, .lane 11 1), (1760, .lane 11 1), (1736, .lane 11 5), (1728, .lane 11 5), (1720, .lane 11 10), (1712, .lane 11 10), (360, .lane 8 8), (352, .lane 8 8), (296, .lane 8 6), (288, .lane 8 6), (280, .lane 8 16), (272, .lane 8 16), (232, .lane 8 15), (224, .lane 8 15), (216, .lane 8 10), (208, .lane 8 10), (1288, .lane 8 17), (1280, .lane 8 17), (200, .lane 8 0), (192, .lane 8 0), (184, .lane 8 20), (176, .lane 8 20), (312, .lane 8 11), (304, .lane 8 11), (344, .lane 8 18), (336, .lane 8 18), (328, .lane 8 12), (320, .lane 8 12), (264, .lane 8 1), (256, .lane 8 1), (248, .lane 8 5), (240, .lane 8 5), (1320, .lane 8 19), (1312, .lane 8 19), (2104, .lane 10 19), (2096, .lane 9 19), (1192, .lane 10 13), (1184, .lane 9 13), (1160, .lane 10 11), (1152, .lane 9 11), (1096, .lane 10 0), (1088, .lane 9 0), (2248, .lane 10 4), (2240, .lane 9 4), (1992, .lane 10 14), (1984, .lane 9 14), (2088, .lane 10 18), (2080, .lane 9 18), (1176, .lane 10 12), (1168, .lane 9 12), (1224, .lane 10 6), (1216, .lane 9 6), (1144, .lane 10 16), (1136, .lane 9 16), (1128, .lane 10 10), (1120, .lane 9 10), (1112, .lane 10 15), (1104, .lane 9 15), (1080, .lane 10 20), (1072, .lane 9 20), (2200, .lane 10 23), (2192, .lane 9 23), (2136, .lane 10 24), (2128, .lane 9 24), (1880, .lane 10 22), (1872, .lane 9 22), (1256, .lane 10 21), (1248, .lane 9 21), (2008, .lane 10 9), (2000, .lane 9 9), (1976, .lane 10 8), (1968, .lane 9 8), (1208, .lane 10 17), (1200, .lane 9 17), (2184, .lane 10 3), (2176, .lane 9 3), (2040, .lane 10 2), (2032, .lane 9 2), (1896, .lane 10 7), (1888, .lane 9 7), (1832, .lane 10 1), (1824, .lane 9 1), (1704, .lane 10 5), (1696, .lane 9 5), (472, .lane 7 0), (464, .lane 6 0), (632, .lane 7 3), (624, .lane 6 3), (616, .lane 7 7), (608, .lane 6 7), (1496, .lane 7 9), (1488, .lane 6 9), (1512, .lane 7 14), (1504, .lane 6 14), (648, .lane 7 18), (640, .lane 6 18), (1480, .lane 7 19), (1472, .lane 6 19), (376, .lane 7 20), (368, .lane 6 20), (600, .lane 7 12), (592, .lane 6 12), (584, .lane 7 17), (576, .lane 6 17), (536, .lane 7 6), (528, .lane 6 6), (520, .lane 7 15), (512, .lane 6 15), (568, .lane 7 11), (560, .lane 6 11), (552, .lane 7 16), (544, .lane 6 16), (504, .lane 7 5), (496, .lane 6 5), (488, .lane 7 10), (480, .lane 6 10), (1464, .lane 7 13), (1456, .lane 6 13), (1928, .lane 7 4), (1920, .lane 6 4), (1864, .lane 7 8), (1856, .lane 6 8), (1400, .lane 7 2), (1392, .lane 6 2), (1384, .lane 7 1), (1376, .lane 6 1), (11344, .c64 0#64), (11336, .c64 0#64), (11536, .c64 0#64), (11528, .c64 0#64), (11520, .c64 0#64), (11512, .c64 0#64), (11504, .c64 0#64), (11496, .c64 0#64), (11488, .c64 0#64), (11480, .c64 0#64), (11472, .c64 0#64), (11464, .c64 0#64), (11456, .c64 0#64), (11448, .c64 0#64), (11440, .c64 0#64), (11432, .c64 0#64), (11424, .c64 0#64), (11416, .c64 0#64), (11408, .c64 0#64), (11400, .c64 0#64), (11392, .c64 0#64), (11384, .c64 0#64), (11376, .c64 0#64), (11360, .c64 0#64), (11352, .c64 0#64), (728, .lane 5 10), (720, .lane 5 10), (712, .lane 5 5), (704, .lane 5 5), (696, .lane 5 15), (688, .lane 5 15), (680, .lane 5 20), (672, .lane 5 20), (664, .lane 5 0), (656, .lane 5 0), (1640, .lane 4 9), (1632, .lane 3 9), (1064, .lane 4 18), (1056, .lane 3 18), (1048, .lane 4 7), (1040, .lane 3 7), (1672, .lane 4 19), (1664, .lane 3 19), (1688, .lane 4 14), (1680, .lane 3 14), (952, .lane 4 13), (944, .lane 3 13), (1624, .lane 4 8), (1616, .lane 3 8), (1032, .lane 4 2), (1024, .lane 3 2), (1016, .lane 4 17), (1008, .lane 3 17), (1000, .lane 4 11), (992, .lane 3 11), (984, .lane 4 6), (976, .lane 3 6), (968, .lane 4 5), (960, .lane 3 5), (936, .lane 4 12), (928, .lane 3 12), (920, .lane 4 16), (912, .lane 3 16), (904, .lane 4 15), (896, .lane 3 15), (888, .lane 4 20), (880, .lane 3 20), (872, .lane 4 10), (864, .lane 3 10), (856, .lane 4 0), (848, .lane 3 0), (2216, .lane 4 4), (2208, .lane 3 4), (1656, .lane 4 3), (1648, .lane 3 3), (1608, .lane 4 1), (1600, .lane 3 1), (29080, .c64 0#64), (29072, .c64 0#64), (29088, .c64 0#64), (56, .ptr 3792), (64, .ptr 17440), (72, .ptr 28152), (136, .ptr 27899), (144, .ptr 10043), (152, .ptr 11336), (160, .ptr 10296), (80, .cst16 0), (88, .cst16 1), (96, .cst16 2), (104, .cst16 3), (112, .cst16 4), (120, .cst16 5), (384, .cst16 6), (392, .cst16 7), (400, .rhoW 3), (408, .rhoW 3), (416, .rhoW 2), (424, .rhoW 2), (432, .rhoW 1), (440, .rhoW 1), (448, .rhoW 0), (456, .rhoW 0)]
private def initSqA_b36 : List SVal := [.w64 (.colPlus1), .w64 (.c64 0#64), .w64 (.ptr 27899), .w64 (.ptr 28152), .w64 (.c64 544#64), .w64 (.c64 256#64), .w64 (.ptr 27888), .w64 (.ptr 30032), .v128 (.lane 9 0) (.lane 9 1), .w64 (.ptr 29072), .w64 (.colVal), .w64 (.ptr 17424), .w64 (.ptr 8464), .w64 (.rcBase), .v128 (.lane 3 8) (.lane 4 8), .v128 (.lane 3 16) (.lane 4 16), .v128 (.lane 3 12) (.lane 4 12), .v128 (.lane 9 12) (.lane 10 12), .v128 (.lane 9 14) (.lane 10 14), .v128 (.lane 11 8) (.lane 11 8), .v128 (.lane 9 8) (.lane 10 8), .v128 (.lane 11 15) (.lane 11 15), .v128 (.lane 9 11) (.lane 10 11), .v128 (.lane 9 1) (.lane 10 1), .v128 (.lane 3 2) (.lane 4 2), .v128 (.lane 9 3) (.lane 10 3), .v128 (.lane 3 10) (.lane 4 10), .v128 (.lane 9 19) (.lane 10 19), .v128 (.lane 9 16) (.lane 10 16), .v128 (.lane 9 10) (.lane 10 10), .v128 (.lane 9 13) (.lane 10 13), .v128 (.lane 3 9) (.lane 4 9), .v128 (.lane 9 18) (.lane 10 18), .v128 (.lane 9 9) (.lane 10 9), .v128 (.lane 3 13) (.lane 4 13), .v128 (.lane 9 7) (.lane 10 7), .v128 (.lane 9 5) (.lane 10 5), .w64 (.ptr 10296), .v128 (.lane 9 2) (.lane 10 2), .v128 (.lane 6 16) (.lane 6 17), .v128 (.lane 6 18) (.lane 6 19), .v128 (.lane 9 15) (.lane 10 15), .v128 (.lane 9 4) (.lane 10 4), .v128 (.lane 3 15) (.lane 4 15), .v128 (.lane 4 0) (.lane 4 1), .v128 (.lane 9 0) (.lane 10 0)]
private def initSqSl_b36 : List (Nat × SWord) := [(10320, .lane 6 15), (10312, .lane 6 14), (10304, .lane 6 13), (10296, .lane 6 12), (10288, .lane 6 11), (10280, .lane 6 10), (10272, .lane 6 9), (10264, .lane 6 8), (10256, .lane 6 7), (10248, .lane 6 6), (10240, .lane 6 5), (10232, .lane 6 4), (10224, .lane 6 3), (10216, .lane 6 2), (10208, .lane 6 1), (10200, .lane 6 0), (10168, .lane 3 17), (10160, .lane 3 16), (10184, .lane 3 19), (10176, .lane 3 18), (10152, .lane 3 15), (10144, .lane 3 14), (10104, .lane 3 9), (10096, .lane 3 8), (10136, .lane 3 13), (10128, .lane 3 12), (10120, .lane 3 11), (10112, .lane 3 10), (10088, .lane 3 7), (10080, .lane 3 6), (10040, .lane 3 1), (10032, .lane 3 0), (10072, .lane 3 5), (10064, .lane 3 4), (10056, .lane 3 3), (10048, .lane 3 2), (1336, .lane 8 19), (1328, .lane 8 18), (1352, .lane 8 17), (1344, .lane 8 16), (760, .lane 8 15), (752, .lane 8 14), (744, .lane 8 11), (736, .lane 8 10), (1304, .lane 8 13), (1296, .lane 8 12), (792, .lane 8 7), (784, .lane 8 6), (776, .lane 8 9), (768, .lane 8 8), (1960, .lane 11 19), (1952, .lane 11 19), (1368, .lane 8 5), (1360, .lane 8 4), (1272, .lane 8 3), (1264, .lane 8 2), (1448, .lane 11 20), (1440, .lane 11 20), (1432, .lane 8 1), (1424, .lane 8 0), (824, .lane 5 19), (816, .lane 5 18), (808, .lane 5 17), (800, .lane 5 16), (840, .lane 5 15), (832, .lane 5 14), (2072, .lane 11 9), (2064, .lane 11 9), (2232, .lane 11 3), (2224, .lane 11 3), (1752, .lane 11 16), (1744, .lane 11 16), (1416, .lane 5 13), (1408, .lane 5 12), (1592, .lane 11 18), (1584, .lane 11 18), (11128, .lane 5 11), (11120, .lane 5 10), (11112, .lane 5 9), (11104, .lane 5 8), (1560, .lane 11 17), (1552, .lane 11 17), (11096, .lane 5 7), (11088, .lane 5 6), (1528, .lane 11 0), (1520, .lane 11 0), (1944, .lane 11 11), (1936, .lane 11 11), (1544, .lane 11 15), (1536, .lane 11 15), (11080, .lane 5 5), (11072, .lane 5 4), (11064, .lane 5 3), (11056, .lane 5 2), (11368, .lane 8 20), (11048, .lane 5 1), (11040, .lane 5 0), (2168, .lane 11 24), (2160, .lane 11 24), (2120, .lane 11 23), (2112, .lane 11 23), (2056, .lane 11 14), (2048, .lane 11 14), (1576, .lane 11 12), (1568, .lane 11 12), (2024, .lane 11 22), (2016, .lane 11 22), (1240, .lane 11 21), (1232, .lane 11 21), (11200, .lane 5 20), (2152, .lane 11 4), (2144, .lane 11 4), (1912, .lane 11 13), (1904, .lane 11 13), (1816, .lane 11 7), (1808, .lane 11 7), (1800, .lane 11 2), (1792, .lane 11 2), (1784, .lane 11 6), (1776, .lane 11 6), (1768, .lane 11 1), (1760, .lane 11 1), (1736, .lane 11 5), (1728, .lane 11 5), (1720, .lane 11 10), (1712, .lane 11 10), (360, .lane 8 8), (352, .lane 8 8), (296, .lane 8 6), (288, .lane 8 6), (280, .lane 8 16), (272, .lane 8 16), (232, .lane 8 15), (224, .lane 8 15), (216, .lane 8 10), (208, .lane 8 10), (1288, .lane 8 17), (1280, .lane 8 17), (200, .lane 8 0), (192, .lane 8 0), (184, .lane 8 20), (176, .lane 8 20), (312, .lane 8 11), (304, .lane 8 11), (344, .lane 8 18), (336, .lane 8 18), (328, .lane 8 12), (320, .lane 8 12), (264, .lane 8 1), (256, .lane 8 1), (248, .lane 8 5), (240, .lane 8 5), (1320, .lane 8 19), (1312, .lane 8 19), (2104, .lane 10 19), (2096, .lane 9 19), (1192, .lane 10 13), (1184, .lane 9 13), (1160, .lane 10 11), (1152, .lane 9 11), (1096, .lane 10 0), (1088, .lane 9 0), (2248, .lane 10 4), (2240, .lane 9 4), (1992, .lane 10 14), (1984, .lane 9 14), (2088, .lane 10 18), (2080, .lane 9 18), (1176, .lane 10 12), (1168, .lane 9 12), (1224, .lane 10 6), (1216, .lane 9 6), (1144, .lane 10 16), (1136, .lane 9 16), (1128, .lane 10 10), (1120, .lane 9 10), (1112, .lane 10 15), (1104, .lane 9 15), (1080, .lane 10 20), (1072, .lane 9 20), (2200, .lane 10 23), (2192, .lane 9 23), (2136, .lane 10 24), (2128, .lane 9 24), (1880, .lane 10 22), (1872, .lane 9 22), (1256, .lane 10 21), (1248, .lane 9 21), (2008, .lane 10 9), (2000, .lane 9 9), (1976, .lane 10 8), (1968, .lane 9 8), (1208, .lane 10 17), (1200, .lane 9 17), (2184, .lane 10 3), (2176, .lane 9 3), (2040, .lane 10 2), (2032, .lane 9 2), (1896, .lane 10 7), (1888, .lane 9 7), (1832, .lane 10 1), (1824, .lane 9 1), (1704, .lane 10 5), (1696, .lane 9 5), (472, .lane 7 0), (464, .lane 6 0), (632, .lane 7 3), (624, .lane 6 3), (616, .lane 7 7), (608, .lane 6 7), (1496, .lane 7 9), (1488, .lane 6 9), (1512, .lane 7 14), (1504, .lane 6 14), (648, .lane 7 18), (640, .lane 6 18), (1480, .lane 7 19), (1472, .lane 6 19), (376, .lane 7 20), (368, .lane 6 20), (600, .lane 7 12), (592, .lane 6 12), (584, .lane 7 17), (576, .lane 6 17), (536, .lane 7 6), (528, .lane 6 6), (520, .lane 7 15), (512, .lane 6 15), (568, .lane 7 11), (560, .lane 6 11), (552, .lane 7 16), (544, .lane 6 16), (504, .lane 7 5), (496, .lane 6 5), (488, .lane 7 10), (480, .lane 6 10), (1464, .lane 7 13), (1456, .lane 6 13), (1928, .lane 7 4), (1920, .lane 6 4), (1864, .lane 7 8), (1856, .lane 6 8), (1400, .lane 7 2), (1392, .lane 6 2), (1384, .lane 7 1), (1376, .lane 6 1), (11344, .c64 0#64), (11336, .c64 0#64), (11536, .c64 0#64), (11528, .c64 0#64), (11520, .c64 0#64), (11512, .c64 0#64), (11504, .c64 0#64), (11496, .c64 0#64), (11488, .c64 0#64), (11480, .c64 0#64), (11472, .c64 0#64), (11464, .c64 0#64), (11456, .c64 0#64), (11448, .c64 0#64), (11440, .c64 0#64), (11432, .c64 0#64), (11424, .c64 0#64), (11416, .c64 0#64), (11408, .c64 0#64), (11400, .c64 0#64), (11392, .c64 0#64), (11384, .c64 0#64), (11376, .c64 0#64), (11360, .c64 0#64), (11352, .c64 0#64), (728, .lane 5 10), (720, .lane 5 10), (712, .lane 5 5), (704, .lane 5 5), (696, .lane 5 15), (688, .lane 5 15), (680, .lane 5 20), (672, .lane 5 20), (664, .lane 5 0), (656, .lane 5 0), (1640, .lane 4 9), (1632, .lane 3 9), (1064, .lane 4 18), (1056, .lane 3 18), (1048, .lane 4 7), (1040, .lane 3 7), (1672, .lane 4 19), (1664, .lane 3 19), (1688, .lane 4 14), (1680, .lane 3 14), (952, .lane 4 13), (944, .lane 3 13), (1624, .lane 4 8), (1616, .lane 3 8), (1032, .lane 4 2), (1024, .lane 3 2), (1016, .lane 4 17), (1008, .lane 3 17), (1000, .lane 4 11), (992, .lane 3 11), (984, .lane 4 6), (976, .lane 3 6), (968, .lane 4 5), (960, .lane 3 5), (936, .lane 4 12), (928, .lane 3 12), (920, .lane 4 16), (912, .lane 3 16), (904, .lane 4 15), (896, .lane 3 15), (888, .lane 4 20), (880, .lane 3 20), (872, .lane 4 10), (864, .lane 3 10), (856, .lane 4 0), (848, .lane 3 0), (2216, .lane 4 4), (2208, .lane 3 4), (1656, .lane 4 3), (1648, .lane 3 3), (1608, .lane 4 1), (1600, .lane 3 1), (29080, .c64 0#64), (29072, .c64 0#64), (29088, .c64 0#64), (56, .ptr 3792), (64, .ptr 17440), (72, .ptr 28152), (136, .ptr 27899), (144, .ptr 10043), (152, .ptr 11336), (160, .ptr 10296), (80, .cst16 0), (88, .cst16 1), (96, .cst16 2), (104, .cst16 3), (112, .cst16 4), (120, .cst16 5), (384, .cst16 6), (392, .cst16 7), (400, .rhoW 3), (408, .rhoW 3), (416, .rhoW 2), (424, .rhoW 2), (432, .rhoW 1), (440, .rhoW 1), (448, .rhoW 0), (456, .rhoW 0)]
private def initSqA_b37 : List SVal := [.w64 (.colPlus1), .w64 (.c64 0#64), .w64 (.ptr 27899), .w64 (.ptr 28152), .w64 (.c64 544#64), .w64 (.c64 256#64), .w64 (.ptr 27888), .w64 (.ptr 30032), .v128 (.lane 3 20) (.lane 4 20), .w64 (.ptr 29072), .w64 (.colVal), .w64 (.ptr 17424), .w64 (.ptr 8464), .w64 (.rcBase), .v128 (.lane 6 20) (.lane 7 20), .v128 (.lane 6 6) (.lane 7 6), .v128 (.lane 11 20) (.lane 11 20), .v128 (.lane 9 12) (.lane 10 12), .v128 (.lane 9 14) (.lane 10 14), .v128 (.lane 11 8) (.lane 11 8), .v128 (.lane 9 8) (.lane 10 8), .v128 (.lane 11 15) (.lane 11 15), .v128 (.lane 9 11) (.lane 10 11), .v128 (.lane 9 1) (.lane 10 1), .v128 (.lane 11 12) (.lane 11 12), .v128 (.lane 9 3) (.lane 10 3), .v128 (.lane 11 0) (.lane 11 0), .v128 (.lane 9 19) (.lane 10 19), .v128 (.lane 9 16) (.lane 10 16), .v128 (.lane 9 10) (.lane 10 10), .v128 (.lane 9 13) (.lane 10 13), .v128 (.lane 9 19) (.lane 10 19), .v128 (.lane 9 18) (.lane 10 18), .v128 (.lane 9 9) (.lane 10 9), .v128 (.lane 9 14) (.lane 10 14), .v128 (.lane 9 7) (.lane 10 7), .v128 (.lane 9 5) (.lane 10 5), .w64 (.ptr 10296), .v128 (.lane 6 2) (.lane 7 2), .v128 (.lane 7 0) (.lane 7 1), .v128 (.lane 6 3) (.lane 7 3), .v128 (.lane 9 15) (.lane 10 15), .v128 (.lane 9 4) (.lane 10 4), .v128 (.lane 9 20) (.lane 10 20), .v128 (.lane 6 4) (.lane 7 4), .v128 (.lane 9 0) (.lane 10 0)]
private def initSqSl_b37 : List (Nat × SWord) := [(11536, .lane 11 20), (10688, .lane 4 19), (10680, .lane 4 18), (10672, .lane 4 17), (10664, .lane 4 16), (10656, .lane 4 15), (10648, .lane 4 14), (10640, .lane 4 13), (10632, .lane 4 12), (10528, .lane 9 20), (1928, .lane 11 8), (1920, .lane 11 8), (10624, .lane 4 11), (10616, .lane 4 10), (10608, .lane 4 9), (10600, .lane 4 8), (10592, .lane 4 7), (10584, .lane 4 6), (10576, .lane 4 5), (10568, .lane 4 4), (10360, .lane 6 20), (10560, .lane 4 3), (10552, .lane 4 2), (10544, .lane 4 1), (10536, .lane 4 0), (10520, .lane 9 19), (10512, .lane 9 18), (10504, .lane 9 17), (10496, .lane 9 16), (10488, .lane 9 15), (10480, .lane 9 14), (10472, .lane 9 13), (10464, .lane 9 12), (10456, .lane 9 11), (10448, .lane 9 10), (10424, .lane 9 7), (10416, .lane 9 6), (10440, .lane 9 9), (10432, .lane 9 8), (10408, .lane 9 5), (10400, .lane 9 4), (10392, .lane 9 3), (10384, .lane 9 2), (10376, .lane 9 1), (10368, .lane 9 0), (10352, .lane 6 19), (10344, .lane 6 18), (10336, .lane 6 17), (10328, .lane 6 16), (10320, .lane 6 15), (10312, .lane 6 14), (10304, .lane 6 13), (10296, .lane 6 12), (10288, .lane 6 11), (10280, .lane 6 10), (10272, .lane 6 9), (10264, .lane 6 8), (10256, .lane 6 7), (10248, .lane 6 6), (10240, .lane 6 5), (10232, .lane 6 4), (10224, .lane 6 3), (10216, .lane 6 2), (10208, .lane 6 1), (10200, .lane 6 0), (10168, .lane 3 17), (10160, .lane 3 16), (10184, .lane 3 19), (10176, .lane 3 18), (10152, .lane 3 15), (10144, .lane 3 14), (10104, .lane 3 9), (10096, .lane 3 8), (10136, .lane 3 13), (10128, .lane 3 12), (10120, .lane 3 11), (10112, .lane 3 10), (10088, .lane 3 7), (10080, .lane 3 6), (10040, .lane 3 1), (10032, .lane 3 0), (10072, .lane 3 5), (10064, .lane 3 4), (10056, .lane 3 3), (10048, .lane 3 2), (1336, .lane 8 19), (1328, .lane 8 18), (1352, .lane 8 17), (1344, .lane 8 16), (760, .lane 8 15), (752, .lane 8 14), (744, .lane 8 11), (736, .lane 8 10), (1304, .lane 8 13), (1296, .lane 8 12), (792, .lane 8 7), (784, .lane 8 6), (776, .lane 8 9), (768, .lane 8 8), (1960, .lane 11 19), (1952, .lane 11 19), (1368, .lane 8 5), (1360, .lane 8 4), (1272, .lane 8 3), (1264, .lane 8 2), (1448, .lane 11 20), (1440, .lane 11 20), (1432, .lane 8 1), (1424, .lane 8 0), (824, .lane 5 19), (816, .lane 5 18), (808, .lane 5 17), (800, .lane 5 16), (840, .lane 5 15), (832, .lane 5 14), (2072, .lane 11 9), (2064, .lane 11 9), (2232, .lane 11 3), (2224, .lane 11 3), (1752, .lane 11 16), (1744, .lane 11 16), (1416, .lane 5 13), (1408, .lane 5 12), (1592, .lane 11 18), (1584, .lane 11 18), (11128, .lane 5 11), (11120, .lane 5 10), (11112, .lane 5 9), (11104, .lane 5 8), (1560, .lane 11 17), (1552, .lane 11 17), (11096, .lane 5 7), (11088, .lane 5 6), (1528, .lane 11 0), (1520, .lane 11 0), (1944, .lane 11 11), (1936, .lane 11 11), (1544, .lane 11 15), (1536, .lane 11 15), (11080, .lane 5 5), (11072, .lane 5 4), (11064, .lane 5 3), (11056, .lane 5 2), (11368, .lane 8 20), (11048, .lane 5 1), (11040, .lane 5 0), (2168, .lane 11 24), (2160, .lane 11 24), (2120, .lane 11 23), (2112, .lane 11 23), (2056, .lane 11 14), (2048, .lane 11 14), (1576, .lane 11 12), (1568, .lane 11 12), (2024, .lane 11 22), (2016, .lane 11 22), (1240, .lane 11 21), (1232, .lane 11 21), (11200, .lane 5 20), (2152, .lane 11 4), (2144, .lane 11 4), (1912, .lane 11 13), (1904, .lane 11 13), (1816, .lane 11 7), (1808, .lane 11 7), (1800, .lane 11 2), (1792, .lane 11 2), (1784, .lane 11 6), (1776, .lane 11 6), (1768, .lane 11 1), (1760, .lane 11 1), (1736, .lane 11 5), (1728, .lane 11 5), (1720, .lane 11 10), (1712, .lane 11 10), (360, .lane 8 8), (352, .lane 8 8), (296, .lane 8 6), (288, .lane 8 6), (280, .lane 8 16), (272, .lane 8 16), (232, .lane 8 15), (224, .lane 8 15), (216, .lane 8 10), (208, .lane 8 10), (1288, .lane 8 17), (1280, .lane 8 17), (200, .lane 8 0), (192, .lane 8 0), (184, .lane 8 20), (176, .lane 8 20), (312, .lane 8 11), (304, .lane 8 11), (344, .lane 8 18), (336, .lane 8 18), (328, .lane 8 12), (320, .lane 8 12), (264, .lane 8 1), (256, .lane 8 1), (248, .lane 8 5), (240, .lane 8 5), (1320, .lane 8 19), (1312, .lane 8 19), (2104, .lane 10 19), (2096, .lane 9 19), (1192, .lane 10 13), (1184, .lane 9 13), (1160, .lane 10 11), (1152, .lane 9 11), (1096, .lane 10 0), (1088, .lane 9 0), (2248, .lane 10 4), (2240, .lane 9 4), (1992, .lane 10 14), (1984, .lane 9 14), (2088, .lane 10 18), (2080, .lane 9 18), (1176, .lane 10 12), (1168, .lane 9 12), (1224, .lane 10 6), (1216, .lane 9 6), (1144, .lane 10 16), (1136, .lane 9 16), (1128, .lane 10 10), (1120, .lane 9 10), (1112, .lane 10 15), (1104, .lane 9 15), (1080, .lane 10 20), (1072, .lane 9 20), (2200, .lane 10 23), (2192, .lane 9 23), (2136, .lane 10 24), (2128, .lane 9 24), (1880, .lane 10 22), (1872, .lane 9 22), (1256, .lane 10 21), (1248, .lane 9 21), (2008, .lane 10 9), (2000, .lane 9 9), (1976, .lane 10 8), (1968, .lane 9 8), (1208, .lane 10 17), (1200, .lane 9 17), (2184, .lane 10 3), (2176, .lane 9 3), (2040, .lane 10 2), (2032, .lane 9 2), (1896, .lane 10 7), (1888, .lane 9 7), (1832, .lane 10 1), (1824, .lane 9 1), (1704, .lane 10 5), (1696, .lane 9 5), (472, .lane 7 0), (464, .lane 6 0), (632, .lane 7 3), (624, .lane 6 3), (616, .lane 7 7), (608, .lane 6 7), (1496, .lane 7 9), (1488, .lane 6 9), (1512, .lane 7 14), (1504, .lane 6 14), (648, .lane 7 18), (640, .lane 6 18), (1480, .lane 7 19), (1472, .lane 6 19), (376, .lane 7 20), (368, .lane 6 20), (600, .lane 7 12), (592, .lane 6 12), (584, .lane 7 17), (576, .lane 6 17), (536, .lane 7 6), (528, .lane 6 6), (520, .lane 7 15), (512, .lane 6 15), (568, .lane 7 11), (560, .lane 6 11), (552, .lane 7 16), (544, .lane 6 16), (504, .lane 7 5), (496, .lane 6 5), (488, .lane 7 10), (480, .lane 6 10), (1464, .lane 7 13), (1456, .lane 6 13), (1864, .lane 7 8), (1856, .lane 6 8), (1400, .lane 7 2), (1392, .lane 6 2), (1384, .lane 7 1), (1376, .lane 6 1), (11344, .c64 0#64), (11336, .c64 0#64), (11528, .c64 0#64), (11520, .c64 0#64), (11512, .c64 0#64), (11504, .c64 0#64), (11496, .c64 0#64), (11488, .c64 0#64), (11480, .c64 0#64), (11472, .c64 0#64), (11464, .c64 0#64), (11456, .c64 0#64), (11448, .c64 0#64), (11440, .c64 0#64), (11432, .c64 0#64), (11424, .c64 0#64), (11416, .c64 0#64), (11408, .c64 0#64), (11400, .c64 0#64), (11392, .c64 0#64), (11384, .c64 0#64), (11376, .c64 0#64), (11360, .c64 0#64), (11352, .c64 0#64), (728, .lane 5 10), (720, .lane 5 10), (712, .lane 5 5), (704, .lane 5 5), (696, .lane 5 15), (688, .lane 5 15), (680, .lane 5 20), (672, .lane 5 20), (664, .lane 5 0), (656, .lane 5 0), (1640, .lane 4 9), (1632, .lane 3 9), (1064, .lane 4 18), (1056, .lane 3 18), (1048, .lane 4 7), (1040, .lane 3 7), (1672, .lane 4 19), (1664, .lane 3 19), (1688, .lane 4 14), (1680, .lane 3 14), (952, .lane 4 13), (944, .lane 3 13), (1624, .lane 4 8), (1616, .lane 3 8), (1032, .lane 4 2), (1024, .lane 3 2), (1016, .lane 4 17), (1008, .lane 3 17), (1000, .lane 4 11), (992, .lane 3 11), (984, .lane 4 6), (976, .lane 3 6), (968, .lane 4 5), (960, .lane 3 5), (936, .lane 4 12), (928, .lane 3 12), (920, .lane 4 16), (912, .lane 3 16), (904, .lane 4 15), (896, .lane 3 15), (888, .lane 4 20), (880, .lane 3 20), (872, .lane 4 10), (864, .lane 3 10), (856, .lane 4 0), (848, .lane 3 0), (2216, .lane 4 4), (2208, .lane 3 4), (1656, .lane 4 3), (1648, .lane 3 3), (1608, .lane 4 1), (1600, .lane 3 1), (29080, .c64 0#64), (29072, .c64 0#64), (29088, .c64 0#64), (56, .ptr 3792), (64, .ptr 17440), (72, .ptr 28152), (136, .ptr 27899), (144, .ptr 10043), (152, .ptr 11336), (160, .ptr 10296), (80, .cst16 0), (88, .cst16 1), (96, .cst16 2), (104, .cst16 3), (112, .cst16 4), (120, .cst16 5), (384, .cst16 6), (392, .cst16 7), (400, .rhoW 3), (408, .rhoW 3), (416, .rhoW 2), (424, .rhoW 2), (432, .rhoW 1), (440, .rhoW 1), (448, .rhoW 0), (456, .rhoW 0)]
private def initSqA_b38 : List SVal := [.w64 (.colPlus1), .w64 (.c64 0#64), .w64 (.ptr 27899), .w64 (.ptr 28152), .w64 (.c64 544#64), .w64 (.c64 256#64), .w64 (.ptr 27888), .w64 (.ptr 30032), .v128 (.lane 10 16) (.lane 10 17), .w64 (.ptr 29072), .w64 (.colVal), .w64 (.ptr 17424), .w64 (.ptr 8464), .w64 (.rcBase), .v128 (.lane 11 11) (.lane 11 11), .v128 (.lane 11 0) (.lane 11 0), .v128 (.lane 11 20) (.lane 11 20), .v128 (.lane 9 12) (.lane 10 12), .v128 (.lane 11 8) (.lane 11 8), .v128 (.lane 9 8) (.lane 10 8), .v128 (.lane 11 15) (.lane 11 15), .v128 (.lane 9 11) (.lane 10 11), .v128 (.lane 9 1) (.lane 10 1), .v128 (.lane 11 12) (.lane 11 12), .v128 (.lane 11 5) (.lane 11 5), .v128 (.lane 11 0) (.lane 11 0), .v128 (.lane 11 15) (.lane 11 15), .v128 (.lane 9 16) (.lane 10 16), .v128 (.lane 9 10) (.lane 10 10), .v128 (.lane 9 13) (.lane 10 13), .v128 (.lane 9 19) (.lane 10 19), .v128 (.lane 9 18) (.lane 10 18), .v128 (.lane 9 9) (.lane 10 9), .v128 (.lane 9 14) (.lane 10 14), .v128 (.lane 9 7) (.lane 10 7), .v128 (.lane 9 5) (.lane 10 5), .w64 (.ptr 10296), .v128 (.lane 10 18) (.lane 10 19), .v128 (.lane 11 7) (.lane 11 7), .v128 (.lane 9 4) (.lane 10 4), .v128 (.lane 11 1) (.lane 11 1), .v128 (.lane 8 18) (.lane 8 19), .v128 (.lane 9 0) (.lane 10 0)]
private def initSqSl_b38 : List (Nat × SWord) := [(11032, .lane 10 20), (10992, .lane 10 15), (10984, .lane 10 14), (10976, .lane 10 13), (10968, .lane 10 12), (10960, .lane 10 11), (10952, .lane 10 10), (10944, .lane 10 9), (10936, .lane 10 8), (10928, .lane 10 7), (10920, .lane 10 6), (10912, .lane 10 5), (10904, .lane 10 4), (10896, .lane 10 3), (10888, .lane 10 2), (10880, .lane 10 1), (10872, .lane 10 0), (10856, .lane 7 19), (10848, .lane 7 18), (10864, .lane 7 20), (10840, .lane 7 17), (10832, .lane 7 16), (10824, .lane 7 15), (10816, .lane 7 14), (10808, .lane 7 13), (10800, .lane 7 12), (10792, .lane 7 11), (10784, .lane 7 10), (10776, .lane 7 9), (10768, .lane 7 8), (10760, .lane 7 7), (10752, .lane 7 6), (10744, .lane 7 5), (10736, .lane 7 4), (10728, .lane 7 3), (10720, .lane 7 2), (10696, .lane 4 20), (10712, .lane 7 1), (10704, .lane 7 0), (10192, .lane 3 20), (11536, .lane 11 20), (10688, .lane 4 19), (10680, .lane 4 18), (10672, .lane 4 17), (10664, .lane 4 16), (10656, .lane 4 15), (10648, .lane 4 14), (10640, .lane 4 13), (10632, .lane 4 12), (10528, .lane 9 20), (1928, .lane 11 8), (1920, .lane 11 8), (10624, .lane 4 11), (10616, .lane 4 10), (10608, .lane 4 9), (10600, .lane 4 8), (10592, .lane 4 7), (10584, .lane 4 6), (10576, .lane 4 5), (10568, .lane 4 4), (10360, .lane 6 20), (10560, .lane 4 3), (10552, .lane 4 2), (10544, .lane 4 1), (10536, .lane 4 0), (10520, .lane 9 19), (10512, .lane 9 18), (10504, .lane 9 17), (10496, .lane 9 16), (10488, .lane 9 15), (10480, .lane 9 14), (10472, .lane 9 13), (10464, .lane 9 12), (10456, .lane 9 11), (10448, .lane 9 10), (10424, .lane 9 7), (10416, .lane 9 6), (10440, .lane 9 9), (10432, .lane 9 8), (10408, .lane 9 5), (10400, .lane 9 4), (10392, .lane 9 3), (10384, .lane 9 2), (10376, .lane 9 1), (10368, .lane 9 0), (10352, .lane 6 19), (10344, .lane 6 18), (10336, .lane 6 17), (10328, .lane 6 16), (10320, .lane 6 15), (10312, .lane 6 14), (10304, .lane 6 13), (10296, .lane 6 12), (10288, .lane 6 11), (10280, .lane 6 10), (10272, .lane 6 9), (10264, .lane 6 8), (10256, .lane 6 7), (10248, .lane 6 6), (10240, .lane 6 5), (10232, .lane 6 4), (10224, .lane 6 3), (10216, .lane 6 2), (10208, .lane 6 1), (10200, .lane 6 0), (10168, .lane 3 17), (10160, .lane 3 16), (10184, .lane 3 19), (10176, .lane 3 18), (10152, .lane 3 15), (10144, .lane 3 14), (10104, .lane 3 9), (10096, .lane 3 8), (10136, .lane 3 13), (10128, .lane 3 12), (10120, .lane 3 11), (10112, .lane 3 10), (10088, .lane 3 7), (10080, .lane 3 6), (10040, .lane 3 1), (10032, .lane 3 0), (10072, .lane 3 5), (10064, .lane 3 4), (10056, .lane 3 3), (10048, .lane 3 2), (1336, .lane 8 19), (1328, .lane 8 18), (1352, .lane 8 17), (1344, .lane 8 16), (760, .lane 8 15), (752, .lane 8 14), (744, .lane 8 11), (736, .lane 8 10), (1304, .lane 8 13), (1296, .lane 8 12), (792, .lane 8 7), (784, .lane 8 6), (776, .lane 8 9), (768, .lane 8 8), (1960, .lane 11 19), (1952, .lane 11 19), (1368, .lane 8 5), (1360, .lane 8 4), (1272, .lane 8 3), (1264, .lane 8 2), (1448, .lane 11 20), (1440, .lane 11 20), (1432, .lane 8 1), (1424, .lane 8 0), (824, .lane 5 19), (816, .lane 5 18), (808, .lane 5 17), (800, .lane 5 16), (840, .lane 5 15), (832, .lane 5 14), (2072, .lane 11 9), (2064, .lane 11 9), (2232, .lane 11 3), (2224, .lane 11 3), (1752, .lane 11 16), (1744, .lane 11 16), (1416, .lane 5 13), (1408, .lane 5 12), (1592, .lane 11 18), (1584, .lane 11 18), (11128, .lane 5 11), (11120, .lane 5 10), (11112, .lane 5 9), (11104, .lane 5 8), (1560, .lane 11 17), (1552, .lane 11 17), (11096, .lane 5 7), (11088, .lane 5 6), (1528, .lane 11 0), (1520, .lane 11 0), (1944, .lane 11 11), (1936, .lane 11 11), (1544, .lane 11 15), (1536, .lane 11 15), (11080, .lane 5 5), (11072, .lane 5 4), (11064, .lane 5 3), (11056, .lane 5 2), (11368, .lane 8 20), (11048, .lane 5 1), (11040, .lane 5 0), (2168, .lane 11 24), (2160, .lane 11 24), (2120, .lane 11 23), (2112, .lane 11 23), (2056, .lane 11 14), (2048, .lane 11 14), (1576, .lane 11 12), (1568, .lane 11 12), (2024, .lane 11 22), (2016, .lane 11 22), (1240, .lane 11 21), (1232, .lane 11 21), (11200, .lane 5 20), (2152, .lane 11 4), (2144, .lane 11 4), (1912, .lane 11 13), (1904, .lane 11 13), (1816, .lane 11 7), (1808, .lane 11 7), (1800, .lane 11 2), (1792, .lane 11 2), (1784, .lane 11 6), (1776, .lane 11 6), (1768, .lane 11 1), (1760, .lane 11 1), (1736, .lane 11 5), (1728, .lane 11 5), (1720, .lane 11 10), (1712, .lane 11 10), (360, .lane 8 8), (352, .lane 8 8), (296, .lane 8 6), (288, .lane 8 6), (280, .lane 8 16), (272, .lane 8 16), (232, .lane 8 15), (224, .lane 8 15), (216, .lane 8 10), (208, .lane 8 10), (1288, .lane 8 17), (1280, .lane 8 17), (200, .lane 8 0), (192, .lane 8 0), (184, .lane 8 20), (176, .lane 8 20), (312, .lane 8 11), (304, .lane 8 11), (344, .lane 8 18), (336, .lane 8 18), (328, .lane 8 12), (320, .lane 8 12), (264, .lane 8 1), (256, .lane 8 1), (248, .lane 8 5), (240, .lane 8 5), (1320, .lane 8 19), (1312, .lane 8 19), (2104, .lane 10 19), (2096, .lane 9 19), (1192, .lane 10 13), (1184, .lane 9 13), (1160, .lane 10 11), (1152, .lane 9 11), (1096, .lane 10 0), (1088, .lane 9 0), (2248, .lane 10 4), (2240, .lane 9 4), (1992, .lane 10 14), (1984, .lane 9 14), (2088, .lane 10 18), (2080, .lane 9 18), (1176, .lane 10 12), (1168, .lane 9 12), (1224, .lane 10 6), (1216, .lane 9 6), (1144, .lane 10 16), (1136, .lane 9 16), (1128, .lane 10 10), (1120, .lane 9 10), (1112, .lane 10 15), (1104, .lane 9 15), (1080, .lane 10 20), (1072, .lane 9 20), (2200, .lane 10 23), (2192, .lane 9 23), (2136, .lane 10 24), (2128, .lane 9 24), (1880, .lane 10 22), (1872, .lane 9 22), (1256, .lane 10 21), (1248, .lane 9 21), (2008, .lane 10 9), (2000, .lane 9 9), (1976, .lane 10 8), (1968, .lane 9 8), (1208, .lane 10 17), (1200, .lane 9 17), (2184, .lane 10 3), (2176, .lane 9 3), (2040, .lane 10 2), (2032, .lane 9 2), (1896, .lane 10 7), (1888, .lane 9 7), (1832, .lane 10 1), (1824, .lane 9 1), (1704, .lane 10 5), (1696, .lane 9 5), (472, .lane 7 0), (464, .lane 6 0), (632, .lane 7 3), (624, .lane 6 3), (616, .lane 7 7), (608, .lane 6 7), (1496, .lane 7 9), (1488, .lane 6 9), (1512, .lane 7 14), (1504, .lane 6 14), (648, .lane 7 18), (640, .lane 6 18), (1480, .lane 7 19), (1472, .lane 6 19), (376, .lane 7 20), (368, .lane 6 20), (600, .lane 7 12), (592, .lane 6 12), (584, .lane 7 17), (576, .lane 6 17), (536, .lane 7 6), (528, .lane 6 6), (520, .lane 7 15), (512, .lane 6 15), (568, .lane 7 11), (560, .lane 6 11), (552, .lane 7 16), (544, .lane 6 16), (504, .lane 7 5), (496, .lane 6 5), (488, .lane 7 10), (480, .lane 6 10), (1464, .lane 7 13), (1456, .lane 6 13), (1864, .lane 7 8), (1856, .lane 6 8), (1400, .lane 7 2), (1392, .lane 6 2), (1384, .lane 7 1), (1376, .lane 6 1), (11344, .c64 0#64), (11336, .c64 0#64), (11528, .c64 0#64), (11520, .c64 0#64), (11512, .c64 0#64), (11504, .c64 0#64), (11496, .c64 0#64), (11488, .c64 0#64), (11480, .c64 0#64), (11472, .c64 0#64), (11464, .c64 0#64), (11456, .c64 0#64), (11448, .c64 0#64), (11440, .c64 0#64), (11432, .c64 0#64), (11424, .c64 0#64), (11416, .c64 0#64), (11408, .c64 0#64), (11400, .c64 0#64), (11392, .c64 0#64), (11384, .c64 0#64), (11376, .c64 0#64), (11360, .c64 0#64), (11352, .c64 0#64), (728, .lane 5 10), (720, .lane 5 10), (712, .lane 5 5), (704, .lane 5 5), (696, .lane 5 15), (688, .lane 5 15), (680, .lane 5 20), (672, .lane 5 20), (664, .lane 5 0), (656, .lane 5 0), (1640, .lane 4 9), (1632, .lane 3 9), (1064, .lane 4 18), (1056, .lane 3 18), (1048, .lane 4 7), (1040, .lane 3 7), (1672, .lane 4 19), (1664, .lane 3 19), (1688, .lane 4 14), (1680, .lane 3 14), (952, .lane 4 13), (944, .lane 3 13), (1624, .lane 4 8), (1616, .lane 3 8), (1032, .lane 4 2), (1024, .lane 3 2), (1016, .lane 4 17), (1008, .lane 3 17), (1000, .lane 4 11), (992, .lane 3 11), (984, .lane 4 6), (976, .lane 3 6), (968, .lane 4 5), (960, .lane 3 5), (936, .lane 4 12), (928, .lane 3 12), (920, .lane 4 16), (912, .lane 3 16), (904, .lane 4 15), (896, .lane 3 15), (888, .lane 4 20), (880, .lane 3 20), (872, .lane 4 10), (864, .lane 3 10), (856, .lane 4 0), (848, .lane 3 0), (2216, .lane 4 4), (2208, .lane 3 4), (1656, .lane 4 3), (1648, .lane 3 3), (1608, .lane 4 1), (1600, .lane 3 1), (29080, .c64 0#64), (29072, .c64 0#64), (29088, .c64 0#64), (56, .ptr 3792), (64, .ptr 17440), (72, .ptr 28152), (136, .ptr 27899), (144, .ptr 10043), (152, .ptr 11336), (160, .ptr 10296), (80, .cst16 0), (88, .cst16 1), (96, .cst16 2), (104, .cst16 3), (112, .cst16 4), (120, .cst16 5), (384, .cst16 6), (392, .cst16 7), (400, .rhoW 3), (408, .rhoW 3), (416, .rhoW 2), (424, .rhoW 2), (432, .rhoW 1), (440, .rhoW 1), (448, .rhoW 0), (456, .rhoW 0)]
private def initSqA_b39 : List SVal := [.w64 (.colPlus1), .w64 (.c64 0#64), .w64 (.ptr 27899), .w64 (.ptr 28152), .w64 (.c64 544#64), .w64 (.c64 256#64), .w64 (.ptr 27888), .w64 (.ptr 30032), .w64 (.ptr 29072), .w64 (.colVal), .w64 (.ptr 17424), .w64 (.ptr 8464), .w64 (.rcBase), .v128 (.lane 11 12) (.lane 11 12), .v128 (.lane 11 0) (.lane 11 0), .v128 (.lane 11 20) (.lane 11 20), .v128 (.lane 9 12) (.lane 10 12), .v128 (.lane 9 8) (.lane 10 8), .v128 (.lane 11 19) (.lane 11 19), .v128 (.lane 9 11) (.lane 10 11), .v128 (.lane 9 1) (.lane 10 1), .v128 (.lane 11 15) (.lane 11 15), .v128 (.lane 9 16) (.lane 10 16), .v128 (.lane 9 10) (.lane 10 10), .v128 (.lane 9 13) (.lane 10 13), .v128 (.lane 9 19) (.lane 10 19), .v128 (.lane 9 18) (.lane 10 18), .v128 (.lane 9 9) (.lane 10 9), .v128 (.lane 9 14) (.lane 10 14), .v128 (.lane 9 7) (.lane 10 7), .v128 (.lane 9 5) (.lane 10 5), .w64 (.ptr 10043), .v128 (.lane 11 1) (.lane 11 1), .v128 (.lane 11 5) (.lane 11 5), .v128 (.lane 11 7) (.lane 11 7), .v128 (.lane 9 4) (.lane 10 4), .v128 (.lane 9 0) (.lane 10 0)]
private def initSqSl_b39 : List (Nat × SWord) := [(11512, .lane 11 17), (11504, .lane 11 16), (11496, .lane 11 15), (11488, .lane 11 14), (11480, .lane 11 13), (11472, .lane 11 12), (11432, .lane 11 7), (11424, .lane 11 6), (11464, .lane 11 11), (11456, .lane 11 10), (11416, .lane 11 5), (11408, .lane 11 4), (11528, .lane 11 19), (11520, .lane 11 18), (11400, .lane 11 3), (11392, .lane 11 2), (11344, .lane 8 17), (11336, .lane 8 16), (11384, .lane 11 1), (11376, .lane 11 0), (11328, .lane 8 15), (11320, .lane 8 14), (11312, .lane 8 13), (11304, .lane 8 12), (11296, .lane 8 11), (11288, .lane 8 10), (11280, .lane 8 9), (11272, .lane 8 8), (11264, .lane 8 7), (11256, .lane 8 6), (11248, .lane 8 5), (11240, .lane 8 4), (11232, .lane 8 3), (11224, .lane 8 2), (11216, .lane 8 1), (11208, .lane 8 0), (11448, .lane 11 9), (11440, .lane 11 8), (11192, .lane 5 19), (11184, .lane 5 18), (11176, .lane 5 17), (11168, .lane 5 16), (11160, .lane 5 15), (11152, .lane 5 14), (11144, .lane 5 13), (11136, .lane 5 12), (11360, .lane 8 19), (11352, .lane 8 18), (11024, .lane 10 19), (11016, .lane 10 18), (11008, .lane 10 17), (11000, .lane 10 16), (11032, .lane 10 20), (10992, .lane 10 15), (10984, .lane 10 14), (10976, .lane 10 13), (10968, .lane 10 12), (10960, .lane 10 11), (10952, .lane 10 10), (10944, .lane 10 9), (10936, .lane 10 8), (10928, .lane 10 7), (10920, .lane 10 6), (10912, .lane 10 5), (10904, .lane 10 4), (10896, .lane 10 3), (10888, .lane 10 2), (10880, .lane 10 1), (10872, .lane 10 0), (10856, .lane 7 19), (10848, .lane 7 18), (10864, .lane 7 20), (10840, .lane 7 17), (10832, .lane 7 16), (10824, .lane 7 15), (10816, .lane 7 14), (10808, .lane 7 13), (10800, .lane 7 12), (10792, .lane 7 11), (10784, .lane 7 10), (10776, .lane 7 9), (10768, .lane 7 8), (10760, .lane 7 7), (10752, .lane 7 6), (10744, .lane 7 5), (10736, .lane 7 4), (10728, .lane 7 3), (10720, .lane 7 2), (10696, .lane 4 20), (10712, .lane 7 1), (10704, .lane 7 0), (10192, .lane 3 20), (11536, .lane 11 20), (10688, .lane 4 19), (10680, .lane 4 18), (10672, .lane 4 17), (10664, .lane 4 16), (10656, .lane 4 15), (10648, .lane 4 14), (10640, .lane 4 13), (10632, .lane 4 12), (10528, .lane 9 20), (1928, .lane 11 8), (1920, .lane 11 8), (10624, .lane 4 11), (10616, .lane 4 10), (10608, .lane 4 9), (10600, .lane 4 8), (10592, .lane 4 7), (10584, .lane 4 6), (10576, .lane 4 5), (10568, .lane 4 4), (10360, .lane 6 20), (10560, .lane 4 3), (10552, .lane 4 2), (10544, .lane 4 1), (10536, .lane 4 0), (10520, .lane 9 19), (10512, .lane 9 18), (10504, .lane 9 17), (10496, .lane 9 16), (10488, .lane 9 15), (10480, .lane 9 14), (10472, .lane 9 13), (10464, .lane 9 12), (10456, .lane 9 11), (10448, .lane 9 10), (10424, .lane 9 7), (10416, .lane 9 6), (10440, .lane 9 9), (10432, .lane 9 8), (10408, .lane 9 5), (10400, .lane 9 4), (10392, .lane 9 3), (10384, .lane 9 2), (10376, .lane 9 1), (10368, .lane 9 0), (10352, .lane 6 19), (10344, .lane 6 18), (10336, .lane 6 17), (10328, .lane 6 16), (10320, .lane 6 15), (10312, .lane 6 14), (10304, .lane 6 13), (10296, .lane 6 12), (10288, .lane 6 11), (10280, .lane 6 10), (10272, .lane 6 9), (10264, .lane 6 8), (10256, .lane 6 7), (10248, .lane 6 6), (10240, .lane 6 5), (10232, .lane 6 4), (10224, .lane 6 3), (10216, .lane 6 2), (10208, .lane 6 1), (10200, .lane 6 0), (10168, .lane 3 17), (10160, .lane 3 16), (10184, .lane 3 19), (10176, .lane 3 18), (10152, .lane 3 15), (10144, .lane 3 14), (10104, .lane 3 9), (10096, .lane 3 8), (10136, .lane 3 13), (10128, .lane 3 12), (10120, .lane 3 11), (10112, .lane 3 10), (10088, .lane 3 7), (10080, .lane 3 6), (10040, .lane 3 1), (10032, .lane 3 0), (10072, .lane 3 5), (10064, .lane 3 4), (10056, .lane 3 3), (10048, .lane 3 2), (1336, .lane 8 19), (1328, .lane 8 18), (1352, .lane 8 17), (1344, .lane 8 16), (760, .lane 8 15), (752, .lane 8 14), (744, .lane 8 11), (736, .lane 8 10), (1304, .lane 8 13), (1296, .lane 8 12), (792, .lane 8 7), (784, .lane 8 6), (776, .lane 8 9), (768, .lane 8 8), (1960, .lane 11 19), (1952, .lane 11 19), (1368, .lane 8 5), (1360, .lane 8 4), (1272, .lane 8 3), (1264, .lane 8 2), (1448, .lane 11 20), (1440, .lane 11 20), (1432, .lane 8 1), (1424, .lane 8 0), (824, .lane 5 19), (816, .lane 5 18), (808, .lane 5 17), (800, .lane 5 16), (840, .lane 5 15), (832, .lane 5 14), (2072, .lane 11 9), (2064, .lane 11 9), (2232, .lane 11 3), (2224, .lane 11 3), (1752, .lane 11 16), (1744, .lane 11 16), (1416, .lane 5 13), (1408, .lane 5 12), (1592, .lane 11 18), (1584, .lane 11 18), (11128, .lane 5 11), (11120, .lane 5 10), (11112, .lane 5 9), (11104, .lane 5 8), (1560, .lane 11 17), (1552, .lane 11 17), (11096, .lane 5 7), (11088, .lane 5 6), (1528, .lane 11 0), (1520, .lane 11 0), (1944, .lane 11 11), (1936, .lane 11 11), (1544, .lane 11 15), (1536, .lane 11 15), (11080, .lane 5 5), (11072, .lane 5 4), (11064, .lane 5 3), (11056, .lane 5 2), (11368, .lane 8 20), (11048, .lane 5 1), (11040, .lane 5 0), (2168, .lane 11 24), (2160, .lane 11 24), (2120, .lane 11 23), (2112, .lane 11 23), (2056, .lane 11 14), (2048, .lane 11 14), (1576, .lane 11 12), (1568, .lane 11 12), (2024, .lane 11 22), (2016, .lane 11 22), (1240, .lane 11 21), (1232, .lane 11 21), (11200, .lane 5 20), (2152, .lane 11 4), (2144, .lane 11 4), (1912, .lane 11 13), (1904, .lane 11 13), (1816, .lane 11 7), (1808, .lane 11 7), (1800, .lane 11 2), (1792, .lane 11 2), (1784, .lane 11 6), (1776, .lane 11 6), (1768, .lane 11 1), (1760, .lane 11 1), (1736, .lane 11 5), (1728, .lane 11 5), (1720, .lane 11 10), (1712, .lane 11 10), (360, .lane 8 8), (352, .lane 8 8), (296, .lane 8 6), (288, .lane 8 6), (280, .lane 8 16), (272, .lane 8 16), (232, .lane 8 15), (224, .lane 8 15), (216, .lane 8 10), (208, .lane 8 10), (1288, .lane 8 17), (1280, .lane 8 17), (200, .lane 8 0), (192, .lane 8 0), (184, .lane 8 20), (176, .lane 8 20), (312, .lane 8 11), (304, .lane 8 11), (344, .lane 8 18), (336, .lane 8 18), (328, .lane 8 12), (320, .lane 8 12), (264, .lane 8 1), (256, .lane 8 1), (248, .lane 8 5), (240, .lane 8 5), (1320, .lane 8 19), (1312, .lane 8 19), (2104, .lane 10 19), (2096, .lane 9 19), (1192, .lane 10 13), (1184, .lane 9 13), (1160, .lane 10 11), (1152, .lane 9 11), (1096, .lane 10 0), (1088, .lane 9 0), (2248, .lane 10 4), (2240, .lane 9 4), (1992, .lane 10 14), (1984, .lane 9 14), (2088, .lane 10 18), (2080, .lane 9 18), (1176, .lane 10 12), (1168, .lane 9 12), (1224, .lane 10 6), (1216, .lane 9 6), (1144, .lane 10 16), (1136, .lane 9 16), (1128, .lane 10 10), (1120, .lane 9 10), (1112, .lane 10 15), (1104, .lane 9 15), (1080, .lane 10 20), (1072, .lane 9 20), (2200, .lane 10 23), (2192, .lane 9 23), (2136, .lane 10 24), (2128, .lane 9 24), (1880, .lane 10 22), (1872, .lane 9 22), (1256, .lane 10 21), (1248, .lane 9 21), (2008, .lane 10 9), (2000, .lane 9 9), (1976, .lane 10 8), (1968, .lane 9 8), (1208, .lane 10 17), (1200, .lane 9 17), (2184, .lane 10 3), (2176, .lane 9 3), (2040, .lane 10 2), (2032, .lane 9 2), (1896, .lane 10 7), (1888, .lane 9 7), (1832, .lane 10 1), (1824, .lane 9 1), (1704, .lane 10 5), (1696, .lane 9 5), (472, .lane 7 0), (464, .lane 6 0), (632, .lane 7 3), (624, .lane 6 3), (616, .lane 7 7), (608, .lane 6 7), (1496, .lane 7 9), (1488, .lane 6 9), (1512, .lane 7 14), (1504, .lane 6 14), (648, .lane 7 18), (640, .lane 6 18), (1480, .lane 7 19), (1472, .lane 6 19), (376, .lane 7 20), (368, .lane 6 20), (600, .lane 7 12), (592, .lane 6 12), (584, .lane 7 17), (576, .lane 6 17), (536, .lane 7 6), (528, .lane 6 6), (520, .lane 7 15), (512, .lane 6 15), (568, .lane 7 11), (560, .lane 6 11), (552, .lane 7 16), (544, .lane 6 16), (504, .lane 7 5), (496, .lane 6 5), (488, .lane 7 10), (480, .lane 6 10), (1464, .lane 7 13), (1456, .lane 6 13), (1864, .lane 7 8), (1856, .lane 6 8), (1400, .lane 7 2), (1392, .lane 6 2), (1384, .lane 7 1), (1376, .lane 6 1), (728, .lane 5 10), (720, .lane 5 10), (712, .lane 5 5), (704, .lane 5 5), (696, .lane 5 15), (688, .lane 5 15), (680, .lane 5 20), (672, .lane 5 20), (664, .lane 5 0), (656, .lane 5 0), (1640, .lane 4 9), (1632, .lane 3 9), (1064, .lane 4 18), (1056, .lane 3 18), (1048, .lane 4 7), (1040, .lane 3 7), (1672, .lane 4 19), (1664, .lane 3 19), (1688, .lane 4 14), (1680, .lane 3 14), (952, .lane 4 13), (944, .lane 3 13), (1624, .lane 4 8), (1616, .lane 3 8), (1032, .lane 4 2), (1024, .lane 3 2), (1016, .lane 4 17), (1008, .lane 3 17), (1000, .lane 4 11), (992, .lane 3 11), (984, .lane 4 6), (976, .lane 3 6), (968, .lane 4 5), (960, .lane 3 5), (936, .lane 4 12), (928, .lane 3 12), (920, .lane 4 16), (912, .lane 3 16), (904, .lane 4 15), (896, .lane 3 15), (888, .lane 4 20), (880, .lane 3 20), (872, .lane 4 10), (864, .lane 3 10), (856, .lane 4 0), (848, .lane 3 0), (2216, .lane 4 4), (2208, .lane 3 4), (1656, .lane 4 3), (1648, .lane 3 3), (1608, .lane 4 1), (1600, .lane 3 1), (29080, .c64 0#64), (29072, .c64 0#64), (29088, .c64 0#64), (56, .ptr 3792), (64, .ptr 17440), (72, .ptr 28152), (136, .ptr 27899), (144, .ptr 10043), (152, .ptr 11336), (160, .ptr 10296), (80, .cst16 0), (88, .cst16 1), (96, .cst16 2), (104, .cst16 3), (112, .cst16 4), (120, .cst16 5), (384, .cst16 6), (392, .cst16 7), (400, .rhoW 3), (408, .rhoW 3), (416, .rhoW 2), (424, .rhoW 2), (432, .rhoW 1), (440, .rhoW 1), (448, .rhoW 0), (456, .rhoW 0)]

private theorem initSq_k6_ok :
    checkStageChunkFast mlkemV5GenKp_l1 [.keccak k6Spec (.lane 8) (.lane 8) 11 11]
      30 initSqA10 initSqSl10 34 initSqA_k6 initSqSl_k6 = true := by decide +kernel
private theorem initSq_b34_ok :
    checkStageChunkFast mlkemV5GenKp_l1 [.shuffle [34]]
      34 initSqA_k6 initSqSl_k6 35 initSqA_b34 initSqSl_b34 = true := by decide +kernel
private theorem initSq_b35_ok :
    checkStageChunkFast mlkemV5GenKp_l1 [.shuffle [35]]
      35 initSqA_b34 initSqSl_b34 36 initSqA_b35 initSqSl_b35 = true := by decide +kernel
private theorem initSq_b36_ok :
    checkStageChunkFast mlkemV5GenKp_l1 [.shuffle [36]]
      36 initSqA_b35 initSqSl_b35 37 initSqA_b36 initSqSl_b36 = true := by decide +kernel
private theorem initSq_b37_ok :
    checkStageChunkFast mlkemV5GenKp_l1 [.shuffle [37]]
      37 initSqA_b36 initSqSl_b36 38 initSqA_b37 initSqSl_b37 = true := by decide +kernel
private theorem initSq_b38_ok :
    checkStageChunkFast mlkemV5GenKp_l1 [.shuffle [38]]
      38 initSqA_b37 initSqSl_b37 39 initSqA_b38 initSqSl_b38 = true := by decide +kernel
private theorem initSq_b39_ok :
    checkStageChunkFast mlkemV5GenKp_l1 [.shuffle [39]]
      39 initSqA_b38 initSqSl_b38 41 initSqA_b39 initSqSl_b39 = true := by decide +kernel
private theorem initSq_post_ok :
    checkInitTailFast mlkemV5GenKp_l1 [] 41 initSqA_b39 initSqSl_b39 = true := by decide +kernel

private theorem checkInitSqueeze_ok : checkInitSqueezeFn mlkemV5GenKp_l1 = true := by
  refine checkInitSqueezeFn_of_pre_and_tail mlkemV5GenKp_l1 initSqA0 initSqSl0 initSq_pre_ok ?_
  have h :=
    checkInitTailFast_prepend initSq_c0_ok
      (checkInitTailFast_prepend initSq_c1_ok
        (checkInitTailFast_prepend initSq_c2_ok
          (checkInitTailFast_prepend initSq_c3_ok
            (checkInitTailFast_prepend initSq_c4_ok
              (checkInitTailFast_prepend initSq_k6_ok
                (checkInitTailFast_prepend initSq_b34_ok
                  (checkInitTailFast_prepend initSq_b35_ok
                    (checkInitTailFast_prepend initSq_b36_ok
                      (checkInitTailFast_prepend initSq_b37_ok
                        (checkInitTailFast_prepend initSq_b38_ok
                          (checkInitTailFast_prepend initSq_b39_ok initSq_post_ok)))))))))))
  have hEq :
      ([.keccak k1Spec (initLane 0) (initLane 1) 3 4, .shuffle [9]] ++
       ([.keccak k2Spec (initLane 2) (initLane 2) 5 5, .shuffle [14]] ++
        ([.keccak k3Spec (.lane 3) (.lane 4) 6 7, .shuffle [19]] ++
         ([.keccak k4Spec (.lane 6) (.lane 7) 9 10, .shuffle [24]] ++
          ([.keccak k5Spec (.lane 5) (.lane 5) 8 8, .shuffle [29]] ++
           ([.keccak k6Spec (.lane 8) (.lane 8) 11 11] ++
            ([.shuffle [34]] ++ ([.shuffle [35]] ++ ([.shuffle [36]] ++
             ([.shuffle [37]] ++ ([.shuffle [38]] ++ ([.shuffle [39]] ++ [])))))))))))) =
      initSqueezeStages := rfl
  rwa [hEq] at h
private theorem checkExtraSqueeze_ok : checkExtraSqueezeFn mlkemV5GenKp_l1 = true := by
  rw [← checkExtraSqueezeFnFast_eq]; decide +kernel

private theorem sSlotsMatch8_of_liveTri {ab0 rcAddr col : BitVec 64} {rho stack : List (BitVec 8)}
    {states : Nat → CryptoGames.SHA3.KeccakState} {extraW : Nat → BitVec 64}
    {s0 s1 s2 : CryptoGames.SHA3.KeccakState} {c0 c1 c2 : BitVec 64}
    {l2 : List (Nat × Nat)} {pfx : List (Nat × SWord)}
    (hs0 : states 0 = s0) (hs1 : states 1 = s1) (hs2 : states 2 = s2)
    (hc0 : extraW 0 = c0) (hc1 : extraW 1 = c1) (hc2 : extraW 2 = c2)
    (hLive : SqueezeLiveSlotsFor l2 s0 s1 s2 stack) (hCnt : CounterSlots c0 c1 c2 stack)
    (hL2Mod : ∀ p ∈ l2, p.1 % 8 = 0 ∧ p.1 + 16 ≤ 29968)
    (hPfx : ∀ p ∈ pfx, p.1 % 8 = 0 ∧ p.1 + 8 ≤ 29968 ∧
      (stack.drop p.1).take 8 = Val.encodeLE .w64 (.int .w64 (p.2.eval ab0 rcAddr col rho states extraW))) :
    SSlotsMatch8 ab0 rcAddr col rho states extraW
      (([(29072, .any 0), (29080, .any 1), (29088, .any 2)] ++ pfx) ++
        (lanes01Slots.flatMap fun p => [(p.1, .lane 0 p.2), (p.1 + 8, .lane 1 p.2)]) ++
        (l2.flatMap fun p => [(p.1, .lane 2 p.2), (p.1 + 8, .lane 2 p.2)])) stack := by
  have hMod01 : ∀ p ∈ lanes01Slots, p.1 % 8 = 0 ∧ p.1 + 16 ≤ 29968 := by decide
  refine ⟨hLive.1, fun off w hLk => ?_⟩
  have hMem := MlKemV5SymEngine.lookupNat_mem hLk
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, Prod.mk.injEq] at hMem
  rcases hMem with (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hP) | ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
      ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨by decide, by decide, by simpa [SWord.eval, hc0] using hCnt.1⟩
  · exact ⟨by decide, by decide, by simpa [SWord.eval, hc1] using hCnt.2.1⟩
  · exact ⟨by decide, by decide, by simpa [SWord.eval, hc2] using hCnt.2.2⟩
  · exact hPfx (off, w) hP
  · have hm := hMod01 p hp; exact ⟨hm.1, by omega, by simpa [SWord.eval, hs0] using (hLive.2.1 p hp).1⟩
  · have hm := hMod01 p hp; exact ⟨by omega, by omega, by simpa [SWord.eval, hs1] using (hLive.2.1 p hp).2⟩
  · have hm := hL2Mod p hp; exact ⟨hm.1, by omega, by simpa [SWord.eval, hs2] using (hLive.2.2 p hp).1⟩
  · have hm := hL2Mod p hp; exact ⟨by omega, by omega, by simpa [SWord.eval, hs2] using (hLive.2.2 p hp).2⟩

private theorem squeezeLiveSlotsFor_of_check {ab0 rcAddr col : BitVec 64} {rho stack : List (BitVec 8)}
    {states : Nat → CryptoGames.SHA3.KeccakState} {extraW : Nat → BitVec 64}
    {st0 st1 st2 : Nat} {l2 : List (Nat × Nat)} {slots : List (Nat × SWord)}
    (hSl : SSlotsMatch8 ab0 rcAddr col rho states extraW slots stack)
    (hChk : checkSqueezeOutSlots st0 st1 st2 l2 slots = true) :
    SqueezeLiveSlotsFor l2 (states st0) (states st1) (states st2) stack := by
  simp only [checkSqueezeOutSlots, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hChk
  exact ⟨hSl.1, fun p hp => ⟨(hSl.2 p.1 (.lane st0 p.2) (hChk.1 p hp).1).2.2, (hSl.2 (p.1 + 8) (.lane st1 p.2) (hChk.1 p hp).2).2.2⟩,
    fun p hp => ⟨(hSl.2 p.1 (.lane st2 p.2) (hChk.2 p hp).1).2.2, (hSl.2 (p.1 + 8) (.lane st2 p.2) (hChk.2 p hp).2).2.2⟩⟩

private def mkTriStates (s0 s1 s2 : CryptoGames.SHA3.KeccakState) : Nat → CryptoGames.SHA3.KeccakState
  | 0 => s0 | 1 => s1 | _ => s2

private def b41ArgsVal (ab0 rcAddr col : BitVec 64) (s0 s1 s2 : CryptoGames.SHA3.KeccakState) : List Val :=
  (b41ArgsSym 0 1 2).map (SVal.eval ab0 rcAddr col [] (mkTriStates s0 s1 s2) (fun _ => 0#64) (fun _ => .int .w64 0#64))

private def b84ArgsVal (ab0 rcAddr col : BitVec 64) (s0 s1 s2 : CryptoGames.SHA3.KeccakState) : List Val :=
  (b84ArgsSym 0 1 2).map (SVal.eval ab0 rcAddr col [] (mkTriStates s0 s1 s2) (fun _ => 0#64) (fun _ => .int .w64 0#64))

private def b98ArgsVal (ab0 rcAddr col : BitVec 64) (s2 : CryptoGames.SHA3.KeccakState) : List Val :=
  (b98ArgsSym 0).map (SVal.eval ab0 rcAddr col [] (fun _ => s2) (fun _ => 0#64) (fun _ => .int .w64 0#64))

private theorem sSlotsMatch8_of_updateBytes_disj
    {ab0 rcAddr col : BitVec 64} {rho stack : List (BitVec 8)}
    {states : Nat → CryptoGames.SHA3.KeccakState} {extraW : Nat → BitVec 64}
    {slots : List (Nat × SWord)} {uOff uLen : Nat} {newBs : List (BitVec 8)}
    (hSl : SSlotsMatch8 ab0 rcAddr col rho states extraW slots stack)
    (hNewLen : newBs.length = uLen) (hUBnd : uOff + uLen ≤ 29968)
    (hDisj : slots.all (fun p => p.1 + 8 ≤ uOff || uOff + uLen ≤ p.1) = true) :
    SSlotsMatch8 ab0 rcAddr col rho states extraW slots (ProofLib.Core.V5.updateBytes stack uOff newBs) := by
  have hEnd : uOff + newBs.length ≤ stack.length := by rw [hNewLen, hSl.1]; exact hUBnd
  refine ⟨by rw [MlKemV5SymEngine.updateBytes_length hEnd, hSl.1], fun off w hLk => ?_⟩
  have ⟨hMod, hBnd, hSlice⟩ := hSl.2 off w hLk
  have hD : off + 8 ≤ uOff ∨ uOff + newBs.length ≤ off := by
    rw [hNewLen]; simpa [Bool.or_eq_true] using List.all_eq_true.mp hDisj (off, w) (MlKemV5SymEngine.lookupNat_mem hLk)
  exact ⟨hMod, hBnd, (MlKemV5SymEngine.updateBytes_slice_disjoint hEnd hD).trans hSlice⟩

private theorem step_b4_to_b41
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {F : SepProp}
    (hFold : ∀ b vs, wpBlockStep arm64V4Arch .erased (genKpDivEnvCtx pl) cfg mlkemV5GenKp_l1 ab
      post tailPost (fun o _ => onExit o) jump b vs ⊢ jump b vs)
    (hab : (ab 0).toNat + 29968 ≤ 2 ^ 64)
    {col : BitVec 64} {rho stack : List (BitVec 8)}
    (hP1 : Phase1AStack (ab 0) rho stack)
    (hCont : ∀ stack',
      Phase1AStack (ab 0) rho stack' →
      CounterSlots 0#64 0#64 0#64 stack' →
      SqueezeLiveSlots
        (CryptoGames.SHA3.keccakPermuteN 2 (CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (rho ++ [col.truncate 8, 0#8])))
        (CryptoGames.SHA3.keccakPermuteN 2 (CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (rho ++ [col.truncate 8, 1#8])))
        (CryptoGames.SHA3.keccakPermuteN 2 (CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (rho ++ [col.truncate 8, 2#8])))
        stack' →
      ((stack'.drop 2112).take 8 = Val.encodeLE .w64 (.int .w64
          ((CryptoGames.SHA3.keccakPermuteN 2 (CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (rho ++ [col.truncate 8, 2#8]))).getD 23 0#64)) ∧
       (stack'.drop 2120).take 8 = Val.encodeLE .w64 (.int .w64
          ((CryptoGames.SHA3.keccakPermuteN 2 (CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (rho ++ [col.truncate 8, 2#8]))).getD 23 0#64))) →
      (∀ r < 3, (stack'.drop (10032 + 504 * r)).take 504 =
        shake128FirstBlocks (rho ++ [col.truncate 8, BitVec.ofNat 8 r]) 3) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo (genKpDivSymAddr pl 3) .discarded keccakRcAtom.bytes ∗ F) ⊢
        jump 41 (b41ArgsVal (ab 0) (genKpDivSymAddr pl 3) col
          (CryptoGames.SHA3.keccakPermuteN 2 (CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (rho ++ [col.truncate 8, 0#8])))
          (CryptoGames.SHA3.keccakPermuteN 2 (CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (rho ++ [col.truncate 8, 1#8])))
          (CryptoGames.SHA3.keccakPermuteN 2 (CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (rho ++ [col.truncate 8, 2#8]))))) :
    (ptsTo (ab 0) .full stack ∗ ptsTo (genKpDivSymAddr pl 3) .discarded keccakRcAtom.bytes ∗ F) ⊢
      jump 4 (b4Args (ab 0) (genKpDivSymAddr pl 3) col) := by
  let rcAddr := genKpDivSymAddr pl 3
  obtain ⟨s0_0, hs0_0⟩ : ∃ x, x = SampleNttLoopDefs.shake128InitState rho (col.truncate 8) 0#8 := ⟨_, rfl⟩
  obtain ⟨s1_0, hs1_0⟩ : ∃ x, x = SampleNttLoopDefs.shake128InitState rho (col.truncate 8) 1#8 := ⟨_, rfl⟩
  obtain ⟨s2_0, hs2_0⟩ : ∃ x, x = SampleNttLoopDefs.shake128InitState rho (col.truncate 8) 2#8 := ⟨_, rfl⟩
  obtain ⟨s0_1, hs0_1⟩ : ∃ x, x = CryptoGames.SHA3.keccakF1600 s0_0 := ⟨_, rfl⟩
  obtain ⟨s1_1, hs1_1⟩ : ∃ x, x = CryptoGames.SHA3.keccakF1600 s1_0 := ⟨_, rfl⟩
  obtain ⟨s2_1, hs2_1⟩ : ∃ x, x = CryptoGames.SHA3.keccakF1600 s2_0 := ⟨_, rfl⟩
  obtain ⟨s0_2, hs0_2⟩ : ∃ x, x = CryptoGames.SHA3.keccakF1600 s0_1 := ⟨_, rfl⟩
  obtain ⟨s1_2, hs1_2⟩ : ∃ x, x = CryptoGames.SHA3.keccakF1600 s1_1 := ⟨_, rfl⟩
  obtain ⟨s2_2, hs2_2⟩ : ∃ x, x = CryptoGames.SHA3.keccakF1600 s2_1 := ⟨_, rfl⟩
  obtain ⟨s0_3, hs0_3⟩ : ∃ x, x = CryptoGames.SHA3.keccakF1600 s0_2 := ⟨_, rfl⟩
  obtain ⟨s1_3, hs1_3⟩ : ∃ x, x = CryptoGames.SHA3.keccakF1600 s1_2 := ⟨_, rfl⟩
  obtain ⟨s2_3, hs2_3⟩ : ∃ x, x = CryptoGames.SHA3.keccakF1600 s2_2 := ⟨_, rfl⟩
  let states : Nat → CryptoGames.SHA3.KeccakState | 3 => s0_1 | 4 => s1_1 | 5 => s2_1 | 6 => s0_2 | 7 => s1_2 | 8 => s2_2 | 9 => s0_3 | 10 => s1_3 | 11 => s2_3 | _ => s0_0
  let extraW : Nat → BitVec 64 := fun _ => 0#64; let extraV : Nat → Val := fun _ => .int .w64 0#64
  have hAbs0 : s0_1 = CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (rho ++ [col.truncate 8, 0#8]) := hs0_1.trans (hs0_0.symm ▸ (SampleNttLoopDefs.keccakAbsorb_shake128_seed34 hP1.rhoLen (col.truncate 8) 0#8).symm)
  have hAbs1 : s1_1 = CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (rho ++ [col.truncate 8, 1#8]) := hs1_1.trans (hs1_0.symm ▸ (SampleNttLoopDefs.keccakAbsorb_shake128_seed34 hP1.rhoLen (col.truncate 8) 1#8).symm)
  have hAbs2 : s2_1 = CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (rho ++ [col.truncate 8, 2#8]) := hs2_1.trans (hs2_0.symm ▸ (SampleNttLoopDefs.keccakAbsorb_shake128_seed34 hP1.rhoLen (col.truncate 8) 2#8).symm)
  have hP3_0 : s0_3 = CryptoGames.SHA3.keccakPermuteN 2 (CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (rho ++ [col.truncate 8, 0#8])) := by rw [hs0_3, hs0_2, hAbs0]; rfl
  have hP3_1 : s1_3 = CryptoGames.SHA3.keccakPermuteN 2 (CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (rho ++ [col.truncate 8, 1#8])) := by rw [hs1_3, hs1_2, hAbs1]; rfl
  have hP3_2 : s2_3 = CryptoGames.SHA3.keccakPermuteN 2 (CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (rho ++ [col.truncate 8, 2#8])) := by rw [hs2_3, hs2_2, hAbs2]; rfl
  rw [← hP3_0, ← hP3_1, ← hP3_2] at hCont
  obtain ⟨b4, b5Idxs, ePre, sPre, wPre, ePost, s5, wPost, a41, s41,
      hB4, hOp17, hTerm4, hPre, hE9', hE5', hE3', hWPre', hSPreDisj', hPost, hWPost', hRun,
      hA41Eq, hShOk, hSlOk, hC0', hC1', hC2', h2112Lo', h2112Hi'⟩ := checkInitSqueezeFn_elim checkInitSqueeze_ok
  refine Entails.trans ?_ (hFold 4 (b4Args (ab 0) rcAddr col))
  rw [show b4Args (ab 0) rcAddr col = b4ArgsSym.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV) from rfl]
  refine wpBlockStep_of_arm64WpFuncM ?_
  have hBlk4P : (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968)).blocks[4]? = some { params := b4.params, ops := b4.ops.map .orig, term := b4.term } := by
    rw [← MlKemV5BufSim.promoteFn_keptAllocaPlan_blocks]
    simp only [ProofLib.Core.V5.promoteFn, List.getElem?_map, List.getElem?_zipIdx, hB4, Option.map_some, ProofLib.Core.V5.promoteBlock, ProofLib.Core.V5.Mem2RegPlan.empty, ProofLib.Core.V5.promoteOps_empty]
  simp only [ProofLib.Core.V5.evalPromotedBlockStep, hBlk4P]
  have hOpsSplit : b4.ops = b4.ops.take 17 ++ .call 0 1 [9, 5, 3] :: b4.ops.drop 18 := by
    have hLt17 := (List.getElem?_eq_some_iff.mp hOp17).1
    have h17 : b4.ops[17]'hLt17 = .call 0 1 [9, 5, 3] := Option.some.inj (by rw [← List.getElem?_eq_getElem hLt17]; exact hOp17)
    rw [← h17, ← List.drop_eq_getElem_cons hLt17, List.take_append_drop]
  rw [hOpsSplit, List.map_append, ← List.map_reverse, MlKemV5BufSim.evalPromotedOps_append_bind]
  refine Entails.trans (by simp [interpBufMem, ProofLib.Core.V5.interpBufCell, sepConj_emp]; sep_perm :
      _ ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗ (ptsTo rcAddr .discarded keccakRcAtom.bytes ∗ F)) ?_
  change _ ⊢ ProofLib.Core.V5.wpFuncM arm64V4Arch (genKpDivEnvCtx pl) cfg (fun o _ => onExit o) _ _ _
  refine (ProofLib.Core.V5.wpFuncM_bind arm64V4Arch (genKpDivEnvCtx pl) cfg (fun o _ => onExit o) _ _ _ _).symm ▸ ?_
  refine ProofLib.Core.V5.wpFuncM_of_bufFuncMReaches arm64V4Arch (genKpDivEnvCtx pl) cfg (fun o _ => onExit o)
    (bufFuncMReaches_of_stepSOps hPre (sSlotsMatch8_phase1AInit hP1)
      (Q := fun out m' => ∃ st1, out = (ePre.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV), []) ∧
        m' = [.init (ab 0) .full st1] ∧ SSlotsMatch8 (ab 0) rcAddr col rho states extraW sPre st1 ∧ SPreservedOutside8 wPre stack st1)
      fun st1 hSl1 hPr1 => ProofLib.Core.V5.BufFuncMReaches.ret ⟨st1, rfl, rfl, hSl1, hPr1⟩) ?_
  rintro ⟨_, _⟩ m1 ⟨st1, hOut1, rfl, hSl1, hPr1⟩; cases hOut1
  have hP1_1 := phase1AStack_of_sPreservedOutside8 hP1 hSl1.1 hPr1 hWPre'
  simp only [List.map_cons, ProofLib.Core.V5.evalPromotedOps, interpBufMem_cons_init, interpBufMem_nil, sepConj_emp]
  have hCallArgs : ProofLib.V4.envGetList (ePre.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV)) [9, 5, 3] =
      [.int .w64 (ab 0 + BitVec.ofNat 64 17424), .int .w64 0#64, .int .w64 (BitVec.ofNat 64 1632)] := by
    have hG := fun v => sEnvGet_eval (ab0 := ab 0) (rcAddr := rcAddr) (col := col) (rho := rho) (states := states) (extraW := extraW) (extraV := extraV) ePre v
    simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, ProofLib.V4.envGet, List.getD_eq_getElem?_getD, List.getElem?_map, hG, hE9', hE5', hE3']; rfl
  change (ptsTo (ab 0) .full st1 ∗ (ptsTo rcAddr .discarded keccakRcAtom.bytes ∗ F)) ⊢
    ProofLib.Arm64.V5.arm64WpFuncM (genKpDivEnvCtx pl) cfg onExit _ _ (.call 0 1 (ProofLib.V4.envGetList _ [9, 5, 3]) _)
  rw [hCallArgs]
  refine MlKemV5SymEngine.arm64WpFuncM_call_memset_stack (Or.inl ⟨rfl, rfl, Or.inr ⟨(st1.drop 17424).take 1632, rfl⟩⟩)
    (by rw [hSl1.1]; exact hab) (by rw [hSl1.1]; decide) (by rw [hSl1.1]; decide) ?_
  let st2 := ProofLib.Core.V5.updateBytes st1 17424 (List.replicate 1632 0#8)
  have hP1_2 : Phase1AStack (ab 0) rho st2 := Phase1AStack.of_update hP1_1 (by rw [List.length_replicate]; decide) (Or.inr (by decide)) (Or.inr (by decide))
  have hSl2 := sSlotsMatch8_of_updateBytes_disj (uOff := 17424) (uLen := 1632) (newBs := List.replicate 1632 0#8) hSl1 List.length_replicate (by decide) hSPreDisj'
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    show Val.int .w64 (ab 0 + BitVec.ofNat 64 17424) :: ePre.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV) =
      (.w64 (.ptr 17424) :: ePre).map (SVal.eval (ab 0) rcAddr col rho states extraW extraV) from rfl]
  refine Entails.trans (by simp only [interpBufMem_cons_init, interpBufMem_nil, sepConj_emp, st2]; exact Entails.refl _ :
      _ ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full st2] ∗ (ptsTo rcAddr .discarded keccakRcAtom.bytes ∗ F)) ?_
  refine ProofLib.Core.V5.wpFuncM_of_bufFuncMReaches arm64V4Arch (genKpDivEnvCtx pl) cfg (fun o _ => onExit o)
    (bufFuncMReaches_of_stepSOps hPost hSl2
      (Q := fun out m' => ∃ st3, out = StepOutcome.jump 5 ((b5Idxs.map (sEnvGet ePost)).map (SVal.eval (ab 0) rcAddr col rho states extraW extraV)) [] ∧
        m' = [.init (ab 0) .full st3] ∧ SSlotsMatch8 (ab 0) rcAddr col rho states extraW s5 st3 ∧ SPreservedOutside8 wPost st2 st3)
      fun st3 hSl3 hPr3 => by
        simp only [hTerm4, ProofLib.Core.V5.evalPromotedTerm]
        refine ProofLib.Core.V5.BufFuncMReaches.ret ⟨st3, ?_, rfl, hSl3, hPr3⟩
        congr 1; rw [ProofLib.V4.envGetList, List.map_map]
        exact List.map_congr_left fun v _ => by
          simpa [ProofLib.V4.envGet, List.getD_eq_getElem?_getD] using
            sEnvGet_eval (ab0 := ab 0) (rcAddr := rcAddr) (col := col) (rho := rho) (states := states) (extraW := extraW) (extraV := extraV) ePost v) ?_
  rintro out3 m3 ⟨st3, rfl, rfl, hSl3, hPr3⟩; dsimp only
  refine Entails.trans (by simp [interpBufMem, ProofLib.Core.V5.interpBufCell, sepConj_emp]; sep_perm :
      _ ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full st3, .init rcAddr .discarded keccakRcAtom.bytes] ∗ F) ?_
  refine wpJump_of_bufReaches (F := F) (Stop := fun out m' => ∃ stEnd,
    out = .jump 41 (a41.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV)) [] ∧
    m' = [.init (ab 0) .full stEnd, .init rcAddr .discarded keccakRcAtom.bytes] ∧
    Phase1AStack (ab 0) rho stEnd ∧ SSlotsMatch8 (ab 0) rcAddr col rho states extraW s41 stEnd) hFold ?_
    (fun nb nvs nrs mEnd ⟨stEnd, hEq, hMem, hP1End, hSlEnd⟩ => by
      cases hEq; subst hMem; simp only [interpBufMem_cons_init, interpBufMem_nil, sepConj_emp]
      rw [show a41.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV) = b41ArgsVal (ab 0) rcAddr col s0_3 s1_3 s2_3 by
        rw [hA41Eq]; simp only [b41ArgsSym, b41ArgsVal, List.map, SVal.eval, SWord.eval, states, mkTriStates]]
      have hShakeEnd : ∀ r < 3, (stEnd.drop (10032 + 504 * r)).take 504 = shake128FirstBlocks (rho ++ [col.truncate 8, BitVec.ofNat 8 r]) 3 := by
        simp only [checkInitShakeWords, List.all_eq_true, List.mem_range, beq_iff_eq] at hShOk; intro r hr
        have hBlk : ∀ blk < 3, (stEnd.drop (10032 + 504 * r + 168 * blk)).take 168 = CryptoGames.SHA3.keccakExtractRate 21 (states (3 + 3 * blk + r)) :=
          fun blk hblk => keccakExtractRate_21_of_words8 fun j hj => (hSlEnd.2 _ _ (hShOk r hr blk hblk j hj)).2.2
        interval_cases r
        · exact shake128FirstBlocks_3_of_extract hAbs0 hs0_2 hs0_3 (hBlk 0 (by decide)) (hBlk 1 (by decide)) (hBlk 2 (by decide))
        · exact shake128FirstBlocks_3_of_extract hAbs1 hs1_2 hs1_3 (hBlk 0 (by decide)) (hBlk 1 (by decide)) (hBlk 2 (by decide))
        · exact shake128FirstBlocks_3_of_extract hAbs2 hs2_2 hs2_3 (hBlk 0 (by decide)) (hBlk 1 (by decide)) (hBlk 2 (by decide))
      exact Entails.trans (by sep_perm) (hCont stEnd hP1End
        ⟨(hSlEnd.2 29072 _ hC0').2.2, (hSlEnd.2 29080 _ hC1').2.2, (hSlEnd.2 29088 _ hC2').2.2⟩
        (squeezeLiveSlotsFor_of_check hSlEnd hSlOk) ⟨(hSlEnd.2 2112 _ h2112Lo').2.2, (hSlEnd.2 2120 _ h2112Hi').2.2⟩ hShakeEnd))
    (fun _ _ _ ⟨_, hEq, _, _, _⟩ => by cases hEq)
  refine bufReaches_squeezeStages hRun ?_ (phase1AStack_of_sPreservedOutside8 hP1_2 hSl3.1 hPr3 hWPost') hSl3
    fun stEnd hP1End hSlEnd => ProofLib.Core.V5.BufReaches.done _ _ _ _ ⟨stEnd, rfl, rfl, hP1End, hSlEnd⟩
  intro sp i0 i1 o0 o1 hm; simp only [initSqueezeStages, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at hm
  rcases hm with h|h|h|h|h|h <;> cases h
  · exact ⟨checkKeccakLoop_k1, s0_0, s1_0, fun j hj => hs0_0 ▸ initLane_eval (ab 0) rcAddr col hP1.rhoLen states extraW (by decide) hj,
      fun j hj => hs1_0 ▸ initLane_eval (ab 0) rcAddr col hP1.rhoLen states extraW (by decide) hj, hs0_1, hs1_1⟩
  · exact ⟨checkKeccakLoop_k2, s2_0, s2_0, fun j hj => hs2_0 ▸ initLane_eval (ab 0) rcAddr col hP1.rhoLen states extraW (by decide) hj,
      fun j hj => hs2_0 ▸ initLane_eval (ab 0) rcAddr col hP1.rhoLen states extraW (by decide) hj, hs2_1, hs2_1⟩
  · exact ⟨checkKeccakLoop_k3, s0_1, s1_1, fun _ _ => rfl, fun _ _ => rfl, hs0_2, hs1_2⟩
  · exact ⟨checkKeccakLoop_k4, s0_2, s1_2, fun _ _ => rfl, fun _ _ => rfl, hs0_3, hs1_3⟩
  · exact ⟨checkKeccakLoop_k5, s2_1, s2_1, fun _ _ => rfl, fun _ _ => rfl, hs2_2, hs2_2⟩
  · exact ⟨checkKeccakLoop_k6, s2_2, s2_2, fun _ _ => rfl, fun _ _ => rfl, hs2_3, hs2_3⟩

private theorem b98ArgsSym_map_eq (ab0 rcAddr col : BitVec 64) (rho : List (BitVec 8))
    (states : Nat → CryptoGames.SHA3.KeccakState) (extraW : Nat → BitVec 64) (extraV : Nat → Val) (idx : Nat) :
    (b98ArgsSym idx).map (SVal.eval ab0 rcAddr col rho states extraW extraV) = b98ArgsVal ab0 rcAddr col (states idx) := rfl

private theorem step_b84_to_b98
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {F : SepProp}
    (hFold : ∀ b vs, wpBlockStep arm64V4Arch .erased (genKpDivEnvCtx pl) cfg mlkemV5GenKp_l1 ab
      post tailPost (fun o _ => onExit o) jump b vs ⊢ jump b vs)
    {col c0 c1 c2 : BitVec 64} {rho stack : List (BitVec 8)}
    {s0 s1 s2 : CryptoGames.SHA3.KeccakState}
    (hP1 : Phase1AStack (ab 0) rho stack)
    (hLive : SqueezeLiveSlots s0 s1 s2 stack)
    (hCnt : CounterSlots c0 c1 c2 stack)
    (hCont : ∀ stack',
      Phase1AStack (ab 0) rho stack' →
      CounterSlots c0 c1 c2 stack' →
      SqueezeLiveSlotsAtB98 (CryptoGames.SHA3.keccakF1600 s0) (CryptoGames.SHA3.keccakF1600 s1)
        (CryptoGames.SHA3.keccakF1600 s2) stack' →
      (stack'.drop 27888).take 168 = CryptoGames.SHA3.keccakExtractRate 21 (CryptoGames.SHA3.keccakF1600 s0) →
      (stack'.drop 28056).take 168 = CryptoGames.SHA3.keccakExtractRate 21 (CryptoGames.SHA3.keccakF1600 s1) →
      (stack'.drop 28224).take 168 = CryptoGames.SHA3.keccakExtractRate 21 (CryptoGames.SHA3.keccakF1600 s2) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo (genKpDivSymAddr pl 3) .discarded keccakRcAtom.bytes ∗ F) ⊢
        jump 98 (b98ArgsVal (ab 0) (genKpDivSymAddr pl 3) col (CryptoGames.SHA3.keccakF1600 s2))) :
    (ptsTo (ab 0) .full stack ∗ ptsTo (genKpDivSymAddr pl 3) .discarded keccakRcAtom.bytes ∗ F) ⊢
      jump 84 (b84ArgsVal (ab 0) (genKpDivSymAddr pl 3) col s0 s1 s2) := by
  let rcAddr := genKpDivSymAddr pl 3
  obtain ⟨s0', hs0'⟩ : ∃ x, x = CryptoGames.SHA3.keccakF1600 s0 := ⟨_, rfl⟩
  obtain ⟨s1', hs1'⟩ : ∃ x, x = CryptoGames.SHA3.keccakF1600 s1 := ⟨_, rfl⟩
  obtain ⟨s2', hs2'⟩ : ∃ x, x = CryptoGames.SHA3.keccakF1600 s2 := ⟨_, rfl⟩
  rw [← hs0', ← hs1', ← hs2'] at hCont
  let states : Nat → CryptoGames.SHA3.KeccakState | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s0' | 4 => s1' | 5 => s2' | _ => s0
  let extraW : Nat → BitVec 64 | 0 => c0 | 1 => c1 | _ => c2
  let extraV : Nat → Val := fun _ => .int .w64 0#64
  obtain ⟨a98, s98, hRun, hA98Eq, hShOk, hSlOk, hC0', hC1', hC2'⟩ := checkExtraSqueezeFn_elim checkExtraSqueeze_ok
  rw [show b84ArgsVal (ab 0) rcAddr col s0 s1 s2 = (b84ArgsSym 0 1 2).map (SVal.eval (ab 0) rcAddr col rho states extraW extraV) from rfl]
  refine Entails.trans (by simp [interpBufMem, ProofLib.Core.V5.interpBufCell, sepConj_emp]; sep_perm :
      _ ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack, .init rcAddr .discarded keccakRcAtom.bytes] ∗ F) ?_
  refine wpJump_of_bufReaches (F := F) (Stop := fun out m' => ∃ stEnd,
    out = .jump 98 (a98.map (SVal.eval (ab 0) rcAddr col rho states extraW extraV)) [] ∧
    m' = [.init (ab 0) .full stEnd, .init rcAddr .discarded keccakRcAtom.bytes] ∧
    Phase1AStack (ab 0) rho stEnd ∧ SSlotsMatch8 (ab 0) rcAddr col rho states extraW s98 stEnd) hFold ?_
    (fun nb nvs nrs mEnd ⟨stEnd, hEq, hMem, hP1End, hSlEnd⟩ => by
      cases hEq; subst hMem; simp only [interpBufMem_cons_init, interpBufMem_nil, sepConj_emp]
      rw [hA98Eq, b98ArgsSym_map_eq]
      simp only [checkExtraShakeWords, List.all_eq_true, List.mem_range, beq_iff_eq] at hShOk
      exact Entails.trans (by sep_perm) (hCont stEnd hP1End
        ⟨(hSlEnd.2 29072 _ hC0').2.2, (hSlEnd.2 29080 _ hC1').2.2, (hSlEnd.2 29088 _ hC2').2.2⟩
        (squeezeLiveSlotsFor_of_check hSlEnd hSlOk)
        (keccakExtractRate_21_of_words8 fun j hj => by simpa only [Nat.mul_zero, Nat.add_zero, SWord.eval, states] using (hSlEnd.2 _ _ (hShOk 0 (by decide) j hj)).2.2)
        (keccakExtractRate_21_of_words8 fun j hj => by simpa only [Nat.mul_one, Nat.add_zero, SWord.eval, states] using (hSlEnd.2 _ _ (hShOk 1 (by decide) j hj)).2.2)
        (keccakExtractRate_21_of_words8 fun j hj => by simpa only [SWord.eval, states] using (hSlEnd.2 _ _ (hShOk 2 (by decide) j hj)).2.2)))
    (fun _ _ _ ⟨_, hEq, _, _, _⟩ => by cases hEq)
  refine bufReaches_squeezeStages hRun ?_ hP1
    (by simpa [b84InitSlots] using sSlotsMatch8_of_liveTri (ab0 := ab 0) (rcAddr := rcAddr) (col := col) (rho := rho) (states := states) (extraW := extraW) (pfx := []) rfl rfl rfl rfl rfl rfl hLive hCnt (by decide) (fun _ h => nomatch h))
    fun stEnd hP1End hSlEnd => ProofLib.Core.V5.BufReaches.done _ _ _ _ ⟨stEnd, rfl, rfl, hP1End, hSlEnd⟩
  intro sp i0 i1 o0 o1 hm; simp only [extraSqueezeStages, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h|h|h|h|h <;> cases h
  · exact ⟨checkKeccakLoop_ke1, s0, s1, fun _ _ => rfl, fun _ _ => rfl, hs0', hs1'⟩
  · exact ⟨checkKeccakLoop_ke2, s2, s2, fun _ _ => rfl, fun _ _ => rfl, hs2', hs2'⟩

/-! ### Subsection 4c: Verified 34-Block Rejection-Sampling DAG (`B45..B42`, `B102..B99`) via `MlKemV5RejKeccak` -/

private def PreservedOutsideRange (uOff uLen : Nat) (s1 s2 : List (BitVec 8)) : Prop :=
  ∀ off len, (off + len ≤ uOff ∨ uOff + uLen ≤ off) → (s2.drop off).take len = (s1.drop off).take len

private theorem preservedOutsideRange_refl (uOff uLen : Nat) (s : List (BitVec 8)) :
    PreservedOutsideRange uOff uLen s s := fun _ _ _ => rfl

private theorem preservedOutsideRange_trans {uOff uLen : Nat} {s1 s2 s3 : List (BitVec 8)}
    (h12 : PreservedOutsideRange uOff uLen s1 s2) (h23 : PreservedOutsideRange uOff uLen s2 s3) :
    PreservedOutsideRange uOff uLen s1 s3 :=
  fun off len hD => (h23 off len hD).trans (h12 off len hD)

private theorem preservedOutsideRange_updateBytes {uOff uLen off : Nat}
    {s patch : List (BitVec 8)} (hEnd : off + patch.length ≤ s.length)
    (hIn : uOff ≤ off ∧ off + patch.length ≤ uOff + uLen) :
    PreservedOutsideRange uOff uLen s (ProofLib.Core.V5.updateBytes s off patch) := by
  intro qOff qLen hDisj
  exact MlKemV5SymEngine.updateBytes_slice_disjoint hEnd (by omega)

private theorem exists_packHalfwordsLE :
    ∀ (n : Nat) (bs : List (BitVec 8)), bs.length = 2 * n →
      ∃ hws : List (BitVec 16), hws.length = n ∧ LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws = bs
  | 0, [], _ => ⟨[], rfl, rfl⟩
  | n + 1, b0 :: b1 :: rest, h => by
    obtain ⟨hws, hL, hP⟩ := exists_packHalfwordsLE n rest (by simp at h; omega)
    refine ⟨(b1 ++ b0) :: hws, by simp [hL], ?_⟩
    have hLo : (b1 ++ b0).truncate 8 = b0 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hk, decide_true, Bool.true_and, ↓reduceIte]
    have hHi : ((b1 ++ b0) >>> 8).truncate 8 = b1 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hk, decide_true, Bool.true_and, show ¬(8 + k < 8) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    simp [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE_cons, hLo, hHi, hP]
  | 0, _ :: _, h | _ + 1, [], h => by simp at h
  | _ + 1, [_], h => by simp at h; omega

private def mkInitRArgs (nP dstIdx sampIdx inIdx : Nat) : List MlKemV5RejKeccak.RVal :=
  (List.range nP).map fun i =>
    if i == dstIdx then .slotPtr
    else if i == sampIdx then .sampled
    else if i == inIdx then .ldAddr 11
    else .pass i

private def rValEval (ab0 : BitVec 64) (dstOff inOff : Nat) (sampled : BitVec 64)
    (chunk : List (BitVec 8)) (passVals : List Val) (acc : Nat) : MlKemV5RejKeccak.RVal → Val :=
  MlKemV5RejKeccak.RVal.denote passVals sampled.toNat
    (ab0 + BitVec.ofNat 64 dstOff) (ab0 + BitVec.ofNat 64 inOff) chunk acc

private def normGenKpRVal (accIsZero : Bool) (delta : Nat) : MlKemV5RejKeccak.RVal → MlKemV5RejKeccak.RVal
  | .const64 v =>
    if accIsZero && delta == 0 && v == 0#64 then .acc 0
    else if accIsZero && delta == 1 && v == 1#64 then .acc 0
    else .const64 v
  | v => v.unshiftAcc delta

private def expandGenKpRejNode (fn : V4Fn) (exitBid : BlockId) (node : MlKemV5RejKeccak.RejNode) :
    List MlKemV5RejKeccak.RejNode :=
  match fn.blocks[node.bid]? with
  | none => []
  | some blk =>
    match MlKemV5RejKeccak.simRejOps node.accIsZero blk.ops node.envIn.reverse with
    | none => []
    | some (envOut, sts) =>
      let delta := if node.pend.isSome then 1 else 0
      match blk.term with
      | .br tgt argIdxs =>
        if tgt == exitBid then []
        else
          let out := argIdxs.map (MlKemV5RejKeccak.rEnvGet envOut)
          if sts.isEmpty && node.pend.isSome then
            [{ bid := tgt, envIn := out, stage := node.stage, pend := node.pend, accIsZero := node.accIsZero }]
          else
            [{ bid := tgt, envIn := out.map (normGenKpRVal node.accIsZero delta), stage := node.stage,
               pend := none, accIsZero := false }]
      | .condBr cIdx tBid tArgs fBid fArgs =>
        let tOut := (tArgs.map (MlKemV5RejKeccak.rEnvGet envOut)).map (normGenKpRVal node.accIsZero delta)
        let fOut := (fArgs.map (MlKemV5RejKeccak.rEnvGet envOut)).map (normGenKpRVal node.accIsZero delta)
        let az' := node.accIsZero && node.pend.isNone && (node.stage == 0)
        let (accBid, accOut, rejBid, rejOut) :=
          match MlKemV5RejKeccak.rEnvGet envOut cIdx with | .cLt _ => (tBid, tOut, fBid, fOut) | _ => (fBid, fOut, tBid, tOut)
        let nAcc : MlKemV5RejKeccak.RejNode := { bid := accBid, envIn := accOut, stage := node.stage + 1, pend := some node.stage, accIsZero := az' }
        let nRej : MlKemV5RejKeccak.RejNode := { bid := rejBid, envIn := rejOut, stage := node.stage + 1, pend := none, accIsZero := az' }
        (if accBid == exitBid then [] else [nAcc]) ++ (if rejBid == exitBid then [] else [nRej])
      | _ => []

private def buildGenKpRejNodes (fn : V4Fn) (base exitBid : BlockId)
    (initEnv : List MlKemV5RejKeccak.RVal) (fuel : Nat := 64) : List MlKemV5RejKeccak.RejNode :=
  let init : MlKemV5RejKeccak.RejNode := { bid := base, envIn := initEnv, stage := 0, pend := none, accIsZero := true }
  let rec go : Nat → List MlKemV5RejKeccak.RejNode → List (Nat × MlKemV5RejKeccak.RejNode) → List MlKemV5RejKeccak.RejNode
    | 0, acc, _ => acc.reverse
    | _ + 1, acc, [] => acc.reverse
    | k + 1, acc, hd :: tl =>
      let best := tl.foldl (fun b x => if Nat.blt x.1 b.1 then x else b) hd
      let bestN := best.2
      let qRest := (hd :: tl).filter (fun x => x.2.bid != bestN.bid)
      let seen (bid : BlockId) : Bool :=
        bid == bestN.bid || acc.any (fun x => x.bid == bid) || qRest.any (fun x => x.2.bid == bid)
      let qNext := (expandGenKpRejNode fn exitBid bestN).foldl
        (fun wl n' => if seen n'.bid then wl else wl ++ [(MlKemV5RejKeccak.rejAutoRank fn n', n')]) qRest
      go k (bestN :: acc) qNext
  go fuel [] [(MlKemV5RejKeccak.rejAutoRank fn init, init)]

private def checkRejDagFn (fn : V4Fn) (bStart bExit nP dstIdx sampIdx inIdx : Nat) : Bool :=
  let initArgs := mkInitRArgs nP dstIdx sampIdx inIdx
  let exitArgs := initArgs ++ [.acc 0]
  let nodes := buildGenKpRejNodes fn bStart bExit initArgs 64
  match nodes with
  | n0 :: _ =>
    (n0 == { bid := bStart, envIn := initArgs, stage := 0, pend := none, accIsZero := true }) &&
    nodes.all (fun n => Nat.ble n.stage 16 && n.envIn.all MlKemV5RejKeccak.RVal.isLive) &&
    exitArgs.all MlKemV5RejKeccak.RVal.isLive &&
    MlKemV5RejKeccak.checkRejNodes fn bExit exitArgs nodes
  | [] => false

private theorem bufReaches_rejChunk
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bStart bExit nP dstIdx sampIdx inIdx dstOff inOff : Nat} {sampled : BitVec 64}
    {chunk : List (BitVec 8)} {passVals : List Val} {stack : List (BitVec 8)} {extraCells : List ProofLib.Core.V5.BufCell}
    (hChk : checkRejDagFn fn bStart bExit nP dstIdx sampIdx inIdx = true) (_hChunkLen : chunk.length = 24)
    (hStackLen : stack.length = 29968) (hChunkAt : (stack.drop inOff).take 24 = chunk)
    (hInBnd : inOff + 24 ≤ 29968) (hDstBnd : dstOff + 544 ≤ 29968)
    (hDisjIn : inOff + 24 ≤ dstOff ∨ dstOff + 544 ≤ inOff) (hSampLt : sampled.toNat < 256) :
    let initArgs := mkInitRArgs nP dstIdx sampIdx inIdx
    ProofLib.Core.V5.BufReaches (promoteFn fn (keptAllocaPlan 29968)) symAddr ab tls
      (fun out m' => ∃ stack',
        out = .jump bExit (initArgs.map (rValEval (ab 0) dstOff inOff sampled chunk passVals 0) ++
          [.int .w64 (BitVec.ofNat 64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk).length)]) [] ∧
        m' = .init (ab 0) .full stack' :: extraCells ∧ stack'.length = 29968 ∧ PreservedOutsideRange dstOff 544 stack stack')
      bStart (initArgs.map (rValEval (ab 0) dstOff inOff sampled chunk passVals 0))
      [] (.init (ab 0) .full stack :: extraCells) arm64BufRawSem := by
  dsimp only; unfold checkRejDagFn at hChk; dsimp only at hChk
  cases hNodes : buildGenKpRejNodes fn bStart bExit (mkInitRArgs nP dstIdx sampIdx inIdx) 64 with
  | nil => simp [hNodes] at hChk
  | cons n0 rest =>
    rw [hNodes] at hChk; simp only [Bool.and_eq_true, beq_iff_eq] at hChk; rcases hChk with ⟨⟨⟨hN0, hLiveAll⟩, _⟩, hNodesChk⟩
    obtain ⟨hws, hHwsLen, hPack⟩ := exists_packHalfwordsLE 272 ((stack.drop dstOff).take 544) (by simp [hStackLen]; omega)
    have hLive : ∀ n' ∈ n0 :: rest, n'.stage ≤ 16 ∧ ∀ v ∈ n'.envIn, v.isLive = true := fun n' hn' => by
      simpa [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] using List.all_eq_true.mp hLiveAll n' hn'
    refine MlKemV5BufSim.bufReaches_keptAllocaPlan ?_
    have hRun := MlKemV5RejKeccak.bufReaches_rejNodes_flat_of_check (fn := fn) (symAddr := symAddr) (ab := ab) (tls := tls)
      (Stop := fun out m' => ∃ stack',
        out = .jump bExit ((mkInitRArgs nP dstIdx sampIdx inIdx).map (rValEval (ab 0) dstOff inOff sampled chunk passVals 0) ++
          [.int .w64 (BitVec.ofNat 64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk).length)]) [] ∧
        m' = .init (ab 0) .full stack' :: extraCells ∧ stack'.length = 29968 ∧ PreservedOutsideRange dstOff 544 stack stack')
      (exitBid := bExit) (exitEnv := mkInitRArgs nP dstIdx sampIdx inIdx ++ [.acc 0])
      (passVals := passVals) (sampled := sampled.toNat) (hSamp := hSampLt) (stkBase := ab 0) (slotOff := dstOff) (rateOff := inOff)
      (stkLen := 29968) (stkBs := stack) (stkIdx := 0) (rs := []) (nodes := n0 :: rest) (n := n0) (acc := 0)
      (m := .init (ab 0) .full stack :: extraCells)
      hDstBnd hInBnd (by omega) hStackLen (by decide) hNodesChk hLive List.mem_cons_self
      (fun _ => rfl) (Nat.zero_le _) (by rw [hN0]; intro h; cases h) hHwsLen hPack.symm rfl
      fun stkFinal hLenF _ hPresIdx => ProofLib.Core.V5.BufReaches.done _ _ _ _ ⟨stkFinal, by
        congr 1; rw [List.map_append, List.map_singleton]; congr 1
        · exact List.map_congr_left fun r hr => by
            rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; split_ifs <;> simp [rValEval, MlKemV5RejKeccak.RVal.denote]
        · simp [MlKemV5RejKeccak.RVal.denote, hN0, hChunkAt, MlKemV5RejKeccak.rejCandsFrom_0_eq_parseRej12Chunk24],
        rfl, hLenF, fun off len hDisj => MlKemV5SymEngine.list_slice_eq_of_getElem? fun idx hLo hHi => hPresIdx idx (by omega)⟩
    simpa only [hN0, hChunkAt, rValEval] using hRun

private theorem checkRejDag_init_ok :
    checkRejDagFn mlkemV5GenKp_l1 45 42 42 39 38 40 = true := by decide +kernel

private theorem checkRejDag_extra_ok :
    checkRejDagFn mlkemV5GenKp_l1 102 99 39 36 35 37 = true := by decide +kernel

/-! ### Subsection 4c-2: Pure Rejection Fold & Row/Chunk Loop Stepping (`B41..B79`, `B98..B136`) -/

private def rejFoldCount (c0 : Nat) (bs : List (BitVec 8)) : Nat → Nat
  | 0 => c0
  | n + 1 =>
    if c0 < 256 then
      rejFoldCount (c0 + (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 (bs.take 24)).length)
        (bs.drop 24) n
    else rejFoldCount c0 (bs.drop 24) n

private theorem parseRej12Chunk24_length_le_16 (chunk : List (BitVec 8)) :
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk).length ≤ 16 := by
  rw [← MlKemV5RejKeccak.rejCandsFrom_0_eq_parseRej12Chunk24]
  exact MlKemV5RejKeccak.rejCandsFrom_length_le chunk 0

private theorem rejFoldCount_lt_272 {c0 : Nat} {bs : List (BitVec 8)} {n : Nat} (hc : c0 < 272) :
    rejFoldCount c0 bs n < 272 := by
  induction n generalizing c0 bs with
  | zero => exact hc
  | succ n ih =>
    simp only [rejFoldCount]; split_ifs with hLt
    · exact ih (by have := parseRej12Chunk24_length_le_16 (bs.take 24); omega)
    · exact ih hc

private theorem min_256_rejFoldCount {c0 : Nat} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 24 * n) :
    min 256 (rejFoldCount c0 bs n) = min 256 (c0 + (parseRej12Candidates bs).length) := by
  induction n generalizing c0 bs with
  | zero =>
    have hNil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hNil
    simp [rejFoldCount, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_nil]
  | succ n ih =>
    have hTakeLen : (bs.take 24).length = 24 := by simp [List.length_take]; omega
    have hDropLen : (bs.drop 24).length = 24 * n := by simp [List.length_drop]; omega
    have hCand : (parseRej12Candidates bs).length =
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 (bs.take 24)).length +
        (parseRej12Candidates (bs.drop 24)).length := by
      conv_lhs => rw [(List.take_append_drop 24 bs).symm]
      rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_append (by rw [hTakeLen]),
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_eq_chunk24 hTakeLen,
        List.length_append]
    simp only [rejFoldCount]; split_ifs <;> rw [ih hDropLen, hCand] <;> omega

private theorem rejFoldCount_post {c : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hc : c.toNat < 272) (hlen : bs.length = 24 * n) :
    (BitVec.ofNat 64 (rejFoldCount c.toNat bs n)).toNat < 272 ∧
    min 256 (BitVec.ofNat 64 (rejFoldCount c.toNat bs n)).toNat =
      min 256 (c.toNat + (parseRej12Candidates bs).length) := by
  have hLt := rejFoldCount_lt_272 (bs := bs) (n := n) hc
  have hN : (BitVec.ofNat 64 (rejFoldCount c.toNat bs n)).toNat = rejFoldCount c.toNat bs n := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hN]; exact ⟨hLt, min_256_rejFoldCount hlen⟩

private inductive CVal where
  | pass (i : Nat) | ptr (off : Nat) | rowInPtr | inPtr (off : Nat) | dstPtr
  | c64 (v : BitVec 64) | c32 (v : BitVec 32)
  | rowVal | rowPlus1 | rowSub3 | rowShl3 | rowMul544 | cntAddr
  | sampled | delta | sampledPlus | rem | remSub1
  | condSampGe256 | condRemEq1 | condRowEq2 | any
  deriving DecidableEq

private def cGet (env : List CVal) (v : ProofLib.V4.VarId) : CVal := env.getD v .any

private def CVal.eval (ab0 : BitVec 64) (row rowInOff inOff rem : Nat) (sampled delta : BitVec 64)
    (passVals : List Val) : CVal → Val
  | .pass i => passVals.getD i (.int .w64 0#64)
  | .ptr off => .int .w64 (ab0 + BitVec.ofNat 64 off)
  | .rowInPtr => .int .w64 (ab0 + BitVec.ofNat 64 rowInOff)
  | .inPtr off => .int .w64 (ab0 + BitVec.ofNat 64 (inOff + off))
  | .dstPtr => .int .w64 (ab0 + BitVec.ofNat 64 (17424 + 544 * row))
  | .c64 v => .int .w64 v
  | .c32 v => .int .w32 v
  | .rowVal => .int .w64 (BitVec.ofNat 64 row)
  | .rowPlus1 => .int .w64 (BitVec.ofNat 64 (row + 1))
  | .rowSub3 => .int .w64 (BitVec.ofNat 64 (row + 1) - 3#64)
  | .rowShl3 => .int .w64 (BitVec.ofNat 64 (8 * row))
  | .rowMul544 => .int .w64 (BitVec.ofNat 64 (544 * row))
  | .cntAddr => .int .w64 (ab0 + BitVec.ofNat 64 (29072 + 8 * row))
  | .sampled => .int .w64 sampled
  | .delta => .int .w64 delta
  | .sampledPlus => .int .w64 (sampled + delta)
  | .rem => .int .w64 (BitVec.ofNat 64 rem)
  | .remSub1 => .int .w64 (BitVec.ofNat 64 (rem - 1))
  | .condSampGe256 => .bool (decide (256#64 ≤ sampled))
  | .condRemEq1 => .bool (decide (rem = 1))
  | .condRowEq2 => .bool (decide (row = 2))
  | .any => .int .w64 0#64

private def CEnvMatches (ev : CVal → Val) (senv : List CVal) (cenv : List Val) : Prop :=
  senv.length = cenv.length ∧ ∀ v : ProofLib.V4.VarId, cGet senv v ≠ .any → ProofLib.V4.envGet cenv v = ev (cGet senv v)

private def stepCPureVal (p : ProofLib.V4.CorePureOp) (args : List CVal) : Option CVal :=
  match p, args with
  | .const .w64 v, [] => some (.c64 v)
  | .const .w32 v, [] => some (.c32 v)
  | .zext .w32 .w64, [.c32 v] => some (.c64 (v.zeroExtend 64))
  | .bin .or .w64, [.c64 0#64, .rowVal] => some .rowVal
  | .bin .or .w64, [.c64 0#64, .inPtr off] => some (.inPtr off)
  | .bin .mul .w64, [.rowVal, .c64 0x220#64] => some .rowMul544
  | .bin .shl .w64, [.rowVal, .c64 3#64] => some .rowShl3
  | .bin .add .w64, [.ptr 17424, .rowMul544] => some .dstPtr
  | .bin .add .w64, [.ptr 29072, .rowShl3] => some .cntAddr
  | .bin .add .w64, [.rowVal, .c64 1#64] => some .rowPlus1
  | .bin .add .w64, [.inPtr off, .c64 v] => if v.toNat < 1000 then some (.inPtr (off + v.toNat)) else none
  | .bin .add .w64, [.delta, .sampled] | .bin .add .w64, [.sampled, .delta] => some .sampledPlus
  | .bin .sub .w64, [.rem, .c64 1#64] => some .remSub1
  | .bin .sub .w64, [.rowPlus1, .c64 3#64] => some .rowSub3
  | .bin .sub .w64, [_, _] => some .any
  | .cmp .eq .w64, [.remSub1, .c64 0#64] => some .condRemEq1
  | .cmp .eq .w64, [.rowSub3, .c64 0#64] => some .condRowEq2
  | .cmp .eq .w64, [_, _] => some .any
  | .cmp .uge .w64, [.sampled, .c64 0x100#64] => some .condSampGe256
  | .cmp .uge .w64, [_, _] => some .any
  | .cmp .slt .w64, _ | .ovf .subS .w64, _ => some .any
  | _, _ => none

private def stepCOps (allowLoad allowStore : Bool) : List Op → List CVal → Option (List CVal × Bool)
  | [], env => some (env, false)
  | .pure p avs :: rest, env =>
    match stepCPureVal p (avs.map (cGet env)) with
    | some rv => stepCOps allowLoad allowStore rest (rv :: env)
    | none => none
  | .load .w64 av :: rest, env =>
    if allowLoad && cGet env av == .cntAddr then stepCOps allowLoad allowStore rest (.sampled :: env) else none
  | .store .w64 av vv :: rest, env =>
    if allowStore && cGet env av == .cntAddr && cGet env vv == .sampled then
      (stepCOps false false rest env).map fun (e, _) => (e, true)
    else none
  | _ :: _, _ => none

private theorem cEnvMatches_cons {ev : CVal → Val} {senv : List CVal} {cenv : List Val}
    {rv : CVal} {cv : Val} (hM : CEnvMatches ev senv cenv) (hEq : rv ≠ .any → cv = ev rv) :
    CEnvMatches ev (rv :: senv) (cv :: cenv) := by
  refine ⟨by simp [hM.1], fun v hv => ?_⟩
  cases v with
  | zero => exact hEq (by simpa [cGet] using hv)
  | succ v' => simpa [cGet, ProofLib.V4.envGet] using hM.2 v' (by simpa [cGet] using hv)

private theorem stepCPureVal_sound
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {row rowInOff inOff rem : Nat} {sampled delta : BitVec 64} {passVals : List Val}
    {p : ProofLib.V4.CorePureOp} {avs : List ProofLib.V4.VarId} {senv : List CVal} {rv : CVal} {cenv : List Val}
    (hRow : row < 3) (hRem : 1 ≤ rem ∧ rem ≤ 21)
    (hStep : stepCPureVal p (avs.map (cGet senv)) = some rv)
    (hMatch : CEnvMatches (CVal.eval (ab 0) row rowInOff inOff rem sampled delta passVals) senv cenv) :
    CEnvMatches (CVal.eval (ab 0) row rowInOff inOff rem sampled delta passVals) (rv :: senv)
      (ProofLib.V4.evalCorePureOp symAddr ab tls p (ProofLib.V4.envGetList cenv avs) :: cenv) := by
  let ev := CVal.eval (ab 0) row rowInOff inOff rem sampled delta passVals
  have hA0 : avs.map (cGet senv) = [] → ProofLib.V4.envGetList cenv avs = [] := fun h => by cases avs <;> [rfl; simp at h]
  have hA1 : ∀ {x}, avs.map (cGet senv) = [x] → x ≠ .any → ProofLib.V4.envGetList cenv avs = [ev x] := fun h hx => by
    cases avs with | nil => cases h | cons a t => cases t with | cons _ _ => cases h | nil =>
      injection h with ha; simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hMatch.2 a (ha ▸ hx), ha, ev]
  have hA2 : ∀ {x y}, avs.map (cGet senv) = [x, y] → x ≠ .any → y ≠ .any → ProofLib.V4.envGetList cenv avs = [ev x, ev y] := fun h hx hy => by
    cases avs with | nil => cases h | cons a t => cases t with | nil => cases h | cons b t2 => cases t2 with | cons _ _ => cases h | nil =>
      injection h with ha ht; injection ht with hb
      simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hMatch.2 a (ha ▸ hx), hMatch.2 b (hb ▸ hy), ha, hb, ev]
  refine cEnvMatches_cons hMatch fun hNe => ?_
  unfold stepCPureVal at hStep; split at hStep
  all_goals try cases hStep
  all_goals try exact absurd rfl hNe
  · rw [hA0 ‹_›]; exact ProofLib.Core.V5.evalCorePureOp_const ..
  · rw [hA0 ‹_›]; exact ProofLib.Core.V5.evalCorePureOp_const ..
  · rw [hA1 ‹_› (by simp)]; simp [ev, CVal.eval, ProofLib.Core.V5.evalCorePureOp_zext]
  · rw [hA2 ‹_› (by simp) (by simp)]; simp [ev, CVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_or, BitVec.zero_or]
  · rw [hA2 ‹_› (by simp) (by simp)]; simp [ev, CVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_or, BitVec.zero_or]
  · rw [hA2 ‹_› (by simp) (by simp)]; simp only [ev, CVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_mul]
    congr 1; rcases (show row = 0 ∨ row = 1 ∨ row = 2 by omega) with rfl | rfl | rfl <;> rfl
  · rw [hA2 ‹_› (by simp) (by simp)]; simp only [ev, CVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_shl]
    congr 1; rcases (show row = 0 ∨ row = 1 ∨ row = 2 by omega) with rfl | rfl | rfl <;> rfl
  · rw [hA2 ‹_› (by simp) (by simp)]; simp only [ev, CVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_add, MlKemV5SymEngine.bv64_add_ofNat_add]
  · rw [hA2 ‹_› (by simp) (by simp)]; simp only [ev, CVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_add, MlKemV5SymEngine.bv64_add_ofNat_add]
  · rw [hA2 ‹_› (by simp) (by simp)]; simp only [ev, CVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_add]
    congr 1; rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  · split at hStep <;> [cases hStep; cases hStep]
    rw [hA2 ‹_› (by simp) (by simp)]; simp only [ev, CVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_add]
    congr 1; rw [BitVec.add_assoc]; congr 1; rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]; congr 1
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [hA2 ‹_› (by simp) (by simp)]; simp only [ev, CVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_add]; congr 1; exact BitVec.add_comm _ _
  · rw [hA2 ‹_› (by simp) (by simp)]; simp only [ev, CVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_add]
  · rw [hA2 ‹_› (by simp) (by simp)]; simp only [ev, CVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_sub]
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, ProofLib.V4.W.bits,
      Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64), Nat.mod_eq_of_lt (by omega : rem - 1 < 2 ^ 64)]; omega
  · rw [hA2 ‹_› (by simp) (by simp)]; simp only [ev, CVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_sub]
  · rw [hA2 ‹_› (by simp) (by simp)]; simp only [ev, CVal.eval, ProofLib.Core.V5.evalCorePureOp_cmp_eq]; congr 1
    by_cases h1 : rem = 1
    · subst h1; decide
    · simp [h1, beq_false_of_ne (fun heq : BitVec.ofNat 64 (rem - 1) = 0#64 => by have hT := congrArg BitVec.toNat heq; simp at hT; omega)]
  · rw [hA2 ‹_› (by simp) (by simp)]; simp only [ev, CVal.eval, ProofLib.Core.V5.evalCorePureOp_cmp_eq]
    congr 1; rcases (show row = 0 ∨ row = 1 ∨ row = 2 by omega) with rfl | rfl | rfl <;> decide
  · rw [hA2 ‹_› (by simp) (by simp)]; simp only [ev, CVal.eval, ProofLib.Core.V5.evalCorePureOp_cmp_uge]; rfl

private theorem bufFuncMReaches_of_stepCOps
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {row rowInOff inOff rem : Nat} {sampled delta : BitVec 64} {passVals : List Val}
    {allowLoad allowStore didStore : Bool} {ops : List Op} {senv senv' : List CVal}
    {cenv : List Val} {stack : List (BitVec 8)} {extraCells : List ProofLib.Core.V5.BufCell}
    {rest : List ProofLib.Core.V5.PromotedOp} {α : Type}
    {k : List Val → ProofLib.Core.V5.RegEnv → ProofLib.Core.V5.FuncM α} {Q : α → ProofLib.Core.V5.BufMem → Prop}
    (hRow : row < 3) (hRem : 1 ≤ rem ∧ rem ≤ 21) (hStackLen : stack.length = 29968)
    (hCntRead : allowLoad = true → (stack.drop (29072 + 8 * row)).take 8 = Val.encodeLE .w64 (.int .w64 sampled))
    (hStep : stepCOps allowLoad allowStore ops senv = some (senv', didStore))
    (hMatch : CEnvMatches (CVal.eval (ab 0) row rowInOff inOff rem sampled delta passVals) senv cenv)
    (hCont : ∀ stack' cenv', stack'.length = 29968 → (didStore = false → stack' = stack) →
      (didStore = true → PreservedOutsideRange (29072 + 8 * row) 8 stack stack' ∧
        (stack'.drop (29072 + 8 * row)).take 8 = Val.encodeLE .w64 (.int .w64 sampled)) →
      CEnvMatches (CVal.eval (ab 0) row rowInOff inOff rem sampled delta passVals) senv' cenv' →
      ProofLib.Core.V5.BufFuncMReaches (.init (ab 0) .full stack' :: extraCells)
        (ProofLib.Core.V5.evalPromotedOps symAddr ab tls rest cenv' [] k) Q arm64BufRawSem) :
    ProofLib.Core.V5.BufFuncMReaches (.init (ab 0) .full stack :: extraCells)
      (ProofLib.Core.V5.evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) cenv [] k) Q arm64BufRawSem := by
  induction ops generalizing allowLoad allowStore didStore senv cenv stack with
  | nil => simp only [stepCOps, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩; exact hCont stack cenv hStackLen (fun _ => rfl) (fun h => by cases h) hMatch
  | cons op tl ih =>
    simp only [List.map_cons, List.cons_append]
    cases op with
    | pure p avs =>
      simp only [stepCOps] at hStep; cases hP : stepCPureVal p (avs.map (cGet senv)) with | none => simp [hP] at hStep | some rv =>
      simp only [hP] at hStep; exact ih hStackLen hCntRead hStep (stepCPureVal_sound hRow hRem hP hMatch) hCont
    | load w av =>
      cases w <;> simp only [stepCOps] at hStep <;> try cases hStep
      split at hStep; swap; · cases hStep
      rename_i hCond; simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      have hAddr : (ProofLib.V4.envGet cenv av).as64 = ab 0 + BitVec.ofNat 64 (29072 + 8 * row) := by
        rw [hMatch.2 av (by rw [hCond.2]; simp), hCond.2]; rfl
      exact ProofLib.Core.V5.BufFuncMReaches.load_at (idx := 0) rfl
        (by rw [hAddr, ProofLib.Core.V5.BufCell.read_init_at (ab 0) .full stack (29072 + 8 * row) .w64
              (by rw [hStackLen]; decide) (by rw [hStackLen]; simp [ProofLib.V4.MemW.bytes]; omega),
              hCntRead hCond.1, ProofLib.V4.Val.decodeLE_encodeLE .w64 rfl]; rfl)
        (ih hStackLen hCntRead hStep (cEnvMatches_cons hMatch fun _ => rfl) hCont)
    | store w av vv =>
      cases w <;> simp only [stepCOps] at hStep <;> try cases hStep
      split at hStep; swap; · cases hStep
      rename_i hCond; simp only [Bool.and_eq_true, beq_iff_eq, Option.map_eq_some_iff] at hCond hStep
      rcases hStep with ⟨⟨e2, ds2⟩, hTail, hPair⟩; cases hPair
      have hAddr : (ProofLib.V4.envGet cenv av).as64 = ab 0 + BitVec.ofNat 64 (29072 + 8 * row) := by
        rw [hMatch.2 av (by rw [hCond.1.2]; simp), hCond.1.2]; rfl
      have hVal : ProofLib.V4.envGet cenv vv = .int .w64 sampled := by rw [hMatch.2 vv (by rw [hCond.2]; simp), hCond.2]; rfl
      let stack1 := ProofLib.Core.V5.updateBytes stack (29072 + 8 * row) (Val.encodeLE .w64 (.int .w64 sampled))
      have hEncLen : (Val.encodeLE .w64 (.int .w64 sampled)).length = 8 := rfl
      have hLen1 : stack1.length = 29968 := by rw [MlKemV5SymEngine.updateBytes_length (by rw [hStackLen, hEncLen]; omega), hStackLen]
      have hPr1 : PreservedOutsideRange (29072 + 8 * row) 8 stack stack1 := preservedOutsideRange_updateBytes (by rw [hStackLen, hEncLen]; omega) (by omega)
      have hAt1 : (stack1.drop (29072 + 8 * row)).take 8 = Val.encodeLE .w64 (.int .w64 sampled) := by
        simpa [stack1, hEncLen] using MlKemV5SymEngine.updateBytes_slice_eq (bs := stack) (off := 29072 + 8 * row) (patch := Val.encodeLE .w64 (.int .w64 sampled)) (by rw [hStackLen, hEncLen]; omega)
      have hDs2F : ds2 = false := by
        have hNo : ∀ {l : List Op} {e e' : List CVal} {d : Bool}, stepCOps false false l e = some (e', d) → d = false := fun {l} => by
          induction l with
          | nil => intro _ _ _ h; simp [stepCOps] at h; exact h.2
          | cons o _ ih2 =>
            intro e _ _ h; cases o with
            | pure p a =>
              cases hp : stepCPureVal p (a.map (cGet e)) with
              | none => simp [stepCOps, hp] at h
              | some rv => simp only [stepCOps, hp] at h; exact ih2 h
            | load w _ | store w _ _ => cases w <;> simp [stepCOps] at h
            | _ => simp [stepCOps] at h
        exact hNo hTail
      exact ProofLib.Core.V5.BufFuncMReaches.store_at (idx := 0) (cs' := [.init (ab 0) .full stack1]) rfl
        (by rw [hAddr, hVal]; exact ProofLib.Core.V5.BufCell.write_init_at (ab 0) stack (29072 + 8 * row) .w64 (.int .w64 sampled)
              (by rw [hStackLen]; decide) (by rw [hStackLen]; simp [ProofLib.V4.MemW.bytes]; omega))
        (ih hLen1 (fun h => by cases h) hTail hMatch fun st2 ce2 hL2 hEq2 _ hM2 =>
          hCont st2 ce2 hL2 (fun h => by cases h) (fun _ => hEq2 hDs2F ▸ ⟨hPr1, hAt1⟩) hM2)
    | _ => simp [stepCOps] at hStep

private def b79ArgsVal (ab0 rcAddr col : BitVec 64)
    (s0 s1 s2 : CryptoGames.SHA3.KeccakState) : List Val :=
  let a := b41ArgsVal ab0 rcAddr col s0 s1 s2
  a.take 1 ++ (a.drop 2).take 29 ++ a.drop 32

private def b136ArgsVal (ab0 rcAddr col : BitVec 64)
    (s2 : CryptoGames.SHA3.KeccakState) : List Val :=
  let a := b98ArgsVal ab0 rcAddr col s2
  a.take 1 ++ (a.drop 2).take 31

private def cValListEq (p : CVal → CVal → Bool) (xs ys : List CVal) : Bool :=
  xs.length == ys.length && (List.zipWith p xs ys).all id

private theorem map_cVal_eq_of_listEq {p : CVal → CVal → Bool} {f g : CVal → Val}
    {xs ys : List CVal} (h : cValListEq p xs ys = true)
    (hSound : ∀ a b, p a b = true → f a = g b) : xs.map f = ys.map g := by
  simp only [cValListEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hL, hZ⟩
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at hL
  | cons x xs ih =>
    cases ys with | nil => simp at hL | cons y ys =>
      simp only [List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true, id_eq] at hZ
      exact congrArg₂ List.cons (hSound x y hZ.1) (ih (by simpa using hL) hZ.2)

private def CVal.isConstOrPass : CVal → Bool
  | .pass _ | .ptr _ | .c64 _ | .c32 _ => true
  | _ => false

private def cEqRowStart (nChunks : Nat) : CVal → CVal → Bool
  | .inPtr 0, .rowInPtr => true
  | .c64 v, .rem => v == BitVec.ofNat 64 nChunks
  | x, y => x == y && x != .rem && x != .remSub1 && x != .condRemEq1

private def cEqChunkEnd : CVal → CVal → Bool
  | .rowInPtr, .inPtr 0 => true
  | .inPtr _, _ => false
  | x, y => x == y

private def cEqRowNext (stride : Nat) : CVal → CVal → Bool
  | .rowPlus1, .rowVal => true
  | .inPtr k, .inPtr 0 => k == stride
  | x, y => x == y && x.isConstOrPass

private def cEqChunkPlus : CVal → CVal → Bool
  | .sampledPlus, .sampled => true
  | x, y => x == y && x != .sampled && x != .delta && x != .sampledPlus && x != .condSampGe256

private def cEqChunkNext : CVal → CVal → Bool
  | .inPtr k, .inPtr j => k == j + 24
  | .remSub1, .rem => true
  | .inPtr _, _ | _, .inPtr _ => false
  | x, y => x == y && x != .rem && x != .remSub1 && x != .condRemEq1

private def checkCBrBlock (fn : V4Fn) (bid : BlockId) (allowLoad : Bool)
    (inArgs : List CVal) (nb : BlockId) (outArgs : List CVal) : Bool :=
  match fn.blocks[bid]? with
  | some blk =>
    match stepCOps allowLoad false blk.ops inArgs.reverse, blk.term with
    | some (env', false), .br nb' aIdxs => nb' == nb && aIdxs.map (cGet env') == outArgs
    | _, _ => false
  | none => false

private def checkCCondBlock (fn : V4Fn) (bid : BlockId) (allowStore : Bool)
    (inArgs : List CVal) (cond : CVal) (tb : BlockId) (tArgs : List CVal)
    (eb : BlockId) (eArgs : List CVal) : Bool :=
  match fn.blocks[bid]? with
  | some blk =>
    match stepCOps false allowStore blk.ops inArgs.reverse, blk.term with
    | some (env', ds), .condBr cv tb' ta eb' ea =>
      ds == allowStore && tb' == tb && eb' == eb && cGet env' cv == cond &&
      ta.map (cGet env') == tArgs && ea.map (cGet env') == eArgs
    | _, _ => false
  | none => false

private structure RejRowLoopSpec where
  bRowHdr : BlockId
  bChunkHdr : BlockId
  bDagStart : BlockId
  bDagExit : BlockId
  bChunkTail : BlockId
  bRowTail : BlockId
  bLoopExit : BlockId
  nChunks : Nat
  stride : Nat
  inBase : Nat
  dstIdx : Nat
  sampIdx : Nat
  inChunkIdx : Nat
  rowArgs : List CVal
  rowArgsNext : List CVal
  rowToChunkArgs : List CVal
  chunkArgs : List CVal
  chunkArgsPlus : List CVal
  chunkArgsNext : List CVal
  rowTailArgs : List CVal
  chunkToRowTailArgs : List CVal
  exitArgs : List CVal

private def checkRejRowLoopFn (fn : V4Fn) (sp : RejRowLoopSpec) : Bool :=
  checkCBrBlock fn sp.bRowHdr true sp.rowArgs sp.bChunkHdr sp.rowToChunkArgs &&
  checkCCondBlock fn sp.bChunkHdr false sp.chunkArgs .condSampGe256 sp.bChunkTail sp.chunkArgs sp.bDagStart sp.chunkArgs &&
  checkCBrBlock fn sp.bDagExit false (sp.chunkArgs ++ [.delta]) sp.bChunkTail sp.chunkArgsPlus &&
  checkCCondBlock fn sp.bChunkTail false sp.chunkArgs .condRemEq1 sp.bRowTail sp.chunkToRowTailArgs sp.bChunkHdr sp.chunkArgsNext &&
  checkCCondBlock fn sp.bRowTail true sp.rowTailArgs .condRowEq2 sp.bLoopExit sp.exitArgs sp.bRowHdr sp.rowArgsNext &&
  [sp.rowArgs, sp.chunkArgs, sp.rowTailArgs, sp.exitArgs, sp.rowArgsNext,
   sp.chunkArgsPlus, sp.chunkArgsNext, sp.rowToChunkArgs, sp.chunkToRowTailArgs].all (·.all (· != .any)) &&
  sp.chunkArgs.all (fun v => v != .delta && v != .sampledPlus) &&
  sp.rowArgs.all (fun v => v != .sampled && v != .sampledPlus && v != .condSampGe256) &&
  cValListEq (cEqRowStart sp.nChunks) sp.rowToChunkArgs sp.chunkArgs &&
  cValListEq cEqChunkEnd sp.chunkToRowTailArgs sp.rowTailArgs &&
  cValListEq (cEqRowNext sp.stride) sp.rowArgsNext sp.rowArgs &&
  cValListEq cEqChunkPlus sp.chunkArgsPlus sp.chunkArgs &&
  cValListEq cEqChunkNext sp.chunkArgsNext sp.chunkArgs &&
  sp.exitArgs.all CVal.isConstOrPass

private def mkInitRowBase (v1 v31 : CVal) : List CVal :=
  (List.range 37).map fun i =>
    if i == 1 then v1 else if i == 4 then .c64 0x220#64 else if i == 5 then .c64 0x100#64
    else if i == 8 then .ptr 29072 else if i == 10 then .ptr 17424 else if i == 31 then v31 else .pass i

private def initRowLoopSpec : RejRowLoopSpec where
  bRowHdr := 41; bChunkHdr := 44; bDagStart := 45; bDagExit := 42
  bChunkTail := 43; bRowTail := 40; bLoopExit := 79
  nChunks := 21; stride := 504; inBase := 10043
  dstIdx := 39; sampIdx := 38; inChunkIdx := 40
  rowArgs := mkInitRowBase .rowVal (.inPtr 0)
  rowArgsNext := mkInitRowBase .rowPlus1 (.inPtr 504)
  rowToChunkArgs := mkInitRowBase .rowPlus1 (.inPtr 0) ++ [.rowVal, .sampled, .dstPtr, .inPtr 0, .c64 21#64]
  chunkArgs := mkInitRowBase .rowPlus1 .rowInPtr ++ [.rowVal, .sampled, .dstPtr, .inPtr 0, .rem]
  chunkArgsPlus := mkInitRowBase .rowPlus1 .rowInPtr ++ [.rowVal, .sampledPlus, .dstPtr, .inPtr 0, .rem]
  chunkArgsNext := mkInitRowBase .rowPlus1 .rowInPtr ++ [.rowVal, .sampled, .dstPtr, .inPtr 24, .remSub1]
  chunkToRowTailArgs := mkInitRowBase .rowPlus1 .rowInPtr ++ [.rowVal, .sampled]
  rowTailArgs := mkInitRowBase .rowPlus1 (.inPtr 0) ++ [.rowVal, .sampled]
  exitArgs := ((List.range 37).filter (fun i => i != 1 && i != 31)).map fun i =>
    if i == 4 then .c64 0x220#64 else if i == 5 then .c64 0x100#64
    else if i == 8 then .ptr 29072 else if i == 10 then .ptr 17424 else .pass i

private def mkExtraRowPfx (v1 : CVal) : List CVal :=
  ((List.range 28).map fun i =>
    if i == 1 then v1 else if i == 4 then .c64 0x220#64 else if i == 5 then .c64 0x100#64
    else if i == 9 then .ptr 29072 else if i == 11 then .ptr 17424 else .pass i) ++
  [.rowVal] ++ (List.range 5).map (fun j => .pass (28 + j))

private def extraRowLoopSpec : RejRowLoopSpec where
  bRowHdr := 98; bChunkHdr := 101; bDagStart := 102; bDagExit := 99
  bChunkTail := 100; bRowTail := 97; bLoopExit := 136
  nChunks := 7; stride := 168; inBase := 27899
  dstIdx := 36; sampIdx := 35; inChunkIdx := 37
  rowArgs := (List.range 34).map fun i =>
    if i == 1 then .inPtr 0 else if i == 4 then .c64 0x220#64 else if i == 5 then .c64 0x100#64
    else if i == 9 then .ptr 29072 else if i == 11 then .ptr 17424 else if i == 33 then .rowVal else .pass i
  rowArgsNext := (List.range 34).map fun i =>
    if i == 1 then .inPtr 168 else if i == 4 then .c64 0x220#64 else if i == 5 then .c64 0x100#64
    else if i == 9 then .ptr 29072 else if i == 11 then .ptr 17424 else if i == 33 then .rowPlus1 else .pass i
  rowToChunkArgs := mkExtraRowPfx (.inPtr 0) ++ [.rowPlus1, .sampled, .dstPtr, .inPtr 0, .c64 7#64]
  chunkArgs := mkExtraRowPfx .rowInPtr ++ [.rowPlus1, .sampled, .dstPtr, .inPtr 0, .rem]
  chunkArgsPlus := mkExtraRowPfx .rowInPtr ++ [.rowPlus1, .sampledPlus, .dstPtr, .inPtr 0, .rem]
  chunkArgsNext := mkExtraRowPfx .rowInPtr ++ [.rowPlus1, .sampled, .dstPtr, .inPtr 24, .remSub1]
  chunkToRowTailArgs := mkExtraRowPfx .rowInPtr ++ [.rowPlus1, .sampled]
  rowTailArgs := mkExtraRowPfx (.inPtr 0) ++ [.rowPlus1, .sampled]
  exitArgs := ((List.range 33).filter (fun i => i != 1)).map fun i =>
    if i == 4 then .c64 0x220#64 else if i == 5 then .c64 0x100#64
    else if i == 9 then .ptr 29072 else if i == 11 then .ptr 17424 else .pass i

private theorem checkRejRowLoop_init_ok : checkRejRowLoopFn mlkemV5GenKp_l1 initRowLoopSpec = true := by decide +kernel
private theorem checkRejRowLoop_extra_ok : checkRejRowLoopFn mlkemV5GenKp_l1 extraRowLoopSpec = true := by decide +kernel

private theorem cEnvGetList_eq_map {ev : CVal → Val} {senv : List CVal} {cenv : List Val}
    {idxs : List ProofLib.V4.VarId}
    (hM : CEnvMatches ev senv cenv) (hNoAny : ∀ v ∈ idxs.map (cGet senv), v ≠ .any) :
    ProofLib.V4.envGetList cenv idxs = (idxs.map (cGet senv)).map ev := by
  induction idxs with
  | nil => rfl
  | cons v vs ih =>
    simp only [ProofLib.V4.envGetList, List.map_cons, List.cons.injEq]
    exact ⟨hM.2 v (hNoAny _ List.mem_cons_self), ih fun u hu => hNoAny u (List.mem_cons_of_mem _ hu)⟩

private theorem cEnvMatches_reverse {ev : CVal → Val} {xs : List CVal} :
    CEnvMatches ev xs.reverse (xs.map ev).reverse := by
  refine ⟨by simp, fun v hNe => ?_⟩
  simp only [cGet, ProofLib.V4.envGet, List.getD_eq_getElem?_getD] at hNe ⊢
  by_cases hv : v < xs.length
  · simp [List.getElem?_eq_getElem (by simp [hv] : v < xs.reverse.length),
      List.getElem?_eq_getElem (by simp [hv] : v < (xs.map ev).reverse.length), List.getElem_reverse]
  · have hGe : xs.reverse.length ≤ v := by rw [List.length_reverse]; exact Nat.le_of_not_lt hv
    simp [List.getElem?_eq_none hGe] at hNe

private theorem bufReaches_of_checkCBrBlock
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : ProofLib.Core.V5.StepOutcome → ProofLib.Core.V5.BufMem → Prop}
    {bid nb : BlockId} {allowLoad : Bool} {inArgs outArgs : List CVal}
    {row rowInOff inOff rem : Nat} {samp del : BitVec 64} {pv : List Val}
    {st : List (BitVec 8)} {extraCells : List ProofLib.Core.V5.BufCell}
    (hChk : checkCBrBlock fn bid allowLoad inArgs nb outArgs = true) (hNoOut : ∀ v ∈ outArgs, v ≠ .any)
    (hRow : row < 3) (hRem : 1 ≤ rem ∧ rem ≤ 21) (hStLen : st.length = 29968)
    (hCntRead : allowLoad = true → (st.drop (29072 + 8 * row)).take 8 = Val.encodeLE .w64 (.int .w64 samp))
    (hNext : ProofLib.Core.V5.BufReaches (promoteFn fn (keptAllocaPlan 29968)) symAddr ab tls Stop
      nb (outArgs.map (CVal.eval (ab 0) row rowInOff inOff rem samp del pv)) [] (.init (ab 0) .full st :: extraCells) arm64BufRawSem) :
    ProofLib.Core.V5.BufReaches (promoteFn fn (keptAllocaPlan 29968)) symAddr ab tls Stop
      bid (inArgs.map (CVal.eval (ab 0) row rowInOff inOff rem samp del pv)) [] (.init (ab 0) .full st :: extraCells) arm64BufRawSem := by
  unfold checkCBrBlock at hChk; cases hBlk : fn.blocks[bid]? with | none => simp [hBlk] at hChk | some blk =>
  simp only [hBlk] at hChk; split at hChk; swap; · cases hChk
  rename_i env' nb' aIdxs hOp hTm; simp only [Bool.and_eq_true, beq_iff_eq] at hChk; rcases hChk with ⟨rfl, hMap⟩
  refine ProofLib.Core.V5.BufReaches.step_blk_eq hBlk (ProofLib.Core.V5.promoteBlock_ops_empty (keptAllocaPlan 29968) bid blk rfl rfl) ?_
  rw [show blk.ops.map ProofLib.Core.V5.PromotedOp.orig = blk.ops.map ProofLib.Core.V5.PromotedOp.orig ++ [] from (List.append_nil _).symm]
  refine bufFuncMReaches_of_stepCOps hRow hRem hStLen hCntRead hOp cEnvMatches_reverse fun st1 ce1 _ hEq _ hM1 => ?_
  cases hEq rfl; simp only [ProofLib.Core.V5.evalPromotedOps, hTm, ProofLib.Core.V5.evalPromotedTerm]
  exact ProofLib.Core.V5.BufFuncMReaches.ret (by rw [cEnvGetList_eq_map hM1 (hMap ▸ hNoOut), hMap]; exact hNext)

private theorem bufReaches_of_checkCCondBlock
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : ProofLib.Core.V5.StepOutcome → ProofLib.Core.V5.BufMem → Prop}
    {bid tb eb : BlockId} {allowStore : Bool} {inArgs tArgs eArgs : List CVal} {cond : CVal}
    {row rowInOff inOff rem : Nat} {samp del : BitVec 64} {pv : List Val}
    {bCond : Bool} {st : List (BitVec 8)} {extraCells : List ProofLib.Core.V5.BufCell}
    (hChk : checkCCondBlock fn bid allowStore inArgs cond tb tArgs eb eArgs = true) (hCondNe : cond ≠ .any)
    (hCondVal : CVal.eval (ab 0) row rowInOff inOff rem samp del pv cond = .bool bCond)
    (hNoT : ∀ v ∈ tArgs, v ≠ .any) (hNoE : ∀ v ∈ eArgs, v ≠ .any)
    (hRow : row < 3) (hRem : 1 ≤ rem ∧ rem ≤ 21) (hStLen : st.length = 29968)
    (hNext : ∀ st', st'.length = 29968 → (allowStore = false → st' = st) →
      (allowStore = true → PreservedOutsideRange (29072 + 8 * row) 8 st st' ∧
        (st'.drop (29072 + 8 * row)).take 8 = Val.encodeLE .w64 (.int .w64 samp)) →
      ProofLib.Core.V5.BufReaches (promoteFn fn (keptAllocaPlan 29968)) symAddr ab tls Stop
        (if bCond then tb else eb) ((if bCond then tArgs else eArgs).map (CVal.eval (ab 0) row rowInOff inOff rem samp del pv))
        [] (.init (ab 0) .full st' :: extraCells) arm64BufRawSem) :
    ProofLib.Core.V5.BufReaches (promoteFn fn (keptAllocaPlan 29968)) symAddr ab tls Stop
      bid (inArgs.map (CVal.eval (ab 0) row rowInOff inOff rem samp del pv)) [] (.init (ab 0) .full st :: extraCells) arm64BufRawSem := by
  unfold checkCCondBlock at hChk; cases hBlk : fn.blocks[bid]? with | none => simp [hBlk] at hChk | some blk =>
  simp only [hBlk] at hChk; split at hChk; swap; · cases hChk
  rename_i env' ds cv tb' ta eb' ea hOp hTm; simp only [Bool.and_eq_true, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hCv⟩, hTa⟩, hEa⟩
  refine ProofLib.Core.V5.BufReaches.step_blk_eq hBlk (ProofLib.Core.V5.promoteBlock_ops_empty (keptAllocaPlan 29968) bid blk rfl rfl) ?_
  rw [show blk.ops.map ProofLib.Core.V5.PromotedOp.orig = blk.ops.map ProofLib.Core.V5.PromotedOp.orig ++ [] from (List.append_nil _).symm]
  refine bufFuncMReaches_of_stepCOps hRow hRem hStLen (fun h => by cases h) hOp cEnvMatches_reverse fun st1 ce1 hL1 hEq1 hSt1 hM1 => ?_
  simp only [ProofLib.Core.V5.evalPromotedOps, hTm, ProofLib.Core.V5.evalPromotedTerm, hM1.2 cv (hCv ▸ hCondNe), hCv, hCondVal, ProofLib.V4.Val.asBool]
  cases bCond
  · simp only [Bool.false_eq_true, ↓reduceIte]; apply ProofLib.Core.V5.BufFuncMReaches.ret
    rw [cEnvGetList_eq_map hM1 (hEa ▸ hNoE), hEa]; simpa using hNext st1 hL1 hEq1 hSt1
  · simp only [↓reduceIte]; apply ProofLib.Core.V5.BufFuncMReaches.ret
    rw [cEnvGetList_eq_map hM1 (hTa ▸ hNoT), hTa]; simpa using hNext st1 hL1 hEq1 hSt1

private theorem bufReaches_rejRowLoop
    {fn : V4Fn} {sp : RejRowLoopSpec}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {passVals : List Val} {c0 c1 c2 : BitVec 64} {bs0 bs1 bs2 : List (BitVec 8)}
    {stack : List (BitVec 8)} {extraCells : List ProofLib.Core.V5.BufCell}
    (hLoop : checkRejRowLoopFn fn sp = true)
    (hDag : checkRejDagFn fn sp.bDagStart sp.bDagExit sp.chunkArgs.length sp.dstIdx sp.sampIdx sp.inChunkIdx = true)
    (hNChunks : 1 ≤ sp.nChunks ∧ sp.nChunks ≤ 21 ∧ sp.stride = 24 * sp.nChunks)
    (hInBase : 11 ≤ sp.inBase ∧ sp.inBase - 11 + 3 * sp.stride ≤ 29968 ∧
      (sp.inBase - 11 + 3 * sp.stride ≤ 17424 ∨ 19056 ≤ sp.inBase - 11) ∧
      (sp.inBase - 11 + 3 * sp.stride ≤ 29072 ∨ 29096 ≤ sp.inBase - 11))
    (hDstIdx : sp.chunkArgs[sp.dstIdx]? = some .dstPtr)
    (hSampIdx : sp.chunkArgs[sp.sampIdx]? = some .sampled)
    (hInIdx : sp.chunkArgs[sp.inChunkIdx]? = some (.inPtr 0))
    (hStackLen : stack.length = 29968) (hCnt : CounterSlots c0 c1 c2 stack)
    (hCLt : c0.toNat < 272 ∧ c1.toNat < 272 ∧ c2.toNat < 272)
    (hBs : (stack.drop (sp.inBase - 11)).take sp.stride = bs0 ∧
           (stack.drop (sp.inBase - 11 + sp.stride)).take sp.stride = bs1 ∧
           (stack.drop (sp.inBase - 11 + 2 * sp.stride)).take sp.stride = bs2) :
    let c0' := BitVec.ofNat 64 (rejFoldCount c0.toNat bs0 sp.nChunks)
    let c1' := BitVec.ofNat 64 (rejFoldCount c1.toNat bs1 sp.nChunks)
    let c2' := BitVec.ofNat 64 (rejFoldCount c2.toNat bs2 sp.nChunks)
    ProofLib.Core.V5.BufReaches (promoteFn fn (keptAllocaPlan 29968)) symAddr ab tls
      (fun out m' => ∃ stack',
        out = .jump sp.bLoopExit (sp.exitArgs.map (CVal.eval (ab 0) 0 sp.inBase sp.inBase 1 0#64 0#64 passVals)) [] ∧
        m' = .init (ab 0) .full stack' :: extraCells ∧ stack'.length = 29968 ∧
        CounterSlots c0' c1' c2' stack' ∧
        (∀ off len, off + len ≤ 29968 → (off + len ≤ 17424 ∨ 19056 ≤ off) →
          (off + len ≤ 29072 ∨ 29096 ≤ off) → (stack'.drop off).take len = (stack.drop off).take len))
      sp.bRowHdr (sp.rowArgs.map (CVal.eval (ab 0) 0 sp.inBase sp.inBase 1 0#64 0#64 passVals))
      [] (.init (ab 0) .full stack :: extraCells) arm64BufRawSem := by
  unfold checkRejRowLoopFn at hLoop
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hLoop
  rcases hLoop with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hRowHdr, hChunkHdr⟩, hDagExit⟩, hChunkTail⟩, hRowTail⟩,
    ⟨hNoRow, hNoChunk, hNoRowTail, hNoExit, hNoRowNext, hNoChunkPlus, hNoChunkNext, hNoR2C, hNoC2RT⟩⟩,
    hNoDel⟩, hNoRowSamp⟩, hR2C⟩, hC2RT⟩, hRN⟩, hCP⟩, hCN⟩, hExitC⟩
  have hAllNe : ∀ {l : List CVal}, l.all (· != .any) = true → ∀ v ∈ l, v ≠ .any := fun h v hv => by simpa using List.all_eq_true.mp h v hv
  have hRowToChunk : ∀ row rOff samp, sp.rowToChunkArgs.map (CVal.eval (ab 0) row rOff rOff 1 samp 0#64 passVals) =
      sp.chunkArgs.map (CVal.eval (ab 0) row rOff rOff sp.nChunks samp 0#64 passVals) := fun row rOff samp =>
    map_cVal_eq_of_listEq hR2C fun a b h => by
      unfold cEqRowStart at h; split at h
      · simp [CVal.eval]
      · simp only [beq_iff_eq] at h; subst h; rfl
      · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h; rcases h with ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩; cases a <;> first | rfl | contradiction
  have hRowTailEq : ∀ row rOff done samp, sp.chunkToRowTailArgs.map (CVal.eval (ab 0) row rOff (rOff + 24 * done) 1 samp 0#64 passVals) =
      sp.rowTailArgs.map (CVal.eval (ab 0) row rOff rOff 1 samp 0#64 passVals) := fun row rOff done samp =>
    map_cVal_eq_of_listEq hC2RT fun a b h => by
      have h0 := h; unfold cEqChunkEnd at h; split at h
      · simp [CVal.eval]
      · cases h
      · simp only [beq_iff_eq] at h; subst h; cases a <;> first | rfl | simp [cEqChunkEnd] at h0
  have hRowNextEq : ∀ row rOff samp, sp.rowArgsNext.map (CVal.eval (ab 0) row rOff rOff 1 samp 0#64 passVals) =
      sp.rowArgs.map (CVal.eval (ab 0) (row + 1) (rOff + sp.stride) (rOff + sp.stride) 1 0#64 0#64 passVals) := fun row rOff samp =>
    map_cVal_eq_of_listEq hRN fun a b h => by
      unfold cEqRowNext at h; split at h
      · rfl
      · simp only [beq_iff_eq] at h; subst h; simp [CVal.eval]
      · simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, hC⟩; cases a <;> simp [CVal.isConstOrPass] at hC <;> rfl
  have hChunkPlusEq : ∀ row rOff inOff rem samp del, sp.chunkArgsPlus.map (CVal.eval (ab 0) row rOff inOff rem samp del passVals) =
      sp.chunkArgs.map (CVal.eval (ab 0) row rOff inOff rem (samp + del) 0#64 passVals) := fun row rOff inOff rem samp del =>
    map_cVal_eq_of_listEq hCP fun a b h => by
      unfold cEqChunkPlus at h; split at h
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h; rcases h with ⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩; cases a <;> first | rfl | contradiction
  have hChunkNextEq : ∀ row rOff inOff rem samp, 1 ≤ rem → sp.chunkArgsNext.map (CVal.eval (ab 0) row rOff inOff rem samp 0#64 passVals) =
      sp.chunkArgs.map (CVal.eval (ab 0) row rOff (inOff + 24) (rem - 1) samp 0#64 passVals) := fun row rOff inOff rem samp _ =>
    map_cVal_eq_of_listEq hCN fun a b h => by
      have h0 := h; unfold cEqChunkNext at h; split at h
      · simp only [beq_iff_eq] at h; subst h; simp only [CVal.eval]; congr 3; omega
      · rfl
      · cases h
      · cases h
      · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h; rcases h with ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩
        cases a <;> first | rfl | contradiction | simp [cEqChunkNext] at h0
  have hExitEq : ∀ row rOff samp, sp.exitArgs.map (CVal.eval (ab 0) row rOff rOff 1 samp 0#64 passVals) =
      sp.exitArgs.map (CVal.eval (ab 0) 0 sp.inBase sp.inBase 1 0#64 0#64 passVals) := fun row rOff samp =>
    List.map_congr_left fun x hx => by have hC := List.all_eq_true.mp hExitC x hx; cases x <;> simp [CVal.isConstOrPass] at hC <;> rfl
  have hChunkMap : ∀ row rOff inOff rem samp chunk, 11 ≤ inOff →
      sp.chunkArgs.map (CVal.eval (ab 0) row rOff inOff rem samp 0#64 passVals) =
        (mkInitRArgs sp.chunkArgs.length sp.dstIdx sp.sampIdx sp.inChunkIdx).map
          (rValEval (ab 0) (17424 + 544 * row) (inOff - 11) samp chunk (sp.chunkArgs.map (CVal.eval (ab 0) row rOff inOff rem samp 0#64 passVals)) 0) := by
    intro row rOff inOff rem samp chunk hIn11; apply List.ext_getElem (by simp [mkInitRArgs])
    intro i hi1 _; simp only [mkInitRArgs, List.getElem_map, List.getElem_range]; split_ifs with h1 h2 h3
    · cases beq_iff_eq.mp h1
      have hE : sp.chunkArgs[sp.dstIdx]'(by simpa using hi1) = CVal.dstPtr := Option.some.inj (by rw [← List.getElem?_eq_getElem (by simpa using hi1)]; exact hDstIdx)
      rw [hE]; rfl
    · cases beq_iff_eq.mp h2
      have hE : sp.chunkArgs[sp.sampIdx]'(by simpa using hi1) = CVal.sampled := Option.some.inj (by rw [← List.getElem?_eq_getElem (by simpa using hi1)]; exact hSampIdx)
      rw [hE]; simp [CVal.eval, rValEval, MlKemV5RejKeccak.RVal.denote]
    · cases beq_iff_eq.mp h3
      have hE : sp.chunkArgs[sp.inChunkIdx]'(by simpa using hi1) = CVal.inPtr 0 := Option.some.inj (by rw [← List.getElem?_eq_getElem (by simpa using hi1)]; exact hInIdx)
      rw [hE]; simp only [CVal.eval, rValEval, MlKemV5RejKeccak.RVal.denote, Nat.add_zero, MlKemV5SymEngine.bv64_add_ofNat_add, show inOff - 11 + 11 = inOff by omega]
    · simp only [rValEval, MlKemV5RejKeccak.RVal.denote, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hi1), Option.map_some, Option.getD_some]
  have hChunkLoop : ∀ (Stop : ProofLib.Core.V5.StepOutcome → ProofLib.Core.V5.BufMem → Prop)
      (row : Nat) (hRow : row < 3) (rowBs : List (BitVec 8)) (rem done : Nat)
      (hRemSum : done + rem = sp.nChunks) (hRemPos : 1 ≤ rem) (samp : BitVec 64) (hSampLt : samp.toNat < 272)
      (st : List (BitVec 8)) (hStLen : st.length = 29968)
      (hRowBytes : (st.drop (sp.inBase - 11 + row * sp.stride)).take sp.stride = rowBs)
      (hContRT : ∀ st', st'.length = 29968 → PreservedOutsideRange 17424 1632 st st' →
        ProofLib.Core.V5.BufReaches (promoteFn fn (keptAllocaPlan 29968)) symAddr ab tls Stop
          sp.bRowTail (sp.chunkToRowTailArgs.map (CVal.eval (ab 0) row (sp.inBase + row * sp.stride)
            (sp.inBase + row * sp.stride + 24 * (sp.nChunks - 1)) 1
            (BitVec.ofNat 64 (rejFoldCount samp.toNat (rowBs.drop (24 * done)) rem)) 0#64 passVals))
          [] (.init (ab 0) .full st' :: extraCells) arm64BufRawSem),
      ProofLib.Core.V5.BufReaches (promoteFn fn (keptAllocaPlan 29968)) symAddr ab tls Stop
        sp.bChunkHdr (sp.chunkArgs.map (CVal.eval (ab 0) row (sp.inBase + row * sp.stride)
          (sp.inBase + row * sp.stride + 24 * done) rem samp 0#64 passVals))
        [] (.init (ab 0) .full st :: extraCells) arm64BufRawSem := by
    intro Stop row hRow rowBs rem
    induction rem with
    | zero => intro _ _ h; omega
    | succ rem' ih =>
      intro done hRemSum hRemPos samp hSampLt st hStLen hRowBytes hContRT
      have hRowMul : row * sp.stride + sp.stride ≤ 3 * sp.stride := by
        rcases (show row = 0 ∨ row = 1 ∨ row = 2 by omega) with rfl | rfl | rfl <;> omega
      have hChunkEq : (st.drop (sp.inBase - 11 + row * sp.stride + 24 * done)).take 24 = (rowBs.drop (24 * done)).take 24 := by
        rw [← hRowBytes, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
      have hChunkLen : ((rowBs.drop (24 * done)).take 24).length = 24 := by
        rw [← hChunkEq, List.length_take, List.length_drop, hStLen]; omega
      have hFromCT : ∀ (samp' : BitVec 64) (st1 : List (BitVec 8)),
          samp'.toNat = (if samp.toNat < 256 then
            samp.toNat + (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24
              ((rowBs.drop (24 * done)).take 24)).length else samp.toNat) →
          st1.length = 29968 → PreservedOutsideRange 17424 1632 st st1 →
          ProofLib.Core.V5.BufReaches (promoteFn fn (keptAllocaPlan 29968)) symAddr ab tls Stop
            sp.bChunkTail (sp.chunkArgs.map (CVal.eval (ab 0) row (sp.inBase + row * sp.stride)
              (sp.inBase + row * sp.stride + 24 * done) (rem' + 1) samp' 0#64 passVals))
            [] (.init (ab 0) .full st1 :: extraCells) arm64BufRawSem := by
        intro samp' st1 hSamp'Eq hSt1Len hPr1
        have hSamp'Lt : samp'.toNat < 272 := by
          have := parseRej12Chunk24_length_le_16 ((rowBs.drop (24 * done)).take 24)
          split_ifs at hSamp'Eq <;> omega
        refine bufReaches_of_checkCCondBlock hChunkTail (by simp) rfl (hAllNe hNoC2RT) (hAllNe hNoChunkNext)
          hRow (by omega) hSt1Len fun st2 _ hEq _ => ?_
        cases hEq rfl
        cases rem' with
        | zero =>
          simp only [Nat.zero_add, decide_true, ↓reduceIte]
          have hDoneEq : done = sp.nChunks - 1 := by omega
          have hBvEq : BitVec.ofNat 64 (rejFoldCount samp.toNat (rowBs.drop (24 * done)) 1) = samp' := by
            rw [show rejFoldCount samp.toNat (rowBs.drop (24 * done)) 1 = samp'.toNat by simp [rejFoldCount, hSamp'Eq],
              BitVec.ofNat_toNat, BitVec.setWidth_eq]
          rw [hDoneEq] at hBvEq hContRT ⊢; rw [← hBvEq]; exact hContRT st1 hSt1Len hPr1
        | succ rem'' =>
          simp only [show decide (rem'' + 1 + 1 = 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          rw [hChunkNextEq _ _ _ _ _ (by omega),
            show sp.inBase + row * sp.stride + 24 * done + 24 = sp.inBase + row * sp.stride + 24 * (done + 1) by omega,
            show rem'' + 1 + 1 - 1 = rem'' + 1 by omega]
          have hRowBytes1 : (st1.drop (sp.inBase - 11 + row * sp.stride)).take sp.stride = rowBs := by
            rw [hPr1 _ _ (by omega), hRowBytes]
          refine ih (done + 1) (by omega) (by omega) samp' hSamp'Lt st1 hSt1Len hRowBytes1 fun st3 hL3 hP3 => ?_
          have hFoldStep : rejFoldCount samp.toNat (rowBs.drop (24 * done)) (rem'' + 1 + 1) =
              rejFoldCount samp'.toNat (rowBs.drop (24 * (done + 1))) (rem'' + 1) := by
            conv_lhs => unfold rejFoldCount
            rw [List.drop_drop, show 24 * done + 24 = 24 * (done + 1) by omega]
            split_ifs with hL <;> simp [hL] at hSamp'Eq <;> rw [hSamp'Eq]
          change ProofLib.Core.V5.BufReaches _ _ _ _ _ _
            (sp.chunkToRowTailArgs.map (CVal.eval (ab 0) row (sp.inBase + row * sp.stride)
              (sp.inBase + row * sp.stride + 24 * (sp.nChunks - 1)) 1
              (BitVec.ofNat 64 (rejFoldCount samp'.toNat (rowBs.drop (24 * (done + 1))) (rem'' + 1))) 0#64 passVals)) _ _ _
          rw [← hFoldStep]; exact hContRT st3 hL3 (preservedOutsideRange_trans hPr1 hP3)
      refine bufReaches_of_checkCCondBlock hChunkHdr (by simp) rfl (hAllNe hNoChunk) (hAllNe hNoChunk)
        hRow (by omega) hStLen fun st1 _ hEq _ => ?_
      cases hEq rfl
      by_cases hLt256 : samp.toNat < 256
      · simp only [show decide (256#64 ≤ samp) = false by simp [BitVec.le_def]; omega, Bool.false_eq_true, ↓reduceIte]
        have hDagRun := bufReaches_rejChunk (symAddr := symAddr) (ab := ab) (tls := tls)
          (dstOff := 17424 + 544 * row) (inOff := sp.inBase - 11 + row * sp.stride + 24 * done)
          (sampled := samp) (chunk := (rowBs.drop (24 * done)).take 24)
          (passVals := sp.chunkArgs.map (CVal.eval (ab 0) row (sp.inBase + row * sp.stride)
            (sp.inBase + row * sp.stride + 24 * done) (rem' + 1) samp 0#64 passVals))
          (stack := st) (extraCells := extraCells)
          hDag hChunkLen hStLen hChunkEq (by omega) (by omega) (by omega) hLt256
        have hArgEq := hChunkMap row (sp.inBase + row * sp.stride) (sp.inBase + row * sp.stride + 24 * done)
          (rem' + 1) samp ((rowBs.drop (24 * done)).take 24) (by omega)
        rw [show sp.inBase + row * sp.stride + 24 * done - 11 = sp.inBase - 11 + row * sp.stride + 24 * done by omega] at hArgEq
        rw [hArgEq]
        refine MlKemV5RejKeccak.bufReaches_bind hDagRun (fun _ _ _ ⟨_, hOut, _⟩ => by cases hOut) ?_
        intro nbMid nvsMid nrsMid mMid ⟨stMid, hOutMid, hMMid, hLenMid, hPrMid⟩
        injection hOutMid with hNbEq hNvsEq hNrsEq; subst nbMid nvsMid nrsMid mMid
        obtain ⟨delN, hDelNEq⟩ : ∃ x, x = (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24
          ((rowBs.drop (24 * done)).take 24)).length := ⟨_, rfl⟩
        have hDelLe : delN ≤ 16 := hDelNEq ▸ parseRej12Chunk24_length_le_16 _
        let delBv := BitVec.ofNat 64 delN
        rw [← hDelNEq]
        have hArgDE : (mkInitRArgs sp.chunkArgs.length sp.dstIdx sp.sampIdx sp.inChunkIdx).map
            (rValEval (ab 0) (17424 + 544 * row) (sp.inBase - 11 + row * sp.stride + 24 * done) samp
              ((rowBs.drop (24 * done)).take 24)
              (sp.chunkArgs.map (CVal.eval (ab 0) row (sp.inBase + row * sp.stride)
                (sp.inBase + row * sp.stride + 24 * done) (rem' + 1) samp 0#64 passVals)) 0) ++ [.int .w64 delBv] =
            (sp.chunkArgs ++ [CVal.delta]).map (CVal.eval (ab 0) row (sp.inBase + row * sp.stride)
              (sp.inBase + row * sp.stride + 24 * done) (rem' + 1) samp delBv passVals) := by
          rw [← hArgEq, List.map_append, List.map_singleton]; congr 1
          refine List.map_congr_left fun x hx => ?_
          have hND := List.all_eq_true.mp hNoDel x hx
          simp only [Bool.and_eq_true, bne_iff_ne] at hND
          cases x <;> first | rfl | exact absurd rfl hND.1 | exact absurd rfl hND.2
        change ProofLib.Core.V5.BufReaches _ _ _ _ _ _ (_ ++ [.int .w64 delBv]) _ _ _
        rw [hArgDE]
        refine bufReaches_of_checkCBrBlock hDagExit (hAllNe hNoChunkPlus) hRow (by omega) hLenMid (fun h => by cases h) ?_
        rw [hChunkPlusEq]
        have hSumNat : (samp + delBv).toNat = samp.toNat + delN := by
          simp only [delBv, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        exact hFromCT (samp + delBv) stMid (by simp [hLt256, hSumNat, hDelNEq]) hLenMid
          (fun off len hD => hPrMid off len (by omega))
      · simp only [show decide (256#64 ≤ samp) = true by simp [BitVec.le_def]; omega, ↓reduceIte]
        exact hFromCT samp st (by simp [hLt256]) hStLen (fun _ _ _ => rfl)
  have hStepRow : ∀ (Stop : ProofLib.Core.V5.StepOutcome → ProofLib.Core.V5.BufMem → Prop)
      (row : Nat) (hRow : row < 3) (rowBs : List (BitVec 8)) (cIn : BitVec 64) (hCInLt : cIn.toNat < 272)
      (st : List (BitVec 8)) (hStLen : st.length = 29968)
      (hCntIn : (st.drop (29072 + 8 * row)).take 8 = Val.encodeLE .w64 (.int .w64 cIn))
      (hRowBs : (st.drop (sp.inBase - 11 + row * sp.stride)).take sp.stride = rowBs)
      (hAfter : ∀ st', st'.length = 29968 →
        (st'.drop (29072 + 8 * row)).take 8 = Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64
          (rejFoldCount cIn.toNat rowBs sp.nChunks))) →
        (∀ off len, off + len ≤ 29968 → (off + len ≤ 17424 ∨ 19056 ≤ off) →
          (off + len ≤ 29072 + 8 * row ∨ 29072 + 8 * row + 8 ≤ off) →
          (st'.drop off).take len = (st.drop off).take len) →
        if row = 2 then
          ProofLib.Core.V5.BufReaches (promoteFn fn (keptAllocaPlan 29968)) symAddr ab tls Stop
            sp.bLoopExit (sp.exitArgs.map (CVal.eval (ab 0) 0 sp.inBase sp.inBase 1 0#64 0#64 passVals))
            [] (.init (ab 0) .full st' :: extraCells) arm64BufRawSem
        else
          ProofLib.Core.V5.BufReaches (promoteFn fn (keptAllocaPlan 29968)) symAddr ab tls Stop
            sp.bRowHdr (sp.rowArgs.map (CVal.eval (ab 0) (row + 1) (sp.inBase + (row + 1) * sp.stride)
              (sp.inBase + (row + 1) * sp.stride) 1 0#64 0#64 passVals))
            [] (.init (ab 0) .full st' :: extraCells) arm64BufRawSem),
      ProofLib.Core.V5.BufReaches (promoteFn fn (keptAllocaPlan 29968)) symAddr ab tls Stop
        sp.bRowHdr (sp.rowArgs.map (CVal.eval (ab 0) row (sp.inBase + row * sp.stride)
          (sp.inBase + row * sp.stride) 1 0#64 0#64 passVals))
        [] (.init (ab 0) .full st :: extraCells) arm64BufRawSem := by
    intro Stop row hRow rowBs cIn hCInLt st hStLen hCntIn hRowBs hAfter
    have hRowArgEq : sp.rowArgs.map (CVal.eval (ab 0) row (sp.inBase + row * sp.stride) (sp.inBase + row * sp.stride) 1 0#64 0#64 passVals) =
        sp.rowArgs.map (CVal.eval (ab 0) row (sp.inBase + row * sp.stride) (sp.inBase + row * sp.stride) 1 cIn 0#64 passVals) :=
      List.map_congr_left fun x hx => by
        have hNS := List.all_eq_true.mp hNoRowSamp x hx
        simp only [Bool.and_eq_true, bne_iff_ne] at hNS
        cases x <;> first | rfl | exact absurd rfl hNS.1.1 | exact absurd rfl hNS.1.2 | exact absurd rfl hNS.2
    rw [hRowArgEq]
    refine bufReaches_of_checkCBrBlock hRowHdr (hAllNe hNoR2C) hRow (by omega) hStLen (fun _ => hCntIn) ?_
    rw [hRowToChunk, show sp.inBase + row * sp.stride = sp.inBase + row * sp.stride + 24 * 0 by omega]
    refine hChunkLoop Stop row hRow rowBs sp.nChunks 0 (by omega) (by omega) cIn hCInLt st hStLen hRowBs fun st2 hLen2 hPr2 => ?_
    rw [show 24 * 0 = 0 from rfl, List.drop_zero, hRowTailEq row (sp.inBase + row * sp.stride) (sp.nChunks - 1)]
    refine bufReaches_of_checkCCondBlock hRowTail (by simp) rfl (hAllNe hNoExit) (hAllNe hNoRowNext)
      hRow (by omega) hLen2 fun st3 hLen3 _ hStore3 => ?_
    rcases hStore3 rfl with ⟨hPr3, hCnt3⟩
    have hAft := hAfter st3 hLen3 hCnt3 fun off len _ hD1 hD2 => (hPr3 off len hD2).trans (hPr2 off len hD1)
    by_cases hR2 : row = 2
    · simp only [decide_eq_true hR2, ↓reduceIte]
      simp only [hR2, ↓reduceIte] at hAft; rw [hExitEq]; exact hAft
    · simp only [decide_eq_false hR2, Bool.false_eq_true, ↓reduceIte]
      simp only [hR2, ↓reduceIte] at hAft
      rw [hRowNextEq, show sp.inBase + row * sp.stride + sp.stride = sp.inBase + (row + 1) * sp.stride by rw [Nat.add_mul, Nat.one_mul]; omega]
      exact hAft
  have hStartOff : sp.inBase = sp.inBase + 0 * sp.stride := by simp
  rw [hStartOff]
  refine hStepRow _ 0 (by decide) bs0 c0 hCLt.1 stack hStackLen (by simpa using hCnt.1) (by simpa using hBs.1) fun st1 hLen1 hCnt1_0 hPr1 => ?_
  simp only [show (0 : Nat) ≠ 2 by decide, ↓reduceIte]
  refine hStepRow _ 1 (by decide) bs1 c1 hCLt.2.1 st1 hLen1
    ((hPr1 29080 8 (by decide) (by decide) (by decide)).trans hCnt.2.1)
    ((hPr1 _ _ (by omega) (by omega) (by omega)).trans (by simpa using hBs.2.1)) fun st2 hLen2 hCnt2_1 hPr2 => ?_
  simp only [show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
  refine hStepRow _ 2 (by decide) bs2 c2 hCLt.2.2 st2 hLen2
    ((hPr2 29088 8 (by decide) (by decide) (by decide)).trans ((hPr1 29088 8 (by decide) (by decide) (by decide)).trans hCnt.2.2))
    ((hPr2 _ _ (by omega) (by omega) (by omega)).trans ((hPr1 _ _ (by omega) (by omega) (by omega)).trans hBs.2.2)) fun st3 hLen3 hCnt3_2 hPr3 => ?_
  simp only [↓reduceIte]
  refine ProofLib.Core.V5.BufReaches.done _ _ _ _ ⟨st3, by rw [← hStartOff], rfl, hLen3,
    ⟨(hPr3 29072 8 (by decide) (by decide) (by decide)).trans ((hPr2 29072 8 (by decide) (by decide) (by decide)).trans (by simpa using hCnt1_0)),
     (hPr3 29080 8 (by decide) (by decide) (by decide)).trans (by simpa using hCnt2_1), by simpa using hCnt3_2⟩,
    fun off len hB hD1 hD2 => (hPr3 off len hB hD1 (by omega)).trans ((hPr2 off len hB hD1 (by omega)).trans (hPr1 off len hB hD1 (by omega)))⟩

private theorem wpBlockStep_of_bufReaches_stepMid
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {F : SepProp}
    {Stop : ProofLib.Core.V5.StepOutcome → ProofLib.Core.V5.BufMem → Prop}
    {b : BlockId} {vs : List Val} {m : ProofLib.Core.V5.BufMem}
    (hFold : ∀ b' vs', wpBlockStep arm64V4Arch .erased (genKpDivEnvCtx pl) cfg mlkemV5GenKp_l1 ab
      post tailPost (fun o _ => onExit o) jump b' vs' ⊢ jump b' vs')
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' → (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ jump nb nvs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' → (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ post vals)
    (hNotDone : ∀ out m', Stop out m' → out ≠ .jump b vs [])
    (hReach : ProofLib.Core.V5.BufReaches (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968))
      (genKpDivEnvCtx pl).symAddr ab cfg.tlsBase Stop b vs [] m arm64BufRawSem) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      wpBlockStep arm64V4Arch .erased (genKpDivEnvCtx pl) cfg mlkemV5GenKp_l1 ab
        post tailPost (fun o _ => onExit o) jump b vs := by
  cases hReach with
  | done _ _ _ _ hS => exact absurd rfl (hNotDone _ _ hS)
  | stepMid _ _ _ _ Q_mid hStep hRetMid hNext =>
    refine wpBlockStep_of_bufFuncMReaches (by simp [RegEnvWf, keptAllocaPlan]) hStep
      (fun nb nvs nrs m' hQ hWf' => ?_) (fun vals nrs m' hQ => hRet vals nrs m' (hRetMid _ _ _ hQ))
    cases nrs with
    | nil => exact wpJump_of_bufReaches hFold (hNext nb nvs [] m' hQ) hJump hRet
    | cons _ _ => simp [RegEnvWf, keptAllocaPlan] at hWf'

private theorem phase1AStack_of_pres464 {ab0 : BitVec 64} {rho st st' : List (BitVec 8)}
    (hP1 : Phase1AStack ab0 rho st) (hLen' : st'.length = 29968)
    (hPres : ∀ off len, off + len ≤ 464 → (st'.drop off).take len = (st.drop off).take len) :
    Phase1AStack ab0 rho st' :=
  phase1AStack_of_slices hP1 hLen' (fun off len h => hPres off len (by omega)) (fun off len _ h => hPres off len h)

private theorem slotsPres2256 (slots : List (Nat × Nat)) {st st' : List (BitVec 8)}
    {f0 f1 : Nat → BitVec 64}
    (hOld : ∀ p ∈ slots, (st.drop p.1).take 8 = Val.encodeLE .w64 (.int .w64 (f0 p.2)) ∧
      (st.drop (p.1 + 8)).take 8 = Val.encodeLE .w64 (.int .w64 (f1 p.2)))
    (hPres : ∀ off len, off + len ≤ 2256 → (st'.drop off).take len = (st.drop off).take len)
    (hB : ∀ p ∈ slots, p.1 + 16 ≤ 2256) :
    ∀ p ∈ slots, (st'.drop p.1).take 8 = Val.encodeLE .w64 (.int .w64 (f0 p.2)) ∧
      (st'.drop (p.1 + 8)).take 8 = Val.encodeLE .w64 (.int .w64 (f1 p.2)) := fun p hp =>
  have hb := hB p hp
  ⟨(hPres p.1 8 (by omega)).trans (hOld p hp).1, (hPres (p.1 + 8) 8 (by omega)).trans (hOld p hp).2⟩

private theorem step_b41_to_b79
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {F : SepProp}
    (hFold : ∀ b vs, wpBlockStep arm64V4Arch .erased (genKpDivEnvCtx pl) cfg mlkemV5GenKp_l1 ab
      post tailPost (fun o _ => onExit o) jump b vs ⊢ jump b vs)
    {col : BitVec 64} {rho stack : List (BitVec 8)}
    {s0 s1 s2 : CryptoGames.SHA3.KeccakState}
    (hP1 : Phase1AStack (ab 0) rho stack)
    (hCnt : CounterSlots 0#64 0#64 0#64 stack)
    (hLive : SqueezeLiveSlots s0 s1 s2 stack)
    (h2112 : (stack.drop 2112).take 8 = Val.encodeLE .w64 (.int .w64 (s2.getD 23 0#64)) ∧
      (stack.drop 2120).take 8 = Val.encodeLE .w64 (.int .w64 (s2.getD 23 0#64)))
    (hShake : ∀ r < 3, (stack.drop (10032 + 504 * r)).take 504 =
      shake128FirstBlocks (rho ++ [col.truncate 8, BitVec.ofNat 8 r]) 3)
    (hCont : ∀ stack' c0 c1 c2,
      Phase1AStack (ab 0) rho stack' →
      SqueezeLiveSlots s0 s1 s2 stack' →
      ((stack'.drop 2112).take 8 = Val.encodeLE .w64 (.int .w64 (s2.getD 23 0#64)) ∧
       (stack'.drop 2120).take 8 = Val.encodeLE .w64 (.int .w64 (s2.getD 23 0#64))) →
      CounterSlots c0 c1 c2 stack' →
      c0.toNat < 272 → c1.toNat < 272 → c2.toNat < 272 →
      min 256 c0.toNat = min 256 (parseRej12Candidates (shake128FirstBlocks (rho ++ [col.truncate 8, 0#8]) 3)).length →
      min 256 c1.toNat = min 256 (parseRej12Candidates (shake128FirstBlocks (rho ++ [col.truncate 8, 1#8]) 3)).length →
      min 256 c2.toNat = min 256 (parseRej12Candidates (shake128FirstBlocks (rho ++ [col.truncate 8, 2#8]) 3)).length →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        jump 79 (b79ArgsVal (ab 0) (genKpDivSymAddr pl 3) col s0 s1 s2)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      jump 41 (b41ArgsVal (ab 0) (genKpDivSymAddr pl 3) col s0 s1 s2) := by
  let rcAddr := genKpDivSymAddr pl 3
  let pv := b41ArgsVal (ab 0) rcAddr col s0 s1 s2
  let bs0 := shake128FirstBlocks (rho ++ [col.truncate 8, 0#8]) 3
  let bs1 := shake128FirstBlocks (rho ++ [col.truncate 8, 1#8]) 3
  let bs2 := shake128FirstBlocks (rho ++ [col.truncate 8, 2#8]) 3
  have hBsLen : ∀ r < 3, (shake128FirstBlocks (rho ++ [col.truncate 8, BitVec.ofNat 8 r]) 3).length = 24 * 21 := fun r hr => by
    rw [← hShake r hr, List.length_take, List.length_drop, hP1.len]; omega
  have hStartEq : initRowLoopSpec.rowArgs.map (CVal.eval (ab 0) 0 initRowLoopSpec.inBase initRowLoopSpec.inBase 1 0#64 0#64 pv) = pv := by
    simp only [initRowLoopSpec, mkInitRowBase, pv, b41ArgsVal, b41ArgsSym, List.range, List.range.loop, List.map, CVal.eval, List.getD_eq_getElem?_getD]; rfl
  have hExitEq : initRowLoopSpec.exitArgs.map (CVal.eval (ab 0) 0 initRowLoopSpec.inBase initRowLoopSpec.inBase 1 0#64 0#64 pv) =
      b79ArgsVal (ab 0) rcAddr col s0 s1 s2 := by
    simp only [initRowLoopSpec, b79ArgsVal, pv, b41ArgsVal, b41ArgsSym, List.range, List.range.loop, List.filter, List.map, List.take, List.drop]; rfl
  have hRun := bufReaches_rejRowLoop (fn := mlkemV5GenKp_l1) (sp := initRowLoopSpec)
    (symAddr := (genKpDivEnvCtx pl).symAddr) (ab := ab) (tls := cfg.tlsBase)
    (passVals := pv) (c0 := 0#64) (c1 := 0#64) (c2 := 0#64) (bs0 := bs0) (bs1 := bs1) (bs2 := bs2)
    (stack := stack) (extraCells := []) checkRejRowLoop_init_ok checkRejDag_init_ok
    (by decide) (by decide) rfl rfl rfl hP1.len hCnt (by decide)
    ⟨by simpa [initRowLoopSpec] using hShake 0 (by decide),
     by simpa [initRowLoopSpec] using hShake 1 (by decide),
     by simpa [initRowLoopSpec, Nat.mul_comm] using hShake 2 (by decide)⟩
  rw [hStartEq] at hRun
  refine Entails.trans (show (ptsTo (ab 0) .full stack ∗ F) ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗ F by
    simp only [interpBufMem_cons_init, interpBufMem_nil, sepConj_emp]; exact Entails.refl _) ?_
  refine wpJump_of_bufReaches hFold hRun (fun nb nvs nrs m' hOut => ?_) (fun _ _ _ ⟨_, hEq, _⟩ => by cases hEq)
  rcases hOut with ⟨st', hJumpEq, hMemEq, hLen', hCnt', hPres'⟩
  injection hJumpEq with hNb hNvs _; subst nb nvs m'; rw [hExitEq]
  simp only [interpBufMem_cons_init, interpBufMem_nil, sepConj_emp]
  have hPres2256 : ∀ off len, off + len ≤ 2256 → (st'.drop off).take len = (stack.drop off).take len :=
    fun off len hb => hPres' off len (by omega) (by omega) (by omega)
  have hP0 := rejFoldCount_post (c := 0#64) (by decide) (hBsLen 0 (by decide))
  have hP1r := rejFoldCount_post (c := 0#64) (by decide) (hBsLen 1 (by decide))
  have hP2 := rejFoldCount_post (c := 0#64) (by decide) (hBsLen 2 (by decide))
  exact hCont st' _ _ _
    (phase1AStack_of_pres464 hP1 hLen' fun off len hb => hPres2256 off len (by omega))
    ⟨hLen', slotsPres2256 lanes01Slots (f0 := (s0.getD · 0#64)) (f1 := (s1.getD · 0#64)) hLive.2.1 hPres2256 (by decide),
      slotsPres2256 lanes2NonArgSlots (f0 := (s2.getD · 0#64)) (f1 := (s2.getD · 0#64)) hLive.2.2 hPres2256 (by decide)⟩
    ⟨(hPres2256 2112 8 (by decide)).trans h2112.1, (hPres2256 2120 8 (by decide)).trans h2112.2⟩
    hCnt' hP0.1 hP1r.1 hP2.1 (by simpa [initRowLoopSpec] using hP0.2) (by simpa [initRowLoopSpec] using hP1r.2) (by simpa [initRowLoopSpec] using hP2.2)

private theorem step_b98_to_b136
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {F : SepProp}
    (hFold : ∀ b vs, wpBlockStep arm64V4Arch .erased (genKpDivEnvCtx pl) cfg mlkemV5GenKp_l1 ab
      post tailPost (fun o _ => onExit o) jump b vs ⊢ jump b vs)
    {col c0 c1 c2 : BitVec 64} {rho stack : List (BitVec 8)}
    {s0 s1 s2 : CryptoGames.SHA3.KeccakState}
    (hP1 : Phase1AStack (ab 0) rho stack)
    (hCnt : CounterSlots c0 c1 c2 stack)
    (hCLt : c0.toNat ≤ 256 ∧ c1.toNat ≤ 256 ∧ c2.toNat ≤ 256)
    (hLive : SqueezeLiveSlotsAtB98 s0 s1 s2 stack)
    (hEx0 : (stack.drop 27888).take 168 = CryptoGames.SHA3.keccakExtractRate 21 s0)
    (hEx1 : (stack.drop 28056).take 168 = CryptoGames.SHA3.keccakExtractRate 21 s1)
    (hEx2 : (stack.drop 28224).take 168 = CryptoGames.SHA3.keccakExtractRate 21 s2)
    (hCont : ∀ stack' c0' c1' c2',
      Phase1AStack (ab 0) rho stack' →
      SqueezeLiveSlotsAtB98 s0 s1 s2 stack' →
      CounterSlots c0' c1' c2' stack' →
      c0'.toNat < 272 → c1'.toNat < 272 → c2'.toNat < 272 →
      min 256 c0'.toNat = min 256 (c0.toNat + (parseRej12Candidates (CryptoGames.SHA3.keccakExtractRate 21 s0)).length) →
      min 256 c1'.toNat = min 256 (c1.toNat + (parseRej12Candidates (CryptoGames.SHA3.keccakExtractRate 21 s1)).length) →
      min 256 c2'.toNat = min 256 (c2.toNat + (parseRej12Candidates (CryptoGames.SHA3.keccakExtractRate 21 s2)).length) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        jump 136 (b136ArgsVal (ab 0) (genKpDivSymAddr pl 3) col s2)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      wpBlockStep arm64V4Arch .erased (genKpDivEnvCtx pl) cfg mlkemV5GenKp_l1 ab
        post tailPost (fun o _ => onExit o) jump 98 (b98ArgsVal (ab 0) (genKpDivSymAddr pl 3) col s2) := by
  let rcAddr := genKpDivSymAddr pl 3
  let pv := b98ArgsVal (ab 0) rcAddr col s2
  let bs0 := CryptoGames.SHA3.keccakExtractRate 21 s0
  let bs1 := CryptoGames.SHA3.keccakExtractRate 21 s1
  let bs2 := CryptoGames.SHA3.keccakExtractRate 21 s2
  have hBsLen : ∀ {off : Nat} {bs : List (BitVec 8)}, off + 168 ≤ 29968 →
      (stack.drop off).take 168 = bs → bs.length = 24 * 7 := fun hOff hEq => by
    rw [← hEq, List.length_take, List.length_drop, hP1.len]; omega
  have hStartEq : extraRowLoopSpec.rowArgs.map (CVal.eval (ab 0) 0 extraRowLoopSpec.inBase extraRowLoopSpec.inBase 1 0#64 0#64 pv) = pv := by
    simp only [extraRowLoopSpec, pv, b98ArgsVal, b98ArgsSym, List.range, List.range.loop, List.map, CVal.eval, List.getD_eq_getElem?_getD]; rfl
  have hExitEq : extraRowLoopSpec.exitArgs.map (CVal.eval (ab 0) 0 extraRowLoopSpec.inBase extraRowLoopSpec.inBase 1 0#64 0#64 pv) =
      b136ArgsVal (ab 0) rcAddr col s2 := by
    simp only [extraRowLoopSpec, b136ArgsVal, pv, b98ArgsVal, b98ArgsSym, List.range, List.range.loop, List.filter, List.map, List.take, List.drop]; rfl
  have hRun := bufReaches_rejRowLoop (fn := mlkemV5GenKp_l1) (sp := extraRowLoopSpec)
    (symAddr := (genKpDivEnvCtx pl).symAddr) (ab := ab) (tls := cfg.tlsBase)
    (passVals := pv) (c0 := c0) (c1 := c1) (c2 := c2) (bs0 := bs0) (bs1 := bs1) (bs2 := bs2)
    (stack := stack) (extraCells := []) checkRejRowLoop_extra_ok checkRejDag_extra_ok
    (by decide) (by decide) rfl rfl rfl hP1.len hCnt (by omega) ⟨hEx0, hEx1, hEx2⟩
  rw [hStartEq] at hRun
  refine Entails.trans (show (ptsTo (ab 0) .full stack ∗ F) ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗ F by
    simp only [interpBufMem_cons_init, interpBufMem_nil, sepConj_emp]; exact Entails.refl _) ?_
  refine wpBlockStep_of_bufReaches_stepMid hFold (fun nb nvs nrs m' hOut => ?_)
    (fun _ _ _ ⟨_, hEq, _⟩ => by cases hEq)
    (fun out m' ⟨_, hEq, _⟩ hBad => by rw [hEq] at hBad; injection hBad with hB; cases hB) hRun
  rcases hOut with ⟨st', hJumpEq, hMemEq, hLen', hCnt', hPres'⟩
  injection hJumpEq with hNb hNvs _; subst nb nvs m'; rw [hExitEq]
  simp only [interpBufMem_cons_init, interpBufMem_nil, sepConj_emp]
  have hPres2256 : ∀ off len, off + len ≤ 2256 → (st'.drop off).take len = (stack.drop off).take len :=
    fun off len hb => hPres' off len (by omega) (by omega) (by omega)
  have hP0 := rejFoldCount_post (c := c0) (by omega) (hBsLen (by decide) hEx0)
  have hP1r := rejFoldCount_post (c := c1) (by omega) (hBsLen (by decide) hEx1)
  have hP2 := rejFoldCount_post (c := c2) (by omega) (hBsLen (by decide) hEx2)
  exact hCont st' _ _ _
    (phase1AStack_of_pres464 hP1 hLen' fun off len hb => hPres2256 off len (by omega))
    ⟨hLen', slotsPres2256 lanes01Slots (f0 := (s0.getD · 0#64)) (f1 := (s1.getD · 0#64)) hLive.2.1 hPres2256 (by decide),
      slotsPres2256 lanes2AtB98 (f0 := (s2.getD · 0#64)) (f1 := (s2.getD · 0#64)) hLive.2.2 hPres2256 (by decide)⟩
    hCnt' hP0.1 hP1r.1 hP2.1 hP0.2 hP1r.2 hP2.2

/-! ### 4d. Counter Clamp & Dispatch Engine (`B79..B83` and `B136..B138 → {B84, B139}`) -/

private def b79ArgsSym : List SVal :=
  let a := b41ArgsSym 0 1 2
  a.take 1 ++ (a.drop 2).take 29 ++ a.drop 32

private def b136ArgsSym : List SVal :=
  let a := b98ArgsSym 2
  a.take 1 ++ (a.drop 2).take 31

private def b139ArgsSym : List SVal :=
  [.w64 .colPlus1, .w64 (.c64 0x220#64), .w64 (.ptr 27888), .w64 (.ptr 30032),
   .w64 (.ptr 29072), .w64 .colVal, .w64 (.ptr 17424), .w64 (.ptr 8464), .w64 .rcBase]

private def b139ArgsVal (ab0 rcAddr col : BitVec 64) : List Val :=
  b139ArgsSym.map (SVal.eval ab0 rcAddr col [] (fun _ => #[]) (fun _ => 0#64) (fun _ => .int .w64 0#64))

private def b79InitSlots : List (Nat × SWord) :=
  [(29072, .any 0), (29080, .any 1), (29088, .any 2), (2112, .lane 2 23), (2120, .lane 2 23)] ++
  (lanes01Slots.flatMap fun p => [(p.1, .lane 0 p.2), (p.1 + 8, .lane 1 p.2)]) ++
  (lanes2NonArgSlots.flatMap fun p => [(p.1, .lane 2 p.2), (p.1 + 8, .lane 2 p.2)])

private def b136InitSlots : List (Nat × SWord) :=
  [(29072, .any 0), (29080, .any 1), (29088, .any 2)] ++
  (lanes01Slots.flatMap fun p => [(p.1, .lane 0 p.2), (p.1 + 8, .lane 1 p.2)]) ++
  (lanes2AtB98.flatMap fun p => [(p.1, .lane 2 p.2), (p.1 + 8, .lane 2 p.2)])

private inductive DTree where
  | to84
  | to139
  | br (bid : BlockId) (next : DTree)
  | cond (bid : BlockId) (cb : SBool) (tBranch fBranch : DTree)

private def dTreeIs139 (extraW : Nat → BitVec 64) : DTree → Bool
  | .to84 => false
  | .to139 => true
  | .br _ next => dTreeIs139 extraW next
  | .cond _ cb t f => if cb.eval extraW then dTreeIs139 extraW t else dTreeIs139 extraW f

private def checkDTree (fn : V4Fn) (slots : List (Nat × SWord)) : DTree → BlockId → List SVal → Bool
  | .to84, b, args => b == 84 && args == b84ArgsSym 0 1 2
  | .to139, b, args => b == 139 && args == b139ArgsSym
  | .br bid next, b, args =>
    bid == b &&
    match fn.blocks[bid]? with
    | some blk =>
      match stepSOpsWith true blk.ops args.reverse slots [], blk.term with
      | some (e, _, []), .br nb idxs =>
        let na := idxs.map (sEnvGet e)
        na.all (· != .unk) && checkDTree fn slots next nb na
      | _, _ => false
    | none => false
  | .cond bid cb t f, b, args =>
    bid == b &&
    match fn.blocks[bid]? with
    | some blk =>
      match stepSOpsWith true blk.ops args.reverse slots [], blk.term with
      | some (e, _, []), .condBr cv tb ta fb fa =>
        sEnvGet e cv == .sb cb &&
        let tna := ta.map (sEnvGet e); let fna := fa.map (sEnvGet e)
        tna.all (· != .unk) && fna.all (· != .unk) &&
        checkDTree fn slots t tb tna && checkDTree fn slots f fb fna
      | _, _ => false
    | none => false

private def checkDispatchRoot (fn : V4Fn) (rootId : BlockId) (inArgs : List SVal)
    (inSlots : List (Nat × SWord)) (liveCheck : Bool) (tBranch fBranch : DTree) : Bool :=
  match fn.blocks[rootId]? with
  | none => false
  | some blk =>
    match stepSOpsWith true blk.ops inArgs.reverse inSlots [], blk.term with
    | some (e, s, w), .condBr cv tb ta fb fa =>
      sEnvGet e cv == .sb (.lt256 2) &&
      (if liveCheck then w.all disjointPhase1A8 && checkSqueezeOutSlots 0 1 2 lanes2NonArgSlots s
       else w.all (fun o => 2256 ≤ o)) &&
      MlKemV5BufSim.lookupNat s 29072 == some (.clamp256 0) &&
      MlKemV5BufSim.lookupNat s 29080 == some (.clamp256 1) &&
      MlKemV5BufSim.lookupNat s 29088 == some (.clamp256 2) &&
      let tna := ta.map (sEnvGet e); let fna := fa.map (sEnvGet e)
      tna.all (· != .unk) && fna.all (· != .unk) &&
      checkDTree fn s tBranch tb tna && checkDTree fn s fBranch fb fna
    | _, _ => false

private def b79FBranch : DTree := .cond 80 (.ge256 1) (.cond 83 (.gt255 0) .to139 .to84) (.br 81 .to84)
private def b136FBranch : DTree := .cond 137 (.ge256 1) (.cond 83 (.gt255 0) .to139 .to84) (.br 138 .to84)

private theorem checkB79Dispatch_ok :
    checkDispatchRoot mlkemV5GenKp_l1 79 b79ArgsSym b79InitSlots false (.br 82 .to84) b79FBranch = true := by
  decide +kernel

private theorem checkB136Dispatch_ok :
    checkDispatchRoot mlkemV5GenKp_l1 136 b136ArgsSym b136InitSlots true .to84 b136FBranch = true := by
  decide +kernel

private theorem squeezeLiveSlots_of_sPreservedOutside8 {s0 s1 s2 : CryptoGames.SHA3.KeccakState}
    {written : List Nat} {st st' : List (BitVec 8)}
    (hLive : SqueezeLiveSlots s0 s1 s2 st) (hLen' : st'.length = 29968)
    (hPres : SPreservedOutside8 written st st')
    (hDisj : written.all (fun o => 2256 ≤ o) = true) :
    SqueezeLiveSlots s0 s1 s2 st' := by
  have hGe : ∀ w ∈ written, 2256 ≤ w := by simpa [List.all_eq_true] using hDisj
  have hAt : ∀ off, off + 8 ≤ 2256 → (st'.drop off).take 8 = (st.drop off).take 8 := fun off hb =>
    hPres off 8 (by omega) fun w hw => Or.inr (by have := hGe w hw; omega)
  have hL01 : ∀ p ∈ lanes01Slots, p.1 % 8 = 0 ∧ p.1 + 16 ≤ 2256 := by decide
  have hL2 : ∀ p ∈ lanes2NonArgSlots, p.1 % 8 = 0 ∧ p.1 + 16 ≤ 2256 := by decide
  refine ⟨hLen', fun p hp => ?_, fun p hp => ?_⟩
  · have hP := hL01 p hp
    exact ⟨(hAt p.1 (by omega)).trans (hLive.2.1 p hp).1, (hAt (p.1 + 8) (by omega)).trans (hLive.2.1 p hp).2⟩
  · have hP := hL2 p hp
    exact ⟨(hAt p.1 (by omega)).trans (hLive.2.2 p hp).1, (hAt (p.1 + 8) (by omega)).trans (hLive.2.2 p hp).2⟩

private theorem bufReaches_of_checkDTree
    {fn : V4Fn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls rcAddr col : BitVec 64} {rho stack : List (BitVec 8)}
    {s0 s1 s2 : CryptoGames.SHA3.KeccakState} {extraW : Nat → BitVec 64}
    {slots : List (Nat × SWord)} {Stop : ProofLib.Core.V5.StepOutcome → BufMem → Prop}
    (hSlots : SSlotsMatch8 (ab 0) rcAddr col rho (mkTriStates s0 s1 s2) extraW slots stack) :
    ∀ {t : DTree} {b : BlockId} {args : List SVal}, checkDTree fn slots t b args = true →
      Stop (if dTreeIs139 extraW t then .jump 139 (b139ArgsVal (ab 0) rcAddr col) [] else .jump 84 (b84ArgsVal (ab 0) rcAddr col s0 s1 s2) []) [.init (ab 0) .full stack] →
      BufReaches (promoteFn fn (keptAllocaPlan 29968)) symAddr ab tls Stop
        b (args.map (SVal.eval (ab 0) rcAddr col rho (mkTriStates s0 s1 s2) extraW (fun _ => .int .w64 0#64)))
        [] [.init (ab 0) .full stack] arm64BufRawSem
  | .to84, _, _, hChk, hDone | .to139, _, _, hChk, hDone => by
    simp only [checkDTree, Bool.and_eq_true, beq_iff_eq] at hChk; rcases hChk with ⟨rfl, rfl⟩
    exact ProofLib.Core.V5.BufReaches.done _ _ _ _ hDone
  | .br bid next, b, args, hChk, hDone => by
    unfold checkDTree at hChk; simp only [Bool.and_eq_true, beq_iff_eq] at hChk; rcases hChk with ⟨rfl, hBlkM⟩
    cases hBlk : fn.blocks[bid]? with | none => simp [hBlk] at hBlkM | some blk =>
    rw [hBlk] at hBlkM; dsimp only at hBlkM
    cases hStep : stepSOpsWith true blk.ops args.reverse slots [] with | none => simp [hStep] at hBlkM | some st =>
    rcases st with ⟨e, s', w'⟩; rw [hStep] at hBlkM; cases w' with | cons _ _ => cases hBlkM | nil =>
    cases hTerm : blk.term with
    | br nb idxs =>
      rw [hTerm] at hBlkM; simp only [Bool.and_eq_true] at hBlkM
      refine ProofLib.Core.V5.BufReaches.step_blk_eq hBlk (ProofLib.Core.V5.promoteBlock_ops_empty (keptAllocaPlan 29968) bid blk rfl rfl) ?_
      rw [← List.map_reverse]
      refine bufFuncMReaches_of_stepSOps_rel (allowUnk := true) hStep (sEnvMatches_map _ _) hSlots fun st1 ce1 _ _ hEqSt hM1 => ?_
      cases hEqSt rfl; simp only [hTerm, ProofLib.Core.V5.evalPromotedTerm, sEnvGetList_eq_map hM1 hBlkM.1]
      exact ProofLib.Core.V5.BufFuncMReaches.ret (bufReaches_of_checkDTree hSlots hBlkM.2 hDone)
    | _ => simp [hTerm] at hBlkM
  | .cond bid cb tBranch fBranch, b, args, hChk, hDone => by
    unfold checkDTree at hChk; simp only [Bool.and_eq_true, beq_iff_eq] at hChk; rcases hChk with ⟨rfl, hBlkM⟩
    cases hBlk : fn.blocks[bid]? with | none => simp [hBlk] at hBlkM | some blk =>
    rw [hBlk] at hBlkM; dsimp only at hBlkM
    cases hStep : stepSOpsWith true blk.ops args.reverse slots [] with | none => simp [hStep] at hBlkM | some st =>
    rcases st with ⟨e, s', w'⟩; rw [hStep] at hBlkM; cases w' with | cons _ _ => cases hBlkM | nil =>
    cases hTerm : blk.term with
    | condBr cv tb ta fb fa =>
      rw [hTerm] at hBlkM; simp only [Bool.and_eq_true, beq_iff_eq] at hBlkM
      rcases hBlkM with ⟨hCv, ⟨⟨hNoT, hNoF⟩, hT⟩, hF⟩
      refine ProofLib.Core.V5.BufReaches.step_blk_eq hBlk (ProofLib.Core.V5.promoteBlock_ops_empty (keptAllocaPlan 29968) bid blk rfl rfl) ?_
      rw [← List.map_reverse]
      refine bufFuncMReaches_of_stepSOps_rel (allowUnk := true) hStep (sEnvMatches_map _ _) hSlots fun st1 ce1 _ _ hEqSt hM1 => ?_
      cases hEqSt rfl
      have hCond : ProofLib.V4.envGet ce1 cv = .bool (cb.eval extraW) := by simpa [hCv, SVal.eval] using hM1.2 cv (by rw [hCv]; simp)
      simp only [hTerm, ProofLib.Core.V5.evalPromotedTerm, hCond, ProofLib.V4.Val.asBool]
      cases hB : cb.eval extraW
      · simp only [Bool.false_eq_true, ↓reduceIte, sEnvGetList_eq_map hM1 hNoF]
        exact ProofLib.Core.V5.BufFuncMReaches.ret (bufReaches_of_checkDTree hSlots hF (by simpa [dTreeIs139, hB] using hDone))
      · simp only [↓reduceIte, sEnvGetList_eq_map hM1 hNoT]
        exact ProofLib.Core.V5.BufFuncMReaches.ret (bufReaches_of_checkDTree hSlots hT (by simpa [dTreeIs139, hB] using hDone))
    | _ => simp [hTerm] at hBlkM

private theorem step_dispatch_root
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {F : SepProp}
    (hFold : ∀ b vs, wpBlockStep arm64V4Arch .erased (genKpDivEnvCtx pl) cfg mlkemV5GenKp_l1 ab
      post tailPost (fun o _ => onExit o) jump b vs ⊢ jump b vs)
    {rootId : BlockId} {inArgs : List SVal} {inSlots : List (Nat × SWord)}
    {liveCheck : Bool} {tBranch fBranch : DTree}
    {col c0 c1 c2 : BitVec 64} {rho stack : List (BitVec 8)}
    {s0 s1 s2 : CryptoGames.SHA3.KeccakState}
    (hChk : checkDispatchRoot mlkemV5GenKp_l1 rootId inArgs inSlots liveCheck tBranch fBranch = true)
    (hP1 : Phase1AStack (ab 0) rho stack)
    (hLive0 : liveCheck = false → SqueezeLiveSlots s0 s1 s2 stack)
    (hInitSl : SSlotsMatch8 (ab 0) (genKpDivSymAddr pl 3) col rho (mkTriStates s0 s1 s2)
      (fun k => match k with | 0 => c0 | 1 => c1 | _ => c2) inSlots stack)
    (hTreeEq : ∀ extraW : Nat → BitVec 64,
      extraW 0 = c0 → extraW 1 = c1 → extraW 2 = c2 →
      dTreeIs139 extraW (.cond rootId (.lt256 2) tBranch fBranch) =
        decide (256 ≤ c0.toNat ∧ 256 ≤ c1.toNat ∧ 256 ≤ c2.toNat))
    (hToB84 : c0.toNat < 256 ∨ c1.toNat < 256 ∨ c2.toNat < 256 →
      ∀ stack', Phase1AStack (ab 0) rho stack' → SqueezeLiveSlots s0 s1 s2 stack' →
        CounterSlots (BitVec.ofNat 64 (min 256 c0.toNat))
          (BitVec.ofNat 64 (min 256 c1.toNat)) (BitVec.ofNat 64 (min 256 c2.toNat)) stack' →
        (ptsTo (ab 0) .full stack' ∗ F) ⊢ jump 84 (b84ArgsVal (ab 0) (genKpDivSymAddr pl 3) col s0 s1 s2))
    (hToB139 : 256 ≤ c0.toNat ∧ 256 ≤ c1.toNat ∧ 256 ≤ c2.toNat →
      ∀ stack', Phase1AStack (ab 0) rho stack' →
        (ptsTo (ab 0) .full stack' ∗ F) ⊢ jump 139 (b139ArgsVal (ab 0) (genKpDivSymAddr pl 3) col)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      jump rootId (inArgs.map (SVal.eval (ab 0) (genKpDivSymAddr pl 3) col rho (mkTriStates s0 s1 s2)
        (fun k => match k with | 0 => c0 | 1 => c1 | _ => c2) (fun _ => .int .w64 0#64))) := by
  let rcAddr := genKpDivSymAddr pl 3
  let states := mkTriStates s0 s1 s2
  let extraW : Nat → BitVec 64 := fun k => match k with | 0 => c0 | 1 => c1 | _ => c2
  let ev := SVal.eval (ab 0) rcAddr col rho states extraW (fun _ => .int .w64 0#64)
  have hReach : ProofLib.Core.V5.BufReaches (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968))
      (genKpDivEnvCtx pl).symAddr ab cfg.tlsBase
      (fun out m' => ∃ st', m' = [.init (ab 0) .full st'] ∧ Phase1AStack (ab 0) rho st' ∧ SqueezeLiveSlots s0 s1 s2 st' ∧
        CounterSlots (BitVec.ofNat 64 (min 256 c0.toNat)) (BitVec.ofNat 64 (min 256 c1.toNat)) (BitVec.ofNat 64 (min 256 c2.toNat)) st' ∧
        out = if decide (256 ≤ c0.toNat ∧ 256 ≤ c1.toNat ∧ 256 ≤ c2.toNat) then .jump 139 (b139ArgsVal (ab 0) rcAddr col) []
              else .jump 84 (b84ArgsVal (ab 0) rcAddr col s0 s1 s2) [])
      rootId (inArgs.map ev) [] [.init (ab 0) .full stack] arm64BufRawSem := by
    unfold checkDispatchRoot at hChk; cases hBlk : mlkemV5GenKp_l1.blocks[rootId]? with | none => simp [hBlk] at hChk | some blk =>
    rw [hBlk] at hChk; dsimp only at hChk
    cases hStep : stepSOpsWith true blk.ops inArgs.reverse inSlots [] with | none => simp [hStep] at hChk | some st =>
    rcases st with ⟨e, s, w⟩; rw [hStep] at hChk
    cases hTerm : blk.term with
    | condBr cv tb ta fb fa =>
      rw [hTerm] at hChk; simp only [Bool.and_eq_true, beq_iff_eq] at hChk
      rcases hChk with ⟨⟨⟨⟨⟨hCv, hLiveW⟩, hLk0⟩, hLk1⟩, hLk2⟩, ⟨⟨hNoT, hNoF⟩, hT⟩, hF⟩
      refine ProofLib.Core.V5.BufReaches.step_blk_eq hBlk (ProofLib.Core.V5.promoteBlock_ops_empty (keptAllocaPlan 29968) rootId blk rfl rfl) ?_
      rw [← List.map_reverse]
      refine bufFuncMReaches_of_stepSOps_rel (allowUnk := true) hStep (sEnvMatches_map ev _) hInitSl fun st1 ce1 hSl1 hPr1 _ hM1 => ?_
      have ⟨hP1_1, hLive1⟩ : Phase1AStack (ab 0) rho st1 ∧ SqueezeLiveSlots s0 s1 s2 st1 := by
        cases liveCheck with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hLiveW
          exact ⟨phase1AStack_of_sPreservedOutside8 hP1 hSl1.1 hPr1 (by
            simp only [List.all_eq_true, decide_eq_true_eq] at hLiveW ⊢; intro x hx; have := hLiveW x hx; simp [disjointPhase1A8]; omega),
            squeezeLiveSlots_of_sPreservedOutside8 (hLive0 rfl) hSl1.1 hPr1 hLiveW⟩
        | true =>
          simp only [↓reduceIte, Bool.and_eq_true] at hLiveW
          exact ⟨phase1AStack_of_sPreservedOutside8 hP1 hSl1.1 hPr1 hLiveW.1, squeezeLiveSlotsFor_of_check hSl1 hLiveW.2⟩
      have hCnt1 : CounterSlots (BitVec.ofNat 64 (min 256 c0.toNat)) (BitVec.ofNat 64 (min 256 c1.toNat)) (BitVec.ofNat 64 (min 256 c2.toNat)) st1 :=
        ⟨(hSl1.2 29072 _ hLk0).2.2, (hSl1.2 29080 _ hLk1).2.2, (hSl1.2 29088 _ hLk2).2.2⟩
      have hCond : ProofLib.V4.envGet ce1 cv = .bool ((SBool.lt256 2).eval extraW) := by simpa [hCv, ev, SVal.eval] using hM1.2 cv (by rw [hCv]; simp)
      have hEqD := congrArg (fun b => if b then ProofLib.Core.V5.StepOutcome.jump 139 (b139ArgsVal (ab 0) rcAddr col) [] else .jump 84 (b84ArgsVal (ab 0) rcAddr col s0 s1 s2) []) (hTreeEq extraW rfl rfl rfl)
      simp only [hTerm, ProofLib.Core.V5.evalPromotedTerm, hCond, ProofLib.V4.Val.asBool]
      cases hB : (SBool.lt256 2).eval extraW
      · simp only [Bool.false_eq_true, ↓reduceIte, sEnvGetList_eq_map hM1 hNoF]
        exact ProofLib.Core.V5.BufFuncMReaches.ret (bufReaches_of_checkDTree hSl1 hF ⟨st1, rfl, hP1_1, hLive1, hCnt1, by simpa [dTreeIs139, hB] using hEqD⟩)
      · simp only [↓reduceIte, sEnvGetList_eq_map hM1 hNoT]
        exact ProofLib.Core.V5.BufFuncMReaches.ret (bufReaches_of_checkDTree hSl1 hT ⟨st1, rfl, hP1_1, hLive1, hCnt1, by simpa [dTreeIs139, hB] using hEqD⟩)
    | _ => simp [hTerm] at hChk
  refine Entails.trans (by simp only [interpBufMem_cons_init, interpBufMem_nil, sepConj_emp]; exact Entails.refl _ :
      _ ⊢ interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗ F) ?_
  refine wpJump_of_bufReaches hFold hReach (fun nb nvs nrs m' ⟨st', hMem, hP1', hLive', hCnt', hOut⟩ => ?_)
    (fun _ _ _ ⟨_, _, _, _, _, hEq⟩ => by split at hEq <;> cases hEq)
  subst hMem; simp only [interpBufMem_cons_init, interpBufMem_nil, sepConj_emp]
  by_cases hAll : 256 ≤ c0.toNat ∧ 256 ≤ c1.toNat ∧ 256 ≤ c2.toNat
  · rw [decide_eq_true hAll] at hOut; cases hOut; exact hToB139 hAll st' hP1'
  · rw [decide_eq_false hAll] at hOut; cases hOut; exact hToB84 (by omega) st' hP1' hLive' hCnt'

private theorem dTreeIs139_of_tri {rootId b1 b2 : BlockId} {tB : DTree}
    {extraW : Nat → BitVec 64} {c0 c1 c2 : BitVec 64}
    (htB : dTreeIs139 extraW tB = false) (h0 : extraW 0 = c0) (h1 : extraW 1 = c1) (h2 : extraW 2 = c2) :
    dTreeIs139 extraW (.cond rootId (.lt256 2) tB (.cond b1 (.ge256 1) (.cond 83 (.gt255 0) .to139 .to84) (.br b2 .to84))) =
      decide (256 ≤ c0.toNat ∧ 256 ≤ c1.toNat ∧ 256 ≤ c2.toNat) := by
  simp only [dTreeIs139, htB, SBool.eval, h0, h1, h2, bv64_gt255_iff]
  simp only [BitVec.le_def, BitVec.toNat_ofNat]
  split_ifs <;> simp_all

private theorem step_b79_dispatch
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {F : SepProp}
    (hFold : ∀ b vs, wpBlockStep arm64V4Arch .erased (genKpDivEnvCtx pl) cfg mlkemV5GenKp_l1 ab
      post tailPost (fun o _ => onExit o) jump b vs ⊢ jump b vs)
    {col c0 c1 c2 : BitVec 64} {rho stack : List (BitVec 8)}
    {s0 s1 s2 : CryptoGames.SHA3.KeccakState}
    (hP1 : Phase1AStack (ab 0) rho stack)
    (hLive : SqueezeLiveSlots s0 s1 s2 stack)
    (h2112 : (stack.drop 2112).take 8 = Val.encodeLE .w64 (.int .w64 (s2.getD 23 0#64)) ∧
      (stack.drop 2120).take 8 = Val.encodeLE .w64 (.int .w64 (s2.getD 23 0#64)))
    (hCnt : CounterSlots c0 c1 c2 stack)
    (hToB84 : c0.toNat < 256 ∨ c1.toNat < 256 ∨ c2.toNat < 256 →
      ∀ stack', Phase1AStack (ab 0) rho stack' → SqueezeLiveSlots s0 s1 s2 stack' →
        CounterSlots (BitVec.ofNat 64 (min 256 c0.toNat))
          (BitVec.ofNat 64 (min 256 c1.toNat)) (BitVec.ofNat 64 (min 256 c2.toNat)) stack' →
        (ptsTo (ab 0) .full stack' ∗ F) ⊢
          jump 84 (b84ArgsVal (ab 0) (genKpDivSymAddr pl 3) col s0 s1 s2))
    (hToB139 : 256 ≤ c0.toNat ∧ 256 ≤ c1.toNat ∧ 256 ≤ c2.toNat →
      ∀ stack', Phase1AStack (ab 0) rho stack' →
        (ptsTo (ab 0) .full stack' ∗ F) ⊢
          jump 139 (b139ArgsVal (ab 0) (genKpDivSymAddr pl 3) col)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      jump 79 (b79ArgsVal (ab 0) (genKpDivSymAddr pl 3) col s0 s1 s2) := by
  have hArgs : b79ArgsVal (ab 0) (genKpDivSymAddr pl 3) col s0 s1 s2 =
      b79ArgsSym.map (SVal.eval (ab 0) (genKpDivSymAddr pl 3) col rho (mkTriStates s0 s1 s2)
        (fun k => match k with | 0 => c0 | 1 => c1 | _ => c2) (fun _ => .int .w64 0#64)) := by
    simp only [b79ArgsVal, b79ArgsSym, List.map_append, List.map_take, List.map_drop]; rfl
  rw [hArgs]
  refine step_dispatch_root hFold checkB79Dispatch_ok hP1 (fun _ => hLive)
    (sSlotsMatch8_of_liveTri (pfx := [(2112, .lane 2 23), (2120, .lane 2 23)]) rfl rfl rfl rfl rfl rfl hLive hCnt (by decide)
      fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨by decide, by decide, h2112.1⟩
        · exact ⟨by decide, by decide, h2112.2⟩)
    (fun _ h0 h1 h2 => dTreeIs139_of_tri rfl h0 h1 h2) hToB84 hToB139

private theorem step_b136_dispatch
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {F : SepProp}
    (hFold : ∀ b vs, wpBlockStep arm64V4Arch .erased (genKpDivEnvCtx pl) cfg mlkemV5GenKp_l1 ab
      post tailPost (fun o _ => onExit o) jump b vs ⊢ jump b vs)
    {col c0 c1 c2 : BitVec 64} {rho stack : List (BitVec 8)}
    {s0 s1 s2 : CryptoGames.SHA3.KeccakState}
    (hP1 : Phase1AStack (ab 0) rho stack)
    (hLive : SqueezeLiveSlotsAtB98 s0 s1 s2 stack)
    (hCnt : CounterSlots c0 c1 c2 stack)
    (hToB84 : c0.toNat < 256 ∨ c1.toNat < 256 ∨ c2.toNat < 256 →
      ∀ stack', Phase1AStack (ab 0) rho stack' → SqueezeLiveSlots s0 s1 s2 stack' →
        CounterSlots (BitVec.ofNat 64 (min 256 c0.toNat))
          (BitVec.ofNat 64 (min 256 c1.toNat)) (BitVec.ofNat 64 (min 256 c2.toNat)) stack' →
        (ptsTo (ab 0) .full stack' ∗ F) ⊢
          jump 84 (b84ArgsVal (ab 0) (genKpDivSymAddr pl 3) col s0 s1 s2))
    (hToB139 : 256 ≤ c0.toNat ∧ 256 ≤ c1.toNat ∧ 256 ≤ c2.toNat →
      ∀ stack', Phase1AStack (ab 0) rho stack' →
        (ptsTo (ab 0) .full stack' ∗ F) ⊢
          jump 139 (b139ArgsVal (ab 0) (genKpDivSymAddr pl 3) col)) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      jump 136 (b136ArgsVal (ab 0) (genKpDivSymAddr pl 3) col s2) := by
  have hArgs : b136ArgsVal (ab 0) (genKpDivSymAddr pl 3) col s2 =
      b136ArgsSym.map (SVal.eval (ab 0) (genKpDivSymAddr pl 3) col rho (mkTriStates s0 s1 s2)
        (fun k => match k with | 0 => c0 | 1 => c1 | _ => c2) (fun _ => .int .w64 0#64)) := by
    simp only [b136ArgsVal, b136ArgsSym, List.map_append, List.map_take, List.map_drop]; rfl
  rw [hArgs]
  refine step_dispatch_root hFold checkB136Dispatch_ok hP1 (fun h => by cases h)
    (by simpa [b136InitSlots] using sSlotsMatch8_of_liveTri (pfx := []) rfl rfl rfl rfl rfl rfl hLive hCnt (by decide) (fun _ h => nomatch h))
    (fun _ h0 h1 h2 => dTreeIs139_of_tri rfl h0 h1 h2) hToB84 hToB139

/-! ### 4e. Column Epilogue (`B139 → B140 → B141 → B142 → B143 → B144 → B145 → B3`) via `MlKemV5SymEngine` -/

private theorem cst16_offc10_lo_zero :
    (Val.encodeLE .w128 (.v128 (decodeU128 cst16_offc10Atom.bytes 0))).take 8 =
      Val.encodeLE .w64 (.int .w64 0#64) := by decide +kernel

private inductive EVal where
  | ptr (off : Nat) | ptrCol (off : Nat) | colVal | colPlus1 | colShl9
  | rcBase | c64 (v : BitVec 64) | c32 (v : BitVec 32) | boolV (b : Bool) | cst80 | any
  deriving DecidableEq

private def eEnvGet (env : List EVal) (v : ProofLib.V4.VarId) : EVal := env[v]?.getD .any

private def EVal.eval (ab0 rcAddr col : BitVec 64) : EVal → Val
  | .ptr off => .int .w64 (ab0 + BitVec.ofNat 64 off)
  | .ptrCol off => .int .w64 (ab0 + BitVec.ofNat 64 (off + 512 * col.toNat))
  | .colVal => .int .w64 col
  | .colPlus1 => .int .w64 (col + 1#64)
  | .colShl9 => .int .w64 (BitVec.ofNat 64 (512 * col.toNat))
  | .rcBase => .int .w64 rcAddr
  | .c64 v => .int .w64 v
  | .c32 v => .int .w32 v
  | .boolV b => .bool b
  | .cst80 => .v128 (decodeU128 cst16_offc10Atom.bytes 0)
  | .any => .int .w64 0#64

private def EEnvMatches (ev : EVal → Val) (senv : List EVal) (cenv : List Val) : Prop :=
  cenv.length = senv.length ∧ ∀ v : Nat, eEnvGet senv v ≠ .any → ProofLib.V4.envGet cenv v = ev (eEnvGet senv v)

private theorem eEnvMatches_cons (ev : EVal → Val) {senv : List EVal} {cenv : List Val}
    (h : EEnvMatches ev senv cenv) (xv : EVal) : EEnvMatches ev (xv :: senv) (ev xv :: cenv) :=
  ⟨by simp [h.1], fun v hNe => by cases v with | zero => rfl | succ k => exact h.2 k hNe⟩

private theorem eEnvMatches_cons_any (ev : EVal → Val) {senv : List EVal} {cenv : List Val}
    (h : EEnvMatches ev senv cenv) (val : Val) : EEnvMatches ev (.any :: senv) (val :: cenv) :=
  ⟨by simp [h.1], fun v hNe => by cases v with | zero => simp [eEnvGet] at hNe | succ k => exact h.2 k hNe⟩

private theorem eEnvMatches_proj {ev : EVal → Val} {senv : List EVal} {cenv : List Val}
    (h : EEnvMatches ev senv cenv) (idxs : List ProofLib.V4.VarId) :
    EEnvMatches ev (idxs.map (eEnvGet senv)).reverse (ProofLib.V4.envGetList cenv idxs).reverse := by
  refine ⟨by simp [ProofLib.V4.envGetList], fun v hNe => ?_⟩
  simp only [ProofLib.V4.envGet, eEnvGet, List.getD_eq_getElem?_getD] at hNe ⊢
  by_cases hv : v < idxs.length
  · rw [List.getElem?_eq_getElem (by simp; omega)] at hNe ⊢
    rw [List.getElem?_eq_getElem (by simp; omega)]
    simp only [Option.getD_some, List.getElem_reverse, List.getElem_map, ProofLib.V4.envGetList] at hNe ⊢
    simpa [ProofLib.V4.envGet, List.getD_eq_getElem?_getD] using h.2 idxs[idxs.length - 1 - v] (by simpa [eEnvGet] using hNe)
  · rw [List.getElem?_eq_none (by simp; omega)] at hNe; simp at hNe

private def stepEPure (p : ProofLib.V4.CorePureOp) (avs : List ProofLib.V4.VarId) (env : List EVal) : Option EVal :=
  match p, avs with
  | .allocaAddr 0 off, [] => if 0 ≤ off then some (.ptr off.toNat) else none
  | .const .w64 c, [] => some (.c64 c)
  | .const .w32 c, [] => some (.c32 c)
  | .zext .w32 .w64, [a] => match eEnvGet env a with | .c32 v => some (.c64 (v.zeroExtend 64)) | _ => none
  | .bin .add .w64, [a, b] =>
    match eEnvGet env a, eEnvGet env b with
    | .ptr o, .c64 c | .c64 c, .ptr o => if o + c.toNat < 29968 then some (.ptr (o + c.toNat)) else none
    | .ptr o, .colShl9 | .colShl9, .ptr o => if o + 1024 < 29968 then some (.ptrCol o) else none
    | .ptrCol o, .c64 c | .c64 c, .ptrCol o => if o + c.toNat + 1024 < 29968 then some (.ptrCol (o + c.toNat)) else none
    | .c64 x, .c64 y => some (.c64 (x + y))
    | _, _ => none
  | .bin .sub .w64, [a, b] =>
    match eEnvGet env a, eEnvGet env b with | .c64 x, .c64 y => some (.c64 (x - y)) | _, _ => some .any
  | .bin .shl .w64, [a, b] =>
    match eEnvGet env a, eEnvGet env b with
    | .colVal, .c64 9#64 => some .colShl9
    | .c64 x, .c64 y => some (.c64 (x <<< (y.toNat % 64)))
    | _, _ => none
  | .bin .or .w64, [a, b] =>
    match eEnvGet env a, eEnvGet env b with
    | .c64 0#64, v | v, .c64 0#64 =>
      match v with | .ptr _ | .ptrCol _ | .colVal | .colPlus1 | .colShl9 | .rcBase | .c64 _ => some v | _ => none
    | _, _ => none
  | .cmp .eq .w64, [a, b] => match eEnvGet env a, eEnvGet env b with | .c64 x, .c64 y => some (.boolV (x == y)) | _, _ => some .any
  | .cmp .ne .w64, [a, b] => match eEnvGet env a, eEnvGet env b with | .c64 x, .c64 y => some (.boolV (x != y)) | _, _ => some .any
  | .cmp .slt .w64, [_, _] | .cmp .uge .w64, [_, _] | .ovf .subS .w64, [_, _] => some .any
  | _, _ => none

private theorem stepEPure_sound {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls rcAddr col : BitVec 64} (hCol : col.toNat < 3)
    {p : ProofLib.V4.CorePureOp} {avs : List ProofLib.V4.VarId} {senv : List EVal} {cenv : List Val} {v1 : EVal}
    (hEnv : EEnvMatches (EVal.eval (ab 0) rcAddr col) senv cenv)
    (hStep : stepEPure p avs senv = some v1) (hNe : v1 ≠ .any) :
    ProofLib.V4.evalCorePureOp symAddr ab tls p (ProofLib.V4.envGetList cenv avs) = EVal.eval (ab 0) rcAddr col v1 := by
  let ev := EVal.eval (ab 0) rcAddr col
  have hG : ∀ v r, eEnvGet senv v = r → r ≠ .any → ProofLib.V4.envGet cenv v = ev r := fun v r hr hn => by
    rw [← hr]; exact hEnv.2 v (by rw [hr]; exact hn)
  have hL2 : ∀ {a b : ProofLib.V4.VarId} {x y : EVal}, eEnvGet senv a = x → eEnvGet senv b = y → x ≠ .any → y ≠ .any →
      ProofLib.V4.envGetList cenv [a, b] = [ev x, ev y] := fun ha hb hx hy => by
    simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hG _ _ ha hx, hG _ _ hb hy]
  unfold stepEPure at hStep; split at hStep
  · rename_i off; split_ifs at hStep; cases hStep; cases off with | ofNat _ => rfl | negSucc _ => omega
  · cases hStep; rfl
  · cases hStep; rfl
  · rename_i a; generalize ha : eEnvGet senv a = ea at hStep; split at hStep; swap; · cases hStep
    cases hStep; simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, hG a _ ha (by simp), ev, EVal.eval, ProofLib.Core.V5.evalCorePureOp_zext]
  · rename_i a b; generalize ha : eEnvGet senv a = ea at hStep; generalize hb : eEnvGet senv b = eb at hStep
    have hA1 : ∀ o (c : BitVec 64), (ab 0 + BitVec.ofNat 64 o) + c = ab 0 + BitVec.ofNat 64 (o + c.toNat) := fun o c => by rw [BitVec.add_assoc, BitVec.ofNat_add]; simp
    have hA2 : ∀ o, (ab 0 + BitVec.ofNat 64 o) + BitVec.ofNat 64 (512 * col.toNat) = ab 0 + BitVec.ofNat 64 (o + 512 * col.toNat) := fun o => by rw [BitVec.add_assoc, BitVec.ofNat_add]
    have hA3 : ∀ o (c : BitVec 64), (ab 0 + BitVec.ofNat 64 (o + 512 * col.toNat)) + c = ab 0 + BitVec.ofNat 64 (o + c.toNat + 512 * col.toNat) := fun o c => by
      have hc : c = BitVec.ofNat 64 c.toNat := by simp
      rw [BitVec.add_assoc]; congr 1; conv_lhs => rw [hc]
      rw [← BitVec.ofNat_add]; congr 1; omega
    split at hStep
    · split_ifs at hStep; cases hStep; simp only [hL2 ha hb (by simp) (by simp), ev, EVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_add]; exact congrArg (Val.int .w64) (hA1 _ _)
    · split_ifs at hStep; cases hStep; simp only [hL2 ha hb (by simp) (by simp), ev, EVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_add]; exact congrArg (Val.int .w64) ((BitVec.add_comm _ _).trans (hA1 _ _))
    · split_ifs at hStep; cases hStep; simp only [hL2 ha hb (by simp) (by simp), ev, EVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_add]; exact congrArg (Val.int .w64) (hA2 _)
    · split_ifs at hStep; cases hStep; simp only [hL2 ha hb (by simp) (by simp), ev, EVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_add]; exact congrArg (Val.int .w64) ((BitVec.add_comm _ _).trans (hA2 _))
    · split_ifs at hStep; cases hStep; simp only [hL2 ha hb (by simp) (by simp), ev, EVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_add]; exact congrArg (Val.int .w64) (hA3 _ _)
    · split_ifs at hStep; cases hStep; simp only [hL2 ha hb (by simp) (by simp), ev, EVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_add]; exact congrArg (Val.int .w64) ((BitVec.add_comm _ _).trans (hA3 _ _))
    · cases hStep; simp only [hL2 ha hb (by simp) (by simp), ev, EVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_add]
    · cases hStep
  · rename_i a b; generalize ha : eEnvGet senv a = ea at hStep; generalize hb : eEnvGet senv b = eb at hStep
    split at hStep <;> (cases hStep; try exact absurd rfl hNe)
    simp only [hL2 ha hb (by simp) (by simp), ev, EVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_sub]
  · rename_i a b; generalize ha : eEnvGet senv a = ea at hStep; generalize hb : eEnvGet senv b = eb at hStep
    split at hStep <;> cases hStep
    · simp only [hL2 ha hb (by simp) (by simp), ev, EVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_shl]
      congr 1; rcases (show col = 0#64 ∨ col = 1#64 ∨ col = 2#64 by bv_omega) with rfl | rfl | rfl <;> rfl
    · simp only [hL2 ha hb (by simp) (by simp), ev, EVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_shl]
  · rename_i a b; generalize ha : eEnvGet senv a = ea at hStep; generalize hb : eEnvGet senv b = eb at hStep
    have hW64 : ∀ v : EVal, (match v with | .ptr _ | .ptrCol _ | .colVal | .colPlus1 | .colShl9 | .rcBase | .c64 _ => some v | _ => none) = some v1 →
        v = v1 ∧ v ≠ .any ∧ ∃ x, ev v = .int .w64 x := fun v hm => by cases v <;> simp at hm; all_goals exact ⟨hm, by simp, _, rfl⟩
    split at hStep <;> try cases hStep
    · obtain ⟨rfl, hvNe, x, hx⟩ := hW64 eb hStep
      rw [hL2 ha hb (by simp) hvNe, hx]; simp only [ev, EVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_or, BitVec.zero_or]; exact hx.symm
    · obtain ⟨rfl, hvNe, x, hx⟩ := hW64 ea hStep
      rw [hL2 ha hb hvNe (by simp), hx]; simp only [ev, EVal.eval, ProofLib.Core.V5.evalCorePureOp_bin_or, BitVec.or_zero]; exact hx.symm
  · rename_i a b; generalize ha : eEnvGet senv a = ea at hStep; generalize hb : eEnvGet senv b = eb at hStep
    split at hStep <;> (cases hStep; try exact absurd rfl hNe)
    simp only [hL2 ha hb (by simp) (by simp), ev, EVal.eval, ProofLib.V4.evalCorePureOp]; rfl
  · rename_i a b; generalize ha : eEnvGet senv a = ea at hStep; generalize hb : eEnvGet senv b = eb at hStep
    split at hStep <;> (cases hStep; try exact absurd rfl hNe)
    simp only [hL2 ha hb (by simp) (by simp), ev, EVal.eval, ProofLib.V4.evalCorePureOp]; rfl
  · cases hStep; exact absurd rfl hNe
  · cases hStep; exact absurd rfl hNe
  · cases hStep; exact absurd rfl hNe
  · cases hStep

private def stepEOp (op : Op) (env : List EVal) (z : Bool) : Option (List EVal × Bool) :=
  match op with
  | .pure p avs => (stepEPure p avs env).map (· :: env, z)
  | .load .w64 av =>
    match eEnvGet env av with
    | .ptr off =>
      if off == 56 then some (.ptr 3792 :: env, z)
      else if off == 64 then some (.ptr 17440 :: env, z)
      else if off == 17424 && z then some (.c64 0#64 :: env, z)
      else if off + 8 ≤ 29968 then some (.any :: env, z) else none
    | _ => none
  | .load .w128 av =>
    match eEnvGet env av with
    | .ptr off => if off == 80 then some (.cst80 :: env, z) else if off + 16 ≤ 29968 then some (.any :: env, z) else none
    | _ => none
  | .store .w64 av _ =>
    match eEnvGet env av with
    | .ptr off => if 464 ≤ off && off + 8 ≤ 29968 then some (env, z && (off + 8 ≤ 17424 || 17432 ≤ off)) else none
    | _ => none
  | .store .w128 av vv =>
    match eEnvGet env av with
    | .ptr off =>
      if 464 ≤ off && off + 16 ≤ 29968 then
        some (env, if off == 17424 && eEnvGet env vv == .cst80 then true else z && (off + 16 ≤ 17424 || 17432 ≤ off))
      else none
    | _ => none
  | .call 1 1 [dv, sv, lv] =>
    match eEnvGet env dv, eEnvGet env sv, eEnvGet env lv with
    | .ptr d, .ptr s, .c64 n =>
      if 464 ≤ d && d + n.toNat ≤ 29968 && s + n.toNat ≤ 29968 && (d + n.toNat ≤ s || s + n.toNat ≤ d) then
        some (.ptr d :: env, z && (d + n.toNat ≤ 17424 || 17432 ≤ d)) else none
    | .ptrCol d, .ptr s, .c64 n =>
      if 464 ≤ d && d + 1024 + n.toNat ≤ 29968 && s + n.toNat ≤ 29968 && (d + 1024 + n.toNat ≤ s || s + n.toNat ≤ d) then
        some (.ptrCol d :: env, z && (d + 1024 + n.toNat ≤ 17424 || 17432 ≤ d)) else none
    | _, _, _ => none
  | _ => none

private def stepEOps : List Op → List EVal → Bool → Option (List EVal × Bool)
  | [], env, z => some (env, z)
  | op :: rest, env, z => (stepEOp op env z).bind fun (e', z') => stepEOps rest e' z'

private theorem arm64WpFuncM_of_stepEOps
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {α : Type} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {F : SepProp} {col : BitVec 64} {rho : List (BitVec 8)}
    (hab : (ab 0).toNat + 29968 ≤ 2 ^ 64) (hCol : col.toNat < 3)
    {ops : List Op} {senv senv' : List EVal} {cenv : List Val} {z z' : Bool} {stack : List (BitVec 8)}
    {k : List Val → ProofLib.Core.V5.RegEnv → ProofLib.Core.V5.FuncM α}
    (hStep : stepEOps ops senv z = some (senv', z'))
    (hEnv : EEnvMatches (EVal.eval (ab 0) (genKpDivSymAddr pl 3) col) senv cenv)
    (hP1 : Phase1AStack (ab 0) rho stack)
    (hZ : z = true → (stack.drop 17424).take 8 = Val.encodeLE .w64 (.int .w64 0#64))
    (hCont : ∀ stack' cenv', Phase1AStack (ab 0) rho stack' →
      (z' = true → (stack'.drop 17424).take 8 = Val.encodeLE .w64 (.int .w64 0#64)) →
      EEnvMatches (EVal.eval (ab 0) (genKpDivSymAddr pl 3) col) senv' cenv' →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        ProofLib.Arm64.V5.arm64WpFuncM (genKpDivEnvCtx pl) cfg onExit Q Qtail (k cenv' [])) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      ProofLib.Arm64.V5.arm64WpFuncM (genKpDivEnvCtx pl) cfg onExit Q Qtail
        (ProofLib.Core.V5.evalPromotedOps (genKpDivEnvCtx pl).symAddr ab cfg.tlsBase (ops.map .orig) cenv [] k) := by
  let ev := EVal.eval (ab 0) (genKpDivSymAddr pl 3) col
  induction ops generalizing senv cenv z stack with
  | nil => simp [stepEOps] at hStep; rcases hStep with ⟨rfl, rfl⟩; exact hCont stack cenv hP1 hZ hEnv
  | cons op rest ih =>
    simp only [stepEOps, Option.bind_eq_some_iff] at hStep; rcases hStep with ⟨⟨e1, z1⟩, hOp, hRest⟩
    have hGet : ∀ v r, eEnvGet senv v = r → r ≠ .any → ProofLib.V4.envGet cenv v = ev r := fun v r hr hn => by
      rw [← hr]; exact hEnv.2 v (by rw [hr]; exact hn)
    have hLoadK : ∀ (w : MemW) (off : Nat) (x : Val), off + w.bytes ≤ 29968 →
        (stack.drop off).take w.bytes = Val.encodeLE w x → ProofLib.V4.Val.decodeLE w (Val.encodeLE w x) = x →
        ((ptsTo (ab 0) .full stack ∗ F) ⊢ ProofLib.Arm64.V5.arm64WpFuncM (genKpDivEnvCtx pl) cfg onExit Q Qtail
          (ProofLib.Core.V5.evalPromotedOps (genKpDivEnvCtx pl).symAddr ab cfg.tlsBase (rest.map .orig) (x :: cenv) [] k)) →
        (ptsTo (ab 0) .full stack ∗ F) ⊢ ProofLib.Arm64.V5.arm64WpFuncM (genKpDivEnvCtx pl) cfg onExit Q Qtail
          (.load w (ab 0 + BitVec.ofNat 64 off) fun val =>
            ProofLib.Core.V5.evalPromotedOps (genKpDivEnvCtx pl).symAddr ab cfg.tlsBase (rest.map .orig) (val :: cenv) [] k) :=
      fun w off x hBnd hSl hDec hK => ProofLib.Core.V5.BufCell.read_sound arm64V4Arch (genKpDivEnvCtx pl) cfg (fun o _ => onExit o)
        (by rw [ProofLib.Core.V5.BufCell.read_init_at (ab 0) .full stack off w (by rw [hP1.len]; decide) (by rw [hP1.len]; exact hBnd), hSl, hDec]) hK
    have hLoadA : ∀ (w : MemW) (off : Nat), off + w.bytes ≤ 29968 →
        (∀ x, (ptsTo (ab 0) .full stack ∗ F) ⊢ ProofLib.Arm64.V5.arm64WpFuncM (genKpDivEnvCtx pl) cfg onExit Q Qtail
          (ProofLib.Core.V5.evalPromotedOps (genKpDivEnvCtx pl).symAddr ab cfg.tlsBase (rest.map .orig) (x :: cenv) [] k)) →
        (ptsTo (ab 0) .full stack ∗ F) ⊢ ProofLib.Arm64.V5.arm64WpFuncM (genKpDivEnvCtx pl) cfg onExit Q Qtail
          (.load w (ab 0 + BitVec.ofNat 64 off) fun val =>
            ProofLib.Core.V5.evalPromotedOps (genKpDivEnvCtx pl).symAddr ab cfg.tlsBase (rest.map .orig) (val :: cenv) [] k) :=
      fun w off hBnd hK => ProofLib.Core.V5.BufCell.read_sound arm64V4Arch (genKpDivEnvCtx pl) cfg (fun o _ => onExit o)
        (ProofLib.Core.V5.BufCell.read_init_at (ab 0) .full stack off w (by rw [hP1.len]; decide) (by rw [hP1.len]; exact hBnd)) (hK _)
    have hStore : ∀ (w : MemW) (off : Nat) (val : Val), 464 ≤ off → off + w.bytes ≤ 29968 →
        (∀ st1, st1 = ProofLib.Core.V5.updateBytes stack off (Val.encodeLE w val) → Phase1AStack (ab 0) rho st1 →
          (ptsTo (ab 0) .full st1 ∗ F) ⊢ ProofLib.Arm64.V5.arm64WpFuncM (genKpDivEnvCtx pl) cfg onExit Q Qtail
            (ProofLib.Core.V5.evalPromotedOps (genKpDivEnvCtx pl).symAddr ab cfg.tlsBase (rest.map .orig) cenv [] k)) →
        (ptsTo (ab 0) .full stack ∗ F) ⊢ ProofLib.Arm64.V5.arm64WpFuncM (genKpDivEnvCtx pl) cfg onExit Q Qtail
          (.store w (ab 0 + BitVec.ofNat 64 off) val fun _ =>
            ProofLib.Core.V5.evalPromotedOps (genKpDivEnvCtx pl).symAddr ab cfg.tlsBase (rest.map .orig) cenv [] k) := by
      intro w off val hGe hLe hK
      have hEL := ProofLib.V4.Val.encodeLE_length w val
      have hEnd : off + (Val.encodeLE w val).length ≤ stack.length := by rw [hP1.len, hEL]; exact hLe
      refine ProofLib.Core.V5.BufCell.write_sound arm64V4Arch (genKpDivEnvCtx pl) cfg (fun o _ => onExit o)
        (ProofLib.Core.V5.BufCell.write_init_at (ab 0) stack off w val (by rw [hP1.len]; decide) (by rw [hP1.len]; exact hLe))
        (Entails.trans (sepConj_mono_left F (sepConj_elim_left _ _)) (hK _ rfl
          (phase1AStack_of_pres464 hP1 (by rw [MlKemV5SymEngine.updateBytes_length hEnd, hP1.len])
            fun o l hb => MlKemV5SymEngine.updateBytes_slice_disjoint hEnd (Or.inl (by omega)))))
    have hCpy : ∀ (dOff s n : Nat) (retEv : EVal), ev retEv = .int .w64 (ab 0 + BitVec.ofNat 64 dOff) →
        464 ≤ dOff → dOff + n ≤ 29968 → s + n ≤ 29968 → (dOff + n ≤ s ∨ s + n ≤ dOff) → e1 = retEv :: senv →
        (z1 = true → z = true ∧ (dOff + n ≤ 17424 ∨ 17432 ≤ dOff)) →
        (ptsTo (ab 0) .full stack ∗ F) ⊢ ProofLib.Arm64.V5.arm64WpFuncM (genKpDivEnvCtx pl) cfg onExit Q Qtail
          (.call 1 1 [.int .w64 (ab 0 + BitVec.ofNat 64 dOff), .int .w64 (ab 0 + BitVec.ofNat 64 s), .int .w64 (BitVec.ofNat 64 n)] fun rets =>
            ProofLib.Core.V5.evalPromotedOps (genKpDivEnvCtx pl).symAddr ab cfg.tlsBase (rest.map .orig) (rets.reverse ++ cenv) [] k) := by
      intro dOff s n retEv hRetEq hGe hD hS hDisj he1 hZImp; subst he1
      refine MlKemV5SymEngine.arm64WpFuncM_call_memcpy_stack (Or.inr (Or.inl ⟨rfl, rfl, (stack.drop s).take n, Or.inr ⟨(stack.drop dOff).take n, rfl⟩⟩))
        (by rw [hP1.len]; exact hab) (by rw [hP1.len]; decide) (by rw [hP1.len]; exact hD) (by rw [hP1.len]; exact hS) hDisj ?_
      have hPatLen : ((stack.drop s).take n).length = n := by simp [hP1.len]; omega
      have hEnd : dOff + ((stack.drop s).take n).length ≤ stack.length := by rw [hP1.len, hPatLen]; exact hD
      simpa only [List.reverse_singleton, List.singleton_append, ← hRetEq] using
        ih hRest (eEnvMatches_cons ev hEnv retEv)
          (phase1AStack_of_pres464 hP1 (by rw [MlKemV5SymEngine.updateBytes_length hEnd, hP1.len])
            fun o l hb => MlKemV5SymEngine.updateBytes_slice_disjoint hEnd (Or.inl (by omega)))
          (fun hz1 => by obtain ⟨hz0, hD17⟩ := hZImp hz1; rw [MlKemV5SymEngine.updateBytes_slice_disjoint hEnd (by omega)]; exact hZ hz0)
    simp only [List.map_cons]; cases op with
    | pure p avs =>
      simp only [stepEOp, Option.map_eq_some_iff, Prod.mk.injEq] at hOp; rcases hOp with ⟨v1, hP, rfl, rfl⟩
      simp only [ProofLib.Core.V5.evalPromotedOps]
      by_cases hA : v1 = .any
      · subst hA; exact ih hRest (eEnvMatches_cons_any ev hEnv _) hP1 hZ
      · rw [stepEPure_sound hCol hEnv hP hA]; exact ih hRest (eEnvMatches_cons ev hEnv v1) hP1 hZ
    | load w av =>
      cases w <;> simp only [stepEOp] at hOp <;> try cases hOp
      · cases ha : eEnvGet senv av <;> simp [ha] at hOp
        refine ProofLib.Core.V5.funcm_step_load_val (A := arm64V4Arch) (by rw [hGet av _ ha (by simp)]) ?_
        split_ifs at hOp with h56 h64 h17 hBnd <;> cases hOp
        · subst h56; exact hLoadK .w64 56 (ev (.ptr 3792)) (by decide) hP1.slot56 (Val.decodeLE_encodeLE .w64 rfl) (ih hRest (eEnvMatches_cons ev hEnv _) hP1 hZ)
        · subst h64; exact hLoadK .w64 64 (ev (.ptr 17440)) (by decide) hP1.slot64 (Val.decodeLE_encodeLE .w64 rfl) (ih hRest (eEnvMatches_cons ev hEnv _) hP1 hZ)
        · rcases h17 with ⟨rfl, hz⟩; exact hLoadK .w64 17424 (ev (.c64 0#64)) (by decide) (hZ hz) (Val.decodeLE_encodeLE .w64 rfl) (ih hRest (eEnvMatches_cons ev hEnv _) hP1 hZ)
        · exact hLoadA .w64 _ (by simp [MemW.bytes]; omega) fun x => ih hRest (eEnvMatches_cons_any ev hEnv x) hP1 hZ
      · cases ha : eEnvGet senv av <;> simp [ha] at hOp
        refine ProofLib.Core.V5.funcm_step_load_val (A := arm64V4Arch) (by rw [hGet av _ ha (by simp)]) ?_
        split_ifs at hOp with h80 hBnd <;> cases hOp
        · subst h80; exact hLoadK .w128 80 (ev .cst80) (by decide) hP1.slot80 (Val.decodeLE_encodeLE .w128 rfl) (ih hRest (eEnvMatches_cons ev hEnv _) hP1 hZ)
        · exact hLoadA .w128 _ (by simp [MemW.bytes]; omega) fun x => ih hRest (eEnvMatches_cons_any ev hEnv x) hP1 hZ
    | store w av vv =>
      cases w <;> simp only [stepEOp] at hOp <;> try cases hOp
      · cases ha : eEnvGet senv av <;> simp [ha] at hOp; rcases hOp with ⟨hRng, rfl, rfl⟩
        refine ProofLib.Core.V5.funcm_step_store_val (A := arm64V4Arch) (by rw [hGet av _ ha (by simp)]; rfl) rfl
          (hStore .w64 _ _ hRng.1 (by simp [MemW.bytes]; omega) fun st1 hSt1 hP1' => ih hRest hEnv hP1' fun hC => by
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hC
            have hEL : (Val.encodeLE .w64 (ProofLib.V4.envGet cenv vv)).length = 8 := Val.encodeLE_length .w64 _
            rw [hSt1, MlKemV5SymEngine.updateBytes_slice_disjoint (by rw [hP1.len, hEL]; omega) (by omega)]; exact hZ hC.1)
      · cases ha : eEnvGet senv av <;> simp [ha] at hOp; rename_i off; rcases hOp with ⟨hRng, rfl, rfl⟩
        refine ProofLib.Core.V5.funcm_step_store_val (A := arm64V4Arch) (by rw [hGet av _ ha (by simp)]; rfl) rfl
          (hStore .w128 off _ hRng.1 (by simp [MemW.bytes]; omega) fun st1 hSt1 hP1' => ih hRest hEnv hP1' fun hC => by
            have hEL : (Val.encodeLE .w128 (ProofLib.V4.envGet cenv vv)).length = 16 := Val.encodeLE_length .w128 _
            by_cases h17 : off = 17424 ∧ eEnvGet senv vv = .cst80
            · rcases h17 with ⟨rfl, hVv⟩
              have hTk : (stack.take 17424).length = 17424 := by simp [hP1.len]
              rw [hSt1]; simp only [ProofLib.Core.V5.updateBytes]
              rw [List.append_assoc, List.drop_append, hTk, Nat.sub_self, List.drop_zero,
                List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_append_of_le_length (by omega), hGet vv _ hVv (by simp)]
              exact cst16_offc10_lo_zero
            · have hC' : z = true ∧ (off + 16 ≤ 17424 ∨ 17432 ≤ off) := by simpa [h17] using hC
              rw [hSt1, MlKemV5SymEngine.updateBytes_slice_disjoint (by rw [hP1.len, hEL]; omega) (by omega)]; exact hZ hC'.1)
    | call sym cc avs =>
      cases sym with | zero => simp [stepEOp] at hOp | succ s' => cases s' with | succ _ => simp [stepEOp] at hOp | zero =>
      cases cc with | zero => simp [stepEOp] at hOp | succ c' => cases c' with | succ _ => simp [stepEOp] at hOp | zero =>
      rcases avs with _ | ⟨dv, _ | ⟨sv, _ | ⟨lv, _ | _⟩⟩⟩ <;> try (simp [stepEOp] at hOp; done)
      simp only [stepEOp] at hOp; split at hOp <;> try cases hOp
      · rename_i d s n hd hs hl; split_ifs at hOp with hCond; cases hOp
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hCond
        simp only [ProofLib.Core.V5.evalPromotedOps, ProofLib.V4.envGetList, List.map_cons, List.map_nil,
          hGet dv _ hd (by simp), hGet sv _ hs (by simp), hGet lv _ hl (by simp), ev, EVal.eval]
        rw [show n = BitVec.ofNat 64 n.toNat by simp]
        exact hCpy d s n.toNat (.ptr d) rfl hCond.1.1.1 hCond.1.1.2 hCond.1.2 hCond.2 rfl
          (fun hz1 => by simpa [Bool.and_eq_true, Bool.or_eq_true] using hz1)
      · rename_i d s n hd hs hl; split_ifs at hOp with hCond; cases hOp
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hCond
        simp only [ProofLib.Core.V5.evalPromotedOps, ProofLib.V4.envGetList, List.map_cons, List.map_nil,
          hGet dv _ hd (by simp), hGet sv _ hs (by simp), hGet lv _ hl (by simp), ev, EVal.eval]
        rw [show n = BitVec.ofNat 64 n.toNat by simp]
        exact hCpy (d + 512 * col.toNat) s n.toNat (.ptrCol d) rfl (by omega) (by omega) hCond.1.2
          (by rcases hCond.2 with h1 | h2 <;> [left; right] <;> omega) rfl
          (fun hz1 => by simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hz1; exact ⟨hz1.1, by omega⟩)
    | _ => simp [stepEOp] at hOp

private def runEChain (fn : V4Fn) : List Bool → BlockId → List EVal → Bool → Option (BlockId × List EVal)
  | [], bid, sargs, _ => some (bid, sargs)
  | isCond :: rest, bid, sargs, z =>
    match fn.blocks[bid]? with
    | none => none
    | some blk =>
      match stepEOps blk.ops sargs.reverse z, isCond, blk.term with
      | some (se, z'), false, .br nb aIdxs => runEChain fn rest nb (aIdxs.map (eEnvGet se)) z'
      | some (se, z'), true, .condBr cv _ _ nb aIdxs =>
        if eEnvGet se cv == .boolV false then runEChain fn rest nb (aIdxs.map (eEnvGet se)) z' else none
      | _, _, _ => none

private def b139ArgsE : List EVal :=
  [.colPlus1, .c64 0x220#64, .ptr 27888, .ptr 30032, .ptr 29072, .colVal, .ptr 17424, .ptr 8464, .rcBase]

private def b3ArgsE : List EVal :=
  [.colPlus1, .c64 0x220#64, .ptr 27888, .ptr 30032, .ptr 29072, .ptr 17424, .ptr 8464, .rcBase]

private theorem checkEpilogue_ok :
    runEChain mlkemV5GenKp_l1 [false, false, false, true, true, true, false] 139 b139ArgsE false = some (3, b3ArgsE) := by
  decide +kernel

private theorem jump_of_runEChain
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {F : SepProp} {col : BitVec 64} {rho : List (BitVec 8)}
    (hFold : ∀ b vs, wpBlockStep arm64V4Arch .erased (genKpDivEnvCtx pl) cfg mlkemV5GenKp_l1 ab
      post tailPost (fun o _ => onExit o) jump b vs ⊢ jump b vs)
    (hab : (ab 0).toNat + 29968 ≤ 2 ^ 64) (hCol : col.toNat < 3) :
    ∀ (steps : List Bool) {bid endBid : BlockId} {sargs endArgs : List EVal} {cargs : List Val}
      {z : Bool} {stack : List (BitVec 8)},
      runEChain mlkemV5GenKp_l1 steps bid sargs z = some (endBid, endArgs) →
      EEnvMatches (EVal.eval (ab 0) (genKpDivSymAddr pl 3) col) sargs.reverse cargs.reverse →
      Phase1AStack (ab 0) rho stack →
      (z = true → (stack.drop 17424).take 8 = Val.encodeLE .w64 (.int .w64 0#64)) →
      (∀ cEnd stack', EEnvMatches (EVal.eval (ab 0) (genKpDivSymAddr pl 3) col) endArgs.reverse cEnd.reverse →
        Phase1AStack (ab 0) rho stack' → (ptsTo (ab 0) .full stack' ∗ F) ⊢ jump endBid cEnd) →
      (ptsTo (ab 0) .full stack ∗ F) ⊢ jump bid cargs
  | [], _, _, _, _, _, _, _, hRun, hEnv, hP1, _, hCont => by
    simp only [runEChain, Option.some.injEq, Prod.mk.injEq] at hRun; rcases hRun with ⟨rfl, rfl⟩; exact hCont _ _ hEnv hP1
  | isCond :: rest, bid, endBid, sargs, endArgs, cargs, z, stack, hRun, hEnv, hP1, hZ, hCont => by
    simp only [runEChain] at hRun
    cases hBlk : mlkemV5GenKp_l1.blocks[bid]? with | none => simp [hBlk] at hRun | some blk =>
    simp only [hBlk] at hRun
    cases hOps : stepEOps blk.ops sargs.reverse z with | none => simp [hOps] at hRun | some res =>
    rcases res with ⟨se, z'⟩; simp only [hOps] at hRun
    refine Entails.trans ?_ (hFold bid cargs)
    refine wpBlockStep_of_arm64WpFuncM ?_
    have hPBlk : (promoteFn mlkemV5GenKp_l1 (keptAllocaPlan 29968)).blocks[bid]? =
        some { params := blk.params, ops := blk.ops.map .orig, term := blk.term } := by
      rw [← MlKemV5BufSim.promoteFn_keptAllocaPlan_blocks]
      simp [ProofLib.Core.V5.promoteFn, hBlk, ProofLib.Core.V5.promoteBlock, ProofLib.Core.V5.Mem2RegPlan.empty, ProofLib.Core.V5.promoteOps_empty]
    simp only [ProofLib.Core.V5.evalPromotedBlockStep, hPBlk]
    refine arm64WpFuncM_of_stepEOps hab hCol hOps hEnv hP1 hZ fun st1 ce1 hP1' hZ' hEnv1 => ?_
    cases isCond with
    | false =>
      cases hTm : blk.term <;> simp [hTm] at hRun
      simp only [ProofLib.Core.V5.evalPromotedTerm, ProofLib.Arm64.V5.arm64WpFuncM_ret]
      exact jump_of_runEChain hFold hab hCol rest hRun (eEnvMatches_proj hEnv1 _) hP1' hZ' hCont
    | true =>
      cases hTm : blk.term <;> simp [hTm] at hRun
      rename_i cv _ _ nb aIdxs; rcases hRun with ⟨hCvEq, hRun⟩
      have hCond : ProofLib.V4.envGet ce1 cv = .bool false := by simpa [hCvEq, EVal.eval] using hEnv1.2 cv (by rw [hCvEq]; simp)
      simp only [ProofLib.Core.V5.evalPromotedTerm, hCond, ProofLib.V4.Val.asBool, Bool.false_eq_true, ↓reduceIte, ProofLib.Arm64.V5.arm64WpFuncM_ret]
      exact jump_of_runEChain hFold hab hCol rest hRun (eEnvMatches_proj hEnv1 aIdxs) hP1' hZ' hCont

private theorem step_b139_to_b3
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {F : SepProp}
    (hFold : ∀ b vs, wpBlockStep arm64V4Arch .erased (genKpDivEnvCtx pl) cfg mlkemV5GenKp_l1 ab
      post tailPost (fun o _ => onExit o) jump b vs ⊢ jump b vs)
    (hab : (ab 0).toNat + 29968 ≤ 2 ^ 64)
    {col : BitVec 64} {rho stack : List (BitVec 8)}
    (hCol : col.toNat < 2) (hP1 : Phase1AStack (ab 0) rho stack)
    (hCont : ∀ stack', Phase1AStack (ab 0) rho stack' →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢ jump 3 (b3Args (ab 0) (genKpDivSymAddr pl 3) (col + 1#64))) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢ jump 139 (b139ArgsVal (ab 0) (genKpDivSymAddr pl 3) col) := by
  let ev := EVal.eval (ab 0) (genKpDivSymAddr pl 3) col
  have hM0 : EEnvMatches ev b139ArgsE.reverse (b139ArgsE.map ev).reverse := by
    rw [← List.map_reverse]; refine ⟨by simp, fun v hNe => ?_⟩
    simp only [ProofLib.V4.envGet, eEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map] at hNe ⊢
    cases h : b139ArgsE.reverse[v]? <;> simp [h] at hNe ⊢
  refine jump_of_runEChain hFold hab (by omega) _ checkEpilogue_ok hM0 hP1 (fun h => by cases h) fun cEnd st' hEndM hP1' => ?_
  have hEndEq : cEnd = b3ArgsE.map ev := by
    apply List.reverse_injective; apply List.ext_getElem (by simp [hEndM.1])
    intro v hv1 _
    have hv : v < b3ArgsE.reverse.length := by simpa [hEndM.1] using hv1
    have hVNe : eEnvGet b3ArgsE.reverse v ≠ .any := by
      simpa [eEnvGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv] using
        List.all_eq_true.mp (by decide : b3ArgsE.reverse.all (· != .any) = true) _ (List.getElem_mem hv)
    simpa [ProofLib.V4.envGet, eEnvGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv1,
      List.getElem?_eq_getElem hv, List.getElem_reverse] using hEndM.2 v hVNe
  rw [hEndEq]; exact hCont st' hP1'

/-! ### 4f. Main Divergence Loop Assembly (`genKpDiv_wp_body`) -/

private theorem min_256_add_min_256 (a b : Nat) :
    min 256 (min 256 a + b) = min 256 (a + b) := by omega

private def genKpDivV4Spec (pl : LinkPlacement) (dqSeed : Dfrac)
    (seedPtr outPtr : BitVec 64) (seed : List.Vector (BitVec 8) 64) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 seedPtr, .int .w64 outPtr] ∧ seedPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
    ptsTo seedPtr dqSeed seed.toList ∗
    genKpDivSampleRo pl
  post := fun _ _ => ⌜False⌝

private theorem genKpDiv_wp_body
    {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {dqSeed : Dfrac} {seedPtr outPtr : BitVec 64}
    {seed : List.Vector (BitVec 8) 64}
    (hab : (ab 0).toNat + 29968 ≤ 2 ^ 64)
    (habAlign : (ab 0).toNat % 16 = 0)
    (_hSeedBnd : seedPtr.toNat + 64 ≤ 2 ^ 64)
    (hdiv : ¬ Mlkem768FromSeedTerminates seed) :
    (ptsToUninit (ab 0) 29968 ∗ ptsTo seedPtr dqSeed seed.toList ∗ genKpDivSampleRo pl) ⊢
      wpBlockPartial arm64V4Arch .erased (genKpDivEnvCtx pl) {} mlkemV5GenKp_l1 ab
        (fun _ => |==> (allocaRes mlkemV5GenKp_l1.allocas ab ∗ ⌜False⌝))
        (fun _ => |==> (allocaRes mlkemV5GenKp_l1.allocas ab ∗ ⌜False⌝))
        (fun _ _ => False) 0 [.int .w64 seedPtr, .int .w64 outPtr] := by
  let post : List Val → SepProp := fun _ => |==> (allocaRes mlkemV5GenKp_l1.allocas ab ∗ ⌜False⌝)
  let wp := wpBlockPartial arm64V4Arch .erased (genKpDivEnvCtx pl) {} mlkemV5GenKp_l1 ab post post (fun _ _ => False)
  have hFold : ∀ b vs, wpBlockStep arm64V4Arch .erased (genKpDivEnvCtx pl) {} mlkemV5GenKp_l1 ab
      post post (fun _ _ => False) wp b vs ⊢ wp b vs :=
    fun b vs => wpBlockPartial_fold arm64V4Arch .erased (genKpDivEnvCtx pl) {} mlkemV5GenKp_l1 ab post post (fun _ _ => False) b vs
  let rho := (sha3_512List (seed.toList.take 32 ++ [3#8])).take 32
  let sd : Nat → Nat → List (BitVec 8) := fun col r => rho ++ [BitVec.ofNat 8 col, BitVec.ofNat 8 r]
  let stAt : Nat → Nat → Nat → CryptoGames.SHA3.KeccakState := fun col k r =>
    CryptoGames.SHA3.keccakPermuteN (k + 2) (CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (sd col r))
  let candsAt : Nat → Nat → Nat → Nat := fun col k r =>
    (parseRej12Candidates (shake128FirstBlocks (sd col r) (k + 3))).length
  have hToNatCol : ∀ col < 3, (BitVec.ofNat 64 col).truncate 8 = BitVec.ofNat 8 col := fun col hcol => by
    interval_cases col <;> rfl
  have hStSucc : ∀ col k r, CryptoGames.SHA3.keccakF1600 (stAt col k r) = stAt col (k + 1) r := fun col k r => by
    simp only [stAt]
    rw [show k + 1 + 2 = (k + 2) + 1 by omega]
    exact (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.keccakPermuteN_succ_right (k + 2) _).symm
  have hCandsSucc : ∀ col k r,
      candsAt col (k + 1) r = candsAt col k r + (parseRej12Candidates (CryptoGames.SHA3.keccakExtractRate 21 (stAt col (k + 1) r))).length := by
    intro col k r
    simp only [candsAt, show k + 1 + 3 = (k + 3) + 1 by omega]
    rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_shake128FirstBlocks_succ,
      List.length_append]
    rfl
  have hToNat256 : ∀ n, (BitVec.ofNat 64 (min 256 n)).toNat = min 256 n := fun n => by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  let ColTerm : Nat → Prop := fun col => ∀ r < 3, Shake128SeedTerminates (sd col r)
  have hInitCol : ∀ (col : Nat) (_ : col < 3) (st : List (BitVec 8)) (F : SepProp), Phase1AStack (ab 0) rho st →
      (∀ (st' : List (BitVec 8)) (c0 c1 c2 : BitVec 64), Phase1AStack (ab 0) rho st' → SqueezeLiveSlots (stAt col 0 0) (stAt col 0 1) (stAt col 0 2) st' →
        CounterSlots (BitVec.ofNat 64 (min 256 c0.toNat)) (BitVec.ofNat 64 (min 256 c1.toNat)) (BitVec.ofNat 64 (min 256 c2.toNat)) st' →
        min 256 c0.toNat = min 256 (candsAt col 0 0) → min 256 c1.toNat = min 256 (candsAt col 0 1) → min 256 c2.toNat = min 256 (candsAt col 0 2) →
        (c0.toNat < 256 ∨ c1.toNat < 256 ∨ c2.toNat < 256) →
        (ptsTo (ab 0) .full st' ∗ ptsTo (genKpDivSymAddr pl 3) .discarded keccakRcAtom.bytes ∗ F) ⊢
          wp 84 (b84ArgsVal (ab 0) (genKpDivSymAddr pl 3) (BitVec.ofNat 64 col) (stAt col 0 0) (stAt col 0 1) (stAt col 0 2))) →
      (∀ (st' : List (BitVec 8)) (c0 c1 c2 : BitVec 64), Phase1AStack (ab 0) rho st' →
        min 256 c0.toNat = min 256 (candsAt col 0 0) → min 256 c1.toNat = min 256 (candsAt col 0 1) → min 256 c2.toNat = min 256 (candsAt col 0 2) →
        (256 ≤ c0.toNat ∧ 256 ≤ c1.toNat ∧ 256 ≤ c2.toNat) →
        (ptsTo (ab 0) .full st' ∗ ptsTo (genKpDivSymAddr pl 3) .discarded keccakRcAtom.bytes ∗ F) ⊢
          wp 139 (b139ArgsVal (ab 0) (genKpDivSymAddr pl 3) (BitVec.ofNat 64 col))) →
      (ptsTo (ab 0) .full st ∗ ptsTo (genKpDivSymAddr pl 3) .discarded keccakRcAtom.bytes ∗ F) ⊢
        wp 4 (b4Args (ab 0) (genKpDivSymAddr pl 3) (BitVec.ofNat 64 col)) := by
    intro col hCol st F hP1 h84 h139
    refine step_b4_to_b41 hFold hab hP1 fun st1 hP1' hCnt1 hLive1 h2112 hShake => ?_
    refine step_b41_to_b79 hFold hP1' hCnt1 hLive1 h2112 hShake fun st2 c0 c1 c2 hP2 hLive2 h2112' hCnt2 _ _ _ hm0 hm1 hm2 => ?_
    simp only [hToNatCol col hCol] at hLive2 h2112' hm0 hm1 hm2 ⊢
    exact step_b79_dispatch hFold hP2 hLive2 h2112' hCnt2
      (fun hLt st3 hP3 hLive3 hCnt3 => h84 st3 c0 c1 c2 hP3 hLive3 hCnt3 hm0 hm1 hm2 hLt)
      (fun hGe st3 hP3 => h139 st3 c0 c1 c2 hP3 hm0 hm1 hm2 hGe)
  -- Helper 1: a non-terminating column diverges inside the `B98 → B136 → B84 → B98` loop.
  have hDivCol : ∀ (col : Nat) (_ : col < 3) (_ : ¬ ColTerm col) (stack : List (BitVec 8)) (F : SepProp),
      Phase1AStack (ab 0) rho stack →
      (ptsTo (ab 0) .full stack ∗ ptsTo (genKpDivSymAddr pl 3) .discarded keccakRcAtom.bytes ∗ F) ⊢
        wp 4 (b4Args (ab 0) (genKpDivSymAddr pl 3) (BitVec.ofNat 64 col)) := by
    intro col hCol hNotTerm stack F hP1
    have hBadEx : ∃ rBad < 3, ∀ k : Nat, candsAt col k rBad < 256 := by
      have h1 : ∃ r < 3, ¬ Shake128SeedTerminates (sd col r) := by
        by_contra hAll; apply hNotTerm; intro r hr; by_contra hN; exact hAll ⟨r, hr, hN⟩
      rcases h1 with ⟨r, hr, hN⟩
      exact ⟨r, hr, fun k => by by_contra hGe; exact hN ⟨k, Nat.le_of_not_lt hGe⟩⟩
    rcases hBadEx with ⟨rBad, hrBad, hBad⟩
    have hAnyLt : ∀ k (c0 c1 c2 : BitVec 64),
        min 256 c0.toNat = min 256 (candsAt col k 0) → min 256 c1.toNat = min 256 (candsAt col k 1) →
        min 256 c2.toNat = min 256 (candsAt col k 2) → c0.toNat < 256 ∨ c1.toNat < 256 ∨ c2.toNat < 256 := by
      intro k c0 c1 c2 h0 h1 h2; have hb := hBad k
      interval_cases rBad <;> [exact Or.inl (by omega); exact Or.inr (Or.inl (by omega)); exact Or.inr (Or.inr (by omega))]
    let Inv98 : List Val → SepProp := fun vs =>
      ∃ₛ (k : Nat) (st : List (BitVec 8)) (c0 c1 c2 : BitVec 64),
        ⌜vs = b98ArgsVal (ab 0) (genKpDivSymAddr pl 3) (BitVec.ofNat 64 col) (stAt col (k + 1) 2) ∧
         Phase1AStack (ab 0) rho st ∧
         SqueezeLiveSlotsAtB98 (stAt col (k + 1) 0) (stAt col (k + 1) 1) (stAt col (k + 1) 2) st ∧
         CounterSlots c0 c1 c2 st ∧
         c0.toNat = min 256 (candsAt col k 0) ∧ c1.toNat = min 256 (candsAt col k 1) ∧ c2.toNat = min 256 (candsAt col k 2) ∧
         (st.drop 27888).take 168 = CryptoGames.SHA3.keccakExtractRate 21 (stAt col (k + 1) 0) ∧
         (st.drop 28056).take 168 = CryptoGames.SHA3.keccakExtractRate 21 (stAt col (k + 1) 1) ∧
         (st.drop 28224).take 168 = CryptoGames.SHA3.keccakExtractRate 21 (stAt col (k + 1) 2)⌝ ∗
        ptsTo (ab 0) .full st ∗ ptsTo (genKpDivSymAddr pl 3) .discarded keccakRcAtom.bytes ∗ F
    have hMkInv : ∀ (k : Nat) (st : List (BitVec 8)) (c0 c1 c2 : BitVec 64), Phase1AStack (ab 0) rho st →
        SqueezeLiveSlotsAtB98 (stAt col (k + 1) 0) (stAt col (k + 1) 1) (stAt col (k + 1) 2) st →
        CounterSlots (BitVec.ofNat 64 (min 256 c0.toNat)) (BitVec.ofNat 64 (min 256 c1.toNat)) (BitVec.ofNat 64 (min 256 c2.toNat)) st →
        min 256 c0.toNat = min 256 (candsAt col k 0) → min 256 c1.toNat = min 256 (candsAt col k 1) → min 256 c2.toNat = min 256 (candsAt col k 2) →
        (st.drop 27888).take 168 = CryptoGames.SHA3.keccakExtractRate 21 (stAt col (k + 1) 0) →
        (st.drop 28056).take 168 = CryptoGames.SHA3.keccakExtractRate 21 (stAt col (k + 1) 1) →
        (st.drop 28224).take 168 = CryptoGames.SHA3.keccakExtractRate 21 (stAt col (k + 1) 2) →
        (ptsTo (ab 0) .full st ∗ ptsTo (genKpDivSymAddr pl 3) .discarded keccakRcAtom.bytes ∗ F) ⊢
          Inv98 (b98ArgsVal (ab 0) (genKpDivSymAddr pl 3) (BitVec.ofNat 64 col) (stAt col (k + 1) 2)) :=
      fun k st c0 c1 c2 hP hL hC h0 h1 h2 hE0 hE1 hE2 => by
        dsimp only [Inv98]
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ k)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ st)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ (BitVec.ofNat 64 (min 256 c0.toNat)))
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ (BitVec.ofNat 64 (min 256 c1.toNat)))
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ (BitVec.ofNat 64 (min 256 c2.toNat)))
        exact pure_sepConj_intro_left ⟨rfl, hP, hL, hC, by rw [hToNat256, h0], by rw [hToNat256, h1], by rw [hToNat256, h2], hE0, hE1, hE2⟩ (Entails.refl _)
    have hLoop98 : ∀ vs, Inv98 vs ⊢ wp 98 vs := by
      refine wpBlockPartial_loop arm64V4Arch .erased (genKpDivEnvCtx pl) {} mlkemV5GenKp_l1 ab
        post post (fun _ _ => False) 98 Inv98 fun jump hInv _ hStepFold vs =>
        AtomSep.sepExists_elim fun k => AtomSep.sepExists_elim fun st => AtomSep.sepExists_elim fun c0 =>
          AtomSep.sepExists_elim fun c1 => AtomSep.sepExists_elim fun c2 =>
            pure_sepConj_elim_left fun ⟨hVs, hP, hLive98, hCnt, hc0, hc1, hc2, hEx0, hEx1, hEx2⟩ => ?_
      subst hVs
      refine step_b98_to_b136 hStepFold hP hCnt ⟨by omega, by omega, by omega⟩ hLive98 hEx0 hEx1 hEx2
        fun st1 c0' c1' c2' hP1' hLive1' hCnt1' _ _ _ hm0 hm1 hm2 => ?_
      have hM0' : min 256 c0'.toNat = min 256 (candsAt col (k + 1) 0) := by rw [hm0, hc0, min_256_add_min_256, ← hCandsSucc]
      have hM1' : min 256 c1'.toNat = min 256 (candsAt col (k + 1) 1) := by rw [hm1, hc1, min_256_add_min_256, ← hCandsSucc]
      have hM2' : min 256 c2'.toNat = min 256 (candsAt col (k + 1) 2) := by rw [hm2, hc2, min_256_add_min_256, ← hCandsSucc]
      refine step_b136_dispatch hStepFold hP1' hLive1' hCnt1'
        (fun _ st2 hP2 hLive2 hCnt2 => step_b84_to_b98 hStepFold hP2 hLive2 hCnt2 fun st3 hP3 hCnt3 hLive3 hE0 hE1 hE2 => ?_)
        (fun hGe _ _ => by have := hAnyLt (k + 1) c0' c1' c2' hM0' hM1' hM2'; omega)
      simp only [hStSucc] at hLive3 hE0 hE1 hE2 ⊢
      exact Entails.trans (hMkInv (k + 1) st3 c0' c1' c2' hP3 hLive3 hCnt3 hM0' hM1' hM2' hE0 hE1 hE2) (hInv _)
    refine hInitCol col hCol stack F hP1
      (fun st3 c0 c1 c2 hP3 hLive3 hCnt3 hm0 hm1 hm2 _ =>
        step_b84_to_b98 hFold hP3 hLive3 hCnt3 fun st4 hP4 hCnt4 hLive4 hE0 hE1 hE2 => ?_)
      (fun _ c0 c1 c2 _ hm0 hm1 hm2 hGe => by have := hAnyLt 0 c0 c1 c2 hm0 hm1 hm2; omega)
    simp only [hStSucc] at hLive4 hE0 hE1 hE2 ⊢
    exact Entails.trans (hMkInv 0 st4 c0 c1 c2 hP4 hLive4 hCnt4 hm0 hm1 hm2 hE0 hE1 hE2) (hLoop98 _)
  -- Helper 2: a terminating column exits the extra-squeeze loop and steps through `B139..B145 → B3`.
  have hTermCol : ∀ (col : Nat) (_ : col < 2) (_ : ColTerm col) (stack : List (BitVec 8)) (F : SepProp),
      Phase1AStack (ab 0) rho stack →
      (∀ stack', Phase1AStack (ab 0) rho stack' →
        (ptsTo (ab 0) .full stack' ∗ ptsTo (genKpDivSymAddr pl 3) .discarded keccakRcAtom.bytes ∗ F) ⊢
          wp 3 (b3Args (ab 0) (genKpDivSymAddr pl 3) (BitVec.ofNat 64 col + 1#64))) →
      (ptsTo (ab 0) .full stack ∗ ptsTo (genKpDivSymAddr pl 3) .discarded keccakRcAtom.bytes ∗ F) ⊢
        wp 4 (b4Args (ab 0) (genKpDivSymAddr pl 3) (BitVec.ofNat 64 col)) := by
    intro col hCol hTerm stack F hP1 hNext
    rcases hTerm 0 (by decide) with ⟨n0, hn0⟩; rcases hTerm 1 (by decide) with ⟨n1, hn1⟩; rcases hTerm 2 (by decide) with ⟨n2, hn2⟩
    let N := max n0 (max n1 n2)
    have hMono := @LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_shake128_mono
    have hAllAtN : 256 ≤ candsAt col N 0 ∧ 256 ≤ candsAt col N 1 ∧ 256 ≤ candsAt col N 2 :=
      ⟨le_trans hn0 (hMono (by omega)), le_trans hn1 (hMono (by omega)), le_trans hn2 (hMono (by omega))⟩
    have hColBv : (BitVec.ofNat 64 col).toNat < 2 := by simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact hCol
    have hExtra : ∀ (k : Nat) (st : List (BitVec 8)) (c0 c1 c2 : BitVec 64),
        Phase1AStack (ab 0) rho st → SqueezeLiveSlots (stAt col k 0) (stAt col k 1) (stAt col k 2) st →
        CounterSlots c0 c1 c2 st → c0.toNat = min 256 (candsAt col k 0) →
        c1.toNat = min 256 (candsAt col k 1) → c2.toNat = min 256 (candsAt col k 2) →
        (∀ (st3 : List (BitVec 8)) (c0' c1' c2' : BitVec 64), Phase1AStack (ab 0) rho st3 →
          SqueezeLiveSlots (stAt col (k + 1) 0) (stAt col (k + 1) 1) (stAt col (k + 1) 2) st3 →
          CounterSlots (BitVec.ofNat 64 (min 256 c0'.toNat)) (BitVec.ofNat 64 (min 256 c1'.toNat)) (BitVec.ofNat 64 (min 256 c2'.toNat)) st3 →
          (c0'.toNat < 256 ∨ c1'.toNat < 256 ∨ c2'.toNat < 256) →
          min 256 c0'.toNat = min 256 (candsAt col (k + 1) 0) → min 256 c1'.toNat = min 256 (candsAt col (k + 1) 1) →
          min 256 c2'.toNat = min 256 (candsAt col (k + 1) 2) →
          (ptsTo (ab 0) .full st3 ∗ ptsTo (genKpDivSymAddr pl 3) .discarded keccakRcAtom.bytes ∗ F) ⊢
            wp 84 (b84ArgsVal (ab 0) (genKpDivSymAddr pl 3) (BitVec.ofNat 64 col) (stAt col (k + 1) 0) (stAt col (k + 1) 1) (stAt col (k + 1) 2))) →
        (ptsTo (ab 0) .full st ∗ ptsTo (genKpDivSymAddr pl 3) .discarded keccakRcAtom.bytes ∗ F) ⊢
          wp 84 (b84ArgsVal (ab 0) (genKpDivSymAddr pl 3) (BitVec.ofNat 64 col) (stAt col k 0) (stAt col k 1) (stAt col k 2)) := by
      intro k st c0 c1 c2 hP hLive hCnt hc0 hc1 hc2 hCont84
      refine step_b84_to_b98 hFold hP hLive hCnt fun st1 hP1' hCnt1 hLive1 hE0 hE1 hE2 => ?_
      simp only [hStSucc] at hLive1 hE0 hE1 hE2 ⊢
      refine Entails.trans ?_ (hFold 98 _)
      refine step_b98_to_b136 hFold hP1' hCnt1 ⟨by omega, by omega, by omega⟩ hLive1 hE0 hE1 hE2
        fun st2 c0' c1' c2' hP2 hLive2 hCnt2 _ _ _ hm0 hm1 hm2 => ?_
      have hM0' : min 256 c0'.toNat = min 256 (candsAt col (k + 1) 0) := by rw [hm0, hc0, min_256_add_min_256, ← hCandsSucc]
      have hM1' : min 256 c1'.toNat = min 256 (candsAt col (k + 1) 1) := by rw [hm1, hc1, min_256_add_min_256, ← hCandsSucc]
      have hM2' : min 256 c2'.toNat = min 256 (candsAt col (k + 1) 2) := by rw [hm2, hc2, min_256_add_min_256, ← hCandsSucc]
      exact step_b136_dispatch hFold hP2 hLive2 hCnt2
        (fun hLt st3 hP3 hL3 hC3 => hCont84 st3 c0' c1' c2' hP3 hL3 hC3 hLt hM0' hM1' hM2')
        (fun _ st3 hP3 => step_b139_to_b3 hFold hab hColBv hP3 hNext)
    have hLoopB84 : ∀ (rem k : Nat) (st : List (BitVec 8)) (c0 c1 c2 : BitVec 64),
        k + rem = N → Phase1AStack (ab 0) rho st → SqueezeLiveSlots (stAt col k 0) (stAt col k 1) (stAt col k 2) st →
        CounterSlots c0 c1 c2 st → c0.toNat = min 256 (candsAt col k 0) →
        c1.toNat = min 256 (candsAt col k 1) → c2.toNat = min 256 (candsAt col k 2) →
        (ptsTo (ab 0) .full st ∗ ptsTo (genKpDivSymAddr pl 3) .discarded keccakRcAtom.bytes ∗ F) ⊢
          wp 84 (b84ArgsVal (ab 0) (genKpDivSymAddr pl 3) (BitVec.ofNat 64 col) (stAt col k 0) (stAt col k 1) (stAt col k 2)) := by
      intro rem; induction rem with
      | zero =>
        exact fun k st c0 c1 c2 hK hP hL hC hc0 hc1 hc2 => hExtra k st c0 c1 c2 hP hL hC hc0 hc1 hc2
          fun _ _ _ _ _ _ _ hLt h0 h1 h2 => by
            have h0_ : 256 ≤ candsAt col (k + 1) 0 := le_trans hAllAtN.1 (hMono (by omega))
            have h1_ : 256 ≤ candsAt col (k + 1) 1 := le_trans hAllAtN.2.1 (hMono (by omega))
            have h2_ : 256 ≤ candsAt col (k + 1) 2 := le_trans hAllAtN.2.2 (hMono (by omega))
            omega
      | succ rem' ih =>
        exact fun k st c0 c1 c2 hK hP hL hC hc0 hc1 hc2 => hExtra k st c0 c1 c2 hP hL hC hc0 hc1 hc2
          fun st3 _ _ _ hP3 hL3 hC3 _ h0 h1 h2 =>
            ih (k + 1) st3 _ _ _ (by omega) hP3 hL3 hC3 (by rw [hToNat256, h0]) (by rw [hToNat256, h1]) (by rw [hToNat256, h2])
    exact hInitCol col (by omega) stack F hP1
      (fun st3 c0 c1 c2 hP3 hLive3 hCnt3 hm0 hm1 hm2 _ =>
        hLoopB84 N 0 st3 _ _ _ (Nat.zero_add N) hP3 hLive3 hCnt3 (by rw [hToNat256, hm0]) (by rw [hToNat256, hm1]) (by rw [hToNat256, hm2]))
      (fun st3 _ _ _ hP3 _ _ _ _ => step_b139_to_b3 hFold hab hColBv hP3 hNext)
  -- Main assembly: step `B0 → B4` (at `col = 0`), then walk `col = 0, 1, 2` to the first diverging column.
  refine step_b0_to_b4 hFold hab habAlign fun stack hP1 => ?_
  have hRoPull : (ptsTo (ab 0) .full stack ∗ ptsTo seedPtr dqSeed seed.toList ∗ genKpDivSampleRo pl) ⊢
      (ptsTo (ab 0) .full stack ∗ ptsTo (genKpDivSymAddr pl 3) .discarded keccakRcAtom.bytes ∗
        (ptsTo seedPtr dqSeed seed.toList ∗
          ptsTo (genKpDivSymAddr pl 4) .discarded cst16_offbe0Atom.bytes ∗
          ptsTo (genKpDivSymAddr pl 5) .discarded cst16_offc00Atom.bytes ∗
          ptsTo (genKpDivSymAddr pl 6) .discarded cst16_offc10Atom.bytes ∗
          ptsTo (genKpDivSymAddr pl 7) .discarded cst16_offbf0Atom.bytes)) := by
    dsimp only [genKpDivSampleRo]; sep_perm
  refine Entails.trans hRoPull ?_
  by_cases hC0 : ColTerm 0
  · refine hTermCol 0 (by decide) hC0 stack _ hP1 fun st1 hP1_1 => ?_
    refine step_b3 hFold hP1_1 (by decide) ?_
    by_cases hC1 : ColTerm 1
    · refine hTermCol 1 (by decide) hC1 st1 _ hP1_1 fun st2 hP1_2 => ?_
      refine step_b3 hFold hP1_2 (by decide) ?_
      have hNotC2 : ¬ ColTerm 2 := by
        intro hC2; apply hdiv
        intro i j hi hj
        have hTk : rho.take 32 = rho := List.take_of_length_le (by rw [hP1.rhoLen])
        rw [hTk]
        interval_cases i
        · exact hC0 j hj
        · exact hC1 j hj
        · exact hC2 j hj
      exact hDivCol 2 (by decide) hNotC2 st2 _ hP1_2
    · exact hDivCol 1 (by decide) hC1 st1 _ hP1_1
  · exact hDivCol 0 (by decide) hC0 stack _ hP1

private theorem genKpDiv_abiCallOk
    {pl : LinkPlacement} (hpl : FromSeedPlacement pl)
    (dqSeed : Dfrac) (seedPtr outPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64)
    (hdiv : ¬ Mlkem768FromSeedTerminates seed) :
    AbiCallOk (fun _ => False) (pl.atomAddr generateKeypairAtom.id)
      (stopAllowed (partialStop (fun _ => False)) ∗ FromSeedLoadedCtx pl)
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec mlkemV5GenKp_cc 31264
        (genKpDivV4Spec pl dqSeed seedPtr outPtr seed)) .sysv := by
  refine abiCallOk_of_abiLowerSoundPartialNoTpidrWith (genKpDiv_lowerSound hpl) ?_
  intro args ab hAbLayout
  have habAlign : (ab 0).toNat % 16 = 0 := frameChunksAbLayout_genKp_align hAbLayout
  refine Entails.trans (sepConj_elim_right _ _) ?_
  dsimp only [genKpDivV4Spec]
  rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hArgs, hSeedBnd⟩ => ?_
  subst hArgs
  have hAlloc : allocaRes mlkemV5GenKp_l1.allocas ab ⊢
      (⌜(ab 0).toNat + 29968 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 29968) := by
    have hAllocEq : mlkemV5GenKp_l1.allocas = [{ size := 29968, align := 16 }] := rfl
    rw [hAllocEq, ProofLib.Arm64.V4.allocaRes_singleton, sepConj_emp]
    exact Entails.refl _
  refine Entails.trans (sepConj_mono_right (ptsTo seedPtr dqSeed seed.toList ∗ genKpDivSampleRo pl) hAlloc) ?_
  rw [sepConj_comm, AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun hab => ?_
  have hEntry : mlkemV5GenKp_l1.entry = 0 := rfl
  unfold wpFnPartial
  rw [hEntry]
  exact genKpDiv_wp_body hab habAlign hSeedBnd hdiv

private theorem step_from_seed_wrapper_diverge
    {pl : LinkPlacement} (hpl : FromSeedPlacement pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqSeed : Dfrac}
    {seed : List.Vector (BitVec 8) 64}
    (hsp : rb.sp.toNat % 16 = 0)
    (hstack : 33712 ≤ stackNeed)
    (hdiv : ¬ Mlkem768FromSeedTerminates seed) :
    (stopAllowed (partialStop (fun _ => False)) ∗
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqSeed seed.toList)) ⊢
      ExecAt (fun _ => False) (pl.symAddr mlkemFromSeedSym) := by
  rw [hpl.sym_from_seed]
  let ctx : SepProp := stopAllowed (partialStop (fun _ => False)) ∗ FromSeedLoadedCtx pl
  have hctxFrom : ctx ⊢ CodeAtomLoaded fromSeedAtom pl := Entails.trans (sepConj_elim_right _ _) (ctx_fromSeed pl)
  have hctxMemset : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.memsetAtom pl := Entails.trans (sepConj_elim_right _ _) (ctx_memset pl)
  have hctxRo : ctx ⊢ genKpDivSampleRo pl := Entails.trans (sepConj_elim_right _ _) (fromSeedLoadedCtx_sampleRo pl)
  have hReach : Reaches (fun _ => False) (pl.atomAddr fromSeedAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqSeed seed.toList)
      (fun _ => ⌜False⌝) := by
    have hne : seed.toList ≠ [] := fun h => by have hlen : seed.toList.length = 64 := seed.2; rw [h] at hlen; exact absurd hlen (by decide)
    refine AtomSep.Reaches.conseq (P' := ptsTo rb.x0 dqSeed seed.toList ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed))
      (by sep_perm) (fun _ => Entails.refl _) (AtomSep.Reaches_ptsTo_va_bound hne fun hVa => ?_)
    have hSeedBnd : rb.x0.toNat + 64 ≤ 2 ^ 64 := by
      have hlen : seed.toList.length = 64 := seed.2; have hlim : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
      omega
    have hAlloc : StackBelow rb.sp stackNeed ⊢
        (⌜2448 ≤ rb.sp.toNat⌝ ∗ StackBelow (rb.sp - 0x990#64) (stackNeed - 2448) ∗ ptsToUninit (rb.sp - 0x990#64) 2448) := by
      simpa using AtomSep.stackBelow_alloc (sp := rb.sp) (cap := stackNeed) (frame := 2448) (by omega)
    refine AtomSep.Reaches.conseq
      (P' := ⌜2448 ≤ rb.sp.toNat⌝ ∗ (ctx ∗ CodeAtomLoaded fromSeedAtom pl ∗ regsOwn rb ∗
        StackBelow (rb.sp - 0x990#64) (stackNeed - 2448) ∗ ptsToUninit (rb.sp - 0x990#64) 2448 ∗ ptsTo rb.x0 dqSeed seed.toList))
      (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (dup_ctx_roData hctxFrom) (sepConj_mono (Entails.refl _) hAlloc))) (by sep_perm))
      (fun _ => Entails.refl _) (AtomSep.Reaches.pure_left fun hSpGe => ?_)
    have hSp2Bnd : (rb.sp - 0x990#64).toNat + 2448 ≤ 2 ^ 64 := by bv_omega
    have hSp2Align : (rb.sp - 0x990#64).toNat % 16 = 0 := by bv_omega
    have hFrameSplit : ptsToUninit (rb.sp - 0x990#64) 2448 ⊢
        ptsToUninit (rb.sp - 0x990#64) 8 ∗ ptsToUninit ((rb.sp - 0x990#64) + 8#64) 2392 ∗
        ptsToUninit (rb.sp - 0x30#64) 16 ∗ ptsToUninit ((rb.sp - 0x30#64) + 0x10#64) 8 ∗
        ptsToUninit ((rb.sp - 0x30#64) + 0x18#64) 8 ∗ ptsToUninit ((rb.sp - 0x30#64) + 0x20#64) 16 := by
      have hU := fun (a : BitVec 64) (m n : Nat) (hb : a.toNat + (m + n) ≤ 2 ^ 64) =>
        show ptsToUninit a (m + n) ⊢ ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n by rw [AtomSep.ptsToUninit_split a m n (by omega)]; exact Entails.refl _
      have hs1 := hU (rb.sp - 0x990#64) 2400 48 (by omega); rw [show (rb.sp - 0x990#64) + 2400#64 = rb.sp - 0x30#64 by bv_omega] at hs1
      have hs2 := hU (rb.sp - 0x990#64) 8 2392 (by omega)
      have hs3 := hU (rb.sp - 0x30#64) 16 32 (by bv_omega)
      have hs4 := hU ((rb.sp - 0x30#64) + 0x10#64) 8 24 (by bv_omega); rw [show ((rb.sp - 0x30#64) + 0x10#64) + 8#64 = (rb.sp - 0x30#64) + 0x18#64 by bv_omega] at hs4
      have hs5 := hU ((rb.sp - 0x30#64) + 0x18#64) 8 16 (by bv_omega); rw [show ((rb.sp - 0x30#64) + 0x18#64) + 8#64 = (rb.sp - 0x30#64) + 0x20#64 by bv_omega] at hs5
      exact Entails.trans hs1 (Entails.trans (sepConj_mono hs2 hs3)
        (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hs4))
          (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hs5))) (by sep_perm))))
    refine AtomSep.Reaches.conseq
      (P' := CodeAtomLoaded fromSeedAtom pl ∗ regsOwn rb ∗ ptsToUninit (rb.sp - 0x990#64) 8 ∗
        ptsToUninit (rb.sp - 0x30#64) 16 ∗ ptsToUninit ((rb.sp - 0x30#64) + 0x10#64) 8 ∗ ptsToUninit ((rb.sp - 0x30#64) + 0x20#64) 16 ∗
        (ctx ∗ StackBelow (rb.sp - 0x990#64) (stackNeed - 2448) ∗ ptsToUninit ((rb.sp - 0x990#64) + 8#64) 2392 ∗
          ptsToUninit ((rb.sp - 0x30#64) + 0x18#64) 8 ∗ ptsTo rb.x0 dqSeed seed.toList))
      (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
        (sepConj_mono (Entails.refl _) (sepConj_mono hFrameSplit (Entails.refl _)))))) (by sep_perm))
      (fun _ => Entails.refl _) ?_
    sym_steps 11
    let savedFrame : SepProp :=
      ptsTo (rb.sp - 48#64 + 32#64) .full (AsmCore.leBytes64 rb.x20 ++ AsmCore.leBytes64 rb.x19) ∗
      ptsTo (rb.sp - 48#64 + 16#64) .full (AsmCore.leBytes64 rb.x28) ∗
      ptsTo (rb.sp - 48#64) .full (AsmCore.leBytes64 rb.x29 ++ AsmCore.leBytes64 rb.x30) ∗
      ptsToUninit (rb.sp - 48#64 + 24#64) 8
    let rbM : MachineRegs := { rb with x0 := rb.sp - 2448#64, x1 := 0#64, x2 := 2400#64, x19 := rb.x0, x20 := rb.x8, x29 := rb.sp - 48#64, sp := rb.sp - 2448#64 }
    refine AtomSep.Reaches.bupd_in_pre_left
      (A := ptsTo (rb.sp - 2448#64) .full (AsmCore.leBytes64 0#64))
      (B := ptsToUninit (rb.sp - 2448#64) 8)
      (by sep_perm) (by simpa using ptsTo_uninit_of_full (rb.sp - 2448#64) (AsmCore.leBytes64 0#64)) ?_
    have hMergePre : (ptsToUninit (rb.sp - 2448#64) 8 ∗ ptsToUninit (rb.sp - 2448#64 + 8#64) 2392) ⊢
        VerifiedLibraries.MuslRust.memsetUninitSpec.pre rbM := by
      dsimp only [VerifiedLibraries.MuslRust.memsetUninitSpec, rbM]
      rw [← AtomSep.ptsToUninit_split (rb.sp - 2448#64) 8 2392 (by omega)]
      exact pure_sepConj_intro_left (by bv_omega) (Entails.refl _)
    refine AtomSep.Reaches.conseq
      (P' := ctx ∗ regsOwn rbM ∗ StackBelow (rb.sp - 2448#64) (stackNeed - 2448) ∗
        VerifiedLibraries.MuslRust.memsetUninitSpec.pre rbM ∗
        (CodeAtomLoaded fromSeedAtom pl ∗ ptsTo rb.x0 dqSeed seed.toList ∗ savedFrame))
      (by
        rw [show rb.sp - 48#64 - 2400#64 = rb.sp - 2448#64 by bv_omega,
          show BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) = 0#64 by decide,
          show BitVec.zeroExtend 64 (BitVec.truncate 32 2400#64) = 2400#64 by decide]
        exact Entails.trans (by dsimp only [savedFrame, rbM]; sep_perm)
          (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono hMergePre (Entails.refl _))))))
      (fun _ => Entails.refl _) ?_
    have hMemsetOk : AbiCallOk (fun _ => False) (pl.symAddr "memset") ctx VerifiedLibraries.MuslRust.memsetUninitSpec :=
      fun rb0 cap0 hsp0 hcap0 => AtomSep.Reaches.conseq (sepConj_mono hctxMemset (Entails.refl _))
        (fun _ => Entails.refl _) (VerifiedLibraries.MuslRust.memset_uninit_sym_ok hpl.sym_memset rb0 cap0 hsp0 hcap0)
    have hMemsetCall : AbiCallOk (fun _ => False) (pl.callTargetAddend fromSeedAtom.id 44 (.sym "memset" false) 0) ctx
        VerifiedLibraries.MuslRust.memsetUninitSpec := by
      simpa [AtomSep.ObjLink.LinkPlacement.callTargetAddend, hpl.ven_wrap_002c,
        AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using hMemsetOk
    refine step_atom_call26_addend (atom := fromSeedAtom) (pl := pl) (off := 44)
      (r := { offset := 44, kind := .call26, target := .sym "memset" false, addend := 0 })
      (spec := VerifiedLibraries.MuslRust.memsetUninitSpec)
      hctxFrom (by decide) rfl rfl (by decide) (by decide) hSp2Align (by simp [VerifiedLibraries.MuslRust.memsetUninitSpec]) hMemsetCall
      fun rm hCsM => ?_
    dsimp only [VerifiedLibraries.MuslRust.memsetUninitSpec]
    have hRmSp : rm.sp = rb.sp - 2448#64 := hCsM.toSysv.sp_eq
    have hRmX19 : rm.x19 = rb.x0 := hCsM.toSysv.x19_eq
    refine AtomSep.Reaches.conseq
      (P' := ⌜rm.x0 = rb.sp - 2448#64⌝ ∗ (CodeAtomLoaded fromSeedAtom pl ∗ regsOwn rm ∗
        (ctx ∗ StackBelow (rb.sp - 2448#64) (stackNeed - 2448) ∗
          ptsTo (rb.sp - 2448#64) .full (List.replicate 2400 (BitVec.truncate 8 0#64)) ∗
          ptsTo rb.x0 dqSeed seed.toList ∗ savedFrame)))
      (by sep_perm) (fun _ => Entails.refl _) (AtomSep.Reaches.pure_left fun _ => ?_)
    rw [show pl.atomAddr fromSeedAtom.id + 44#64 + 4#64 = pl.atomAddr fromSeedAtom.id + 48#64 by bv_omega]
    sym_steps 2
    let genSpec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec mlkemV5GenKp_cc 31264
      (genKpDivV4Spec pl dqSeed rb.x0 (rb.sp - 2448#64) seed)
    have hGenKpCall : AbiCallOk (fun _ => False) (pl.callTargetAddend fromSeedAtom.id 56 (.atom generateKeypairAtom.id 0) 0) ctx genSpec .sysv := by
      simpa [AtomSep.ObjLink.LinkPlacement.callTargetAddend, hpl.ven_wrap_0038,
        AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using
        genKpDiv_abiCallOk hpl dqSeed rb.x0 (rb.sp - 2448#64) seed hdiv
    let rbG : MachineRegs := { rm with x0 := rm.x19, x1 := rm.sp }
    have hGenKpPre : (ptsTo rb.x0 dqSeed seed.toList ∗ genKpDivSampleRo pl) ⊢ genSpec.pre rbG := by
      dsimp only [genSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, genKpDivV4Spec, rbG]
      exact pure_sepConj_intro_left ⟨by simp [readCallConvArgs, mlkemV5GenKp_cc, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs,
        AtomSep.MachineRegs.readGpr, hRmX19, hRmSp], hSeedBnd⟩ (Entails.refl _)
    refine AtomSep.Reaches.conseq
      (P' := ctx ∗ regsOwn rbG ∗ StackBelow rbG.sp (stackNeed - 2448) ∗ genSpec.pre rbG ∗
        (CodeAtomLoaded fromSeedAtom pl ∗ ptsTo (rb.sp - 2448#64) .full (List.replicate 2400 (BitVec.truncate 8 0#64)) ∗ savedFrame))
      (by
        change (CodeAtomLoaded fromSeedAtom pl ∗ regsOwn rbG ∗ ctx ∗ StackBelow (rb.sp - 2448#64) (stackNeed - 2448) ∗
          ptsTo (rb.sp - 2448#64) .full (List.replicate 2400 (BitVec.truncate 8 0#64)) ∗ ptsTo rb.x0 dqSeed seed.toList ∗ savedFrame) ⊢ _
        rw [show rbG.sp = rb.sp - 2448#64 from hRmSp]
        exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (dup_ctx_roData hctxRo) (Entails.refl _))))
          (Entails.trans (by sep_perm) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono hGenKpPre (Entails.refl _)))))))
      (fun _ => Entails.refl _) ?_
    refine step_atom_call26_addend (atom := fromSeedAtom) (pl := pl) (off := 56)
      (r := { offset := 56, kind := .call26, target := .atom generateKeypairAtom.id 0, addend := 0 }) (spec := genSpec)
      hctxFrom (by decide) rfl rfl (by decide) (by decide) (by simpa [rbG, hRmSp] using hSp2Align)
      (by change 31264 ≤ stackNeed - 2448; omega) hGenKpCall fun _ _ => ?_
    dsimp only [genSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, genKpDivV4Spec]
    exact AtomSep.Reaches.conseq (P' := ⌜False⌝ ∗ _) (by sep_perm) (fun _ => Entails.refl _) (AtomSep.Reaches.pure_left False.elim)
  exact Entails.trans (by dsimp only [ctx]; sep_perm) (AtomSep.Reaches.to_execAt hReach (fun _ => pure_elim False.elim))

/-! ### 5. Public Target Theorem -/

public theorem step_from_seed_diverge_execAt_of_onStop
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pl : LinkPlacement} (hpl : FromSeedPlacement pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqSeed : Dfrac}
    {seed : List.Vector (BitVec 8) 64}
    (hsp : rb.sp.toNat % 16 = 0)
    (hstack : 33712 ≤ stackNeed)
    (hdiv : ¬ Mlkem768FromSeedTerminates seed)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pl.symAddr mlkemFromSeedSym →
      MachineRegs.ofState u = rb → u.mem.readBytes rb.x0 64 = seed.toList →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    (stopAllowed onStop ∗ (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
      ptsTo rb.x0 dqSeed seed.toList)) ⊢ ExecAt onExit (pl.symAddr mlkemFromSeedSym) := by
  have : SepNoStop (FromSeedLoadedCtx pl) := sepNoStop_fromSeedLoadedCtx pl
  refine AtomSep.ExecAt.stop_of_partial_false
    (rb := rb) (ptr := rb.x0) (dq := dqSeed) (bs := seed.toList)
    (hobs := ?_)
    (hPart := step_from_seed_wrapper_diverge hpl hsp hstack hdiv)
    (hstop := fun u hrun hpc hrb hbytes hdivSteps =>
      hstop u hrun hpc hrb (by simpa [seed.2] using hbytes) hdivSteps)
  refine Entails.trans (sepConj_elim_right (FromSeedLoadedCtx pl) _) ?_
  refine sepConj_mono (Entails.refl _) ?_
  exact sepConj_elim_right (StackBelow rb.sp stackNeed) _

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768V5GenKp
