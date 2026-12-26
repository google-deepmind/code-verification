/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKem
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.CryptoAtoms
import GeneratedLean.VDec.MlKemV5GenKpDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
import LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5Sample
import LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5NoiseS
import LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5NoiseE
import LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5DotSer

/-!
# Top-Level `mlkem768::incremental::KeyPairCompressedBytes::from_seed` Contract (`FromSeedTop`)

Composes the 4 ProofLib V5 phases (`GenKpV5Sample`, `GenKpV5NoiseS`, `GenKpV5NoiseE`,
`GenKpV5DotSer`) of `generate_keypair_compressed` via `mlkemV5GenKp_lowerSoundWith_liveVeneers`
into an `AbiCallOk` contract and wraps the 24-instruction `from_seed` prologue/epilogue,
delivering `mlkem_from_seed_atom_ok`, `mlkem_from_seed_sym_ok`, and the caller-aligned
`mlkem_from_seed_call_ok` (`rfl`-identical to
`Cli.SpqrSendExtDeps.mlkemFromSeedCallSpec mlkem768Incremental`) for
[LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTop

open Arm64 (leBytes64 USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails MachineRegs Reaches
  SepProp SepPersistent StackBelow
  emp ptsTo ptsToUninit ptsTo_uninit_of_full ptsToUninit_add
  pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_mono
  bupd_intro bupd_frame_l bupd_sepConj bupd_mono
  regsOwn Reaches_ptsTo_va_bound Reaches_ptsToUninit_va_bound
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom RODataAtomLoaded roDataAtomLoaded_noRelocs)
open AtomSep.ABI.V2 (CallSig FnSpecAt fnSpecAt_of_abiCallOk)
open VerifiedLibraries.MuslRust (
  memsetAtom memcpyAtom memsetUninitSpec memsetSpec memcpyUninitSpec
  memset_uninit_sym_ok memset_sym_ok memcpy_uninit_sym_ok
)
open CryptoGames.SHA3 (sha3_512List sha3_256List shake256List)
open CryptoGames.MLKEM (Mlkem768FromSeedTerminates mlkem768Incremental)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Crypto (
  cst16_offbe0Atom cst16_offbf0Atom cst16_offc00Atom cst16_offc10Atom
  cst16_offc20Atom cst16_offc30Atom cst16_offc40Atom cst16_offc50Atom
  cst16_offc60Atom cst16_offc70Atom cst16_offc80Atom cst16_offc90Atom
  cst16_offca0Atom cst16_offcb0Atom cst16_offcc0Atom cst16_offcd0Atom
  cst16_offce0Atom cst16_offcf0Atom cst16_offd00Atom cst16_offd10Atom
  cst16_offd20Atom cst16_offd30Atom cst16_offd40Atom cst16_offd50Atom
  cst16_offd60Atom cst16_offd70Atom cst16_offd80Atom cst16_offd90Atom
)
open GeneratedLean.VDec.MlKemV5GenKpDecomp (
  mlkemV5GenKp_cc mlkemV5GenKp_ccEntries mlkemV5GenKp_ccTable
  mlkemV5GenKp_hints mlkemV5GenKp_l1 mlkemV5GenKp_lowerSoundWith_liveVeneers
)
open ProofLib.V4 (SymId AllocaId CallConv Val V4CallSpec V4Fn)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64CallCfg arm64V4Arch AtomLiveVeneersLoaded
  atomLiveVeneersLoaded_of_relocs readCallConvArgs readCallConvRets callConvToCallSig?
  Arm64AbiLowerSoundTermNoTpidrWith FrameChunksAbLayout frameChunksAb frameChunkAllocaOffAux
  abiCallOk_of_abiLowerSoundTermNoTpidrWith
)
open ProofLib.Core.V5 (
  Mem2RegPlan checkMem2Reg initRegs planKeptRes boundedAllocas wpFnTerm_of_wpPromotedBlock
  instBufRawLeEmpty
)
open ProofLib.Arm64.V5 (
  arm64WpPromotedBlock AllocaBounds allocaRes_extract_bounds boundedAllocas_eq_allocaRes
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_512List_length
)
open LibsignalBinary.Proofs.Crypto.Spec (mlkemFromSeedSym)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccak2_72_06Atom keccak2_136_1fAtom keccak2_136_06Atom keccakRcAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccak2_72_06SingleSpec keccak2_136_1fSpec keccak2_136_1fSingleSpec keccak2_136_06SingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (
  memcpyFullV4Spec fnSpecAt_memcpy_v4
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (keptAllocaPlan)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  fromSeedAtom generateKeypairAtom zetaAtom
  FromSeedPlacement FromSeedLoadedCtx FromSeedSampleRoCtx FromSeedCbdRoCtxA FromSeedCbdRoCtxB
  mlkemFromSeedSpec generateKeypairCompressedSpec
  ctx_fromSeed ctx_genKp ctx_memset ctx_keccak ctx_memcpy ctx_keccakRc
  ctx_sampleRo ctx_cbdRoA ctx_cbdRoB ctx_zeta dup_ctx_roData
)
open LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5Sample (
  GenKpSampleCallsOk b146Args genKpV5_sample_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5NoiseS (
  GenKpNoiseSCallsOk genKpNoiseSRodataSep noiseSWritten genKpV5_noiseS_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5NoiseE (
  GenKpNoiseECallsOk noiseEWritten genKpV5_noiseE_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.GenKpV5DotSer (
  GenKpDotSerCallsOk checkMem2Reg_genKp genKpV5_dotSer_ok
)

/-- Caller-aligned `AbiSpec` for `KeyPairCompressedBytes::from_seed(&seed @ x0, sret @ x8)`
(`rfl`-identical to `Cli.SpqrSendExtDeps.mlkemFromSeedCallSpec`). -/
@[expose] def mlkemFromSeedCallSpec (K : MlKem)
    (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = seedPtr ∧ rb.x8 = sretPtr ∧
      Mlkem768FromSeedTerminates seed ∧
      seedPtr.toNat + 64 ≤ 2 ^ 64 ∧
      sretPtr.toNat + 2400 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 2400 ∗
    ptsTo seedPtr dqSeed seed.toList
  post := fun _ _ =>
    ptsTo sretPtr .full (K.keyPair seed).toList ∗
    ptsTo seedPtr dqSeed seed.toList

#derive_abi_frames mlkemFromSeedCallSpec

/-! ## 1. ProofLib V5 Lowering & 4-Phase Stitch for `generate_keypair_compressed` -/

private theorem abiCallOk_of_funcIR_promoted_noTpidrWith
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {flavor : AtomSep.AbiFlavor} {abPred : (AllocaId → BitVec 64) → Prop}
    {fn : V4Fn} {plan : Mem2RegPlan}
    (hValid : checkMem2Reg fn plan = true)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (spec : V4CallSpec SepProp)
    (hProof : ∀ args ab, abPred ab → AllocaBounds fn.allocas ab →
      (spec.pre args ∗ planKeptRes arm64V4Arch.logic fn.allocas plan ab) ⊢
        arm64WpPromotedBlock envCtx { tlsBase := 0#64 } ab onExit fn plan
          (spec.post args) (spec.post args) fn.entry args (initRegs plan)) :
    AbiCallOk onExit entry ctx (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower fun args ab hAb => by
    refine Entails.trans (sepConj_mono_right _ (allocaRes_extract_bounds fn.allocas ab)) ?_
    rw [AtomSep.sepConj_left_comm]
    refine pure_sepConj_elim_left fun hB => ?_
    rw [← boundedAllocas_eq_allocaRes fn.allocas ab]
    exact wpFnTerm_of_wpPromotedBlock arm64V4Arch envCtx { tlsBase := 0#64 } ab
      (fun o _ => onExit o) fn plan hValid (spec.pre args) (spec.post args) (spec.post args)
      args (hProof args ab hAb hB)

private theorem fnSpecAt_of_abiCallOk_v4_cc_bupd {onExit : ProcessOutcome → Prop}
    {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hFlavor : sig.flavor = .sysv)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb, v4Spec.pre (readCallConvArgs cc rb) ⊢ |==> abiSpec.pre rb)
    (hPost : ∀ rb rb', abiSpec.post rb rb' ⊢
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : AbiCallOk onExit addr ctx abiSpec) :
    ctx ⊢ FnSpecAt onExit addr (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig v4Spec) := by
  refine fnSpecAt_of_abiCallOk ?_
  have hF : (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig v4Spec).sig.flavor = .sysv := hFlavor
  rw [hF, ProofLib.Arm64.V4.V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec] at hcap ⊢
  refine Reaches.bupd_left
    (Entails.trans
      (by sep_perm : _ ⊢ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗ v4Spec.pre (readCallConvArgs cc rb))
      (Entails.trans (sepConj_mono_right _ (hPre rb))
        (Entails.trans (bupd_frame_l _ _) (bupd_mono (by sep_perm))))) ?_
  refine Reaches.conseq Entails.rfl
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPost rb rb')))))
    (hOk rb cap hsp (Nat.le_trans hStack hcap))

private theorem planKeptRes_genKpPlan (ab : AllocaId → BitVec 64) :
    planKeptRes arm64V4Arch.logic mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) ab =
      ptsToUninit (ab 0) 29968 := by
  have hPart : ProofLib.Core.V5.allSlotPartitions mlkemV5GenKp_l1.allocas (keptAllocaPlan 29968) =
      [(0, [.kept 0 0 29968])] := rfl
  rw [planKeptRes, hPart]
  simp [ProofLib.Core.V5.slotKeptRes, AtomSep.sepConj_emp]

private theorem frameChunksAbLayout_genKp_align {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout mlkemV5GenKp_hints.frameSize mlkemV5GenKp_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases h with ⟨sp0, hsp0, rfl⟩
  have hoff : frameChunkAllocaOffAux (-(mlkemV5GenKp_hints.frameSize : Int)) 0
      mlkemV5GenKp_hints.chunks = some (-30128) := rfl
  have hab0 : frameChunksAb sp0 mlkemV5GenKp_hints.frameSize mlkemV5GenKp_hints.chunks 0 =
      sp0 + ProofLib.V4.L1.intToBv64 (-30128) := by
    simp only [frameChunksAb, hoff, Option.getD_some]
  rw [hab0]
  have hc : (ProofLib.V4.L1.intToBv64 (-30128)).toNat = 2 ^ 64 - 30128 := by decide
  rw [BitVec.toNat_add, hc]
  omega

private theorem drop_take_eq_of_getElem? {l₁ l₂ : List (BitVec 8)} {off len : Nat}
    (hEq : ∀ i, off ≤ i → i < off + len → l₁[i]? = l₂[i]?) :
    (l₁.drop off).take len = (l₂.drop off).take len := by
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < len
  · simp only [List.getElem?_take_of_lt hk, List.getElem?_drop]
    exact hEq (off + k) (by omega) (by omega)
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem ctx_sep_pair {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (dup_ctx_roData hB) (sepConj_mono_left B hA)

/-! ### 1.1 Symbol Table, `Arm64EnvCtx`, & External Callee Wiring -/

private def genKpDataAtomId : SymId → Option AtomSep.ObjLink.AtomId
  | 4  => some cst16_offbe0Atom.id
  | 5  => some cst16_offc00Atom.id
  | 6  => some cst16_offc10Atom.id
  | 7  => some cst16_offbf0Atom.id
  | 9  => some cst16_offc60Atom.id
  | 10 => some cst16_offca0Atom.id
  | 11 => some cst16_offcb0Atom.id
  | 12 => some cst16_offcc0Atom.id
  | 13 => some cst16_offcd0Atom.id
  | 14 => some cst16_offce0Atom.id
  | 15 => some cst16_offcf0Atom.id
  | 16 => some cst16_offd00Atom.id
  | 17 => some cst16_offd10Atom.id
  | 18 => some cst16_offd20Atom.id
  | 19 => some cst16_offc20Atom.id
  | 20 => some cst16_offc30Atom.id
  | 21 => some cst16_offd30Atom.id
  | 22 => some cst16_offd40Atom.id
  | 23 => some cst16_offc40Atom.id
  | 24 => some cst16_offd50Atom.id
  | 25 => some cst16_offc50Atom.id
  | 26 => some cst16_offd60Atom.id
  | 27 => some cst16_offc70Atom.id
  | 28 => some cst16_offc80Atom.id
  | 29 => some cst16_offc90Atom.id
  | 30 => some cst16_offd70Atom.id
  | 33 => some cst16_offd80Atom.id
  | 34 => some cst16_offd90Atom.id
  | _  => none

private def genKpSymSpec : SymId → Option (AtomSep.ObjLink.AtomId × Int)
  | 3  => some (keccakRcAtom.id, 0)
  | 31 => some (zetaAtom.id, 0)
  | 32 => some (zetaAtom.id, 128)
  | 35 => some (zetaAtom.id, 134)
  | _  => none

private def genKpSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match genKpSymSpec s with
  | some (id, add) => if add == 0 then pl.atomAddr id else pl.atomAddr id + BitVec.ofInt 64 add
  | none =>
    match genKpDataAtomId s with
    | some id => pl.atomAddr id
    | none =>
      match s with
      | 0  => pl.symAddr "memset"
      | 1  => pl.symAddr "memcpy"
      | 2  => pl.atomAddr keccak2_72_06Atom.id
      | 8  => pl.atomAddr keccak2_136_1fAtom.id
      | 36 => pl.atomAddr keccak2_136_06Atom.id
      | _  => 0#64

private def genKpEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := genKpSymAddr pl
  callConvs := mlkemV5GenKp_ccTable
  calls := fun sym ccId spec =>
    (sym = 0 ∧ ccId = 1 ∧
      (spec = { GenKpV5Sample.memsetUninitV4Spec 1 with
                pre := fun args => |==> (GenKpV5Sample.memsetUninitV4Spec 1).pre args } ∨
       ∃ dstBs, spec = GenKpV5DotSer.memsetFullV4Spec 1 dstBs)) ∨
    (sym = 1 ∧ ccId = 1 ∧
      ((∃ srcBs, spec = { GenKpV5Sample.memcpyUninitV4Spec 1 .full srcBs with
                          pre := fun args =>
                            |==> (GenKpV5Sample.memcpyUninitV4Spec 1 .full srcBs).pre args }) ∨
       (∃ dstBs srcBs, spec = memcpyFullV4Spec 1 .full dstBs srcBs) ∨
       (∃ srcBs, spec = GenKpV5DotSer.memcpyUninitV4Spec 1 .full srcBs))) ∨
    (sym = 2 ∧ ccId = 1 ∧
      ∃ p msg old0 old1,
        spec = GenKpV5Sample.keccak2_72_06FullV4Spec 1 .full .full p msg old0 old1) ∨
    (sym = 8 ∧ ccId = 2 ∧
      ((∃ outLen p0 p1 msg0 msg1 old0 old1,
          spec = GenKpV5NoiseS.keccak2_136_1fFullV4Spec 2 outLen .full .full .full
            p0 p1 msg0 msg1 old0 old1) ∨
       (∃ outLen p msg old0 old1,
          spec = GenKpV5NoiseS.keccak2_136_1fSingleFullV4Spec 2 outLen .full .full
            p msg old0 old1))) ∨
    (sym = 36 ∧ ccId = 1 ∧
      ∃ p msg old0 old1,
        spec = GenKpV5DotSer.keccak2_136_06FullV4Spec 1 .full .full p msg old0 old1)
  callsInd := fun _ _ _ => False

private theorem genKp_sample_calls_ok (pl : LinkPlacement) :
    GenKpSampleCallsOk (genKpEnvCtx pl) where
  memset_ok := Or.inl ⟨rfl, rfl, Or.inl rfl⟩
  memcpy_ok := fun srcBs => Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨srcBs, rfl⟩⟩)
  keccak72_06_ok := fun p msg old0 old1 =>
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, msg, old0, old1, rfl⟩))

private theorem genKp_noiseS_calls_ok (pl : LinkPlacement) :
    GenKpNoiseSCallsOk (genKpEnvCtx pl) where
  keccak1f_ok := fun outLen p0 p1 msg0 msg1 old0 old1 =>
    Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, Or.inl ⟨outLen, p0, p1, msg0, msg1, old0, old1, rfl⟩⟩)))
  keccak1fSingle_ok := fun outLen p msg old0 old1 =>
    Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, Or.inr ⟨outLen, p, msg, old0, old1, rfl⟩⟩)))

private theorem genKp_noiseE_calls_ok (pl : LinkPlacement) :
    GenKpNoiseECallsOk (genKpEnvCtx pl) where
  memset_ok := fun dstBs => Or.inl ⟨rfl, rfl, Or.inr ⟨dstBs, rfl⟩⟩
  keccak1f_ok := fun outLen p0 p1 msg0 msg1 old0 old1 =>
    Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, Or.inl ⟨outLen, p0, p1, msg0, msg1, old0, old1, rfl⟩⟩)))
  keccak1fSingle_ok := fun outLen p msg old0 old1 =>
    Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, Or.inr ⟨outLen, p, msg, old0, old1, rfl⟩⟩)))

private theorem genKp_dotSer_calls_ok (pl : LinkPlacement) :
    GenKpDotSerCallsOk (genKpEnvCtx pl) where
  memset_ok := fun dstBs => Or.inl ⟨rfl, rfl, Or.inr ⟨dstBs, rfl⟩⟩
  memcpy_ok := fun dstBs srcBs =>
    Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨dstBs, srcBs, rfl⟩)⟩)
  memcpyUninit_ok := fun srcBs =>
    Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inr ⟨srcBs, rfl⟩)⟩)
  keccak06_ok := fun p msg old0 old1 =>
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, p, msg, old0, old1, rfl⟩)))

/-! ### 1.2 Persistent `.rodata` Extraction -/

private def genKpRoData (pl : LinkPlacement) : SepProp :=
  let env := genKpEnvCtx pl
  ptsTo (env.symAddr 3) .discarded keccakRcAtom.bytes ∗
  ptsTo (env.symAddr 4) .discarded cst16_offbe0Atom.bytes ∗
  ptsTo (env.symAddr 5) .discarded cst16_offc00Atom.bytes ∗
  ptsTo (env.symAddr 6) .discarded cst16_offc10Atom.bytes ∗
  ptsTo (env.symAddr 7) .discarded cst16_offbf0Atom.bytes ∗
  genKpNoiseSRodataSep env ∗
  ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaAtom.bytes

private theorem ro_from_sub {pl : LinkPlacement} {sub : SepProp} (atom : ObjDataAtom)
    (hSub : FromSeedLoadedCtx pl ⊢ sub) (hAtom : sub ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by rfl) :
    FromSeedLoadedCtx pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
  Entails.trans (Entails.trans hSub hAtom) (roDataAtomLoaded_noRelocs hnorel hlen)

private theorem fromSeedLoadedCtx_noiseSRo (pl : LinkPlacement) :
    FromSeedLoadedCtx pl ⊢ genKpNoiseSRodataSep (genKpEnvCtx pl) := by
  unfold genKpNoiseSRodataSep
  have hA := ctx_cbdRoA pl; have hB := ctx_cbdRoB pl
  repeat' refine ctx_sep_pair ?_ ?_
  all_goals solve
    | refine ro_from_sub _ hA ?_ rfl rfl; unfold FromSeedCbdRoCtxA; sep_cancel
    | refine ro_from_sub _ hB ?_ rfl rfl; unfold FromSeedCbdRoCtxB; sep_cancel

private theorem fromSeedLoadedCtx_roData (pl : LinkPlacement) :
    FromSeedLoadedCtx pl ⊢ genKpRoData pl := by
  unfold genKpRoData
  have hS := ctx_sampleRo pl
  refine ctx_sep_pair ?_ (ctx_sep_pair ?_ (ctx_sep_pair ?_ (ctx_sep_pair ?_
    (ctx_sep_pair ?_ (ctx_sep_pair ?_ ?_)))))
  · exact Entails.trans (ctx_keccakRc pl) (roDataAtomLoaded_noRelocs rfl (by decide +kernel))
  · exact ro_from_sub _ hS (by unfold FromSeedSampleRoCtx; sep_cancel)
  · exact ro_from_sub _ hS (by unfold FromSeedSampleRoCtx; sep_cancel)
  · exact ro_from_sub _ hS (by unfold FromSeedSampleRoCtx; sep_cancel)
  · exact ro_from_sub _ hS (by unfold FromSeedSampleRoCtx; sep_cancel)
  · exact fromSeedLoadedCtx_noiseSRo pl
  · exact Entails.trans (ctx_zeta pl) (roDataAtomLoaded_noRelocs rfl (by decide +kernel))

/-! ### 1.3 Live Veneers & Lowering Soundness (`mlkemV5GenKp_lowerSoundWith_liveVeneers`) -/

private theorem liveVeneers_genKp {pl : LinkPlacement} (hpl : FromSeedPlacement pl) :
    (emp : SepProp) ⊢
      AtomLiveVeneersLoaded generateKeypairAtom mlkemV5GenKp_hints pl := by
  have hAllowed :
      generateKeypairAtom.relocs.all
        (fun r =>
          if r.kind == .call26 || r.kind == .jump26 then
            if mlkemV5GenKp_hints.blocks.any
                (fun b => !b.dead && decide (b.off ≤ r.offset) &&
                  decide (r.offset < b.off + b.insnsLen * 4)) then
              ([0x0108, 0x012c, 0x0154, 0x0170, 0x0194, 0x01a8, 0x0214, 0x02f0,
                0x33a0, 0x33b8, 0x33d0, 0x3400, 0x3418, 0x3430, 0x3460, 0x3478, 0x3490,
                0x357c, 0x35b0, 0x4de0, 0x4ec0, 0x4ef4,
                0x6aa0, 0x6ab0, 0x6ac4, 0x6ad4, 0x6ae4, 0x6af8, 0x6b08, 0x6b18, 0x6b2c,
                0x6b40, 0x6b58, 0x6c8c, 0x6ca4, 0x6dcc, 0x6de8, 0x6ef0, 0x6f0c, 0x6f3c,
                0x6f6c, 0x6fa4, 0x6fd8, 0x710c, 0x7124, 0x725c, 0x7278, 0x73ac, 0x73c8,
                0x73e4, 0x7544, 0x7558, 0x7690, 0x76a4, 0x77d4, 0x77e8, 0x77fc] :
                List Nat).contains r.offset
            else true
          else true) = true := by decide +kernel
  refine atomLiveVeneersLoaded_of_relocs fun r hMem hKind hLive => ?_
  have hr := (List.all_eq_true.mp hAllowed) r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : mlkemV5GenKp_hints.blocks.any
      (fun b => !b.dead && decide (b.off ≤ r.offset) &&
        decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    rw [h]
    first
      | exact hpl.ven_0108 | exact hpl.ven_012c | exact hpl.ven_0154 | exact hpl.ven_0170
      | exact hpl.ven_0194 | exact hpl.ven_01a8 | exact hpl.ven_0214 | exact hpl.ven_02f0
      | exact hpl.ven_33a0 | exact hpl.ven_33b8 | exact hpl.ven_33d0 | exact hpl.ven_3400
      | exact hpl.ven_3418 | exact hpl.ven_3430 | exact hpl.ven_3460 | exact hpl.ven_3478
      | exact hpl.ven_3490 | exact hpl.ven_357c | exact hpl.ven_35b0 | exact hpl.ven_4de0
      | exact hpl.ven_4ec0 | exact hpl.ven_4ef4 | exact hpl.ven_6aa0 | exact hpl.ven_6ab0
      | exact hpl.ven_6ac4 | exact hpl.ven_6ad4 | exact hpl.ven_6ae4 | exact hpl.ven_6af8
      | exact hpl.ven_6b08 | exact hpl.ven_6b18 | exact hpl.ven_6b2c | exact hpl.ven_6b40
      | exact hpl.ven_6b58 | exact hpl.ven_6c8c | exact hpl.ven_6ca4 | exact hpl.ven_6dcc
      | exact hpl.ven_6de8 | exact hpl.ven_6ef0 | exact hpl.ven_6f0c | exact hpl.ven_6f3c
      | exact hpl.ven_6f6c | exact hpl.ven_6fa4 | exact hpl.ven_6fd8 | exact hpl.ven_710c
      | exact hpl.ven_7124 | exact hpl.ven_725c | exact hpl.ven_7278 | exact hpl.ven_73ac
      | exact hpl.ven_73c8 | exact hpl.ven_73e4 | exact hpl.ven_7544 | exact hpl.ven_7558
      | exact hpl.ven_7690 | exact hpl.ven_76a4 | exact hpl.ven_77d4 | exact hpl.ven_77e8
      | exact hpl.ven_77fc

private theorem genKp_hints_callees_eq :
    mlkemV5GenKp_hints.callees = [
      { sym := 0, target := .sym "memset" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv },
      { sym := 1, target := .sym "memcpy" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv },
      { sym := 2, target := .atom keccak2_72_06Atom.id 0, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv },
      { sym := 8, target := .atom keccak2_136_1fAtom.id 0, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv },
      { sym := 36, target := .atom keccak2_136_06Atom.id 0, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv }
    ] := rfl

private theorem genKp_hints_syms_ok (pl : LinkPlacement) :
    ∀ desc ∈ mlkemV5GenKp_hints.syms,
      (genKpEnvCtx pl).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
  have hAll : mlkemV5GenKp_hints.syms.all
      (fun d => match genKpSymSpec d.sym with
        | some (id, add) => d.target == .atom id 0 && d.addend == add
        | none => false) = true := by decide +kernel
  intro desc hDesc
  have hd := (List.all_eq_true.mp hAll) desc hDesc
  cases hsp : genKpSymSpec desc.sym with
  | none => simp [hsp] at hd
  | some p =>
    rcases p with ⟨id, add⟩
    simp only [hsp, Bool.and_eq_true, beq_iff_eq] at hd
    rcases hd with ⟨hTgt, hAdd⟩
    simp only [genKpEnvCtx, genKpSymAddr, hsp, hTgt, hAdd,
      AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
    by_cases hz : add = 0 <;> simp [hz]

private theorem genKp_hints_dataRefs_ok (pl : LinkPlacement) :
    ∀ (desc : ProofLib.Arm64.V4.Arm64DataRefDesc), desc ∈ mlkemV5GenKp_hints.dataRefs →
      (genKpEnvCtx pl).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
  have hAll : mlkemV5GenKp_hints.dataRefs.all
      (fun d => match genKpSymSpec d.sym, genKpDataAtomId d.sym with
        | none, some id => d.symAddend == 0 && d.addend == 0 && d.target == .atom id 0
        | _, _ => false) = true := by decide +kernel
  intro desc hDesc
  have hd := (List.all_eq_true.mp hAll) desc hDesc
  cases hsp : genKpSymSpec desc.sym with
  | some _ => simp [hsp] at hd
  | none =>
    cases hda : genKpDataAtomId desc.sym with
    | none => simp [hsp, hda] at hd
    | some id =>
      simp only [hsp, hda, Bool.and_eq_true, beq_iff_eq] at hd
      rcases hd with ⟨⟨hSa, hA⟩, hTgt⟩
      simp [genKpEnvCtx, genKpSymAddr, hsp, hda, hSa, hA, hTgt,
        AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]

private theorem readArgs_cc1 (rb : MachineRegs) :
    readCallConvArgs (mlkemV5GenKp_ccEntries[1]!).2 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
private theorem readRets_cc1 (rb : MachineRegs) :
    readCallConvRets (mlkemV5GenKp_ccEntries[1]!).2 rb = [.int .w64 rb.x0] := rfl
private theorem readArgs_cc2 (rb : MachineRegs) :
    readCallConvArgs (mlkemV5GenKp_ccEntries[2]!).2 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] := rfl
private theorem readRets_cc2 (rb : MachineRegs) :
    readCallConvRets (mlkemV5GenKp_ccEntries[2]!).2 rb = [.int .w64 rb.x0] := rfl

private theorem resolveTarget_atom0 (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]

private theorem resolveTarget_sym0 (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (.sym name false) 0 = pl.symAddr name := by
  simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]

private theorem ptsTo_pair_uninit {p0 p1 : BitVec 64} {n : Nat} {b0 b1 : List (BitVec 8)}
    (h0 : b0.length = n) (h1 : b1.length = n) :
    (ptsTo p0 .full b0 ∗ ptsTo p1 .full b1) ⊢ |==> (ptsToUninit p0 n ∗ ptsToUninit p1 n) := by
  have hp0 : ptsTo p0 .full b0 ⊢ |==> ptsToUninit p0 n := by rw [← h0]; exact ptsTo_uninit_of_full p0 b0
  have hp1 : ptsTo p1 .full b1 ⊢ |==> ptsToUninit p1 n := by rw [← h1]; exact ptsTo_uninit_of_full p1 b1
  exact Entails.trans (sepConj_mono hp0 hp1) (bupd_sepConj _ _)

private theorem genKp_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr generateKeypairAtom.id)
      (FromSeedLoadedCtx pl) (genKpEnvCtx pl) mlkemV5GenKp_cc 31264 .sysv
      (FrameChunksAbLayout mlkemV5GenKp_hints.frameSize mlkemV5GenKp_hints.chunks)
      mlkemV5GenKp_l1 := by
  have hk := keccak_neon_holds hpl.toKeccak
  have hCc1 : mlkemV5GenKp_ccTable.lookup 1 = some (mlkemV5GenKp_ccEntries[1]!).2 := rfl
  have hCc2 : mlkemV5GenKp_ccTable.lookup 2 = some (mlkemV5GenKp_ccEntries[2]!).2 := rfl
  have hSig1 : callConvToCallSig? (mlkemV5GenKp_ccEntries[1]!).2 1136 .sysv =
      some (CallSig.c 3 1 1136 .sysv) := rfl
  have hSig2 : callConvToCallSig? (mlkemV5GenKp_ccEntries[2]!).2 1136 .sysv =
      some (CallSig.c 5 1 1136 .sysv) := rfl
  exact mlkemV5GenKp_lowerSoundWith_liveVeneers onExit pl (FromSeedLoadedCtx pl)
    (genKpEnvCtx pl) 1136 (fun _ => 1136)
    (ctx_genKp pl) (Entails.trans (by sep_cancel) (liveVeneers_genKp hpl))
    (fun _ _ => Nat.le_refl 1136)
    (by
      intro desc calleeCc sig spec hDesc hCc hSig hCall
      rw [genKp_hints_callees_eq] at hDesc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hDesc
      rcases hDesc with rfl | rfl | rfl | rfl | rfl
      · -- sym 0: `memset`
        rw [hCc1] at hCc; cases hCc
        have hFlav : sig.flavor = .sysv := by rw [hSig1] at hSig; cases hSig; rfl
        rcases hCall with ⟨_, _, hMs⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          rw [resolveTarget_sym0]
          rcases hMs with rfl | ⟨dstBs, rfl⟩
          · refine Entails.trans (ctx_memset pl)
              (fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 0 ≤ 1136 by decide)
                (fun rb => by rw [readArgs_cc1]; exact Entails.rfl) ?_
                (memset_uninit_sym_ok hpl.sym_memset))
            intro rb rb'
            rw [readArgs_cc1, readRets_cc1]
            dsimp only [GenKpV5Sample.memsetUninitV4Spec, memsetUninitSpec, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
            rw [AtomSep.sepConj_comm]; refine pure_sepConj_elim_left fun hX0 => ?_
            rw [AtomSep.sepConj_comm]; exact pure_sepConj_intro_left (by rw [hX0]) Entails.rfl
          · refine Entails.trans (ctx_memset pl)
              (fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 0 ≤ 1136 by decide)
                (fun rb => by rw [readArgs_cc1]; exact bupd_intro _) ?_
                (memset_sym_ok dstBs hpl.sym_memset))
            intro rb rb'
            rw [readArgs_cc1, readRets_cc1]
            dsimp only [GenKpV5DotSer.memsetFullV4Spec, memsetSpec, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
            rw [AtomSep.sepConj_comm]; refine pure_sepConj_elim_left fun hX0 => ?_
            rw [AtomSep.sepConj_comm]; exact pure_sepConj_intro_left (by rw [hX0]) Entails.rfl
        all_goals cases h0
      · -- sym 1: `memcpy`
        rw [hCc1] at hCc; cases hCc
        have hFlav : sig.flavor = .sysv := by rw [hSig1] at hSig; cases hSig; rfl
        rcases hCall with ⟨h0, _⟩ | ⟨_, _, hMc⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · cases h0
        · refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          rw [resolveTarget_sym0]
          rcases hMc with ⟨srcBs, rfl⟩ | ⟨dstBs, srcBs, rfl⟩ | ⟨srcBs, rfl⟩
          · refine Entails.trans (ctx_memcpy pl)
              (fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 0 ≤ 1136 by decide)
                (fun rb => by rw [readArgs_cc1]; exact Entails.rfl) ?_
                (memcpy_uninit_sym_ok .full srcBs hpl.sym_memcpy))
            intro rb rb'
            rw [readArgs_cc1, readRets_cc1]
            dsimp only [GenKpV5Sample.memcpyUninitV4Spec, memcpyUninitSpec, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
            refine Entails.trans
              (by sep_perm : _ ⊢ ⌜rb'.x0 = rb.x0⌝ ∗ (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 .full srcBs)) ?_
            refine pure_sepConj_elim_left fun hX0 => ?_
            have hR : [Val.int .w64 rb'.x0] = [Val.int .w64 rb.x0] := by rw [hX0]
            exact Entails.trans (pure_sepConj_intro_left hR Entails.rfl) (by sep_perm)
          · exact Entails.trans (ctx_memcpy pl)
              (fnSpecAt_memcpy_v4 hpl.sym_memcpy rfl rfl hSig hFlav)
          · refine Entails.trans (ctx_memcpy pl)
              (fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 0 ≤ 1136 by decide)
                (fun rb => by rw [readArgs_cc1]; exact bupd_intro _) ?_
                (memcpy_uninit_sym_ok .full srcBs hpl.sym_memcpy))
            intro rb rb'
            rw [readArgs_cc1, readRets_cc1]
            dsimp only [GenKpV5DotSer.memcpyUninitV4Spec, memcpyUninitSpec, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
            refine Entails.trans
              (by sep_perm : _ ⊢ ⌜rb'.x0 = rb.x0⌝ ∗ (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 .full srcBs)) ?_
            refine pure_sepConj_elim_left fun hX0 => ?_
            have hR : [Val.int .w64 rb'.x0] = [Val.int .w64 rb.x0] := by rw [hX0]
            exact Entails.trans (pure_sepConj_intro_left hR Entails.rfl) (by sep_perm)
        all_goals cases h0
      · -- sym 2: `keccak2<72, 0x06>` (`SHA3-512`)
        rw [hCc1] at hCc; cases hCc
        have hFlav : sig.flavor = .sysv := by rw [hSig1] at hSig; cases hSig; rfl
        rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, p, msg, old0, old1, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · cases h0
        · cases h0
        · refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          rw [resolveTarget_atom0]
          refine Entails.trans (ctx_keccak pl)
            (fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 720 ≤ 1136 by decide) ?_ ?_
              (hk.keccak2_72_06_single_ok onExit .full .full p msg))
          · intro rb
            rw [readArgs_cc1]
            dsimp only [GenKpV5Sample.keccak2_72_06FullV4Spec, keccak2_72_06SingleSpec,
              List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
            refine pure_sepConj_elim_left fun ⟨hLen, hP, hO0, hO1⟩ => ?_
            refine Entails.trans
              (by sep_perm : _ ⊢
                (ptsTo rb.x0 .full (KeccakNeonSpec.keccakSlicePairBytes p msg.length p msg.length) ∗
                  ptsTo p .full msg) ∗
                (ptsTo rb.x1 .full old0 ∗ ptsTo rb.x2 .full old1)) ?_
            refine Entails.trans (sepConj_mono_right _ (ptsTo_pair_uninit hO0 hO1))
              (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
            refine pure_sepConj_intro_left ⟨hLen, hP⟩ (by sep_perm)
          · intro rb rb'
            rw [readArgs_cc1, readRets_cc1]
            dsimp only [GenKpV5Sample.keccak2_72_06FullV4Spec, keccak2_72_06SingleSpec,
              List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
            exact Entails.trans (pure_sepConj_intro_left (show ([Val.int .w64 rb'.x0]).length = 1 from rfl) Entails.rfl)
              (by sep_perm)
        all_goals cases h0
      · -- sym 8: `keccak2<136, 0x1f>` (`SHAKE-256`)
        rw [hCc2] at hCc; cases hCc
        have hFlav : sig.flavor = .sysv := by rw [hSig2] at hSig; cases hSig; rfl
        rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, hK1f⟩ | ⟨h0, _⟩
        · cases h0
        · cases h0
        · cases h0
        · refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          rw [resolveTarget_atom0]
          rcases hK1f with ⟨outLen, p0, p1, msg0, msg1, old0, old1, rfl⟩ |
            ⟨outLen, p, msg, old0, old1, rfl⟩
          · refine Entails.trans (ctx_keccak pl)
              (fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 1136 ≤ 1136 by decide) ?_ ?_
                (hk.keccak2_136_1f_ok onExit outLen .full .full .full p0 p1 msg0 msg1))
            · intro rb
              rw [readArgs_cc2]
              dsimp only [GenKpV5NoiseS.keccak2_136_1fFullV4Spec, keccak2_136_1fSpec,
                List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
              refine pure_sepConj_elim_left fun ⟨hOut, hx2, hx4, hEq, hLt, hP0, hP1, hO0, hO1⟩ => ?_
              refine Entails.trans
                (by sep_perm : _ ⊢
                  (ptsTo rb.x0 .full (KeccakNeonSpec.keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
                    ptsTo p0 .full msg0 ∗ ptsTo p1 .full msg1) ∗
                  (ptsTo rb.x1 .full old0 ∗ ptsTo rb.x3 .full old1)) ?_
              refine Entails.trans (sepConj_mono_right _ (ptsTo_pair_uninit hO0 hO1))
                (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
              refine pure_sepConj_intro_left ⟨hOut, hx2, hx4, hEq, hLt, hP0, hP1⟩ (by sep_perm)
            · intro rb rb'
              rw [readArgs_cc2, readRets_cc2]
              dsimp only [GenKpV5NoiseS.keccak2_136_1fFullV4Spec, keccak2_136_1fSpec,
                List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
              exact Entails.trans (pure_sepConj_intro_left (show ([Val.int .w64 rb'.x0]).length = 1 from rfl) Entails.rfl)
                (by sep_perm)
          · refine Entails.trans (ctx_keccak pl)
              (fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 1136 ≤ 1136 by decide) ?_ ?_
                (hk.keccak2_136_1f_single_ok onExit outLen .full .full p msg))
            · intro rb
              rw [readArgs_cc2]
              dsimp only [GenKpV5NoiseS.keccak2_136_1fSingleFullV4Spec, keccak2_136_1fSingleSpec,
                List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
              refine pure_sepConj_elim_left fun ⟨hOut, hx2, hx4, hLt, hP, hO0, hO1⟩ => ?_
              refine Entails.trans
                (by sep_perm : _ ⊢
                  (ptsTo rb.x0 .full (KeccakNeonSpec.keccakSlicePairBytes p msg.length p msg.length) ∗
                    ptsTo p .full msg) ∗
                  (ptsTo rb.x1 .full old0 ∗ ptsTo rb.x3 .full old1)) ?_
              refine Entails.trans (sepConj_mono_right _ (ptsTo_pair_uninit hO0 hO1))
                (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
              refine pure_sepConj_intro_left ⟨hOut, hx2, hx4, hLt, hP⟩ (by sep_perm)
            · intro rb rb'
              rw [readArgs_cc2, readRets_cc2]
              dsimp only [GenKpV5NoiseS.keccak2_136_1fSingleFullV4Spec, keccak2_136_1fSingleSpec,
                List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
              exact Entails.trans (pure_sepConj_intro_left (show ([Val.int .w64 rb'.x0]).length = 1 from rfl) Entails.rfl)
                (by sep_perm)
        · cases h0
      · -- sym 36: `keccak2<136, 0x06>` (`SHA3-256`)
        rw [hCc1] at hCc; cases hCc
        have hFlav : sig.flavor = .sysv := by rw [hSig1] at hSig; cases hSig; rfl
        rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, p, msg, old0, old1, rfl⟩
        · cases h0
        · cases h0
        · cases h0
        · cases h0
        · refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          rw [resolveTarget_atom0]
          refine Entails.trans (ctx_keccak pl)
            (fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 1040 ≤ 1136 by decide) ?_ ?_
              (hk.keccak2_136_06_single_ok onExit .full .full p msg))
          · intro rb
            rw [readArgs_cc1]
            dsimp only [GenKpV5DotSer.keccak2_136_06FullV4Spec, keccak2_136_06SingleSpec,
              List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
            refine pure_sepConj_elim_left fun ⟨hLt, hP, hO0, hO1⟩ => ?_
            refine Entails.trans
              (by sep_perm : _ ⊢
                (ptsTo rb.x0 .full (KeccakNeonSpec.keccakSlicePairBytes p msg.length p msg.length) ∗
                  ptsTo p .full msg) ∗
                (ptsTo rb.x1 .full old0 ∗ ptsTo rb.x2 .full old1)) ?_
            refine Entails.trans (sepConj_mono_right _ (ptsTo_pair_uninit hO0 hO1))
              (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
            refine pure_sepConj_intro_left ⟨hLt, hP⟩ (by sep_perm)
          · intro rb rb'
            rw [readArgs_cc1, readRets_cc1]
            dsimp only [GenKpV5DotSer.keccak2_136_06FullV4Spec, keccak2_136_06SingleSpec,
              List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
            exact Entails.trans (pure_sepConj_intro_left (show ([Val.int .w64 rb'.x0]).length = 1 from rfl) Entails.rfl)
              (by sep_perm))
    (genKp_hints_syms_ok pl)
    (genKp_hints_dataRefs_ok pl)

/-! ### 1.4 Four-Phase Body Composition (`b0 → b146 → b176 → b205 → ret`) -/

private noncomputable def genKpV4Spec (pl : LinkPlacement)
    (dqSeed : Dfrac) (seedPtr outPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 seedPtr, .int .w64 outPtr] ∧
      seedPtr.toNat + 64 ≤ 2 ^ 64 ∧
      outPtr.toNat + 2400 ≤ 2 ^ 64 ∧
      Mlkem768FromSeedTerminates seed⌝ ∗
    ptsTo seedPtr dqSeed seed.toList ∗
    ptsToUninit outPtr 2400 ∗
    genKpRoData pl
  post := fun _ _ =>
    ptsTo seedPtr dqSeed seed.toList ∗
    ptsTo outPtr .full (mlkem768Incremental.keyPair seed).toList

private theorem genKp_v5_body {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64}
    {dqSeed : Dfrac} {seedPtr outPtr : BitVec 64}
    {seed : List.Vector (BitVec 8) 64}
    (hab : (ab 0).toNat + 29968 ≤ 2 ^ 64)
    (habAlign : (ab 0).toNat % 16 = 0)
    (hSeedBnd : seedPtr.toNat + 64 ≤ 2 ^ 64)
    (hOutBnd : outPtr.toNat + 2400 ≤ 2 ^ 64)
    (hTerm : Mlkem768FromSeedTerminates seed) :
    (ptsToUninit (ab 0) 29968 ∗
      ptsTo seedPtr dqSeed seed.toList ∗
      ptsToUninit outPtr 2400 ∗
      genKpRoData pl) ⊢
    arm64WpPromotedBlock (genKpEnvCtx pl) { tlsBase := 0#64 } ab onExit
      mlkemV5GenKp_l1 (keptAllocaPlan 29968)
      ((genKpV4Spec pl dqSeed seedPtr outPtr seed).post [.int .w64 seedPtr, .int .w64 outPtr])
      ((genKpV4Spec pl dqSeed seedPtr outPtr seed).post [.int .w64 seedPtr, .int .w64 outPtr])
      0 [.int .w64 seedPtr, .int .w64 outPtr] [] := by
  let env := genKpEnvCtx pl
  let ab0 := ab 0
  let zetaBase := pl.atomAddr zetaAtom.id
  let sigma := ((sha3_512List (seed.toList.take 32 ++ [3#8])).drop 32).take 32
  have hSigLen : sigma.length = 32 := by
    simp [sigma, sha3_512List_length]
  let sampleRo :=
    ptsTo (env.symAddr 3) .discarded keccakRcAtom.bytes ∗
    ptsTo (env.symAddr 4) .discarded cst16_offbe0Atom.bytes ∗
    ptsTo (env.symAddr 5) .discarded cst16_offc00Atom.bytes ∗
    ptsTo (env.symAddr 6) .discarded cst16_offc10Atom.bytes ∗
    ptsTo (env.symAddr 7) .discarded cst16_offbf0Atom.bytes
  let F1 := ptsToUninit outPtr 2400 ∗ genKpNoiseSRodataSep env ∗
    ptsTo zetaBase .discarded zetaAtom.bytes
  unfold genKpRoData
  -- Phase 1 (`b0 -> b146`): `SHA3-512(d‖3)` + 3×3 `SampleNTT` matrix `A`
  refine Entails.trans (by dsimp only [env, F1, zetaBase]; sep_perm)
    (genKpV5_sample_ok (envCtx := env) (cfg := { tlsBase := 0#64 }) (ab := ab)
      (dqSeed := dqSeed) (seedPtr := seedPtr) (outPtr := outPtr) (seed := seed)
      (F := F1)
      (genKp_sample_calls_ok pl) habAlign hab hSeedBnd hTerm
      fun stack1 aMat hS1 => ?_)
  -- Phase 2 (`b146 -> b176`): `sHat[0..2] = NTT(CBD2(PRF(sigma, 0..2)))` + CBD2 constants spill
  dsimp only [b146Args]
  let F2 := ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400 ∗ sampleRo
  refine Entails.trans (by dsimp only [F1, F2, sampleRo, ab0]; sep_perm)
    (genKpV5_noiseS_ok (envCtx := env) (cfg := { tlsBase := 0#64 }) (ab := ab)
      (base := ab0) (zetaBase := zetaBase) (sigma := sigma) (stack0 := stack1)
      (regs := []) (F := F2)
      (genKp_noiseS_calls_ok pl) rfl hab rfl rfl hS1.len hSigLen hS1.sigma_eq hS1.sHatPtr_eq
      fun stack2 sHat hLen2 hSHat2 hSHatSpec hSigCopy2 hCbd2 hPres2 => ?_)
  -- Phase 3 (`b176 -> b205`): `eHat[0..2] = NTT(CBD2(PRF(sigma, 3..5)))`
  let F3 := genKpNoiseSRodataSep env ∗ F2
  refine Entails.trans (by dsimp only [F3]; sep_perm)
    (genKpV5_noiseE_ok (envCtx := env) (cfg := { tlsBase := 0#64 }) (ab := ab)
      (base := ab0) (zetaBase := zetaBase) (sigma := sigma) (stack0 := stack2)
      (regs := []) (F := F3)
      (genKp_noiseE_calls_ok pl) rfl hab hLen2 hSigLen hSigCopy2 hCbd2
      fun stack3 eHat hLen3 hPres3 hEHat3 hEHatSpec => ?_)
  -- Preserve `stack1`/`stack2` slices across `noiseSWritten` & `noiseEWritten` into `stack3`
  have hPres13 : ∀ off len, off + len ≤ 29968 →
      (∀ i, off ≤ i → i < off + len → ¬ noiseSWritten i ∧ ¬ noiseEWritten i) →
      (stack3.drop off).take len = (stack1.drop off).take len := by
    intro off len hBnd hDisj
    refine drop_take_eq_of_getElem? fun i hi1 hi2 => ?_
    obtain ⟨hNS, hNE⟩ := hDisj i hi1 hi2
    exact (hPres3 i (by omega) hNE).trans (hPres2 i hNS)
  have hRho3 : (stack3.drop 0).take 32 = (sha3_512List (seed.toList.take 32 ++ [3#8])).take 32 := by
    rw [hPres13 0 32 (by decide) (fun i _ _ =>
      ⟨fun h => by unfold noiseSWritten at h; omega, fun h => by unfold noiseEWritten at h; omega⟩),
      hS1.rho_eq]
  have hSeedP3 : (stack3.drop 40).take 8 = leBytes64 seedPtr := by
    rw [hPres13 40 8 (by decide) (fun i _ _ =>
      ⟨fun h => by unfold noiseSWritten at h; omega, fun h => by unfold noiseEWritten at h; omega⟩),
      hS1.seedPtr_eq]
  have hOutP3 : (stack3.drop 48).take 8 = leBytes64 outPtr := by
    rw [hPres13 48 8 (by decide) (fun i _ _ =>
      ⟨fun h => by unfold noiseSWritten at h; omega, fun h => by unfold noiseEWritten at h; omega⟩),
      hS1.outPtr_eq]
  have hAPtr3 : (stack3.drop 56).take 8 = leBytes64 (ab0 + 0x0ed0#64) := by
    rw [hPres13 56 8 (by decide) (fun i _ _ =>
      ⟨fun h => by unfold noiseSWritten at h; omega, fun h => by unfold noiseEWritten at h; omega⟩),
      hS1.aPtr_eq]
  have hA3 : ∀ r c : Fin 3,
      (stack3.drop (0x0ed0 + 1536 * r.1 + 512 * c.1)).take 512 =
        FromSeedDefs.poly16VecBytes (aMat r c) := by
    intro r c
    rw [hPres13 (0x0ed0 + 1536 * r.1 + 512 * c.1) 512 (by omega) (fun i _ _ =>
      ⟨fun h => by unfold noiseSWritten at h; omega, fun h => by unfold noiseEWritten at h; omega⟩),
      hS1.aMat_eq r c]
  have hS3 : ∀ c : Fin 3,
      (stack3.drop (0x2110 + 512 * c.1)).take 512 = FromSeedDefs.poly16VecBytes (sHat c) := by
    intro c
    rw [drop_take_eq_of_getElem? fun i hi1 hi2 =>
      hPres3 i (by omega) (fun h => by unfold noiseEWritten at h; omega), hSHat2 c]
  -- Phase 4 (`b205 -> b239 ret`): `tHat = A◦sHat + eHat`, transpose `A`, encode, `SHA3-256`, reclaim
  let F4 := genKpNoiseSRodataSep env ∗ sampleRo
  refine Entails.trans (by dsimp only [F3, F2, F4]; sep_perm)
    (genKpV5_dotSer_ok (envCtx := env) (cfg := { tlsBase := 0#64 }) (ab := ab)
      (dqSeed := dqSeed) (base := ab0) (zetaBase := zetaBase)
      (seedPtr := seedPtr) (outPtr := outPtr) (seed := seed)
      (aMat := aMat) (sHat := sHat) (eHat := eHat)
      (stack0 := stack3) (regs := []) (F := F4)
      (genKp_dotSer_calls_ok pl) rfl habAlign hab hOutBnd rfl
      hLen3 hRho3 hSeedP3 hOutP3 hAPtr3 hA3 hS3 hEHat3
      hS1.aMat_spec hSHatSpec hEHatSpec ?_)
  dsimp only [genKpV4Spec]
  sep_cancel

private theorem generate_keypair_compressed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl)
    (dqSeed : Dfrac) (seedPtr outPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) (hterm : Mlkem768FromSeedTerminates seed) :
    AbiCallOk onExit (pl.atomAddr generateKeypairAtom.id)
      (FromSeedLoadedCtx pl) (generateKeypairCompressedSpec dqSeed seedPtr outPtr seed) := by
  let v4Spec := genKpV4Spec pl dqSeed seedPtr outPtr seed
  have hOk : AbiCallOk onExit (pl.atomAddr generateKeypairAtom.id) (FromSeedLoadedCtx pl)
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec mlkemV5GenKp_cc 31264 v4Spec) .sysv := by
    refine abiCallOk_of_funcIR_promoted_noTpidrWith checkMem2Reg_genKp
      (genKp_lowerSound hpl) v4Spec fun args ab hAbLayout hAbB => ?_
    dsimp only [v4Spec, genKpV4Spec]
    rw [planKeptRes_genKpPlan ab]
    have hab : (ab 0).toNat + 29968 ≤ 2 ^ 64 := hAbB 0 { size := 29968, align := 16 } rfl
    have habAlign : (ab 0).toNat % 16 = 0 := frameChunksAbLayout_genKp_align hAbLayout
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hArgs, hSeedBnd, hOutBnd, hTerm⟩ => ?_
    subst hArgs
    refine Entails.trans (by sep_perm)
      (genKp_v5_body hab habAlign hSeedBnd hOutBnd hTerm)
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  dsimp only [generateKeypairCompressedSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = seedPtr ∧ rb.x1 = outPtr⌝ ∗
      (ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400 ∗
        FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_
  have hSeedNe : seed.toList ≠ [] := by
    intro h; have := congrArg List.length h; simp at this
  refine Reaches_ptsTo_va_bound hSeedNe fun hSeedVa => ?_
  have hSeedBnd : seedPtr.toNat + 64 ≤ 2 ^ 64 := by
    have hLen : seed.toList.length = 64 := seed.2
    rw [hLen] at hSeedVa
    exact Nat.le_trans hSeedVa (by decide : USER_VA_LIMIT ≤ 2 ^ 64)
  refine Reaches.mono_pre
    (P' := ptsToUninit outPtr 2400 ∗
      (ptsTo seedPtr dqSeed seed.toList ∗ FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap))
    (by sep_perm) ?_
  refine Reaches_ptsToUninit_va_bound (by decide) fun hOutVa => ?_
  have hOutBnd : outPtr.toNat + 2400 ≤ 2 ^ 64 :=
    Nat.le_trans hOutVa (by decide : USER_VA_LIMIT ≤ 2 ^ 64)
  refine Reaches.conseq ?_
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
        dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, genKpV4Spec]
        exact Entails.rfl)))))
    (hOk rb cap hsp hcap)
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, genKpV4Spec,
    readCallConvArgs, mlkemV5GenKp_cc]
  have hctxRo : FromSeedLoadedCtx pl ⊢ FromSeedLoadedCtx pl ∗ genKpRoData pl :=
    dup_ctx_roData (fromSeedLoadedCtx_roData pl)
  refine Entails.trans
    (by sep_perm : _ ⊢ FromSeedLoadedCtx pl ∗
      (regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit outPtr 2400)) ?_
  refine Entails.trans (sepConj_mono_left _ hctxRo) ?_
  have hPure :
      List.map (ProofLib.Arm64.V4.Arm64Loc.readMachineRegs rb) [.x0, .x1] =
        [Val.int .w64 seedPtr, Val.int .w64 outPtr] ∧
      seedPtr.toNat + 64 ≤ 2 ^ 64 ∧ outPtr.toNat + 2400 ≤ 2 ^ 64 ∧
      Mlkem768FromSeedTerminates seed :=
    ⟨by change [Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _; rw [hx0, hx1],
     hSeedBnd, hOutBnd, hterm⟩
  refine Entails.trans (pure_sepConj_intro_left hPure Entails.rfl) ?_
  sep_perm

/-! ## 2. Outer 24-Instruction `from_seed` Wrapper & Public Theorems -/

/-- End-to-end terminating `AbiCallOk` on `fromSeedAtom` (`0-sorry`). -/
theorem mlkem_from_seed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl)
    (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) (hterm : Mlkem768FromSeedTerminates seed) :
    AbiCallOk onExit (pl.atomAddr FromSeedDefs.fromSeedAtom.id)
      (FromSeedLoadedCtx pl) (mlkemFromSeedSpec dqSeed sretPtr seedPtr seed) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [mlkemFromSeedSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x8 = sretPtr ∧ rb0.x0 = seedPtr⌝ ∗
      (ptsToUninit sretPtr 2400 ∗ FromSeedLoadedCtx pl ∗ regsOwn rb0 ∗
        StackBelow rb0.sp 33712 ∗ ptsTo seedPtr dqSeed seed.toList))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx8, hx0⟩ => ?_
  refine Reaches_ptsToUninit_va_bound (by decide) fun hSretVa => ?_
  have hSretBnd : sretPtr.toNat + 2400 ≤ 2 ^ 64 :=
    Nat.le_trans hSretVa (by decide : USER_VA_LIMIT ≤ 2 ^ 64)
  have hCtxCode : FromSeedLoadedCtx pl ⊢
      FromSeedLoadedCtx pl ∗ AtomSep.ObjLink.CodeAtomLoaded fromSeedAtom pl :=
    dup_ctx_roData (ctx_fromSeed pl)
  have hCtxMemset : FromSeedLoadedCtx pl ⊢
      FromSeedLoadedCtx pl ∗ AtomSep.ObjLink.CodeAtomLoaded memsetAtom pl :=
    dup_ctx_roData (ctx_memset pl)
  have hCtxMemcpy : FromSeedLoadedCtx pl ⊢
      FromSeedLoadedCtx pl ∗ AtomSep.ObjLink.CodeAtomLoaded memcpyAtom pl :=
    dup_ctx_roData (ctx_memcpy pl)
  refine Reaches.mono_pre
    (P' := FromSeedLoadedCtx pl ∗
      (ptsToUninit sretPtr 2400 ∗ regsOwn rb0 ∗ StackBelow rb0.sp 33712 ∗
        ptsTo seedPtr dqSeed seed.toList))
    (by sep_perm) ?_
  refine Reaches.mono_pre (P' := (FromSeedLoadedCtx pl ∗
      AtomSep.ObjLink.CodeAtomLoaded fromSeedAtom pl ∗
      AtomSep.ObjLink.CodeAtomLoaded memsetAtom pl ∗
      AtomSep.ObjLink.CodeAtomLoaded memcpyAtom pl) ∗ _)
    (sepConj_mono_left _ (Entails.trans hCtxCode
      (Entails.trans (sepConj_mono_left _ hCtxMemset)
        (Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hCtxMemcpy)) (by sep_perm))))) ?_
  sym_stack_alloc 2448
  stack_frame split (rb0.sp - 2448#64) [8, 2392, 16, 8, 8, 16]
  sym_steps to 0x2c
  -- Convert `[rb0.sp - 2448#64 .. +8)` written by `str xzr, [sp]` back to uninit and merge to 2400 B
  have hZeroToUninit :
      (ptsTo (rb0.sp - 2448#64) .full (leBytes64 0#64) ∗
        ptsToUninit (rb0.sp - 2448#64 + 8#64) 2392) ⊢
      |==> ptsToUninit (rb0.sp - 2448#64) 2400 := by
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full (rb0.sp - 2448#64) (leBytes64 0#64))) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
    have hEq : ptsToUninit (rb0.sp - 2448#64) 2400 =
        (ptsToUninit (rb0.sp - 2448#64) 8 ∗ ptsToUninit (rb0.sp - 2448#64 + 8#64) 2392) :=
      ptsToUninit_add (addr := rb0.sp - 2448#64) (m := 8) (n := 2392) (by decide)
    rw [hEq]; exact Entails.rfl
  sym_bupd hZeroToUninit
  have hSpEq : rb0.sp - 48#64 - 2400#64 = rb0.sp - 2448#64 := by bv_solve
  rw [hSpEq]
  -- Call 1: `memset(rb0.sp - 2448#64, 0, 2400)`
  have _hven2c := hpl.ven_wrap_002c
  have _hven38 := hpl.ven_wrap_0038
  have _hven48 := hpl.ven_wrap_0048
  have _hBufBnd : (rb0.sp - 2448#64).toNat + 2400 ≤ 2 ^ 64 := by bv_solve
  have _hX8Bnd : rb0.x8.toNat + 2400 ≤ 2 ^ 64 := by rw [hx8]; exact hSretBnd
  sym_call (memset_uninit_sym_ok (onExit := onExit) hpl.sym_memset)
  -- Convert zeroed 2400 B stack buffer to `ptsToUninit` for `generate_keypair_compressed`
  have hZero2400ToUninit :
      ptsTo (rb0.sp - 2448#64) .full (List.replicate 2400 0#8) ⊢
      |==> ptsToUninit (rb0.sp - 2448#64) 2400 := by
    have hL : (List.replicate 2400 (0#8 : BitVec 8)).length = 2400 := List.length_replicate
    have hU := ptsTo_uninit_of_full (rb0.sp - 2448#64) (List.replicate 2400 0#8)
    rw [hL] at hU
    exact hU
  sym_bupd hZero2400ToUninit
  sym_steps to 0x38
  -- Call 2: `generate_keypair_compressed(seedPtr, rb0.sp - 2448#64)`
  sym_call (generate_keypair_compressed_ok (onExit := onExit) hpl dqSeed seedPtr (rb0.sp - 2448#64) seed hterm)
  sym_steps to 0x48
  rw [hx8]
  -- Call 3: `memcpy(sretPtr, rb0.sp - 2448#64, 2400)`
  have hKpLen : (mlkem768Incremental.keyPair seed).toList.length = 2400 :=
    (mlkem768Incremental.keyPair seed).2
  sym_call (memcpy_uninit_sym_ok (onExit := onExit) .full (mlkem768Incremental.keyPair seed).toList hpl.sym_memcpy)
  -- Epilogue + reclaim stack frame
  sym_steps to 0x5c
  have hKpToUninit :
      ptsTo (rb0.sp - 2448#64) .full (mlkem768Incremental.keyPair seed).toList ⊢
      |==> ptsToUninit (rb0.sp - 2448#64) 2400 := by
    have hU := ptsTo_uninit_of_full (rb0.sp - 2448#64) (mlkem768Incremental.keyPair seed).toList
    rw [hKpLen] at hU
    exact hU
  sym_bupd hKpToUninit
  stack_frame join (rb0.sp - 2448#64)
  sym_stack_free
  sym_ret

/-- End-to-end terminating `AbiCallOk` at `pl.symAddr mlkemFromSeedSym` (`0-sorry`). -/
theorem mlkem_from_seed_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl)
    (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) (hterm : Mlkem768FromSeedTerminates seed) :
    AbiCallOk onExit (pl.symAddr mlkemFromSeedSym)
      (FromSeedLoadedCtx pl) (mlkemFromSeedSpec dqSeed sretPtr seedPtr seed) := by
  rw [hpl.sym_from_seed]
  exact mlkem_from_seed_atom_ok hpl dqSeed sretPtr seedPtr seed hterm

attribute [local irreducible] mlkem768Incremental in
/-- Caller-aligned `AbiCallOk` at `pl.symAddr mlkemFromSeedSym` for any `ctx ⊢ FromSeedLoadedCtx pl`
and `33712 ≤ stackNeed` (`rfl`-matching `Cli.SpqrSendExtDeps.mlkemFromSeedCallSpec mlkem768Incremental`). -/
theorem mlkem_from_seed_call_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (hpl : FromSeedPlacement pl) (hctx : ctx ⊢ FromSeedLoadedCtx pl)
    (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat)
    (hstack : 33712 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr mlkemFromSeedSym) ctx
      (mlkemFromSeedCallSpec mlkem768Incremental seedPtr sretPtr dqSeed seed stackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [mlkemFromSeedCallSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = seedPtr ∧ rb.x8 = sretPtr ∧
        Mlkem768FromSeedTerminates seed ∧
        seedPtr.toNat + 64 ≤ 2 ^ 64 ∧
        sretPtr.toNat + 2400 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx8, hterm, _, _⟩ => ?_
  have hok := AbiCallOk.mono_ctx hctx
    (mlkem_from_seed_sym_ok (onExit := onExit) hpl dqSeed sretPtr seedPtr seed hterm)
  refine Reaches.conseq ?_ (fun _ => ?_) (hok rb stackNeed hsp hstack)
  · dsimp only [mlkemFromSeedSpec]
    exact Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (AtomSep.pure_sepConj_intro_left ⟨hx8, hx0⟩ Entails.rfl))))
  · refine sepConj_mono_right _ (sepExists_mono fun _ => ?_)
    dsimp only [mlkemFromSeedSpec]
    exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTop
