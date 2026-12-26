/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Select -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.CryptoAtoms
import GeneratedLean.VDec.MlKemV5Decaps768Decomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps
import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5CpaDec
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5HashDeser
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5Sample
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5ReencNoise
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5ReencU
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5ReencV

/-!
# ML-KEM-768 `decapsulate_compressed_key` Top-Level Composition (`Decaps768Top`)

Composes the 6 ProofLib V5 phases (`Decaps768V5CpaDec`, `Decaps768V5HashDeser`,
`Decaps768V5Sample`, `Decaps768V5ReencNoise`, `Decaps768V5ReencU`, `Decaps768V5ReencV`) of
`decapsulateNeonAtom` via `mlkemV5Decaps768_lowerSoundWith_liveVeneers` and the V5 wrapper
`Decaps768Select.decapsulate_wrapper_ok` (`decapsulateWrapperAtom`, `mlkemDecapsSym`) for
`LibsignalBinary`.

Exports both:
- `decapsulate_neon_ok`: terminating `AbiCallOk` on `decapsulateNeonAtom`.
- `mlkem768_decapsulate_term_atom_ok` & `mlkem768_decapsulate_term_sym_ok`: terminating `AbiCallOk`
  on `decapsulateWrapperAtom` / `pl.symAddr mlkemDecapsSym` under `Mlkem768DecapsTerminates dkVec`.
- `mlkem768_decapsulate_reaches_stuck` & `mlkem768_decapsulate_sym_ok`: unconditional
  `SampleNttExcuseCtx`-backed `AbiCallOk` at `pl.symAddr mlkemDecapsSym` (`rfl`-matching
  `Spqr.ChunkedRecvDeps.mlKemDecapsCallSpec mlkem768Incremental`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Top

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails ExecAt MachineRegs Reaches SepPersistent SepProp StackBelow
  emp pers_dup pers_elim pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo ptsToUninit ptsTo_uninit_of_full regsOwn bupd_intro bupd_frame_l bupd_sepConj bupd_mono
  sepConj_comm sepConj_elim_left sepConj_elim_right sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_mono sepForall_elim sepImp_elim
)
open AtomSep.ABI.V2 (CallSig FnSpecAt fnSpecAt_of_abiCallOk)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement ObjDataAtom RODataAtomLoaded roDataAtomLoaded_noRelocs)
open VerifiedLibraries.MuslRust (memcpyAtom memsetSpec memcpyUninitSpec)
open GeneratedLean.VDec.MlKemV5Decaps768Decomp (
  mlkemV5Decaps768_cc mlkemV5Decaps768_ccEntries mlkemV5Decaps768_ccTable
  mlkemV5Decaps768_hints mlkemV5Decaps768_l1 mlkemV5Decaps768_lowerSoundWith_liveVeneers
)
open ProofLib.V4 (SymId AllocaId CallConv Val V4CallSpec V4Fn)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64CallCfg arm64V4Arch AtomLiveVeneersLoaded
  atomLiveVeneersLoaded_of_relocs readCallConvArgs readCallConvRets callConvToCallSig?
  Arm64AbiLowerSoundTermNoTpidrWith FrameChunksAbLayout frameChunksAb frameChunkAllocaOffAux
  abiCallOk_of_abiLowerSoundTermNoTpidrWith
)
open ProofLib.Core.V5 (
  Mem2RegPlan checkMem2Reg initRegs planKeptRes boundedAllocas wpFnTerm_of_wpPromotedBlock instBufRawLeEmpty
)
open ProofLib.Arm64.V5 (arm64WpPromotedBlock AllocaBounds allocaRes_extract_bounds boundedAllocas_eq_allocaRes)
open CryptoGames.MLKEM (
  Kyber1024EncapsTerminates Kyber1024DecapsTerminates
  Mlkem768FromSeedTerminates Mlkem768Encaps1Terminates Mlkem768DecapsTerminates
)
open LibsignalBinary.Generated.Crypto (
  cst8_off18Atom cst8_off20Atom cst8_off28Atom cst8_off30Atom
  libcrux_ml_kem_cst16_off3c0Atom libcrux_ml_kem_cst16_off3d0Atom libcrux_ml_kem_cst16_off3e0Atom
  libcrux_ml_kem_cst16_off3f0Atom libcrux_ml_kem_cst16_off400Atom libcrux_ml_kem_cst16_off410Atom
  libcrux_ml_kem_cst16_off420Atom libcrux_ml_kem_cst16_off430Atom libcrux_ml_kem_cst16_off440Atom
  libcrux_ml_kem_cst16_off450Atom libcrux_ml_kem_cst16_off460Atom libcrux_ml_kem_cst16_off470Atom
  libcrux_ml_kem_cst16_off480Atom libcrux_ml_kem_cst16_off490Atom libcrux_ml_kem_cst16_off4a0Atom
  libcrux_ml_kem_cst16_off4b0Atom libcrux_ml_kem_cst16_off4c0Atom libcrux_ml_kem_cst16_off4d0Atom
  libcrux_ml_kem_cst16_off4e0Atom libcrux_ml_kem_cst16_off4f0Atom libcrux_ml_kem_cst16_off500Atom
  libcrux_ml_kem_cst16_off510Atom libcrux_ml_kem_cst16_off520Atom libcrux_ml_kem_cst16_off530Atom
  libcrux_ml_kem_cst16_off540Atom libcrux_ml_kem_cst16_off550Atom libcrux_ml_kem_cst16_off560Atom
  libcrux_ml_kem_cst16_off570Atom libcrux_ml_kem_cst16_off580Atom libcrux_ml_kem_cst16_off590Atom
  libcrux_ml_kem_cst16_off5a0Atom libcrux_ml_kem_cst16_off5b0Atom libcrux_ml_kem_cst16_off5c0Atom
  libcrux_ml_kem_cst16_off5d0Atom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_512List shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 zeroPoly byteDecodeRaw byteDecodeMod polyAdd polyNtt polyInvNtt
  compressAndEncode decodeAndDecompress samplePolyCbd2 sampleVecCbd2
  sampleNtt sampleMatrixWith vecDotNtt indCpaDecrypt mlkem768Incremental
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_512List_length shake256List_length compressAndEncode_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (Mlkem768DecapsTerminates_matrix)
open LibsignalBinary.Proofs.Crypto.Spec (
  kyberEncapsSym kyberDecapsSym mlkemFromSeedSym mlkemEncaps1Sym mlkemDecapsSym
)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps (compareCiphertextsSelectSharedSecretSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (
  deserialize4Sym deserialize4Spec deserialize4Out_eq_chunk
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  KeccakNeonLoadedCtx keccak2_72_06Atom keccak2_136_1fAtom keccakRcAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccak2_72_06SingleSpec keccak2_136_1fSpec keccak2_136_1fSingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (memcpyFullV4Spec fnSpecAt_memcpy_v4)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (keptAllocaPlan)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateWrapperAtom decapsulateNeonAtom zetasAtom decapsNeonCallOffs
  Decaps768Placement Decaps768LoadedCtx Decaps768RodataCtx
  Decaps768Rodata8Ctx Decaps768RodataMisc16Ctx Decaps768RodataCbdCtx
  decapsCtx_memset_ok decapsCtx_memcpy_uninit_ok decapsCtx_deserialize4_ok
  decapsCtx_keccak2_72_06_single_ok decapsCtx_keccak2_136_1f_ok
  decapsCtx_keccak2_136_1f_single_ok decapsCtx_compare_select_ok
  poly16ToBytes poly16ToBytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5CpaDec (
  decaps768CpaDecMsg decaps768MemcpyUninitV4Spec decaps768MemsetFullV4Spec
  decaps768Deserialize4V4Spec Decaps768CpaDecCallsOk Decaps768CpaDecSymsOk
  Decaps768CpaDecRoMem Decaps768CpaDecStack decaps768V5_keptPlan_valid decaps768V5_cpaDec_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5HashDeser (
  decaps768Keccak72_06SingleFullV4Spec Decaps768HashDeserCallsOk hashDeserWritten decaps768V5_hashDeser_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5Sample (
  Decaps768SampleCallsOk decaps768SampleRodataSep sampleWritten decaps768V5_sample_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5ReencNoise (
  reencNoiseKeccak136_1fFullV4Spec reencNoiseKeccak136_1fSingleFullV4Spec
  Decaps768ReencNoiseCallsOk decaps768ReencNoiseRodataSep reencNoiseWritten
  reencNoiseRHat reencNoiseE1 reencNoiseE2 reencNoisePoly_spec decaps768V5_reencNoise_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5ReencU (
  Decaps768ReencUCallsOk reencUWritten decaps768V5_reencU_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5ReencV (
  decaps768CtSelectV4Spec Decaps768ReencVCallsOk decaps768V5_reencV_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Select (
  mlkem768Decaps_pipeline_eq decapsulate_wrapper_ok
  mlKemDecapsNeonSpec mlKemDecapsCallSpec mlKemDecapsCallSpec_frameX16 mlKemDecapsCallSpec_frameX30
)

export LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Select (
  mlKemDecapsNeonSpec mlKemDecapsCallSpec mlKemDecapsCallSpec_frameX16 mlKemDecapsCallSpec_frameX30
)

/-! ## 1. `SampleNTT` Excuse Token (`rfl`-Aligned with `Cli.ExtDepsPlacement`) & Bridge Lemmas -/

/-- Separation-logic witness at `pc'` that execution has arrived at one of the 5 `libcrux_ml_kem`
    `SampleNTT` entry points on a non-terminating input (`rfl`-identical to
    `Cli.ExtDepsPlacement.SampleNttStuckPost` and `Kyber1024.SampleNttStuckPost`). -/
@[expose] def SampleNttStuckPost (pl : LinkPlacement) (pc' : BitVec 64) : SepProp :=
  ∃ₛ (rb : MachineRegs) (dq : Dfrac) (bs : List (BitVec 8)) (R : SepProp),
    ⌜(pc' = pl.symAddr kyberEncapsSym ∧
        bs.length = 1568 ∧ ¬ Kyber1024EncapsTerminates bs) ∨
      (pc' = pl.symAddr kyberDecapsSym ∧
        bs.length = 3168 ∧ ¬ Kyber1024DecapsTerminates bs) ∨
      (pc' = pl.symAddr mlkemFromSeedSym ∧
        ∃ h : bs.length = 64, ¬ Mlkem768FromSeedTerminates ⟨bs, h⟩) ∨
      (pc' = pl.symAddr mlkemEncaps1Sym ∧
        bs.length = rb.x1.toNat ∧ ¬ Mlkem768Encaps1Terminates bs) ∨
      (pc' = pl.symAddr mlkemDecapsSym ∧
        ∃ h : bs.length = 2400, ¬ Mlkem768DecapsTerminates ⟨bs, h⟩)⌝ ∗
    regsOwn rb ∗
    ptsTo rb.x0 dq bs ∗
    R

/-- Persistent continuation token discharging any `¬ *Terminates` branch at a `SampleNTT` entry
    (`rfl`-identical to `Cli.ExtDepsPlacement.SampleNttExcuseCtx` and `Kyber1024.SampleNttExcuseCtx`). -/
@[expose] def SampleNttExcuseCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) : SepProp :=
  AtomSep.pers (∀ₛ pc', SampleNttStuckPost pl pc' -∗ ExecAt onExit pc')

instance instSepPersistentSampleNttExcuseCtx (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) : SepPersistent (SampleNttExcuseCtx onExit pl) := by
  unfold SampleNttExcuseCtx; infer_instance

/-- Discharges `Reaches onExit pc P post` when `P` splits into
    `SampleNttExcuseCtx onExit pl ∗ SampleNttStuckPost pl pc ∗ R`. -/
theorem reaches_of_sampleNttStuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hsplit : P ⊢ (SampleNttExcuseCtx onExit pl ∗ SampleNttStuckPost pl pc) ∗ R) :
    Reaches onExit pc P post := by
  refine Reaches.of_execAt post (Entails.trans hsplit (ExecAt.frame_drop R ?_))
  unfold SampleNttExcuseCtx
  exact sepImp_elim
    (Entails.trans (pers_elim _)
      (sepForall_elim (fun pc' => SampleNttStuckPost pl pc' -∗ ExecAt onExit pc') pc))

/-! ## 2. ProofLib V5 Lowering & 6-Phase Composition (`decapsulateNeonAtom`) -/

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

private theorem fnSpecAt_of_false_pre {onExit : ProcessOutcome → Prop}
    {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {sig : CallSig} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hFlavor : sig.flavor = .sysv)
    (hPre : ∀ rb, v4Spec.pre (readCallConvArgs cc rb) ⊢ ⌜False⌝) :
    ctx ⊢ FnSpecAt onExit addr (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig v4Spec) := by
  refine fnSpecAt_of_abiCallOk ?_
  have hF : (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig v4Spec).sig.flavor = .sysv := hFlavor
  rw [hF, ProofLib.Arm64.V4.V4CallSpec.toCallSpec_toAbiSpec_eq hSig, AbiCallOk.def_iff]
  intro rb cap _ _
  refine Reaches.mono_pre (P' := ⌜False⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) ?_ ?_
  · exact Entails.trans
      (by dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec]; sep_perm :
        _ ⊢ v4Spec.pre (readCallConvArgs cc rb) ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap))
      (sepConj_mono_left _ (hPre rb))
  · exact Reaches.pure_left False.elim

private theorem planKeptRes_decaps768Plan (ab : AllocaId → BitVec 64) :
    planKeptRes arm64V4Arch.logic mlkemV5Decaps768_l1.allocas (keptAllocaPlan 25792) ab =
      ptsToUninit (ab 0) 25792 := by
  have hPart : ProofLib.Core.V5.allSlotPartitions mlkemV5Decaps768_l1.allocas (keptAllocaPlan 25792) =
      [(0, [.kept 0 0 25792])] := rfl
  rw [planKeptRes, hPart]
  simp [ProofLib.Core.V5.slotKeptRes, AtomSep.sepConj_emp]

private theorem frameChunksAbLayout_decaps768_align {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout mlkemV5Decaps768_hints.frameSize mlkemV5Decaps768_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases h with ⟨sp0, hsp0, rfl⟩
  have hoff : frameChunkAllocaOffAux (-(mlkemV5Decaps768_hints.frameSize : Int)) 0
      mlkemV5Decaps768_hints.chunks = some (-25952) := rfl
  have hab0 : frameChunksAb sp0 mlkemV5Decaps768_hints.frameSize mlkemV5Decaps768_hints.chunks 0 =
      sp0 + ProofLib.V4.L1.intToBv64 (-25952) := by
    simp only [frameChunksAb, hoff, Option.getD_some]
  rw [hab0]
  have hc : (ProofLib.V4.L1.intToBv64 (-25952)).toNat = 2 ^ 64 - 25952 := by decide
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

private theorem drop_take_subslice_of_eq {l₁ l₂ : List (BitVec 8)} {off₁ off₂ len subOff subLen : Nat}
    (hEq : (l₁.drop off₁).take len = (l₂.drop off₂).take len)
    (hSub : subOff + subLen ≤ len) :
    (l₁.drop (off₁ + subOff)).take subLen = (l₂.drop (off₂ + subOff)).take subLen := by
  have hL : (((l₁.drop off₁).take len).drop subOff).take subLen = (l₁.drop (off₁ + subOff)).take subLen := by
    rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega), Nat.add_comm]
  have hR : (((l₂.drop off₂).take len).drop subOff).take subLen = (l₂.drop (off₂ + subOff)).take subLen := by
    rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega), Nat.add_comm]
  rw [← hL, ← hR, hEq]

private theorem ctx_dup_right {ctx A : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) : ctx ⊢ ctx ∗ A := by
  conv_lhs => rw [pers_dup ctx]
  exact sepConj_mono_right ctx hA

private theorem ctx_sep_pair {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (ctx_dup_right hB) (sepConj_mono_left B hA)

/-! ### 2.1 Pure Algebraic & Slice Alignment Lemmas -/

private theorem array_ofFn3_eq {α : Type} (f : Fin 3 → α) :
    Array.ofFn f = #[f 0, f 1, f 2] := by
  ext i hi1 hi2
  · simp
  · simp only [Array.getElem_ofFn]
    have hi : i < 3 := by simpa using hi1
    rcases i with _ | _ | _ | i <;> first | rfl | omega

private theorem decaps768CpaDecMsg_eq_indCpaDecrypt {dkBs ct1Bs ct2Bs : List (BitVec 8)}
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128) :
    decaps768CpaDecMsg dkBs ct1Bs ct2Bs =
      indCpaDecrypt 3 10 4 (dkBs.take 1152) (ct1Bs ++ ct2Bs) := by
  unfold decaps768CpaDecMsg indCpaDecrypt; dsimp only
  have hTakeDrop : ∀ off len, off + len ≤ 1152 →
      ((dkBs.take 1152).drop off).take len = (dkBs.drop off).take len := fun off len h => by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hCt1Slice : ∀ off len, off + len ≤ 960 →
      ((ct1Bs ++ ct2Bs).drop off).take len = (ct1Bs.drop off).take len := fun off len h => by
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hct1]; omega)]
  have hCt2Slice : ((ct1Bs ++ ct2Bs).drop 960).take 128 = ct2Bs := by
    rw [List.drop_append_of_le_length (by omega), show (960 : Nat) = ct1Bs.length from hct1.symm,
      List.drop_length, List.nil_append, List.take_of_length_le (by omega)]
  have hS :
      (Array.ofFn (n := 3) fun ⟨i, _⟩ => byteDecodeMod 12 (((dkBs.take 1152).drop (384 * i)).take 384)) =
        #[byteDecodeMod 12 ((dkBs.drop 0).take 384),
          byteDecodeMod 12 ((dkBs.drop 384).take 384),
          byteDecodeMod 12 ((dkBs.drop 768).take 384)] := by
    rw [array_ofFn3_eq]
    dsimp only [Fin.val_zero, Fin.val_one]
    rw [hTakeDrop 0 384 (by decide), hTakeDrop 384 384 (by decide), hTakeDrop 768 384 (by decide)]
  have hU :
      (Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        polyNtt (decodeAndDecompress 10 (((ct1Bs ++ ct2Bs).drop (i * 320)).take 320))) =
        #[polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 0).take 320)),
          polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 320).take 320)),
          polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 640).take 320))] := by
    rw [array_ofFn3_eq]
    dsimp only [Fin.val_zero, Fin.val_one]
    rw [hCt1Slice 0 320 (by decide), hCt1Slice 320 320 (by decide), hCt1Slice 640 320 (by decide)]
  rw [hS, hU, hCt2Slice]

private theorem byteDecodeMod12_poly16_spec (bs : List (BitVec 8)) :
    let ft := byteDecodeMod 12 bs
    let t : Poly16 := ft.map (BitVec.ofNat 16 ·)
    PolyBounded16 4095 t ∧ PolyRepresents t ft := by
  intro ft t
  have hftSize : ft.size = 256 := by simp [ft, byteDecodeMod, byteDecodeRaw]
  have htSize : t.size = 256 := by simp [t, hftSize]
  have hftLt : ∀ i < 256, ft.getD i 0 < 3329 := by
    intro i hi
    have hRaw : (byteDecodeRaw 12 bs).size = 256 := by simp [byteDecodeRaw]
    rw [Array.getD_eq_getD_getElem?]
    simp only [ft, byteDecodeMod, Array.getElem?_map,
      Array.getElem?_eq_getElem (by omega : i < (byteDecodeRaw 12 bs).size),
      Option.map_some, Option.getD_some]
    exact Nat.mod_lt _ (by decide)
  have hToInt : ∀ i < 256, (t.getD i 0#16).toInt = (ft.getD i 0 : Int) := by
    intro i hi
    have hlt := hftLt i hi
    rw [Array.getD_eq_getD_getElem?] at hlt
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
    simp only [t, Array.getElem?_map, Array.getElem?_eq_getElem (by omega : i < ft.size),
      Option.map_some, Option.getD_some] at hlt ⊢
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨⟨htSize, fun i hi => by have := hftLt i hi; rw [hToInt i hi]; omega⟩,
    ⟨htSize, fun i hi => by rw [hToInt i hi]⟩⟩

private theorem sampleMatrix3_false_getD {rho : List (BitVec 8)} (hrho : rho.length = 32)
    (r c : Fin 3) :
    ((sampleMatrixWith sampleNtt 3 rho false).getD r.val #[]).getD c.val zeroPoly =
      sampleNtt (rho ++ [BitVec.ofNat 8 r.val, BitVec.ofNat 8 c.val]) := by
  unfold sampleMatrixWith
  rw [List.take_of_length_le (by omega), Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  simp [r.isLt, c.isLt]

private theorem sampleVecCbd2_getElem? {k ds : Nat} {coins : List (BitVec 8)}
    (hcoins : coins.length = 32) (i : Fin k) :
    (sampleVecCbd2 k coins ds)[i.val]? =
      some (samplePolyCbd2 (shake256List 128 (coins ++ [BitVec.ofNat 8 (ds + i.val)]))) := by
  unfold sampleVecCbd2
  dsimp only
  rw [List.take_of_length_le (by omega), Array.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true i.isLt)]

private theorem sampleVecCbd2_3_sHat_getD {coins : List (BitVec 8)} (hcoins : coins.length = 32)
    (i : Fin 3) :
    ((sampleVecCbd2 3 coins 0).map polyNtt).getD i.val zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [BitVec.ofNat 8 i.val]))) := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, sampleVecCbd2_getElem? hcoins i,
    Option.map_some, Option.getD_some, Nat.zero_add]

private theorem sampleVecCbd2_3_e1_getD {coins : List (BitVec 8)} (hcoins : coins.length = 32)
    (i : Fin 3) :
    (sampleVecCbd2 3 coins 3).getD i.val zeroPoly =
      samplePolyCbd2 (shake256List 128 (coins ++ [BitVec.ofNat 8 (3 + i.val)])) := by
  rw [Array.getD_eq_getD_getElem?, sampleVecCbd2_getElem? hcoins i, Option.getD_some]

/-! ### 2.2 Symbol Table, `Arm64EnvCtx`, & External Callee Wiring -/

private def decaps768DataAtomId : SymId → Option AtomSep.ObjLink.AtomId
  | 2  => some libcrux_ml_kem_cst16_off3c0Atom.id
  | 3  => some cst8_off18Atom.id
  | 4  => some cst8_off20Atom.id
  | 5  => some cst8_off28Atom.id
  | 6  => some cst8_off30Atom.id
  | 8  => some libcrux_ml_kem_cst16_off3d0Atom.id
  | 9  => some libcrux_ml_kem_cst16_off3e0Atom.id
  | 12 => some libcrux_ml_kem_cst16_off3f0Atom.id
  | 14 => some libcrux_ml_kem_cst16_off400Atom.id
  | 16 => some libcrux_ml_kem_cst16_off410Atom.id
  | 17 => some libcrux_ml_kem_cst16_off420Atom.id
  | 21 => some libcrux_ml_kem_cst16_off430Atom.id
  | 22 => some libcrux_ml_kem_cst16_off450Atom.id
  | 23 => some libcrux_ml_kem_cst16_off440Atom.id
  | 24 => some libcrux_ml_kem_cst16_off4a0Atom.id
  | 25 => some libcrux_ml_kem_cst16_off4e0Atom.id
  | 26 => some libcrux_ml_kem_cst16_off4f0Atom.id
  | 27 => some libcrux_ml_kem_cst16_off500Atom.id
  | 28 => some libcrux_ml_kem_cst16_off510Atom.id
  | 29 => some libcrux_ml_kem_cst16_off520Atom.id
  | 30 => some libcrux_ml_kem_cst16_off530Atom.id
  | 31 => some libcrux_ml_kem_cst16_off540Atom.id
  | 32 => some libcrux_ml_kem_cst16_off550Atom.id
  | 33 => some libcrux_ml_kem_cst16_off560Atom.id
  | 34 => some libcrux_ml_kem_cst16_off570Atom.id
  | 35 => some libcrux_ml_kem_cst16_off580Atom.id
  | 36 => some libcrux_ml_kem_cst16_off460Atom.id
  | 37 => some libcrux_ml_kem_cst16_off590Atom.id
  | 38 => some libcrux_ml_kem_cst16_off470Atom.id
  | 39 => some libcrux_ml_kem_cst16_off5a0Atom.id
  | 40 => some libcrux_ml_kem_cst16_off480Atom.id
  | 41 => some libcrux_ml_kem_cst16_off490Atom.id
  | 42 => some libcrux_ml_kem_cst16_off4b0Atom.id
  | 43 => some libcrux_ml_kem_cst16_off4c0Atom.id
  | 44 => some libcrux_ml_kem_cst16_off4d0Atom.id
  | 45 => some libcrux_ml_kem_cst16_off5b0Atom.id
  | 46 => some libcrux_ml_kem_cst16_off5c0Atom.id
  | 47 => some libcrux_ml_kem_cst16_off5d0Atom.id
  | _  => none

private def decaps768SymSpec : SymId → Option (AtomSep.ObjLink.AtomId × Int)
  | 7  => some (zetasAtom.id, 0)
  | 11 => some (zetasAtom.id, 134)
  | 13 => some (zetasAtom.id, 248)
  | 15 => some (zetasAtom.id, 124)
  | 20 => some (keccakRcAtom.id, 0)
  | _  => none

private def decaps768SymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match decaps768SymSpec s with
  | some (id, add) => if add == 0 then pl.atomAddr id else pl.atomAddr id + BitVec.ofInt 64 add
  | none =>
    match decaps768DataAtomId s with
    | some id => pl.atomAddr id
    | none =>
      match s with
      | 0  => pl.symAddr "memcpy"
      | 1  => pl.symAddr "memset"
      | 10 => pl.symAddr deserialize4Sym
      | 18 => pl.atomAddr keccak2_72_06Atom.id
      | 19 => pl.atomAddr keccak2_136_1fAtom.id
      | 48 => pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom.id
      | _  => 0#64

private def decaps768EnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := decaps768SymAddr pl
  callConvs := mlkemV5Decaps768_ccTable
  calls := fun sym ccId spec =>
    (sym = 0 ∧ ccId = 1 ∧
      ((∃ dq srcBs, spec = decaps768MemcpyUninitV4Spec 1 dq srcBs) ∨
       (∃ dstBs srcBs, spec = memcpyFullV4Spec 1 .full dstBs srcBs))) ∨
    (sym = 1 ∧ ccId = 1 ∧
      ∃ dstBs, spec = decaps768MemsetFullV4Spec 1 dstBs) ∨
    (sym = 10 ∧ ccId = 2 ∧
      ∃ inBs oldOut, spec = decaps768Deserialize4V4Spec 2 .full inBs oldOut) ∨
    (sym = 18 ∧ ccId = 1 ∧
      ∃ p msg old0 old1,
        spec = decaps768Keccak72_06SingleFullV4Spec 1 .full .full p msg old0 old1) ∨
    (sym = 19 ∧ ccId = 3 ∧
      ((∃ outLen p0 p1 msg0 msg1 old0 old1,
          spec = reencNoiseKeccak136_1fFullV4Spec 3 outLen .full .full .full
            p0 p1 msg0 msg1 old0 old1) ∨
       (∃ outLen p msg old0 old1,
          spec = reencNoiseKeccak136_1fSingleFullV4Spec 3 outLen .full .full
            p msg old0 old1))) ∨
    (sym = 48 ∧ ccId = 4 ∧
      ∃ lhsCt rhsCt lhsSs rhsSs,
        spec = decaps768CtSelectV4Spec 4 34 .full .full .full .full lhsCt rhsCt lhsSs rhsSs)
  callsInd := fun _ _ _ => False

private theorem decaps768_cpaDec_calls_ok (pl : LinkPlacement) (dqCt1 : Dfrac) :
    Decaps768CpaDecCallsOk (decaps768EnvCtx pl) dqCt1 where
  memcpy_uninit_ok := fun srcBs => Or.inl ⟨rfl, rfl, Or.inl ⟨dqCt1, srcBs, rfl⟩⟩
  memcpy_full_ok := fun dstBs srcBs => Or.inl ⟨rfl, rfl, Or.inr ⟨dstBs, srcBs, rfl⟩⟩
  memset_full_ok := fun dstBs => Or.inr (Or.inl ⟨rfl, rfl, dstBs, rfl⟩)
  deserialize4_ok := fun inBs oldOut => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, inBs, oldOut, rfl⟩))

private theorem decaps768_hashDeser_calls_ok (pl : LinkPlacement) :
    Decaps768HashDeserCallsOk (decaps768EnvCtx pl) where
  memcpy_ok := fun dstBs srcBs => Or.inl ⟨rfl, rfl, Or.inr ⟨dstBs, srcBs, rfl⟩⟩
  memset_ok := fun dstBs => Or.inr (Or.inl ⟨rfl, rfl, dstBs, rfl⟩)
  keccak72_ok := fun p msg old0 old1 =>
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, msg, old0, old1, rfl⟩)))
  keccak1f32_ok := fun p msg old0 old1 =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨32, p, msg, old0, old1, rfl⟩⟩))))

private theorem decaps768_sample_calls_ok (pl : LinkPlacement) :
    Decaps768SampleCallsOk (decaps768EnvCtx pl) where
  memcpy_ok := fun dstBs srcBs => Or.inl ⟨rfl, rfl, Or.inr ⟨dstBs, srcBs, rfl⟩⟩
  memset_ok := fun dstBs => Or.inr (Or.inl ⟨rfl, rfl, dstBs, rfl⟩)

private theorem decaps768_reencNoise_calls_ok (pl : LinkPlacement) :
    Decaps768ReencNoiseCallsOk (decaps768EnvCtx pl) where
  memcpy_ok := fun dstBs srcBs => Or.inl ⟨rfl, rfl, Or.inr ⟨dstBs, srcBs, rfl⟩⟩
  memset_ok := fun dstBs => Or.inr (Or.inl ⟨rfl, rfl, dstBs, rfl⟩)
  keccak1f_ok := fun outLen p0 p1 msg0 msg1 old0 old1 =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, Or.inl ⟨outLen, p0, p1, msg0, msg1, old0, old1, rfl⟩⟩))))
  keccak1fSingle_ok := fun outLen p msg old0 old1 =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, Or.inr ⟨outLen, p, msg, old0, old1, rfl⟩⟩))))

private theorem decaps768_reencU_calls_ok (pl : LinkPlacement) :
    Decaps768ReencUCallsOk (decaps768EnvCtx pl) where
  memcpy_ok := fun dstBs srcBs => Or.inl ⟨rfl, rfl, Or.inr ⟨dstBs, srcBs, rfl⟩⟩
  memset_ok := fun dstBs => Or.inr (Or.inl ⟨rfl, rfl, dstBs, rfl⟩)

private theorem decaps768_reencV_calls_ok (pl : LinkPlacement) :
    Decaps768ReencVCallsOk (decaps768EnvCtx pl) where
  memcpy_ok := fun dstBs srcBs => Or.inl ⟨rfl, rfl, Or.inr ⟨dstBs, srcBs, rfl⟩⟩
  ctSelect_ok := fun lhsCt rhsCt lhsSs rhsSs =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, lhsCt, rhsCt, lhsSs, rhsSs, rfl⟩))))

private theorem decaps768_cpaDec_syms_ok (pl : LinkPlacement) :
    Decaps768CpaDecSymsOk (decaps768EnvCtx pl)
      (pl.atomAddr libcrux_ml_kem_cst16_off3c0Atom.id)
      (pl.atomAddr cst8_off18Atom.id)
      (pl.atomAddr cst8_off20Atom.id)
      (pl.atomAddr cst8_off28Atom.id)
      (pl.atomAddr cst8_off30Atom.id)
      (pl.atomAddr zetasAtom.id)
      (pl.atomAddr libcrux_ml_kem_cst16_off3d0Atom.id)
      (pl.atomAddr libcrux_ml_kem_cst16_off3e0Atom.id)
      (pl.atomAddr libcrux_ml_kem_cst16_off3f0Atom.id)
      (pl.atomAddr libcrux_ml_kem_cst16_off400Atom.id)
      (pl.atomAddr libcrux_ml_kem_cst16_off410Atom.id)
      (pl.atomAddr libcrux_ml_kem_cst16_off420Atom.id) :=
  { sym2 := rfl, sym3 := rfl, sym4 := rfl, sym5 := rfl, sym6 := rfl,
    sym7 := rfl, sym8 := rfl, sym9 := rfl, sym11 := rfl, sym12 := rfl,
    sym13 := rfl, sym14 := rfl, sym15 := rfl, sym16 := rfl, sym17 := rfl }

/-! ### 2.3 Persistent `.rodata` Extraction -/

private def cpaRoData (pl : LinkPlacement) : SepProp :=
  Decaps768CpaDecRoMem
    (pl.atomAddr libcrux_ml_kem_cst16_off3c0Atom.id)
    (pl.atomAddr cst8_off18Atom.id) (pl.atomAddr cst8_off20Atom.id)
    (pl.atomAddr cst8_off28Atom.id) (pl.atomAddr cst8_off30Atom.id)
    (pl.atomAddr zetasAtom.id)
    (pl.atomAddr libcrux_ml_kem_cst16_off3d0Atom.id) (pl.atomAddr libcrux_ml_kem_cst16_off3e0Atom.id)
    (pl.atomAddr libcrux_ml_kem_cst16_off3f0Atom.id) (pl.atomAddr libcrux_ml_kem_cst16_off400Atom.id)
    (pl.atomAddr libcrux_ml_kem_cst16_off410Atom.id) (pl.atomAddr libcrux_ml_kem_cst16_off420Atom.id)
    .discarded

private def cpaRoNoZData (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off3c0Atom.id) .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗
  ptsTo (pl.atomAddr cst8_off18Atom.id) .discarded cst8_off18Atom.bytes ∗
  ptsTo (pl.atomAddr cst8_off20Atom.id) .discarded cst8_off20Atom.bytes ∗
  ptsTo (pl.atomAddr cst8_off28Atom.id) .discarded cst8_off28Atom.bytes ∗
  ptsTo (pl.atomAddr cst8_off30Atom.id) .discarded cst8_off30Atom.bytes ∗
  ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off3d0Atom.id) .discarded libcrux_ml_kem_cst16_off3d0Atom.bytes ∗
  ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off3e0Atom.id) .discarded libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
  ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off3f0Atom.id) .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
  ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off400Atom.id) .discarded libcrux_ml_kem_cst16_off400Atom.bytes ∗
  ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off410Atom.id) .discarded libcrux_ml_kem_cst16_off410Atom.bytes ∗
  ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off420Atom.id) .discarded libcrux_ml_kem_cst16_off420Atom.bytes

private theorem cpaRo_eq_zetas_sep (pl : LinkPlacement) :
    cpaRoData pl = ptsTo (pl.atomAddr zetasAtom.id) .discarded zetasAtom.bytes ∗ cpaRoNoZData pl := by
  unfold cpaRoData cpaRoNoZData Decaps768CpaDecRoMem; sep_perm

private theorem roData_pers_drop (pl : LinkPlacement) :
    (ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off5c0Atom.id) .discarded libcrux_ml_kem_cst16_off5c0Atom.bytes ∗
     ptsTo (pl.atomAddr zetasAtom.id) .discarded zetasAtom.bytes ∗
     ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off5d0Atom.id) .discarded libcrux_ml_kem_cst16_off5d0Atom.bytes ∗
     decaps768ReencNoiseRodataSep (decaps768EnvCtx pl) ∗
     cpaRoNoZData pl ∗
     decaps768SampleRodataSep (decaps768EnvCtx pl)) ⊢ emp := by
  unfold decaps768ReencNoiseRodataSep cpaRoNoZData decaps768SampleRodataSep; sep_cancel

private def decaps768RoData (pl : LinkPlacement) : SepProp :=
  let env := decaps768EnvCtx pl
  cpaRoData pl ∗
  decaps768SampleRodataSep env ∗
  decaps768ReencNoiseRodataSep env ∗
  ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off5c0Atom.id) .discarded libcrux_ml_kem_cst16_off5c0Atom.bytes ∗
  ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off5d0Atom.id) .discarded libcrux_ml_kem_cst16_off5d0Atom.bytes

private theorem ro_from_sub {pl : LinkPlacement} {sub : SepProp} (atom : ObjDataAtom)
    (hSub : Decaps768LoadedCtx pl ⊢ sub) (hAtom : sub ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by rfl) :
    Decaps768LoadedCtx pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
  Entails.trans (Entails.trans hSub hAtom) (roDataAtomLoaded_noRelocs hnorel hlen)

private theorem ctx_ro8 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ Decaps768Rodata8Ctx pl := by
  unfold Decaps768LoadedCtx Decaps768RodataCtx; sep_cancel

private theorem ctx_roMisc16 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ Decaps768RodataMisc16Ctx pl := by
  unfold Decaps768LoadedCtx Decaps768RodataCtx; sep_cancel

private theorem ctx_roCbd (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ Decaps768RodataCbdCtx pl := by
  unfold Decaps768LoadedCtx Decaps768RodataCtx; sep_cancel

private theorem ctx_keccakRc (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ RODataAtomLoaded keccakRcAtom pl := by
  unfold Decaps768LoadedCtx KeccakNeonLoadedCtx; sep_cancel

private theorem ctx_zetas (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ RODataAtomLoaded zetasAtom pl := by
  unfold Decaps768LoadedCtx Decaps768RodataCtx; sep_cancel

private theorem decaps768LoadedCtx_cpaRo (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢ cpaRoData pl := by
  unfold cpaRoData Decaps768CpaDecRoMem
  have h8 := ctx_ro8 pl; have hM := ctx_roMisc16 pl
  repeat' refine ctx_sep_pair ?_ ?_
  all_goals solve
    | exact Entails.trans (ctx_zetas pl) (roDataAtomLoaded_noRelocs rfl (by decide +kernel))
    | refine ro_from_sub _ h8 ?_ rfl rfl; unfold Decaps768Rodata8Ctx; sep_cancel
    | refine ro_from_sub _ hM ?_ rfl rfl; unfold Decaps768RodataMisc16Ctx; sep_cancel

private theorem decaps768LoadedCtx_sampleRo (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢ decaps768SampleRodataSep (decaps768EnvCtx pl) := by
  unfold decaps768SampleRodataSep
  have hM := ctx_roMisc16 pl
  repeat' refine ctx_sep_pair ?_ ?_
  all_goals solve
    | exact Entails.trans (ctx_keccakRc pl) (roDataAtomLoaded_noRelocs rfl (by decide +kernel))
    | refine ro_from_sub _ hM ?_ rfl rfl; unfold Decaps768RodataMisc16Ctx; sep_cancel

private theorem decaps768LoadedCtx_reencNoiseRo (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢ decaps768ReencNoiseRodataSep (decaps768EnvCtx pl) := by
  unfold decaps768ReencNoiseRodataSep
  have hC := ctx_roCbd pl
  repeat' refine ctx_sep_pair ?_ ?_
  all_goals (refine ro_from_sub _ hC ?_ rfl rfl; unfold Decaps768RodataCbdCtx; sep_cancel)

private theorem decaps768LoadedCtx_roData (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢ decaps768RoData pl := by
  unfold decaps768RoData
  have hM := ctx_roMisc16 pl
  refine ctx_sep_pair (decaps768LoadedCtx_cpaRo pl)
    (ctx_sep_pair (decaps768LoadedCtx_sampleRo pl)
      (ctx_sep_pair (decaps768LoadedCtx_reencNoiseRo pl) (ctx_sep_pair ?_ ?_)))
  · refine ro_from_sub _ hM ?_ rfl rfl; unfold Decaps768RodataMisc16Ctx; sep_cancel
  · refine ro_from_sub _ hM ?_ rfl rfl; unfold Decaps768RodataMisc16Ctx; sep_cancel

/-! ### 2.4 Live Veneers & Lowering Soundness (`mlkemV5Decaps768_lowerSoundWith_liveVeneers`) -/

private theorem liveVeneers_decaps768 {pl : LinkPlacement} (hpl : Decaps768Placement pl) :
    (emp : SepProp) ⊢
      AtomLiveVeneersLoaded decapsulateNeonAtom mlkemV5Decaps768_hints pl := by
  have hAllowed :
      decapsulateNeonAtom.relocs.all
        (fun r =>
          if r.kind == .call26 || r.kind == .jump26 then
            if mlkemV5Decaps768_hints.blocks.any
                (fun b => !b.dead && decide (b.off ≤ r.offset) &&
                  decide (r.offset < b.off + b.insnsLen * 4)) then
              decapsNeonCallOffs.contains r.offset
            else true
          else true) = true := by decide +kernel
  refine atomLiveVeneersLoaded_of_relocs fun r hMem hKind hLive => ?_
  have hr := (List.all_eq_true.mp hAllowed) r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : mlkemV5Decaps768_hints.blocks.any
      (fun b => !b.dead && decide (b.off ≤ r.offset) &&
        decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hr
  exact hpl.veneer_neon r.offset hr

private theorem decaps768_hints_callees_eq :
    mlkemV5Decaps768_hints.callees = [
      { sym := 0, target := .sym "memcpy" false, addend := 0, ccId := 1, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [9, 10, 11, 12] },
      { sym := 1, target := .sym "memset" false, addend := 0, ccId := 1, stackNeed := 0,
        flavor := .sysv },
      { sym := 10, target := .sym deserialize4Sym false, addend := 0, ccId := 2, stackNeed := 0,
        flavor := .sysv },
      { sym := 18, target := .atom keccak2_72_06Atom.id 0, addend := 0, ccId := 1, stackNeed := 0,
        flavor := .sysv },
      { sym := 19, target := .atom keccak2_136_1fAtom.id 0, addend := 0, ccId := 3, stackNeed := 0,
        flavor := .sysv },
      { sym := 48,
        target := .atom rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom.id 0,
        addend := 0, ccId := 4, stackNeed := 0, flavor := .sysv }
    ] := rfl

private theorem decaps768_hints_syms_ok (pl : LinkPlacement) :
    ∀ desc ∈ mlkemV5Decaps768_hints.syms,
      (decaps768EnvCtx pl).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
  have hAll : mlkemV5Decaps768_hints.syms.all
      (fun d => match decaps768SymSpec d.sym with
        | some (id, add) => d.target == .atom id 0 && d.addend == add
        | none => false) = true := by decide +kernel
  intro desc hDesc
  have hd := (List.all_eq_true.mp hAll) desc hDesc
  cases hsp : decaps768SymSpec desc.sym with
  | none => simp [hsp] at hd
  | some p =>
    rcases p with ⟨id, add⟩
    simp only [hsp, Bool.and_eq_true, beq_iff_eq] at hd
    rcases hd with ⟨hTgt, hAdd⟩
    simp only [decaps768EnvCtx, decaps768SymAddr, hsp, hTgt, hAdd,
      AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
    by_cases hz : add = 0 <;> simp [hz]

private theorem decaps768_hints_dataRefs_ok (pl : LinkPlacement) :
    ∀ (desc : ProofLib.Arm64.V4.Arm64DataRefDesc), desc ∈ mlkemV5Decaps768_hints.dataRefs →
      (decaps768EnvCtx pl).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
  have hAll : mlkemV5Decaps768_hints.dataRefs.all
      (fun d => match decaps768SymSpec d.sym, decaps768DataAtomId d.sym with
        | none, some id => d.symAddend == 0 && d.addend == 0 && d.target == .atom id 0
        | _, _ => false) = true := by decide +kernel
  intro desc hDesc
  have hd := (List.all_eq_true.mp hAll) desc hDesc
  cases hsp : decaps768SymSpec desc.sym with
  | some _ => simp [hsp] at hd
  | none =>
    cases hda : decaps768DataAtomId desc.sym with
    | none => simp [hsp, hda] at hd
    | some id =>
      simp only [hsp, hda, Bool.and_eq_true, beq_iff_eq] at hd
      rcases hd with ⟨⟨hSa, hA⟩, hTgt⟩
      simp [decaps768EnvCtx, decaps768SymAddr, hsp, hda, hSa, hA, hTgt,
        AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]

private theorem readArgs_cc1 (rb : MachineRegs) :
    readCallConvArgs (mlkemV5Decaps768_ccEntries[1]!).2 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
private theorem readRets_cc1 (rb : MachineRegs) :
    readCallConvRets (mlkemV5Decaps768_ccEntries[1]!).2 rb = [.int .w64 rb.x0] := rfl
private theorem readArgs_cc2 (rb : MachineRegs) :
    readCallConvArgs (mlkemV5Decaps768_ccEntries[2]!).2 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x8] := rfl
private theorem readRets_cc2 (rb : MachineRegs) :
    readCallConvRets (mlkemV5Decaps768_ccEntries[2]!).2 rb = [] := rfl
private theorem readArgs_cc3 (rb : MachineRegs) :
    readCallConvArgs (mlkemV5Decaps768_ccEntries[3]!).2 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] := rfl
private theorem readRets_cc3 (rb : MachineRegs) :
    readCallConvRets (mlkemV5Decaps768_ccEntries[3]!).2 rb = [.int .w64 rb.x0] := rfl
private theorem readArgs_cc4 (rb : MachineRegs) :
    readCallConvArgs (mlkemV5Decaps768_ccEntries[4]!).2 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3,
       .int .w64 rb.x4, .int .w64 rb.x5, .int .w64 rb.x6] := rfl
private theorem readRets_cc4 (rb : MachineRegs) :
    readCallConvRets (mlkemV5Decaps768_ccEntries[4]!).2 rb = [] := rfl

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

private theorem ctx_decapsNeon (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢ CodeAtomLoaded decapsulateNeonAtom pl := by
  unfold Decaps768LoadedCtx; sep_cancel

private theorem ctx_memcpy (pl : LinkPlacement) :
    Decaps768LoadedCtx pl ⊢ CodeAtomLoaded memcpyAtom pl := by
  unfold Decaps768LoadedCtx KeccakNeonLoadedCtx; sep_cancel

private theorem decaps768_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr decapsulateNeonAtom.id)
      (Decaps768LoadedCtx pl) (decaps768EnvCtx pl) mlkemV5Decaps768_cc 27088 .sysv
      (FrameChunksAbLayout mlkemV5Decaps768_hints.frameSize mlkemV5Decaps768_hints.chunks)
      mlkemV5Decaps768_l1 := by
  have hk := keccak_neon_holds hpl.toKeccakNeonPlacement
  have hCc1 : mlkemV5Decaps768_ccTable.lookup 1 = some (mlkemV5Decaps768_ccEntries[1]!).2 := rfl
  have hCc2 : mlkemV5Decaps768_ccTable.lookup 2 = some (mlkemV5Decaps768_ccEntries[2]!).2 := rfl
  have hCc3 : mlkemV5Decaps768_ccTable.lookup 3 = some (mlkemV5Decaps768_ccEntries[3]!).2 := rfl
  have hCc4 : mlkemV5Decaps768_ccTable.lookup 4 = some (mlkemV5Decaps768_ccEntries[4]!).2 := rfl
  have hFlav1 : ∀ {sig}, callConvToCallSig? (mlkemV5Decaps768_ccEntries[1]!).2 1136 .sysv = some sig →
      sig.flavor = .sysv := fun h => by cases h; rfl
  have hFlav2 : ∀ {sig}, callConvToCallSig? (mlkemV5Decaps768_ccEntries[2]!).2 1136 .sysv = some sig →
      sig.flavor = .sysv := fun h => by cases h; rfl
  have hFlav3 : ∀ {sig}, callConvToCallSig? (mlkemV5Decaps768_ccEntries[3]!).2 1136 .sysv = some sig →
      sig.flavor = .sysv := fun h => by cases h; rfl
  have hFlav4 : ∀ {sig}, callConvToCallSig? (mlkemV5Decaps768_ccEntries[4]!).2 1136 .sysv = some sig →
      sig.flavor = .sysv := fun h => by cases h; rfl
  exact mlkemV5Decaps768_lowerSoundWith_liveVeneers onExit pl (Decaps768LoadedCtx pl)
    (decaps768EnvCtx pl) 1136 (fun _ => 1136)
    (ctx_decapsNeon pl) (Entails.trans (by sep_cancel) (liveVeneers_decaps768 hpl))
    (fun _ _ => Nat.le_refl 1136)
    (by
      intro desc calleeCc sig spec hDesc hCc hSig hCall
      rw [decaps768_hints_callees_eq] at hDesc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hDesc
      rcases hDesc with rfl | rfl | rfl | rfl | rfl | rfl
      · -- sym 0: `memcpy` (`ccId 1`)
        rw [hCc1] at hCc; cases hCc
        have hFlav := hFlav1 hSig
        rcases hCall with ⟨_, _, hMc⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          rw [resolveTarget_sym0]
          rcases hMc with ⟨dq, srcBs, rfl⟩ | ⟨dstBs, srcBs, rfl⟩
          · refine fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 0 ≤ 1136 by decide)
              (fun rb => by rw [readArgs_cc1]; exact bupd_intro _) ?_
              (decapsCtx_memcpy_uninit_ok hpl dq srcBs)
            intro rb rb'
            rw [readArgs_cc1, readRets_cc1]
            dsimp only [decaps768MemcpyUninitV4Spec, memcpyUninitSpec, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
            refine Entails.trans
              (by sep_perm : _ ⊢ ⌜rb'.x0 = rb.x0⌝ ∗ (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs)) ?_
            refine pure_sepConj_elim_left fun hX0 => ?_
            have hR : [Val.int .w64 rb'.x0] = [Val.int .w64 rb.x0] := by rw [hX0]
            exact Entails.trans (pure_sepConj_intro_left hR Entails.rfl) (by sep_perm)
          · exact Entails.trans (ctx_memcpy pl)
              (fnSpecAt_memcpy_v4 hpl.sym_memcpy rfl rfl hSig hFlav)
        all_goals cases h0
      · -- sym 1: `memset` (`ccId 1`)
        rw [hCc1] at hCc; cases hCc
        have hFlav := hFlav1 hSig
        rcases hCall with ⟨h0, _⟩ | ⟨_, _, dstBs, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · cases h0
        · refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          rw [resolveTarget_sym0]
          refine fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 0 ≤ 1136 by decide)
            (fun rb => by rw [readArgs_cc1]; exact bupd_intro _) ?_
            (decapsCtx_memset_ok hpl dstBs)
          intro rb rb'
          rw [readArgs_cc1, readRets_cc1]
          dsimp only [decaps768MemsetFullV4Spec, memsetSpec, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
          rw [sepConj_comm]; refine pure_sepConj_elim_left fun hX0 => ?_
          rw [sepConj_comm]; exact pure_sepConj_intro_left (by rw [hX0]) Entails.rfl
        all_goals cases h0
      · -- sym 10: `deserialize_4` (`ccId 2`)
        rw [hCc2] at hCc; cases hCc
        have hFlav := hFlav2 hSig
        rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, inBs, oldOut, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · cases h0
        · cases h0
        · refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          rw [resolveTarget_sym0]
          match inBs with
          | [b0, b1, b2, b3, b4, b5, b6, b7] =>
            refine fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 16 ≤ 1136 by decide) ?_ ?_
              (decapsCtx_deserialize4_ok hpl .full b0 b1 b2 b3 b4 b5 b6 b7)
            · intro rb
              rw [readArgs_cc2]
              dsimp only [decaps768Deserialize4V4Spec, deserialize4Spec, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
              refine pure_sepConj_elim_left fun ⟨hLen, _, hOld, _, _⟩ => ?_
              have hOut : ptsTo rb.x8 .full oldOut ⊢ |==> ptsToUninit rb.x8 32 := by
                rw [← hOld]; exact ptsTo_uninit_of_full rb.x8 oldOut
              refine Entails.trans (sepConj_mono_right _ hOut)
                (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
              exact pure_sepConj_intro_left (by rw [hLen]; decide) Entails.rfl
            · intro rb rb'
              rw [readArgs_cc2, readRets_cc2]
              dsimp only [decaps768Deserialize4V4Spec, deserialize4Spec, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
              rw [deserialize4Out_eq_chunk]
              exact Entails.trans
                (pure_sepConj_intro_left (show ([] : List Val) = [] from rfl) Entails.rfl) (by sep_perm)
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
          | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
            refine fnSpecAt_of_false_pre hSig hFlav fun rb => ?_
            rw [readArgs_cc2]
            dsimp only [decaps768Deserialize4V4Spec, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
            refine pure_sepConj_elim_left fun ⟨_, hIn8, _, _, _⟩ => ?_
            simp at hIn8
        all_goals cases h0
      · -- sym 18: `keccak2<72, 0x06>` (`ccId 1`)
        rw [hCc1] at hCc; cases hCc
        have hFlav := hFlav1 hSig
        rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, p, msg, old0, old1, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · cases h0
        · cases h0
        · cases h0
        · refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          rw [resolveTarget_atom0]
          refine fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 720 ≤ 1136 by decide) ?_ ?_
            (decapsCtx_keccak2_72_06_single_ok hk .full .full p msg)
          · intro rb
            rw [readArgs_cc1]
            dsimp only [decaps768Keccak72_06SingleFullV4Spec, keccak2_72_06SingleSpec, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
            refine pure_sepConj_elim_left fun ⟨hLen, hP, hO0, hO1⟩ => ?_
            refine Entails.trans
              (by sep_perm : _ ⊢
                (ptsTo rb.x0 .full (KeccakNeonSpec.keccakSlicePairBytes p msg.length p msg.length) ∗
                  ptsTo p .full msg) ∗
                (ptsTo rb.x1 .full old0 ∗ ptsTo rb.x2 .full old1)) ?_
            refine Entails.trans (sepConj_mono_right _ (ptsTo_pair_uninit hO0 hO1))
              (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
            exact pure_sepConj_intro_left ⟨hLen, hP⟩ (by sep_perm)
          · intro rb rb'
            rw [readArgs_cc1, readRets_cc1]
            dsimp only [decaps768Keccak72_06SingleFullV4Spec, keccak2_72_06SingleSpec, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
            exact Entails.trans
              (pure_sepConj_intro_left (show ([Val.int .w64 rb'.x0]).length = 1 from rfl) Entails.rfl)
              (by sep_perm)
        all_goals cases h0
      · -- sym 19: `keccak2<136, 0x1f>` (`ccId 3`)
        rw [hCc3] at hCc; cases hCc
        have hFlav := hFlav3 hSig
        rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, hK1f⟩ | ⟨h0, _⟩
        · cases h0
        · cases h0
        · cases h0
        · cases h0
        · refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          rw [resolveTarget_atom0]
          rcases hK1f with ⟨outLen, p0, p1, msg0, msg1, old0, old1, rfl⟩ |
            ⟨outLen, p, msg, old0, old1, rfl⟩
          · refine fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 1136 ≤ 1136 by decide) ?_ ?_
              (decapsCtx_keccak2_136_1f_ok hk outLen .full .full .full p0 p1 msg0 msg1)
            · intro rb
              rw [readArgs_cc3]
              dsimp only [reencNoiseKeccak136_1fFullV4Spec, keccak2_136_1fSpec, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
              refine pure_sepConj_elim_left fun ⟨hOut, hx2, hx4, hEq, hLt, hP0, hP1, hO0, hO1⟩ => ?_
              refine Entails.trans
                (by sep_perm : _ ⊢
                  (ptsTo rb.x0 .full (KeccakNeonSpec.keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
                    ptsTo p0 .full msg0 ∗ ptsTo p1 .full msg1) ∗
                  (ptsTo rb.x1 .full old0 ∗ ptsTo rb.x3 .full old1)) ?_
              refine Entails.trans (sepConj_mono_right _ (ptsTo_pair_uninit hO0 hO1))
                (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
              exact pure_sepConj_intro_left ⟨hOut, hx2, hx4, hEq, hLt, hP0, hP1⟩ (by sep_perm)
            · intro rb rb'
              rw [readArgs_cc3, readRets_cc3]
              dsimp only [reencNoiseKeccak136_1fFullV4Spec, keccak2_136_1fSpec, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
              exact Entails.trans
                (pure_sepConj_intro_left (show ([Val.int .w64 rb'.x0]).length = 1 from rfl) Entails.rfl)
                (by sep_perm)
          · refine fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 1136 ≤ 1136 by decide) ?_ ?_
              (decapsCtx_keccak2_136_1f_single_ok hk outLen .full .full p msg)
            · intro rb
              rw [readArgs_cc3]
              dsimp only [reencNoiseKeccak136_1fSingleFullV4Spec, keccak2_136_1fSingleSpec, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
              refine pure_sepConj_elim_left fun ⟨hOut, hx2, hx4, hLt, hP, hO0, hO1⟩ => ?_
              refine Entails.trans
                (by sep_perm : _ ⊢
                  (ptsTo rb.x0 .full (KeccakNeonSpec.keccakSlicePairBytes p msg.length p msg.length) ∗
                    ptsTo p .full msg) ∗
                  (ptsTo rb.x1 .full old0 ∗ ptsTo rb.x3 .full old1)) ?_
              refine Entails.trans (sepConj_mono_right _ (ptsTo_pair_uninit hO0 hO1))
                (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
              exact pure_sepConj_intro_left ⟨hOut, hx2, hx4, hLt, hP⟩ (by sep_perm)
            · intro rb rb'
              rw [readArgs_cc3, readRets_cc3]
              dsimp only [reencNoiseKeccak136_1fSingleFullV4Spec, keccak2_136_1fSingleSpec, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
              exact Entails.trans
                (pure_sepConj_intro_left (show ([Val.int .w64 rb'.x0]).length = 1 from rfl) Entails.rfl)
                (by sep_perm)
        · cases h0
      · -- sym 48: `compare_ciphertexts_select_shared_secret_in_constant_time` (`ccId 4`)
        rw [hCc4] at hCc; cases hCc
        have hFlav := hFlav4 hSig
        rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, lhsCt, rhsCt, lhsSs, rhsSs, rfl⟩
        · cases h0
        · cases h0
        · cases h0
        · cases h0
        · cases h0
        · refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          rw [resolveTarget_atom0]
          refine fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 112 ≤ 1136 by decide)
            (fun rb => by
              rw [readArgs_cc4]
              dsimp only [decaps768CtSelectV4Spec, compareCiphertextsSelectSharedSecretSpec, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
              exact bupd_intro _)
            (fun rb rb' => by
              rw [readArgs_cc4, readRets_cc4]
              dsimp only [decaps768CtSelectV4Spec, compareCiphertextsSelectSharedSecretSpec, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
              exact Entails.trans
                (pure_sepConj_intro_left (show ([] : List Val) = [] from rfl) Entails.rfl) (by sep_perm))
            (decapsCtx_compare_select_ok hpl 34 .full .full .full .full lhsCt rhsCt lhsSs rhsSs))
    (decaps768_hints_syms_ok pl)
    (decaps768_hints_dataRefs_ok pl)

/-! ### 2.5 Six-Phase Body Composition (`b0 → b76 → b85 → b224 → b273 → b317 → ret`) -/

private noncomputable def decaps768V4Spec (pl : LinkPlacement)
    (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400)
    (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 sretPtr, .int .w64 dkPtr, .int .w64 ct1Ptr, .int .w64 ct2Ptr] ∧
      Mlkem768DecapsTerminates dkVec ∧
      dkPtr.toNat + 2400 ≤ 2 ^ 64 ∧ ct1Ptr.toNat + 960 ≤ 2 ^ 64 ∧
      ct2Ptr.toNat + 128 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo dkPtr dqDk dkVec.toList ∗
    ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
    ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗
    ptsToUninit sretPtr 32 ∗
    decaps768RoData pl
  post := fun _ _ =>
    ptsTo dkPtr dqDk dkVec.toList ∗
    ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
    ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗
    ptsTo sretPtr .full (mlkem768Incremental.decaps dkVec ct1Vec ct2Vec).toList

private theorem decaps768_pipeline_eq_fin
    (dkVec : List.Vector (BitVec 8) 2400)
    (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128)
    {m' : List (BitVec 8)}
    (hm' : m' = indCpaDecrypt 3 10 4 (dkVec.toList.take 1152) (ct1Vec.toList ++ ct2Vec.toList)) :
    let dkBs := dkVec.toList
    let ctBs := ct1Vec.toList ++ ct2Vec.toList
    let kr := sha3_512List (m' ++ (dkBs.drop 2336).take 32)
    let kGood := kr.take 32
    let rCoins := (kr.drop 32).take 32
    let kRej := shake256List 32 ((dkBs.drop 2368).take 32 ++ ctBs)
    let rho := (dkBs.drop 2304).take 32
    let fa := fun r c : Fin 3 => sampleNtt (rho ++ [BitVec.ofNat 8 r.val, BitVec.ofNat 8 c.val])
    let ft0 := byteDecodeMod 12 ((dkBs.drop 1152).take 384)
    let ft1 := byteDecodeMod 12 ((dkBs.drop 1536).take 384)
    let ft2 := byteDecodeMod 12 ((dkBs.drop 1920).take 384)
    let fr := fun i : Fin 3 => polyNtt (samplePolyCbd2 (shake256List 128 (rCoins ++ [BitVec.ofNat 8 i.val])))
    let fe1 := fun i : Fin 3 => samplePolyCbd2 (shake256List 128 (rCoins ++ [BitVec.ofNat 8 (3 + i.val)]))
    let fe2 := samplePolyCbd2 (shake256List 128 (rCoins ++ [6#8]))
    let ct1' :=
      compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3 #[fa 0 0, fa 0 1, fa 0 2] #[fr 0, fr 1, fr 2])) (fe1 0)) ++
      compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3 #[fa 1 0, fa 1 1, fa 1 2] #[fr 0, fr 1, fr 2])) (fe1 1)) ++
      compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3 #[fa 2 0, fa 2 1, fa 2 2] #[fr 0, fr 1, fr 2])) (fe1 2))
    let ct2' := compressAndEncode 4
      (polyAdd (polyAdd (polyInvNtt (vecDotNtt 3 #[ft0, ft1, ft2] #[fr 0, fr 1, fr 2])) fe2)
        (decodeAndDecompress 1 m'))
    (if ctBs == ct1' ++ ct2' then kGood else kRej) =
      (mlkem768Incremental.decaps dkVec ct1Vec ct2Vec).toList := by
  subst hm'
  exact mlkem768Decaps_pipeline_eq dkVec ct1Vec ct2Vec

section BodyIrred
attribute [local irreducible]
  mlkemV5Decaps768_l1 Decaps768CpaDecRoMem cpaRoNoZData
  decaps768SampleRodataSep decaps768ReencNoiseRodataSep
  poly16ToBytes byteDecodeMod sampleNtt samplePolyCbd2 polyNtt polyInvNtt polyAdd vecDotNtt
  compressAndEncode decodeAndDecompress indCpaDecrypt sha3_512List shake256List
  reencNoiseRHat reencNoiseE1 reencNoiseE2 mlkem768Incremental

private theorem decaps768_v5_phase456 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64}
    {dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64} {dqDk dqCt1 dqCt2 : Dfrac}
    {dkBs ct1Bs ct2Bs stack3 m' kGood rCoins kRej outBs : List (BitVec 8)}
    {t0 t1 t2 : Poly16} {ft0 ft1 ft2 : Poly}
    {aMat : Fin 3 → Fin 3 → Poly16} {fa : Fin 3 → Fin 3 → Poly}
    {fr fe1 : Fin 3 → Poly} {fe2 : Poly}
    (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hLen3 : stack3.length = 25792)
    (hm'Len : m'.length = 32)
    (hCtLen : (ct1Bs ++ ct2Bs).length = 1088)
    (hKGoodLen : kGood.length = 32)
    (hCoinsLen : rCoins.length = 32)
    (hKRejLen : kRej.length = 32)
    (hMSpill3 : (stack3.drop 8).take 128 = Decaps768V5ReencV.decaps768MSpillBytes m')
    (hSret3 : (stack3.drop 136).take 8 = leBytes64 sretPtr)
    (h144_3 : (stack3.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes)
    (h160_3 : (stack3.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes)
    (h576_3 : (stack3.drop 576).take 16 = libcrux_ml_kem_cst16_off3e0Atom.bytes)
    (h592_3 : (stack3.drop 592).take 16 = libcrux_ml_kem_cst16_off3d0Atom.bytes)
    (hCt3 : (stack3.drop 3472).take 1088 = ct1Bs ++ ct2Bs)
    (hKGood3 : (stack3.drop 4624).take 32 = kGood)
    (hCoins3 : (stack3.drop 4656).take 32 = rCoins)
    (hT0_3 : (stack3.drop 11984).take 512 = poly16ToBytes t0)
    (hT1_3 : (stack3.drop 12496).take 512 = poly16ToBytes t1)
    (hT2_3 : (stack3.drop 13008).take 512 = poly16ToBytes t2)
    (hT0Bnd : PolyBounded16 4095 t0) (hT1Bnd : PolyBounded16 4095 t1) (hT2Bnd : PolyBounded16 4095 t2)
    (hT0Repr : PolyRepresents t0 ft0) (hT1Repr : PolyRepresents t1 ft1) (hT2Repr : PolyRepresents t2 ft2)
    (hAMat3 : ∀ r c : Fin 3,
      (stack3.drop (13520 + 1536 * r.val + 512 * c.val)).take 512 = poly16ToBytes (aMat r c))
    (hAMatBnd : ∀ r c : Fin 3, PolyBounded16 4095 (aMat r c))
    (hAMatRepr : ∀ r c : Fin 3, PolyRepresents (aMat r c) (fa r c))
    (hKRej3 : (stack3.drop 25744).take 32 = kRej)
    (hRRepr : ∀ i : Fin 3, PolyRepresents (reencNoiseRHat rCoins i) (fr i))
    (hE1Repr : ∀ i : Fin 3, PolyRepresents (reencNoiseE1 rCoins i) (fe1 i))
    (hE2Repr : PolyRepresents (reencNoiseE2 rCoins) fe2)
    (hOut :
      let ct1' :=
        compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3 #[fa 0 0, fa 0 1, fa 0 2] #[fr 0, fr 1, fr 2])) (fe1 0)) ++
        compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3 #[fa 1 0, fa 1 1, fa 1 2] #[fr 0, fr 1, fr 2])) (fe1 1)) ++
        compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3 #[fa 2 0, fa 2 1, fa 2 2] #[fr 0, fr 1, fr 2])) (fe1 2))
      let ct2' := compressAndEncode 4
        (polyAdd (polyAdd (polyInvNtt (vecDotNtt 3 #[ft0, ft1, ft2] #[fr 0, fr 1, fr 2])) fe2)
          (decodeAndDecompress 1 m'))
      (if (ct1Bs ++ ct2Bs) == ct1' ++ ct2' then kGood else kRej) = outBs) :
    let post : List Val → SepProp := fun _ =>
      ptsTo dkPtr dqDk dkBs ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗
      ptsTo sretPtr .full outBs
    (ptsTo (ab 0) .full stack3 ∗
      ptsTo (pl.atomAddr zetasAtom.id) .discarded zetasAtom.bytes ∗
      decaps768ReencNoiseRodataSep (decaps768EnvCtx pl) ∗
      ptsTo dkPtr dqDk dkBs ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗
      ptsToUninit sretPtr 32 ∗ cpaRoNoZData pl ∗ decaps768SampleRodataSep (decaps768EnvCtx pl) ∗
      ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off5c0Atom.id) .discarded libcrux_ml_kem_cst16_off5c0Atom.bytes ∗
      ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off5d0Atom.id) .discarded libcrux_ml_kem_cst16_off5d0Atom.bytes) ⊢
    arm64WpPromotedBlock (decaps768EnvCtx pl) { tlsBase := 0#64 } ab onExit
      mlkemV5Decaps768_l1 (keptAllocaPlan 25792) post post
      224 [.int .w64 (pl.atomAddr zetasAtom.id), .int .w64 (ab 0 + 25856#64)] [] := by
  dsimp only
  let env := decaps768EnvCtx pl
  let zetasPtr := pl.atomAddr zetasAtom.id
  let ro5c0Ptr := pl.atomAddr libcrux_ml_kem_cst16_off5c0Atom.id
  let ro5d0Ptr := pl.atomAddr libcrux_ml_kem_cst16_off5d0Atom.id
  let ctBs := ct1Bs ++ ct2Bs
  let F4 :=
    ptsTo dkPtr dqDk dkBs ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗
    ptsToUninit sretPtr 32 ∗ cpaRoNoZData pl ∗ decaps768SampleRodataSep env ∗
    ptsTo ro5c0Ptr .discarded libcrux_ml_kem_cst16_off5c0Atom.bytes ∗
    ptsTo ro5d0Ptr .discarded libcrux_ml_kem_cst16_off5d0Atom.bytes
  -- Phase 4 (`b224 → b273`): shift `(t_hat, A^T)` & sample `r_hat[0..2]`, `e1[0..2]`, `e2`
  refine decaps768V5_reencNoise_ok env { tlsBase := 0#64 } ab onExit _ _
    stack3 rCoins zetasPtr (ab 0 + 25856#64) .discarded [] F4
    (decaps768_reencNoise_calls_ok pl) hab rfl hLen3 hCoinsLen hCoins3 h576_3 h592_3
    fun stack4 hLen4 hCopy4 hE2_4 _ hR0_4 hR1_4 hR2_4 hE10_4 hE11_4 hE12_4 hPres4 => ?_
  have hP34 : ∀ off len, off + len ≤ 25792 →
      (∀ i, off ≤ i → i < off + len → ¬ reencNoiseWritten i) →
      (stack4.drop off).take len = (stack3.drop off).take len := fun off len _ hD =>
    drop_take_eq_of_getElem? fun i h1 h2 => hPres4 i (by omega) (hD i h1 h2)
  have h144_4 : (stack4.drop 144).take 16 = libcrux_ml_kem_cst16_off400Atom.bytes := by
    rw [hP34 144 16 (by decide) (fun i _ _ h => by unfold reencNoiseWritten at h; omega), h144_3]
  have h160_4 : (stack4.drop 160).take 16 = libcrux_ml_kem_cst16_off3f0Atom.bytes := by
    rw [hP34 160 16 (by decide) (fun i _ _ h => by unfold reencNoiseWritten at h; omega), h160_3]
  have hT0_4 : (stack4.drop 5808).take 512 = poly16ToBytes t0 := by
    simpa only [Nat.add_zero] using (drop_take_subslice_of_eq hCopy4 (subOff := 0) (subLen := 512) (by decide)).trans hT0_3
  have hT1_4 : (stack4.drop 6320).take 512 = poly16ToBytes t1 :=
    (drop_take_subslice_of_eq hCopy4 (subOff := 512) (subLen := 512) (by decide)).trans hT1_3
  have hT2_4 : (stack4.drop 6832).take 512 = poly16ToBytes t2 :=
    (drop_take_subslice_of_eq hCopy4 (subOff := 1024) (subLen := 512) (by decide)).trans hT2_3
  have hAMat_4 : ∀ r c : Fin 3,
      (stack4.drop (7344 + 1536 * r.val + 512 * c.val)).take 512 = poly16ToBytes (aMat r c) := by
    intro r c
    have h := drop_take_subslice_of_eq hCopy4 (subOff := 1536 + 1536 * r.val + 512 * c.val)
      (subLen := 512) (by omega)
    rw [show 5808 + (1536 + 1536 * r.val + 512 * c.val) = 7344 + 1536 * r.val + 512 * c.val by omega,
        show 11984 + (1536 + 1536 * r.val + 512 * c.val) = 13520 + 1536 * r.val + 512 * c.val by omega] at h
    exact h.trans (hAMat3 r c)
  have hNoiseSpec := reencNoisePoly_spec hCoinsLen
  -- Phase 5 (`b273 → b317`): `u'[0..2]` & `ct1'` (`compressAndEncode 10`)
  let F5 := decaps768ReencNoiseRodataSep env ∗ F4
  have hPlanEq : keptAllocaPlan 25792 = Decaps768V5ReencU.decaps768Plan := rfl
  rw [hPlanEq]
  refine Entails.trans (by dsimp only [F5]; sep_perm)
    (decaps768V5_reencU_ok env { tlsBase := 0#64 } ab onExit _ _
      stack4 (poly16ToBytes (reencNoiseE2 rCoins)) zetasPtr (ab 0 + 25856#64) .discarded [] F5
      (aMat 0 0) (aMat 0 1) (aMat 0 2) (aMat 1 0) (aMat 1 1) (aMat 1 2) (aMat 2 0) (aMat 2 1) (aMat 2 2)
      (reencNoiseRHat rCoins 0) (reencNoiseRHat rCoins 1) (reencNoiseRHat rCoins 2)
      (reencNoiseE1 rCoins 0) (reencNoiseE1 rCoins 1) (reencNoiseE1 rCoins 2)
      (fa 0 0) (fa 0 1) (fa 0 2) (fa 1 0) (fa 1 1) (fa 1 2) (fa 2 0) (fa 2 1) (fa 2 2)
      (fr 0) (fr 1) (fr 2) (fe1 0) (fe1 1) (fe1 2)
      (decaps768_reencU_calls_ok pl) rfl hab hLen4 (poly16ToBytes_length _) hE2_4 h144_4 h160_4
      (hAMat_4 0 0) (hAMat_4 0 1) (hAMat_4 0 2) (hAMat_4 1 0) (hAMat_4 1 1) (hAMat_4 1 2)
      (hAMat_4 2 0) (hAMat_4 2 1) (hAMat_4 2 2) hR0_4 hR1_4 hR2_4 hE10_4 hE11_4 hE12_4
      (hAMatBnd 0 0) (hAMatBnd 0 1) (hAMatBnd 0 2) (hAMatBnd 1 0) (hAMatBnd 1 1) (hAMatBnd 1 2)
      (hAMatBnd 2 0) (hAMatBnd 2 1) (hAMatBnd 2 2)
      (hNoiseSpec.1 0).2.2.1 (hNoiseSpec.1 1).2.2.1 (hNoiseSpec.1 2).2.2.1
      (hNoiseSpec.2.1 0).2.1 (hNoiseSpec.2.1 1).2.1 (hNoiseSpec.2.1 2).2.1
      (hAMatRepr 0 0) (hAMatRepr 0 1) (hAMatRepr 0 2) (hAMatRepr 1 0) (hAMatRepr 1 1) (hAMatRepr 1 2)
      (hAMatRepr 2 0) (hAMatRepr 2 1) (hAMatRepr 2 2)
      (hRRepr 0) (hRRepr 1) (hRRepr 2) (hE1Repr 0) (hE1Repr 1) (hE1Repr 2)
      fun stack5 hLen5 hE2_0 hE2_30 hE2_31 _ hCt1'_5 hPres5 => ?_)
  rw [← hPlanEq]
  have hP45 : ∀ off len, off + len ≤ 25792 →
      (∀ i, off ≤ i → i < off + len → ¬ reencUWritten i) →
      (stack5.drop off).take len = (stack4.drop off).take len := fun off len _ hD =>
    drop_take_eq_of_getElem? fun i h1 h2 => hPres5 i (by omega) (hD i h1 h2)
  have hP35 : ∀ off len, off + len ≤ 25792 →
      (∀ i, off ≤ i → i < off + len → ¬ reencNoiseWritten i ∧ ¬ reencUWritten i) →
      (stack5.drop off).take len = (stack3.drop off).take len := fun off len hB hD =>
    (hP45 off len hB fun i h1 h2 => (hD i h1 h2).2).trans (hP34 off len hB fun i h1 h2 => (hD i h1 h2).1)
  have hCt1'Len :
      (compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3 #[fa 0 0, fa 0 1, fa 0 2] #[fr 0, fr 1, fr 2])) (fe1 0)) ++
       compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3 #[fa 1 0, fa 1 1, fa 1 2] #[fr 0, fr 1, fr 2])) (fe1 1)) ++
       compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3 #[fa 2 0, fa 2 1, fa 2 2] #[fr 0, fr 1, fr 2])) (fe1 2))).length = 960 := by
    simp only [List.length_append, compressAndEncode_length]
  -- Phase 6 (`b317 → b363 ret`): `v'`, `ct2'`, constant-time select, reclaim `alloca 0`, return
  let F6 :=
    ptsTo dkPtr dqDk dkBs ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗
    decaps768ReencNoiseRodataSep env ∗ cpaRoNoZData pl ∗ decaps768SampleRodataSep env
  refine Entails.trans (by dsimp only [F5, F4, F6]; sep_perm)
    (decaps768V5_reencV_ok (envCtx := env) (cfg := { tlsBase := 0#64 }) (ab := ab)
      (sretPtr := sretPtr) (ro5c0Ptr := ro5c0Ptr) (ro5d0Ptr := ro5d0Ptr) (zetasPtr := zetasPtr)
      (dq5c0 := .discarded) (dq5d0 := .discarded) (dqZ := .discarded)
      (t0 := t0) (t1 := t1) (t2 := t2)
      (r0 := reencNoiseRHat rCoins 0) (r1 := reencNoiseRHat rCoins 1) (r2 := reencNoiseRHat rCoins 2)
      (e2 := reencNoiseE2 rCoins) (ft0 := ft0) (ft1 := ft1) (ft2 := ft2)
      (fr0 := fr 0) (fr1 := fr 1) (fr2 := fr 2) (fe2 := fe2)
      (m' := m') (ctBs := ctBs) (kGood := kGood) (kRej := kRej) (stack0 := stack5) (F := F6)
      (decaps768_reencV_calls_ok pl) rfl rfl rfl rfl rfl hab hLen5 hm'Len hCtLen hCt1'Len
      hKGoodLen hKRejLen
      (by rw [hP35 8 128 (by decide) (fun i _ _ => ⟨fun h => by unfold reencNoiseWritten at h; omega, fun h => by unfold reencUWritten at h; omega⟩), hMSpill3])
      (by rw [hP35 136 8 (by decide) (fun i _ _ => ⟨fun h => by unfold reencNoiseWritten at h; omega, fun h => by unfold reencUWritten at h; omega⟩), hSret3])
      (by rw [hP45 144 16 (by decide) (fun i _ _ h => by unfold reencUWritten at h; omega), h144_4])
      (by rw [hP45 160 16 (by decide) (fun i _ _ h => by unfold reencUWritten at h; omega), h160_4])
      hE2_0 hE2_30 hE2_31
      (by rw [hP35 3472 1088 (by decide) (fun i _ _ => ⟨fun h => by unfold reencNoiseWritten at h; omega, fun h => by unfold reencUWritten at h; omega⟩), hCt3])
      (by rw [hP35 4624 32 (by decide) (fun i _ _ => ⟨fun h => by unfold reencNoiseWritten at h; omega, fun h => by unfold reencUWritten at h; omega⟩), hKGood3])
      (by rw [hP45 5808 512 (by decide) (fun i _ _ h => by unfold reencUWritten at h; omega), hT0_4])
      (by rw [hP45 6320 512 (by decide) (fun i _ _ h => by unfold reencUWritten at h; omega), hT1_4])
      (by rw [hP45 6832 512 (by decide) (fun i _ _ h => by unfold reencUWritten at h; omega), hT2_4])
      hCt1'_5
      (by rw [hP45 19296 512 (by decide) (fun i _ _ h => by unfold reencUWritten at h; omega), hR0_4])
      (by rw [hP45 19808 512 (by decide) (fun i _ _ h => by unfold reencUWritten at h; omega), hR1_4])
      (by rw [hP45 20320 512 (by decide) (fun i _ _ h => by unfold reencUWritten at h; omega), hR2_4])
      (by rw [hP35 25744 32 (by decide) (fun i _ _ => ⟨fun h => by unfold reencNoiseWritten at h; omega, fun h => by unfold reencUWritten at h; omega⟩), hKRej3])
      hT0Bnd hT1Bnd hT2Bnd
      (hNoiseSpec.1 0).2.2.1 (hNoiseSpec.1 1).2.2.1 (hNoiseSpec.1 2).2.2.1 hNoiseSpec.2.2.2.1
      hT0Repr hT1Repr hT2Repr (hRRepr 0) (hRRepr 1) (hRRepr 2) hE2Repr ?_)
  dsimp only [F6, ctBs]
  dsimp only at hOut
  rw [hOut]
  refine Entails.trans
    (by dsimp only [env, zetasPtr, ro5c0Ptr, ro5d0Ptr]; sep_perm :
      _ ⊢ (ptsTo dkPtr dqDk dkBs ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗
            ptsTo ct2Ptr dqCt2 ct2Bs ∗ ptsTo sretPtr .full outBs) ∗
          (ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off5c0Atom.id) .discarded libcrux_ml_kem_cst16_off5c0Atom.bytes ∗
           ptsTo (pl.atomAddr zetasAtom.id) .discarded zetasAtom.bytes ∗
           ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off5d0Atom.id) .discarded libcrux_ml_kem_cst16_off5d0Atom.bytes ∗
           decaps768ReencNoiseRodataSep (decaps768EnvCtx pl) ∗
           cpaRoNoZData pl ∗
           decaps768SampleRodataSep (decaps768EnvCtx pl))) ?_
  refine Entails.trans (sepConj_mono_right _ (roData_pers_drop pl)) ?_
  rw [sepConj_emp]; exact Entails.rfl

private theorem decaps768_v5_body {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64}
    {dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64} {dqDk dqCt1 dqCt2 : Dfrac}
    {dkVec : List.Vector (BitVec 8) 2400}
    {ct1Vec : List.Vector (BitVec 8) 960}
    {ct2Vec : List.Vector (BitVec 8) 128}
    (hab : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (habAlign : (ab 0).toNat % 16 = 0)
    (hTerm : Mlkem768DecapsTerminates dkVec)
    (hDkBnd : dkPtr.toNat + 2400 ≤ 2 ^ 64)
    (hCt1Bnd : ct1Ptr.toNat + 960 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 25792 ∗
      ptsTo dkPtr dqDk dkVec.toList ∗
      ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
      ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗
      ptsToUninit sretPtr 32 ∗
      decaps768RoData pl) ⊢
    arm64WpPromotedBlock (decaps768EnvCtx pl) { tlsBase := 0#64 } ab onExit
      mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
      ((decaps768V4Spec pl dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec).post
        [.int .w64 sretPtr, .int .w64 dkPtr, .int .w64 ct1Ptr, .int .w64 ct2Ptr])
      ((decaps768V4Spec pl dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec).post
        [.int .w64 sretPtr, .int .w64 dkPtr, .int .w64 ct1Ptr, .int .w64 ct2Ptr])
      0 [.int .w64 sretPtr, .int .w64 dkPtr, .int .w64 ct1Ptr, .int .w64 ct2Ptr] [] := by
  let env := decaps768EnvCtx pl
  let zetasPtr := pl.atomAddr zetasAtom.id
  let ro5c0Ptr := pl.atomAddr libcrux_ml_kem_cst16_off5c0Atom.id
  let ro5d0Ptr := pl.atomAddr libcrux_ml_kem_cst16_off5d0Atom.id
  let dkBs := dkVec.toList; let ct1Bs := ct1Vec.toList; let ct2Bs := ct2Vec.toList
  let ctBs := ct1Bs ++ ct2Bs
  have hDkLen : dkBs.length = 2400 := dkVec.2
  have hCt1Len : ct1Bs.length = 960 := ct1Vec.2
  have hCt2Len : ct2Bs.length = 128 := ct2Vec.2
  have hCtLen : ctBs.length = 1088 := by simp [ctBs, hCt1Len, hCt2Len]
  let F1 :=
    ptsToUninit sretPtr 32 ∗ decaps768SampleRodataSep env ∗ decaps768ReencNoiseRodataSep env ∗
    ptsTo ro5c0Ptr .discarded libcrux_ml_kem_cst16_off5c0Atom.bytes ∗
    ptsTo ro5d0Ptr .discarded libcrux_ml_kem_cst16_off5d0Atom.bytes
  -- Phase 1 (`b0 → b76`): CPA-PKE decryption producing `m'`
  unfold decaps768RoData
  refine Entails.trans (by dsimp only [env, cpaRoData, F1, zetasPtr, ro5c0Ptr, ro5d0Ptr, dkBs, ct1Bs, ct2Bs]; sep_perm)
    (decaps768V5_cpaDec_ok (envCtx := env) (cfg := { tlsBase := 0#64 }) (ab := ab)
      (dqDk := dqDk) (dqCt1 := dqCt1) (dqCt2 := dqCt2) (dqZ := .discarded)
      (dkBs := dkBs) (ct1Bs := ct1Bs) (ct2Bs := ct2Bs) (F := F1)
      (decaps768_cpaDec_calls_ok pl dqCt1) (decaps768_cpaDec_syms_ok pl)
      hab hDkBnd hDkLen hCt1Bnd hCt1Len hCt2Len fun stack1 m' hS1 => ?_)
  have hm'Eq : m' = indCpaDecrypt 3 10 4 (dkBs.take 1152) ctBs :=
    hS1.mPrime_def.trans (decaps768CpaDecMsg_eq_indCpaDecrypt hCt1Len hCt2Len)
  have hm'Len : m'.length = 32 := by
    rw [hm'Eq]; unfold indCpaDecrypt; exact compressAndEncode_length 1 _
  -- Phase 2 (`b76 → b85`): `m'` spill, `G(m' || H(pk))`, `J(z || ct)`, `t_hat[0..2]` deserialize
  let F2 := ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗ cpaRoData pl ∗ F1
  refine Entails.trans (by dsimp only [F2, cpaRoData]; sep_perm)
    (decaps768V5_hashDeser_ok (envCtx := env) (cfg := { tlsBase := 0#64 }) (ab := ab)
      (dkPtr := dkPtr) (zetasPtr := zetasPtr) (dqDk := dqDk)
      (dkBs := dkBs) (ctBs := ctBs) (m' := m') (stackIn := stack1) (regs := []) (F := F2)
      (decaps768_hashDeser_calls_ok pl) hab hS1.len hDkLen hCtLen hm'Len
      hS1.hpkPtr_eq hS1.zPtr_eq hS1.ro3c0_eq hS1.ct3472_eq hS1.mPrime_eq
      fun stack2 hS2 => ?_)
  have hP12 : ∀ off len, off + len ≤ 25792 →
      (∀ i, off ≤ i → i < off + len → ¬ hashDeserWritten i) →
      (stack2.drop off).take len = (stack1.drop off).take len := fun off len _ hD =>
    drop_take_eq_of_getElem? fun i h1 h2 => hS2.preserved i (by omega) (hD i h1 h2)
  -- Phase 3 (`b85 → b224`): copy `t2`, sample `3 × 3` matrix `A^T`
  let t2 : Poly16 := (byteDecodeMod 12 ((dkBs.drop 1920).take 384)).map (BitVec.ofNat 16 ·)
  let F3 :=
    ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗ cpaRoData pl ∗
    ptsToUninit sretPtr 32 ∗ decaps768ReencNoiseRodataSep env ∗
    ptsTo ro5c0Ptr .discarded libcrux_ml_kem_cst16_off5c0Atom.bytes ∗
    ptsTo ro5d0Ptr .discarded libcrux_ml_kem_cst16_off5d0Atom.bytes
  refine Entails.trans (by dsimp only [F2, F1, F3]; sep_perm)
    (decaps768V5_sample_ok (envCtx := env) (cfg := { tlsBase := 0#64 }) (ab := ab)
      (dkPtr := dkPtr) (zetasPtr := zetasPtr) (dqDk := dqDk)
      (dkBs := dkBs) (t2Bytes := poly16ToBytes t2) (stackIn := stack2) (regs := []) (F := F3)
      (decaps768_sample_calls_ok pl) habAlign hab hDkLen (Mlkem768DecapsTerminates_matrix hTerm)
      hS2.len hS2.ptr240_eq
      (by rw [hP12 248 8 (by decide) (fun i _ _ h => by unfold hashDeserWritten at h; omega), hS1.ptr248_eq])
      (by rw [hP12 2080 8 (by decide) (fun i _ _ h => by unfold hashDeserWritten at h; omega), hS1.dkPtr_eq])
      hS2.t2_scratch_eq
      fun stack3 aMat hS3 => ?_)
  have hP23 : ∀ off len, off + len ≤ 25792 →
      (∀ i, off ≤ i → i < off + len → ¬ sampleWritten i) →
      (stack3.drop off).take len = (stack2.drop off).take len := fun off len _ hD =>
    drop_take_eq_of_getElem? fun i h1 h2 => hS3.preserved i (by omega) (hD i h1 h2)
  have hP13 : ∀ off len, off + len ≤ 25792 →
      (∀ i, off ≤ i → i < off + len → ¬ hashDeserWritten i ∧ ¬ sampleWritten i) →
      (stack3.drop off).take len = (stack1.drop off).take len := fun off len hB hD =>
    (hP23 off len hB fun i h1 h2 => (hD i h1 h2).2).trans (hP12 off len hB fun i h1 h2 => (hD i h1 h2).1)
  have hRhoLen : ((dkBs.drop 2304).take 32).length = 32 := by simp [hDkLen]
  let kr := sha3_512List (m' ++ (dkBs.drop 2336).take 32)
  let kGood := kr.take 32; let rCoins := (kr.drop 32).take 32
  let kRej := shake256List 32 ((dkBs.drop 2368).take 32 ++ ctBs)
  let rho := (dkBs.drop 2304).take 32
  let ft0 := byteDecodeMod 12 ((dkBs.drop 1152).take 384)
  let ft1 := byteDecodeMod 12 ((dkBs.drop 1536).take 384)
  let ft2 := byteDecodeMod 12 ((dkBs.drop 1920).take 384)
  let t0 : Poly16 := ft0.map (BitVec.ofNat 16 ·)
  let t1 : Poly16 := ft1.map (BitVec.ofNat 16 ·)
  let fa := fun r c : Fin 3 => sampleNtt (rho ++ [BitVec.ofNat 8 r.val, BitVec.ofNat 8 c.val])
  let fr := fun i : Fin 3 => polyNtt (samplePolyCbd2 (shake256List 128 (rCoins ++ [BitVec.ofNat 8 i.val])))
  let fe1 := fun i : Fin 3 => samplePolyCbd2 (shake256List 128 (rCoins ++ [BitVec.ofNat 8 (3 + i.val)]))
  have hKrLen : kr.length = 64 := sha3_512List_length _
  have hKGoodLen : kGood.length = 32 := by simp [kGood, hKrLen]
  have hCoinsLen : rCoins.length = 32 := by simp [rCoins, hKrLen]
  have hKRejLen : kRej.length = 32 := shake256List_length 32 _
  have hT0Spec := byteDecodeMod12_poly16_spec ((dkBs.drop 1152).take 384)
  have hT1Spec := byteDecodeMod12_poly16_spec ((dkBs.drop 1536).take 384)
  have hT2Spec := byteDecodeMod12_poly16_spec ((dkBs.drop 1920).take 384)
  have hNoiseSpec := reencNoisePoly_spec hCoinsLen
  have hRRepr : ∀ i : Fin 3, PolyRepresents (reencNoiseRHat rCoins i) (fr i) := fun i => by
    have h := (hNoiseSpec.1 i).2.2.2; rwa [sampleVecCbd2_3_sHat_getD hCoinsLen i] at h
  have hE1Repr : ∀ i : Fin 3, PolyRepresents (reencNoiseE1 rCoins i) (fe1 i) := fun i => by
    have h := (hNoiseSpec.2.1 i).2.2; rwa [sampleVecCbd2_3_e1_getD hCoinsLen i] at h
  refine Entails.trans
    (by dsimp only [F3]; rw [cpaRo_eq_zetas_sep pl]; dsimp only [env, zetasPtr, ro5c0Ptr, ro5d0Ptr, dkBs, ct1Bs, ct2Bs]; sep_perm)
    (decaps768_v5_phase456
      (dkBs := dkBs) (ct1Bs := ct1Bs) (ct2Bs := ct2Bs)
      (kGood := kGood) (rCoins := rCoins) (kRej := kRej)
      (outBs := (mlkem768Incremental.decaps dkVec ct1Vec ct2Vec).toList)
      (t0 := t0) (t1 := t1) (t2 := t2) (ft0 := ft0) (ft1 := ft1) (ft2 := ft2)
      (fa := fa) (fr := fr) (fe1 := fe1) (fe2 := samplePolyCbd2 (shake256List 128 (rCoins ++ [6#8])))
      hab hS3.len hm'Len hCtLen hKGoodLen hCoinsLen hKRejLen
      (by rw [hP23 8 128 (by decide) (fun i _ _ h => by unfold sampleWritten at h; omega), hS2.mSpill_eq]; rfl)
      (by rw [hP13 136 8 (by decide) (fun i _ _ => ⟨fun h => by unfold hashDeserWritten at h; omega, fun h => by unfold sampleWritten at h; omega⟩), hS1.sretPtr_eq])
      (by rw [hP13 144 16 (by decide) (fun i _ _ => ⟨fun h => by unfold hashDeserWritten at h; omega, fun h => by unfold sampleWritten at h; omega⟩), hS1.ro400_eq])
      (by rw [hP13 160 16 (by decide) (fun i _ _ => ⟨fun h => by unfold hashDeserWritten at h; omega, fun h => by unfold sampleWritten at h; omega⟩), hS1.ro3f0_eq])
      (by rw [hP13 576 16 (by decide) (fun i _ _ => ⟨fun h => by unfold hashDeserWritten at h; omega, fun h => by unfold sampleWritten at h; omega⟩), hS1.ro3e0_eq])
      (by rw [hP13 592 16 (by decide) (fun i _ _ => ⟨fun h => by unfold hashDeserWritten at h; omega, fun h => by unfold sampleWritten at h; omega⟩), hS1.ro3d0_eq])
      (by rw [hP13 3472 1088 (by decide) (fun i _ _ => ⟨fun h => by unfold hashDeserWritten at h; omega, fun h => by unfold sampleWritten at h; omega⟩), hS1.ct3472_eq])
      (by rw [hP23 4624 32 (by decide) (fun i _ _ h => by unfold sampleWritten at h; omega), hS2.kGood_eq])
      (by rw [hP23 4656 32 (by decide) (fun i _ _ h => by unfold sampleWritten at h; omega), hS2.coins_eq]
          exact (List.take_of_length_le (by rw [List.length_drop, sha3_512List_length])).symm)
      (by rw [hP23 11984 512 (by decide) (fun i _ _ h => by unfold sampleWritten at h; omega), hS2.t0_eq])
      (by rw [hP23 12496 512 (by decide) (fun i _ _ h => by unfold sampleWritten at h; omega), hS2.t1_eq])
      hS3.t2_eq hT0Spec.1 hT1Spec.1 hT2Spec.1 hT0Spec.2 hT1Spec.2 hT2Spec.2
      hS3.aMat_eq hS3.aMat_bound
      (fun r c => by have h := hS3.aMat_repr r c; rwa [sampleMatrix3_false_getD hRhoLen r c] at h)
      (by rw [hP23 25744 32 (by decide) (fun i _ _ h => by unfold sampleWritten at h; omega), hS2.kRej_eq])
      hRRepr hE1Repr hNoiseSpec.2.2.2.2
      (decaps768_pipeline_eq_fin dkVec ct1Vec ct2Vec hm'Eq))

end BodyIrred

/-! ## 3. Public Top-Level Contracts (`decapsulate_neon_ok`, Terminating & Unconditional `mlkemDecapsSym`) -/

/-- Full `AbiCallOk` on `decapsulateNeonAtom`, discharging all 6 phases via ProofLib V5
    (`mlkemV5Decaps768_lowerSoundWith_liveVeneers`). -/
theorem decapsulate_neon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (stackNeed : Nat)
    (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400)
    (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128)
    (hstack : 27088 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.atomAddr decapsulateNeonAtom.id)
      (Decaps768LoadedCtx pl)
      (mlKemDecapsNeonSpec stackNeed dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec) := by
  let v4Spec := decaps768V4Spec pl dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec
  have hOk : AbiCallOk onExit (pl.atomAddr decapsulateNeonAtom.id) (Decaps768LoadedCtx pl)
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec mlkemV5Decaps768_cc 27088 v4Spec) .sysv := by
    refine abiCallOk_of_funcIR_promoted_noTpidrWith decaps768V5_keptPlan_valid
      (decaps768_lowerSound hpl) v4Spec fun args ab hAbLayout hAbB => ?_
    dsimp only [v4Spec, decaps768V4Spec]
    rw [planKeptRes_decaps768Plan ab]
    have hab : (ab 0).toNat + 25792 ≤ 2 ^ 64 := hAbB 0 { size := 25792, align := 16 } rfl
    have habAlign : (ab 0).toNat % 16 = 0 := frameChunksAbLayout_decaps768_align hAbLayout
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hArgs, hTerm, hDkBnd, hCt1Bnd, _, _⟩ => ?_
    subst hArgs
    refine Entails.trans (by sep_perm)
      (decaps768_v5_body hab habAlign hTerm hDkBnd hCt1Bnd)
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  dsimp only [mlKemDecapsNeonSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = sretPtr ∧ rb.x1 = dkPtr ∧ rb.x2 = ct1Ptr ∧ rb.x3 = ct2Ptr ∧
        Mlkem768DecapsTerminates dkVec ∧
        dkPtr.toNat + 2400 ≤ 2 ^ 64 ∧ ct1Ptr.toNat + 960 ≤ 2 ^ 64 ∧
        ct2Ptr.toNat + 128 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo dkPtr dqDk dkVec.toList ∗ ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
        ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗ ptsToUninit sretPtr 32))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hTerm, hDkBnd, hCt1Bnd, hCt2Bnd, hSretBnd⟩ => ?_
  refine Reaches.conseq ?_
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
        dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, decaps768V4Spec]
        exact Entails.rfl)))))
    (hOk rb cap hsp (Nat.le_trans hstack hcap))
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, decaps768V4Spec,
    readCallConvArgs, mlkemV5Decaps768_cc]
  have hctxRo : Decaps768LoadedCtx pl ⊢ Decaps768LoadedCtx pl ∗ decaps768RoData pl :=
    ctx_dup_right (decaps768LoadedCtx_roData pl)
  refine Entails.trans (sepConj_mono_left _ hctxRo) ?_
  have hPure :
      List.map (ProofLib.Arm64.V4.Arm64Loc.readMachineRegs rb) [.x0, .x1, .x2, .x3] =
        [Val.int .w64 sretPtr, Val.int .w64 dkPtr, Val.int .w64 ct1Ptr, Val.int .w64 ct2Ptr] ∧
      Mlkem768DecapsTerminates dkVec ∧
      dkPtr.toNat + 2400 ≤ 2 ^ 64 ∧ ct1Ptr.toNat + 960 ≤ 2 ^ 64 ∧
      ct2Ptr.toNat + 128 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 :=
    ⟨by change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2, Val.int .w64 rb.x3] = _;
        rw [hx0, hx1, hx2, hx3],
     hTerm, hDkBnd, hCt1Bnd, hCt2Bnd, hSretBnd⟩
  refine Entails.trans (pure_sepConj_intro_left hPure Entails.rfl) ?_
  sep_perm

/-- Terminating `AbiCallOk` on `decapsulateWrapperAtom` under `hterm : Mlkem768DecapsTerminates dkVec`. -/
theorem mlkem768_decapsulate_term_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (stackNeed : Nat)
    (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400)
    (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128)
    (hterm : Mlkem768DecapsTerminates dkVec)
    (hstack : 27088 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.atomAddr decapsulateWrapperAtom.id)
      (Decaps768LoadedCtx pl)
      (mlKemDecapsCallSpec mlkem768Incremental stackNeed dkPtr ct1Ptr ct2Ptr sretPtr
        dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec) :=
  decapsulate_wrapper_ok hpl stackNeed dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2
    dkVec ct1Vec ct2Vec hterm
    (decapsulate_neon_ok hpl stackNeed dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2
      dkVec ct1Vec ct2Vec hstack)

/-- **(a) Terminating Symbol Contract**: `AbiCallOk` at `pl.symAddr mlkemDecapsSym` for arbitrary
    context `ctx ⊢ Decaps768LoadedCtx pl` when `Mlkem768DecapsTerminates dkVec` holds. -/
theorem mlkem768_decapsulate_term_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    (hpl : Decaps768Placement pl) (hctx : ctx ⊢ Decaps768LoadedCtx pl)
    (stackNeed : Nat) (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400)
    (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128)
    (hterm : Mlkem768DecapsTerminates dkVec)
    (hstack : 27088 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr mlkemDecapsSym) ctx
      (mlKemDecapsCallSpec mlkem768Incremental stackNeed dkPtr ct1Ptr ct2Ptr sretPtr
        dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec) := by
  have hsym : pl.symAddr mlkemDecapsSym = pl.atomAddr decapsulateWrapperAtom.id := hpl.sym_decaps
  rw [hsym]
  exact AbiCallOk.mono_ctx hctx
    (mlkem768_decapsulate_term_atom_ok hpl stackNeed dkPtr ct1Ptr ct2Ptr sretPtr
      dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec hterm hstack)

/-- 0-step `SampleNttStuckPost` divergence discharge at `pl.symAddr mlkemDecapsSym` when
    `¬ Mlkem768DecapsTerminates dkVec`. -/
theorem mlkem768_decapsulate_reaches_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {dqDk : Dfrac} {dkVec : List.Vector (BitVec 8) 2400}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hdiv : ¬ Mlkem768DecapsTerminates dkVec) :
    Reaches onExit (pl.symAddr mlkemDecapsSym)
      (SampleNttExcuseCtx onExit pl ∗ regsOwn rb ∗ ptsTo rb.x0 dqDk dkVec.toList ∗ R) post := by
  refine reaches_of_sampleNttStuck (pl := pl) (R := emp) ?_
  rw [sepConj_emp]
  refine sepConj_mono_right _ ?_
  unfold SampleNttStuckPost
  refine Entails.trans ?_ (sepExists_intro _ rb)
  refine Entails.trans ?_ (sepExists_intro _ dqDk)
  refine Entails.trans ?_ (sepExists_intro _ dkVec.toList)
  refine Entails.trans ?_ (sepExists_intro _ R)
  have h5 : ∃ h : dkVec.toList.length = 2400, ¬ Mlkem768DecapsTerminates ⟨dkVec.toList, h⟩ :=
    ⟨dkVec.2, by cases dkVec; exact hdiv⟩
  exact pure_sepConj_intro_left (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h5⟩)))) Entails.rfl

/-- **(b) Unconditional `SampleNttExcuseCtx`-Backed Symbol Contract**:
    `AbiCallOk` at `pl.symAddr mlkemDecapsSym` (`rfl`-matching
    `Spqr.ChunkedRecvDeps.mlKemDecapsCallSpec mlkem768Incremental` at any `27088 ≤ stackNeed`),
    discharging `Mlkem768DecapsTerminates dkVec` via `mlkem768_decapsulate_term_sym_ok` and
    `¬ Mlkem768DecapsTerminates dkVec` in 0 steps via `mlkem768_decapsulate_reaches_stuck`. -/
theorem mlkem768_decapsulate_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    (hpl : Decaps768Placement pl)
    (hctx : ctx ⊢ Decaps768LoadedCtx pl)
    (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    (stackNeed : Nat) (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400)
    (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128)
    (hstack : 27088 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr mlkemDecapsSym) ctx
      (mlKemDecapsCallSpec mlkem768Incremental stackNeed dkPtr ct1Ptr ct2Ptr sretPtr
        dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec) := by
  by_cases hterm : Mlkem768DecapsTerminates dkVec
  · exact mlkem768_decapsulate_term_sym_ok hpl hctx stackNeed dkPtr ct1Ptr ct2Ptr sretPtr
      dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec hterm hstack
  · apply AbiCallOk.of_exact_stack
    intro rb _
    dsimp only [mlKemDecapsCallSpec]
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = dkPtr ∧ rb.x1 = ct1Ptr ∧ rb.x2 = ct2Ptr ∧ rb.x8 = sretPtr ∧
          dkPtr.toNat + 2400 ≤ 2 ^ 64 ∧ ct1Ptr.toNat + 960 ≤ 2 ^ 64 ∧
          ct2Ptr.toNat + 128 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
          (ptsTo dkPtr dqDk dkVec.toList ∗ ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
            ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗ ptsToUninit sretPtr 32)))
      (by sep_perm) ?_
    refine Reaches.pure_left fun ⟨hx0, _, _, _, _, _, _, _⟩ => ?_
    refine Reaches.mono_pre ?_
      (mlkem768_decapsulate_reaches_stuck (rb := rb) (dqDk := dqDk) (dkVec := dkVec)
        (R := StackBelow rb.sp stackNeed ∗ ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
              ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗ ptsToUninit sretPtr 32)
        hterm)
    rw [← hx0]
    exact Entails.trans (sepConj_mono_left _ hexc) (by sep_perm)

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Top
