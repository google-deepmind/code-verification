/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 -- proof-setup: allow-public-import
import ProofLib.Arm64.V4
import ProofLib.Arm64.V4.Arm64ShallowBridges
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust.Proofs.Contracts
import GeneratedLean.CryptoAtoms
import GeneratedLean.VDec.MlKemV5KyberDecDecomp
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase
import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize
import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsPure
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Noise
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5CpaDec
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5HashDeser
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5Sample
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5ReencNoise
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5ReencU
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5ReencV

/-!
# End-to-End ProofLib V5 Assembly for `mlkem1024::kyber::decapsulate` (`KyberDecapsTop`)

Stitches all 6 verified ProofLib V5 phases of `neon::kyber_decapsulate`
(`KyberDecV5CpaDec` → `KyberDecV5HashDeser` → `KyberDecV5Sample` → `KyberDecV5ReencNoise`
→ `KyberDecV5ReencU` → `KyberDecV5ReencV`) together with
`GeneratedLean.VDec.MlKemV5KyberDecDecomp.mlkemV5KyberDec_lowerSoundWith_liveVeneers`,
`KyberDecapsPure.kyber1024Decaps_pipeline_eq`, and
`KyberEncapsGlue0.kyber_decapsulate_wrapper_ok` to establish `kyber_decapsulate_neon_ok`
and `kyber_decapsulate_ok`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsTop

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiFlavor AbiSpec Dfrac Entails MachineRegs Reaches SepPersistent SepProp
  bupd_frame_l emp pers_dup ptsTo ptsToUninit pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_mono
)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open AtomSep.ObjLink (
  AtomId CodeAtomLoaded LinkPlacement ObjDataAtom RODataAtomLoaded TargetRef
  roDataAtomLoaded_noRelocs
)
open ProofLib.V4 (AllocaId CallConv CallConvId SymId V4CallSpec Val)
open ProofLib.Arm64.V4 (
  Arm64AtomCalleeDesc Arm64EnvCtx Arm64Loc FrameChunksAbLayout
  abiCallOk_of_abiLowerSoundTermNoTpidrWith allocaRes arm64V4Arch
  atomLiveVeneersLoaded_of_relocs callConvToCallSig? readCallConvArgs readCallConvRets
)
open ProofLib.Arm64.V4.Bridges (shallow_ptsTo_noWrap shallow_ptsToUninit_noWrap)
open ProofLib.Core.V5 (initRegs planKeptRes wpFnTerm_of_wpPromotedBlock)
open ProofLib.Arm64.V5 (arm64WpPromotedBlock boundedAllocas_eq_allocaRes)
open CryptoGames.MLKEM (
  Kyber1024DecapsTerminates Poly Poly16
  byteDecodeMod compressAndEncode decodeAndDecompress
  kyber1024DecapsVec polyAdd polyInvNtt polyNtt polySub
  sampleMatrixWith sampleNtt samplePolyCbd2 vecDotNtt zeroPoly
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  sha3_256List sha3_512List shake256List
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  compressAndEncode_length sha3_512List_length shake256List_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Generated.Crypto (
  cst16_off2110Atom cst16_off2120Atom cst16_off2130Atom cst16_off2140Atom
  cst16_off2150Atom cst16_off2160Atom cst16_off2170Atom cst16_off2180Atom
  cst16_off2190Atom cst16_off21a0Atom cst16_off21b0Atom cst16_off21c0Atom
  cst16_off21d0Atom cst16_off21e0Atom cst16_off21f0Atom cst16_off2200Atom
  cst16_off2210Atom cst16_off2220Atom cst16_off2230Atom cst16_off2240Atom
  cst16_off2250Atom cst16_off2260Atom cst16_off2270Atom cst16_off2280Atom
  cst16_off2290Atom cst16_off22a0Atom cst16_off22b0Atom cst16_off22c0Atom
  cst16_off22d0Atom cst16_off22e0Atom cst16_off22f0Atom cst16_off2300Atom
  cst16_off2310Atom cst16_off2320Atom cst16_off2330Atom
  cst8_off118Atom cst8_off120Atom cst8_off128Atom cst8_off130Atom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom
)
open GeneratedLean.VDec.MlKemV5KyberDecDecomp (
  mlkemV5KyberDec_cc mlkemV5KyberDec_ccTable mlkemV5KyberDec_hints mlkemV5KyberDec_l1
  mlkemV5KyberDec_lowerSoundWith_liveVeneers
)
open VerifiedLibraries.MuslRust (memcpySpec memsetSpec memsetUninitSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccak2_136_06Atom keccak2_136_1fAtom keccak2_72_06Atom keccakRcAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccak2_136_06SingleSpec keccak2_136_1fSingleSpec
  keccak2_136_1fSpec keccak2_72_06SingleSpec keccakSlicePairBytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (
  abiCallOk_absorb_ctx fnSpecAt_of_abiCallOk_v4_cc memcpyFullV4Spec ptsTo_to_uninit_exact
)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (
  deserialize5Out_eq_chunk deserialize5Spec deserialize5Sym deserialize11Sym
)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize (
  deserialize11Out_eq_chunk deserialize11Spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps (compareCiphertextsSelectSharedSecretSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberDecapsAtom kyberDecapsNeonAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (KyberDecapsRodataCtx zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (poly16ToBytes poly16ToBytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024LoadedCtx Kyber1024Placement decapsNeonCallOffs
  kyberCtx_compare_select_ok kyberCtx_deserialize11_ok kyberCtx_deserialize5_ok
  kyberCtx_keccak2_136_06_single_ok kyberCtx_keccak2_136_1f_ok
  kyberCtx_keccak2_136_1f_single_ok kyberCtx_keccak2_72_06_single_ok
  kyberCtx_memcpy_ok kyberCtx_memset_ok kyberCtx_memset_uninit_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (
  kyberDecapsNeonSpec kyberDecapsSpec kyber_decapsulate_wrapper_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsPure (kyber1024Decaps_pipeline_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure (
  sampleVecCbd2_4_0_map_ntt sampleVecCbd2_4_4_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure (byteDecodeMod12_poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (keptAllocaPlan)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Noise (
  kyberEncE1 kyberEncE2 kyberEncNoise_pure_spec kyberEncRHat
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5CpaDec (
  KyberDecCpaDecCallsOk KyberDecCpaDecRoMem KyberDecCpaDecStack KyberDecCpaDecSymsOk
  kyberDecCpaDecMsg kyberDecCpaDecMsg_length
  kyberDecDeserialize11V4Spec kyberDecDeserialize5V4Spec
  kyberDecMemsetFullV4Spec kyberDecMemsetUninitV4Spec
  kyberDecV5_cpaDec_ok kyberDecV5_keptPlan_valid
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5HashDeser (
  KyberDecHashDeserCallsOk kyberDecHashDeserWritten
  kyberDecKeccak136_1fSingleFullV4Spec kyberDecKeccak72_06SingleFullV4Spec
  kyberDecMSpillBytes kyberDecV5_hashDeser_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5Sample (
  KyberDecSampleCallsOk kyberDecSampleRoSep kyberDecSampleWritten kyberDecV5_sample_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5ReencNoise (
  KyberDecReencKeccak136_1fOk KyberDecReencMemcpy10272Ok
  KyberDecReencMemset1568Ok KyberDecReencMemset2048Ok
  kyberDecReencNoiseRoSep kyberDecReencNoiseWritten kyberDecV5_reencNoise_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5ReencU (
  KyberDecReencUCallsOk kyberDecReencURoSep kyberDecReencUWritten
  kyberDecSer11PolyBytes kyberDecSer11PolyBytes_eq_compressAndEncode
  kyberDecUPoly kyberDecUPoly_spec kyberDecV5_reencU_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5ReencV (
  KyberDecReencVCallsOk kyberDecCtSelectV4Spec
  kyberDecKeccak136_06SingleFullV4Spec kyberDecReencVRoSep kyberDecV5_reencV_ok
)

/-! ## 1. Symbol Table, V5 Environment Context, & Live Veneers -/

private def kyberDecSymAtomAndOff (s : SymId) : Option (AtomId × Nat) :=
  match s with
  | 1  => some (cst16_off2110Atom.id, 0)
  | 3  => some (cst16_off2120Atom.id, 0)
  | 4  => some (cst16_off2130Atom.id, 0)
  | 6  => some (zetaAtom.id, 0)
  | 8  => some (zetaAtom.id, 134)
  | 9  => some (cst16_off2140Atom.id, 0)
  | 10 => some (zetaAtom.id, 248)
  | 11 => some (cst16_off2150Atom.id, 0)
  | 12 => some (zetaAtom.id, 124)
  | 13 => some (cst16_off2160Atom.id, 0)
  | 14 => some (cst16_off2170Atom.id, 0)
  | 17 => some (cst16_off2180Atom.id, 0)
  | 18 => some (cst16_off2190Atom.id, 0)
  | 19 => some (keccakRcAtom.id, 0)
  | 20 => some (cst16_off21a0Atom.id, 0)
  | 21 => some (cst16_off21c0Atom.id, 0)
  | 22 => some (cst16_off21b0Atom.id, 0)
  | 23 => some (cst16_off2210Atom.id, 0)
  | 24 => some (cst16_off2250Atom.id, 0)
  | 25 => some (cst16_off2260Atom.id, 0)
  | 26 => some (cst16_off2270Atom.id, 0)
  | 27 => some (cst16_off2280Atom.id, 0)
  | 28 => some (cst16_off2290Atom.id, 0)
  | 29 => some (cst16_off22a0Atom.id, 0)
  | 30 => some (cst16_off22b0Atom.id, 0)
  | 31 => some (cst16_off22c0Atom.id, 0)
  | 32 => some (cst16_off22d0Atom.id, 0)
  | 33 => some (cst16_off22e0Atom.id, 0)
  | 34 => some (cst16_off22f0Atom.id, 0)
  | 35 => some (cst16_off2300Atom.id, 0)
  | 36 => some (cst16_off2310Atom.id, 0)
  | 37 => some (cst16_off21d0Atom.id, 0)
  | 38 => some (cst16_off21e0Atom.id, 0)
  | 39 => some (cst16_off21f0Atom.id, 0)
  | 40 => some (cst16_off2200Atom.id, 0)
  | 41 => some (cst16_off2220Atom.id, 0)
  | 42 => some (cst16_off2230Atom.id, 0)
  | 43 => some (cst16_off2240Atom.id, 0)
  | 44 => some (cst16_off2320Atom.id, 0)
  | 45 => some (cst8_off128Atom.id, 0)
  | 46 => some (cst8_off120Atom.id, 0)
  | 47 => some (cst8_off118Atom.id, 0)
  | 48 => some (cst16_off2330Atom.id, 0)
  | 49 => some (cst8_off130Atom.id, 0)
  | _  => none

private def kyberDecSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match kyberDecSymAtomAndOff s with
  | some (aid, 0) => pl.atomAddr aid
  | some (aid, off) => pl.atomAddr aid + BitVec.ofNat 64 off
  | none => 0#64

private def kyberDecCalleeStack (_ : Arm64AtomCalleeDesc) : Nat := 1136

private def kyberDecEnvCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := kyberDecSymAddr pl
  calls := fun sym ccId spec =>
    ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc) (sig : CallSig),
      desc ∈ mlkemV5KyberDec_hints.callees →
      desc.sym = sym → desc.ccId = ccId →
      mlkemV5KyberDec_ccTable.lookup ccId = some calleeCc →
      callConvToCallSig? calleeCc (kyberDecCalleeStack desc) desc.flavor = some sig →
      Kyber1024LoadedCtx pl ⊢
        FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)
  callsInd := fun _ _ _ => False

private theorem kyberDec_liveVeneers_ok {pl : LinkPlacement} (hpl : Kyber1024Placement pl) :
    Kyber1024LoadedCtx pl ⊢
      ProofLib.Arm64.V4.AtomLiveVeneersLoaded kyberDecapsNeonAtom mlkemV5KyberDec_hints pl := by
  have hSub :
      kyberDecapsNeonAtom.relocs.all (fun r =>
        if (r.kind == .call26 || r.kind == .jump26) &&
           mlkemV5KyberDec_hints.blocks.any (fun bh =>
             !bh.dead && bh.off ≤ r.offset && r.offset < bh.off + 4 * bh.insnsLen)
        then decapsNeonCallOffs.contains r.offset
        else true) = true := by
    decide +kernel
  refine Entails.trans (Q := emp) (by sep_cancel) ?_
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  have hMem := List.all_eq_true.mp hSub r hr
  have hK : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  have hL :
      mlkemV5KyberDec_hints.blocks.any (fun bh =>
        !bh.dead && bh.off ≤ r.offset && r.offset < bh.off + 4 * bh.insnsLen) = true := by
    rcases hlive with ⟨bh, hbh, hnd, hlo, hhi⟩
    refine List.any_eq_true.mpr ⟨bh, hbh, ?_⟩
    simp only [hnd, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    omega
  simp only [hK, hL, Bool.and_true, ↓reduceIte, List.contains_eq_mem] at hMem
  exact hpl.veneer_decaps r.offset (by simpa using hMem)

private theorem kyberDec_syms_ok (pl : LinkPlacement) :
    ∀ desc ∈ mlkemV5KyberDec_hints.syms,
      kyberDecSymAddr pl desc.sym = pl.resolveTarget desc.target desc.addend := by
  have hAll :
      mlkemV5KyberDec_hints.syms.all (fun d =>
        match kyberDecSymAtomAndOff d.sym, d.target with
        | some (aid, off), .atom aid' 0 => aid == aid' && (off : Int) == d.addend
        | _, _ => false) = true := by
    decide +kernel
  intro desc hmem
  have h := List.all_eq_true.mp hAll desc hmem
  dsimp only [kyberDecSymAddr]
  cases hS : kyberDecSymAtomAndOff desc.sym with
  | none => simp [hS] at h
  | some p =>
    rcases p with ⟨aid, off⟩
    cases hT : desc.target with
    | atom aid' n =>
      cases n with
      | zero =>
        simp only [hS, hT, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, hOff⟩
        rw [← hOff]
        cases off with
        | zero => simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        | succ k =>
          change pl.atomAddr aid + BitVec.ofNat 64 (k + 1) =
            pl.resolveTarget (TargetRef.atom aid 0) ↑(k + 1)
          simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
          congr 1
      | succ _ => simp [hS, hT] at h
    | sym _ _ => simp [hS, hT] at h

private theorem kyberDec_dataRefs_ok (pl : LinkPlacement) :
    ∀ desc ∈ mlkemV5KyberDec_hints.dataRefs,
      kyberDecSymAddr pl desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
  have hAll :
      mlkemV5KyberDec_hints.dataRefs.all (fun d =>
        match kyberDecSymAtomAndOff d.sym, d.target with
        | some (aid, 0), .atom aid' 0 => aid == aid' && d.addend == 0 && d.symAddend == 0
        | _, _ => false) = true := by
    decide +kernel
  intro desc hmem
  have h := List.all_eq_true.mp hAll desc hmem
  dsimp only [kyberDecSymAddr]
  cases hS : kyberDecSymAtomAndOff desc.sym with
  | none => simp [hS] at h
  | some p =>
    rcases p with ⟨aid, off⟩
    cases hT : desc.target with
    | atom aid' n =>
      cases n with
      | zero =>
        by_cases hOff : off = 0
        · subst hOff
          simp only [hS, hT, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨rfl, hAdd⟩, hSAdd⟩
          rw [hAdd, hSAdd]
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        · simp [hS, hT, hOff] at h
      | succ _ => simp [hS, hT] at h
    | sym _ _ => simp [hS, hT] at h

private theorem kyberDec_callee_not_weak (pl : LinkPlacement) :
    ∀ desc ∈ mlkemV5KyberDec_hints.callees, pl.isUndefWeakTarget desc.target = false := by
  have hAll :
      mlkemV5KyberDec_hints.callees.all (fun d =>
        match d.target with
        | .sym _ true => false
        | _ => true) = true := by
    decide +kernel
  intro desc hmem
  have h := List.all_eq_true.mp hAll desc hmem
  cases hT : desc.target with
  | sym s w =>
    cases w
    · simp [LinkPlacement.isUndefWeakTarget]
    · simp [hT] at h
  | atom _ _ => simp [LinkPlacement.isUndefWeakTarget]

private theorem kyberDec_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) :
    ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr kyberDecapsNeonAtom.id)
      (Kyber1024LoadedCtx pl) (kyberDecEnvCtx onExit pl) mlkemV5KyberDec_cc
      (mlkemV5KyberDec_hints.frameSize + 1136) .sysv
      (FrameChunksAbLayout mlkemV5KyberDec_hints.frameSize mlkemV5KyberDec_hints.chunks)
      mlkemV5KyberDec_l1 := by
  refine mlkemV5KyberDec_lowerSoundWith_liveVeneers onExit pl (Kyber1024LoadedCtx pl)
    (kyberDecEnvCtx onExit pl) 1136 kyberDecCalleeStack
    (by dsimp only [Kyber1024LoadedCtx]; sep_cancel)
    (kyberDec_liveVeneers_ok hpl)
    (fun _ _ => Nat.le_refl 1136)
    ?_ (kyberDec_syms_ok pl) (kyberDec_dataRefs_ok pl)
  intro desc calleeCc sig spec hmem hcc hsig hcall
  exact ⟨kyberDec_callee_not_weak pl desc hmem, hcall desc calleeCc sig hmem rfl rfl hcc hsig⟩

/-! ## 2. Persistent `.rodata` Projections & Callee Contract Bridges -/

private theorem ro_ptsTo {atom : ObjDataAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = [] := by decide +kernel)
    (hlen : atom.bytes.length = atom.size := by decide +kernel) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
  roDataAtomLoaded_noRelocs hnorel hlen

private theorem ctx_cpaDecRoMem (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢
      KyberDecCpaDecRoMem
        (kyberDecSymAddr pl 1) (kyberDecSymAddr pl 3) (kyberDecSymAddr pl 4)
        (kyberDecSymAddr pl 6) (kyberDecSymAddr pl 9) (kyberDecSymAddr pl 11)
        (kyberDecSymAddr pl 13) (kyberDecSymAddr pl 14) .discarded := by
  dsimp only [Kyber1024LoadedCtx, KyberDecapsRodataCtx, KyberDecCpaDecRoMem,
    kyberDecSymAddr, kyberDecSymAtomAndOff]
  refine Entails.trans (Q :=
      RODataAtomLoaded cst16_off2110Atom pl ∗ RODataAtomLoaded cst16_off2120Atom pl ∗
      RODataAtomLoaded cst16_off2130Atom pl ∗ RODataAtomLoaded zetaAtom pl ∗
      RODataAtomLoaded cst16_off2140Atom pl ∗ RODataAtomLoaded cst16_off2150Atom pl ∗
      RODataAtomLoaded cst16_off2160Atom pl ∗ RODataAtomLoaded cst16_off2170Atom pl)
    (by sep_cancel) ?_
  repeat' apply sepConj_mono
  all_goals exact ro_ptsTo

private theorem ctx_sampleRoSep (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ kyberDecSampleRoSep (kyberDecEnvCtx onExit pl) := by
  dsimp only [Kyber1024LoadedCtx, KyberDecapsRodataCtx, kyberDecSampleRoSep,
    kyberDecEnvCtx, kyberDecSymAddr, kyberDecSymAtomAndOff]
  refine Entails.trans (Q :=
      RODataAtomLoaded cst16_off2180Atom pl ∗ RODataAtomLoaded cst16_off2190Atom pl ∗
      RODataAtomLoaded keccakRcAtom pl ∗ RODataAtomLoaded cst16_off21a0Atom pl ∗
      RODataAtomLoaded cst16_off21c0Atom pl ∗ RODataAtomLoaded cst16_off21b0Atom pl)
    (by sep_cancel) ?_
  repeat' apply sepConj_mono
  all_goals exact ro_ptsTo

private theorem ctx_reencNoiseRoSep (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ kyberDecReencNoiseRoSep (kyberDecEnvCtx onExit pl) := by
  dsimp only [Kyber1024LoadedCtx, KyberDecapsRodataCtx, kyberDecReencNoiseRoSep,
    kyberDecEnvCtx, kyberDecSymAddr, kyberDecSymAtomAndOff]
  refine Entails.trans (Q :=
      RODataAtomLoaded cst16_off2210Atom pl ∗ RODataAtomLoaded cst16_off2250Atom pl ∗
      RODataAtomLoaded cst16_off2260Atom pl ∗ RODataAtomLoaded cst16_off2270Atom pl ∗
      RODataAtomLoaded cst16_off2280Atom pl ∗ RODataAtomLoaded cst16_off2290Atom pl ∗
      RODataAtomLoaded cst16_off22a0Atom pl ∗ RODataAtomLoaded cst16_off22b0Atom pl ∗
      RODataAtomLoaded cst16_off22c0Atom pl ∗ RODataAtomLoaded cst16_off22d0Atom pl ∗
      RODataAtomLoaded cst16_off22e0Atom pl ∗ RODataAtomLoaded cst16_off22f0Atom pl ∗
      RODataAtomLoaded cst16_off2300Atom pl ∗ RODataAtomLoaded cst16_off2310Atom pl ∗
      RODataAtomLoaded cst16_off21d0Atom pl ∗ RODataAtomLoaded cst16_off21e0Atom pl ∗
      RODataAtomLoaded cst16_off21f0Atom pl ∗ RODataAtomLoaded cst16_off2200Atom pl ∗
      RODataAtomLoaded cst16_off2220Atom pl ∗ RODataAtomLoaded cst16_off2230Atom pl ∗
      RODataAtomLoaded cst16_off2240Atom pl ∗ RODataAtomLoaded cst16_off2320Atom pl ∗
      RODataAtomLoaded zetaAtom pl)
    (by sep_cancel) ?_
  repeat' apply sepConj_mono
  all_goals exact ro_ptsTo

private theorem ctx_reencURoSep (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢
      kyberDecReencURoSep (kyberDecEnvCtx onExit pl) (kyberDecSymAddr pl 6) .discarded := by
  dsimp only [Kyber1024LoadedCtx, KyberDecapsRodataCtx, kyberDecReencURoSep,
    kyberDecEnvCtx, kyberDecSymAddr, kyberDecSymAtomAndOff]
  refine Entails.trans (Q :=
      RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst8_off128Atom pl ∗
      RODataAtomLoaded cst8_off120Atom pl ∗ RODataAtomLoaded cst8_off118Atom pl)
    (by sep_cancel) ?_
  repeat' apply sepConj_mono
  all_goals exact ro_ptsTo

private theorem ctx_reencVRoSep (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢
      kyberDecReencVRoSep (kyberDecEnvCtx onExit pl) (kyberDecSymAddr pl 6)
        .discarded .discarded .discarded := by
  dsimp only [Kyber1024LoadedCtx, KyberDecapsRodataCtx, kyberDecReencVRoSep,
    kyberDecEnvCtx, kyberDecSymAddr, kyberDecSymAtomAndOff]
  refine Entails.trans (Q :=
      RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2330Atom pl ∗
      RODataAtomLoaded cst8_off130Atom pl)
    (by sep_cancel) ?_
  repeat' apply sepConj_mono
  all_goals exact ro_ptsTo

private theorem abiCallOk_conseq_bupd_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec spec' : AbiSpec} {flavor : AbiFlavor}
    (hneed : spec.stackNeed ≤ spec'.stackNeed)
    (hpre : ∀ rb, spec'.pre rb ⊢ |==> spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ spec'.post rb rb')
    (hok : AbiCallOk onExit entry ctx spec flavor) :
    AbiCallOk onExit entry ctx spec' flavor := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  have h1 := hok rb cap hsp (Nat.le_trans hneed hcap)
  refine Reaches.bupd_left ?_ (Reaches.mono_post ?_ h1)
  · refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _))) ?_
    exact Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _)
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb')))

private theorem abiCallOk_false_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} (sn : Nat) :
    AbiCallOk onExit entry ctx ⟨sn, fun _ => ⌜False⌝, fun _ _ => ⌜False⌝⟩ := by
  rw [AbiCallOk.def_iff]
  intro rb cap _ _
  exact Reaches.mono_pre (by sep_perm) (Reaches.pure_left False.elim)

private theorem kyberDec_callee_dispatch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sym : SymId) (ccId : CallConvId) (tgt : TargetRef) {cc0 : CallConv Arm64Loc}
    {sig0 : CallSig} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hMatch : mlkemV5KyberDec_hints.callees.all (fun d =>
      if d.sym == sym && d.ccId == ccId then
        d.target == tgt && d.addend == 0 && d.flavor == .sysv
      else true) = true)
    (hCc0 : mlkemV5KyberDec_ccTable.lookup ccId = some cc0)
    (hSig0 : callConvToCallSig? cc0 1136 .sysv = some sig0)
    (hFl : sig0.flavor = .sysv)
    (hOk : AbiCallOk onExit (pl.resolveTarget tgt 0) (Kyber1024LoadedCtx pl) abiSpec)
    (hStack : abiSpec.stackNeed ≤ 1136)
    (hPre : ∀ rb, v4Spec.pre (readCallConvArgs cc0 rb) ⊢ |==> abiSpec.pre rb)
    (hPost : ∀ rb rb', abiSpec.post rb rb' ⊢
      v4Spec.post (readCallConvArgs cc0 rb) (readCallConvRets cc0 rb')) :
    (kyberDecEnvCtx onExit pl).calls sym ccId v4Spec := by
  intro desc calleeCc sig hmem hsym hccId hcc hsig
  have h := List.all_eq_true.mp hMatch desc hmem
  simp only [hsym, hccId, beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true,
    beq_iff_eq] at h
  rcases h with ⟨⟨hTgt, hAdd⟩, hFlavorB⟩
  have hFlavor : desc.flavor = .sysv := by
    cases hf : desc.flavor
    · rfl
    · rw [hf] at hFlavorB; cases hFlavorB
    · rw [hf] at hFlavorB; cases hFlavorB
  rw [hTgt, hAdd]
  have hCcEq : calleeCc = cc0 := Option.some.inj (hcc.symm.trans hCc0)
  subst hCcEq
  rw [hFlavor, kyberDecCalleeStack] at hsig
  have hSigEq : sig = sig0 := Option.some.inj (hsig.symm.trans hSig0)
  subst hSigEq
  let midSpec : AbiSpec :=
    { stackNeed := abiSpec.stackNeed
      pre := fun rb => v4Spec.pre (readCallConvArgs calleeCc rb)
      post := abiSpec.post }
  exact fnSpecAt_of_abiCallOk_v4_cc (abiSpec := midSpec) hSig0 hFl hStack
    (fun _ => Entails.refl _) hPost
    (abiCallOk_conseq_bupd_pre (spec := abiSpec) (spec' := midSpec) (Nat.le_refl _)
      hPre (fun _ _ => Entails.refl _) hOk)

private def cc1 : CallConv Arm64Loc :=
  { argLocs := [.x0, .x1, .x2], retLocs := [.x0],
    preservedLocs := Arm64Loc.aapcs64Preserved,
    argTys := [.int .w64, .int .w64, .int .w64], retTys := [.int .w64] }

private def cc2 : CallConv Arm64Loc :=
  { argLocs := [.x0, .x1, .x8], retLocs := [],
    preservedLocs := Arm64Loc.aapcs64Preserved,
    argTys := [.int .w64, .int .w64, .int .w64], retTys := [] }

private def cc3 : CallConv Arm64Loc :=
  { argLocs := [.x0, .x1, .x2, .x3, .x4], retLocs := [.x0],
    preservedLocs := Arm64Loc.aapcs64Preserved,
    argTys := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64], retTys := [.int .w64] }

private def cc4 : CallConv Arm64Loc :=
  { argLocs := [.x0, .x1, .x2, .x3, .x4, .x5, .x6], retLocs := [],
    preservedLocs := Arm64Loc.aapcs64Preserved,
    argTys := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64],
    retTys := [] }

private theorem cc1_lookup : mlkemV5KyberDec_ccTable.lookup 1 = some cc1 := rfl
private theorem cc2_lookup : mlkemV5KyberDec_ccTable.lookup 2 = some cc2 := rfl
private theorem cc3_lookup : mlkemV5KyberDec_ccTable.lookup 3 = some cc3 := rfl
private theorem cc4_lookup : mlkemV5KyberDec_ccTable.lookup 4 = some cc4 := rfl

private def sig1 : CallSig := CallSig.c 3 1 1136 .sysv
private def sig2 : CallSig :=
  { argLocs := [.x 0, .x 1, .sret], retLocs := [], stackNeed := 1136, flavor := .sysv }
private def sig3 : CallSig := CallSig.c 5 1 1136 .sysv
private def sig4 : CallSig := CallSig.c 7 0 1136 .sysv

private theorem sig1_eq : callConvToCallSig? cc1 1136 .sysv = some sig1 := rfl
private theorem sig2_eq : callConvToCallSig? cc2 1136 .sysv = some sig2 := rfl
private theorem sig3_eq : callConvToCallSig? cc3 1136 .sysv = some sig3 := rfl
private theorem sig4_eq : callConvToCallSig? cc4 1136 .sysv = some sig4 := rfl

private theorem readArgs_cc1 (rb : MachineRegs) :
    readCallConvArgs cc1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
private theorem readRets_cc1 (rb : MachineRegs) :
    readCallConvRets cc1 rb = [.int .w64 rb.x0] := rfl
private theorem readArgs_cc2 (rb : MachineRegs) :
    readCallConvArgs cc2 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x8] := rfl
private theorem readRets_cc2 (rb : MachineRegs) :
    readCallConvRets cc2 rb = [] := rfl
private theorem readArgs_cc3 (rb : MachineRegs) :
    readCallConvArgs cc3 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] := rfl
private theorem readRets_cc3 (rb : MachineRegs) :
    readCallConvRets cc3 rb = [.int .w64 rb.x0] := rfl
private theorem readArgs_cc4 (rb : MachineRegs) :
    readCallConvArgs cc4 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3,
       .int .w64 rb.x4, .int .w64 rb.x5, .int .w64 rb.x6] := rfl
private theorem readRets_cc4 (rb : MachineRegs) :
    readCallConvRets cc4 rb = [] := rfl

private theorem kyberDec_memset_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) :
    (kyberDecEnvCtx onExit pl).calls 0 1 (kyberDecMemsetUninitV4Spec 1) :=
  kyberDec_callee_dispatch 0 1 (.sym "memset" false)
    (by decide +kernel) cc1_lookup sig1_eq rfl
    (by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
      kyberCtx_memset_uninit_ok hpl)
    (by dsimp only [memsetUninitSpec]; decide)
    (fun rb => by rw [readArgs_cc1]; exact AtomSep.bupd_intro _)
    (fun rb rb' => by
      rw [readArgs_cc1, readRets_cc1]
      dsimp only [kyberDecMemsetUninitV4Spec, memsetUninitSpec, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      refine Entails.trans (Q := ⌜rb'.x0 = rb.x0⌝ ∗
        ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8))) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hx0 => ?_
      rw [hx0]; sep_frame)

private theorem kyberDec_memset_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (dstBs : List (BitVec 8)) :
    (kyberDecEnvCtx onExit pl).calls 0 1 (kyberDecMemsetFullV4Spec 1 dstBs) :=
  kyberDec_callee_dispatch 0 1 (.sym "memset" false)
    (by decide +kernel) cc1_lookup sig1_eq rfl
    (by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
      kyberCtx_memset_ok hpl dstBs)
    (by dsimp only [memsetSpec]; decide)
    (fun rb => by rw [readArgs_cc1]; exact AtomSep.bupd_intro _)
    (fun rb rb' => by
      rw [readArgs_cc1, readRets_cc1]
      dsimp only [kyberDecMemsetFullV4Spec, memsetSpec, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      refine Entails.trans (Q := ⌜rb'.x0 = rb.x0⌝ ∗
        ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8))) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hx0 => ?_
      rw [hx0]; sep_frame)

private theorem kyberDec_memcpy_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) :
    (kyberDecEnvCtx onExit pl).calls 2 1 (memcpyFullV4Spec 1 dq dstBs srcBs) :=
  kyberDec_callee_dispatch 2 1 (.sym "memcpy" false)
    (by decide +kernel) cc1_lookup sig1_eq rfl
    (by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
      kyberCtx_memcpy_ok hpl dq dstBs srcBs)
    (by dsimp only [memcpySpec]; decide)
    (fun rb => by rw [readArgs_cc1]; exact AtomSep.bupd_intro _)
    (fun rb rb' => by
      rw [readArgs_cc1, readRets_cc1]
      dsimp only [memcpyFullV4Spec, memcpySpec, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      refine Entails.trans (Q := ⌜rb'.x0 = rb.x0⌝ ∗
        (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hx0 => ?_
      rw [hx0]; sep_frame)

private theorem kyberDec_deserialize11_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (dq : Dfrac) (inBs oldOut : List (BitVec 8)) :
    (kyberDecEnvCtx onExit pl).calls 5 2 (kyberDecDeserialize11V4Spec 2 dq inBs oldOut) := by
  by_cases hLen : inBs.length = 22
  · rcases inBs with _ | ⟨b0, l0⟩; · simp at hLen
    rcases l0 with _ | ⟨b1, l1⟩; · simp at hLen
    rcases l1 with _ | ⟨b2, l2⟩; · simp at hLen
    rcases l2 with _ | ⟨b3, l3⟩; · simp at hLen
    rcases l3 with _ | ⟨b4, l4⟩; · simp at hLen
    rcases l4 with _ | ⟨b5, l5⟩; · simp at hLen
    rcases l5 with _ | ⟨b6, l6⟩; · simp at hLen
    rcases l6 with _ | ⟨b7, l7⟩; · simp at hLen
    rcases l7 with _ | ⟨b8, l8⟩; · simp at hLen
    rcases l8 with _ | ⟨b9, l9⟩; · simp at hLen
    rcases l9 with _ | ⟨b10, l10⟩; · simp at hLen
    rcases l10 with _ | ⟨b11, l11⟩; · simp at hLen
    rcases l11 with _ | ⟨b12, l12⟩; · simp at hLen
    rcases l12 with _ | ⟨b13, l13⟩; · simp at hLen
    rcases l13 with _ | ⟨b14, l14⟩; · simp at hLen
    rcases l14 with _ | ⟨b15, l15⟩; · simp at hLen
    rcases l15 with _ | ⟨b16, l16⟩; · simp at hLen
    rcases l16 with _ | ⟨b17, l17⟩; · simp at hLen
    rcases l17 with _ | ⟨b18, l18⟩; · simp at hLen
    rcases l18 with _ | ⟨b19, l19⟩; · simp at hLen
    rcases l19 with _ | ⟨b20, l20⟩; · simp at hLen
    rcases l20 with _ | ⟨b21, l21⟩; · simp at hLen
    rcases l21 with _ | ⟨_, _⟩; swap; · simp at hLen
    exact kyberDec_callee_dispatch 5 2 (.sym deserialize11Sym false)
      (by decide +kernel) cc2_lookup sig2_eq rfl
      (by
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
          kyberCtx_deserialize11_ok hpl dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
            b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21)
      (by dsimp only [deserialize11Spec]; decide)
      (fun rb => by
        rw [readArgs_cc2]
        dsimp only [kyberDecDeserialize11V4Spec, deserialize11Spec, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
        refine pure_sepConj_elim_left fun ⟨hL, _, hOld, _, _⟩ => ?_
        refine Entails.trans (sepConj_mono_right _ (ptsTo_to_uninit_exact rb.x8 oldOut hOld)) ?_
        refine Entails.trans (bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
        exact pure_sepConj_intro_left (by rw [hL]; decide) (Entails.refl _))
      (fun rb rb' => by
        rw [readArgs_cc2, readRets_cc2]
        dsimp only [kyberDecDeserialize11V4Spec, deserialize11Spec, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
        rw [deserialize11Out_eq_chunk]
        sep_frame)
  · exact kyberDec_callee_dispatch 5 2 (.sym deserialize11Sym false)
      (by decide +kernel) cc2_lookup sig2_eq rfl
      (abiCallOk_false_pre 16) (by decide)
      (fun rb => by
        rw [readArgs_cc2]
        dsimp only [kyberDecDeserialize11V4Spec, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
        exact pure_sepConj_elim_left fun ⟨_, hL, _⟩ => absurd hL hLen)
      (fun _ _ => Entails.trans (Q := ⌜False⌝ ∗ emp) (by sep_perm) (pure_sepConj_elim_left False.elim))

private theorem kyberDec_deserialize5_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (dq : Dfrac) (inBs oldOut : List (BitVec 8)) :
    (kyberDecEnvCtx onExit pl).calls 7 2 (kyberDecDeserialize5V4Spec 2 dq inBs oldOut) := by
  by_cases hLen : inBs.length = 10
  · rcases inBs with _ | ⟨b0, l0⟩; · simp at hLen
    rcases l0 with _ | ⟨b1, l1⟩; · simp at hLen
    rcases l1 with _ | ⟨b2, l2⟩; · simp at hLen
    rcases l2 with _ | ⟨b3, l3⟩; · simp at hLen
    rcases l3 with _ | ⟨b4, l4⟩; · simp at hLen
    rcases l4 with _ | ⟨b5, l5⟩; · simp at hLen
    rcases l5 with _ | ⟨b6, l6⟩; · simp at hLen
    rcases l6 with _ | ⟨b7, l7⟩; · simp at hLen
    rcases l7 with _ | ⟨b8, l8⟩; · simp at hLen
    rcases l8 with _ | ⟨b9, l9⟩; · simp at hLen
    rcases l9 with _ | ⟨_, _⟩; swap; · simp at hLen
    exact kyberDec_callee_dispatch 7 2 (.sym deserialize5Sym false)
      (by decide +kernel) cc2_lookup sig2_eq rfl
      (by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
        kyberCtx_deserialize5_ok hpl dq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)
      (by dsimp only [deserialize5Spec]; decide)
      (fun rb => by
        rw [readArgs_cc2]
        dsimp only [kyberDecDeserialize5V4Spec, deserialize5Spec, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
        refine pure_sepConj_elim_left fun ⟨hL, _, hOld, _, _⟩ => ?_
        refine Entails.trans (sepConj_mono_right _ (ptsTo_to_uninit_exact rb.x8 oldOut hOld)) ?_
        refine Entails.trans (bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
        exact pure_sepConj_intro_left (by rw [hL]; decide) (Entails.refl _))
      (fun rb rb' => by
        rw [readArgs_cc2, readRets_cc2]
        dsimp only [kyberDecDeserialize5V4Spec, deserialize5Spec, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
        rw [deserialize5Out_eq_chunk]
        sep_frame)
  · exact kyberDec_callee_dispatch 7 2 (.sym deserialize5Sym false)
      (by decide +kernel) cc2_lookup sig2_eq rfl
      (abiCallOk_false_pre 16) (by decide)
      (fun rb => by
        rw [readArgs_cc2]
        dsimp only [kyberDecDeserialize5V4Spec, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
        exact pure_sepConj_elim_left fun ⟨_, hL, _⟩ => absurd hL hLen)
      (fun _ _ => Entails.trans (Q := ⌜False⌝ ∗ emp) (by sep_perm) (pure_sepConj_elim_left False.elim))

private theorem kyberDec_keccak72_06_single_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) (dqDesc dq : Dfrac) (p : BitVec 64)
    (msg old0 old1 : List (BitVec 8)) :
    (kyberDecEnvCtx onExit pl).calls 15 1
      (kyberDecKeccak72_06SingleFullV4Spec 1 dqDesc dq p msg old0 old1) :=
  kyberDec_callee_dispatch 15 1 (.atom keccak2_72_06Atom.id 0)
    (by decide +kernel) cc1_lookup sig1_eq rfl
    (by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
      kyberCtx_keccak2_72_06_single_ok hk dqDesc dq p msg)
    (by dsimp only [keccak2_72_06SingleSpec]; decide)
    (fun rb => by
      rw [readArgs_cc1]
      dsimp only [kyberDecKeccak72_06SingleFullV4Spec, keccak2_72_06SingleSpec, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      refine pure_sepConj_elim_left fun ⟨hLt, hBnd, hO0, hO1⟩ => ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono (ptsTo_to_uninit_exact rb.x1 old0 hO0)
          (ptsTo_to_uninit_exact rb.x2 old1 hO1)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) ?_
      refine Entails.trans (bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
      exact pure_sepConj_intro_left ⟨hLt, hBnd⟩ (Entails.refl _))
    (fun rb rb' => by
      rw [readArgs_cc1, readRets_cc1]
      dsimp only [kyberDecKeccak72_06SingleFullV4Spec, keccak2_72_06SingleSpec, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      sep_frame)

private theorem kyberDec_keccak136_1f_single_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hk : KeccakNeonContracts pl) (outLen : Nat)
    (dqDesc dq : Dfrac) (p : BitVec 64) (msg old0 old1 : List (BitVec 8)) :
    (kyberDecEnvCtx onExit pl).calls 16 3
      (kyberDecKeccak136_1fSingleFullV4Spec 3 outLen dqDesc dq p msg old0 old1) :=
  kyberDec_callee_dispatch 16 3 (.atom keccak2_136_1fAtom.id 0)
    (by decide +kernel) cc3_lookup sig3_eq rfl
    (by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
      kyberCtx_keccak2_136_1f_single_ok hk outLen dqDesc dq p msg)
    (by dsimp only [keccak2_136_1fSingleSpec]; decide)
    (fun rb => by
      rw [readArgs_cc3]
      dsimp only [kyberDecKeccak136_1fSingleFullV4Spec, keccak2_136_1fSingleSpec, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      refine pure_sepConj_elim_left fun ⟨hOut, hL0, hL1, hML, hBnd, hO0, hO1⟩ => ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono (ptsTo_to_uninit_exact rb.x1 old0 hO0)
          (ptsTo_to_uninit_exact rb.x3 old1 hO1)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) ?_
      refine Entails.trans (bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
      exact pure_sepConj_intro_left ⟨hOut, hL0, hL1, hML, hBnd⟩ (Entails.refl _))
    (fun rb rb' => by
      rw [readArgs_cc3, readRets_cc3]
      dsimp only [kyberDecKeccak136_1fSingleFullV4Spec, keccak2_136_1fSingleSpec, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      sep_frame)

private def kyberDecKeccak136_1fDual128V4Spec
    (dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 old0 old1 : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 3
  pre := fun args =>
    let desc := (args.getD 0 (.int .w64 0#64)).as64
    let out0 := (args.getD 1 (.int .w64 0#64)).as64
    let len0 := (args.getD 2 (.int .w64 0#64)).as64
    let out1 := (args.getD 3 (.int .w64 0#64)).as64
    let len1 := (args.getD 4 (.int .w64 0#64)).as64
    ⌜len0 = 128#64 ∧ len1 = 128#64 ∧
      msg0.length = 33 ∧ msg1.length = 33 ∧
      old0.length = 128 ∧ old1.length = 128 ∧
      p0.toNat + 33 ≤ 2 ^ 64 ∧ p1.toNat + 33 ≤ 2 ^ 64⌝ ∗
    ptsTo desc .full (leBytes64 p0 ++ leBytes64 33#64 ++ leBytes64 p1 ++ leBytes64 33#64) ∗
    ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
    ptsTo out0 .full old0 ∗ ptsTo out1 .full old1
  post := fun args rets =>
    let desc := (args.getD 0 (.int .w64 0#64)).as64
    let out0 := (args.getD 1 (.int .w64 0#64)).as64
    let out1 := (args.getD 3 (.int .w64 0#64)).as64
    ptsTo desc .full (leBytes64 p0 ++ leBytes64 33#64 ++ leBytes64 p1 ++ leBytes64 33#64) ∗
    ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
    ptsTo out0 .full (shake256List 128 msg0) ∗
    ptsTo out1 .full (shake256List 128 msg1) ∗
    ⌜∃ rv, rets = [rv]⌝

private theorem kyberDec_keccak136_1f_dual_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hk : KeccakNeonContracts pl) :
    KyberDecReencKeccak136_1fOk (kyberDecEnvCtx onExit pl) := by
  intro dq0 dq1 p0 p1 msg0 msg1 old0 old1 hm0 hm1 ho0 ho1 hp0 hp1
  refine ⟨kyberDecKeccak136_1fDual128V4Spec dq0 dq1 p0 p1 msg0 msg1 old0 old1, ?_, ?_, ?_⟩
  · exact kyberDec_callee_dispatch 16 3 (.atom keccak2_136_1fAtom.id 0)
      (by decide +kernel) cc3_lookup sig3_eq rfl
      (by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
        kyberCtx_keccak2_136_1f_ok hk 128 .full dq0 dq1 p0 p1 msg0 msg1)
      (by dsimp only [keccak2_136_1fSpec]; decide)
      (fun rb => by
        rw [readArgs_cc3]
        dsimp only [kyberDecKeccak136_1fDual128V4Spec, keccak2_136_1fSpec, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
        refine pure_sepConj_elim_left fun ⟨hL0, hL1, hM0, hM1, hO0, hO1, hP0, hP1⟩ => ?_
        rw [keccakSlicePairBytes, hM0, hM1]
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono (ptsTo_to_uninit_exact rb.x1 old0 hO0)
            (ptsTo_to_uninit_exact rb.x3 old1 hO1))))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (AtomSep.bupd_sepConj _ _)))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _))) ?_
        refine Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) ?_
        refine Entails.trans (bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
        exact pure_sepConj_intro_left
          ⟨Or.inr rfl, hL0, hL1, by omega, by omega, by omega, by omega⟩
          (by simp only [List.append_assoc]; exact Entails.refl _))
      (fun rb rb' => by
        rw [readArgs_cc3, readRets_cc3]
        dsimp only [kyberDecKeccak136_1fDual128V4Spec, keccak2_136_1fSpec, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
        rw [keccakSlicePairBytes, hm0, hm1]
        simp only [List.append_assoc]
        sep_frame)
  · intro descPtr out0Ptr out1Ptr _ _ _
    dsimp only [kyberDecKeccak136_1fDual128V4Spec, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
    exact pure_sepConj_intro_left ⟨rfl, rfl, hm0, hm1, ho0, ho1, hp0, hp1⟩ (Entails.refl _)
  · intro descPtr out0Ptr out1Ptr rets
    dsimp only [kyberDecKeccak136_1fDual128V4Spec, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
    exact Entails.refl _

private theorem kyberDec_keccak136_06_single_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hk : KeccakNeonContracts pl) (dqDesc dq : Dfrac) (p : BitVec 64)
    (msg old0 old1 : List (BitVec 8)) :
    (kyberDecEnvCtx onExit pl).calls 50 1
      (kyberDecKeccak136_06SingleFullV4Spec 1 dqDesc dq p msg old0 old1) :=
  kyberDec_callee_dispatch 50 1 (.atom keccak2_136_06Atom.id 0)
    (by decide +kernel) cc1_lookup sig1_eq rfl
    (by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
      kyberCtx_keccak2_136_06_single_ok hk dqDesc dq p msg)
    (by dsimp only [keccak2_136_06SingleSpec]; decide)
    (fun rb => by
      rw [readArgs_cc1]
      dsimp only [kyberDecKeccak136_06SingleFullV4Spec, keccak2_136_06SingleSpec, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      refine pure_sepConj_elim_left fun ⟨hLt, hBnd, hO0, hO1⟩ => ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono (ptsTo_to_uninit_exact rb.x1 old0 hO0)
          (ptsTo_to_uninit_exact rb.x2 old1 hO1)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) ?_
      refine Entails.trans (bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
      exact pure_sepConj_intro_left ⟨hLt, hBnd⟩ (Entails.refl _))
    (fun rb rb' => by
      rw [readArgs_cc1, readRets_cc1]
      dsimp only [kyberDecKeccak136_06SingleFullV4Spec, keccak2_136_06SingleSpec, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      sep_frame)

private theorem kyberDec_ctSelect_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (dqCt : Dfrac)
    (lhsCt rhsCt lhsSs rhsSs : List (BitVec 8)) :
    (kyberDecEnvCtx onExit pl).calls 51 4
      (kyberDecCtSelectV4Spec 4 49 dqCt .full .full .full lhsCt rhsCt lhsSs rhsSs) :=
  kyberDec_callee_dispatch 51 4
    (.atom rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom.id 0)
    (by decide +kernel) cc4_lookup sig4_eq rfl
    (by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
      kyberCtx_compare_select_ok hpl 49 dqCt .full .full .full lhsCt rhsCt lhsSs rhsSs)
    (by dsimp only [compareCiphertextsSelectSharedSecretSpec]; decide)
    (fun rb => by
      rw [readArgs_cc4]
      dsimp only [kyberDecCtSelectV4Spec, compareCiphertextsSelectSharedSecretSpec, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      exact AtomSep.bupd_intro _)
    (fun rb rb' => by
      rw [readArgs_cc4, readRets_cc4]
      dsimp only [kyberDecCtSelectV4Spec, compareCiphertextsSelectSharedSecretSpec, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
      sep_frame)

private theorem kyberDec_reencMemcpy10272_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) :
    KyberDecReencMemcpy10272Ok (kyberDecEnvCtx onExit pl) := by
  intro dstBs srcBs hd hs
  refine ⟨memcpyFullV4Spec 1 .full dstBs srcBs, kyberDec_memcpy_full_ok hpl .full dstBs srcBs, ?_, ?_⟩
  · intro dst src hdb hsb
    dsimp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    exact pure_sepConj_intro_left ⟨hd, hs, hdb, hsb⟩ (Entails.refl _)
  · intro dst src rets
    dsimp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    refine Entails.trans (Q := ⌜rets = [.int .w64 dst]⌝ ∗
      (ptsTo dst .full srcBs ∗ ptsTo src .full srcBs)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hr => ?_
    rw [hr]; sep_frame

private theorem kyberDec_reencMemset1568_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) :
    KyberDecReencMemset1568Ok (kyberDecEnvCtx onExit pl) := by
  intro oldBs ho
  refine ⟨kyberDecMemsetFullV4Spec 1 oldBs, kyberDec_memset_full_ok hpl oldBs, ?_, ?_⟩
  · intro dst hdb
    dsimp only [kyberDecMemsetFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    exact pure_sepConj_intro_left ⟨ho, hdb⟩ (Entails.refl _)
  · intro dst rets
    dsimp only [kyberDecMemsetFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    refine Entails.trans (Q := ⌜rets = [.int .w64 dst]⌝ ∗
      ptsTo dst .full (List.replicate 1568 0#8)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hr => ?_
    rw [hr]; sep_frame

private theorem kyberDec_reencMemset2048_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) :
    KyberDecReencMemset2048Ok (kyberDecEnvCtx onExit pl) := by
  intro oldBs ho
  refine ⟨kyberDecMemsetFullV4Spec 1 oldBs, kyberDec_memset_full_ok hpl oldBs, ?_, ?_⟩
  · intro dst hdb
    dsimp only [kyberDecMemsetFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    exact pure_sepConj_intro_left ⟨ho, hdb⟩ (Entails.refl _)
  · intro dst rets
    dsimp only [kyberDecMemsetFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    refine Entails.trans (Q := ⌜rets = [.int .w64 dst]⌝ ∗
      ptsTo dst .full (List.replicate 2048 0#8)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hr => ?_
    rw [hr]; sep_frame

/-! ## 3. Pure Slice-Preservation & Alignment Helpers -/

private theorem slice_eq_of_getElem? {xs ys : List (BitVec 8)} {off len : Nat}
    (h : ∀ j < len, xs[off + j]? = ys[off + j]?) :
    (xs.drop off).take len = (ys.drop off).take len := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < len
  · simp only [List.getElem?_take_of_lt hj, List.getElem?_drop]
    exact h j hj
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem slice_sub_eq {bs : List (BitVec 8)} {o1 l1 o2 l2 : Nat}
    (hSub : o2 + l2 ≤ l1) :
    (((bs.drop o1).take l1).drop o2).take l2 = (bs.drop (o1 + o2)).take l2 := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < l2
  · simp only [List.getElem?_take_of_lt hj, List.getElem?_drop,
      List.getElem?_take_of_lt (show o2 + j < l1 by omega), Nat.add_assoc]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem polyBounded16_mono' {B1 B2 : Int} {p : Poly16} (hle : B1 ≤ B2)
    (h : PolyBounded16 B1 p) : PolyBounded16 B2 p := by
  refine ⟨h.1, fun i hi => ?_⟩
  have ⟨hlo, hhi⟩ := h.2 i hi
  exact ⟨by omega, by omega⟩

private theorem ab0_mod16_of_layout {ab : AllocaId → BitVec 64}
    (hLay : FrameChunksAbLayout mlkemV5KyberDec_hints.frameSize mlkemV5KyberDec_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases hLay with ⟨sp0, hsp0, rfl⟩
  change (sp0 + BitVec.ofInt 64 (-34960)).toNat % 16 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

private theorem planKeptRes_kyberDec_eq (ab : AllocaId → BitVec 64) :
    planKeptRes arm64V4Arch.logic mlkemV5KyberDec_l1.allocas (keptAllocaPlan 34800) ab =
      (ptsToUninit (ab 0) 34800 ∗ emp) ∗ emp := by
  have hA : mlkemV5KyberDec_l1.allocas = [{ size := 34800, align := 16 }] := rfl
  rw [hA]
  have hP : ProofLib.Core.V5.allSlotPartitions [{ size := 34800, align := 16 }]
      (keptAllocaPlan 34800) = [(0, [.kept 0 0 34800])] := rfl
  simp only [planKeptRes, hP, List.foldr, ProofLib.Core.V5.slotKeptRes, BitVec.add_zero]
  rfl

private theorem initRegs_keptPlan : initRegs (keptAllocaPlan 34800) = [] := rfl
private theorem kyberDec_l1_entry : mlkemV5KyberDec_l1.entry = 0 := rfl

private theorem array4_getD_0 {α : Type} (a b c d z : α) : #[a, b, c, d].getD 0 z = a := rfl
private theorem array4_getD_1 {α : Type} (a b c d z : α) : #[a, b, c, d].getD 1 z = b := rfl
private theorem array4_getD_2 {α : Type} (a b c d z : α) : #[a, b, c, d].getD 2 z = c := rfl
private theorem array4_getD_3 {α : Type} (a b c d z : α) : #[a, b, c, d].getD 3 z = d := rfl

private theorem vecDotNtt_4_of_getD (u v : Array Poly) :
    vecDotNtt 4
      #[u.getD (0 : Fin 4).val zeroPoly, u.getD (1 : Fin 4).val zeroPoly,
        u.getD (2 : Fin 4).val zeroPoly, u.getD (3 : Fin 4).val zeroPoly] v =
      vecDotNtt 4 u v := by
  have hr : List.range 4 = [0, 1, 2, 3] := by decide
  unfold vecDotNtt
  rw [hr]
  simp only [List.foldl_cons, List.foldl_nil,
    array4_getD_0, array4_getD_1, array4_getD_2, array4_getD_3]
  rfl

private theorem polyAdd_size (a b : Poly) : (polyAdd a b).size = 256 := by
  unfold polyAdd
  simp

private theorem decaps768_poly16ToBytes_eq (p : Poly16) :
    Decaps768Defs.poly16ToBytes p = poly16ToBytes p := by
  unfold Decaps768Defs.poly16ToBytes Decaps768Defs.vec32ToBytes poly16ToBytes
  generalize PolyVec128 p = v
  have hL : List.finRange 32 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
      16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by decide
  rw [hL]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    Encaps2Defs.pairSlotsBytes, List.append_nil, List.append_assoc]
  rfl

/-! ## 4. Full V5 Body Composition (`b0 → b77 → b88 → b238 → b288 → b333 → ret`) -/

attribute [local irreducible]
  sha3_256List sha3_512List shake256List
  byteDecodeMod compressAndEncode decodeAndDecompress
  polyAdd polySub polyNtt polyInvNtt vecDotNtt
  samplePolyCbd2 sampleMatrixWith kyberDecMSpillBytes

private theorem kyberDec_pipeline_bridge
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568)
    (m' : List (BitVec 8)) (hM : m' = kyberDecCpaDecMsg sk.toList ct.toList)
    (coins : List (BitVec 8))
    (hCoins : coins = ((sha3_512List (m' ++ (sk.toList.drop 3104).take 32)).drop 32).take 32) :
    let aTrans := sampleMatrixWith sampleNtt 4 ((sk.toList.drop 3072).take 32) false
    let fr0 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [0#8])))
    let fr1 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [1#8])))
    let fr2 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [2#8])))
    let fr3 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [3#8])))
    let fe1_0 := samplePolyCbd2 (shake256List 128 (coins ++ [4#8]))
    let fe1_1 := samplePolyCbd2 (shake256List 128 (coins ++ [5#8]))
    let fe1_2 := samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))
    let fe1_3 := samplePolyCbd2 (shake256List 128 (coins ++ [7#8]))
    let fe2 := samplePolyCbd2 (shake256List 128 (coins ++ [8#8]))
    let kBar' := (sha3_512List (m' ++ (sk.toList.drop 3104).take 32)).take 32
    let kRejPre := shake256List 32 ((sk.toList.drop 3136).take 32 ++ ct.toList)
    (if (ct.toList ==
        (compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) #[fr0, fr1, fr2, fr3])) fe1_0) ++
         compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) #[fr0, fr1, fr2, fr3])) fe1_1) ++
         compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) #[fr0, fr1, fr2, fr3])) fe1_2) ++
         compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) #[fr0, fr1, fr2, fr3])) fe1_3)) ++
        compressAndEncode 5
          (polyAdd
            (polyAdd
              (polyInvNtt
                (vecDotNtt 4
                  #[byteDecodeMod 12 ((sk.toList.drop 1536).take 384),
                    byteDecodeMod 12 ((sk.toList.drop 1920).take 384),
                    byteDecodeMod 12 ((sk.toList.drop 2304).take 384),
                    byteDecodeMod 12 ((sk.toList.drop 2688).take 384)]
                  #[fr0, fr1, fr2, fr3]))
              fe2)
            (decodeAndDecompress 1 m'))) = true
      then shake256List 32 (kBar' ++ sha3_256List ct.toList)
      else shake256List 32 (kRejPre ++ sha3_256List ct.toList)) =
    (kyber1024DecapsVec sk ct).toList := by
  subst hCoins; subst hM
  dsimp only [kyberDecCpaDecMsg]
  have hP := (kyber1024Decaps_pipeline_eq sk ct).1
  simp only [List.append_assoc] at hP ⊢
  exact hP

private theorem kyberDec_v5_body_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (dqSk dqCt : Dfrac)
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568)
    (ab : AllocaId → BitVec 64)
    (hAlign : (ab 0).toNat % 16 = 0)
    (sretPtr skPtr ctPtr : BitVec 64) :
    ((Kyber1024LoadedCtx pl ∗ ⌜Kyber1024DecapsTerminates sk.toList⌝ ∗
      ptsTo skPtr dqSk sk.toList ∗ ptsTo ctPtr dqCt ct.toList ∗
      ptsToUninit sretPtr 32) ∗
     ((ptsToUninit (ab 0) 34800 ∗ emp) ∗ emp)) ⊢
    arm64WpPromotedBlock (kyberDecEnvCtx onExit pl) { tlsBase := 0#64 } ab onExit
      mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
      (fun rets =>
        ptsTo skPtr dqSk sk.toList ∗ ptsTo ctPtr dqCt ct.toList ∗
        ptsTo sretPtr .full (kyber1024DecapsVec sk ct).toList ∗ ⌜rets = []⌝)
      (fun rets =>
        ptsTo skPtr dqSk sk.toList ∗ ptsTo ctPtr dqCt ct.toList ∗
        ptsTo sretPtr .full (kyber1024DecapsVec sk ct).toList ∗ ⌜rets = []⌝)
      0 [.int .w64 sretPtr, .int .w64 skPtr, .int .w64 ctPtr] [] := by
  let envCtx := kyberDecEnvCtx onExit pl
  let post : List Val → SepProp := fun rets =>
    ptsTo skPtr dqSk sk.toList ∗ ptsTo ctPtr dqCt ct.toList ∗
    ptsTo sretPtr .full (kyber1024DecapsVec sk ct).toList ∗ ⌜rets = []⌝
  -- Extract pure bounds (`hTerm`, `hAb`, `hCtBnd`) while preserving `Kyber1024LoadedCtx pl`
  refine Entails.trans (Q :=
      ⌜Kyber1024DecapsTerminates sk.toList⌝ ∗
      (⌜(ab 0).toNat + 34800 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 34800) ∗
      (⌜ctPtr.toNat + ct.toList.length ≤ 2 ^ 64⌝ ∗ ptsTo ctPtr dqCt ct.toList) ∗
      Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk sk.toList ∗ ptsToUninit sretPtr 32)
    ?_ ?_
  · refine Entails.trans (Q :=
        ⌜Kyber1024DecapsTerminates sk.toList⌝ ∗
        ptsToUninit (ab 0) 34800 ∗ ptsTo ctPtr dqCt ct.toList ∗
        Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk sk.toList ∗ ptsToUninit sretPtr 32)
      (by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono (shallow_ptsToUninit_noWrap (ab 0) 34800)
      (sepConj_mono (shallow_ptsTo_noWrap ctPtr dqCt ct.toList) (Entails.refl _)))
  refine pure_sepConj_elim_left fun hTerm => ?_
  refine Entails.trans (Q :=
      ⌜(ab 0).toNat + 34800 ≤ 2 ^ 64⌝ ∗
      ⌜ctPtr.toNat + ct.toList.length ≤ 2 ^ 64⌝ ∗
      ptsToUninit (ab 0) 34800 ∗ ptsTo ctPtr dqCt ct.toList ∗
      Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk sk.toList ∗ ptsToUninit sretPtr 32)
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hAb => ?_
  refine pure_sepConj_elim_left fun hCtBnd' => ?_
  have hSkLen : sk.toList.length = 3168 := sk.toList_length
  have hCtLen : ct.toList.length = 1568 := ct.toList_length
  have hCtBnd : ctPtr.toNat + 1568 ≤ 2 ^ 64 := by rwa [hCtLen] at hCtBnd'
  -- Phase 1-3 (`b0 → b77`): `kyberDecV5_cpaDec_ok`
  have hCpaCalls : KyberDecCpaDecCallsOk envCtx dqCt :=
    { memset_uninit_ok := kyberDec_memset_uninit_ok hpl
      memset_full_ok := kyberDec_memset_full_ok hpl
      memcpy_full_ok := kyberDec_memcpy_full_ok hpl .full
      deserialize11_ok := kyberDec_deserialize11_ok hpl dqCt
      deserialize5_ok := kyberDec_deserialize5_ok hpl dqCt }
  have hCpaSyms : KyberDecCpaDecSymsOk envCtx
      (kyberDecSymAddr pl 1) (kyberDecSymAddr pl 3) (kyberDecSymAddr pl 4)
      (kyberDecSymAddr pl 6) (kyberDecSymAddr pl 9) (kyberDecSymAddr pl 11)
      (kyberDecSymAddr pl 13) (kyberDecSymAddr pl 14) :=
    { sym1 := rfl, sym3 := rfl, sym4 := rfl, sym6 := rfl, sym8 := rfl,
      sym9 := rfl, sym10 := rfl, sym11 := rfl, sym12 := rfl, sym13 := rfl, sym14 := rfl }
  refine Entails.trans (Q :=
      ptsToUninit (ab 0) 34800 ∗ ptsTo skPtr dqSk sk.toList ∗ ptsTo ctPtr dqCt ct.toList ∗
      KyberDecCpaDecRoMem
        (kyberDecSymAddr pl 1) (kyberDecSymAddr pl 3) (kyberDecSymAddr pl 4)
        (kyberDecSymAddr pl 6) (kyberDecSymAddr pl 9) (kyberDecSymAddr pl 11)
        (kyberDecSymAddr pl 13) (kyberDecSymAddr pl 14) .discarded ∗
      (Kyber1024LoadedCtx pl ∗ ptsToUninit sretPtr 32))
    ?_ (kyberDecV5_cpaDec_ok hCpaCalls hCpaSyms hAb hSkLen hCtBnd hCtLen ?_)
  · refine Entails.trans (Q :=
        ptsToUninit (ab 0) 34800 ∗ ptsTo skPtr dqSk sk.toList ∗ ptsTo ctPtr dqCt ct.toList ∗
        (Kyber1024LoadedCtx pl ∗ Kyber1024LoadedCtx pl) ∗ ptsToUninit sretPtr 32)
      ?_ ?_
    · refine Entails.trans (Q :=
          ptsToUninit (ab 0) 34800 ∗ ptsTo skPtr dqSk sk.toList ∗ ptsTo ctPtr dqCt ct.toList ∗
          Kyber1024LoadedCtx pl ∗ ptsToUninit sretPtr 32) (by sep_perm) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (by rw [← pers_dup]; exact Entails.refl _))))
    · refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (sepConj_mono_left _ (ctx_cpaDecRoMem pl)))))) (by sep_perm)
  intro stack1 m' h1
  have hMLen : m'.length = 32 := by rw [h1.mPrime_def]; exact kyberDecCpaDecMsg_length _ _
  -- Phase 4 (`b77 → b88`): `kyberDecV5_hashDeser_ok`
  have hHashCalls : KyberDecHashDeserCallsOk envCtx dqCt :=
    { memset_ok := kyberDec_memset_full_ok hpl
      memcpy_full_ok := kyberDec_memcpy_full_ok hpl .full
      memcpy_ct_ok := kyberDec_memcpy_full_ok hpl dqCt
      keccak72_ok := kyberDec_keccak72_06_single_ok hk .full .full
      keccak1f32_ok := kyberDec_keccak136_1f_single_ok hk 32 .full .full }
  refine Entails.trans (Q :=
      ptsTo (ab 0) .full stack1 ∗ ptsTo skPtr dqSk sk.toList ∗ ptsTo ctPtr dqCt ct.toList ∗
      (Kyber1024LoadedCtx pl ∗ ptsToUninit sretPtr 32))
    (by sep_cancel)
    (kyberDecV5_hashDeser_ok hHashCalls hAb hCtBnd h1.len hSkLen hCtLen hMLen
      h1.hpkPtr_eq h1.zPtr_eq h1.ro2110_eq h1.mPrime_eq ?_)
  intro stack2 h2
  have hPres21 : ∀ {off len : Nat} {val : List (BitVec 8)},
      off + len ≤ 34800 →
      (∀ idx, off ≤ idx → idx < off + len → ¬ kyberDecHashDeserWritten idx) →
      (stack1.drop off).take len = val → (stack2.drop off).take len = val := by
    intro off len val hB hDisj hEq
    rw [← hEq]; apply slice_eq_of_getElem?; intro j hj
    exact h2.preserved (off + j) (by omega) (hDisj (off + j) (by omega) (by omega))
  have hSret2 : (stack2.drop 128).take 8 = leBytes64 sretPtr :=
    hPres21 (by omega) (fun _ _ _ => by simp only [kyberDecHashDeserWritten]; omega) h1.sretPtr_eq
  have hCtPtr2 : (stack2.drop 136).take 8 = leBytes64 ctPtr :=
    hPres21 (by omega) (fun _ _ _ => by simp only [kyberDecHashDeserWritten]; omega) h1.ctPtr_eq
  have hRo2150_2 : (stack2.drop 144).take 16 = cst16_off2150Atom.bytes :=
    hPres21 (by omega) (fun _ _ _ => by simp only [kyberDecHashDeserWritten]; omega) h1.ro2150_eq
  have hRo2140_2 : (stack2.drop 160).take 16 = cst16_off2140Atom.bytes :=
    hPres21 (by omega) (fun _ _ _ => by simp only [kyberDecHashDeserWritten]; omega) h1.ro2140_eq
  have hPtr264_2 : (stack2.drop 264).take 8 = leBytes64 (ab 0 + 30840#64) :=
    hPres21 (by omega) (fun _ _ _ => by simp only [kyberDecHashDeserWritten]; omega) h1.ptr264_eq
  have hRo2130_2 : (stack2.drop 384).take 16 = cst16_off2130Atom.bytes :=
    hPres21 (by omega) (fun _ _ _ => by simp only [kyberDecHashDeserWritten]; omega) h1.ro2130_eq
  have hRo2120_2 : (stack2.drop 400).take 16 = cst16_off2120Atom.bytes :=
    hPres21 (by omega) (fun _ _ _ => by simp only [kyberDecHashDeserWritten]; omega) h1.ro2120_eq
  have hSkPtr2 : (stack2.drop 2192).take 8 = leBytes64 skPtr :=
    hPres21 (by omega) (fun _ _ _ => by simp only [kyberDecHashDeserWritten]; omega) h1.skPtr_eq
  -- Phase 5 (`b88 → b238`): `kyberDecV5_sample_ok`
  have hSampleCalls : KyberDecSampleCallsOk envCtx :=
    { memset_ok := kyberDec_memset_full_ok hpl
      memcpy_full_ok := kyberDec_memcpy_full_ok hpl .full }
  let t0 : Poly16 := (byteDecodeMod 12 ((sk.toList.drop 1536).take 384)).map (BitVec.ofNat 16 ·)
  let t1 : Poly16 := (byteDecodeMod 12 ((sk.toList.drop 1920).take 384)).map (BitVec.ofNat 16 ·)
  let t2 : Poly16 := (byteDecodeMod 12 ((sk.toList.drop 2304).take 384)).map (BitVec.ofNat 16 ·)
  let t3 : Poly16 := (byteDecodeMod 12 ((sk.toList.drop 2688).take 384)).map (BitVec.ofNat 16 ·)
  refine Entails.trans (Q :=
      ptsTo (ab 0) .full stack2 ∗ ptsTo skPtr dqSk sk.toList ∗ kyberDecSampleRoSep envCtx ∗
      (Kyber1024LoadedCtx pl ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32))
    ?_ (kyberDecV5_sample_ok hSampleCalls hAlign hAb h2.len hSkLen hTerm
      hSkPtr2 hPtr264_2 h2.t3_scratch_eq ?_)
  · refine Entails.trans (Q :=
        ptsTo (ab 0) .full stack2 ∗ ptsTo skPtr dqSk sk.toList ∗
        (Kyber1024LoadedCtx pl ∗ Kyber1024LoadedCtx pl) ∗
        ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32)
      ?_ ?_
    · refine Entails.trans (Q :=
          ptsTo (ab 0) .full stack2 ∗ ptsTo skPtr dqSk sk.toList ∗
          Kyber1024LoadedCtx pl ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32)
        (by sep_perm) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (by rw [← pers_dup]; exact Entails.refl _)))
    · refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (sepConj_mono_left _ (ctx_sampleRoSep onExit pl))))) (by sep_perm)
  intro stack3 aMat16 h3
  have hPres32 : ∀ {off len : Nat} {val : List (BitVec 8)},
      off + len ≤ 34800 →
      (∀ idx, off ≤ idx → idx < off + len → ¬ kyberDecSampleWritten idx) →
      (stack2.drop off).take len = val → (stack3.drop off).take len = val := by
    intro off len val hB hDisj hEq
    rw [← hEq]; apply slice_eq_of_getElem?; intro j hj
    exact h3.preserved (off + j) (by omega) (hDisj (off + j) (by omega) (by omega))
  have hMSpill3 : (stack3.drop 0).take 128 = kyberDecMSpillBytes m' :=
    hPres32 (by omega) (fun _ _ _ => by simp only [kyberDecSampleWritten]; omega) h2.mSpill_eq
  have hSret3 : (stack3.drop 128).take 8 = leBytes64 sretPtr :=
    hPres32 (by omega) (fun _ _ _ => by simp only [kyberDecSampleWritten]; omega) hSret2
  have hCtPtr3 : (stack3.drop 136).take 8 = leBytes64 ctPtr :=
    hPres32 (by omega) (fun _ _ _ => by simp only [kyberDecSampleWritten]; omega) hCtPtr2
  have hRo2150_3 : (stack3.drop 144).take 16 = cst16_off2150Atom.bytes :=
    hPres32 (by omega) (fun _ _ _ => by simp only [kyberDecSampleWritten]; omega) hRo2150_2
  have hRo2140_3 : (stack3.drop 160).take 16 = cst16_off2140Atom.bytes :=
    hPres32 (by omega) (fun _ _ _ => by simp only [kyberDecSampleWritten]; omega) hRo2140_2
  have hRo2130_3 : (stack3.drop 384).take 16 = cst16_off2130Atom.bytes :=
    hPres32 (by omega) (fun _ _ _ => by simp only [kyberDecSampleWritten]; omega) hRo2130_2
  have hRo2120_3 : (stack3.drop 400).take 16 = cst16_off2120Atom.bytes :=
    hPres32 (by omega) (fun _ _ _ => by simp only [kyberDecSampleWritten]; omega) hRo2120_2
  let hPk := (sk.toList.drop 3104).take 32
  let kr := sha3_512List (m' ++ hPk)
  let kBar' := kr.take 32
  let coins := kr.drop 32
  let kRejPre := shake256List 32 ((sk.toList.drop 3136).take 32 ++ ct.toList)
  have hKBarLen : kBar'.length = 32 := by
    simp only [kBar', kr, List.length_take, sha3_512List_length]; omega
  have hCoinsLen : coins.length = 32 := by
    simp only [coins, kr, List.length_drop, sha3_512List_length]
  have hKRejLen : kRejPre.length = 32 := shake256List_length 32 _
  have hKBar3 : (stack3.drop 2624).take 32 = kBar' :=
    hPres32 (by omega) (fun _ _ _ => by simp only [kyberDecSampleWritten]; omega) h2.kGood_eq
  have hCoins3 : (stack3.drop 2656).take 32 = coins :=
    hPres32 (by omega) (fun _ _ _ => by simp only [kyberDecSampleWritten]; omega) h2.coins_eq
  have hT0_3 : (stack3.drop 22752).take 512 = poly16ToBytes t0 :=
    hPres32 (by omega) (fun _ _ _ => by simp only [kyberDecSampleWritten]; omega) h2.t0_eq
  have hT1_3 : (stack3.drop 23264).take 512 = poly16ToBytes t1 :=
    hPres32 (by omega) (fun _ _ _ => by simp only [kyberDecSampleWritten]; omega) h2.t1_eq
  have hT2_3 : (stack3.drop 23776).take 512 = poly16ToBytes t2 :=
    hPres32 (by omega) (fun _ _ _ => by simp only [kyberDecSampleWritten]; omega) h2.t2_eq
  have hT3_3 : (stack3.drop 24288).take 512 = poly16ToBytes t3 := h3.tHat3_eq
  have hKRej3 : (stack3.drop 34560).take 32 = kRejPre :=
    hPres32 (by omega) (fun _ _ _ => by simp only [kyberDecSampleWritten]; omega) h2.kRej_eq
  -- Phase 6 (`b238 → b288`): `kyberDecV5_reencNoise_ok`
  let atSlice := (stack3.drop 14560).take 10272
  have hAtLen : atSlice.length = 10272 := by
    simp only [atSlice, List.length_take, List.length_drop, h3.len]; omega
  refine Entails.trans (Q :=
      ptsTo (ab 0) .full stack3 ∗ kyberDecReencNoiseRoSep envCtx ∗
      (Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk sk.toList ∗
       ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32))
    ?_ (kyberDecV5_reencNoise_ok (kyberDec_reencMemcpy10272_ok hpl)
      (kyberDec_reencMemset1568_ok hpl) (kyberDec_reencMemset2048_ok hpl)
      (kyberDec_keccak136_1f_dual_ok hk) hAb h3.len hCoinsLen hCoins3 hAtLen rfl
      hRo2130_3 hRo2120_3 ?_)
  · refine Entails.trans (Q :=
        ptsTo (ab 0) .full stack3 ∗ (Kyber1024LoadedCtx pl ∗ Kyber1024LoadedCtx pl) ∗
        ptsTo skPtr dqSk sk.toList ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32)
      ?_ ?_
    · refine Entails.trans (Q :=
          ptsTo (ab 0) .full stack3 ∗ Kyber1024LoadedCtx pl ∗
          ptsTo skPtr dqSk sk.toList ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32)
        (by sep_cancel) ?_
      exact sepConj_mono_right _ (sepConj_mono_left _ (by rw [← pers_dup]; exact Entails.refl _))
    · refine Entails.trans (sepConj_mono_right _
        (sepConj_mono_left _ (sepConj_mono_left _ (ctx_reencNoiseRoSep onExit pl)))) (by sep_perm)
  intro stack4 hLen4 hAt4 _hCtZero4 hR4 hE1_4 hE2_4 hPres43_raw
  have hPres43 : ∀ {off len : Nat} {val : List (BitVec 8)},
      off + len ≤ 34800 →
      (∀ idx, off ≤ idx → idx < off + len → ¬ kyberDecReencNoiseWritten idx) →
      (stack3.drop off).take len = val → (stack4.drop off).take len = val := by
    intro off len val hB hDisj hEq
    rw [← hEq]; apply slice_eq_of_getElem?; intro j hj
    exact hPres43_raw (off + j) (by omega) (hDisj (off + j) (by omega) (by omega))
  have hMSpill4 : (stack4.drop 0).take 128 = kyberDecMSpillBytes m' :=
    hPres43 (by omega) (fun _ _ _ => by simp only [kyberDecReencNoiseWritten]; omega) hMSpill3
  have hSret4 : (stack4.drop 128).take 8 = leBytes64 sretPtr :=
    hPres43 (by omega) (fun _ _ _ => by simp only [kyberDecReencNoiseWritten]; omega) hSret3
  have hCtPtr4 : (stack4.drop 136).take 8 = leBytes64 ctPtr :=
    hPres43 (by omega) (fun _ _ _ => by simp only [kyberDecReencNoiseWritten]; omega) hCtPtr3
  have hRo2150_4 : (stack4.drop 144).take 16 = cst16_off2150Atom.bytes :=
    hPres43 (by omega) (fun _ _ _ => by simp only [kyberDecReencNoiseWritten]; omega) hRo2150_3
  have hRo2140_4 : (stack4.drop 160).take 16 = cst16_off2140Atom.bytes :=
    hPres43 (by omega) (fun _ _ _ => by simp only [kyberDecReencNoiseWritten]; omega) hRo2140_3
  have hKBar4 : (stack4.drop 2624).take 32 = kBar' :=
    hPres43 (by omega) (fun _ _ _ => by simp only [kyberDecReencNoiseWritten]; omega) hKBar3
  have hKRej4 : (stack4.drop 34560).take 32 = kRejPre :=
    hPres43 (by omega) (fun _ _ _ => by simp only [kyberDecReencNoiseWritten]; omega) hKRej3
  have hAtSub : ∀ {sub len : Nat}, sub + len ≤ 10272 →
      (stack4.drop (4288 + sub)).take len = (stack3.drop (14560 + sub)).take len := by
    intro sub len hSub
    rw [← slice_sub_eq (o1 := 4288) (l1 := 10272) hSub, hAt4]
    exact slice_sub_eq (o1 := 14560) (l1 := 10272) hSub
  have hA4 : ∀ i j : Fin 4,
      (stack4.drop (4288 + 2048 * i.val + 512 * j.val)).take 512 = poly16ToBytes (aMat16 i j) := by
    intro i j
    have hi := i.isLt; have hj := j.isLt
    have hSub := hAtSub (sub := 2048 * i.val + 512 * j.val) (len := 512) (by omega)
    rw [← Nat.add_assoc, ← Nat.add_assoc] at hSub
    rw [hSub, ← decaps768_poly16ToBytes_eq]
    exact h3.aMat_eq i j
  have hT0_4 : (stack4.drop 12480).take 512 = poly16ToBytes t0 :=
    (hAtSub (sub := 8192) (len := 512) (by omega)).trans hT0_3
  have hT1_4 : (stack4.drop 12992).take 512 = poly16ToBytes t1 :=
    (hAtSub (sub := 8704) (len := 512) (by omega)).trans hT1_3
  have hT2_4 : (stack4.drop 13504).take 512 = poly16ToBytes t2 :=
    (hAtSub (sub := 9216) (len := 512) (by omega)).trans hT2_3
  have hT3_4 : (stack4.drop 14016).take 512 = poly16ToBytes t3 :=
    (hAtSub (sub := 9728) (len := 512) (by omega)).trans hT3_3
  -- Phase 7 (`b288 → b333`): `kyberDecV5_reencU_ok`
  have hReencUCalls : KyberDecReencUCallsOk envCtx :=
    { memset_ok := kyberDec_memset_full_ok hpl
      memcpy_ok := kyberDec_memcpy_full_ok hpl .full }
  refine Entails.trans (Q :=
      ptsTo (ab 0) .full stack4 ∗
      kyberDecReencURoSep envCtx (kyberDecSymAddr pl 6) .discarded ∗
      (Kyber1024LoadedCtx pl ∗ ptsTo skPtr dqSk sk.toList ∗
       ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32))
    ?_ (kyberDecV5_reencU_ok (zetasPtr := kyberDecSymAddr pl 6)
      (x29Val := ab 0 + 34864#64) (e2Bytes := poly16ToBytes (kyberEncE2 coins))
      hReencUCalls rfl rfl hAb hLen4 (poly16ToBytes_length _)
      hRo2150_4 hRo2140_4 hA4 hR4 hE1_4 hE2_4 ?_)
  · refine Entails.trans (Q :=
        ptsTo (ab 0) .full stack4 ∗ (Kyber1024LoadedCtx pl ∗ Kyber1024LoadedCtx pl) ∗
        ptsTo skPtr dqSk sk.toList ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32)
      ?_ ?_
    · refine Entails.trans (Q :=
          ptsTo (ab 0) .full stack4 ∗ Kyber1024LoadedCtx pl ∗
          ptsTo skPtr dqSk sk.toList ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32)
        (by sep_cancel) ?_
      exact sepConj_mono_right _ (sepConj_mono_left _ (by rw [← pers_dup]; exact Entails.refl _))
    · refine Entails.trans (sepConj_mono_right _
        (sepConj_mono_left _ (sepConj_mono_left _ (ctx_reencURoSep onExit pl)))) (by sep_perm)
  intro stack5 _u hLen5 hOff2150_5 hOff2140_5 hE2_0_5 hE2_1_5 hE2_2_5 hCt1_5 _hU_5 hPres54_raw
  have hPres54 : ∀ {off len : Nat} {val : List (BitVec 8)},
      off + len ≤ 34800 →
      (∀ idx, off ≤ idx → idx < off + len → ¬ kyberDecReencUWritten idx) →
      (stack4.drop off).take len = val → (stack5.drop off).take len = val := by
    intro off len val hB hDisj hEq
    rw [← hEq]; apply slice_eq_of_getElem?; intro j hj
    exact hPres54_raw (off + j) (by omega) (hDisj (off + j) (by omega) (by omega))
  have hMSpill5 : (stack5.drop 0).take 128 = kyberDecMSpillBytes m' :=
    hPres54 (by omega) (fun _ _ _ => by simp only [kyberDecReencUWritten]; omega) hMSpill4
  have hSret5 : (stack5.drop 128).take 8 = leBytes64 sretPtr :=
    hPres54 (by omega) (fun _ _ _ => by simp only [kyberDecReencUWritten]; omega) hSret4
  have hCtPtr5 : (stack5.drop 136).take 8 = leBytes64 ctPtr :=
    hPres54 (by omega) (fun _ _ _ => by simp only [kyberDecReencUWritten]; omega) hCtPtr4
  have hKBar5 : (stack5.drop 2624).take 32 = kBar' :=
    hPres54 (by omega) (fun _ _ _ => by simp only [kyberDecReencUWritten]; omega) hKBar4
  have hT0_5 : (stack5.drop 12480).take 512 = poly16ToBytes t0 :=
    hPres54 (by omega) (fun _ _ _ => by simp only [kyberDecReencUWritten]; omega) hT0_4
  have hT1_5 : (stack5.drop 12992).take 512 = poly16ToBytes t1 :=
    hPres54 (by omega) (fun _ _ _ => by simp only [kyberDecReencUWritten]; omega) hT1_4
  have hT2_5 : (stack5.drop 13504).take 512 = poly16ToBytes t2 :=
    hPres54 (by omega) (fun _ _ _ => by simp only [kyberDecReencUWritten]; omega) hT2_4
  have hT3_5 : (stack5.drop 14016).take 512 = poly16ToBytes t3 :=
    hPres54 (by omega) (fun _ _ _ => by simp only [kyberDecReencUWritten]; omega) hT3_4
  have hR0_5 : (stack5.drop 26448).take 512 = poly16ToBytes (kyberEncRHat coins 0) :=
    hPres54 (by omega) (fun _ _ _ => by simp only [kyberDecReencUWritten]; omega) (hR4 0)
  have hR1_5 : (stack5.drop 26960).take 512 = poly16ToBytes (kyberEncRHat coins 1) :=
    hPres54 (by omega) (fun _ _ _ => by simp only [kyberDecReencUWritten]; omega) (hR4 1)
  have hR2_5 : (stack5.drop 27472).take 512 = poly16ToBytes (kyberEncRHat coins 2) :=
    hPres54 (by omega) (fun _ _ _ => by simp only [kyberDecReencUWritten]; omega) (hR4 2)
  have hR3_5 : (stack5.drop 27984).take 512 = poly16ToBytes (kyberEncRHat coins 3) :=
    hPres54 (by omega) (fun _ _ _ => by simp only [kyberDecReencUWritten]; omega) (hR4 3)
  have hKRej5 : (stack5.drop 34560).take 32 = kRejPre :=
    hPres54 (by omega) (fun _ _ _ => by simp only [kyberDecReencUWritten]; omega) hKRej4
  -- Pure math bounds & representations for `t0..t3`, `r0..r3`, `e1`, `e2`, and `ct1'`
  have hNoise := kyberEncNoise_pure_spec hCoinsLen
  have hRMap := sampleVecCbd2_4_0_map_ntt hCoinsLen
  have hE1Map := sampleVecCbd2_4_4_eq hCoinsLen
  let fr0 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [0#8])))
  let fr1 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [1#8])))
  let fr2 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [2#8])))
  let fr3 := polyNtt (samplePolyCbd2 (shake256List 128 (coins ++ [3#8])))
  let fe1_0 := samplePolyCbd2 (shake256List 128 (coins ++ [4#8]))
  let fe1_1 := samplePolyCbd2 (shake256List 128 (coins ++ [5#8]))
  let fe1_2 := samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))
  let fe1_3 := samplePolyCbd2 (shake256List 128 (coins ++ [7#8]))
  let fe2 := samplePolyCbd2 (shake256List 128 (coins ++ [8#8]))
  have hR0_r : PolyRepresents (kyberEncRHat coins 0) fr0 := by
    have h := (hNoise.1 0).2.2; rw [hRMap] at h; exact h
  have hR1_r : PolyRepresents (kyberEncRHat coins 1) fr1 := by
    have h := (hNoise.1 1).2.2; rw [hRMap] at h; exact h
  have hR2_r : PolyRepresents (kyberEncRHat coins 2) fr2 := by
    have h := (hNoise.1 2).2.2; rw [hRMap] at h; exact h
  have hR3_r : PolyRepresents (kyberEncRHat coins 3) fr3 := by
    have h := (hNoise.1 3).2.2; rw [hRMap] at h; exact h
  have hE1_0_r : PolyRepresents (kyberEncE1 coins 0) fe1_0 := by
    have h := (hNoise.2.1 0).2.2; rw [hE1Map] at h; exact h
  have hE1_1_r : PolyRepresents (kyberEncE1 coins 1) fe1_1 := by
    have h := (hNoise.2.1 1).2.2; rw [hE1Map] at h; exact h
  have hE1_2_r : PolyRepresents (kyberEncE1 coins 2) fe1_2 := by
    have h := (hNoise.2.1 2).2.2; rw [hE1Map] at h; exact h
  have hE1_3_r : PolyRepresents (kyberEncE1 coins 3) fe1_3 := by
    have h := (hNoise.2.1 3).2.2; rw [hE1Map] at h; exact h
  have hT0Spec := byteDecodeMod12_poly16_spec ((sk.toList.drop 1536).take 384)
  have hT1Spec := byteDecodeMod12_poly16_spec ((sk.toList.drop 1920).take 384)
  have hT2Spec := byteDecodeMod12_poly16_spec ((sk.toList.drop 2304).take 384)
  have hT3Spec := byteDecodeMod12_poly16_spec ((sk.toList.drop 2688).take 384)
  have hAMat := h3.aMat_rep
  let aTrans := sampleMatrixWith sampleNtt 4 ((sk.toList.drop 3072).take 32) false
  have hRowEq : ∀ (i : Fin 4) (fe1 : Poly),
      PolyRepresents (kyberEncE1 coins i) fe1 →
      let u16 := kyberDecUPoly (aMat16 i 0) (aMat16 i 1) (aMat16 i 2) (aMat16 i 3)
        (kyberEncRHat coins 0) (kyberEncRHat coins 1) (kyberEncRHat coins 2)
        (kyberEncRHat coins 3) (kyberEncE1 coins i)
      kyberDecSer11PolyBytes u16 =
        compressAndEncode 11
          (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD i.val #[]) #[fr0, fr1, fr2, fr3])) fe1) := by
    intro i fe1 hFe1
    have hU := kyberDecUPoly_spec
      (polyBounded16_mono' (by decide) (hAMat i 0).1)
      (polyBounded16_mono' (by decide) (hAMat i 1).1)
      (polyBounded16_mono' (by decide) (hAMat i 2).1)
      (polyBounded16_mono' (by decide) (hAMat i 3).1)
      (polyBounded16_mono' (by decide) (hNoise.1 0).2.1)
      (polyBounded16_mono' (by decide) (hNoise.1 1).2.1)
      (polyBounded16_mono' (by decide) (hNoise.1 2).2.1)
      (polyBounded16_mono' (by decide) (hNoise.1 3).2.1)
      (hAMat i 0).2 (hAMat i 1).2 (hAMat i 2).2 (hAMat i 3).2
      hR0_r hR1_r hR2_r hR3_r (hNoise.2.1 i).2.1 hFe1
    dsimp only at hU
    rw [vecDotNtt_4_of_getD] at hU
    exact kyberDecSer11PolyBytes_eq_compressAndEncode (polyAdd_size _ _) (by decide) hU.1 hU.2
  have hCt1Eq :
      (stack5.drop 24832).take 1408 =
        compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) #[fr0, fr1, fr2, fr3])) fe1_0) ++
        compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) #[fr0, fr1, fr2, fr3])) fe1_1) ++
        compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) #[fr0, fr1, fr2, fr3])) fe1_2) ++
        compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) #[fr0, fr1, fr2, fr3])) fe1_3) := by
    rw [hCt1_5, hRowEq 0 fe1_0 hE1_0_r, hRowEq 1 fe1_1 hE1_1_r,
      hRowEq 2 fe1_2 hE1_2_r, hRowEq 3 fe1_3 hE1_3_r]
    rfl
  have hCt1Len :
      (compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 0 #[]) #[fr0, fr1, fr2, fr3])) fe1_0) ++
       compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 1 #[]) #[fr0, fr1, fr2, fr3])) fe1_1) ++
       compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 2 #[]) #[fr0, fr1, fr2, fr3])) fe1_2) ++
       compressAndEncode 11 (polyAdd (polyInvNtt (vecDotNtt 4 (aTrans.getD 3 #[]) #[fr0, fr1, fr2, fr3])) fe1_3)).length =
      1408 := by
    simp [compressAndEncode_length]
  -- Phase 8 (`b333 → ret`): `kyberDecV5_reencV_ok`
  have hReencVCalls : KyberDecReencVCallsOk envCtx dqCt :=
    { memcpy_ok := kyberDec_memcpy_full_ok hpl .full
      keccak136_06_ok := kyberDec_keccak136_06_single_ok hk .full dqCt
      keccak136_1f_32_ok := kyberDec_keccak136_1f_single_ok hk 32 .full .full
      ctSelect_ok := kyberDec_ctSelect_ok hpl dqCt }
  refine Entails.trans (Q :=
      ptsTo (ab 0) .full stack5 ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32 ∗
      kyberDecReencVRoSep envCtx (kyberDecSymAddr pl 6) .discarded .discarded .discarded ∗
      ptsTo skPtr dqSk sk.toList)
    ?_ (kyberDecV5_reencV_ok (zetasPtr := kyberDecSymAddr pl 6)
      (dqZ := .discarded) (dq48 := .discarded) (dq49 := .discarded)
      (t0 := t0) (t1 := t1) (t2 := t2) (t3 := t3)
      (r0 := kyberEncRHat coins 0) (r1 := kyberEncRHat coins 1)
      (r2 := kyberEncRHat coins 2) (r3 := kyberEncRHat coins 3)
      (e2 := kyberEncE2 coins)
      (ft0 := byteDecodeMod 12 ((sk.toList.drop 1536).take 384))
      (ft1 := byteDecodeMod 12 ((sk.toList.drop 1920).take 384))
      (ft2 := byteDecodeMod 12 ((sk.toList.drop 2304).take 384))
      (ft3 := byteDecodeMod 12 ((sk.toList.drop 2688).take 384))
      (fr0 := fr0) (fr1 := fr1) (fr2 := fr2) (fr3 := fr3) (fe2 := fe2)
      hReencVCalls rfl rfl rfl hAb hCtBnd hLen5 hMLen hCtLen hCt1Len hKBarLen hKRejLen
      hMSpill5 hSret5 hCtPtr5 hOff2150_5 hOff2140_5 hE2_0_5 hE2_1_5 hE2_2_5 hKBar5
      hT0_5 hT1_5 hT2_5 hT3_5 hCt1Eq hR0_5 hR1_5 hR2_5 hR3_5 hKRej5
      (polyBounded16_mono' (by decide) hT0Spec.1)
      (polyBounded16_mono' (by decide) hT1Spec.1)
      (polyBounded16_mono' (by decide) hT2Spec.1)
      (polyBounded16_mono' (by decide) hT3Spec.1)
      (polyBounded16_mono' (by decide) (hNoise.1 0).2.1)
      (polyBounded16_mono' (by decide) (hNoise.1 1).2.1)
      (polyBounded16_mono' (by decide) (hNoise.1 2).2.1)
      (polyBounded16_mono' (by decide) (hNoise.1 3).2.1)
      hNoise.2.2.2.1
      hT0Spec.2 hT1Spec.2 hT2Spec.2 hT3Spec.2
      hR0_r hR1_r hR2_r hR3_r hNoise.2.2.2.2 ?_)
  · refine Entails.trans (Q :=
        ptsTo (ab 0) .full stack5 ∗ Kyber1024LoadedCtx pl ∗
        ptsTo skPtr dqSk sk.toList ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32)
      (by sep_cancel) ?_
    refine Entails.trans (sepConj_mono_right _
      (sepConj_mono_left _ (ctx_reencVRoSep onExit pl))) (by sep_perm)
  · have hCoinsTake : coins = (kr.drop 32).take 32 := by
      simp only [coins, List.take_of_length_le (Nat.le_of_eq hCoinsLen)]
    dsimp only [post]
    have hResEq := kyberDec_pipeline_bridge sk ct m' h1.mPrime_def coins hCoinsTake
    rw [hResEq]
    refine Entails.trans (Q :=
        ptsTo skPtr dqSk sk.toList ∗ ptsTo ctPtr dqCt ct.toList ∗
        ptsTo sretPtr .full (kyber1024DecapsVec sk ct).toList)
      (by sep_cancel) (by sep_frame)

/-! ## 5. `neon::kyber_decapsulate` & `kyber::decapsulate` `AbiCallOk` Proofs -/

/-- Full `AbiCallOk` contract for `neon::kyber_decapsulate` (`kyberDecapsNeonAtom`,
    `+0x0000 .. +0xe6e4`) under `Kyber1024DecapsTerminates sk.toList`. -/
theorem kyber_decapsulate_neon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (dqSk dqCt : Dfrac)
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568) :
    AbiCallOk onExit (pl.atomAddr kyberDecapsNeonAtom.id)
      (Kyber1024LoadedCtx pl) (kyberDecapsNeonSpec dqSk dqCt sk ct) := by
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        match args with
        | [.int .w64 sretPtr, .int .w64 skPtr, .int .w64 ctPtr] =>
          Kyber1024LoadedCtx pl ∗
          ⌜Kyber1024DecapsTerminates sk.toList⌝ ∗
          ptsTo skPtr dqSk sk.toList ∗
          ptsTo ctPtr dqCt ct.toList ∗
          ptsToUninit sretPtr 32
        | _ => ⌜False⌝
      post := fun args rets =>
        match args with
        | [.int .w64 sretPtr, .int .w64 skPtr, .int .w64 ctPtr] =>
          ptsTo skPtr dqSk sk.toList ∗
          ptsTo ctPtr dqCt ct.toList ∗
          ptsTo sretPtr .full (kyber1024DecapsVec sk ct).toList ∗
          ⌜rets = []⌝
        | _ => ⌜False⌝ }
  have hV4Ok :
      AbiCallOk onExit (pl.atomAddr kyberDecapsNeonAtom.id) (Kyber1024LoadedCtx pl)
        (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec mlkemV5KyberDec_cc
          (mlkemV5KyberDec_hints.frameSize + 1136) v4Spec) .sysv := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidrWith (kyberDec_lowerSound hpl) ?_
    intro args ab hLay
    have hAlign := ab0_mod16_of_layout hLay
    rw [← boundedAllocas_eq_allocaRes]
    refine wpFnTerm_of_wpPromotedBlock arm64V4Arch (kyberDecEnvCtx onExit pl) { tlsBase := 0#64 }
      ab (fun out _ => onExit out) mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
      kyberDecV5_keptPlan_valid (v4Spec.pre args) (v4Spec.post args) (v4Spec.post args) args ?_
    rw [kyberDec_l1_entry, initRegs_keptPlan, planKeptRes_kyberDec_eq]
    dsimp only [v4Spec]
    split
    · next sretPtr skPtr ctPtr =>
      exact kyberDec_v5_body_ok hpl hk dqSk dqCt sk ct ab hAlign sretPtr skPtr ctPtr
    · exact pure_sepConj_elim_left False.elim
  refine abiCallOk_absorb_ctx (Entails.refl _) ?_
  refine AbiCallOk.conseq
    (by dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, kyberDecapsNeonSpec]; decide)
    ?_ ?_ hV4Ok
  · intro rb
    dsimp only [kyberDecapsNeonSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec,
      readCallConvArgs, mlkemV5KyberDec_cc, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs,
      List.map]
    exact Entails.refl _
  · intro rb rb'
    dsimp only [kyberDecapsNeonSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec,
      readCallConvArgs, readCallConvRets, mlkemV5KyberDec_cc,
      ProofLib.Arm64.V4.Arm64Loc.readMachineRegs, List.map]
    sep_cancel

/-- Full `AbiCallOk` contract for `mlkem1024::kyber::decapsulate` (`kyberDecapsAtom`)
    under `Kyber1024DecapsTerminates sk.toList`. -/
theorem kyber_decapsulate_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (dqSk dqCt : Dfrac)
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568) :
    AbiCallOk onExit (pl.atomAddr kyberDecapsAtom.id)
      (Kyber1024LoadedCtx pl) (kyberDecapsSpec dqSk dqCt sk ct) :=
  kyber_decapsulate_wrapper_ok hpl dqSk dqCt sk ct
    (kyber_decapsulate_neon_ok hpl hk dqSk dqCt sk ct)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsTop
