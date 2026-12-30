/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Layer0.EncapsStateToBytes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.CryptoAtoms
import GeneratedLean.VDec.MlKemV5Encaps1Decomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
import LibsignalBinary.Proofs.Crypto.MlKem.PolyNeon
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Prologue
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Sample
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5NoiseR
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5NoiseE
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5DotInvNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Compress

/-!
# `encapsulate1_serialized` End-to-End Composition (`Encaps1TopSer`)

Composes the 6 ProofLib V5 phases (`Encaps1V5Prologue`, `Encaps1V5Sample`, `Encaps1V5NoiseR`,
`Encaps1V5NoiseE`, `Encaps1V5DotInvNtt`, `Encaps1V5Compress`) of `encapsulate1_serialized`
(`+0x0000 .. +0x7ba4`, `7,933` instructions, `31,732` B) via `mlkemV5Encaps1_lowerSoundWith_liveVeneers`
into an `AbiCallOk` contract (`encapsulate1_serialized_ok`) under
`Shake128MatrixTerminates (hdr64.take 32) 3` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1TopSer

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails MachineRegs Reaches SepProp SepPersistent StackBelow
  emp ptsTo ptsToUninit ptsTo_uninit_of_full pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_mono_left sepConj_mono_right bupd_intro bupd_frame_l bupd_frame_r bupd_sepConj bupd_mono
  regsOwn
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded ObjDataAtom roDataAtomLoaded_noRelocs)
open AtomSep.ABI.V2 (CallSig FnSpecAt fnSpecAt_of_abiCallOk)
open VerifiedLibraries.MuslRust (
  memsetAtom memcpyAtom memsetSpec memcpyUninitSpec memset_sym_ok memcpy_uninit_sym_ok
)
open CryptoGames.SHA3 (sha3_512List shake256List keccakRoundConstants)
open CryptoGames.MLKEM (
  Poly Poly16 zeroPoly polyAdd polyNtt polyInvNtt vecDotNtt sampleNtt sampleMatrixWith
  samplePolyCbd2 sampleVecCbd2 compressAndEncode bytesToPoly16
  Shake128MatrixTerminates mlkem768Encaps1With
)
open LibsignalBinary.Generated.Crypto (
  libcrux_ml_kem_cst16_off0Atom libcrux_ml_kem_cst16_off10Atom libcrux_ml_kem_cst16_off20Atom
  libcrux_ml_kem_cst16_off30Atom libcrux_ml_kem_cst16_off40Atom libcrux_ml_kem_cst16_off50Atom
  libcrux_ml_kem_cst16_off60Atom libcrux_ml_kem_cst16_off70Atom libcrux_ml_kem_cst16_off80Atom
  libcrux_ml_kem_cst16_off90Atom libcrux_ml_kem_cst16_offa0Atom libcrux_ml_kem_cst16_offb0Atom
  libcrux_ml_kem_cst16_offc0Atom libcrux_ml_kem_cst16_offd0Atom libcrux_ml_kem_cst16_offe0Atom
  libcrux_ml_kem_cst16_offf0Atom libcrux_ml_kem_cst16_off100Atom libcrux_ml_kem_cst16_off110Atom
  libcrux_ml_kem_cst16_off120Atom libcrux_ml_kem_cst16_off130Atom libcrux_ml_kem_cst16_off140Atom
  libcrux_ml_kem_cst16_off150Atom libcrux_ml_kem_cst16_off160Atom libcrux_ml_kem_cst16_off170Atom
  libcrux_ml_kem_cst16_off180Atom libcrux_ml_kem_cst16_off190Atom libcrux_ml_kem_cst16_off1a0Atom
  libcrux_ml_kem_cst16_off1b0Atom libcrux_ml_kem_cst16_off1c0Atom
)
open GeneratedLean.VDec.MlKemV5Encaps1Decomp (
  mlkemV5Encaps1_cc mlkemV5Encaps1_ccEntries mlkemV5Encaps1_ccTable
  mlkemV5Encaps1_hints mlkemV5Encaps1_l1 mlkemV5Encaps1_lowerSoundWith_liveVeneers
)
open ProofLib.V4 (SymId AllocaId CallConv CallConvId Val V4CallSpec V4Fn)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64CallCfg arm64V4Arch AtomLiveVeneersLoaded
  atomLiveVeneersLoaded_of_relocs readCallConvArgs readCallConvRets callConvToCallSig?
  Arm64AbiLowerSoundTermNoTpidrWith FrameChunksAbLayout frameChunksAb frameChunkAllocaOffAux
  abiCallOk_of_abiLowerSoundTermNoTpidrWith
)
open ProofLib.Core.V5 (
  Mem2RegPlan checkMem2Reg initRegs planKeptRes boundedAllocas wpFnTerm_of_wpPromotedBlock
)
open ProofLib.Arm64.V5 (
  arm64WpPromotedBlock AllocaBounds allocaRes_extract_bounds boundedAllocas_eq_allocaRes
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_512List_length compressAndEncode_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Layer0.EncapsStateToBytes (
  encapsStateBytes polyToCenteredI16Bytes_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccak2_72_06Atom keccak2_136_1fAtom keccakRcAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes keccak2_72_06SingleSpec keccak2_136_1fSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (
  memcpyFullV4Spec fnSpecAt_memcpy_v4
)
open LibsignalBinary.Proofs.Crypto.MlKem.PolyNeon (
  encapsStateToBytesSpec encapsState_to_bytes_atom_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (keptAllocaPlan)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom encapsStateToBytesAtom zetaAtom
  Encaps1Placement Encaps1LoadedCtx Encaps1SampleRoCtx Encaps1CbdRoCtxA Encaps1CbdRoCtxB
  Encaps1InvRoCtx ctx_ser ctx_toBytes ctx_memset ctx_keccak ctx_memcpy ctx_keccakRc
  ctx_sampleRo ctx_cbdRoA ctx_cbdRoB ctx_invRo dup_ctx_roData
  poly16VecBytes poly16VecBytes_bytesToPoly16 polyBounded16_mono e2RevBytesFrom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Prologue (
  Encaps1Keccak72Ok Encaps1Memset1024Ok Encaps1Memcpy1536Ok b8Args Encaps1Phase1Stack
  encaps1V5_keptPlan_valid encaps1V5_phase1_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Sample (
  Encaps1Memset1632Ok encaps1SampleRo0Bytes encaps1SampleRo10Bytes encaps1SampleRo20Bytes
  b143Args Encaps1Phase2Stack encaps1V5_phase2_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5NoiseR (
  Encaps1Memset960Ok Encaps1Phase3RoCtx cbd2CstSlotsBytes encaps1Phase3RHat
  encaps1V5_phase3_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5NoiseE (
  cbd2CstBytes encaps1Phase4E1 encaps1Phase4E2 encaps1V5_phase4_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5DotInvNtt (
  encaps1Phase5U encaps1Phase5U_spec encaps1V5_phase5_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Compress (
  Encaps1MemcpyFullOk Encaps1MemcpyUninit960Ok Encaps1ToBytesOk encaps1V5_phase6_ok
)

/-! ## 1. Pure Specification Identities -/

/-- Output triple `(ct1, es, ss)` computed by `encapsulate1_serialized` on `hdr64` (`64` B) and
`randBytes` (`32` B). -/
@[expose] noncomputable def encaps1SerTriple
    (hdr64 randBytes : List (BitVec 8)) :
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) :=
  let hashed := sha3_512List (randBytes ++ hdr64.drop 32)
  let ss := hashed.take 32
  let coins := hashed.drop 32
  let aTrans := sampleMatrixWith sampleNtt 3 (hdr64.take 32) false
  let rHat := (sampleVecCbd2 3 coins 0).map polyNtt
  let e1 := sampleVecCbd2 3 coins 3
  let e2 := samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))
  let uVec : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    polyAdd (polyInvNtt (vecDotNtt 3 (aTrans.getD i #[]) rHat)) (e1.getD i zeroPoly)
  let ct1 := ((List.range 3).map fun i => compressAndEncode 10 (uVec.getD i zeroPoly)).flatten
  let es := encapsStateBytes rHat e2 randBytes
  (ct1, es, ss)

theorem encaps1SerTriple_lengths {hdr64 randBytes : List (BitVec 8)}
    (hrand : randBytes.length = 32) :
    (encaps1SerTriple hdr64 randBytes).1.length = 960 ∧
    (encaps1SerTriple hdr64 randBytes).2.1.length = 2080 ∧
    (encaps1SerTriple hdr64 randBytes).2.2.length = 32 := by
  dsimp only [encaps1SerTriple, encapsStateBytes]
  have h3 : List.range 3 = [0, 1, 2] := by decide
  have hhash := sha3_512List_length (randBytes ++ hdr64.drop 32)
  refine ⟨?_, ?_, ?_⟩
  · simp [h3, compressAndEncode_length]
  · simp [h3, polyToCenteredI16Bytes_length, hrand]
  · simp [hhash]

theorem mlkem768Encaps1With_eq_serTriple {hdr randBytes : List (BitVec 8)}
    (hhdr : 64 ≤ hdr.length) (hrand : randBytes.length = 32) :
    mlkem768Encaps1With sampleNtt hdr randBytes =
      some (encaps1SerTriple (hdr.take 64) randBytes) := by
  unfold mlkem768Encaps1With encaps1SerTriple encapsStateBytes
  have hlt : ¬ hdr.length < 64 := by omega
  simp only [hlt, ↓reduceIte]
  have hseed : (hdr.take 64).take 32 = hdr.take 32 := by
    rw [List.take_take, Nat.min_eq_left (by decide)]
  have hpkHash : (hdr.take 64).drop 32 = (hdr.drop 32).take 32 := by
    rw [List.drop_take]
  have hm : randBytes.take 32 = randBytes := List.take_of_length_le (by omega)
  have hcoins :
      (sha3_512List (randBytes ++ (hdr.take 64).drop 32)).drop 32 =
        ((sha3_512List (randBytes ++ (hdr.take 64).drop 32)).drop 32).take 32 := by
    symm
    apply List.take_of_length_le
    simp [sha3_512List_length]
  rw [hseed, hpkHash, hm, ← hpkHash, ← hcoins]

/-! ## 2. AAPCS64 Specification & End-to-End `AbiCallOk` for `encapsulate1_serialized` -/

/-- AAPCS64 specification for `encapsulate1_serialized` (`sretPtr` in `x0`, `hdr64` in `x1`,
`randBytes` in `x2`, `esPtr/esLen` in `x3/x4`, `ssPtr/ssLen` in `x5/x6`, `18,192`-byte stack). -/
@[expose] noncomputable def encapsulate1SerializedSpec
    (sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen : BitVec 64)
    (dqHdr dqRand : Dfrac) (hdr64 randBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 18192
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = hdrPtr ∧ rb.x2 = randPtr ∧
      rb.x3 = esPtr ∧ rb.x4 = esLen ∧ rb.x5 = ssPtr ∧ rb.x6 = ssLen ∧
      2080 ≤ esLen.toNat ∧ 32 ≤ ssLen.toNat ∧ sretPtr.toNat + 961 ≤ 2 ^ 64 ∧
      hdr64.length = 64 ∧ randBytes.length = 32 ∧
      Shake128MatrixTerminates (hdr64.take 32) 3⌝ ∗
    ptsToUninit sretPtr 961 ∗
    ptsToUninit esPtr 2080 ∗
    ptsToUninit ssPtr 32 ∗
    ptsTo hdrPtr dqHdr hdr64 ∗
    ptsTo randPtr dqRand randBytes
  post := fun _ _ =>
    let (ct1, es, ss) := encaps1SerTriple hdr64 randBytes
    ptsTo sretPtr .full ([0#8] ++ ct1) ∗
    ptsTo esPtr .full es ∗
    ptsTo ssPtr .full ss ∗
    ptsTo hdrPtr dqHdr hdr64 ∗
    ptsTo randPtr dqRand randBytes

@[simp] theorem encapsulate1SerializedSpec_frameX30
    (sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen : BitVec 64)
    (dqHdr dqRand : Dfrac) (hdr64 randBytes : List (BitVec 8)) :
    (encapsulate1SerializedSpec sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen
      dqHdr dqRand hdr64 randBytes).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 3. ProofLib V5 Lowering & Phase-Composition Stitch -/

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
    (fun pc' => sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPost rb rb')))))
    (hOk rb cap hsp (Nat.le_trans hStack hcap))

private theorem planKeptRes_encaps1Plan (ab : AllocaId → BitVec 64) :
    planKeptRes arm64V4Arch.logic mlkemV5Encaps1_l1.allocas (keptAllocaPlan 16896) ab =
      ptsToUninit (ab 0) 16896 := by
  have hPart : ProofLib.Core.V5.allSlotPartitions mlkemV5Encaps1_l1.allocas (keptAllocaPlan 16896) =
      [(0, [.kept 0 0 16896])] := rfl
  rw [planKeptRes, hPart]
  simp [ProofLib.Core.V5.slotKeptRes, AtomSep.sepConj_emp]

private theorem frameChunksAbLayout_encaps1_align {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout mlkemV5Encaps1_hints.frameSize mlkemV5Encaps1_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases h with ⟨sp0, hsp0, rfl⟩
  have hoff : frameChunkAllocaOffAux (-(mlkemV5Encaps1_hints.frameSize : Int)) 0
      mlkemV5Encaps1_hints.chunks = some (-17056) := rfl
  have hab0 : frameChunksAb sp0 mlkemV5Encaps1_hints.frameSize mlkemV5Encaps1_hints.chunks 0 =
      sp0 + ProofLib.V4.L1.intToBv64 (-17056) := by
    simp only [frameChunksAb, hoff, Option.getD_some]
  rw [hab0]
  have hc : (ProofLib.V4.L1.intToBv64 (-17056)).toNat = 2 ^ 64 - 17056 := by decide
  rw [BitVec.toNat_add, hc]
  omega

private theorem subslice_eq_of_slice_eq {l₁ l₂ : List (BitVec 8)} {a m b n : Nat}
    (h : (l₁.drop a).take m = (l₂.drop a).take m)
    (hab : a ≤ b) (hbn : b + n ≤ a + m) :
    (l₁.drop b).take n = (l₂.drop b).take n := by
  have hsub : ∀ l : List (BitVec 8),
      (l.drop b).take n = (((l.drop a).take m).drop (b - a)).take n := by
    intro l
    rw [List.drop_take, List.drop_drop, List.take_take]
    have h1 : a + (b - a) = b := by omega
    have h2 : min n (m - (b - a)) = n := by omega
    rw [h1, h2]
  rw [hsub l₁, hsub l₂, h]

private theorem subslice_eq_of_take_eq {l₁ l₂ : List (BitVec 8)} {m b n : Nat}
    (h : l₁.take m = l₂.take m) (hbn : b + n ≤ m) :
    (l₁.drop b).take n = (l₂.drop b).take n :=
  subslice_eq_of_slice_eq (a := 0) (by simpa using h) (Nat.zero_le b) (by omega)

private theorem subslice_eq_of_drop_eq {l₁ l₂ : List (BitVec 8)} {a b n : Nat}
    (h : l₁.drop a = l₂.drop a) (hab : a ≤ b) :
    (l₁.drop b).take n = (l₂.drop b).take n := by
  have h1 : a + (b - a) = b := by omega
  rw [← h1, ← List.drop_drop, h, List.drop_drop]

private theorem ctx_sep_pair {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (dup_ctx_roData hB) (sepConj_mono_left B hA)

/-! ### 3.1 External Callee `V4CallSpec`s & `Arm64EnvCtx` -/

private def keccak72SingleFullV4Spec (msgPtr : BitVec 64)
    (msg oldOut0 oldOut1 : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    let descPtr := (args.getD 0 (.int .w64 0#64)).as64
    let out0Ptr := (args.getD 1 (.int .w64 0#64)).as64
    let out1Ptr := (args.getD 2 (.int .w64 0#64)).as64
    ⌜msg.length = 64 ∧ oldOut0.length = 64 ∧ oldOut1.length = 64 ∧
      msgPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
    ptsTo descPtr .full (leBytes64 msgPtr ++ leBytes64 64#64 ++ leBytes64 msgPtr ++ leBytes64 64#64) ∗
    ptsTo msgPtr .full msg ∗
    ptsTo out0Ptr .full oldOut0 ∗
    ptsTo out1Ptr .full oldOut1
  post := fun args rets =>
    let descPtr := (args.getD 0 (.int .w64 0#64)).as64
    let out0Ptr := (args.getD 1 (.int .w64 0#64)).as64
    let out1Ptr := (args.getD 2 (.int .w64 0#64)).as64
    ptsTo descPtr .full (leBytes64 msgPtr ++ leBytes64 64#64 ++ leBytes64 msgPtr ++ leBytes64 64#64) ∗
    ptsTo msgPtr .full msg ∗
    ptsTo out0Ptr .full (sha3_512List msg) ∗
    ptsTo out1Ptr .full (sha3_512List msg) ∗
    ⌜∃ r0 : BitVec 64, rets = [.int .w64 r0]⌝

private def memsetFullV4Spec (oldBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ⌜oldBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
    ptsTo dst .full oldBs
  post := fun args rets =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let val := (args.getD 1 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ptsTo dst .full (List.replicate n.toNat (val.truncate 8)) ∗
    ⌜rets = [.int .w64 dst]⌝

private def memcpyUninitV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let src := (args.getD 1 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs
  post := fun args rets =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let src := (args.getD 1 (.int .w64 0#64)).as64
    ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜rets = [.int .w64 dst]⌝

private def keccak136_1fFullV4Spec (dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 oldOut0 oldOut1 : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 2
  pre := fun args =>
    let descPtr := (args.getD 0 (.int .w64 0#64)).as64
    let out0Ptr := (args.getD 1 (.int .w64 0#64)).as64
    let out0Len := (args.getD 2 (.int .w64 0#64)).as64
    let out1Ptr := (args.getD 3 (.int .w64 0#64)).as64
    let out1Len := (args.getD 4 (.int .w64 0#64)).as64
    ⌜out0Len = 128#64 ∧ out1Len = 128#64 ∧
      msg0.length = 33 ∧ msg1.length = 33 ∧
      oldOut0.length = 128 ∧ oldOut1.length = 128 ∧
      p0.toNat + 33 ≤ 2 ^ 64 ∧ p1.toNat + 33 ≤ 2 ^ 64⌝ ∗
    ptsTo descPtr .full (leBytes64 p0 ++ leBytes64 33#64 ++ leBytes64 p1 ++ leBytes64 33#64) ∗
    ptsTo p0 dq0 msg0 ∗
    ptsTo p1 dq1 msg1 ∗
    ptsTo out0Ptr .full oldOut0 ∗
    ptsTo out1Ptr .full oldOut1
  post := fun args rets =>
    let descPtr := (args.getD 0 (.int .w64 0#64)).as64
    let out0Ptr := (args.getD 1 (.int .w64 0#64)).as64
    let out1Ptr := (args.getD 3 (.int .w64 0#64)).as64
    ptsTo descPtr .full (leBytes64 p0 ++ leBytes64 33#64 ++ leBytes64 p1 ++ leBytes64 33#64) ∗
    ptsTo p0 dq0 msg0 ∗
    ptsTo p1 dq1 msg1 ∗
    ptsTo out0Ptr .full (shake256List 128 msg0) ∗
    ptsTo out1Ptr .full (shake256List 128 msg1) ∗
    ⌜∃ rv, rets = [rv]⌝

private def encapsStateToBytesV4Spec (esBytes : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    let src := (args.getD 0 (.int .w64 0#64)).as64
    let dst := (args.getD 1 (.int .w64 0#64)).as64
    let len := (args.getD 2 (.int .w64 0#64)).as64
    ⌜esBytes.length = 2080 ∧ 2080 ≤ len.toNat⌝ ∗
    ptsTo src .full esBytes ∗ ptsToUninit dst 2080
  post := fun args rets =>
    let src := (args.getD 0 (.int .w64 0#64)).as64
    let dst := (args.getD 1 (.int .w64 0#64)).as64
    ⌜rets = [.int .w64 0xff#64]⌝ ∗
    ptsTo src .full esBytes ∗ ptsTo dst .full esBytes

private def encaps1DataAtomId : SymId → Option AtomSep.ObjLink.AtomId
  | 3  => some libcrux_ml_kem_cst16_off0Atom.id
  | 4  => some libcrux_ml_kem_cst16_off10Atom.id
  | 6  => some libcrux_ml_kem_cst16_off20Atom.id
  | 8  => some libcrux_ml_kem_cst16_off70Atom.id
  | 9  => some libcrux_ml_kem_cst16_offc0Atom.id
  | 10 => some libcrux_ml_kem_cst16_offe0Atom.id
  | 11 => some libcrux_ml_kem_cst16_offf0Atom.id
  | 12 => some libcrux_ml_kem_cst16_off100Atom.id
  | 13 => some libcrux_ml_kem_cst16_off110Atom.id
  | 14 => some libcrux_ml_kem_cst16_off120Atom.id
  | 15 => some libcrux_ml_kem_cst16_off130Atom.id
  | 16 => some libcrux_ml_kem_cst16_off140Atom.id
  | 17 => some libcrux_ml_kem_cst16_off150Atom.id
  | 18 => some libcrux_ml_kem_cst16_off30Atom.id
  | 19 => some libcrux_ml_kem_cst16_off160Atom.id
  | 20 => some libcrux_ml_kem_cst16_off40Atom.id
  | 21 => some libcrux_ml_kem_cst16_off170Atom.id
  | 22 => some libcrux_ml_kem_cst16_off50Atom.id
  | 23 => some libcrux_ml_kem_cst16_off180Atom.id
  | 24 => some libcrux_ml_kem_cst16_off60Atom.id
  | 25 => some libcrux_ml_kem_cst16_off80Atom.id
  | 26 => some libcrux_ml_kem_cst16_off90Atom.id
  | 27 => some libcrux_ml_kem_cst16_offa0Atom.id
  | 28 => some libcrux_ml_kem_cst16_offb0Atom.id
  | 29 => some libcrux_ml_kem_cst16_offd0Atom.id
  | 31 => some libcrux_ml_kem_cst16_off190Atom.id
  | 32 => some libcrux_ml_kem_cst16_off1a0Atom.id
  | 34 => some libcrux_ml_kem_cst16_off1b0Atom.id
  | 35 => some libcrux_ml_kem_cst16_off1c0Atom.id
  | _  => none

private def encaps1SymSpec : SymId → Option (AtomSep.ObjLink.AtomId × Int)
  | 5  => some (keccakRcAtom.id, 0)
  | 30 => some (zetaAtom.id, 0)
  | 33 => some (zetaAtom.id, 134)
  | _  => none

private def encaps1SymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match encaps1SymSpec s with
  | some (id, add) => if add == 0 then pl.atomAddr id else pl.atomAddr id + BitVec.ofInt 64 add
  | none =>
    match encaps1DataAtomId s with
    | some id => pl.atomAddr id
    | none =>
      match s with
      | 0  => pl.atomAddr keccak2_72_06Atom.id
      | 1  => pl.symAddr "memset"
      | 2  => pl.symAddr "memcpy"
      | 7  => pl.atomAddr keccak2_136_1fAtom.id
      | 36 => pl.atomAddr encapsStateToBytesAtom.id
      | _  => 0#64

private def encaps1EnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := encaps1SymAddr pl
  callConvs := mlkemV5Encaps1_ccTable
  calls := fun sym ccId spec =>
    (sym = 0 ∧ ccId = 1 ∧ ∃ msgPtr msg oldOut0 oldOut1,
      msg.length = 64 ∧ oldOut0.length = 64 ∧ oldOut1.length = 64 ∧
      msgPtr.toNat + 64 ≤ 2 ^ 64 ∧
      spec = keccak72SingleFullV4Spec msgPtr msg oldOut0 oldOut1) ∨
    (sym = 1 ∧ ccId = 1 ∧ ∃ oldBs, spec = memsetFullV4Spec oldBs) ∨
    (sym = 2 ∧ ccId = 1 ∧
      ((∃ dstBs srcBs, spec = memcpyFullV4Spec 1 .full dstBs srcBs) ∨
       (∃ srcBs, spec = memcpyUninitV4Spec .full srcBs))) ∨
    (sym = 7 ∧ ccId = 2 ∧ ∃ dq0 dq1 p0 p1 msg0 msg1 oldOut0 oldOut1,
      msg0.length = 33 ∧ msg1.length = 33 ∧ oldOut0.length = 128 ∧ oldOut1.length = 128 ∧
      p0.toNat + 33 ≤ 2 ^ 64 ∧ p1.toNat + 33 ≤ 2 ^ 64 ∧
      spec = keccak136_1fFullV4Spec dq0 dq1 p0 p1 msg0 msg1 oldOut0 oldOut1) ∨
    (sym = 36 ∧ ccId = 1 ∧ ∃ esBytes,
      esBytes.length = 2080 ∧ spec = encapsStateToBytesV4Spec esBytes)
  callsInd := fun _ _ _ => False

private theorem encaps1_keccak72_ok (pl : LinkPlacement) :
    Encaps1Keccak72Ok (encaps1EnvCtx pl) := fun msgPtr msg oldOut0 oldOut1 hMsg hO0 hO1 hPtr =>
  ⟨keccak72SingleFullV4Spec msgPtr msg oldOut0 oldOut1,
    Or.inl ⟨rfl, rfl, msgPtr, msg, oldOut0, oldOut1, hMsg, hO0, hO1, hPtr, rfl⟩,
    fun _ _ _ _ _ _ => pure_sepConj_intro_left ⟨hMsg, hO0, hO1, hPtr⟩ Entails.rfl,
    fun _ _ _ _ => Entails.rfl⟩

private theorem encaps1_memset_exact_ok (pl : LinkPlacement) {n : Nat} (hn : n < 2 ^ 64)
    (oldBs : List (BitVec 8)) (hLen : oldBs.length = n) :
    ∃ spec : V4CallSpec SepProp,
      (encaps1EnvCtx pl).calls 1 1 spec ∧
      (∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 →
        ptsTo dst .full oldBs ⊢
          spec.pre [.int .w64 dst, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)]) ∧
      (∀ dst : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)] rets ⊢
          ptsTo dst .full (List.replicate n 0#8) ∗ ⌜rets = [.int .w64 dst]⌝) := by
  have hToNat : (BitVec.ofNat 64 n).toNat = n := by simpa using Nat.mod_eq_of_lt hn
  refine ⟨memsetFullV4Spec oldBs, Or.inr (Or.inl ⟨rfl, rfl, oldBs, rfl⟩), ?_, ?_⟩
  · intro dst hDst
    dsimp only [memsetFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    rw [hToNat]; exact pure_sepConj_intro_left ⟨hLen, hDst⟩ Entails.rfl
  · intro dst rets
    dsimp only [memsetFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    rw [hToNat]; exact Entails.rfl

private theorem encaps1_memset_ex_ok (pl : LinkPlacement) {n : Nat} (hn : n < 2 ^ 64)
    (oldBs : List (BitVec 8)) (hLen : oldBs.length = n) :
    ∃ spec : V4CallSpec SepProp,
      (encaps1EnvCtx pl).calls 1 1 spec ∧
      (∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 →
        ptsTo dst .full oldBs ⊢
          spec.pre [.int .w64 dst, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)]) ∧
      (∀ dst : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)] rets ⊢
          ptsTo dst .full (List.replicate n 0#8) ∗ ⌜∃ rv, rets = [rv]⌝) := by
  rcases encaps1_memset_exact_ok pl hn oldBs hLen with ⟨spec, hC, hPre, hPost⟩
  refine ⟨spec, hC, hPre, fun dst rets => Entails.trans (hPost dst rets) ?_⟩
  rw [AtomSep.sepConj_comm]; refine pure_sepConj_elim_left fun hRets => ?_
  rw [AtomSep.sepConj_comm]; exact pure_sepConj_intro_left ⟨.int .w64 dst, hRets⟩ Entails.rfl

private theorem encaps1_memcpyFull_ok (pl : LinkPlacement) :
    Encaps1MemcpyFullOk (encaps1EnvCtx pl) := by
  intro n dstBs srcBs hDst hSrc hN
  have hToNat : (BitVec.ofNat 64 n).toNat = n := by simpa using Nat.mod_eq_of_lt hN
  refine ⟨memcpyFullV4Spec 1 .full dstBs srcBs,
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨dstBs, srcBs, rfl⟩⟩)), ?_, fun _ _ _ => Entails.rfl⟩
  intro dst src hDstB hSrcB
  dsimp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.as64]
  rw [hToNat]; exact pure_sepConj_intro_left ⟨hDst, hSrc, hDstB, hSrcB⟩ Entails.rfl

private theorem encaps1_memcpy1536_ok (pl : LinkPlacement) :
    Encaps1Memcpy1536Ok (encaps1EnvCtx pl) := fun dstBs srcBs hD hS =>
  encaps1_memcpyFull_ok pl 1536 dstBs srcBs hD hS (by decide)

private theorem encaps1_memcpyUninit960_ok (pl : LinkPlacement) :
    Encaps1MemcpyUninit960Ok (encaps1EnvCtx pl) := fun srcBs hSrc =>
  ⟨memcpyUninitV4Spec .full srcBs, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨srcBs, rfl⟩⟩)),
    fun _ _ hDstB hSrcB => pure_sepConj_intro_left ⟨hSrc, hDstB, hSrcB⟩ Entails.rfl,
    fun _ _ _ => Entails.rfl⟩

private theorem encaps1_keccak136_1f_ok (pl : LinkPlacement) :
    Encaps1V5NoiseR.Encaps1Keccak136_1fOk (encaps1EnvCtx pl) :=
  fun dq0 dq1 p0 p1 msg0 msg1 oldOut0 oldOut1 hM0 hM1 hO0 hO1 hP0 hP1 =>
    ⟨keccak136_1fFullV4Spec dq0 dq1 p0 p1 msg0 msg1 oldOut0 oldOut1,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dq0, dq1, p0, p1, msg0, msg1, oldOut0, oldOut1,
        hM0, hM1, hO0, hO1, hP0, hP1, rfl⟩))),
      fun _ _ _ _ _ _ => pure_sepConj_intro_left ⟨rfl, rfl, hM0, hM1, hO0, hO1, hP0, hP1⟩ Entails.rfl,
      fun _ _ _ _ => Entails.rfl⟩

private theorem encaps1_toBytes_ok (pl : LinkPlacement) :
    Encaps1ToBytesOk (encaps1EnvCtx pl) := fun esBytes hLen =>
  ⟨encapsStateToBytesV4Spec esBytes,
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, esBytes, hLen, rfl⟩))),
    fun _ _ _ hEsLen => pure_sepConj_intro_left ⟨hLen, hEsLen⟩ Entails.rfl,
    fun _ _ _ _ => Entails.rfl⟩

/-! ### 3.2 Persistent `.rodata` Extraction & Concrete Byte Identities -/

private theorem ro0_bytes_eq : libcrux_ml_kem_cst16_off0Atom.bytes = encaps1SampleRo0Bytes := by decide
private theorem ro10_bytes_eq : libcrux_ml_kem_cst16_off10Atom.bytes = encaps1SampleRo10Bytes := by decide
private theorem ro20_bytes_eq : libcrux_ml_kem_cst16_off20Atom.bytes = encaps1SampleRo20Bytes := by decide
private theorem ro1b0_bytes_eq :
    libcrux_ml_kem_cst16_off1b0Atom.bytes = leBytes128 0x01000100050405040302030207060706#128 := by decide
private theorem ro1c0_bytes_eq :
    libcrux_ml_kem_cst16_off1c0Atom.bytes = leBytes128 0x01000100010001000302030203020302#128 := by decide
private theorem cbd2CstSlotsBytes_eq : cbd2CstSlotsBytes = cbd2CstBytes := by decide +kernel
private theorem keccakRc_bytes_len : keccakRcAtom.bytes.length = 192 := by decide +kernel

private theorem keccakRc_bytes_all :
    ∀ i < 24, (keccakRcAtom.bytes.drop (8 * i)).take 8 =
      leBytes64 (keccakRoundConstants.getD i 0#64) := by
  have hAll : (List.range 24).all
      (fun i => (keccakRcAtom.bytes.drop (8 * i)).take 8 ==
        leBytes64 (keccakRoundConstants.getD i 0#64)) = true := by decide +kernel
  intro i hi
  exact beq_iff_eq.mp ((List.all_eq_true.mp hAll) i (List.mem_range.mpr hi))

private def encaps1RoData (pl : LinkPlacement) : SepProp :=
  ptsTo ((encaps1EnvCtx pl).symAddr 3) .discarded encaps1SampleRo0Bytes ∗
  ptsTo ((encaps1EnvCtx pl).symAddr 4) .discarded encaps1SampleRo10Bytes ∗
  ptsTo ((encaps1EnvCtx pl).symAddr 6) .discarded encaps1SampleRo20Bytes ∗
  ptsTo ((encaps1EnvCtx pl).symAddr 5) .discarded keccakRcAtom.bytes ∗
  Encaps1Phase3RoCtx (encaps1EnvCtx pl) ∗
  ptsTo ((encaps1EnvCtx pl).symAddr 30) .discarded zetaAtom.bytes ∗
  ptsTo ((encaps1EnvCtx pl).symAddr 34) .discarded (leBytes128 0x01000100050405040302030207060706#128) ∗
  ptsTo ((encaps1EnvCtx pl).symAddr 35) .discarded (leBytes128 0x01000100010001000302030203020302#128)

private theorem ro_from_sub {pl : LinkPlacement} {sub : SepProp} (atom : ObjDataAtom)
    (hSub : Encaps1LoadedCtx pl ⊢ sub) (hAtom : sub ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by rfl) :
    Encaps1LoadedCtx pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
  Entails.trans (Entails.trans hSub hAtom) (roDataAtomLoaded_noRelocs hnorel hlen)

private theorem encaps1LoadedCtx_phase3Ro (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ Encaps1Phase3RoCtx (encaps1EnvCtx pl) := by
  unfold Encaps1Phase3RoCtx
  have hA := ctx_cbdRoA pl; have hB := ctx_cbdRoB pl; have hI := ctx_invRo pl
  repeat' refine ctx_sep_pair ?_ ?_
  all_goals solve
    | exact ro_from_sub zetaAtom hI (by unfold Encaps1InvRoCtx; sep_cancel) rfl (by decide +kernel)
    | refine ro_from_sub _ hA ?_ rfl rfl; unfold Encaps1CbdRoCtxA; sep_cancel
    | refine ro_from_sub _ hB ?_ rfl rfl; unfold Encaps1CbdRoCtxB; sep_cancel

private theorem encaps1LoadedCtx_roData (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ encaps1RoData pl := by
  unfold encaps1RoData
  have hS := ctx_sampleRo pl; have hI := ctx_invRo pl
  refine ctx_sep_pair ?_ (ctx_sep_pair ?_ (ctx_sep_pair ?_ (ctx_sep_pair ?_
    (ctx_sep_pair ?_ (ctx_sep_pair ?_ (ctx_sep_pair ?_ ?_))))))
  · rw [← ro0_bytes_eq]; exact ro_from_sub _ hS (by unfold Encaps1SampleRoCtx; sep_cancel)
  · rw [← ro10_bytes_eq]; exact ro_from_sub _ hS (by unfold Encaps1SampleRoCtx; sep_cancel)
  · rw [← ro20_bytes_eq]; exact ro_from_sub _ hS (by unfold Encaps1SampleRoCtx; sep_cancel)
  · exact Entails.trans (ctx_keccakRc pl) (roDataAtomLoaded_noRelocs rfl (by decide +kernel))
  · exact encaps1LoadedCtx_phase3Ro pl
  · exact ro_from_sub zetaAtom hI (by unfold Encaps1InvRoCtx; sep_cancel) rfl (by decide +kernel)
  · rw [← ro1b0_bytes_eq]; exact ro_from_sub _ hI (by unfold Encaps1InvRoCtx; sep_cancel)
  · rw [← ro1c0_bytes_eq]; exact ro_from_sub _ hI (by unfold Encaps1InvRoCtx; sep_cancel)

/-! ### 3.3 Live Veneers & Lowering Soundness (`mlkemV5Encaps1_lowerSoundWith_liveVeneers`) -/

private theorem liveVeneers_encaps1 {pl : LinkPlacement} (hpl : Encaps1Placement pl) :
    (emp : SepProp) ⊢
      AtomLiveVeneersLoaded encapsulate1SerializedAtom mlkemV5Encaps1_hints pl := by
  have hAllowed :
      encapsulate1SerializedAtom.relocs.all
        (fun r =>
          if r.kind == .call26 || r.kind == .jump26 then
            if mlkemV5Encaps1_hints.blocks.any
                (fun b => !b.dead && decide (b.off ≤ r.offset) &&
                  decide (r.offset < b.off + b.insnsLen * 4)) then
              ([0x00f8, 0x01b0, 0x01c8, 0x01dc, 0x01f0, 0x0524,
                0x3290, 0x32cc, 0x33bc, 0x33ec,
                0x4c14, 0x4d08, 0x4d38, 0x5520, 0x5c48,
                0x7760, 0x77cc, 0x77e0, 0x77f0,
                0x7984, 0x7998, 0x79bc, 0x79e4, 0x7a0c, 0x7a1c, 0x7b28, 0x7b6c] :
                List Nat).contains r.offset
            else true
          else true) = true := by decide +kernel
  refine atomLiveVeneersLoaded_of_relocs fun r hMem hKind hLive => ?_
  have hr := (List.all_eq_true.mp hAllowed) r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : mlkemV5Encaps1_hints.blocks.any
      (fun b => !b.dead && decide (b.off ≤ r.offset) &&
        decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    rw [h]
    first
      | exact hpl.ven_00f8 | exact hpl.ven_01b0 | exact hpl.ven_01c8 | exact hpl.ven_01dc
      | exact hpl.ven_01f0 | exact hpl.ven_0524 | exact hpl.ven_3290 | exact hpl.ven_32cc
      | exact hpl.ven_33bc | exact hpl.ven_33ec | exact hpl.ven_4c14 | exact hpl.ven_4d08
      | exact hpl.ven_4d38 | exact hpl.ven_5520 | exact hpl.ven_5c48 | exact hpl.ven_7760
      | exact hpl.ven_77cc | exact hpl.ven_77e0 | exact hpl.ven_77f0 | exact hpl.ven_7984
      | exact hpl.ven_7998 | exact hpl.ven_79bc | exact hpl.ven_79e4 | exact hpl.ven_7a0c
      | exact hpl.ven_7a1c | exact hpl.ven_7b28 | exact hpl.ven_7b6c

private theorem encaps1_hints_callees_eq :
    mlkemV5Encaps1_hints.callees = [
      { sym := 0, target := .atom keccak2_72_06Atom.id 0, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv },
      { sym := 1, target := .sym "memset" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv },
      { sym := 2, target := .sym "memcpy" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv },
      { sym := 7, target := .atom keccak2_136_1fAtom.id 0, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv },
      { sym := 36, target := .atom encapsStateToBytesAtom.id 0, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv }
    ] := rfl

private theorem encaps1_hints_syms_ok (pl : LinkPlacement) :
    ∀ desc ∈ mlkemV5Encaps1_hints.syms,
      (encaps1EnvCtx pl).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
  have hAll : mlkemV5Encaps1_hints.syms.all
      (fun d => match encaps1SymSpec d.sym with
        | some (id, add) => d.target == .atom id 0 && d.addend == add
        | none => false) = true := by decide +kernel
  intro desc hDesc
  have hd := (List.all_eq_true.mp hAll) desc hDesc
  cases hsp : encaps1SymSpec desc.sym with
  | none => simp [hsp] at hd
  | some p =>
    rcases p with ⟨id, add⟩
    simp only [hsp, Bool.and_eq_true, beq_iff_eq] at hd
    rcases hd with ⟨hTgt, hAdd⟩
    simp only [encaps1EnvCtx, encaps1SymAddr, hsp, hTgt, hAdd,
      AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
    by_cases hz : add = 0 <;> simp [hz]

private theorem encaps1_hints_dataRefs_ok (pl : LinkPlacement) :
    ∀ (desc : ProofLib.Arm64.V4.Arm64DataRefDesc), desc ∈ mlkemV5Encaps1_hints.dataRefs →
      (encaps1EnvCtx pl).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
  have hAll : mlkemV5Encaps1_hints.dataRefs.all
      (fun d => match encaps1SymSpec d.sym, encaps1DataAtomId d.sym with
        | none, some id => d.symAddend == 0 && d.addend == 0 && d.target == .atom id 0
        | _, _ => false) = true := by decide +kernel
  intro desc hDesc
  have hd := (List.all_eq_true.mp hAll) desc hDesc
  cases hsp : encaps1SymSpec desc.sym with
  | some _ => simp [hsp] at hd
  | none =>
    cases hda : encaps1DataAtomId desc.sym with
    | none => simp [hsp, hda] at hd
    | some id =>
      simp only [hsp, hda, Bool.and_eq_true, beq_iff_eq] at hd
      rcases hd with ⟨⟨hSa, hA⟩, hTgt⟩
      simp [encaps1EnvCtx, encaps1SymAddr, hsp, hda, hSa, hA, hTgt,
        AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]

private theorem readArgs_cc1 (rb : MachineRegs) :
    readCallConvArgs (mlkemV5Encaps1_ccEntries[1]!).2 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
private theorem readRets_cc1 (rb : MachineRegs) :
    readCallConvRets (mlkemV5Encaps1_ccEntries[1]!).2 rb = [.int .w64 rb.x0] := rfl
private theorem readArgs_cc2 (rb : MachineRegs) :
    readCallConvArgs (mlkemV5Encaps1_ccEntries[2]!).2 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] := rfl
private theorem readRets_cc2 (rb : MachineRegs) :
    readCallConvRets (mlkemV5Encaps1_ccEntries[2]!).2 rb = [.int .w64 rb.x0] := rfl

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
  exact Entails.trans (AtomSep.sepConj_mono hp0 hp1) (bupd_sepConj _ _)

private theorem encaps1_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr encapsulate1SerializedAtom.id)
      (Encaps1LoadedCtx pl) (encaps1EnvCtx pl) mlkemV5Encaps1_cc 18192 .sysv
      (ProofLib.Arm64.V4.FrameChunksAbLayout mlkemV5Encaps1_hints.frameSize
        mlkemV5Encaps1_hints.chunks)
      mlkemV5Encaps1_l1 := by
  have hk := keccak_neon_holds hpl.toKeccak
  have hCc1 : mlkemV5Encaps1_ccTable.lookup 1 = some (mlkemV5Encaps1_ccEntries[1]!).2 := rfl
  have hCc2 : mlkemV5Encaps1_ccTable.lookup 2 = some (mlkemV5Encaps1_ccEntries[2]!).2 := rfl
  have hSig1 : callConvToCallSig? (mlkemV5Encaps1_ccEntries[1]!).2 1136 .sysv =
      some (CallSig.c 3 1 1136 .sysv) := rfl
  have hSig2 : callConvToCallSig? (mlkemV5Encaps1_ccEntries[2]!).2 1136 .sysv =
      some (CallSig.c 5 1 1136 .sysv) := rfl
  exact mlkemV5Encaps1_lowerSoundWith_liveVeneers onExit pl (Encaps1LoadedCtx pl)
    (encaps1EnvCtx pl) 1136 (fun _ => 1136)
    (ctx_ser pl) (Entails.trans (by sep_cancel) (liveVeneers_encaps1 hpl)) (fun _ _ => Nat.le_refl 1136)
    (by
      intro desc calleeCc sig spec hDesc hCc hSig hCall
      rw [encaps1_hints_callees_eq] at hDesc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hDesc
      rcases hDesc with rfl | rfl | rfl | rfl | rfl
      · -- sym 0: `keccak2<72, 0x06>`
        rw [hCc1] at hCc; cases hCc
        have hFlav : sig.flavor = .sysv := by rw [hSig1] at hSig; cases hSig; rfl
        rcases hCall with ⟨_, _, msgPtr, msg, oldOut0, oldOut1, hMsg, hO0, hO1, hPtr, rfl⟩ |
          ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          rw [resolveTarget_atom0]
          refine Entails.trans (ctx_keccak pl)
            (fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 720 ≤ 1136 by decide) ?_ ?_
              (hk.keccak2_72_06_single_ok onExit .full .full msgPtr msg))
          · intro rb
            rw [readArgs_cc1]
            dsimp only [keccak72SingleFullV4Spec, keccak2_72_06SingleSpec, keccakSlicePairBytes,
              List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
            refine pure_sepConj_elim_left fun _ => ?_
            rw [hMsg]
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsTo rb.x0 .full (leBytes64 msgPtr ++ leBytes64 64#64 ++ leBytes64 msgPtr ++ leBytes64 64#64) ∗
                ptsTo msgPtr .full msg) ∗ (ptsTo rb.x1 .full oldOut0 ∗ ptsTo rb.x2 .full oldOut1)) ?_
            refine Entails.trans (sepConj_mono_right _ (ptsTo_pair_uninit hO0 hO1))
              (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
            refine pure_sepConj_intro_left ⟨by decide, hPtr⟩ (by sep_perm)
          · intro rb rb'
            rw [readArgs_cc1, readRets_cc1]
            dsimp only [keccak72SingleFullV4Spec, keccak2_72_06SingleSpec, keccakSlicePairBytes,
              List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
            rw [hMsg]
            have hEx : ∃ r0 : BitVec 64, [Val.int .w64 rb'.x0] = [Val.int .w64 r0] := ⟨rb'.x0, rfl⟩
            exact Entails.trans (pure_sepConj_intro_left hEx Entails.rfl) (by sep_perm)
        all_goals cases h0
      · -- sym 1: `memset`
        rw [hCc1] at hCc; cases hCc
        have hFlav : sig.flavor = .sysv := by rw [hSig1] at hSig; cases hSig; rfl
        rcases hCall with ⟨h0, _⟩ | ⟨_, _, oldBs, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · cases h0
        · refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          rw [resolveTarget_sym0]
          refine Entails.trans (ctx_memset pl)
            (fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 0 ≤ 1136 by decide)
              (fun rb => by rw [readArgs_cc1]; exact bupd_intro _) ?_
              (memset_sym_ok oldBs hpl.sym_memset))
          intro rb rb'
          rw [readArgs_cc1, readRets_cc1]
          dsimp only [memsetFullV4Spec, memsetSpec, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, Val.as64]
          rw [AtomSep.sepConj_comm]; refine pure_sepConj_elim_left fun hX0 => ?_
          rw [AtomSep.sepConj_comm]; exact pure_sepConj_intro_left (by rw [hX0]) Entails.rfl
        all_goals cases h0
      · -- sym 2: `memcpy`
        rw [hCc1] at hCc; cases hCc
        have hFlav : sig.flavor = .sysv := by rw [hSig1] at hSig; cases hSig; rfl
        rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, hMc⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · cases h0
        · cases h0
        · refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          rw [resolveTarget_sym0]
          rcases hMc with ⟨dstBs, srcBs, rfl⟩ | ⟨srcBs, rfl⟩
          · exact Entails.trans (ctx_memcpy pl)
              (fnSpecAt_memcpy_v4 hpl.sym_memcpy rfl rfl hSig hFlav)
          · refine Entails.trans (ctx_memcpy pl)
              (fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 0 ≤ 1136 by decide)
                (fun rb => by rw [readArgs_cc1]; exact bupd_intro _) ?_
                (memcpy_uninit_sym_ok .full srcBs hpl.sym_memcpy))
            intro rb rb'
            rw [readArgs_cc1, readRets_cc1]
            dsimp only [memcpyUninitV4Spec, memcpyUninitSpec, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, Val.as64]
            refine Entails.trans (by sep_perm : _ ⊢ ⌜rb'.x0 = rb.x0⌝ ∗ (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 .full srcBs)) ?_
            refine pure_sepConj_elim_left fun hX0 => ?_
            have hR : [Val.int .w64 rb'.x0] = [Val.int .w64 rb.x0] := by rw [hX0]
            exact Entails.trans (pure_sepConj_intro_left hR Entails.rfl) (by sep_perm)
        all_goals cases h0
      · -- sym 7: `keccak2<136, 0x1f>`
        rw [hCc2] at hCc; cases hCc
        have hFlav : sig.flavor = .sysv := by rw [hSig2] at hSig; cases hSig; rfl
        rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
          ⟨_, _, dq0, dq1, p0, p1, msg0, msg1, oldOut0, oldOut1, hM0, hM1, hO0, hO1, hP0, hP1, rfl⟩ |
          ⟨h0, _⟩
        · cases h0
        · cases h0
        · cases h0
        · refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          rw [resolveTarget_atom0]
          refine Entails.trans (ctx_keccak pl)
            (fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 1136 ≤ 1136 by decide) ?_ ?_
              (hk.keccak2_136_1f_ok onExit 128 .full dq0 dq1 p0 p1 msg0 msg1))
          · intro rb
            rw [readArgs_cc2]
            dsimp only [keccak136_1fFullV4Spec, keccak2_136_1fSpec, keccakSlicePairBytes,
              List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
            refine pure_sepConj_elim_left fun ⟨hx2, hx4, _⟩ => ?_
            rw [hM0, hM1]
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsTo rb.x0 .full (leBytes64 p0 ++ leBytes64 33#64 ++ leBytes64 p1 ++ leBytes64 33#64) ∗
                ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1) ∗
              (ptsTo rb.x1 .full oldOut0 ∗ ptsTo rb.x3 .full oldOut1)) ?_
            refine Entails.trans (sepConj_mono_right _ (ptsTo_pair_uninit hO0 hO1))
              (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
            refine pure_sepConj_intro_left ⟨Or.inr rfl, hx2, hx4, rfl, by decide, hP0, hP1⟩ (by sep_perm)
          · intro rb rb'
            rw [readArgs_cc2, readRets_cc2]
            dsimp only [keccak136_1fFullV4Spec, keccak2_136_1fSpec, keccakSlicePairBytes,
              List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
            rw [hM0, hM1]
            have hEx : ∃ rv, [Val.int .w64 rb'.x0] = [rv] := ⟨.int .w64 rb'.x0, rfl⟩
            exact Entails.trans (pure_sepConj_intro_left hEx Entails.rfl) (by sep_perm)
        · cases h0
      · -- sym 36: `EncapsState::to_bytes`
        rw [hCc1] at hCc; cases hCc
        have hFlav : sig.flavor = .sysv := by rw [hSig1] at hSig; cases hSig; rfl
        rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, esBytes, _, rfl⟩
        · cases h0
        · cases h0
        · cases h0
        · cases h0
        · refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          rw [resolveTarget_atom0]
          refine Entails.trans (ctx_toBytes pl)
            (fnSpecAt_of_abiCallOk_v4_cc_bupd hSig hFlav (show 0 ≤ 1136 by decide)
              (fun rb => by rw [readArgs_cc1]; exact bupd_intro _) ?_
              (encapsState_to_bytes_atom_ok onExit pl .full esBytes))
          intro rb rb'
          rw [readArgs_cc1, readRets_cc1]
          dsimp only [encapsStateToBytesV4Spec, encapsStateToBytesSpec, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
          refine pure_sepConj_elim_left fun hX0 => ?_
          exact pure_sepConj_intro_left (by rw [hX0]) Entails.rfl)
    (encaps1_hints_syms_ok pl)
    (encaps1_hints_dataRefs_ok pl)

/-! ### 3.4 Six-Phase Body Composition (`b0 → b8 → b143 → b173 → b192 → b231 → ret`) -/

private noncomputable def encaps1V4Spec (pl : LinkPlacement)
    (sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen : BitVec 64)
    (dqHdr dqRand : Dfrac) (hdr64 randBytes : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr,
        .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen] ∧
      2080 ≤ esLen.toNat ∧ 32 ≤ ssLen.toNat ∧ sretPtr.toNat + 961 ≤ 2 ^ 64 ∧
      hdr64.length = 64 ∧ randBytes.length = 32 ∧
      Shake128MatrixTerminates (hdr64.take 32) 3⌝ ∗
    ptsToUninit sretPtr 961 ∗
    ptsToUninit esPtr 2080 ∗
    ptsToUninit ssPtr 32 ∗
    ptsTo hdrPtr dqHdr hdr64 ∗
    ptsTo randPtr dqRand randBytes ∗
    encaps1RoData pl
  post := fun _ _ =>
    let (ct1, es, ss) := encaps1SerTriple hdr64 randBytes
    ptsTo sretPtr .full ([0#8] ++ ct1) ∗
    ptsTo esPtr .full es ∗
    ptsTo ssPtr .full ss ∗
    ptsTo hdrPtr dqHdr hdr64 ∗
    ptsTo randPtr dqRand randBytes

private theorem encaps1_v5_body {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64}
    {sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen : BitVec 64}
    {dqHdr dqRand : Dfrac} {hdr64 randBytes : List (BitVec 8)}
    (hab : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (habAlign : (ab 0).toNat % 16 = 0)
    (hesLen : 2080 ≤ esLen.toNat) (hssLen : 32 ≤ ssLen.toNat)
    (hsretBnd : sretPtr.toNat + 961 ≤ 2 ^ 64)
    (hhdr : hdr64.length = 64) (hrand : randBytes.length = 32)
    (hterm : Shake128MatrixTerminates (hdr64.take 32) 3) :
    (ptsToUninit (ab 0) 16896 ∗
      ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗
      ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes ∗
      encaps1RoData pl) ⊢
    arm64WpPromotedBlock (encaps1EnvCtx pl) { tlsBase := 0#64 } ab onExit
      mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
      ((encaps1V4Spec pl sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen dqHdr dqRand
        hdr64 randBytes).post
        [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr,
         .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen])
      ((encaps1V4Spec pl sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen dqHdr dqRand
        hdr64 randBytes).post
        [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr,
         .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen])
      0 [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr,
         .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen] [] := by
  let env := encaps1EnvCtx pl
  let hashed := sha3_512List (randBytes ++ hdr64.drop 32)
  let ssBytes := hashed.take 32
  let coins := hashed.drop 32
  have hHashLen : hashed.length = 64 := sha3_512List_length _
  have hSsLen : ssBytes.length = 32 := by simp [ssBytes, hHashLen]
  have hCoinsLen : coins.length = 32 := by simp [coins, hHashLen]
  let aTrans := sampleMatrixWith sampleNtt 3 (hdr64.take 32) false
  let rHatSpec := (sampleVecCbd2 3 coins 0).map polyNtt
  let e1Spec := sampleVecCbd2 3 coins 3
  let e2Spec := samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))
  let uVec : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    polyAdd (polyInvNtt (vecDotNtt 3 (aTrans.getD i #[]) rHatSpec)) (e1Spec.getD i zeroPoly)
  let outF := ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32
  let inF := ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes
  let invRo := ptsTo (env.symAddr 30) .discarded zetaAtom.bytes ∗
    ptsTo (env.symAddr 34) .discarded (leBytes128 0x01000100050405040302030207060706#128) ∗
    ptsTo (env.symAddr 35) .discarded (leBytes128 0x01000100010001000302030203020302#128)
  let post := (encaps1V4Spec pl sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen dqHdr dqRand
    hdr64 randBytes).post
    [.int .w64 sretPtr, .int .w64 hdrPtr, .int .w64 randPtr,
     .int .w64 esPtr, .int .w64 esLen, .int .w64 ssPtr, .int .w64 ssLen]
  unfold encaps1RoData
  -- Phase 1 (`b0 -> b8`): stack probe, `ssLen` check, `SHA3-512`, scratch zeroing, `rho` init
  refine Entails.trans (by dsimp only [env, outF, invRo]; sep_perm)
    (encaps1V5_phase1_ok (envCtx := env) (cfg := { tlsBase := 0#64 }) (ab := ab)
      (dqHdr := dqHdr) (dqRand := dqRand)
      (ro0Bytes := encaps1SampleRo0Bytes) (ro10Bytes := encaps1SampleRo10Bytes)
      (ro20Bytes := encaps1SampleRo20Bytes)
      (F := outF ∗ ptsTo (env.symAddr 5) .discarded keccakRcAtom.bytes ∗ Encaps1Phase3RoCtx env ∗ invRo)
      (encaps1_keccak72_ok pl)
      (fun oldBs hL => encaps1_memset_exact_ok pl (n := 1024) (by decide) oldBs hL)
      (encaps1_memcpy1536_ok pl)
      hab habAlign hssLen hhdr hrand (by decide) (by decide) (by decide)
      fun stack1 hP1 => ?_)
  -- Phase 2 (`b8 -> b143`): 3×3 `SampleNTT` matrix `A^T`
  refine Entails.trans (by dsimp only [inF]; sep_cancel)
    (encaps1V5_phase2_ok (envCtx := env) (cfg := { tlsBase := 0#64 }) (ab := ab)
      (rcBytes := keccakRcAtom.bytes)
      (F := outF ∗ inF ∗ Encaps1Phase3RoCtx env ∗ invRo)
      (fun oldBs hL => encaps1_memset_exact_ok pl (n := 1632) (by decide) oldBs hL)
      hab hhdr hterm keccakRc_bytes_len keccakRc_bytes_all hP1
      fun stack2 hP2 => ?_)
  let aT : Fin 3 → Fin 3 → Poly16 := fun i j =>
    bytesToPoly16 ((stack2.drop (0x1ad0 + 1536 * i.val + 512 * j.val)).take 512)
  have hAT2 : ∀ i j : Fin 3,
      (stack2.drop (0x1ad0 + 1536 * i.val + 512 * j.val)).take 512 = poly16VecBytes (aT i j) := by
    intro i j; symm
    exact poly16VecBytes_bytesToPoly16 (by simp only [List.length_take, List.length_drop, hP2.len]; omega)
  -- Phase 3 (`b143 -> b173`): `rHat[0..2] = NTT(CBD2(PRF(coins, 0..2)))` + CBD2 constants spill
  dsimp only [b143Args]
  refine Entails.trans (by sep_cancel)
    (encaps1V5_phase3_ok (envCtx := env) (cfg := { tlsBase := 0#64 }) (ab := ab)
      (coins := coins) (F := outF ∗ inF ∗ invRo) hab
      (fun oldBs hL => encaps1_memset_ex_ok pl (n := 960) (by decide) oldBs hL)
      (fun oldBs hL => encaps1_memset_ex_ok pl (n := 1536) (by decide) oldBs hL)
      (encaps1_keccak136_1f_ok pl) hP2.len hCoinsLen hP2.coins_eq
      fun stack3 hLen3 hRHat3 hRHatSpec _hCtZero3 hCoinsCopy3 hCbd3 hKeep3a _hKeep3b hKeep3c => ?_)
  -- Phase 4 (`b173 -> b192`): `e1[0..2]` + `e2` CBD2
  refine Entails.trans (by sep_cancel)
    (encaps1V5_phase4_ok (envCtx := env) (cfg := { tlsBase := 0#64 }) (ab := ab)
      (zetasPtr := env.symAddr 30) (coins := coins) (F := outF ∗ inF ∗ invRo) hab
      (fun oldBs hL => encaps1_memset_ex_ok pl (n := 1536) (by decide) oldBs hL)
      (encaps1_keccak136_1f_ok pl)
      hLen3 hCoinsLen hCoinsCopy3 (by rw [hCbd3, cbd2CstSlotsBytes_eq])
      fun stack4 hLen4 hE1_4 hE2_4 hE1Spec hE2Bnd hE2Rep hKeep4a _hKeep4b _hKeep4c hKeep4d hKeep4e _hKeep4f => ?_)
  let rHat := encaps1Phase3RHat coins
  have hAT4 : ∀ i j : Fin 3,
      (stack4.drop (0x1ad0 + 1536 * i.val + 512 * j.val)).take 512 = poly16VecBytes (aT i j) := by
    intro i j
    rw [subslice_eq_of_slice_eq hKeep4d (by omega) (by omega),
      subslice_eq_of_slice_eq hKeep3c (by omega) (by omega), hAT2 i j]
  have hRHat4 : ∀ j : Fin 3,
      (stack4.drop (0x30c0 + 512 * j.val)).take 512 = poly16VecBytes (rHat j) := by
    intro j; rw [subslice_eq_of_slice_eq hKeep4e (by omega) (by omega), hRHat3 j]
  -- Phase 5 (`b192 -> b231`): `e2` spill + `u = InvNTT(A^T · rHat) + e1`
  refine Entails.trans (by dsimp only [invRo]; sep_perm)
    (encaps1V5_phase5_ok (envCtx := env) (cfg := { tlsBase := 0#64 }) (ab := ab)
      (zetasPtr := env.symAddr 30) (ro1b0Ptr := env.symAddr 34) (ro1c0Ptr := env.symAddr 35)
      (aT := aT) (rHat := rHat) (e1 := encaps1Phase4E1 coins) (e2 := encaps1Phase4E2 coins)
      (F := outF ∗ inF) hab rfl rfl rfl
      (fun oldBs hL => encaps1_memset_ex_ok pl (n := 1536) (by decide) oldBs hL)
      hLen4 hAT4 hRHat4 hE1_4 hE2_4
      fun stack5 hLen5 hE2Rev5 hE2_2_5 hE2_1_5 hE2_0_5 hU5 hKeep5a _hKeep5b _hKeep5c _hKeep5d hKeep5e => ?_)
  let uPoly (i : Fin 3) := encaps1Phase5U (aT i 0) (aT i 1) (aT i 2)
    (rHat 0) (rHat 1) (rHat 2) (encaps1Phase4E1 coins i)
  have hUSpec : ∀ i : Fin 3, PolyBounded16 1664 (uPoly i) ∧ PolyRepresents (uPoly i) (uVec.getD i.val zeroPoly) := by
    intro i
    have hUVecI : uVec.getD i.val zeroPoly =
        polyAdd (polyInvNtt (vecDotNtt 3 (aTrans.getD i.val #[]) rHatSpec))
          (e1Spec.getD i.val zeroPoly) := by simp [uVec, Array.getD, i.isLt]
    rw [hUVecI]
    exact encaps1Phase5U_spec
      (polyBounded16_mono (by decide) (hP2.aT_bounded i 0))
      (polyBounded16_mono (by decide) (hP2.aT_bounded i 1))
      (polyBounded16_mono (by decide) (hP2.aT_bounded i 2))
      (polyBounded16_mono (by decide) (hRHatSpec 0).1)
      (polyBounded16_mono (by decide) (hRHatSpec 1).1)
      (polyBounded16_mono (by decide) (hRHatSpec 2).1)
      (hP2.aT_rep i 0) (hP2.aT_rep i 1) (hP2.aT_rep i 2)
      (hRHatSpec 0).2 (hRHatSpec 1).2 (hRHatSpec 2).2 (hE1Spec i).1 (hE1Spec i).2
  have hSaved5 : ∀ b n, b + n ≤ 0x500 → (stack5.drop b).take n = (stack2.drop b).take n := by
    intro b n hbn
    rw [subslice_eq_of_take_eq hKeep5a hbn, subslice_eq_of_take_eq hKeep4a (by omega),
      subslice_eq_of_take_eq hKeep3a (by omega)]
  have hSs5 : (stack5.drop 6800).take 32 = ssBytes := by
    rw [subslice_eq_of_drop_eq hKeep5e (by omega),
      subslice_eq_of_slice_eq hKeep4d (by omega) (by omega),
      subslice_eq_of_slice_eq hKeep3c (by omega) (by omega), hP2.ss_eq]
  have hRHat5 : ∀ j : Fin 3, (stack5.drop (12480 + 512 * j.val)).take 512 = poly16VecBytes (rHat j) := by
    intro j; rw [subslice_eq_of_drop_eq hKeep5e (by omega), hRHat4 j]
  -- Phase 6 (`b231 -> ret`): `ct1` compress + `EncapsState::to_bytes` + `ss` writeback + alloca reclaim
  refine Entails.trans (by dsimp only [outF, inF]; sep_cancel)
    (encaps1V5_phase6_ok env { tlsBase := 0#64 } ab onExit post post
      stack5 ssBytes randBytes ssPtr sretPtr randPtr esPtr esLen dqRand 1664 1664 2
      (uPoly 0) (uPoly 1) (uPoly 2) (rHat 0) (rHat 1) (rHat 2)
      (encaps1Phase4E2 coins) uVec rHatSpec e2Spec (ptsTo hdrPtr dqHdr hdr64)
      (encaps1_memcpyFull_ok pl) (encaps1_memcpyUninit960_ok pl) (encaps1_toBytes_ok pl)
      hab hsretBnd hesLen hLen5 hSsLen hrand (by decide) (by decide) (by decide)
      (hUSpec 0).1 (hUSpec 1).1 (hUSpec 2).1 (hUSpec 0).2 (hUSpec 1).2 (hUSpec 2).2
      (hRHatSpec 0).1 (hRHatSpec 1).1 (hRHatSpec 2).1 (hRHatSpec 0).2 (hRHatSpec 1).2 (hRHatSpec 2).2
      hE2Bnd hE2Rep
      (by rw [hSaved5 0 8 (by decide), hP2.ssPtr_eq])
      (by rw [hSaved5 8 8 (by decide), hP2.sretPtr_eq])
      (by rw [hSaved5 16 8 (by decide), hP2.randPtr_eq])
      (by rw [hSaved5 24 8 (by decide), hP2.esPtr_eq])
      (by rw [hSaved5 32 8 (by decide), hP2.esLen_eq])
      hE2Rev5 hE2_2_5 hE2_1_5 hE2_0_5 (hU5 0) (hU5 1) (hU5 2)
      hSs5 (hRHat5 0) (hRHat5 1) (hRHat5 2) ?_)
  dsimp only [post, encaps1V4Spec, encaps1SerTriple, ssBytes, coins, hashed, aTrans, rHatSpec,
    e1Spec, e2Spec, uVec]
  sep_perm

/-- End-to-end `AbiCallOk` for `encapsulate1_serialized` (`18,192` B stack). -/
theorem encapsulate1_serialized_ok (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (hpl : Encaps1Placement pl)
    (sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen : BitVec 64)
    (dqHdr dqRand : Dfrac) (hdr64 randBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr encapsulate1SerializedAtom.id) (Encaps1LoadedCtx pl)
      (encapsulate1SerializedSpec sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen
        dqHdr dqRand hdr64 randBytes) := by
  let v4Spec := encaps1V4Spec pl sretPtr hdrPtr randPtr esPtr esLen ssPtr ssLen
    dqHdr dqRand hdr64 randBytes
  have hOk : AbiCallOk onExit (pl.atomAddr encapsulate1SerializedAtom.id) (Encaps1LoadedCtx pl)
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec mlkemV5Encaps1_cc 18192 v4Spec) .sysv := by
    refine abiCallOk_of_funcIR_promoted_noTpidrWith encaps1V5_keptPlan_valid
      (encaps1_lowerSound hpl) v4Spec fun args ab hAbLayout hAbB => ?_
    dsimp only [v4Spec, encaps1V4Spec]
    rw [planKeptRes_encaps1Plan ab]
    have hab : (ab 0).toNat + 16896 ≤ 2 ^ 64 := hAbB 0 { size := 16896, align := 16 } rfl
    have habAlign : (ab 0).toNat % 16 = 0 := frameChunksAbLayout_encaps1_align hAbLayout
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left
      fun ⟨hArgs, hesLen, hssLen, hsretBnd, hhdr, hrand, hterm⟩ => ?_
    subst hArgs
    refine Entails.trans (by sep_perm)
      (encaps1_v5_body hab habAlign hesLen hssLen hsretBnd hhdr hrand hterm)
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  dsimp only [encapsulate1SerializedSpec] at hcap ⊢
  refine Reaches.conseq ?_
    (fun pc' => sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
        dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, encaps1V4Spec]
        exact Entails.rfl)))))
    (hOk rb cap hsp hcap)
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, encaps1V4Spec,
    readCallConvArgs, mlkemV5Encaps1_cc]
  refine Entails.trans
    (by sep_perm : _ ⊢
      ⌜rb.x0 = sretPtr ∧ rb.x1 = hdrPtr ∧ rb.x2 = randPtr ∧
        rb.x3 = esPtr ∧ rb.x4 = esLen ∧ rb.x5 = ssPtr ∧ rb.x6 = ssLen ∧
        2080 ≤ esLen.toNat ∧ 32 ≤ ssLen.toNat ∧ sretPtr.toNat + 961 ≤ 2 ^ 64 ∧
        hdr64.length = 64 ∧ randBytes.length = 32 ∧
        Shake128MatrixTerminates (hdr64.take 32) 3⌝ ∗
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗
        ptsTo hdrPtr dqHdr hdr64 ∗ ptsTo randPtr dqRand randBytes)) ?_
  refine pure_sepConj_elim_left
    fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hesLen, hssLen, hsretBnd, hhdr, hrand, hterm⟩ => ?_
  have hctxRo : Encaps1LoadedCtx pl ⊢ Encaps1LoadedCtx pl ∗ encaps1RoData pl :=
    dup_ctx_roData (encaps1LoadedCtx_roData pl)
  refine Entails.trans (sepConj_mono_left _ hctxRo) ?_
  have hPure :
      List.map (ProofLib.Arm64.V4.Arm64Loc.readMachineRegs rb)
          [.x0, .x1, .x2, .x3, .x4, .x5, .x6] =
        [Val.int .w64 sretPtr, Val.int .w64 hdrPtr, Val.int .w64 randPtr,
         Val.int .w64 esPtr, Val.int .w64 esLen, Val.int .w64 ssPtr, Val.int .w64 ssLen] ∧
      2080 ≤ esLen.toNat ∧ 32 ≤ ssLen.toNat ∧ sretPtr.toNat + 961 ≤ 2 ^ 64 ∧
      hdr64.length = 64 ∧ randBytes.length = 32 ∧
      Shake128MatrixTerminates (hdr64.take 32) 3 :=
    ⟨by
      change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2,
              Val.int .w64 rb.x3, Val.int .w64 rb.x4, Val.int .w64 rb.x5, Val.int .w64 rb.x6] = _
      rw [hx0, hx1, hx2, hx3, hx4, hx5, hx6],
     hesLen, hssLen, hsretBnd, hhdr, hrand, hterm⟩
  refine Entails.trans (pure_sepConj_intro_left hPure Entails.rfl) ?_
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1TopSer
