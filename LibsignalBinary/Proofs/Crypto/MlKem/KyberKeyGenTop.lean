/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.CryptoAtoms
import GeneratedLean.VDec.MlKemV5KyberKgDecomp
import GeneratedLean.VDec.MlKemV5KyberKeyGenWrapDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKgV5Sample
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKgV5NoiseS
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKgV5NoiseE
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKgV5DotSer
meta import ProofLib.Arm64

/-!
# Top-Level Round-3 Kyber-1024 Key Generation Assembly (`KyberKeyGenTop`)

Composes the four ProofLib V5 phases (`KyberKgV5Sample`, `KyberKgV5NoiseS`, `KyberKgV5NoiseE`,
`KyberKgV5DotSer`) of `kyberKeyGenNeonAtom` via `mlkemV5KyberKg_lowerSoundWith_liveVeneers` with
the 3-instruction V5 tail-call wrapper `kyberKeyGenAtom` (`MlKemV5KyberKeyGenWrapDecomp`),
exporting `kyber1024_keygen_atom_ok`, `kyber1024_keygen_sym_ok`, and caller-aligned
`kyber1024_keygen_call_ok` (`26736 ≤ stackNeed`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTop

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow
  emp ptsTo ptsToUninit ptsTo_append ptsTo_va_bound ptsToUninit_va_bound ptsTo_uninit_of_full
  pure_sepConj_elim_left pure_sepConj_intro_left regsOwn
  sepConj_elim_left sepConj_elim_right sepConj_mono_left sepConj_mono_right sepExists_mono
  bupd_intro bupd_frame_l bupd_frame_r bupd_sepConj bupd_mono
)
open AtomSep.ABI.V2 (AtomVeneersLoaded CallSig FnSpecAt atomVeneersLoaded_of_relocs)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement ObjDataAtom RODataAtomLoaded roDataAtomLoaded_noRelocs)
open VerifiedLibraries.MuslRust (
  memsetAtom memcpyAtom memsetUninitSpec memcpyUninitSpec memset_uninit_sym_ok memcpy_uninit_sym_ok
)
open CryptoGames.SHA3 (sha3_256List sha3_512List shake256List)
open CryptoGames.MLKEM (
  Poly16 Kyber1024KeyGenTerminates kyber1024KeyPair
)
open LibsignalBinary.Generated.Crypto (
  cst16_off2910Atom cst16_off2920Atom cst16_off2930Atom cst16_off2940Atom
  cst16_off2950Atom cst16_off2960Atom cst16_off2970Atom cst16_off2980Atom
  cst16_off2990Atom cst16_off29a0Atom cst16_off29b0Atom cst16_off29c0Atom
  cst16_off29d0Atom cst16_off29e0Atom cst16_off29f0Atom cst16_off2a00Atom
  cst16_off2a10Atom cst16_off2a20Atom cst16_off2a30Atom cst16_off2a40Atom
  cst16_off2a50Atom cst16_off2a60Atom cst16_off2a70Atom cst16_off2a80Atom
  cst16_off2a90Atom cst16_off2aa0Atom cst16_off2ab0Atom cst16_off2ac0Atom
  cst16_off2ad0Atom
)
open GeneratedLean.VDec.MlKemV5KyberKgDecomp (
  mlkemV5KyberKg_cc mlkemV5KyberKg_ccEntries mlkemV5KyberKg_ccTable
  mlkemV5KyberKg_hints mlkemV5KyberKg_l1 mlkemV5KyberKg_lowerSoundWith_liveVeneers
)
open GeneratedLean.VDec.MlKemV5KyberKeyGenWrapDecomp (
  mlkemV5KyberKeyGenWrap_cc mlkemV5KyberKeyGenWrap_ccTable mlkemV5KyberKeyGenWrap_hints
  mlkemV5KyberKeyGenWrap_l2 mlkemV5KyberKeyGenWrap_lowerSoundWith
)
open ProofLib.V4 (SymId AllocaId CallConv Val V4CallSpec V4Fn)
open ProofLib.V4.Tactics (val_encodeLE_w64)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx arm64V4Arch AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs
  readCallConvArgs readCallConvRets callConvToCallSig?
  Arm64AbiLowerSoundTermNoTpidrWith FrameChunksAbLayout frameChunksAb frameChunkAllocaOffAux
  abiCallOk_of_abiLowerSoundTermNoTpidrWith
)
open ProofLib.Core.V5 (
  Mem2RegPlan checkMem2Reg initRegs planKeptRes boundedAllocas wpFnTerm_of_wpPromotedBlock
  instBufRawLeEmpty
)
open ProofLib.Arm64.V5 (
  arm64WpPromotedBlock AllocaBounds allocaRes_extract_bounds boundedAllocas_eq_allocaRes
  abiCallOk_bupd_pre abiCallOk_seam_fnSpecAt abiCallOk_of_midFn_ext_sret_first Arm64ExtCallee
)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (keep_pure)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_256List_length sha3_512List_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.Crypto.Spec (kyberKeyGenSym)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccak2_72_06Atom keccak2_136_1fAtom keccak2_136_06Atom keccakRcAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes keccak2_72_06SingleSpec keccak2_136_1fSpec keccak2_136_06SingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom dup_ctx_roData)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (poly32Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (keptAllocaPlan)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenAtom kyberKeyGenNeonAtom kyberKeyGenCallOffs
  KyberKeyGenPlacement KyberKeyGenLoadedCtx KyberKeyGenSampleRoCtx
  KyberKeyGenCbdRoCtxA KyberKeyGenCbdRoCtxB
  kyberKeyGenSpec kyberKeyGenCallSpec kyberKeyGenInnerSpec
  ctx_kyberKeyGen ctx_kyberKeyGenNeon ctx_memset ctx_memcpy ctx_keccak ctx_keccakRc
  ctx_sampleRo ctx_cbdRoA ctx_cbdRoB ctx_zeta
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKgV5Sample (
  KyberKgSampleMemsetOk KyberKgSampleMemcpyOk KyberKgSampleKeccak72Ok
  b153Args KyberKgSampleRoCtx kyberKgV5_sample_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKgV5NoiseS (
  kyberKgNoiseSCbdRoSep kyberKgNoiseSWritten kyberKgSHat16 kyberKgV5_noiseS_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKgV5NoiseE (
  KyberKgMemset2048Ok kyberKgNoiseEWritten kyberKgEHat16 kyberKgV5_noiseE_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKgV5DotSer (
  KyberKgMemset1536Ok KyberKgMemcpyOk KyberKgMemcpyUninitOk KyberKgKeccak256Ok
  kyberKgPlan kyberKgPlan_valid kyberKgV5_dotSer_ok
)

/-! ## 1. V5 Promotion, Callee Seam, & Slice Preservation Helpers -/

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
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜AllocaBounds fn.allocas ab⌝ ∗ (spec.pre args ∗ ProofLib.Arm64.V4.allocaRes fn.allocas ab)) ?_
    refine pure_sepConj_elim_left fun hB => ?_
    rw [← boundedAllocas_eq_allocaRes fn.allocas ab]
    exact wpFnTerm_of_wpPromotedBlock arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun o _ => onExit o)
      fn plan hValid (spec.pre args) (spec.post args) (spec.post args) args (hProof args ab hAb hB)

private theorem fnSpecAt_of_abiCallOk_v4_cc_bupd
    {onExit : ProcessOutcome → Prop} {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb, v4Spec.pre (readCallConvArgs cc rb) ⊢ |==> abiSpec.pre rb)
    (hPost : ∀ rb rb', abiSpec.post rb rb' ⊢
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : AbiCallOk onExit addr ctx abiSpec) :
    ctx ⊢ FnSpecAt onExit addr (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig v4Spec) :=
  abiCallOk_seam_fnSpecAt (abiSpec := { abiSpec with pre := fun rb => |==> abiSpec.pre rb })
    hSig hStack hPre hPost (abiCallOk_bupd_pre hOk)

private theorem planKeptRes_kyberKgPlan (ab : AllocaId → BitVec 64) :
    planKeptRes arm64V4Arch.logic mlkemV5KyberKg_l1.allocas kyberKgPlan ab =
      ptsToUninit (ab 0) 25440 := by
  have hPart : ProofLib.Core.V5.allSlotPartitions mlkemV5KyberKg_l1.allocas kyberKgPlan =
      [(0, [.kept 0 0 25440])] := rfl
  rw [planKeptRes, hPart]
  simp [ProofLib.Core.V5.slotKeptRes, AtomSep.sepConj_emp]

private theorem frameChunksAbLayout_kyberKg_align {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout mlkemV5KyberKg_hints.frameSize mlkemV5KyberKg_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases h with ⟨sp0, hsp0, rfl⟩
  have hoff : frameChunkAllocaOffAux (-(mlkemV5KyberKg_hints.frameSize : Int)) 0
      mlkemV5KyberKg_hints.chunks = some (-25600) := rfl
  have hab0 : frameChunksAb sp0 mlkemV5KyberKg_hints.frameSize mlkemV5KyberKg_hints.chunks 0 =
      sp0 + ProofLib.V4.L1.intToBv64 (-25600) := by
    simp only [frameChunksAb, hoff, Option.getD_some]
  rw [hab0]
  have hc : (ProofLib.V4.L1.intToBv64 (-25600)).toNat = 2 ^ 64 - 25600 := by decide
  rw [BitVec.toNat_add, hc]
  omega

private theorem slice_eq_of_getElem {a b : List (BitVec 8)} {off len : Nat}
    (ha : a.length = 25440) (hb : b.length = 25440) (hle : off + len ≤ 25440)
    (h : ∀ k (_ : k < len), b[off + k]'(by omega) = a[off + k]'(by omega)) :
    (b.drop off).take len = (a.drop off).take len := by
  apply List.ext_getElem
  · simp [ha, hb]
  · intro k hk1 hk2
    simp only [List.getElem_take, List.getElem_drop]
    exact h k (by simp [hb] at hk1; omega)

private theorem slice_eq_of_getElem? {a b : List (BitVec 8)} {off len : Nat}
    (ha : a.length = 25440) (hb : b.length = 25440) (hle : off + len ≤ 25440)
    (h : ∀ k, k < len → b[off + k]? = a[off + k]?) :
    (b.drop off).take len = (a.drop off).take len := by
  refine slice_eq_of_getElem ha hb hle fun k hk => ?_
  have hq := h k hk
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hq
  exact Option.some.inj hq

private theorem ctx_sep_pair {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B := by
  conv => lhs; rw [AtomSep.pers_dup ctx]
  exact AtomSep.sepConj_mono hA hB

private theorem ptsTo_pair_uninit {p0 p1 : BitVec 64} {n : Nat} {b0 b1 : List (BitVec 8)}
    (h0 : b0.length = n) (h1 : b1.length = n) :
    (ptsTo p0 .full b0 ∗ ptsTo p1 .full b1) ⊢ |==> (ptsToUninit p0 n ∗ ptsToUninit p1 n) := by
  have hp0 : ptsTo p0 .full b0 ⊢ |==> ptsToUninit p0 n := by rw [← h0]; exact ptsTo_uninit_of_full p0 b0
  have hp1 : ptsTo p1 .full b1 ⊢ |==> ptsToUninit p1 n := by rw [← h1]; exact ptsTo_uninit_of_full p1 b1
  exact Entails.trans (AtomSep.sepConj_mono hp0 hp1) (bupd_sepConj _ _)

/-! ## 2. External Callee `V4CallSpec`s & `kyberKgEnvCtx` -/

private def memsetBupdUninitV4Spec : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64; let n := (args.getD 2 (.int .w64 0#64)).as64
    ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ |==> ptsToUninit dst n.toNat
  post := fun args rets =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let c := (args.getD 1 (.int .w64 0#64)).as64; let n := (args.getD 2 (.int .w64 0#64)).as64
    ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜rets = [.int .w64 dst]⌝

private def memcpyBupdUninitV4Spec (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let src := (args.getD 1 (.int .w64 0#64)).as64; let n := (args.getD 2 (.int .w64 0#64)).as64
    ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
    (|==> ptsToUninit dst n.toNat) ∗ ptsTo src .full srcBs
  post := fun args rets =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64; let src := (args.getD 1 (.int .w64 0#64)).as64
    ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ ⌜rets = [.int .w64 dst]⌝

private def keccak72SingleBupdV4Spec (dq : Dfrac) (p : BitVec 64)
    (msg : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    let desc := (args.getD 0 (.int .w64 0#64)).as64
    let out0 := (args.getD 1 (.int .w64 0#64)).as64; let out1 := (args.getD 2 (.int .w64 0#64)).as64
    ⌜msg.length = 32 ∧ p.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo desc .full (keccakSlicePairBytes p 32 p 32) ∗ ptsTo p dq msg ∗
    (|==> ptsToUninit out0 64) ∗ ptsToUninit out1 64
  post := fun args rets =>
    let desc := (args.getD 0 (.int .w64 0#64)).as64
    let out0 := (args.getD 1 (.int .w64 0#64)).as64; let out1 := (args.getD 2 (.int .w64 0#64)).as64
    ptsTo desc .full (keccakSlicePairBytes p 32 p 32) ∗ ptsTo p dq msg ∗
    ptsTo out0 .full (sha3_512List msg) ∗ ptsTo out1 .full (sha3_512List msg) ∗ ⌜rets.length = 1⌝

private def keccak136_1fFullV4Spec (dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 oldOut0 oldOut1 : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 2
  pre := fun args =>
    let desc := (args.getD 0 (.int .w64 0#64)).as64
    let out0 := (args.getD 1 (.int .w64 0#64)).as64; let len0 := (args.getD 2 (.int .w64 0#64)).as64
    let out1 := (args.getD 3 (.int .w64 0#64)).as64; let len1 := (args.getD 4 (.int .w64 0#64)).as64
    ⌜len0 = 128#64 ∧ len1 = 128#64 ∧ msg0.length = 33 ∧ msg1.length = 33 ∧
      oldOut0.length = 128 ∧ oldOut1.length = 128 ∧
      p0.toNat + 33 ≤ 2 ^ 64 ∧ p1.toNat + 33 ≤ 2 ^ 64⌝ ∗
    ptsTo desc .full (keccakSlicePairBytes p0 33 p1 33) ∗
    ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗ ptsTo out0 .full oldOut0 ∗ ptsTo out1 .full oldOut1
  post := fun args rets =>
    let desc := (args.getD 0 (.int .w64 0#64)).as64
    let out0 := (args.getD 1 (.int .w64 0#64)).as64; let out1 := (args.getD 3 (.int .w64 0#64)).as64
    ptsTo desc .full (keccakSlicePairBytes p0 33 p1 33) ∗
    ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
    ptsTo out0 .full (shake256List 128 msg0) ∗ ptsTo out1 .full (shake256List 128 msg1) ∗
    ⌜∃ rv, rets = [rv]⌝

private def keccak136_06SingleFullV4Spec (pkPtr : BitVec 64)
    (pk out0Init out1Init : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    let slicePtr := (args.getD 0 (.int .w64 0#64)).as64
    let out0Ptr := (args.getD 1 (.int .w64 0#64)).as64; let out1Ptr := (args.getD 2 (.int .w64 0#64)).as64
    ⌜pk.length = 1568 ∧ out0Init.length = 32 ∧ out1Init.length = 32 ∧ pkPtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
    ptsTo slicePtr .full (keccakSlicePairBytes pkPtr 1568 pkPtr 1568) ∗
    ptsTo pkPtr .full pk ∗ ptsTo out0Ptr .full out0Init ∗ ptsTo out1Ptr .full out1Init
  post := fun args rets =>
    let slicePtr := (args.getD 0 (.int .w64 0#64)).as64
    let out0Ptr := (args.getD 1 (.int .w64 0#64)).as64; let out1Ptr := (args.getD 2 (.int .w64 0#64)).as64
    ∃ₛ out1Out : List (BitVec 8),
      ⌜out1Out.length = 32 ∧ rets.length = 1⌝ ∗
      ptsTo slicePtr .full (keccakSlicePairBytes pkPtr 1568 pkPtr 1568) ∗
      ptsTo pkPtr .full pk ∗ ptsTo out0Ptr .full (sha3_256List pk) ∗ ptsTo out1Ptr .full out1Out

private def kyberKgDataAtomId : SymId → Option AtomSep.ObjLink.AtomId
  | 3  => some cst16_off2910Atom.id | 5  => some cst16_off2920Atom.id | 6  => some cst16_off2930Atom.id
  | 7  => some cst16_off2950Atom.id | 8  => some cst16_off2940Atom.id | 10 => some cst16_off29a0Atom.id
  | 11 => some cst16_off29e0Atom.id | 12 => some cst16_off29f0Atom.id | 13 => some cst16_off2a00Atom.id
  | 14 => some cst16_off2a10Atom.id | 15 => some cst16_off2a20Atom.id | 16 => some cst16_off2a30Atom.id
  | 17 => some cst16_off2a40Atom.id | 18 => some cst16_off2a50Atom.id | 19 => some cst16_off2a60Atom.id
  | 20 => some cst16_off2a70Atom.id | 21 => some cst16_off2a80Atom.id | 22 => some cst16_off2a90Atom.id
  | 23 => some cst16_off2aa0Atom.id | 24 => some cst16_off2ab0Atom.id | 25 => some cst16_off2960Atom.id
  | 26 => some cst16_off2ac0Atom.id | 27 => some cst16_off2970Atom.id | 28 => some cst16_off2980Atom.id
  | 29 => some cst16_off2990Atom.id | 30 => some cst16_off29b0Atom.id | 31 => some cst16_off29c0Atom.id
  | 32 => some cst16_off29d0Atom.id | 33 => some cst16_off2ad0Atom.id | _  => none

private def kyberKgSymSpec : SymId → Option (AtomSep.ObjLink.AtomId × Int)
  | 4  => some (keccakRcAtom.id, 0)
  | 34 => some (zetaAtom.id, 0)
  | 35 => some (zetaAtom.id, 134)
  | _  => none

private def kyberKgSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match kyberKgSymSpec s with
  | some (id, add) => if add == 0 then pl.atomAddr id else pl.atomAddr id + BitVec.ofInt 64 add
  | none =>
    match kyberKgDataAtomId s with
    | some id => pl.atomAddr id
    | none =>
      match s with
      | 0  => pl.symAddr "memset"
      | 1  => pl.symAddr "memcpy"
      | 2  => pl.atomAddr keccak2_72_06Atom.id
      | 9  => pl.atomAddr keccak2_136_1fAtom.id
      | 36 => pl.atomAddr keccak2_136_06Atom.id
      | _  => 0#64

private def kyberKgEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := kyberKgSymAddr pl
  calls := fun sym ccId spec =>
    (sym = 0 ∧ ccId = 1 ∧ spec = memsetBupdUninitV4Spec) ∨
    (sym = 1 ∧ ccId = 1 ∧ ∃ srcBs, spec = memcpyBupdUninitV4Spec srcBs) ∨
    (sym = 2 ∧ ccId = 1 ∧
      ∃ dq p msg, msg.length = 32 ∧ p.toNat + 32 ≤ 2 ^ 64 ∧
        spec = keccak72SingleBupdV4Spec dq p msg) ∨
    (sym = 9 ∧ ccId = 2 ∧
      ∃ dq0 dq1 p0 p1 msg0 msg1 oldOut0 oldOut1,
        msg0.length = 33 ∧ msg1.length = 33 ∧
        oldOut0.length = 128 ∧ oldOut1.length = 128 ∧
        p0.toNat + 33 ≤ 2 ^ 64 ∧ p1.toNat + 33 ≤ 2 ^ 64 ∧
        spec = keccak136_1fFullV4Spec dq0 dq1 p0 p1 msg0 msg1 oldOut0 oldOut1) ∨
    (sym = 36 ∧ ccId = 1 ∧
      ∃ pkPtr pk out0Init out1Init,
        pk.length = 1568 ∧ out0Init.length = 32 ∧ out1Init.length = 32 ∧
        spec = keccak136_06SingleFullV4Spec pkPtr pk out0Init out1Init)
  callsInd := fun _ _ _ => False
  callConvs := mlkemV5KyberKg_ccTable

private theorem kyberKg_sampleMemset_ok (pl : LinkPlacement) :
    KyberKgSampleMemsetOk (kyberKgEnvCtx pl) := by
  intro n hn
  have hToNat : (BitVec.ofNat 64 n).toNat = n := by
    simpa using Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)
  refine ⟨memsetBupdUninitV4Spec, Or.inl ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro dst hDst
    dsimp only [memsetBupdUninitV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    rw [hToNat]
    exact pure_sepConj_intro_left hDst Entails.rfl
  · intro dst rets
    dsimp only [memsetBupdUninitV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    rw [hToNat]
    rw [AtomSep.sepConj_comm]
    refine pure_sepConj_elim_left fun hRets => ?_
    rw [AtomSep.sepConj_comm]
    exact pure_sepConj_intro_left (by simp [hRets]) Entails.rfl

private theorem kyberKg_memset2048_ok (pl : LinkPlacement) :
    KyberKgMemset2048Ok (kyberKgEnvCtx pl) := by
  intro dstBs hLen
  refine ⟨memsetBupdUninitV4Spec, Or.inl ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro dst hDst
    dsimp only [memsetBupdUninitV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    rw [show (2048#64 : BitVec 64).toNat = 2048 from rfl]
    refine pure_sepConj_intro_left hDst ?_
    rw [← hLen]; exact ptsTo_uninit_of_full dst dstBs
  · intro dst rets
    dsimp only [memsetBupdUninitV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    rw [AtomSep.sepConj_comm]
    refine pure_sepConj_elim_left fun hRets => ?_
    rw [AtomSep.sepConj_comm]
    exact pure_sepConj_intro_left ⟨.int .w64 dst, hRets⟩ Entails.rfl

private theorem kyberKg_memset1536_ok (pl : LinkPlacement) :
    KyberKgMemset1536Ok (kyberKgEnvCtx pl) := by
  intro dstBs hLen
  refine ⟨memsetBupdUninitV4Spec, Or.inl ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro dst hDst
    dsimp only [memsetBupdUninitV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    rw [show (1536#64 : BitVec 64).toNat = 1536 from rfl]
    refine pure_sepConj_intro_left hDst ?_
    rw [← hLen]; exact ptsTo_uninit_of_full dst dstBs
  · intro dst rets
    dsimp only [memsetBupdUninitV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    rw [AtomSep.sepConj_comm]
    refine pure_sepConj_elim_left fun hRets => ?_
    rw [AtomSep.sepConj_comm]
    exact pure_sepConj_intro_left (by simp [hRets]) Entails.rfl

private theorem kyberKg_sampleMemcpy_ok (pl : LinkPlacement) :
    KyberKgSampleMemcpyOk (kyberKgEnvCtx pl) := by
  intro n srcBs hn hSrc
  have hToNat : (BitVec.ofNat 64 n).toNat = n := by
    simpa using Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)
  refine ⟨memcpyBupdUninitV4Spec srcBs, Or.inr (Or.inl ⟨rfl, rfl, srcBs, rfl⟩), ?_, ?_⟩
  · intro dst src hDst hSrcB
    dsimp only [memcpyBupdUninitV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    rw [hToNat]
    exact pure_sepConj_intro_left ⟨hSrc, hDst, hSrcB⟩ Entails.rfl
  · intro dst src rets
    dsimp only [memcpyBupdUninitV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜rets = [.int .w64 dst]⌝ ∗ (ptsTo dst .full srcBs ∗ ptsTo src .full srcBs)) ?_
    refine pure_sepConj_elim_left fun hRets => ?_
    exact Entails.trans (pure_sepConj_intro_left (by simp [hRets] : rets.length = 1) Entails.rfl)
      (by sep_perm)

private theorem kyberKg_memcpy_ok (pl : LinkPlacement) :
    KyberKgMemcpyOk (kyberKgEnvCtx pl) := by
  intro n dstBs srcBs hn hDstL hSrcL
  have hToNat : (BitVec.ofNat 64 n).toNat = n := by
    simpa using Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)
  refine ⟨memcpyBupdUninitV4Spec srcBs, Or.inr (Or.inl ⟨rfl, rfl, srcBs, rfl⟩), ?_, ?_⟩
  · intro dst src hDstB hSrcB
    dsimp only [memcpyBupdUninitV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    rw [hToNat]
    refine pure_sepConj_intro_left ⟨hSrcL, hDstB, hSrcB⟩ ?_
    refine sepConj_mono_left _ ?_
    rw [← hDstL]; exact ptsTo_uninit_of_full dst dstBs
  · intro dst src rets
    exact Entails.rfl

private theorem kyberKg_memcpyUninit_ok (pl : LinkPlacement) :
    KyberKgMemcpyUninitOk (kyberKgEnvCtx pl) := by
  intro n srcBs hn hSrcL
  have hToNat : (BitVec.ofNat 64 n).toNat = n := by
    simpa using Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)
  refine ⟨memcpyBupdUninitV4Spec srcBs, Or.inr (Or.inl ⟨rfl, rfl, srcBs, rfl⟩), ?_, ?_⟩
  · intro dst src hDstB hSrcB
    dsimp only [memcpyBupdUninitV4Spec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    rw [hToNat]
    exact pure_sepConj_intro_left ⟨hSrcL, hDstB, hSrcB⟩
      (sepConj_mono_left _ (bupd_intro _))
  · intro dst src rets
    exact Entails.rfl

private theorem kyberKg_keccak72_ok (pl : LinkPlacement) :
    KyberKgSampleKeccak72Ok (kyberKgEnvCtx pl) :=
  fun dq p msg hMsg hP =>
    ⟨keccak72SingleBupdV4Spec dq p msg,
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dq, p, msg, hMsg, hP, rfl⟩)),
      fun _ _ _ => pure_sepConj_intro_left ⟨hMsg, hP⟩ Entails.rfl,
      fun _ _ _ _ => Entails.rfl⟩

private theorem kyberKg_keccak136_1f_ok (pl : LinkPlacement) :
    KyberKgV5NoiseS.KyberKgKeccak136_1fOk (kyberKgEnvCtx pl) :=
  fun dq0 dq1 p0 p1 msg0 msg1 oldOut0 oldOut1 hM0 hM1 hO0 hO1 hP0 hP1 =>
    ⟨keccak136_1fFullV4Spec dq0 dq1 p0 p1 msg0 msg1 oldOut0 oldOut1,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dq0, dq1, p0, p1, msg0, msg1, oldOut0, oldOut1,
        hM0, hM1, hO0, hO1, hP0, hP1, rfl⟩))),
      fun _ _ _ _ _ _ => pure_sepConj_intro_left ⟨rfl, rfl, hM0, hM1, hO0, hO1, hP0, hP1⟩ Entails.rfl,
      fun _ _ _ _ => Entails.rfl⟩

private theorem kyberKg_keccak256_ok (pl : LinkPlacement) :
    KyberKgKeccak256Ok (kyberKgEnvCtx pl) := by
  intro pkPtr pk out0Init out1Init hPk hO0 hO1
  refine ⟨keccak136_06SingleFullV4Spec pkPtr pk out0Init out1Init,
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, pkPtr, pk, out0Init, out1Init, hPk, hO0, hO1, rfl⟩))),
    ?_, ?_⟩
  · intro slicePtr out0Ptr out1Ptr sliceBytes _ hPkB _ _
    dsimp only [sliceBytes, keccak136_06SingleFullV4Spec, keccakSlicePairBytes, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
    rw [val_encodeLE_w64, val_encodeLE_w64]
    exact pure_sepConj_intro_left ⟨hPk, hO0, hO1, hPkB⟩ Entails.rfl
  · intro slicePtr out0Ptr out1Ptr rets sliceBytes
    dsimp only [sliceBytes, keccak136_06SingleFullV4Spec, keccakSlicePairBytes, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
    rw [val_encodeLE_w64, val_encodeLE_w64]
    exact Entails.rfl

/-! ## 3. Persistent `.rodata`, Live Veneers, & Lowering Soundness -/

private def kyberKgRoData (pl : LinkPlacement) : SepProp :=
  KyberKgSampleRoCtx (kyberKgEnvCtx pl) ∗
  kyberKgNoiseSCbdRoSep (kyberKgEnvCtx pl) ∗
  ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaAtom.bytes

private theorem ro_from_sub {pl : LinkPlacement} {sub : SepProp} (atom : ObjDataAtom)
    (hSub : KyberKeyGenLoadedCtx pl ⊢ sub) (hAtom : sub ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by rfl) :
    KyberKeyGenLoadedCtx pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
  Entails.trans (Entails.trans hSub hAtom) (roDataAtomLoaded_noRelocs hnorel hlen)

private theorem kyberKeyGenLoadedCtx_sampleRo (pl : LinkPlacement) :
    KyberKeyGenLoadedCtx pl ⊢ KyberKgSampleRoCtx (kyberKgEnvCtx pl) := by
  unfold KyberKgSampleRoCtx
  have hS := ctx_sampleRo pl
  repeat' refine ctx_sep_pair ?_ ?_
  all_goals solve
    | exact Entails.trans (ctx_keccakRc pl) (roDataAtomLoaded_noRelocs rfl (by decide +kernel))
    | refine ro_from_sub _ hS ?_ rfl rfl; unfold KyberKeyGenSampleRoCtx; sep_cancel

private theorem kyberKeyGenLoadedCtx_cbdRo (pl : LinkPlacement) :
    KyberKeyGenLoadedCtx pl ⊢ kyberKgNoiseSCbdRoSep (kyberKgEnvCtx pl) := by
  unfold kyberKgNoiseSCbdRoSep
  have hA := ctx_cbdRoA pl; have hB := ctx_cbdRoB pl
  repeat' refine ctx_sep_pair ?_ ?_
  all_goals solve
    | refine ro_from_sub _ hA ?_ rfl rfl; unfold KyberKeyGenCbdRoCtxA; sep_cancel
    | refine ro_from_sub _ hB ?_ rfl rfl; unfold KyberKeyGenCbdRoCtxB; sep_cancel

private theorem kyberKeyGenLoadedCtx_roData (pl : LinkPlacement) :
    KyberKeyGenLoadedCtx pl ⊢ kyberKgRoData pl := by
  unfold kyberKgRoData
  refine ctx_sep_pair (kyberKeyGenLoadedCtx_sampleRo pl)
    (ctx_sep_pair (kyberKeyGenLoadedCtx_cbdRo pl) ?_)
  exact Entails.trans (ctx_zeta pl) (roDataAtomLoaded_noRelocs rfl (by decide +kernel))

private theorem liveVeneers_kyberKg {pl : LinkPlacement} (hpl : KyberKeyGenPlacement pl) :
    (emp : SepProp) ⊢
      AtomLiveVeneersLoaded kyberKeyGenNeonAtom mlkemV5KyberKg_hints pl := by
  have hAllowed :
      kyberKeyGenNeonAtom.relocs.all
        (fun r =>
          if r.kind == .call26 || r.kind == .jump26 then
            if mlkemV5KyberKg_hints.blocks.any
                (fun b => !b.dead && decide (b.off ≤ r.offset) &&
                  decide (r.offset < b.off + b.insnsLen * 4)) then
              kyberKeyGenCallOffs.contains r.offset
            else true
          else true) = true := by decide +kernel
  refine atomLiveVeneersLoaded_of_relocs fun r hMem hKind hLive => ?_
  have hr := (List.all_eq_true.mp hAllowed) r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : mlkemV5KyberKg_hints.blocks.any
      (fun b => !b.dead && decide (b.off ≤ r.offset) &&
        decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hr
  exact hpl.veneerAt_none hr

private theorem kyberKg_hints_callees_eq :
    mlkemV5KyberKg_hints.callees = [
      { sym := 0, target := .sym "memset" false, addend := 0, ccId := 1, stackNeed := 0,
        flavor := .sysv, preserveDRegs := [8, 9, 10, 11, 12, 13, 14, 15] },
      { sym := 1, target := .sym "memcpy" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv },
      { sym := 2, target := .atom keccak2_72_06Atom.id 0, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv },
      { sym := 9, target := .atom keccak2_136_1fAtom.id 0, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv },
      { sym := 36, target := .atom keccak2_136_06Atom.id 0, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv }
    ] := rfl

private theorem kyberKg_hints_syms_ok (pl : LinkPlacement) :
    ∀ desc ∈ mlkemV5KyberKg_hints.syms,
      (kyberKgEnvCtx pl).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
  have hAll : mlkemV5KyberKg_hints.syms.all
      (fun d => match kyberKgSymSpec d.sym with
        | some (id, add) => d.target == .atom id 0 && d.addend == add
        | none => false) = true := by decide +kernel
  intro desc hDesc
  have hd := (List.all_eq_true.mp hAll) desc hDesc
  cases hsp : kyberKgSymSpec desc.sym with
  | none => simp [hsp] at hd
  | some p =>
    rcases p with ⟨id, add⟩
    simp only [hsp, Bool.and_eq_true, beq_iff_eq] at hd
    rcases hd with ⟨hTgt, hAdd⟩
    simp only [kyberKgEnvCtx, kyberKgSymAddr, hsp, hTgt, hAdd,
      AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
    by_cases hz : add = 0 <;> simp [hz]

private theorem kyberKg_hints_dataRefs_ok (pl : LinkPlacement) :
    ∀ (desc : ProofLib.Arm64.V4.Arm64DataRefDesc), desc ∈ mlkemV5KyberKg_hints.dataRefs →
      (kyberKgEnvCtx pl).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
  have hAll : mlkemV5KyberKg_hints.dataRefs.all
      (fun d => match kyberKgSymSpec d.sym, kyberKgDataAtomId d.sym with
        | none, some id => d.symAddend == 0 && d.addend == 0 && d.target == .atom id 0
        | _, _ => false) = true := by decide +kernel
  intro desc hDesc
  have hd := (List.all_eq_true.mp hAll) desc hDesc
  cases hsp : kyberKgSymSpec desc.sym with
  | some _ => simp [hsp] at hd
  | none =>
    cases hda : kyberKgDataAtomId desc.sym with
    | none => simp [hsp, hda] at hd
    | some id =>
      simp only [hsp, hda, Bool.and_eq_true, beq_iff_eq] at hd
      rcases hd with ⟨⟨hSa, hA⟩, hTgt⟩
      simp [kyberKgEnvCtx, kyberKgSymAddr, hsp, hda, hSa, hA, hTgt,
        AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]

private theorem readArgs_cc1 (rb : MachineRegs) :
    readCallConvArgs (mlkemV5KyberKg_ccEntries[1]!).2 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
private theorem readRets_cc1 (rb : MachineRegs) :
    readCallConvRets (mlkemV5KyberKg_ccEntries[1]!).2 rb = [.int .w64 rb.x0] := rfl
private theorem readArgs_cc2 (rb : MachineRegs) :
    readCallConvArgs (mlkemV5KyberKg_ccEntries[2]!).2 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] := rfl
private theorem readRets_cc2 (rb : MachineRegs) :
    readCallConvRets (mlkemV5KyberKg_ccEntries[2]!).2 rb = [.int .w64 rb.x0] := rfl

private theorem resolveTarget_atom0 (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]

private theorem resolveTarget_sym0 (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (.sym name false) 0 = pl.symAddr name := by
  simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]

private theorem kyberKg_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr kyberKeyGenNeonAtom.id)
      (KyberKeyGenLoadedCtx pl) (kyberKgEnvCtx pl) mlkemV5KyberKg_cc 26736 .sysv
      (FrameChunksAbLayout mlkemV5KyberKg_hints.frameSize mlkemV5KyberKg_hints.chunks)
      mlkemV5KyberKg_l1 := by
  have hk := keccak_neon_holds hpl.keccak
  have hCc1 : mlkemV5KyberKg_ccTable.lookup 1 = some (mlkemV5KyberKg_ccEntries[1]!).2 := rfl
  have hCc2 : mlkemV5KyberKg_ccTable.lookup 2 = some (mlkemV5KyberKg_ccEntries[2]!).2 := rfl
  exact mlkemV5KyberKg_lowerSoundWith_liveVeneers onExit pl (KyberKeyGenLoadedCtx pl)
    (kyberKgEnvCtx pl) 1136 (fun _ => 1136)
    (ctx_kyberKeyGenNeon pl) (Entails.trans (by sep_cancel) (liveVeneers_kyberKg hpl))
    (fun _ _ => Nat.le_refl 1136)
    (by
      intro desc calleeCc sig spec hDesc hCc hSig hCall
      rw [kyberKg_hints_callees_eq] at hDesc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hDesc
      rcases hDesc with rfl | rfl | rfl | rfl | rfl
      · -- sym 0: `memset`
        rw [hCc1] at hCc; cases hCc
        rcases hCall with ⟨_, _, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        any_goals cases h0
        refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        rw [resolveTarget_sym0]
        refine Entails.trans (ctx_memset pl)
          (fnSpecAt_of_abiCallOk_v4_cc_bupd hSig (show 0 ≤ 1136 by decide) ?_ ?_
            (memset_uninit_sym_ok hpl.sym_memset))
        · intro rb; rw [readArgs_cc1]
          dsimp only [memsetBupdUninitV4Spec, memsetUninitSpec, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
          exact bupd_frame_l _ _
        · intro rb rb'; rw [readArgs_cc1, readRets_cc1]
          dsimp only [memsetBupdUninitV4Spec, memsetUninitSpec, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
          rw [AtomSep.sepConj_comm]; refine pure_sepConj_elim_left fun hX0 => ?_
          rw [AtomSep.sepConj_comm]; exact pure_sepConj_intro_left (by rw [hX0]) Entails.rfl
      · -- sym 1: `memcpy`
        rw [hCc1] at hCc; cases hCc
        rcases hCall with ⟨h0, _⟩ | ⟨_, _, srcBs, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        any_goals cases h0
        refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        rw [resolveTarget_sym0]
        refine Entails.trans (ctx_memcpy pl)
          (fnSpecAt_of_abiCallOk_v4_cc_bupd hSig (show 0 ≤ 1136 by decide) ?_ ?_
            (memcpy_uninit_sym_ok .full srcBs hpl.sym_memcpy))
        · intro rb; rw [readArgs_cc1]
          dsimp only [memcpyBupdUninitV4Spec, memcpyUninitSpec, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
          exact Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) (bupd_frame_l _ _)
        · intro rb rb'; rw [readArgs_cc1, readRets_cc1]
          dsimp only [memcpyBupdUninitV4Spec, memcpyUninitSpec, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
          refine Entails.trans (by sep_perm :
            _ ⊢ ⌜rb'.x0 = rb.x0⌝ ∗ (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 .full srcBs)) ?_
          refine pure_sepConj_elim_left fun hX0 => ?_
          have hR : [Val.int .w64 rb'.x0] = [Val.int .w64 rb.x0] := by rw [hX0]
          exact Entails.trans (pure_sepConj_intro_left hR Entails.rfl) (by sep_perm)
      · -- sym 2: `keccak2<72, 0x06>`
        rw [hCc1] at hCc; cases hCc
        rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, dq, p, msg, hMsg, hP, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        any_goals cases h0
        refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        rw [resolveTarget_atom0]
        refine Entails.trans (ctx_keccak pl)
          (fnSpecAt_of_abiCallOk_v4_cc_bupd hSig (show 720 ≤ 1136 by decide) ?_ ?_
            (hk.keccak2_72_06_single_ok onExit .full dq p msg))
        · intro rb; rw [readArgs_cc1]
          dsimp only [keccak72SingleBupdV4Spec, keccak2_72_06SingleSpec, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
          refine pure_sepConj_elim_left fun _ => ?_
          rw [hMsg]
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsTo rb.x0 .full (keccakSlicePairBytes p 32 p 32) ∗
              ptsTo p dq msg ∗ ptsToUninit rb.x2 64) ∗ (|==> ptsToUninit rb.x1 64)) ?_
          refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
          exact pure_sepConj_intro_left ⟨by decide, hP⟩ (by sep_perm)
        · intro rb rb'; rw [readArgs_cc1, readRets_cc1]
          dsimp only [keccak72SingleBupdV4Spec, keccak2_72_06SingleSpec, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
          rw [hMsg]
          exact Entails.trans (pure_sepConj_intro_left (rfl : ([Val.int .w64 rb'.x0]).length = 1)
            Entails.rfl) (by sep_perm)
      · -- sym 9: `keccak2<136, 0x1f>`
        rw [hCc2] at hCc; cases hCc
        rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
          ⟨_, _, dq0, dq1, p0, p1, msg0, msg1, oldOut0, oldOut1, hM0, hM1, hO0, hO1, hP0, hP1, rfl⟩ |
          ⟨h0, _⟩
        any_goals cases h0
        refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        rw [resolveTarget_atom0]
        refine Entails.trans (ctx_keccak pl)
          (fnSpecAt_of_abiCallOk_v4_cc_bupd hSig (show 1136 ≤ 1136 by decide) ?_ ?_
            (hk.keccak2_136_1f_ok onExit 128 .full dq0 dq1 p0 p1 msg0 msg1))
        · intro rb; rw [readArgs_cc2]
          dsimp only [keccak136_1fFullV4Spec, keccak2_136_1fSpec, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
          refine pure_sepConj_elim_left fun ⟨hx2, hx4, _⟩ => ?_
          rw [hM0, hM1]
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsTo rb.x0 .full (keccakSlicePairBytes p0 33 p1 33) ∗
              ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1) ∗
            (ptsTo rb.x1 .full oldOut0 ∗ ptsTo rb.x3 .full oldOut1)) ?_
          refine Entails.trans (sepConj_mono_right _ (ptsTo_pair_uninit hO0 hO1))
            (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
          exact pure_sepConj_intro_left ⟨Or.inr rfl, hx2, hx4, rfl, by decide, hP0, hP1⟩ (by sep_perm)
        · intro rb rb'; rw [readArgs_cc2, readRets_cc2]
          dsimp only [keccak136_1fFullV4Spec, keccak2_136_1fSpec, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
          rw [hM0, hM1]
          have hEx : ∃ rv, [Val.int .w64 rb'.x0] = [rv] := ⟨.int .w64 rb'.x0, rfl⟩
          exact Entails.trans (pure_sepConj_intro_left hEx Entails.rfl) (by sep_perm)
      · -- sym 36: `keccak2<136, 0x06>`
        rw [hCc1] at hCc; cases hCc
        rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
          ⟨_, _, pkPtr, pk, out0Init, out1Init, hPk, hO0, hO1, rfl⟩
        any_goals cases h0
        refine ⟨by simp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
        rw [resolveTarget_atom0]
        refine Entails.trans (ctx_keccak pl)
          (fnSpecAt_of_abiCallOk_v4_cc_bupd hSig (show 1040 ≤ 1136 by decide) ?_ ?_
            (hk.keccak2_136_06_single_ok onExit .full .full pkPtr pk))
        · intro rb; rw [readArgs_cc1]
          dsimp only [keccak136_06SingleFullV4Spec, keccak2_136_06SingleSpec, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
          refine pure_sepConj_elim_left fun ⟨_, _, _, hPkB⟩ => ?_
          rw [hPk]
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsTo rb.x0 .full (keccakSlicePairBytes pkPtr 1568 pkPtr 1568) ∗
              ptsTo pkPtr .full pk) ∗
            (ptsTo rb.x1 .full out0Init ∗ ptsTo rb.x2 .full out1Init)) ?_
          refine Entails.trans (sepConj_mono_right _ (ptsTo_pair_uninit hO0 hO1))
            (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
          exact pure_sepConj_intro_left ⟨by decide, hPkB⟩ (by sep_perm)
        · intro rb rb'; rw [readArgs_cc1, readRets_cc1]
          dsimp only [keccak136_06SingleFullV4Spec, keccak2_136_06SingleSpec, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
          rw [hPk]
          refine Entails.trans ?_
            (AtomSep.sepExists_intro
              (fun out1Out =>
                ⌜out1Out.length = 32 ∧ ([Val.int .w64 rb'.x0]).length = 1⌝ ∗
                ptsTo rb.x0 .full (keccakSlicePairBytes pkPtr 1568 pkPtr 1568) ∗
                ptsTo pkPtr .full pk ∗ ptsTo rb.x1 .full (sha3_256List pk) ∗
                ptsTo rb.x2 .full out1Out)
              (sha3_256List pk))
          refine Entails.trans
            (pure_sepConj_intro_left
              (φ := (sha3_256List pk).length = 32 ∧ ([Val.int .w64 rb'.x0]).length = 1)
              ⟨sha3_256List_length pk, rfl⟩ Entails.rfl) ?_
          sep_perm)
    (kyberKg_hints_syms_ok pl)
    (kyberKg_hints_dataRefs_ok pl)

/-! ## 4. Four-Phase Body Composition & Inner/Outer `AbiCallOk` -/

private noncomputable def kyberKgV4Spec (pl : LinkPlacement) (dqSeed : Dfrac)
    (outPtr seedPtr : BitVec 64) (seed : List.Vector (BitVec 8) 64) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 outPtr, .int .w64 seedPtr] ∧
      seedPtr.toNat + 32 ≤ 2 ^ 64 ∧ outPtr.toNat + 4736 ≤ 2 ^ 64 ∧
      Kyber1024KeyGenTerminates seed⌝ ∗
    ptsToUninit outPtr 4736 ∗
    ptsTo seedPtr dqSeed seed.toList ∗
    kyberKgRoData pl
  post := fun _ _ =>
    let (pk, sk) := kyber1024KeyPair seed.toList
    ptsTo outPtr .full (sk ++ pk) ∗
    ptsTo seedPtr dqSeed seed.toList

private theorem kyberKg_v5_body {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {dqSeed : Dfrac} {outPtr seedPtr : BitVec 64}
    {seed : List.Vector (BitVec 8) 64}
    (hab : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (habAlign : (ab 0).toNat % 16 = 0)
    (hSeedBnd : seedPtr.toNat + 32 ≤ 2 ^ 64)
    (hOutBnd : outPtr.toNat + 4736 ≤ 2 ^ 64)
    (hterm : Kyber1024KeyGenTerminates seed) :
    (ptsToUninit (ab 0) 25440 ∗
      ptsToUninit outPtr 4736 ∗
      ptsTo seedPtr dqSeed seed.toList ∗
      kyberKgRoData pl) ⊢
    arm64WpPromotedBlock (kyberKgEnvCtx pl) { tlsBase := 0#64 } ab onExit
      mlkemV5KyberKg_l1 kyberKgPlan
      ((kyberKgV4Spec pl dqSeed outPtr seedPtr seed).post
        [.int .w64 outPtr, .int .w64 seedPtr])
      ((kyberKgV4Spec pl dqSeed outPtr seedPtr seed).post
        [.int .w64 outPtr, .int .w64 seedPtr])
      0 [.int .w64 outPtr, .int .w64 seedPtr] [] := by
  let env := kyberKgEnvCtx pl
  let zetaPtr := pl.atomAddr zetaAtom.id
  let sigma := (sha3_512List (seed.toList.take 32)).drop 32
  have hGLen : (sha3_512List (seed.toList.take 32)).length = 64 := sha3_512List_length _
  have hSigLen : sigma.length = 32 := by simp [sigma, hGLen]
  have hSeedLen : seed.toList.length = 64 := seed.toList_length
  have hSeedSplit :
      ptsTo seedPtr dqSeed seed.toList =
        (ptsTo seedPtr dqSeed (seed.toList.take 32) ∗
         ptsTo (seedPtr + 32#64) dqSeed (seed.toList.drop 32)) := by
    have hEq := (List.take_append_drop 32 seed.toList).symm
    conv_lhs => rw [hEq]
    have hTakeLen : (seed.toList.take 32).length = 32 := by simp [hSeedLen]
    have hApp := ptsTo_append (addr := seedPtr) (dq := dqSeed)
      (bs1 := seed.toList.take 32) (bs2 := seed.toList.drop 32) (by simp [hSeedLen])
    simpa [hTakeLen] using hApp
  let seedHiF := ptsTo (seedPtr + 32#64) dqSeed (seed.toList.drop 32)
  let outF := ptsToUninit outPtr 4736
  let zetaF := ptsTo zetaPtr .discarded zetaAtom.bytes
  let cbdRoF := kyberKgNoiseSCbdRoSep env
  let sampleRoF := KyberKgSampleRoCtx env
  unfold kyberKgRoData
  -- Phase 1 (`b0 -> b153`): stack probe, `SHA3-512`, `4×4 SampleNTT` matrix `A`
  refine Entails.trans (by
      rw [hSeedSplit]
      dsimp only [env, zetaPtr, seedHiF, outF, zetaF, cbdRoF, sampleRoF]
      sep_perm)
    (kyberKgV5_sample_ok (envCtx := env) (cfg := { tlsBase := 0#64 }) (ab := ab)
      (outPtr := outPtr) (seedPtr := seedPtr) (dqSeed := dqSeed) (seed := seed)
      (F := outF ∗ seedHiF ∗ cbdRoF ∗ zetaF)
      (kyberKg_sampleMemset_ok pl) (kyberKg_sampleMemcpy_ok pl) (kyberKg_keccak72_ok pl)
      habAlign hab hSeedBnd hterm
      fun aMat16 stack1 hExit1 => ?_)
  -- Phase 2 (`b153 -> b183`): `sHat[0..3]` CBD2 + Forward NTT + CBD2 constants spill
  dsimp only [b153Args]
  refine Entails.trans (by dsimp only [zetaF, cbdRoF]; sep_perm)
    (kyberKgV5_noiseS_ok (envCtx := env) (cfg := { tlsBase := 0#64 }) (ab := ab)
      (zetaPtr := zetaPtr) (dqZeta := .discarded) (x24 := ab 0 + 25040#64) (sigma := sigma)
      (F := outF ∗ ptsTo seedPtr dqSeed (seed.toList.take 32) ∗ seedHiF ∗ sampleRoF)
      (kyberKg_keccak136_1f_ok pl) rfl hab hExit1.len hSigLen hExit1.sigma_eq
      fun stack2 hLen2 hSHat2 hSHatRep hSig2 hCsts2 hPres2 => ?_)
  -- Phase 3 (`b183 -> b212`): `eHat[0..3]` CBD2 + Forward NTT
  refine Entails.trans (by sep_perm)
    (kyberKgV5_noiseE_ok (envCtx := env) (cfg := { tlsBase := 0#64 }) (ab := ab)
      (zetaPtr := zetaPtr) (dqZeta := .discarded) (sigma := sigma)
      (F := outF ∗ ptsTo seedPtr dqSeed (seed.toList.take 32) ∗ seedHiF ∗ cbdRoF ∗ sampleRoF)
      (kyberKg_memset2048_ok pl) (kyberKg_keccak136_1f_ok pl)
      hab hLen2 hSigLen hSig2 hCsts2
      fun stack3 hLen3 hPres3 hEHat3 hEHatRep => ?_)
  -- Slice preservation from `stack1`/`stack2` to `stack3`
  have hKeepHdr : ∀ off len, off + len ≤ 64 →
      (stack3.drop off).take len = (stack1.drop off).take len := by
    intro off len hle
    have h32 : (stack3.drop off).take len = (stack2.drop off).take len :=
      slice_eq_of_getElem? hLen2 hLen3 (by omega) fun k hk =>
        hPres3 (off + k) (by omega) (by unfold kyberKgNoiseEWritten; omega)
    have h21 : (stack2.drop off).take len = (stack1.drop off).take len :=
      slice_eq_of_getElem hExit1.len hLen2 (by omega) fun k hk =>
        hPres2 (off + k) (by omega) (by unfold kyberKgNoiseSWritten; omega)
    exact h32.trans h21
  have hSHat3 : ∀ i : Fin 4,
      (stack3.drop (8656 + 512 * i.1)).take 512 =
        poly32Bytes (PolyVec128 (kyberKgSHat16 sigma i)) := by
    intro i
    have h32 : (stack3.drop (8656 + 512 * i.1)).take 512 =
        (stack2.drop (8656 + 512 * i.1)).take 512 :=
      slice_eq_of_getElem? hLen2 hLen3 (by omega) fun k hk =>
        hPres3 (8656 + 512 * i.1 + k) (by omega) (by unfold kyberKgNoiseEWritten; omega)
    exact h32.trans (hSHat2 i)
  have hAMat3 : ∀ r c : Fin 4,
      (stack3.drop (10704 + 2048 * r.1 + 512 * c.1)).take 512 =
        poly32Bytes (PolyVec128 (aMat16 r c)) := by
    intro r c
    have h32 : (stack3.drop (10704 + 2048 * r.1 + 512 * c.1)).take 512 =
        (stack2.drop (10704 + 2048 * r.1 + 512 * c.1)).take 512 :=
      slice_eq_of_getElem? hLen2 hLen3 (by omega) fun k hk =>
        hPres3 (10704 + 2048 * r.1 + 512 * c.1 + k) (by omega) (by unfold kyberKgNoiseEWritten; omega)
    have h21 : (stack2.drop (10704 + 2048 * r.1 + 512 * c.1)).take 512 =
        (stack1.drop (10704 + 2048 * r.1 + 512 * c.1)).take 512 :=
      slice_eq_of_getElem hExit1.len hLen2 (by omega) fun k hk =>
        hPres2 (10704 + 2048 * r.1 + 512 * c.1 + k) (by omega) (by unfold kyberKgNoiseSWritten; omega)
    exact (h32.trans h21).trans (hExit1.aMat_eq r c)
  -- Phase 4 (`b212 -> ret`): `tHat = A ◦ sHat + eHat`, `ByteEncode_12`, `SHA3-256`, `sk ‖ pk` pack
  refine Entails.trans (by
      dsimp only [outF, seedHiF, zetaF]
      have hPerm :
          (ptsTo (ab 0) .full stack3 ∗ ptsTo zetaPtr .discarded zetaAtom.bytes ∗
            ptsToUninit outPtr 4736 ∗ ptsTo seedPtr dqSeed (seed.toList.take 32) ∗
            ptsTo (seedPtr + 32#64) dqSeed (seed.toList.drop 32) ∗ cbdRoF ∗ sampleRoF) ⊢
          (ptsTo (ab 0) .full stack3 ∗ ptsToUninit outPtr 4736 ∗
            (ptsTo seedPtr dqSeed (seed.toList.take 32) ∗
              ptsTo (seedPtr + 32#64) dqSeed (seed.toList.drop 32)) ∗
            ptsTo zetaPtr .discarded zetaAtom.bytes ∗ (cbdRoF ∗ sampleRoF)) := by sep_perm
      rw [← hSeedSplit] at hPerm
      exact hPerm)
    (kyberKgV5_dotSer_ok (envCtx := env) (cfg := { tlsBase := 0#64 }) (ab := ab)
      (seedPtr := seedPtr) (outPtr := outPtr) (zetaPtr := zetaPtr)
      (dqSeed := dqSeed) (dqZeta := .discarded) (seed := seed)
      (aMat16 := aMat16) (sHat16 := kyberKgSHat16 sigma) (eHat16 := kyberKgEHat16 sigma)
      (F := cbdRoF ∗ sampleRoF)
      (kyberKg_memset1536_ok pl) (kyberKg_memcpy_ok pl)
      (kyberKg_memcpyUninit_ok pl) (kyberKg_keccak256_ok pl)
      rfl hab hOutBnd hLen3
      ((hKeepHdr 0 16 (by decide)).trans hExit1.rhoHi)
      ((hKeepHdr 16 16 (by decide)).trans hExit1.rhoLo)
      ((hKeepHdr 32 8 (by decide)).trans hExit1.rhoPtr)
      ((hKeepHdr 40 8 (by decide)).trans hExit1.seedPtr_eq)
      ((hKeepHdr 48 8 (by decide)).trans hExit1.outPtr_eq)
      ((hKeepHdr 56 8 (by decide)).trans hExit1.tHatPtr)
      hEHat3 hSHat3 hAMat3 hExit1.aMat_rep hSHatRep hEHatRep ?_)
  dsimp only [kyberKgV4Spec]
  sep_cancel

attribute [local irreducible] kyber1024KeyPair in
private theorem kyber_keygen_neon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl)
    (dqSeed : Dfrac) (outPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) (hterm : Kyber1024KeyGenTerminates seed) :
    AbiCallOk onExit (pl.atomAddr kyberKeyGenNeonAtom.id)
      (KyberKeyGenLoadedCtx pl) (kyberKeyGenInnerSpec dqSeed outPtr seedPtr seed) := by
  let v4Spec := kyberKgV4Spec pl dqSeed outPtr seedPtr seed
  have hOk : AbiCallOk onExit (pl.atomAddr kyberKeyGenNeonAtom.id) (KyberKeyGenLoadedCtx pl)
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec mlkemV5KyberKg_cc 26736 v4Spec) .sysv := by
    refine abiCallOk_of_funcIR_promoted_noTpidrWith kyberKgPlan_valid
      (kyberKg_lowerSound hpl) v4Spec fun args ab hAbLayout hAbB => ?_
    rw [planKeptRes_kyberKgPlan ab]
    have hab : (ab 0).toNat + 25440 ≤ 2 ^ 64 := hAbB 0 { size := 25440, align := 16 } rfl
    have habAlign : (ab 0).toNat % 16 = 0 := frameChunksAbLayout_kyberKg_align hAbLayout
    refine Entails.trans (by dsimp only [v4Spec, kyberKgV4Spec]; sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hArgs, hSeedBnd, hOutBnd, hTerm⟩ => ?_
    subst hArgs
    have hEntry : mlkemV5KyberKg_l1.entry = 0 := rfl
    have hInit : initRegs kyberKgPlan = [] := rfl
    rw [hEntry, hInit]
    refine Entails.trans (by sep_perm)
      (kyberKg_v5_body (pl := pl) (ab := ab) (dqSeed := dqSeed) (outPtr := outPtr)
        (seedPtr := seedPtr) (seed := seed) hab habAlign hSeedBnd hOutBnd hTerm)
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  dsimp only [kyberKeyGenInnerSpec] at hcap ⊢
  refine Reaches.conseq ?_
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
        dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, kyberKgV4Spec]
        exact Entails.rfl)))))
    (hOk rb cap hsp hcap)
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, kyberKgV4Spec,
    readCallConvArgs, mlkemV5KyberKg_cc]
  have hSeedNe : seed.toList ≠ [] := by
    intro hNil; have hLen := seed.toList_length; rw [hNil] at hLen; cases hLen
  have hSeedVa : ptsTo seedPtr dqSeed seed.toList ⊢
      ⌜seedPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo seedPtr dqSeed seed.toList :=
    keep_pure (Entails.trans (ptsTo_va_bound hSeedNe) (AtomSep.pure_elim fun h => by
      have hLim : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
      have hLen : seed.toList.length = 64 := seed.toList_length
      exact Entails.trans (pure_sepConj_intro_left (by omega) Entails.rfl) (sepConj_elim_left _ _)))
  have hOutVa : ptsToUninit outPtr 4736 ⊢
      ⌜outPtr.toNat + 4736 ≤ 2 ^ 64⌝ ∗ ptsToUninit outPtr 4736 :=
    keep_pure (Entails.trans (ptsToUninit_va_bound (by decide : 0 < 4736))
      (AtomSep.pure_elim fun h => by
        have hLim : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
        exact Entails.trans (pure_sepConj_intro_left (by omega) Entails.rfl) (sepConj_elim_left _ _)))
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜rb.x0 = outPtr ∧ rb.x1 = seedPtr⌝ ∗
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit outPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList)) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
  refine Entails.trans (sepConj_mono_left _ (dup_ctx_roData (kyberKeyGenLoadedCtx_roData pl))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit outPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList ∗
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ kyberKgRoData pl)) ?_
  refine Entails.trans (AtomSep.sepConj_mono hOutVa (sepConj_mono_left _ hSeedVa)) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜outPtr.toNat + 4736 ≤ 2 ^ 64⌝ ∗ ⌜seedPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit outPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList ∗ kyberKgRoData pl)) ?_
  refine pure_sepConj_elim_left fun hOutBnd => pure_sepConj_elim_left fun hSeedBnd => ?_
  have hPure :
      List.map (ProofLib.Arm64.V4.Arm64Loc.readMachineRegs rb) [.x0, .x1] =
        [Val.int .w64 outPtr, Val.int .w64 seedPtr] ∧
      seedPtr.toNat + 32 ≤ 2 ^ 64 ∧ outPtr.toNat + 4736 ≤ 2 ^ 64 ∧
      Kyber1024KeyGenTerminates seed :=
    ⟨by
      change [Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _
      rw [hx0, hx1],
     hSeedBnd, hOutBnd, hterm⟩
  refine Entails.trans (pure_sepConj_intro_left hPure Entails.rfl) ?_
  sep_perm

private theorem ctx_wrapper_veneers {pl : LinkPlacement} (hpl : KyberKeyGenPlacement pl) :
    KyberKeyGenLoadedCtx pl ⊢ AtomVeneersLoaded kyberKeyGenAtom pl := by
  refine Entails.trans (by sep_frame : KyberKeyGenLoadedCtx pl ⊢ emp) ?_
  refine atomVeneersLoaded_of_relocs fun r hr _ => ?_
  have hall : kyberKeyGenAtom.relocs.all (fun x => decide (x.offset = 0x08)) = true := by
    decide +kernel
  rw [of_decide_eq_true (List.all_eq_true.mp hall r hr)]
  exact hpl.ven_wrap_0008

/-- End-to-end terminating `AbiCallOk` on `kyberKeyGenAtom`, composing the 3-instruction V5
tail-call wrapper `kyberKeyGenAtom` (`MlKemV5KyberKeyGenWrapDecomp`) with `kyber_keygen_neon_ok`. -/
theorem kyber1024_keygen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl)
    (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) (hterm : Kyber1024KeyGenTerminates seed) :
    AbiCallOk onExit (pl.atomAddr kyberKeyGenAtom.id)
      (KyberKeyGenLoadedCtx pl) (kyberKeyGenSpec dqSeed sretPtr seedPtr seed) := by
  have hneon := kyber_keygen_neon_ok (onExit := onExit) hpl dqSeed sretPtr seedPtr seed hterm
  refine abiCallOk_of_midFn_ext_sret_first
    (ccTable := mlkemV5KyberKeyGenWrap_ccTable) (cc := mlkemV5KyberKeyGenWrap_cc)
    (flavor := .sysv) 1 0 1 mlkemV5KyberKeyGenWrap_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 2 0 (pl.atomAddr kyberKeyGenNeonAtom.id)
        (fun xs => match xs with
          | [outArg, seedArg] =>
              ⌜outArg = sretPtr ∧ seedArg = seedPtr⌝ ∗
              ptsToUninit sretPtr 4736 ∗
              ptsTo seedPtr dqSeed seed.toList
          | _ => ⌜False⌝)
        (fun _ _ =>
          let (pk, sk) := kyber1024KeyPair seed.toList
          ptsTo sretPtr .full (sk ++ pk) ∗
          ptsTo seedPtr dqSeed seed.toList)
        (fun _ => Entails.rfl)
        (fun _ _ => Entails.rfl)
        hneon ]
    26736
    (fun sret xs => match xs with
      | [seedArg] =>
          ⌜sret = sretPtr ∧ seedArg = seedPtr⌝ ∗
          ptsToUninit sretPtr 4736 ∗
          ptsTo seedPtr dqSeed seed.toList
      | _ => ⌜False⌝)
    (fun _ _ =>
      let (pk, sk) := kyber1024KeyPair seed.toList
      ptsTo sretPtr .full (sk ++ pk) ∗
      ptsTo seedPtr dqSeed seed.toList)
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      mlkemV5KyberKeyGenWrap_lowerSoundWith onExit pl (KyberKeyGenLoadedCtx pl) envCtx 26736
        (fun d => Arm64ExtCallee.stackOf 1 26736 _ d.sym)
        (ctx_kyberKeyGen pl) (ctx_wrapper_veneers hpl)
        (by
          intro d hd
          simp only [mlkemV5KyberKeyGenWrap_hints, List.mem_singleton] at hd
          subst hd
          simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, kyberKeyGenInnerSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [mlkemV5KyberKeyGenWrap_hints, List.mem_singleton] at hd
          subst hd
          simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
            LinkPlacement.isUndefWeakTarget]
          rfl)))
    (fun sret xs hLen => by
      match xs with
      | [seedArg] =>
          refine Entails.trans (sepConj_elim_right _ _) ?_
          refine pure_sepConj_elim_left fun ⟨hsret, hseed⟩ => ?_
          subst hsret hseed
          prog_inline
          intro ab _
          prog_steps_block
          prog_ext_call! => _
          exact sepConj_elim_left _ _)

/-- End-to-end terminating `AbiCallOk` at `pl.symAddr kyberKeyGenSym` (`0-sorry` wrapper). -/
theorem kyber1024_keygen_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl)
    (dqSeed : Dfrac) (sretPtr seedPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64) (hterm : Kyber1024KeyGenTerminates seed) :
    AbiCallOk onExit (pl.symAddr kyberKeyGenSym)
      (KyberKeyGenLoadedCtx pl) (kyberKeyGenSpec dqSeed sretPtr seedPtr seed) := by
  rw [hpl.sym_kyber_keygen]
  exact kyber1024_keygen_atom_ok hpl dqSeed sretPtr seedPtr seed hterm

attribute [local irreducible] kyber1024KeyPair in
/-- Caller-aligned terminating `AbiCallOk` at `pl.symAddr kyberKeyGenSym` for any
`ctx ⊢ KyberKeyGenLoadedCtx pl` and `26736 ≤ stackNeed` (`0-sorry` wrapper). -/
theorem kyber1024_keygen_call_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp}
    (hpl : KyberKeyGenPlacement pl) (hctx : ctx ⊢ KyberKeyGenLoadedCtx pl)
    (sretPtr seedPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat)
    (hstack : 26736 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr kyberKeyGenSym) ctx
      (kyberKeyGenCallSpec sretPtr seedPtr dqSeed seed stackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [kyberKeyGenCallSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x8 = sretPtr ∧ rb.x0 = seedPtr ∧
        Kyber1024KeyGenTerminates seed ∧
        seedPtr.toNat + 64 ≤ 2 ^ 64 ∧
        sretPtr.toNat + 4736 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        (ptsToUninit sretPtr 4736 ∗ ptsTo seedPtr dqSeed seed.toList)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx8, hx0, hterm, _, _⟩ => ?_
  have hok := AbiCallOk.mono_ctx hctx
    (kyber1024_keygen_sym_ok (onExit := onExit) hpl dqSeed sretPtr seedPtr seed hterm)
  refine Reaches.conseq ?_ (fun _ => ?_) (hok rb stackNeed hsp hstack)
  · dsimp only [kyberKeyGenSpec]
    exact Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hx8, hx0⟩ Entails.rfl))))
  · refine sepConj_mono_right _ (sepExists_mono fun _ => ?_)
    dsimp only [kyberKeyGenSpec]
    exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTop
