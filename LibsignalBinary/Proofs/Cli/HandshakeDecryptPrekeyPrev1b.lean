/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeRawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallDeserPool3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstBytes1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5HsBytesMergeDecomp
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `libsignal_cli_handshake` `prost::encoding::bytes::merge` Contract (`Cli.HandshakeDecryptPrekeyPrev1b`)

Proves `handshake_bytes_merge_fresh_nonempty_ok` (`handshakeBytesMergeFreshSpec`) and
`handshake_bytes_merge_small64_nonempty_ok` (`handshakeBytesMergeSmall64Spec`) for
`handshakeBytesMergeAtom` (`222i`) using ProofLib V5 (`CliV5HsBytesMergeDecomp`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5HsBytesMergeDecomp (
  cliHsBytesMerge_cc cliHsBytesMerge_ccTable cliHsBytesMerge_hints
  cliHsBytesMerge_l2 cliHsBytesMerge_lowerSoundWith
)
open AtomSep (
  AbiSpec AbiCallOk MachineRegs SepProp SepPersistent Dfrac Entails Reaches
  emp ptsTo ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_append ptsToUninit_add
)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSym rdlAllocSpec)
open VerifiedLibraries.RustStd.Pure (rawVecGrowCap rawVecGrowCap_ge_req rawVecGrowCap_ge_eight)
open CryptoVerification.LibsignalProtoCodec (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym bytesFromVecSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire decodeVarintSlowCallSpec VecU8HeaderOwn BytesValOwn
  bytesFromVecEvenCallSpec promotableEvenDropInlineCallSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDecodeVarintAtom handshakeDoReserveAtom handshakeBytesMergeAtom
  hrm_ctx_bytes_merge hrm_memcpy_uninit_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeRawVec (
  pack_rustVecU8CapOwn rustVecU8CapOwn_to_own
  handshakeDoReserveFreshSpec handshake_do_reserve_fresh_ok
)
open LibsignalBinary.Proofs.Cli.SmallDeserPool3 (
  DESER_SMALL_ALLOC_PHYS DESER_SMALL_ALLOC_SLOTS
  rdlAllocSmall64Spec handshakeDoReserveSmall64Spec handshake_do_reserve_small64_ok
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (
  cliBytesMergeSubStack cliBytesMergeSubStack_bounds
  bytesMut_data_props even_ptr_lsb_false even_ptr_or1_props bv_add_ofNat_assoc
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  bytesMergeFreshPhys bytesMergeFreshSlots
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a (
  handshakeDecodeVarintEncodeSpec handshake_decode_varint_encode_ok
)

/-! ## 1. Public `AbiSpec` Definitions -/

@[expose] def handshakeBytesMergeFreshSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vecPtr oldPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (payload rest : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 224 + cliBytesMergeSubStack m
  pre := fun rb =>
    let vBs := encodeVarint (BitVec.ofNat 64 payload.length); let bs := vBs ++ (payload ++ rest)
    ⌜rb.x0.truncate 8 = 2#8 ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      1 ≤ payload.length ∧ bs.length < 2 ^ 62 ∧ rawVecGrowCap 0 payload.length ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail ∧
      bytesMergeFreshPhys payload.length ≤ physAvail ∧ bytesMergeFreshSlots payload.length ≤ slotsAvail⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗ ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let vBs := encodeVarint (BitVec.ofNat 64 payload.length); let bs := vBs ++ (payload ++ rest)
    ⌜rb'.x0 = 0#64⌝ ∗ RustVecU8Own m.Block vecPtr .full payload ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (vBs.length + payload.length)) rest ∗
    ptsTo dataPtr dq bs ∗ m.Heap (physAvail - bytesMergeFreshPhys payload.length) (slotsAvail - bytesMergeFreshSlots payload.length)

#derive_abi_frames handshakeBytesMergeFreshSpec

@[expose] def handshakeBytesMergeSmall64Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (vecPtr oldPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (payload rest : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 224 + cliBytesMergeSubStack m
  pre := fun rb =>
    let vBs := encodeVarint (BitVec.ofNat 64 payload.length)
    let bs := vBs ++ (payload ++ rest)
    ⌜rb.x0.truncate 8 = 2#8 ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ 1 ≤ payload.length ∧ payload.length ≤ 64 ∧
      bs.length < 2 ^ 62 ∧ mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail ∧
      4424 ≤ physAvail ∧ 4 ≤ slotsAvail⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let vBs := encodeVarint (BitVec.ofNat 64 payload.length)
    let bs := vBs ++ (payload ++ rest)
    ⌜rb'.x0 = 0#64⌝ ∗ RustVecU8Own m.Block vecPtr .full payload ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr
      (dataPtr + BitVec.ofNat 64 (vBs.length + payload.length)) rest ∗
    ptsTo dataPtr dq bs ∗ m.Heap (physAvail - 4424) (slotsAvail - 4)

#derive_abi_frames handshakeBytesMergeSmall64Spec

/-! ## 2. Parametric V5 Proof of `handshakeBytesMergeAtom` (`222i`) -/

private theorem abiCallOk_false_sn {onExit : ProcessOutcome → Prop} (addr : BitVec 64)
    (ctx : SepProp) (sn : Nat := 0) :
    AbiCallOk onExit addr ctx { stackNeed := sn, pre := fun _ => ⌜False⌝, post := fun _ _ => ⌜False⌝ } := by
  apply AbiCallOk.of_exact_stack; intro rb _
  refine AtomSep.Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ Entails.rfl))) ?_
  exact AtomSep.Reaches.mono_pre (by sep_perm) (AtomSep.Reaches.pure_left False.elim)

private def bmAllocSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (targetReq pa sa : Nat) (c1P c1S : Nat → Nat) : AbiSpec where
  stackNeed := m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 targetReq ∧ rb.x1 = 1#64 ∧
      1 ≤ targetReq ∧ targetReq ≤ MAX_MALLOC_REQ ∧
      c1P targetReq ≤ pa ∧ c1S targetReq ≤ sa⌝ ∗
    m.Heap pa sa
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
      rb'.x0.toNat + targetReq ≤ Arm64.USER_VA_LIMIT ∧ rb'.x0.toNat + targetReq ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 targetReq ∗ m.Block rb'.x0 targetReq ∗
    m.Heap (pa - c1P targetReq) (sa - c1S targetReq)

private def bmReserveSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (targetReq pa1 sa1 : Nat) (c2P c2S : Nat → Nat) : AbiSpec where
  stackNeed := 112 + m.mallocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCap 0 targetReq
    ⌜rb.x0 = selfPtr ∧ rb.x1 = 0#64 ∧ rb.x2 = BitVec.ofNat 64 targetReq ∧
      selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ newCap ≤ MAX_MALLOC_REQ ∧
      c2P newCap ≤ pa1 ∧ c2S newCap ≤ sa1⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    m.Heap pa1 sa1
  post := fun _ _ =>
    let newCap := rawVecGrowCap 0 targetReq
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ Arm64.USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ m.Block newPtr newCap ∗
      m.Heap (pa1 - c2P newCap) (sa1 - c2S newCap)

private theorem trunc32_and_ff_eq_two {x0 : BitVec 64} (h : x0.truncate 8 = 2#8) :
    (BitVec.truncate 32 x0 &&& 0xff#32) = 2#32 := by
  have hmod : x0.toNat % 256 = 2 := by
    have := congrArg BitVec.toNat h
    dsimp only [BitVec.truncate] at this
    simpa [BitVec.toNat_setWidth] using this
  apply BitVec.eq_of_toNat_eq
  dsimp only [BitVec.truncate]
  rw [BitVec.toNat_and, BitVec.toNat_setWidth]
  change (x0.toNat % 2 ^ 32 &&& 255) = 2
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by
  unfold MAX_MALLOC_REQ; decide +kernel

private theorem bytesMut_v5_data_props (raw : BitVec 64) :
    let d := 1#64 ||| (if raw.ult 7#64 = true then raw else 7#64) <<< 2
    (d &&& 1#64) = 1#64 ∧ (d >>> 5) = 0#64 := by
  intro d
  have hult : (raw.ult 7#64 = true) ↔ (raw < 7#64) := by
    simp [BitVec.ult, BitVec.lt_def]
  have hd_eq : d = 1#64 ||| (if raw < 7#64 then raw else 7#64) <<< 2 := by
    dsimp only [d]
    by_cases h : raw < 7#64
    · simp [h, hult.mpr h]
    · have hf : raw.ult 7#64 = false := by
        cases h1 : raw.ult 7#64
        · rfl
        · exact absurd (hult.mp h1) h
      simp [h, hf]
  have hbm := bytesMut_data_props raw
  dsimp only at hbm
  rw [hd_eq]
  refine ⟨?_, hbm.2⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases i with
  | zero => simp
  | succ k =>
    have h1 : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
      rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_succ]
    simp [h1]

private theorem ab0_bytesFrom_bnds {a : BitVec 64} (h : a.toNat + 160 ≤ 2 ^ 64) :
    (a + 88#64).toNat + 24 ≤ 2 ^ 64 ∧ (a + 112#64).toNat + 32 ≤ 2 ^ 64 := by
  constructor <;> bv_omega

private theorem ab0_88_offsets (a : BitVec 64) :
    (a + 88#64) + 8#64 = a + 96#64 ∧ (a + 88#64) + 16#64 = a + 104#64 ∧
    (a + 112#64) + 8#64 = a + 120#64 ∧ (a + 112#64) + 16#64 = a + 128#64 ∧
    (a + 112#64) + 24#64 = a + 136#64 := by
  refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

private theorem reclaim_ab0_160 (base : BitVec 64)
    {w56 w64 w72 w80 w88 w96 w104 w112 w120 w128 w136 w144 : BitVec 64} :
    (ptsToUninit base 56 ∗
     ptsTo (base + 56#64) .full (leBytes64 w56) ∗
     ptsTo (base + 64#64) .full (leBytes64 w64) ∗
     ptsTo (base + 72#64) .full (leBytes64 w72) ∗
     ptsTo (base + 80#64) .full (leBytes64 w80) ∗
     ptsToU64 (base + 88#64) .full w88 ∗
     ptsToU64 (base + 96#64) .full w96 ∗
     ptsToU64 (base + 104#64) .full w104 ∗
     ptsToU64 (base + 112#64) .full w112 ∗
     ptsToU64 (base + 120#64) .full w120 ∗
     ptsToU64 (base + 128#64) .full w128 ∗
     ptsToU64 (base + 136#64) .full w136 ∗
     ptsTo (base + 144#64) .full (leBytes64 w144) ∗
     ptsToUninit (base + 152#64) 8) ⊢
      |==> ptsToUninit base 160 := by
  have step : ∀ (n : Nat) (w : BitVec 64), n + 8 ≤ 160 →
      (ptsToUninit base n ∗ ptsTo (base + BitVec.ofNat 64 n) .full (leBytes64 w)) ⊢
        |==> ptsToUninit base (n + 8) := fun n w hn => by
    have h1 : ptsTo (base + BitVec.ofNat 64 n) .full (leBytes64 w) ⊢
        |==> ptsToUninit (base + BitVec.ofNat 64 n) 8 := by
      simpa using AtomSep.ptsTo_uninit_of_full (base + BitVec.ofNat 64 n) (leBytes64 w)
    refine Entails.trans (sepConj_mono_right _ h1)
      (Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_))
    rw [← AtomSep.ptsToUninit_add (addr := base) (m := n) (n := 8) (by omega)]
    exact Entails.rfl
  have chain : ∀ {A B C D : SepProp}, (A ⊢ |==> B) → (B ∗ C ⊢ |==> D) → (A ∗ C ⊢ |==> D) :=
    fun {A B C D} h1 h2 => Entails.trans (sepConj_mono_left _ h1)
      (Entails.trans (AtomSep.bupd_frame_r _ _)
        (Entails.trans (AtomSep.bupd_mono h2) (Entails.of_eq (AtomSep.bupd_trans D))))
  rw [← sepConj_assoc]; refine chain (step 56 w56 (by omega)) ?_
  rw [← sepConj_assoc]; refine chain (step 64 w64 (by omega)) ?_
  rw [← sepConj_assoc]; refine chain (step 72 w72 (by omega)) ?_
  rw [← sepConj_assoc]; refine chain (step 80 w80 (by omega)) ?_
  rw [← sepConj_assoc]; refine chain (step 88 w88 (by omega)) ?_
  rw [← sepConj_assoc]; refine chain (step 96 w96 (by omega)) ?_
  rw [← sepConj_assoc]; refine chain (step 104 w104 (by omega)) ?_
  rw [← sepConj_assoc]; refine chain (step 112 w112 (by omega)) ?_
  rw [← sepConj_assoc]; refine chain (step 120 w120 (by omega)) ?_
  rw [← sepConj_assoc]; refine chain (step 128 w128 (by omega)) ?_
  rw [← sepConj_assoc]; refine chain (step 136 w136 (by omega)) ?_
  rw [← sepConj_assoc]; refine chain (step 144 w144 (by omega)) ?_
  rw [← AtomSep.ptsToUninit_add (addr := base) (m := 152) (n := 8) (by omega)]
  exact AtomSep.bupd_intro _

set_option maxHeartbeats 600000 in
private theorem handshake_bytes_merge_gen_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vecPtr oldPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (payload rest : List (BitVec 8))
    (physAvail slotsAvail paSub saSub : Nat) (c1P c1S c2P c2S : Nat → Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (halloc_call : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (bmAllocSpec m payload.length physAvail slotsAvail c1P c1S))
    (hres_call : AbiCallOk onExit (pl.atomAddr handshakeDoReserveAtom.id) ctx
      (bmReserveSpec m vecPtr oldPtr payload.length
        (physAvail - c1P payload.length) (slotsAvail - c1S payload.length) c2P c2S))
    (hslow : ∀ p s d dqO dqD b pa sa,
      AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
        (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
          (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
          (fun kindBs boxPtr =>
            ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
            m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hc1_le : c1P payload.length ≤ physAvail ∧ c1S payload.length ≤ slotsAvail)
    (hc2_le : c2P (rawVecGrowCap 0 payload.length) ≤ physAvail - c1P payload.length ∧
      c2S (rawVecGrowCap 0 payload.length) ≤ slotsAvail - c1S payload.length)
    (hpa_end : physAvail - paSub ≤
      physAvail - c1P payload.length - c2P (rawVecGrowCap 0 payload.length) +
        freePhysRefund (payload.length + 0))
    (hsa_end : slotsAvail - saSub ≤
      slotsAvail - c1S payload.length - c2S (rawVecGrowCap 0 payload.length)) :
    AbiCallOk onExit (pl.atomAddr handshakeBytesMergeAtom.id) ctx
      { stackNeed := 224 + cliBytesMergeSubStack m
        pre := fun rb =>
          let vBs := encodeVarint (BitVec.ofNat 64 payload.length)
          let bs := vBs ++ (payload ++ rest)
          ⌜rb.x0.truncate 8 = 2#8 ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
            vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ 1 ≤ payload.length ∧ bs.length < 2 ^ 62 ∧
            rawVecGrowCap 0 payload.length ≤ MAX_MALLOC_REQ ∧
            mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
          ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
          ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
          CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
          ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
        post := fun _ rb' =>
          let vBs := encodeVarint (BitVec.ofNat 64 payload.length)
          let bs := vBs ++ (payload ++ rest)
          ⌜rb'.x0 = 0#64⌝ ∗ RustVecU8Own m.Block vecPtr .full payload ∗
          CliProstBufCursorOwn bufPtrPtr slicePtr
            (dataPtr + BitVec.ofNat 64 (vBs.length + payload.length)) rest ∗
          ptsTo dataPtr dq bs ∗ m.Heap (physAvail - paSub) (slotsAvail - saSub) } := by
  let vBs := encodeVarint (BitVec.ofNat 64 payload.length)
  let bs := vBs ++ (payload ++ rest)
  let newCap := rawVecGrowCap 0 payload.length
  let pa1 := physAvail - c1P payload.length
  let sa1 := slotsAvail - c1S payload.length
  let pa2 := pa1 - c2P newCap
  let sa2 := sa1 - c2S newCap
  obtain ⟨_, _, vtEven, fnDropEven, _, hvt_even, _, hbytes_even, _, hdrop_even⟩ :=
    hwire.bytes_empty_and_even
  have hcode : ctx ⊢ CodeAtomLoaded handshakeBytesMergeAtom pl := hrm_ctx_bytes_merge hctx
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded handshakeBytesMergeAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers handshakeBytesMergeAtom.id))
  have ⟨hsub48, _, hsub160, hsub112, _, hsubFree, hsubMalloc⟩ := cliBytesMergeSubStack_bounds m
  have hdec := handshake_decode_varint_encode_ok m bufPtrPtr slicePtr dataPtr dq
    (BitVec.ofNat 64 payload.length) (payload ++ rest) physAvail slotsAvail hpl hctx hwire
    (hslow bufPtrPtr slicePtr dataPtr .full dq bs physAvail slotsAvail)
  have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  let preFalse : List (BitVec 64) → SepProp := fun _ => ⌜False⌝
  let postFalse : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ => ⌜False⌝
  let preDec : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0] =>
      ⌜x0 = bufPtrPtr ∧ bs.length < 2 ^ 64 ∧
        mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
      ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postDec : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    match rs with
    | [r0, r1] =>
      ⌜r0 = 0#64 ∧ r1 = BitVec.ofNat 64 payload.length⌝ ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 vBs.length) (payload ++ rest) ∗
      ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let preShim : List (BitVec 64) → SepProp := fun _ => emp
  let postShim : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ => emp
  let preAlloc : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1] =>
      ⌜x0 = BitVec.ofNat 64 payload.length ∧ x1 = 1#64 ∧
        1 ≤ payload.length ∧ payload.length ≤ MAX_MALLOC_REQ ∧
        c1P payload.length ≤ physAvail ∧ c1S payload.length ≤ slotsAvail⌝ ∗
      m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postAlloc : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    match rs with
    | [r0] =>
      ⌜r0 ≠ 0#64 ∧ r0.toNat % 16 = 0 ∧
        r0.toNat + payload.length ≤ Arm64.USER_VA_LIMIT ∧ r0.toNat + payload.length ≤ 2 ^ 64⌝ ∗
      ptsToUninit r0 payload.length ∗ m.Block r0 payload.length ∗ m.Heap pa1 sa1
    | _ => ⌜False⌝
  let preRes : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1, x2] =>
      ⌜x0 = vecPtr ∧ x1 = 0#64 ∧ x2 = BitVec.ofNat 64 payload.length ∧
        vecPtr.toNat + 16 ≤ 2 ^ 64 ∧ newCap ≤ MAX_MALLOC_REQ ∧
        c2P newCap ≤ pa1 ∧ c2S newCap ≤ sa1⌝ ∗
      ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗ m.Heap pa1 sa1
    | _ => ⌜False⌝
  let postRes : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ Arm64.USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (vecPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ m.Block newPtr newCap ∗ m.Heap pa2 sa2
  let mcSpecFam : Dfrac → V4CallSpec SepProp := fun dqSrc =>
    mkV4GprSpec 7 3 1
      (fun xs => match xs with
        | [dst, src, len] =>
          ⌜payload.length = len.toNat ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧
            src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit dst len.toNat ∗ ptsTo src dqSrc payload
        | _ => ⌜False⌝)
      (fun xs rs => match xs, rs with
        | [dst, src, _], [r0] => ptsTo dst .full payload ∗ ptsTo src dqSrc payload ∗ ⌜r0 = dst⌝
        | _, _ => ⌜False⌝)
  let bytesFromSpecFam : BitVec 64 → V4CallSpec SepProp := fun allocPtr =>
    mkV4SretSpec 8 1
      (fun sretPtr xs => match xs with
        | [x0] =>
          ⌜BitVec.ofNat 64 payload.length ≠ 0#64 ∧ allocPtr.getLsbD 0 = false ∧
            x0.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
          VecU8HeaderOwn x0 .full (BitVec.ofNat 64 payload.length) allocPtr (BitVec.ofNat 64 payload.length) ∗
          ptsToUninit sretPtr 32
        | _ => ⌜False⌝)
      (fun sretPtr xs => match xs with
        | [x0] =>
          VecU8HeaderOwn x0 .full (BitVec.ofNat 64 payload.length) allocPtr (BitVec.ofNat 64 payload.length) ∗
          BytesValOwn sretPtr vtEven allocPtr (BitVec.ofNat 64 payload.length) (allocPtr ||| 1#64)
        | _ => ⌜False⌝)
  let dropIndSpec : V4CallSpec SepProp :=
    mkV4GprSpec 9 3 0
      (fun xs => match xs with
        | [dataVal, sliceP, lenVal] =>
          let origPtr := dataVal &&& 0xfffffffffffffffe#64
          ⌜lenVal = 0#64 ∧ dataVal.getLsbD 0 = true ∧ origPtr ≠ 0#64 ∧
            sliceP = origPtr + BitVec.ofNat 64 payload.length ∧
            1 ≤ payload.length + 0 ∧ payload.length + 0 < 2 ^ 63 ∧
            origPtr.toNat + (payload.length + 0) ≤ 2 ^ 64⌝ ∗
          ptsToUninit origPtr (payload.length + 0) ∗ m.Block origPtr (payload.length + 0) ∗
          m.Heap pa2 sa2
        | _ => ⌜False⌝)
      (fun _ _ => m.Heap (pa2 + freePhysRefund (payload.length + 0)) sa2)
  let callees : List (Arm64ExtCallee onExit ctx cliHsBytesMerge_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 1 2 (pl.atomAddr handshakeDecodeVarintAtom.id)
        preDec postDec
        (fun rb => by dsimp only [preDec, aapcs64GprVals, handshakeDecodeVarintEncodeSpec, vBs, bs]; exact Entails.rfl)
        (fun rb rb' => by dsimp only [postDec, aapcs64GprVals, handshakeDecodeVarintEncodeSpec, vBs, bs]; exact Entails.rfl)
        hdec,
      Arm64ExtCallee.ofAbiCallOk 1 2 1 1 (pl.symAddr "_RNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4from")
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (abiCallOk_false_sn _ ctx),
      Arm64ExtCallee.ofAbiCallOk 2 3 2 1 (pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error")
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (abiCallOk_false_sn _ ctx),
      Arm64ExtCallee.ofAbiCallOk 3 4 0 0 (pl.symAddr rustNoAllocShimSym)
        preShim postShim (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim,
      Arm64ExtCallee.ofAbiCallOk 4 5 2 1 (pl.symAddr rustAllocSym)
        preAlloc postAlloc
        (fun rb => by dsimp only [preAlloc, aapcs64GprVals, bmAllocSpec]; exact Entails.rfl)
        (fun rb rb' => by dsimp only [postAlloc, aapcs64GprVals, bmAllocSpec, pa1, sa1]; exact Entails.rfl)
        halloc_call,
      Arm64ExtCallee.ofAbiCallOk 5 6 3 0 (pl.symAddr "_RNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_inner")
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (abiCallOk_false_sn _ ctx),
      Arm64ExtCallee.ofAbiCallOk 6 7 3 1 (pl.symAddr "memcpy")
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (abiCallOk_false_sn _ ctx),
      Arm64ExtCallee.ofAbiCallOkSret 8 8 1 (pl.symAddr bytesFromVecSym)
        (fun _ _ => ⌜False⌝) (fun _ _ => ⌜False⌝) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (abiCallOk_false_sn _ ctx 48),
      Arm64ExtCallee.ofAbiCallOk 9 3 2 1 (pl.symAddr "_RNvCs4UbzI4zCyis_5bytes13panic_advance")
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (abiCallOk_false_sn _ ctx),
      Arm64ExtCallee.ofAbiCallOk 10 7 3 1 (pl.atomAddr handshakeDoReserveAtom.id)
        preRes postRes
        (fun rb => by dsimp only [preRes, aapcs64GprVals, bmReserveSpec, newCap, pa1, sa1]; exact Entails.rfl)
        (fun rb rb' => by dsimp only [postRes, aapcs64GprVals, bmReserveSpec, newCap, pa1, sa1, pa2, sa2]; exact Entails.rfl)
        hres_call,
      Arm64ExtCallee.ofAbiCallOk 14 3 2 1 (pl.symAddr "_RNvNtCs2kXltWtc1W_4core9panicking9panic_fmt")
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (abiCallOk_false_sn _ ctx),
      Arm64ExtCallee.ofAbiCallOk 16 3 2 1 (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflow")
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (abiCallOk_false_sn _ ctx),
      Arm64ExtCallee.ofAbiCallOk 19 3 2 1 (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow")
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (abiCallOk_false_sn _ ctx) ]
  let extraSym : SymId → BitVec 64 := fun s =>
    match cliHsBytesMerge_hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => 0#64
  let entrySym : SymId := 30
  let entryAddr := pl.atomAddr handshakeBytesMergeAtom.id
  let entryStack := 224 + cliBytesMergeSubStack m
  let stackOf := Arm64ExtCallee.stackOf entrySym entryStack callees
  let ext0 := Arm64ExtCallee.envCtxOf entrySym entryAddr callees extraSym
  let ext := ((ext0.withCallFam 6 7 mcSpecFam).withCallFam 8 8 bytesFromSpecFam).withCallInd fnDropEven 9 dropIndSpec
  let abPred := FrameChunksAbLayout cliHsBytesMerge_hints.frameSize cliHsBytesMerge_hints.chunks
  let prog := Arm64ExtCallee.progOf entrySym 0 cliHsBytesMerge_l2 abPred
  have hNodup : (callees.map (·.sym)).Nodup := by
    dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]; decide
  have hSelfNotIn : entrySym ∉ callees.map (·.sym) := by
    dsimp only [entrySym, callees, List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]; decide
  have hExt0Sound := Arm64ExtCallee.extSound entrySym entryAddr entryStack callees extraSym hNodup
  have hMcSound : ∀ (dqSrc : Dfrac),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) (mcSpecFam dqSrc)) := fun dqSrc =>
    FnSpecAt.ofAbiCallOk (Nat.le_refl _)
      (fun rb => by dsimp only [aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
      (hrm_memcpy_uninit_ok dqSrc payload hpl hctx)
  have hBfSound : ∀ (allocPtr : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.symAddr bytesFromVecSym)
        (V4CallSpec.toCallSpec (aapcs64SretCallSig 1 48 .sysv) (bytesFromSpecFam allocPtr)) := fun allocPtr => by
    have hok : AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
        { stackNeed := 48
          pre := fun rb =>
            ⌜BitVec.ofNat 64 payload.length ≠ 0#64 ∧ allocPtr.getLsbD 0 = false ∧
              rb.x0.toNat + 24 ≤ 2 ^ 64 ∧ rb.x8.toNat + 32 ≤ 2 ^ 64⌝ ∗
            VecU8HeaderOwn rb.x0 .full (BitVec.ofNat 64 payload.length) allocPtr (BitVec.ofNat 64 payload.length) ∗
            ptsToUninit rb.x8 32
          post := fun rb _ =>
            VecU8HeaderOwn rb.x0 .full (BitVec.ofNat 64 payload.length) allocPtr (BitVec.ofNat 64 payload.length) ∗
            BytesValOwn rb.x8 vtEven allocPtr (BitVec.ofNat 64 payload.length) (allocPtr ||| 1#64) } := by
      apply AbiCallOk.of_exact_stack; intro rb hsp
      have h1 := hbytes_even rb.x0 allocPtr rb.x8 (BitVec.ofNat 64 payload.length) .full rb 48 hsp (Nat.le_refl _)
      refine Reaches.mono_pre ?_ (Reaches.mono_post (fun _ => Entails.rfl) h1)
      dsimp only [bytesFromVecEvenCallSpec]
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      exact pure_sepConj_elim_left fun hp => pure_sepConj_intro_left ⟨rfl, rfl, hp⟩ Entails.rfl
    exact FnSpecAt.ofAbiCallOk_sret (Nat.le_refl _)
      (fun rb => by dsimp only [aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [aapcs64GprVals]; exact Entails.rfl)
      hok
  have hDropSound :
      ctx ⊢ FnSpecAt onExit fnDropEven
        (V4CallSpec.toCallSpec (CallSig.c 3 0 (48 + m.freeStackNeed) .sysv) dropIndSpec) := by
    have hok : AbiCallOk onExit fnDropEven ctx
        { stackNeed := 48 + m.freeStackNeed
          pre := fun rb =>
            let origPtr := rb.x0 &&& 0xfffffffffffffffe#64
            ⌜rb.x2 = 0#64 ∧ rb.x0.getLsbD 0 = true ∧ origPtr ≠ 0#64 ∧
              rb.x1 = origPtr + BitVec.ofNat 64 payload.length ∧
              1 ≤ payload.length + 0 ∧ payload.length + 0 < 2 ^ 63 ∧
              origPtr.toNat + (payload.length + 0) ≤ 2 ^ 64⌝ ∗
            ptsToUninit origPtr (payload.length + 0) ∗ m.Block origPtr (payload.length + 0) ∗
            m.Heap pa2 sa2
          post := fun _ _ => m.Heap (pa2 + freePhysRefund (payload.length + 0)) sa2 } := by
      apply AbiCallOk.of_exact_stack; intro rb hsp
      have h1 := hdrop_even rb.x0 rb.x1 payload.length 0 pa2 sa2 rb (48 + m.freeStackNeed) hsp (Nat.le_refl _)
      refine Reaches.mono_pre ?_ (Reaches.mono_post (fun _ => Entails.rfl) h1)
      dsimp only [promotableEvenDropInlineCallSpec]
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      exact pure_sepConj_elim_left fun ⟨hx2, hlsb, hnz, hsp1, h1c, h63, hbd⟩ =>
        pure_sepConj_intro_left ⟨rfl, rfl, hx2, hlsb, hnz, hsp1, h1c, h63, hbd⟩ Entails.rfl
    exact FnSpecAt.ofAbiCallOk (Nat.le_refl _)
      (fun rb => by dsimp only [aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [aapcs64GprVals]; exact Entails.rfl)
      hok
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    { extSound := fun sym ccId cc sig spec _ hCall hLk hSig => by
        rcases hCall with ⟨rfl, rfl, allocPtr, rfl⟩ | hCall
        · have hcc8 : cc = aapcs64Sret 1 := by
            simp only [ext, ext0, Arm64EnvCtx.withCallInd, Arm64EnvCtx.withCallFam_callConvs,
              Arm64ExtCallee.envCtxOf_callConvs] at hLk
            exact Option.some.inj (hLk.symm.trans (by decide +kernel))
          subst hcc8
          have hst8 : stackOf 8 = 48 := by
            simp [stackOf, Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
              Arm64ExtCallee.ofAbiCallOkSret]
          rw [hst8] at hSig
          have hsigEq : sig = aapcs64SretCallSig 1 48 .sysv :=
            Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64Sret 1 48 .sysv (by omega)))
          subst hsigEq
          have hsa8 : ext.symAddr 8 = pl.symAddr bytesFromVecSym := by
            simp [ext, ext0, Arm64EnvCtx.withCallInd, Arm64EnvCtx.withCallFam_symAddr,
              Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees,
              Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]
          rw [hsa8]; exact hBfSound allocPtr
        · rcases hCall with ⟨rfl, rfl, dqSrc, rfl⟩ | hCall
          · have hcc7 : cc = aapcs64CallConv 3 1 0 0 false := by
              simp only [ext, ext0, Arm64EnvCtx.withCallInd, Arm64EnvCtx.withCallFam_callConvs,
                Arm64ExtCallee.envCtxOf_callConvs] at hLk
              exact Option.some.inj (hLk.symm.trans (by decide +kernel))
            subst hcc7
            have hst6 : stackOf 6 = 0 := by
              simp [stackOf, Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
                Arm64ExtCallee.ofAbiCallOkSret]
            rw [hst6] at hSig
            have hsigEq : sig = CallSig.c 3 1 0 .sysv :=
              Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C 3 1 0 .sysv (by omega) (by omega)))
            subst hsigEq
            have hsa6 : ext.symAddr 6 = pl.symAddr "memcpy" := by
              simp [ext, ext0, Arm64EnvCtx.withCallInd, Arm64EnvCtx.withCallFam_symAddr,
                Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees,
                Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]
            rw [hsa6]; exact hMcSound dqSrc
          · exact hExt0Sound sym ccId cc sig spec hCall hLk hSig
      fnLower := fun s mf cc envCtx hLookup hC hSym hInd hConv hEnv => by
        by_cases hEq : s = entrySym
        · subst hEq
          unfold prog Arm64ExtCallee.progOf at hLookup
          rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
          have hExtCc : ext.callConvs = cliHsBytesMerge_ccTable := by
            simp [ext, ext0, Arm64EnvCtx.withCallInd]
          have hExtSa : ext.symAddr = Arm64ExtCallee.symAddrOf entrySym entryAddr callees extraSym := by
            simp [ext, ext0, Arm64EnvCtx.withCallInd]
          have hCc0 : cc = cliHsBytesMerge_cc := by
            rw [hExtCc] at hC
            exact Option.some.inj (hC.symm.trans (by decide +kernel))
          subst hCc0
          have hSaEntry : ext.symAddr entrySym = entryAddr := by
            rw [hExtSa]; simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk,
              Arm64ExtCallee.ofAbiCallOkSret, entrySym]
          have hStEntry : stackOf entrySym = cliHsBytesMerge_hints.frameSize + cliBytesMergeSubStack m := by
            change Arm64ExtCallee.stackOf entrySym entryStack callees entrySym = _
            simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
              Arm64ExtCallee.ofAbiCallOkSret, entrySym, entryStack, cliHsBytesMerge_hints]
          rw [hSaEntry, hStEntry]
          refine cliHsBytesMerge_lowerSoundWith onExit pl ctx envCtx (cliBytesMergeSubStack m)
            (fun d => stackOf d.sym) hcode hven ?_ ?_ ?_ ?_
          · intro d hd
            simp only [cliHsBytesMerge_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [stackOf, Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
                Arm64ExtCallee.ofAbiCallOkSret, handshakeDecodeVarintEncodeSpec,
                VerifiedLibraries.RustStd.rustNoAllocShimSpec, bmAllocSpec, bmReserveSpec] <;> omega
          · refine Arm64ExtCallee.lowerCallsBridge (symAddr := Arm64ExtCallee.symAddrOf entrySym entryAddr callees extraSym)
              (stackOf := stackOf) (fun s' cId' c' sig' sp' hLk' hSig' hCall' => by
                have := hEnv s' cId' c' sig' sp' (by rw [hExtCc]; exact hLk') hSig' hCall'
                rwa [hExtSa] at this) ?_
            intro d hd
            simp only [cliHsBytesMerge_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              refine ⟨rfl, rfl, ?_⟩
            all_goals
              simp only [LinkPlacement.resolveTarget_atom_zero, LinkPlacement.resolveTarget_sym_zero,
                Arm64ExtCallee.symAddrOf, callees, entrySym, List.foldr,
                Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]
              simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
            all_goals rfl
          · intro d hd
            rw [hSym, hExtSa]
            simp only [cliHsBytesMerge_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [Arm64ExtCallee.symAddrOf, callees, entrySym, extraSym, cliHsBytesMerge_hints,
                List.find?, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]
          · intro desc calleeCc targetPc spec hMem hLk hIndCall
            simp only [cliHsBytesMerge_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl
            rw [hInd] at hIndCall
            simp only [ext, Arm64EnvCtx.withCallInd, Arm64EnvCtx.withCallFam_callsInd,
              ext0, Arm64ExtCallee.envCtxOf_callsInd, or_false] at hIndCall
            rcases hIndCall with ⟨rfl, _, rfl⟩
            have hcc9 : calleeCc = aapcs64CallConv 3 0 0 0 false :=
              Option.some.inj (hLk.symm.trans (by decide +kernel))
            subst hcc9
            refine ⟨48 + m.freeStackNeed, CallSig.c 3 0 (48 + m.freeStackNeed) .sysv,
              by simpa using hsubFree,
              callConvToCallSig?_aapcs64C 3 0 (48 + m.freeStackNeed) .sysv (by omega) (by omega),
              hDropSound⟩
        · unfold prog Arm64ExtCallee.progOf at hLookup
          rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup; cases hLookup }
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1, x2] =>
      ⌜x0.truncate 8 = 2#8 ∧ x1 = vecPtr ∧ x2 = bufPtrPtr ∧
        vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ 1 ≤ payload.length ∧ bs.length < 2 ^ 62 ∧
        newCap ≤ MAX_MALLOC_REQ ∧
        mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
      ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
      ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    match rs with
    | [r0] =>
      ⌜r0 = 0#64⌝ ∗ RustVecU8Own m.Block vecPtr .full payload ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (vBs.length + payload.length)) rest ∗
      ptsTo dataPtr dq bs ∗ m.Heap (physAvail - paSub) (slotsAvail - saSub)
    | _ => ⌜False⌝
  have hRes := abiCallOk_of_wpProgCall_gpr (sym := entrySym) (ccId := 0) (nArgs := 3) (nRets := 1)
    (tp := 0#64) (abiSpec :=
      { stackNeed := 224 + cliBytesMergeSubStack m
        pre := fun rb =>
          ⌜rb.x0.truncate 8 = 2#8 ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
            vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ 1 ≤ payload.length ∧ bs.length < 2 ^ 62 ∧
            newCap ≤ MAX_MALLOC_REQ ∧
            mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
          ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
          ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
          CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
          ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
        post := fun _ rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗ RustVecU8Own m.Block vecPtr .full payload ∗
          CliProstBufCursorOwn bufPtrPtr slicePtr
            (dataPtr + BitVec.ofNat 64 (vBs.length + payload.length)) rest ∗
          ptsTo dataPtr dq bs ∗ m.Heap (physAvail - paSub) (slotsAvail - saSub) })
    hLinked
    (by simp [ext, ext0, Arm64EnvCtx.withCallInd]; decide +kernel)
    (by
      change Arm64ExtCallee.stackOf entrySym entryStack callees entrySym ≤ _
      simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
        Arm64ExtCallee.ofAbiCallOkSret, entrySym, entryStack])
    preFn postFn
    (fun rb => by dsimp only [preFn, aapcs64GprVals]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [postFn, aapcs64GprVals]; exact Entails.rfl)
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1, x2], _ =>
        dsimp only [preFn]
        rw [sepConj_comm ctx, sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hx0_wt, hx1, hx2, hvec24, hpos, hbs62, hmax, hp72, hs72⟩ => ?_
        subst hx1 hx2
        refine Entails.trans (sepConj_mono_right _ hvt_even) ?_
        have hcap_ge_len : payload.length ≤ newCap := rawVecGrowCap_ge_req 0 payload.length
        have hcap_ge8 : 8 ≤ newCap := rawVecGrowCap_ge_eight 0 payload.length
        have hcap_lt63 : newCap < 2 ^ 63 := Nat.lt_of_le_of_lt hmax max_malloc_req_lt_pow63
        have hlen_le_max : payload.length ≤ MAX_MALLOC_REQ := Nat.le_trans hcap_ge_len hmax
        have hlen_lt62 : payload.length < 2 ^ 62 := by
          dsimp [bs] at hbs62; simp only [List.length_append] at hbs62; omega
        have hpr_lt62 : (payload ++ rest).length < 2 ^ 62 := by
          dsimp [bs] at hbs62; simp only [List.length_append] at hbs62 ⊢; omega
        have hlen_toNat : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hpr_toNat : (BitVec.ofNat 64 (payload ++ rest).length).toNat = payload.length + rest.length := by
          rw [BitVec.toNat_ofNat, List.length_append, Nat.mod_eq_of_lt (by rw [List.length_append] at hpr_lt62; omega)]
        have hCall0 : ext.calls 0 1 (mkV4GprSpec 1 1 2 preDec postDec) :=
          Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        have hCall3 : ext.calls 3 4 (mkV4GprSpec 4 0 0 preShim postShim) :=
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
        have hCall4 : ext.calls 4 5 (mkV4GprSpec 5 2 1 preAlloc postAlloc) :=
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
        have hCall10 : ext.calls 10 7 (mkV4GprSpec 7 3 1 preRes postRes) :=
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))
        prog_inline; intro ab hLay
        prog_alloca_split (ab 0) into [56, 8, 8, 8, 8, 8, 8, 8, 32, 8, 8]
        prog_steps_block
        rw [trunc32_and_ff_eq_two hx0_wt]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        prog_ext_call! hCall0 => (rDec0, rDec1)
        · exact ⟨rfl, by omega, hp72, hs72⟩
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hrDec0, hrDec1⟩ => ?_
        subst hrDec0 hrDec1
        prog_steps_block
        unfold CliProstBufCursorOwn
        refine Entails.trans (by sep_perm)
          (pure_sepConj_elim_left
            (φ := x2.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
              (dataPtr + BitVec.ofNat 64 vBs.length).toNat + (payload ++ rest).length ≤ 2 ^ 64)
            fun ⟨hbpp, hsl, hcur_bd⟩ => ?_)
        prog_steps_block
        have huge : (BitVec.ofNat 64 payload.length).ule (BitVec.ofNat 64 (payload ++ rest).length) = true := by
          rw [BitVec.ule, hlen_toNat, hpr_toNat]; exact decide_eq_true (by omega)
        rw [huge]; simp only [↓reduceIte]
        prog_steps_block
        have hsign0 : (BitVec.ofNat 64 payload.length &&& 0x8000000000000000#64) = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          rw [BitVec.getLsbD_and]
          by_cases hi63 : i = 63
          · subst hi63
            rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow (show payload.length < 2 ^ 63 by omega)]
          · have hmask : (0x8000000000000000#64 : BitVec 64).getLsbD i = false := by
              revert i; decide +kernel
            simp [hmask]
        rw [hsign0]; simp only [beq_self_eq_true, ↓reduceIte]
        prog_steps_block
        have hlen_ne0 : (BitVec.ofNat 64 payload.length == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have ht := congrArg BitVec.toNat heq; rw [hlen_toNat] at ht; simp at ht; subst ht; simp at hpos
        rw [hlen_ne0]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        prog_ext_call! hCall3 => _
        prog_steps_block
        prog_ext_call! hCall4 => allocPtr
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨halloc_nz, halloc_al, halloc_va, halloc_bd⟩ => ?_
        prog_steps_block
        rw [show (allocPtr == 0#64) = false from beq_false_of_ne halloc_nz]
        simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block; prog_steps_block
        -- At B14: write BytesMut fields to ab 0 + 56, 64, 72, 80
        have hmin_eq :
            (if (BitVec.ofNat 64 payload.length).ult (BitVec.ofNat 64 (payload ++ rest).length) = true then
              BitVec.ofNat 64 payload.length
            else BitVec.ofNat 64 (payload ++ rest).length) = BitVec.ofNat 64 payload.length := by
          split
          · rfl
          · rename_i h
            have hle : (payload ++ rest).length ≤ payload.length := by
              rw [BitVec.ult, hlen_toNat, hpr_toNat] at h
              simp only [decide_eq_true_eq, not_lt] at h
              rw [List.length_append]; omega
            rw [List.length_append] at hle
            have : rest.length = 0 := by omega
            simp [List.length_append, this]
        rw [hmin_eq, hlen_ne0]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block; prog_steps_block
        -- B16: check payload.length < 0 (false)
        have hult0 : (BitVec.ofNat 64 payload.length).ult 0#64 = false := by
          simp [BitVec.ult]
        rw [hult0]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        -- B17: check payload.length ≤ payload.length (true) -> B19
        have hule_self : (BitVec.ofNat 64 payload.length).ule (BitVec.ofNat 64 payload.length) = true := by
          simp [BitVec.ule]
        rw [hule_self]; simp only [↓reduceIte]
        prog_steps_block
        -- Split ptsTo dataPtr dq bs into vBs, payload, rest for memcpy #1
        have hsplit_v : ptsTo dataPtr dq bs =
            (ptsTo dataPtr dq vBs ∗ ptsTo (dataPtr + BitVec.ofNat 64 vBs.length) dq (payload ++ rest)) :=
          ptsTo_append (by dsimp [bs] at hbs62; simp only [List.length_append] at hbs62; omega)
        have hsplit_p : ptsTo (dataPtr + BitVec.ofNat 64 vBs.length) dq (payload ++ rest) =
            (ptsTo (dataPtr + BitVec.ofNat 64 vBs.length) dq payload ∗
             ptsTo ((dataPtr + BitVec.ofNat 64 vBs.length) + BitVec.ofNat 64 payload.length) dq rest) :=
          ptsTo_append (by omega)
        sep_rw [Entails.of_eq hsplit_v]
        sep_rw [Entails.of_eq hsplit_p]
        sep_rw [Entails.of_eq (show ptsToUninit allocPtr payload.length =
            ptsToUninit allocPtr (BitVec.ofNat 64 payload.length).toNat by rw [hlen_toNat])]
        have hMcDq : ext.calls 6 7 (mcSpecFam dq) :=
          Or.inr (Or.inl ⟨rfl, rfl, dq, rfl⟩)
        prog_ext_call! hMcDq => rMc1
        · rw [hlen_toNat]
          exact ⟨rfl, halloc_bd, by rw [List.length_append] at hcur_bd; omega⟩
        prog_steps_block; prog_steps_block
        -- B20: reduce decodeLE(leBytes64 0#64) = 0#64 -> B21 -> B22 -> B23 -> B24 -> B25
        rw [show Val.decodeLE MemW.w64 (List.take 8 (List.drop 0 (leBytes64 0#64))) = Val.int W.w64 0#64 from rfl]
        simp only [↓reduceDIte]
        have hugt_rem : (BitVec.ofNat 64 payload.length - 0#64).ult (BitVec.ofNat 64 payload.length) = false := by
          simp [BitVec.ult]
        rw [hugt_rem]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hovf0 : evalOvfPred OvfPred.addU W.w64 0#64 (BitVec.ofNat 64 payload.length) = false := by
          dsimp only [evalOvfPred, W.bits]; rw [hlen_toNat]; simp; omega
        rw [hovf0]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hult_rem : (BitVec.ofNat 64 (payload ++ rest).length).ult (BitVec.ofNat 64 payload.length) = false := by
          rw [BitVec.ult, hpr_toNat, hlen_toNat]; exact decide_eq_false (by omega)
        rw [hult_rem]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        -- B23 condBr: min(0, rem) = 0 -> false -> B24 -> B25
        have hmin0 : ∀ y : BitVec 64, (if (0#64).ult y = true then 0#64 else y) = 0#64 := fun y => by
          by_cases h : (0#64 : BitVec 64).ult y = true
          · simp [h]
          · simp only [h]
            rw [BitVec.ult] at h; apply BitVec.eq_of_toNat_eq; simp at h; exact h
        simp only [BitVec.sub_self, hmin0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block; prog_steps_block
        -- B25: check (d &&& 1#64) != 0 -> true -> B27
        have ⟨hd_lsb, hd_shr5⟩ := bytesMut_v5_data_props (64#64 - BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 payload.length >>> 10)))
        rw [hd_lsb, show ((1#64 : BitVec 64) != 0#64) = true from rfl]; simp only [↓reduceIte]
        prog_steps_block
        -- B27: (d >>> 5) + payload.length, no overflow
        rw [hd_shr5, hovf0]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add]
        prog_steps_block
        rw [hovf0]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        -- B29: pack VecU8HeaderOwn at ab 0 + 88, call sym 8 (Bytes::from(Vec<u8>))
        refine Entails.trans (by sep_perm)
          (pure_sepConj_elim_left (φ := (ab 0).toNat + 160 ≤ 2 ^ 64) fun hab160 => ?_)
        have hpack_vh :
            (ptsTo (ab 0 + 88#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (BitVec.ofNat 64 payload.length))) ∗
             ptsTo (ab 0 + 96#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 allocPtr)) ∗
             ptsTo (ab 0 + 104#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (BitVec.ofNat 64 payload.length)))) ⊢
            VecU8HeaderOwn (ab 0 + 88#64) .full (BitVec.ofNat 64 payload.length) allocPtr (BitVec.ofNat 64 payload.length) := by
          unfold VecU8HeaderOwn
          rw [(ab0_88_offsets (ab 0)).1, (ab0_88_offsets (ab 0)).2.1]
          exact Entails.rfl
        sep_rw [hpack_vh]
        have ⟨hbf88, hbf112⟩ := ab0_bytesFrom_bnds hab160
        have hlen_ne_bv : BitVec.ofNat 64 payload.length ≠ 0#64 := fun h => by
          have ht := congrArg BitVec.toNat h; rw [hlen_toNat] at ht; simp at ht; subst ht; simp at hpos
        have halloc_even : allocPtr.getLsbD 0 = false := even_ptr_lsb_false halloc_al
        have hBfCall : ext.calls 8 8 (bytesFromSpecFam allocPtr) :=
          Or.inl ⟨rfl, rfl, allocPtr, rfl⟩
        apply wpProgOps_call_ext_sret (sretPtr := ab 0 + 112#64) (xs := [ab 0 + 88#64])
          (by unfold prog Arm64ExtCallee.progOf; rw [MidProg.lookup_add_ne _ _ (by decide), MidProg.lookup_empty])
          hBfCall rfl rfl
        · dsimp only
          refine Entails.trans (pure_sepConj_intro_left
            (And.intro hlen_ne_bv (And.intro halloc_even (And.intro hbf88 hbf112))) Entails.rfl) ?_
          sep_frame; exact Entails.rfl
        dsimp only
        unfold VecU8HeaderOwn BytesValOwn
        rw [(ab0_88_offsets (ab 0)).1, (ab0_88_offsets (ab 0)).2.1,
          (ab0_88_offsets (ab 0)).2.2.1, (ab0_88_offsets (ab 0)).2.2.2.1,
          (ab0_88_offsets (ab 0)).2.2.2.2]
        prog_steps_block
        -- B29 condBr: payload.length < 0 (false) -> B30 -> B31
        rw [hult0]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block; prog_steps_block
        -- B31: payload.length > 0 -> true -> B38
        have hgt0 : (0#64 : BitVec 64).ult (BitVec.ofNat 64 payload.length) = true := by
          rw [BitVec.ult, hlen_toNat]; exact decide_eq_true (by simp; omega)
        rw [hgt0]; simp only [↓reduceIte]
        prog_steps_block
        -- B38: call sym 10 (handshake_do_reserve)
        apply wpProgOps_call_ext_gpr1 (xs := [x1, 0#64, BitVec.ofNat 64 payload.length])
          (by unfold prog Arm64ExtCallee.progOf; rw [MidProg.lookup_add_ne _ _ (by decide), MidProg.lookup_empty])
          hCall10 rfl rfl
        · dsimp only [preRes]
          have hres_pure : x1 = x1 ∧ (0#64 : BitVec 64) = 0#64 ∧
              BitVec.ofNat 64 payload.length = BitVec.ofNat 64 payload.length ∧
              x1.toNat + 16 ≤ 2 ^ 64 ∧ newCap ≤ MAX_MALLOC_REQ ∧ c2P newCap ≤ pa1 ∧ c2S newCap ≤ sa1 :=
            ⟨rfl, rfl, rfl, by omega, hmax, hc2_le.1, hc2_le.2⟩
          refine Entails.trans (pure_sepConj_intro_left hres_pure Entails.rfl) ?_
          sep_frame; exact Entails.rfl
        intro rRes
        dsimp only [postRes]
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun newPtr => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hnew_nz, hnew_al, hnew_va, hnew_bd⟩ => ?_
        prog_steps_block
        rw [show Val.decodeLE MemW.w64 (List.take 8 (List.drop 0 (leBytes64 0#64))) = Val.int W.w64 0#64 from rfl]
        simp only [↓reduceDIte]
        have hcap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hle_cap : (BitVec.ofNat 64 payload.length).ule (BitVec.ofNat 64 newCap - 0#64) = true := by
          rw [BitVec.sub_zero, BitVec.ule, hlen_toNat, hcap_toNat]; exact decide_eq_true hcap_ge_len
        rw [hle_cap]; simp only [↓reduceIte]
        prog_steps_block
        -- B33: payload.length == 0 (false) -> B34
        rw [hlen_ne0]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        -- B34: split newPtr uninit into payload.length + (newCap - payload.length), call memcpy #2
        have hsplit_new : ptsToUninit newPtr newCap =
            (ptsToUninit newPtr (BitVec.ofNat 64 payload.length).toNat ∗
             ptsToUninit (newPtr + BitVec.ofNat 64 payload.length) (newCap - payload.length)) := by
          rw [hlen_toNat]
          have h := ptsToUninit_add (addr := newPtr) (m := payload.length) (n := newCap - payload.length) (by omega)
          rwa [Nat.add_sub_of_le hcap_ge_len] at h
        sep_rw [Entails.of_eq hsplit_new]
        have hMcFull : ext.calls 6 7 (mcSpecFam .full) :=
          Or.inr (Or.inl ⟨rfl, rfl, .full, rfl⟩)
        apply wpProgOps_call_ext_gpr1 (xs := [newPtr, allocPtr, BitVec.ofNat 64 payload.length])
          (by unfold prog Arm64ExtCallee.progOf; rw [MidProg.lookup_add_ne _ _ (by decide), MidProg.lookup_empty])
          hMcFull rfl rfl
        · dsimp only
          have hmc_pure : payload.length = (BitVec.ofNat 64 payload.length).toNat ∧
              newPtr.toNat + (BitVec.ofNat 64 payload.length).toNat ≤ 2 ^ 64 ∧
              allocPtr.toNat + (BitVec.ofNat 64 payload.length).toNat ≤ 2 ^ 64 :=
            ⟨hlen_toNat.symm, by rw [hlen_toNat]; omega, by rw [hlen_toNat]; exact halloc_bd⟩
          refine Entails.trans (pure_sepConj_intro_left hmc_pure Entails.rfl) ?_
          sep_frame; exact Entails.rfl
        intro rMc2
        dsimp only
        prog_steps_block; prog_enter; prog_steps_block
        -- B35: indirect call fnDropEven(allocPtr ||| 1, allocPtr + payload.length, 0)
        have hdrop_uninit : ptsTo allocPtr .full payload ⊢ |==> ptsToUninit allocPtr (payload.length + 0) := by
          simpa using AtomSep.ptsTo_uninit_of_full allocPtr payload
        have heven := even_ptr_or1_props (even_ptr_lsb_false halloc_al)
        have hInd : (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o)).hasCallInd ext fnDropEven 9 dropIndSpec :=
          Or.inl ⟨rfl, rfl, rfl⟩
        apply wpOps_callInd_mid_bupd (A := progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
          (spec := dropIndSpec)
        · exact hInd
        · change _ ⊢ |==> _
          rw [show envGetList _ [5, 3, 0] =
            [Val.int .w64 (allocPtr ||| 1#64), Val.int .w64 (allocPtr + BitVec.ofNat 64 payload.length),
             Val.int .w64 0#64] from rfl]
          dsimp only [dropIndSpec, mkV4GprSpec, matchGprList]
          have hdrop_pure : (0#64 : BitVec 64) = 0#64 ∧
              (allocPtr ||| 1#64).getLsbD 0 = true ∧
              ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64) ≠ 0#64 ∧
              allocPtr + BitVec.ofNat 64 payload.length =
                ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64) + BitVec.ofNat 64 payload.length ∧
              1 ≤ payload.length + 0 ∧ payload.length + 0 < 2 ^ 63 ∧
              ((allocPtr ||| 1#64) &&& 0xfffffffffffffffe#64).toNat + (payload.length + 0) ≤ 2 ^ 64 :=
            ⟨rfl, heven.1, by rw [heven.2]; exact halloc_nz, by rw [heven.2],
              by omega, by omega, by rw [heven.2]; omega⟩
          refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ hdrop_uninit))
            (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
          refine Entails.trans (pure_sepConj_intro_left hdrop_pure Entails.rfl) ?_
          rw [heven.2]; simp only [Nat.add_zero]
          change _ ⊢ (_ ∗ _)
          sep_frame; exact Entails.rfl
        intro rets
        change (dropIndSpec.post (envGetList _ [5, 3, 0]) rets ∗ _) ⊢ _
        rw [show envGetList _ [5, 3, 0] =
          [Val.int .w64 (allocPtr ||| 1#64), Val.int .w64 (allocPtr + BitVec.ofNat 64 payload.length),
           Val.int .w64 0#64] from rfl]
        dsimp only [dropIndSpec, mkV4GprSpec, matchGprList]
        cases rets with
        | cons _ _ =>
          dsimp only [matchGprList]
          exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
        | nil =>
          dsimp only [List.reverse, List.nil_append]
          prog_steps_block
          rw [show midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliHsBytesMerge_l2.allocas ab =
            (⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 160 ∗ emp) from rfl, AtomSep.sepConj_emp]
          dsimp only [matchGprList, postFn]
          -- Reclaim ab 0 (160B) cleanly without running prog_reclaim on large context
          have hrec_ab := reclaim_ab0_160 (ab 0)
            (w56 := allocPtr) (w64 := BitVec.ofNat 64 payload.length)
            (w72 := BitVec.ofNat 64 payload.length)
            (w80 := 1#64 ||| (if (64#64 - BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 payload.length >>> 10))).ult 7#64 = true then
              64#64 - BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 payload.length >>> 10)) else 7#64) <<< 2)
            (w88 := BitVec.ofNat 64 payload.length) (w96 := allocPtr)
            (w104 := BitVec.ofNat 64 payload.length) (w112 := vtEven)
            (w120 := allocPtr) (w128 := BitVec.ofNat 64 payload.length)
            (w136 := allocPtr ||| 1#64) (w144 := 0#64)
          -- Pack RustVecU8Own, CliProstBufCursorOwn, recombine ptsTo dataPtr dq bs, weaken m.Heap
          have hpack_vec :
              (ptsToU64 x1 .full (BitVec.ofNat 64 newCap) ∗
               ptsToU64 (x1 + 8#64) .full newPtr ∗
               ptsTo (x1 + 16#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (BitVec.ofNat 64 payload.length))) ∗
               ptsTo newPtr .full payload ∗
               ptsToUninit (newPtr + BitVec.ofNat 64 payload.length) (newCap - payload.length) ∗
               m.Block newPtr newCap) ⊢
              RustVecU8Own m.Block x1 .full payload := by
            refine Entails.trans (Entails.trans ?_ (pack_rustVecU8CapOwn (block := m.Block) (ptr := x1)
              (bufPtr := newPtr) (cap := newCap) (bs := payload)
              ⟨hvec24, hcap_ge_len, hcap_lt63, hnew_nz, hnew_bd⟩)) rustVecU8CapOwn_to_own
            rw [show (if newCap = 0 then emp else ptsTo newPtr .full payload ∗
                ptsToUninit (newPtr + BitVec.ofNat 64 payload.length) (newCap - payload.length) ∗
                m.Block newPtr newCap) =
                (ptsTo newPtr .full payload ∗
                 ptsToUninit (newPtr + BitVec.ofNat 64 payload.length) (newCap - payload.length) ∗
                 m.Block newPtr newCap) by simp [show newCap ≠ 0 by omega]]
            change (ptsToU64 x1 .full (BitVec.ofNat 64 newCap) ∗
               ptsToU64 (x1 + 8#64) .full newPtr ∗
               ptsToU64 (x1 + 16#64) .full (BitVec.ofNat 64 payload.length) ∗ _) ⊢ _
            sep_frame
          have hptr_adv : (dataPtr + BitVec.ofNat 64 vBs.length) + BitVec.ofNat 64 payload.length =
              dataPtr + BitVec.ofNat 64 (vBs.length + payload.length) :=
            bv_add_ofNat_assoc dataPtr vBs.length payload.length (by dsimp [bs] at hbs62; simp only [List.length_append] at hbs62; omega)
          have hrem_sub : BitVec.ofNat 64 (payload ++ rest).length - BitVec.ofNat 64 payload.length =
              BitVec.ofNat 64 rest.length := by
            apply BitVec.eq_of_toNat_eq
            have hle_bv : BitVec.ofNat 64 payload.length ≤ BitVec.ofNat 64 (payload ++ rest).length := by
              rw [BitVec.le_def, hlen_toNat, hpr_toNat]; omega
            rw [BitVec.toNat_sub_of_le hle_bv, hpr_toNat, hlen_toNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]
            omega
          have hpack_cur :
              (ptsToU64 x2 .full slicePtr ∗
               ptsTo slicePtr .full (leBytes64 ((dataPtr + BitVec.ofNat 64 vBs.length) + BitVec.ofNat 64 payload.length)) ∗
               ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (payload ++ rest).length - BitVec.ofNat 64 payload.length))) ⊢
              CliProstBufCursorOwn x2 slicePtr (dataPtr + BitVec.ofNat 64 (vBs.length + payload.length)) rest := by
            rw [hptr_adv, hrem_sub]; unfold CliProstBufCursorOwn
            refine pure_sepConj_intro_left ⟨hbpp, hsl, ?_⟩ Entails.rfl
            by_cases hrest0 : rest.length = 0
            · rw [hrest0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
            · rw [← hptr_adv, BitVec.toNat_add, hlen_toNat, Nat.mod_eq_of_lt (by rw [List.length_append] at hcur_bd; omega)]
              rw [List.length_append] at hcur_bd; omega
          have hrecomb :
              (ptsTo dataPtr dq vBs ∗
               ptsTo (dataPtr + BitVec.ofNat 64 vBs.length) dq payload ∗
               ptsTo ((dataPtr + BitVec.ofNat 64 vBs.length) + BitVec.ofNat 64 payload.length) dq rest) ⊢
              ptsTo dataPtr dq bs := by
            rw [hsplit_v, hsplit_p]; exact Entails.rfl
          have hheap_w : m.Heap (pa2 + freePhysRefund (payload.length + 0)) sa2 ⊢
              m.Heap (physAvail - paSub) (slotsAvail - saSub) :=
            m.Heap_mono hpa_end hsa_end
          sep_rw [hpack_vec]
          sep_rw [hpack_cur]
          sep_rw [hrecomb]
          sep_rw [hheap_w]
          let Rem : SepProp :=
            RustVecU8Own m.Block x1 .full payload ∗
            CliProstBufCursorOwn x2 slicePtr (dataPtr + BitVec.ofNat 64 (vBs.length + payload.length)) rest ∗
            ptsTo dataPtr dq bs ∗
            m.Heap (physAvail - paSub) (slotsAvail - saSub) ∗
            ptsToU64 (vtEven + 32#64) .discarded fnDropEven
          refine Entails.trans (Entails.trans ?_ (sepConj_mono_left Rem hrec_ab))
            (Entails.trans (AtomSep.bupd_frame_r _ Rem) (AtomSep.bupd_mono ?_))
          · dsimp only [Rem]; sep_frame
          · dsimp only [Rem]
            refine Entails.trans (pure_sepConj_intro_left hab160 Entails.rfl) ?_
            refine Entails.trans (pure_sepConj_intro_left (rfl : (0#64 : BitVec 64) = 0#64) Entails.rfl) ?_
            sep_cancel)
    (by omega) (by omega)
  have hSaEntry : ext.symAddr entrySym = entryAddr := by
    simp [ext, ext0, Arm64EnvCtx.withCallInd, Arm64ExtCallee.symAddrOf, callees,
      Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret, entrySym]
  rwa [hSaEntry] at hRes

/-! ## 3. Public `Fresh` and `Small64` `AbiCallOk` Contracts -/

theorem handshake_bytes_merge_fresh_nonempty_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vecPtr oldPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (payload rest : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : ∀ p s d dqO dqD b pa sa,
      AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
        (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
          (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
          (fun kindBs boxPtr =>
            ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
            m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)))) :
    AbiCallOk onExit (pl.atomAddr handshakeBytesMergeAtom.id) ctx
      (handshakeBytesMergeFreshSpec m vecPtr oldPtr bufPtrPtr slicePtr dataPtr dq payload rest
        physAvail slotsAvail) := by
  by_cases hbud : bytesMergeFreshPhys payload.length ≤ physAvail ∧
      bytesMergeFreshSlots payload.length ≤ slotsAvail
  · obtain ⟨hpb, hsb⟩ := hbud
    have halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (bmAllocSpec m payload.length physAvail slotsAvail mallocPhysCost mallocSlotsCost) := by
      have h0 := hrt.rust_alloc_ok m physAvail slotsAvail hrt_ctx hm
      apply AbiCallOk.of_exact_stack; intro rb hsp
      by_cases hcond_a : rb.x0 = BitVec.ofNat 64 payload.length ∧ rb.x1 = 1#64 ∧
          1 ≤ payload.length ∧ payload.length ≤ MAX_MALLOC_REQ ∧
          mallocPhysCost payload.length ≤ physAvail ∧ mallocSlotsCost payload.length ≤ slotsAvail
      · obtain ⟨hx0, hx1, h1p, hmax, hpa, hsa⟩ := hcond_a
        have hlen_toNat : rb.x0.toNat = payload.length := by
          rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hmax max_malloc_req_lt_pow63) (by decide))]
        have h1 := h0 rb m.mallocStackNeed hsp (Nat.le_refl _)
        dsimp only [rdlAllocSpec] at h1
        rw [hlen_toNat] at h1
        refine Reaches.mono_pre ?_ (Reaches.mono_post (fun _ => Entails.rfl) h1)
        dsimp only [bmAllocSpec]
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        exact pure_sepConj_elim_left fun _ =>
          pure_sepConj_intro_left ⟨h1p, hmax, by rw [hx1]; decide, by rw [hx1]; exact h1p, hpa, hsa⟩ Entails.rfl
      · dsimp only [bmAllocSpec]
        refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_elim_left fun h => pure_sepConj_intro_left (hcond_a h) Entails.rfl)))) ?_
        exact Reaches.mono_pre (by sep_perm) (Reaches.pure_left False.elim)
    have hres : AbiCallOk onExit (pl.atomAddr handshakeDoReserveAtom.id) ctx
        (bmReserveSpec m vecPtr oldPtr payload.length
          (physAvail - mallocPhysCost payload.length) (slotsAvail - mallocSlotsCost payload.length)
          mallocPhysCost mallocSlotsCost) := by
      have h0 := handshake_do_reserve_fresh_ok m vecPtr oldPtr
        (physAvail - mallocPhysCost payload.length) (slotsAvail - mallocSlotsCost payload.length)
        hpl hctx hrt_ctx hm hrt
      apply AbiCallOk.of_exact_stack; intro rb hsp
      by_cases hcond_r : rb.x0 = vecPtr ∧ rb.x1 = 0#64 ∧ rb.x2 = BitVec.ofNat 64 payload.length ∧
          vecPtr.toNat + 16 ≤ 2 ^ 64 ∧ rawVecGrowCap 0 payload.length ≤ MAX_MALLOC_REQ ∧
          mallocPhysCost (rawVecGrowCap 0 payload.length) ≤ physAvail - mallocPhysCost payload.length ∧
          mallocSlotsCost (rawVecGrowCap 0 payload.length) ≤ slotsAvail - mallocSlotsCost payload.length
      · obtain ⟨hx0, hx1, hx2, h16, hmax, hpa, hsa⟩ := hcond_r
        have hlen_lt : payload.length < 2 ^ 64 := by
          have := rawVecGrowCap_ge_req 0 payload.length
          exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans this hmax) max_malloc_req_lt_pow63) (by decide)
        have hsum : rb.x1.toNat + rb.x2.toNat = payload.length := by
          rw [hx1, hx2]; simp [BitVec.toNat_ofNat]; omega
        have h1 := h0 rb (112 + m.mallocStackNeed) hsp (by dsimp [handshakeDoReserveFreshSpec]; omega)
        dsimp only [handshakeDoReserveFreshSpec] at h1
        rw [hsum] at h1
        refine Reaches.mono_pre ?_ (Reaches.mono_post (fun _ => Entails.rfl) h1)
        dsimp only [bmReserveSpec]
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        exact pure_sepConj_elim_left fun _ => pure_sepConj_intro_left ⟨hx0, h16, hmax, hpa, hsa⟩ Entails.rfl
      · dsimp only [bmReserveSpec]
        refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_elim_left fun h => pure_sepConj_intro_left (hcond_r h) Entails.rfl)))) ?_
        exact Reaches.mono_pre (by sep_perm) (Reaches.pure_left False.elim)
    have hgen := handshake_bytes_merge_gen_ok m vecPtr oldPtr bufPtrPtr slicePtr dataPtr dq
      payload rest physAvail slotsAvail
      (bytesMergeFreshPhys payload.length) (bytesMergeFreshSlots payload.length)
      mallocPhysCost mallocSlotsCost mallocPhysCost mallocSlotsCost
      hpl hctx hrt_ctx hrt hwire halloc hres hslow
      ⟨by unfold bytesMergeFreshPhys at hpb; omega, by unfold bytesMergeFreshSlots at hsb; omega⟩
      ⟨by unfold bytesMergeFreshPhys at hpb; omega, by unfold bytesMergeFreshSlots at hsb; omega⟩
      (by unfold bytesMergeFreshPhys; omega) (by unfold bytesMergeFreshSlots; omega)
    apply AbiCallOk.of_exact_stack; intro rb hsp
    have h1 := hgen rb (224 + cliBytesMergeSubStack m) hsp (Nat.le_refl _)
    refine Reaches.mono_pre ?_ h1
    dsimp only [handshakeBytesMergeFreshSpec]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _⟩ =>
      pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ Entails.rfl
  · apply AbiCallOk.of_exact_stack; intro rb _
    dsimp only [handshakeBytesMergeFreshSpec]
    refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_elim_left fun h =>
        pure_sepConj_intro_left (hbud ⟨h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩) Entails.rfl)))) ?_
    exact Reaches.mono_pre (by sep_perm) (Reaches.pure_left False.elim)

theorem handshake_bytes_merge_small64_nonempty_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (vecPtr oldPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (payload rest : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (halloc64 : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSmall64Spec m.Heap m.Block pa sa m.mallocStackNeed))
    (hslow : ∀ p s d dqO dqD b pa sa,
      AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
        (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
          (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
          (fun kindBs boxPtr =>
            ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
            m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)))) :
    AbiCallOk onExit (pl.atomAddr handshakeBytesMergeAtom.id) ctx
      (handshakeBytesMergeSmall64Spec m vecPtr oldPtr bufPtrPtr slicePtr dataPtr dq payload rest
        physAvail slotsAvail) := by
  by_cases hcond : payload.length ≤ 64 ∧ 4424 ≤ physAvail ∧ 4 ≤ slotsAvail
  · obtain ⟨h64, hpa, hsa⟩ := hcond
    have hcap64 : rawVecGrowCap 0 payload.length ≤ 64 := by
      unfold rawVecGrowCap VerifiedLibraries.RustStd.Pure.MIN_NON_ZERO_CAP_U8
      simp only [Nat.max_def]; split <;> split <;> omega
    have hcap_max : rawVecGrowCap 0 payload.length ≤ MAX_MALLOC_REQ :=
      Nat.le_trans hcap64 (by unfold MAX_MALLOC_REQ; decide +kernel)
    have halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (bmAllocSpec m payload.length physAvail slotsAvail
          (fun _ => DESER_SMALL_ALLOC_PHYS) (fun _ => DESER_SMALL_ALLOC_SLOTS)) := by
      have h0 := halloc64 physAvail slotsAvail
      apply AbiCallOk.of_exact_stack; intro rb hsp
      by_cases hcond_a : rb.x0 = BitVec.ofNat 64 payload.length ∧ rb.x1 = 1#64 ∧
          1 ≤ payload.length ∧ payload.length ≤ MAX_MALLOC_REQ ∧
          DESER_SMALL_ALLOC_PHYS ≤ physAvail ∧ DESER_SMALL_ALLOC_SLOTS ≤ slotsAvail
      · obtain ⟨hx0, hx1, h1p, _, hp1, hs1⟩ := hcond_a
        have hlen_toNat : rb.x0.toNat = payload.length := by
          rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have h1 := h0 rb m.mallocStackNeed hsp (Nat.le_refl _)
        dsimp only [rdlAllocSmall64Spec] at h1
        rw [hlen_toNat] at h1
        refine Reaches.mono_pre ?_ (Reaches.mono_post (fun _ => Entails.rfl) h1)
        dsimp only [bmAllocSpec]
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        exact pure_sepConj_elim_left fun _ =>
          pure_sepConj_intro_left ⟨h1p, h64, hx1, hp1, hs1⟩ Entails.rfl
      · dsimp only [bmAllocSpec]
        refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_elim_left fun h => pure_sepConj_intro_left (hcond_a h) Entails.rfl)))) ?_
        exact Reaches.mono_pre (by sep_perm) (Reaches.pure_left False.elim)
    have hres : AbiCallOk onExit (pl.atomAddr handshakeDoReserveAtom.id) ctx
        (bmReserveSpec m vecPtr oldPtr payload.length
          (physAvail - DESER_SMALL_ALLOC_PHYS) (slotsAvail - DESER_SMALL_ALLOC_SLOTS)
          (fun _ => DESER_SMALL_ALLOC_PHYS) (fun _ => DESER_SMALL_ALLOC_SLOTS)) := by
      have h0 := handshake_do_reserve_small64_ok m.Heap m.Block vecPtr oldPtr
        (physAvail - DESER_SMALL_ALLOC_PHYS) (slotsAvail - DESER_SMALL_ALLOC_SLOTS) m.mallocStackNeed
        hpl hctx hrt_ctx hrt (halloc64 _ _)
      apply AbiCallOk.of_exact_stack; intro rb hsp
      by_cases hcond_r : rb.x0 = vecPtr ∧ rb.x1 = 0#64 ∧ rb.x2 = BitVec.ofNat 64 payload.length ∧
          vecPtr.toNat + 16 ≤ 2 ^ 64 ∧ rawVecGrowCap 0 payload.length ≤ MAX_MALLOC_REQ ∧
          DESER_SMALL_ALLOC_PHYS ≤ physAvail - DESER_SMALL_ALLOC_PHYS ∧
          DESER_SMALL_ALLOC_SLOTS ≤ slotsAvail - DESER_SMALL_ALLOC_SLOTS
      · obtain ⟨hx0, hx1, hx2, h16, _, hp2, hs2⟩ := hcond_r
        have hsum : rb.x1.toNat + rb.x2.toNat = payload.length := by
          rw [hx1, hx2]; simp [BitVec.toNat_ofNat]; omega
        have h1 := h0 rb (112 + m.mallocStackNeed) hsp (by dsimp [handshakeDoReserveSmall64Spec]; omega)
        dsimp only [handshakeDoReserveSmall64Spec] at h1
        rw [hsum] at h1
        refine Reaches.mono_pre ?_ (Reaches.mono_post (fun _ => Entails.rfl) h1)
        dsimp only [bmReserveSpec]
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        exact pure_sepConj_elim_left fun _ => pure_sepConj_intro_left ⟨hx0, h16, hcap64, hp2, hs2⟩ Entails.rfl
      · dsimp only [bmReserveSpec]
        refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_elim_left fun h => pure_sepConj_intro_left (hcond_r h) Entails.rfl)))) ?_
        exact Reaches.mono_pre (by sep_perm) (Reaches.pure_left False.elim)
    have hgen := handshake_bytes_merge_gen_ok m vecPtr oldPtr bufPtrPtr slicePtr dataPtr dq
      payload rest physAvail slotsAvail 4424 4
      (fun _ => DESER_SMALL_ALLOC_PHYS) (fun _ => DESER_SMALL_ALLOC_SLOTS)
      (fun _ => DESER_SMALL_ALLOC_PHYS) (fun _ => DESER_SMALL_ALLOC_SLOTS)
      hpl hctx hrt_ctx hrt hwire halloc hres hslow
      ⟨by unfold DESER_SMALL_ALLOC_PHYS; omega, by unfold DESER_SMALL_ALLOC_SLOTS; omega⟩
      ⟨by unfold DESER_SMALL_ALLOC_PHYS; omega, by unfold DESER_SMALL_ALLOC_SLOTS; omega⟩
      (by unfold DESER_SMALL_ALLOC_PHYS; omega) (by unfold DESER_SMALL_ALLOC_SLOTS; omega)
    apply AbiCallOk.of_exact_stack; intro rb hsp
    have h1 := hgen rb (224 + cliBytesMergeSubStack m) hsp (Nat.le_refl _)
    refine Reaches.mono_pre ?_ h1
    dsimp only [handshakeBytesMergeSmall64Spec]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, _, h6, h7, h8, _, _⟩ =>
      pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, hcap_max, h7, h8⟩ Entails.rfl
  · apply AbiCallOk.of_exact_stack; intro rb _
    dsimp only [handshakeBytesMergeSmall64Spec]
    refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_elim_left fun h =>
        pure_sepConj_intro_left (hcond ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩) Entails.rfl)))) ?_
    exact Reaches.mono_pre (by sep_perm) (Reaches.pure_left False.elim)

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b
