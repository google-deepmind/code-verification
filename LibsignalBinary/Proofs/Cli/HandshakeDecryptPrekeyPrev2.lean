/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSignalMessage -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2d

/-!
# `message_decrypt_prekey` Full Archived-Session Decode (`Cli.HandshakeDecryptPrekeyPrev2`)

Assembles all 11 encoded fields of `encodeSessionStructure old_sd` (`old_sd.sessionVersion = 4#32`,
`SessionStructureArchiveBounded old_sd`) together with the `+0x2148 -> +0x260c -> +0x1f80 -> +0x2070`
`5 × 320`-byte `memcpy` bounce and version-mismatch guard (`4#32 ≠ msgVer32`) into
`mdp_decode_old_session_at_2154` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit StackBelow regsOwn Reaches sepConj_assoc emp_sepConj sepConj_emp sepExists_intro sepExists_sepConj_left sepImp_mp pure_sepConj_intro_left ptsTo_nil ptsTo_append)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord ProstDecodeErrorInnerOwn RustVecU8Own ProtoChainData VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire decodeVarintSlowCallSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom hrm_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  RelocAt reloc_pair reloc_congr reloc_vecU8 reloc_vecChain reloc_optChain
  reloc_optPendingPreKey reloc_optPendingKyber reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (bv_add_ofNat_assoc)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (SimdV10To15Eq simdV10To15Eq_step)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs simdV10To15Eq_upd liftMdpSymOk reaches_with_mdpSub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool reaches_exit_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  encodeProto3U32 encodeProto3Bytes encodeChainRaw encodeOptChain encodeChainList encodeDelimited
  encodeSessionStructure proto3BytesDecodePhys proto3BytesDecodeSlots optChainDecodePhys optChainDecodeSlots
  chainListDecodePhys chainListDecodeSlots sessionDecodePhys sessionDecodeSlots
  ProtoChainSmall64Bounded SessionStructureArchiveBounded
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  encodeProto3Bytes_len_ge encodeDelimited_len_ge reaches_sep_pure_left chainMergeSubStack
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d (reaches_cursor_bd)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a (
  mdpPrev1f80Atom mdpPrevMergeCoreAtom mdpPrevExitAtom
  mdpPrev1f80Atom_ok mdpPrevMergeCoreAtom_ok mdpPrevExitAtom_ok MdpMergeSavedRegs
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2b (
  SsU32Tag SsBytesTag ss_step_ver_at_2154 ss_step_u32_at_2148 ss_step_bytes_at_2148
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c (
  cst16Off20Val pack_empty_vec_chain ss_step_opt_chain_at_2148
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2d (ss_step_rchains_at_2148)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
attribute [local irreducible] mallocPhysCost mallocSlotsCost

/-! ## 1. `SessionMid304Own`, `reloc_sessionMid304`, Empty-Slot Bundle, & Archive Bounds -/

/-- Middle `304` bytes (`+0x18..+0x148`) of `SessionStructureOwn` between `localIdentityPublic`
and the four trailing `u32` fields. -/
@[expose] def SessionMid304Own (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block p dq sd.remoteIdentityPublic ∗
  RustVecU8Own block (p + 0x18#64) dq sd.rootKey ∗
  VecProtoChainOwn block (p + 0x30#64) dq sd.receiverChains ∗
  RustVecU8Own block (p + 0x48#64) dq sd.aliceBaseKey ∗
  RustVecU8Own block (p + 0x60#64) dq sd.pqRatchetState ∗
  OptProtoChainOwn block (p + 0x78#64) dq sd.senderChain ∗
  OptPendingPreKeyOwn block (p + 0xe0#64) dq sd.pendingPreKey ∗
  OptPendingKyberOwn block (p + 0x110#64) dq sd.pendingKyberPreKey

theorem reloc_sessionMid304 (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (sd : ProtoSessionData) :
    RelocAt (fun p => SessionMid304Own block p dq sd) dq 304 := by
  dsimp only [SessionMid304Own]
  have h1 := reloc_pair (reloc_vecU8 block dq sd.remoteIdentityPublic) (reloc_vecU8 block dq sd.rootKey)
  have h2 := reloc_pair (reloc_pair h1 (reloc_vecChain block dq sd.receiverChains))
    (reloc_vecU8 block dq sd.aliceBaseKey)
  have h3 := reloc_pair (reloc_pair (reloc_pair (reloc_pair h2 (reloc_vecU8 block dq sd.pqRatchetState))
    (reloc_optChain block dq sd.senderChain))
    (reloc_optPendingPreKey block dq sd.pendingPreKey))
    (reloc_optPendingKyber block dq sd.pendingKyberPreKey)
  refine reloc_congr (fun p => ?_) h3
  simp only [Nat.reduceAdd, sepConj_assoc]

theorem pack_sessionStructureOwn {block : BitVec 64 → Nat → SepProp} {recPtr : BitVec 64}
    {sd : ProtoSessionData} (hbnd : recPtr.toNat + 344 ≤ 2 ^ 64) (hver : sd.sessionVersion = 4#32) :
    (RustVecU8Own block recPtr .full sd.localIdentityPublic ∗
      SessionMid304Own block (recPtr + 0x18#64) .full sd ∗
      ptsToU32 (recPtr + 0x148#64) .full 4#32 ∗
      ptsToU32 (recPtr + 0x14c#64) .full sd.previousCounter ∗
      ptsToU32 (recPtr + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (recPtr + 0x154#64) .full sd.localRegistrationId) ⊢
    SessionStructureOwn block recPtr .full sd := by
  dsimp only [SessionStructureOwn, SessionMid304Own]
  rw [hver]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  exact pure_sepConj_intro_left hbnd Entails.rfl

/-- Freshly initialized empty `SessionStructure` slots at `spF + 0x940..0xa98` (`344` bytes)
produced by `+0x1ed0..+0x1f40` before jumping to `+0x2154`. -/
@[expose] def MdpEmptySessionSlotsOwn (spF : BitVec 64) : SepProp :=
  ptsToU64 (spF + 0x940#64) .full 0#64 ∗ ptsToU64 (spF + 0x948#64) .full 1#64 ∗
  ptsToU64 (spF + 0x950#64) .full 0#64 ∗ ptsToU64 (spF + 0x958#64) .full 0#64 ∗
  ptsToU64 (spF + 0x960#64) .full 1#64 ∗ ptsToU64 (spF + 0x968#64) .full 0#64 ∗
  ptsToU64 (spF + 0x970#64) .full 0#64 ∗ ptsToU64 (spF + 0x978#64) .full 1#64 ∗
  ptsToU64 (spF + 0x980#64) .full 0#64 ∗ ptsToU64 (spF + 0x988#64) .full 0#64 ∗
  ptsToU64 (spF + 0x990#64) .full 8#64 ∗ ptsToU64 (spF + 0x998#64) .full 0#64 ∗
  ptsToU64 (spF + 0x9a0#64) .full 0#64 ∗ ptsToU64 (spF + 0x9a8#64) .full 1#64 ∗
  ptsToU64 (spF + 0x9b0#64) .full 0#64 ∗ ptsToU64 (spF + 0x9b8#64) .full 0#64 ∗
  ptsToU64 (spF + 0x9c0#64) .full 1#64 ∗ ptsToU64 (spF + 0x9c8#64) .full 0#64 ∗
  ptsToU64 (spF + 0x9d0#64) .full vecNoneNicheWord ∗ ptsToUninit (spF + 0x9d8#64) 96 ∗
  ptsToU64 (spF + 0xa38#64) .full vecNoneNicheWord ∗ ptsToUninit (spF + 0xa40#64) 40 ∗
  ptsToU64 (spF + 0xa68#64) .full vecNoneNicheWord ∗ ptsToUninit (spF + 0xa70#64) 24 ∗
  ptsToU32 (spF + 0xa88#64) .full 0#32 ∗ ptsToU32 (spF + 0xa8c#64) .full 0#32 ∗
  ptsToU32 (spF + 0xa90#64) .full 0#32 ∗ ptsToU32 (spF + 0xa94#64) .full 0#32

private theorem encodeChainList_mem_bounds :
    ∀ {ch : ProtoChainData} {chs : List ProtoChainData},
      ch ∈ chs → (encodeChainRaw ch).length + 2 ≤ (encodeChainList chs).length
  | ch, hd :: tl, hmem => by
    simp only [List.mem_cons] at hmem
    unfold encodeChainList
    simp only [List.length_append]
    rcases hmem with rfl | htl
    · have hd_ge := encodeDelimited_len_ge 0x3a#8 (encodeChainRaw ch); omega
    · have ih := encodeChainList_mem_bounds htl; omega

theorem sessionArchive_field_bounds {sd : ProtoSessionData} (hb : SessionStructureArchiveBounded sd) :
    sd.localIdentityPublic.length ≤ 2 ^ 24 ∧
    sd.remoteIdentityPublic.length ≤ 2 ^ 24 ∧
    sd.rootKey.length ≤ 2 ^ 24 ∧
    (∀ ch, sd.senderChain = some ch → (encodeChainRaw ch).length ≤ 2 ^ 24) ∧
    (∀ ch ∈ sd.receiverChains, (encodeChainRaw ch).length ≤ 2 ^ 24) ∧
    sd.aliceBaseKey.length ≤ 2 ^ 24 ∧
    sd.pqRatchetState.length ≤ 2 ^ 24 := by
  have htot : (encodeSessionStructure sd).length ≤ 2 ^ 24 :=
    Nat.le_trans hb.2.2.2.2.2.2.2.2.2.2 (by decide)
  have h1 := encodeProto3Bytes_len_ge 0x12#8 sd.localIdentityPublic
  have h2 := encodeProto3Bytes_len_ge 0x1a#8 sd.remoteIdentityPublic
  have h3 := encodeProto3Bytes_len_ge 0x22#8 sd.rootKey
  have h4 := encodeProto3Bytes_len_ge 0x6a#8 sd.aliceBaseKey
  have h5 := encodeProto3Bytes_len_ge 0x7a#8 sd.pqRatchetState
  unfold encodeSessionStructure at htot
  simp only [List.length_append] at htot
  refine ⟨by omega, by omega, by omega, ?_, ?_, by omega, by omega⟩
  · intro ch hch
    have hd := encodeDelimited_len_ge 0x32#8 (encodeChainRaw ch)
    unfold encodeOptChain at htot
    simp only [hch] at htot
    omega
  · intro ch hmem
    have hd := encodeChainList_mem_bounds hmem
    omega

private theorem ofNat64_add_small_ne_zero {n k : Nat} (hn : n < 2 ^ 63) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 k ≠ 0#64 := by
  intro hz
  have ht := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n + k < 2 ^ 64)] at ht
  simp at ht; omega

private theorem u32_quad_ptsTo_eq (p : BitVec 64) (w0 w1 w2 w3 : BitVec 32) :
    (ptsToU32 p .full w0 ∗
      ptsToU32 (p + 4#64) .full w1 ∗
      ptsToU32 (p + 8#64) .full w2 ∗
      ptsToU32 (p + 12#64) .full w3) =
    ptsTo p .full (leBytes32 w0 ++ leBytes32 w1 ++ leBytes32 w2 ++ leBytes32 w3) := by
  dsimp only [ptsToU32]
  have h1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 w0) (bs2 := leBytes32 w1) (by simp)).symm
  rw [show (leBytes32 w0).length = 4 by simp] at h1
  have h2 := (ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes32 w0 ++ leBytes32 w1) (bs2 := leBytes32 w2) (by simp)).symm
  rw [show (leBytes32 w0 ++ leBytes32 w1).length = 8 by simp] at h2
  have h3 := (ptsTo_append (addr := p) (dq := .full)
    (bs1 := (leBytes32 w0 ++ leBytes32 w1) ++ leBytes32 w2) (bs2 := leBytes32 w3) (by simp)).symm
  rw [show ((leBytes32 w0 ++ leBytes32 w1) ++ leBytes32 w2).length = 12 by simp] at h3
  rw [← sepConj_assoc, h1, ← sepConj_assoc, h2, h3]

/-! ## 2. Exit & `5 × 320`-Byte `memcpy` Bounce (`+0x2148 -> +0x260c -> +0x1f80 -> +0x2070`) -/

private theorem simd_after_call {r0 r1 r2 r3 : MachineRegs}
    (h01 : SimdV10To15Eq r0 r1) (h23 : CalleeSavedPreserved r2 r3)
    (h12 : SimdV10To15Eq r1 r2 := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    SimdV10To15Eq r0 r3 :=
  simdV10To15Eq_step
    ⟨h12.1.trans h01.1, h12.2.1.trans h01.2.1, h12.2.2.1.trans h01.2.2.1,
     h12.2.2.2.1.trans h01.2.2.2.1, h12.2.2.2.2.1.trans h01.2.2.2.2.1,
     h12.2.2.2.2.2.trans h01.2.2.2.2.2⟩ h23

set_option maxHeartbeats 400000 in
/-- Steps `+0x2148` with `rest = []` (`cbz x8, +0x260c`) through `mdpPrevExitAtom` (`3 × memcpy 320`)
and `mdpPrev1f80Atom` (`2 × memcpy 320` + version-mismatch check `4#32 ≠ msgVer32`) to `+0x2070`. -/
theorem mdp_exit_and_bounce_at_2148 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs) (old_sd : ProtoSessionData)
    (msgVer32 : BitVec 32) (prevBuf endPtr : BitVec 64) (rem : Nat) (rb0 r : MachineRegs)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hver4 : old_sd.sessionVersion = 4#32) (hver_ne : msgVer32 ≠ 4#32)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hs : MdpMergeSavedRegs rb0 a prevBuf r)
    (hk : ∀ rOut : MachineRegs,
      rOut.sp = rb0.sp - 0xcf0#64 → rOut.x9 = msgVer32.zeroExtend 64 →
      rOut.x19 = a.futPtr → rOut.x20 = a.pollSretPtr → rOut.x24 = (rb0.sp - 0xcf0#64) + 0x940#64 →
      rOut.x25 = 0#64 → rOut.x26 = prevBuf → rOut.x28 = 1#64 → rOut.x29 = (rb0.sp - 0xcf0#64) + 0xc90#64 →
      SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2070#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
          ptsToU32 ((rb0.sp - 0xcf0#64) + 0xb8#64) .full msgVer32 ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0x570#64) 320 ∗ ptsToUninit ((rb0.sp - 0xcf0#64) + 0x6b0#64) 320 ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0x7f0#64) 320 ∗ ptsToUninit ((rb0.sp - 0xcf0#64) + 0x930#64) 16 ∗
          SessionStructureOwn m.Block ((rb0.sp - 0xcf0#64) + 0x940#64) .full old_sd ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0xbf8#64) 8 ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2148#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0xb8#64) .full msgVer32 ∗
        ptsToUninit (spF + 0x570#64) 320 ∗ ptsToUninit (spF + 0x6b0#64) 320 ∗ ptsToUninit (spF + 0x7f0#64) 320 ∗
        CliProstBufCursorOwn (spF + 0xbf8#64) (spF + 0x930#64) endPtr [] ∗
        RustVecU8Own m.Block (spF + 0x940#64) .full old_sd.localIdentityPublic ∗
        SessionMid304Own m.Block (spF + 0x958#64) .full old_sd ∗
        ptsToU32 (spF + 0xa88#64) .full 4#32 ∗ ptsToU32 (spF + 0xa8c#64) .full old_sd.previousCounter ∗
        ptsToU32 (spF + 0xa90#64) .full old_sd.remoteRegistrationId ∗
        ptsToU32 (spF + 0xa94#64) .full old_sd.localRegistrationId ∗ Frame) post := by
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h940_bd : (spF + 0x940#64).toNat + 344 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h958_bd : (spF + 0x958#64).toNat + 304 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
  refine reaches_with_mdpSub mdpPrevMergeCoreAtom 0x20fc 0x4c hpl hctx mdpPrevMergeCoreAtom_ok
    (by decide) (by sep_frame; exact Entails.rfl) fun hsubM _ => ?_
  have _ := hsubM
  have hsp_r := hs.1; have hx29_r := hs.2.2.2.2.2.2.2.2.2.2.1
  have hr0 : r = { r with sp := spF, x29 := spF + 0xc90#64 } := by
    cases r; dsimp only [spF] at hsp_r hx29_r ⊢; rw [hsp_r, hx29_r]
  rw [hr0]; dsimp only [spF, List.length_nil]
  sym_steps 3; sym_bind_regs r260c
  refine reaches_exit_sub pl ctx 0x260c#64 ?_
  sym_open_inv [RustVecU8Own] as ⟨ikCap, ikBuf, h940_24, hik_le, hik63, hik_ne, hik_bd⟩
  have hrel304 := reloc_sessionMid304 m.Block .full old_sd
    ((rb0.sp - 0xcf0#64) + 0x958#64) ((rb0.sp - 0xcf0#64) + 0x958#64) h958_bd
  sep_rw [hrel304]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun mid304 => ?_
  refine reaches_sep_pure_left fun hmid_len => ?_
  let u32s16 := leBytes32 4#32 ++ leBytes32 old_sd.previousCounter ++
    leBytes32 old_sd.remoteRegistrationId ++ leBytes32 old_sd.localRegistrationId
  have hu32_len : u32s16.length = 16 := by simp [u32s16]
  let tail320 := mid304 ++ u32s16
  have h320_len : tail320.length = 320 := by dsimp only [tail320]; rw [List.length_append]; omega
  have hu32_quad := u32_quad_ptsTo_eq ((rb0.sp - 0xcf0#64) + 0xa88#64)
    4#32 old_sd.previousCounter old_sd.remoteRegistrationId old_sd.localRegistrationId
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hu32_quad
  have hmerge320 :
      (ptsTo ((rb0.sp - 0xcf0#64) + 0x958#64) .full mid304 ∗
        ptsTo ((rb0.sp - 0xcf0#64) + 0xa88#64) .full u32s16) =
      ptsTo ((rb0.sp - 0xcf0#64) + 0x958#64) .full tail320 := by
    have ha := (ptsTo_append (addr := (rb0.sp - 0xcf0#64) + 0x958#64) (dq := .full)
      (bs1 := mid304) (bs2 := u32s16) (by omega)).symm
    rwa [hmid_len, show ((rb0.sp - 0xcf0#64) + 0x958#64) + 304#64 =
      (rb0.sp - 0xcf0#64) + 0xa88#64 by bv_omega] at ha
  sep_rw [Entails.of_eq hu32_quad]
  sep_rw [Entails.of_eq hmerge320]
  refine reaches_with_mdpSub mdpPrevExitAtom 0x260c 0 hpl hctx mdpPrevExitAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsubE hvenE => ?_
  have _ := hsubE
  have _ := hvenE mdpPrevExitAtom.id 0x18
  have _ := hvenE mdpPrevExitAtom.id 0x30
  have _ := hvenE mdpPrevExitAtom.id 0x40
  have hx24_r := hs.2.2.2.2.2.1
  have hr260c : r260c = { r260c with sp := rb0.sp - 0xcf0#64, x24 := (rb0.sp - 0xcf0#64) + 0x940#64 } := by
    cases r; dsimp only [r260c] at hx24_r ⊢; rw [hx24_r]
  rw [hr260c]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 6
  have hb_958 : ((rb0.sp - 0xcf0#64) + 0x958#64).toNat + 320 ≤ 2 ^ 64 := by bv_omega
  have hb_7f0 : ((rb0.sp - 0xcf0#64) + 0x7f0#64).toNat + 320 ≤ 2 ^ 64 := by bv_omega
  have hb_6b0 : ((rb0.sp - 0xcf0#64) + 0x6b0#64).toNat + 320 ≤ 2 ^ 64 := by bv_omega
  have hb_570 : ((rb0.sp - 0xcf0#64) + 0x570#64).toNat + 320 ≤ 2 ^ 64 := by bv_omega
  sym_call (liftMdpSymOk mdpPrevExitAtom 0x260c (hrm_memcpy_uninit_ok .full tail320 hpl hctx))
  have hcs1 : CalleeSavedPreserved _ _ := ‹_›
  sym_open_inv as ⟨_⟩
  refine reaches_forget_ptsTo ((rb0.sp - 0xcf0#64) + 0x958#64) 320
    (by sep_frame; exact Entails.rfl) h320_len ?_
  have hne1 := ofNat64_add_small_ne_zero hik63 (k := 1) (by decide) (by decide)
  have hne2 := ofNat64_add_small_ne_zero hik63 (k := 2) (by decide) (by decide)
  sym_steps 1; sym_branch hcmn1
  · exfalso
    exact hne1 (eq_of_beq hcmn1)
  · sym_steps 3
    sym_call (liftMdpSymOk mdpPrevExitAtom 0x260c (hrm_memcpy_uninit_ok .full tail320 hpl hctx))
    have hcs2 : CalleeSavedPreserved _ _ := ‹_›
    sym_open_inv as ⟨_⟩
    refine reaches_forget_ptsTo ((rb0.sp - 0xcf0#64) + 0x7f0#64) 320
      (by sep_frame; exact Entails.rfl) h320_len ?_
    sym_steps 3
    sym_call (liftMdpSymOk mdpPrevExitAtom 0x260c (hrm_memcpy_uninit_ok .full tail320 hpl hctx))
    have hcs3 : CalleeSavedPreserved _ _ := ‹_›
    sym_open_inv as ⟨_⟩
    refine reaches_forget_ptsTo ((rb0.sp - 0xcf0#64) + 0x6b0#64) 320
      (by sep_frame; exact Entails.rfl) h320_len ?_
    sym_steps 1; sym_branch hcmn2
    · sym_bind_regs r1f80
      refine reaches_exit_sub pl ctx 0x1f80#64
        (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
      refine reaches_with_mdpSub mdpPrev1f80Atom 0x1f80 0 hpl hctx mdpPrev1f80Atom_ok rfl
        (by sep_frame; exact Entails.rfl) fun hsubF hvenF => ?_
      have _ := hsubF
      have _ := hvenF mdpPrev1f80Atom.id 0x0c
      have _ := hvenF mdpPrev1f80Atom.id 0x20
      have hx25_r := hs.2.2.2.2.2.2.1
      have hsimd_f : SimdV10To15Eq rb0 r1f80 :=
        simdV10To15Eq_upd
          (simd_after_call (simd_after_call (simd_after_call hs.2.2.2.2.2.2.2.2.2.2.2 hcs1) hcs2) hcs3)
      have hr1f80 : r1f80 = { r1f80 with x25 := 0#64 } := by
        cases r; dsimp only [r1f80, r260c] at hx25_r ⊢; rw [hx25_r]
      rw [hr1f80]
      sym_steps 3
      sym_call (liftMdpSymOk mdpPrev1f80Atom 0x1f80 (hrm_memcpy_uninit_ok .full tail320 hpl hctx))
      have hcs4 : CalleeSavedPreserved _ _ := ‹_›
      sym_open_inv as ⟨_⟩
      refine reaches_forget_ptsTo ((rb0.sp - 0xcf0#64) + 0x570#64) 320
        (by sep_frame; exact Entails.rfl) h320_len ?_
      sym_steps 4
      sym_call (liftMdpSymOk mdpPrev1f80Atom 0x1f80 (hrm_memcpy_uninit_ok .full tail320 hpl hctx))
      have hcs5 : CalleeSavedPreserved _ _ := ‹_›
      sym_open_inv as ⟨_⟩
      refine reaches_forget_ptsTo ((rb0.sp - 0xcf0#64) + 0x7f0#64) 320
        (by sep_frame; exact Entails.rfl) h320_len ?_
      sep_rw [Entails.of_eq hmerge320.symm]
      sep_rw [Entails.of_eq hu32_quad.symm]
      dsimp only [ptsToU32]
      sym_steps 9
      sym_branch hbne_ver
      · sym_bind_regs rOut
        refine reaches_exit_sub pl ctx 0x2070#64
          (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
        refine reaches_forget_ptsTo ((rb0.sp - 0xcf0#64) + 0x930#64) 8
          (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo ((rb0.sp - 0xcf0#64) + 0x938#64) 8
          (by sep_frame; exact Entails.rfl) rfl ?_
        refine reaches_merge_uninit ((rb0.sp - 0xcf0#64) + 0x930#64) 8 8 (by decide)
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo ((rb0.sp - 0xcf0#64) + 0xbf8#64) 8
          (by sep_frame; exact Entails.rfl) rfl ?_
        have hsimd_o : SimdV10To15Eq rb0 rOut :=
          simdV10To15Eq_upd (simd_after_call (simd_after_call hsimd_f hcs4) hcs5)
        have hpack_ik :
            (ptsTo ((rb0.sp - 0xcf0#64) + 0x940#64) .full (leBytes64 (BitVec.ofNat 64 ikCap)) ∗
              ptsTo ((rb0.sp - 0xcf0#64) + 0x948#64) .full (leBytes64 ikBuf) ∗
              ptsTo ((rb0.sp - 0xcf0#64) + 0x950#64) .full
                (leBytes64 (BitVec.ofNat 64 old_sd.localIdentityPublic.length)) ∗
              (if ikCap = 0 then emp
               else ptsTo ikBuf .full old_sd.localIdentityPublic ∗
                 (if True then
                   ptsToUninit (ikBuf + BitVec.ofNat 64 old_sd.localIdentityPublic.length)
                     (ikCap - old_sd.localIdentityPublic.length) ∗ m.Block ikBuf ikCap
                  else emp))) ⊢
            RustVecU8Own m.Block ((rb0.sp - 0xcf0#64) + 0x940#64) .full old_sd.localIdentityPublic := by
          unfold RustVecU8Own; dsimp only [ptsToU64]
          refine Entails.trans ?_ (sepExists_intro _ ikCap)
          refine Entails.trans ?_ (sepExists_intro _ ikBuf)
          simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
          exact pure_sepConj_intro_left ⟨h940_24, hik_le, hik63, hik_ne, hik_bd⟩ Entails.rfl
        sep_rw [hpack_ik]
        sep_rw [sepImp_mp (ptsTo ((rb0.sp - 0xcf0#64) + 0x958#64) .full mid304)
          (SessionMid304Own m.Block ((rb0.sp - 0xcf0#64) + 0x958#64) .full old_sd)]
        have hss := pack_sessionStructureOwn (block := m.Block) h940_bd hver4
        dsimp only [spF] at hss
        simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU32] at hss
        sep_rw [hss]
        refine Reaches.mono_pre ?_
          (hk rOut rfl rfl hs.2.1 hs.2.2.1 rfl rfl hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.1 rfl hsimd_o)
        dsimp only [ptsToU32]; sep_frame
      · exfalso
        simp only [bne_eq_false_iff_eq] at hbne_ver
        exact hver_ne hbne_ver.symm
    · exfalso
      simp only [bne_eq_false_iff_eq] at hcmn2
      exact hne2 hcmn2

/-! ## 3. Full 11-Field Archived `SessionStructure` Decode (`+0x2154 -> +0x2070`) -/

private theorem encodeSessionStructure_split {old_sd : ProtoSessionData}
    (hver4 : old_sd.sessionVersion = 4#32)
    (hppk : old_sd.pendingPreKey = none) (hpk : old_sd.pendingKyberPreKey = none) :
    encodeSessionStructure old_sd =
      encodeProto3U32 0x08#8 4#32 ++ (encodeProto3Bytes 0x12#8 old_sd.localIdentityPublic ++
        (encodeProto3Bytes 0x1a#8 old_sd.remoteIdentityPublic ++ (encodeProto3Bytes 0x22#8 old_sd.rootKey ++
          (encodeProto3U32 0x28#8 old_sd.previousCounter ++ (encodeOptChain old_sd.senderChain ++
            (encodeChainList old_sd.receiverChains ++ (encodeProto3U32 0x50#8 old_sd.remoteRegistrationId ++
              (encodeProto3U32 0x58#8 old_sd.localRegistrationId ++
                (encodeProto3Bytes 0x6a#8 old_sd.aliceBaseKey ++
                  (encodeProto3Bytes 0x7a#8 old_sd.pqRatchetState ++ [])))))))))) := by
  unfold encodeSessionStructure HandshakeDecryptPrekeyPrev0.encodeOptPendingPreKey
    HandshakeDecryptPrekeyPrev0.encodeOptPendingKyber
  rw [hver4, hppk, hpk]; simp only [List.append_assoc, List.append_nil]

attribute [local irreducible] encodeProto3U32 encodeProto3Bytes encodeOptChain encodeChainList

private theorem mdp_prep_empty_slots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (old_sd : ProtoSessionData) (pc spF : BitVec 64)
    (Frame : SepProp) (post : BitVec 64 → SepProp) (hf_bd : spF.toNat + 0xc90 ≤ 2 ^ 64)
    (hppk : old_sd.pendingPreKey = none) (hpk : old_sd.pendingKyberPreKey = none)
    (hk : Reaches onExit pc
      (ptsToU64 (spF + 0x940#64) .full 0#64 ∗ ptsToU64 (spF + 0x948#64) .full 1#64 ∗
        ptsToU64 (spF + 0x950#64) .full 0#64 ∗ ptsToU64 (spF + 0x958#64) .full 0#64 ∗
        ptsToU64 (spF + 0x960#64) .full 1#64 ∗ ptsToU64 (spF + 0x968#64) .full 0#64 ∗
        ptsToU64 (spF + 0x970#64) .full 0#64 ∗ ptsToU64 (spF + 0x978#64) .full 1#64 ∗
        ptsToU64 (spF + 0x980#64) .full 0#64 ∗ VecProtoChainOwn m.Block (spF + 0x988#64) .full [] ∗
        ptsToU64 (spF + 0x9a0#64) .full 0#64 ∗ ptsToU64 (spF + 0x9a8#64) .full 1#64 ∗
        ptsToU64 (spF + 0x9b0#64) .full 0#64 ∗ ptsToU64 (spF + 0x9b8#64) .full 0#64 ∗
        ptsToU64 (spF + 0x9c0#64) .full 1#64 ∗ ptsToU64 (spF + 0x9c8#64) .full 0#64 ∗
        ptsToU64 (spF + 0x9d0#64) .full vecNoneNicheWord ∗ ptsToUninit (spF + 0x9d8#64) 96 ∗
        OptPendingPreKeyOwn m.Block (spF + 0xa38#64) .full old_sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (spF + 0xa68#64) .full old_sd.pendingKyberPreKey ∗
        ptsToU32 (spF + 0xa88#64) .full 0#32 ∗ ptsToU32 (spF + 0xa8c#64) .full 0#32 ∗
        ptsToU32 (spF + 0xa90#64) .full 0#32 ∗ ptsToU32 (spF + 0xa94#64) .full 0#32 ∗ Frame) post) :
    Reaches onExit pc (MdpEmptySessionSlotsOwn spF ∗ Frame) post := by
  dsimp only [MdpEmptySessionSlotsOwn]
  have h988_24 : (spF + 0x988#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have ha38_48 : (spF + 0xa38#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have ha68_32 : (spF + 0xa68#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hpack_rc := pack_empty_vec_chain (block := m.Block) (hdrPtr := spF + 0x988#64) (bufPtr := 8#64)
    h988_24 (by decide) (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_rc; sep_rw [hpack_rc]
  refine reaches_mat_uninit (spF + 0xa40#64) 40 (by sep_frame; exact Entails.rfl) fun tailPpk htPpk => ?_
  refine reaches_mat_uninit (spF + 0xa70#64) 24 (by sep_frame; exact Entails.rfl) fun tailPk htPk => ?_
  have hpack_ppk : (ptsToU64 (spF + 0xa38#64) .full vecNoneNicheWord ∗ ptsTo (spF + 0xa40#64) .full tailPpk) ⊢
      OptPendingPreKeyOwn m.Block (spF + 0xa38#64) .full old_sd.pendingPreKey := by
    rw [hppk]; unfold OptPendingPreKeyOwn; refine Entails.trans ?_ (sepExists_intro _ tailPpk)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ha38_48 ⊢
    exact pure_sepConj_intro_left ⟨ha38_48, htPpk⟩ Entails.rfl
  have hpack_pk : (ptsToU64 (spF + 0xa68#64) .full vecNoneNicheWord ∗ ptsTo (spF + 0xa70#64) .full tailPk) ⊢
      OptPendingKyberOwn m.Block (spF + 0xa68#64) .full old_sd.pendingKyberPreKey := by
    rw [hpk]; unfold OptPendingKyberOwn; refine Entails.trans ?_ (sepExists_intro _ tailPk)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ha68_32 ⊢
    exact pure_sepConj_intro_left ⟨ha68_32, htPk⟩ Entails.rfl
  sep_rw [hpack_ppk]; sep_rw [hpack_pk]
  exact Reaches.mono_pre (by sep_frame) hk

private theorem tail_lt_pow62 {f t : List (BitVec 8)} (h : (f ++ t).length < 2 ^ 62) :
    t.length < 2 ^ 62 := by
  rw [List.length_append] at h; omega

private theorem add_ofNat_toNat_le (q : BitVec 64) (k n : Nat)
    (h : q.toNat + (k + n) ≤ 2 ^ 64) :
    (q + BitVec.ofNat 64 k).toNat + n ≤ 2 ^ 64 := by
  have h1 : (BitVec.ofNat 64 k).toNat ≤ k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_le k _
  have h2 : (q + BitVec.ofNat 64 k).toNat ≤ q.toNat + (BitVec.ofNat 64 k).toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_le _ _
  omega

private theorem recomb_ptsTo_cons {p : BitVec 64} {dq : Dfrac} {f t : List (BitVec 8)}
    (hd : p.toNat + (f.length + t.length) ≤ 2 ^ 64) :
    (p + BitVec.ofNat 64 f.length).toNat + t.length ≤ 2 ^ 64 ∧
      (ptsTo p dq f ∗ ptsTo (p + BitVec.ofNat 64 f.length) dq t) = ptsTo p dq (f ++ t) :=
  ⟨add_ofNat_toNat_le p f.length t.length hd,
   (ptsTo_append (addr := p) (dq := dq) (bs1 := f) (bs2 := t) (by omega)).symm⟩

private theorem recomb_ptsTo_11 (p0 : BitVec 64) (dq : Dfrac)
    (f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 : List (BitVec 8))
    (hd : p0.toNat +
      (f1 ++ (f2 ++ (f3 ++ (f4 ++ (f5 ++ (f6 ++ (f7 ++ (f8 ++ (f9 ++ (f10 ++ (f11 ++ []))))))))))).length ≤ 2 ^ 64) :
    let p1 := p0 + BitVec.ofNat 64 f1.length; let p2 := p1 + BitVec.ofNat 64 f2.length
    let p3 := p2 + BitVec.ofNat 64 f3.length; let p4 := p3 + BitVec.ofNat 64 f4.length
    let p5 := p4 + BitVec.ofNat 64 f5.length; let p6 := p5 + BitVec.ofNat 64 f6.length
    let p7 := p6 + BitVec.ofNat 64 f7.length; let p8 := p7 + BitVec.ofNat 64 f8.length
    let p9 := p8 + BitVec.ofNat 64 f9.length; let p10 := p9 + BitVec.ofNat 64 f10.length
    (ptsTo p0 dq f1 ∗ ptsTo p1 dq f2 ∗ ptsTo p2 dq f3 ∗ ptsTo p3 dq f4 ∗
      ptsTo p4 dq f5 ∗ ptsTo p5 dq f6 ∗ ptsTo p6 dq f7 ∗ ptsTo p7 dq f8 ∗
      ptsTo p8 dq f9 ∗ ptsTo p9 dq f10 ∗ ptsTo p10 dq f11) =
    ptsTo p0 dq (f1 ++ (f2 ++ (f3 ++ (f4 ++ (f5 ++ (f6 ++ (f7 ++ (f8 ++ (f9 ++ (f10 ++ (f11 ++ []))))))))))) := by
  intro p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  rw [List.length_append] at hd; obtain ⟨hd, c1⟩ := recomb_ptsTo_cons (dq := dq) hd
  rw [List.length_append] at hd; obtain ⟨hd, c2⟩ := recomb_ptsTo_cons (dq := dq) hd
  rw [List.length_append] at hd; obtain ⟨hd, c3⟩ := recomb_ptsTo_cons (dq := dq) hd
  rw [List.length_append] at hd; obtain ⟨hd, c4⟩ := recomb_ptsTo_cons (dq := dq) hd
  rw [List.length_append] at hd; obtain ⟨hd, c5⟩ := recomb_ptsTo_cons (dq := dq) hd
  rw [List.length_append] at hd; obtain ⟨hd, c6⟩ := recomb_ptsTo_cons (dq := dq) hd
  rw [List.length_append] at hd; obtain ⟨hd, c7⟩ := recomb_ptsTo_cons (dq := dq) hd
  rw [List.length_append] at hd; obtain ⟨hd, c8⟩ := recomb_ptsTo_cons (dq := dq) hd
  rw [List.length_append] at hd; obtain ⟨hd, c9⟩ := recomb_ptsTo_cons (dq := dq) hd
  rw [List.length_append] at hd; obtain ⟨_, c10⟩ := recomb_ptsTo_cons (dq := dq) hd
  have c11 : ptsTo p10 dq f11 = ptsTo p10 dq (f11 ++ []) := by rw [List.append_nil]
  dsimp only [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] at c11 ⊢
  rw [c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]

set_option maxHeartbeats 400000 in
private theorem mdp_decode_fields_1_to_6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m) (pops : CliProtocolModelOps) (a : MdpArgs)
    (old_sd : ProtoSessionData) (tail : List (BitVec 8)) (prevBuf dataPtr : BitVec 64) (dq : Dfrac)
    (rem pa sa : Nat) (rb0 r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : 240 + chainMergeSubStack m pops ≤ rem)
    (hb_ik : old_sd.localIdentityPublic.length ≤ 2 ^ 24) (hb_rik : old_sd.remoteIdentityPublic.length ≤ 2 ^ 24)
    (hb_rk : old_sd.rootKey.length ≤ 2 ^ 24)
    (hb_sc : ∀ ch, old_sd.senderChain = some ch → (encodeChainRaw ch).length ≤ 2 ^ 24)
    (hsc_b : ∀ ch, old_sd.senderChain = some ch → ProtoChainSmall64Bounded ch)
    (hl1 : (encodeProto3U32 0x08#8 4#32 ++ (encodeProto3Bytes 0x12#8 old_sd.localIdentityPublic ++
      (encodeProto3Bytes 0x1a#8 old_sd.remoteIdentityPublic ++ (encodeProto3Bytes 0x22#8 old_sd.rootKey ++
      (encodeProto3U32 0x28#8 old_sd.previousCounter ++ (encodeOptChain old_sd.senderChain ++ tail)))))).length < 2 ^ 62)
    (hpa : mallocPhysCost 72 + proto3BytesDecodePhys old_sd.localIdentityPublic +
      proto3BytesDecodePhys old_sd.remoteIdentityPublic + proto3BytesDecodePhys old_sd.rootKey +
      optChainDecodePhys pops old_sd.senderChain ≤ pa)
    (hsa : mallocSlotsCost 72 + proto3BytesDecodeSlots old_sd.localIdentityPublic +
      proto3BytesDecodeSlots old_sd.remoteIdentityPublic + proto3BytesDecodeSlots old_sd.rootKey +
      optChainDecodeSlots pops old_sd.senderChain ≤ sa)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl)
    (hwire : ProtocolExtWire onExit pl ctx m) {abortPre : SepProp} (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hs : MdpMergeSavedRegs rb0 a prevBuf r)
    (hk : ∀ (r6 : MachineRegs) (pa6 sa6 : Nat),
      let f1 := encodeProto3U32 0x08#8 4#32; let f2 := encodeProto3Bytes 0x12#8 old_sd.localIdentityPublic
      let f3 := encodeProto3Bytes 0x1a#8 old_sd.remoteIdentityPublic; let f4 := encodeProto3Bytes 0x22#8 old_sd.rootKey
      let f5 := encodeProto3U32 0x28#8 old_sd.previousCounter; let f6 := encodeOptChain old_sd.senderChain
      let p1 := dataPtr + BitVec.ofNat 64 f1.length; let p2 := p1 + BitVec.ofNat 64 f2.length
      let p3 := p2 + BitVec.ofNat 64 f3.length; let p4 := p3 + BitVec.ofNat 64 f4.length
      let p5 := p4 + BitVec.ofNat 64 f5.length; let p6 := p5 + BitVec.ofNat 64 f6.length
      MdpMergeSavedRegs rb0 a prevBuf r6 →
      pa - proto3BytesDecodePhys old_sd.localIdentityPublic - proto3BytesDecodePhys old_sd.remoteIdentityPublic -
        proto3BytesDecodePhys old_sd.rootKey - optChainDecodePhys pops old_sd.senderChain ≤ pa6 →
      sa - proto3BytesDecodeSlots old_sd.localIdentityPublic - proto3BytesDecodeSlots old_sd.remoteIdentityPublic -
        proto3BytesDecodeSlots old_sd.rootKey - optChainDecodeSlots pops old_sd.senderChain ≤ sa6 →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2148#64)
        (ctx ∗ regsOwn r6 ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
          ptsToU128 ((rb0.sp - 0xcf0#64) + 0xd0#64) .full cst16Off20Val ∗
          RustVecU8Own m.Block ((rb0.sp - 0xcf0#64) + 0x940#64) .full old_sd.localIdentityPublic ∗
          RustVecU8Own m.Block ((rb0.sp - 0xcf0#64) + 0x958#64) .full old_sd.remoteIdentityPublic ∗
          RustVecU8Own m.Block ((rb0.sp - 0xcf0#64) + 0x970#64) .full old_sd.rootKey ∗
          OptProtoChainOwn m.Block ((rb0.sp - 0xcf0#64) + 0x9d0#64) .full old_sd.senderChain ∗
          ptsToU32 ((rb0.sp - 0xcf0#64) + 0xa88#64) .full 4#32 ∗
          ptsToU32 ((rb0.sp - 0xcf0#64) + 0xa8c#64) .full old_sd.previousCounter ∗
          CliProstBufCursorOwn ((rb0.sp - 0xcf0#64) + 0xbf8#64) ((rb0.sp - 0xcf0#64) + 0x930#64) p6 tail ∗
          ptsTo p6 dq tail ∗ m.Heap pa6 sa6 ∗
          (ptsTo p5 dq f6 ∗ ptsTo p4 dq f5 ∗ ptsTo p3 dq f4 ∗
            ptsTo p2 dq f3 ∗ ptsTo p1 dq f2 ∗ ptsTo dataPtr dq f1 ∗ Frame)) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2154#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
        ptsToU128 (spF + 0xd0#64) .full cst16Off20Val ∗
        ptsToU64 (spF + 0x940#64) .full 0#64 ∗ ptsToU64 (spF + 0x948#64) .full 1#64 ∗
        ptsToU64 (spF + 0x950#64) .full 0#64 ∗ ptsToU64 (spF + 0x958#64) .full 0#64 ∗
        ptsToU64 (spF + 0x960#64) .full 1#64 ∗ ptsToU64 (spF + 0x968#64) .full 0#64 ∗
        ptsToU64 (spF + 0x970#64) .full 0#64 ∗ ptsToU64 (spF + 0x978#64) .full 1#64 ∗
        ptsToU64 (spF + 0x980#64) .full 0#64 ∗ ptsToU64 (spF + 0x9d0#64) .full vecNoneNicheWord ∗
        ptsToUninit (spF + 0x9d8#64) 96 ∗ ptsToU32 (spF + 0xa88#64) .full 0#32 ∗
        ptsToU32 (spF + 0xa8c#64) .full 0#32 ∗
        CliProstBufCursorOwn (spF + 0xbf8#64) (spF + 0x930#64) dataPtr
          (encodeProto3U32 0x08#8 4#32 ++ (encodeProto3Bytes 0x12#8 old_sd.localIdentityPublic ++
            (encodeProto3Bytes 0x1a#8 old_sd.remoteIdentityPublic ++ (encodeProto3Bytes 0x22#8 old_sd.rootKey ++
            (encodeProto3U32 0x28#8 old_sd.previousCounter ++ (encodeOptChain old_sd.senderChain ++ tail)))))) ∗
        ptsTo dataPtr dq
          (encodeProto3U32 0x08#8 4#32 ++ (encodeProto3Bytes 0x12#8 old_sd.localIdentityPublic ++
            (encodeProto3Bytes 0x1a#8 old_sd.remoteIdentityPublic ++ (encodeProto3Bytes 0x22#8 old_sd.rootKey ++
            (encodeProto3U32 0x28#8 old_sd.previousCounter ++ (encodeOptChain old_sd.senderChain ++ tail)))))) ∗
        m.Heap pa sa ∗ Frame) post := by
  intro spF
  let f1 := encodeProto3U32 0x08#8 4#32; let f2 := encodeProto3Bytes 0x12#8 old_sd.localIdentityPublic
  let f3 := encodeProto3Bytes 0x1a#8 old_sd.remoteIdentityPublic; let f4 := encodeProto3Bytes 0x22#8 old_sd.rootKey
  let f5 := encodeProto3U32 0x28#8 old_sd.previousCounter
  let p1 := dataPtr + BitVec.ofNat 64 f1.length; let p2 := p1 + BitVec.ofNat 64 f2.length
  let p3 := p2 + BitVec.ofNat 64 f3.length; let p4 := p3 + BitVec.ofNat 64 f4.length
  let p5 := p4 + BitVec.ofNat 64 f5.length
  have hl1' := hl1; simp only [List.length_append] at hl1'
  refine Reaches.mono_pre (by dsimp only [spF]; sep_frame; exact Entails.rfl) <|
    ss_step_ver_at_2154 m pops a prevBuf dataPtr dq _ rem pa sa rb0 r _ post
      hsp0 hf_le hrem hl1 (by omega) (by omega) hpl hctx hwire hslow hs fun r1 hs1 => ?_
  refine Reaches.mono_pre (by dsimp only [SsBytesTag.spOff]; sep_frame; exact Entails.rfl) <|
    ss_step_bytes_at_2148 m pops a .localIk old_sd.localIdentityPublic _ prevBuf p1 dq
      rem pa sa rb0 r1 _ post hsp0 hf_le hrem hb_ik (by dsimp only [SsBytesTag.tagByte]; simp only [List.length_append]; omega)
      (by omega) (by omega) hpl hctx hrt_ctx hm hrt hwire hslow hs1 fun r2 hs2 => ?_
  refine Reaches.mono_pre (by dsimp only [SsBytesTag.spOff]; sep_frame; exact Entails.rfl) <|
    ss_step_bytes_at_2148 m pops a .remoteIk old_sd.remoteIdentityPublic _ prevBuf p2 dq
      rem _ _ rb0 r2 _ post hsp0 hf_le hrem hb_rik (by dsimp only [SsBytesTag.tagByte]; simp only [List.length_append]; omega)
      (by omega) (by omega) hpl hctx hrt_ctx hm hrt hwire hslow hs2 fun r3 hs3 => ?_
  refine Reaches.mono_pre (by dsimp only [SsBytesTag.spOff]; sep_frame; exact Entails.rfl) <|
    ss_step_bytes_at_2148 m pops a .rootKey old_sd.rootKey _ prevBuf p3 dq
      rem _ _ rb0 r3 _ post hsp0 hf_le hrem hb_rk (by dsimp only [SsBytesTag.tagByte]; simp only [List.length_append]; omega)
      (by omega) (by omega) hpl hctx hrt_ctx hm hrt hwire hslow hs3 fun r4 hs4 => ?_
  refine Reaches.mono_pre (by dsimp only [SsU32Tag.spOff]; sep_frame; exact Entails.rfl) <|
    ss_step_u32_at_2148 m pops a .prevCtr old_sd.previousCounter prevBuf p4 dq _
      rem _ _ rb0 r4 _ post hsp0 hf_le hrem (by dsimp only [SsU32Tag.tagByte]; simp only [List.length_append]; omega)
      (by omega) (by omega) hpl hctx hwire hslow hs4 fun r5 hs5 => ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ss_step_opt_chain_at_2148 m hpool pops a old_sd.senderChain tail prevBuf p5 dq
      rem _ _ rb0 r5 _ post hsp0 hf_le hrem hb_sc hsc_b (by simp only [List.length_append]; omega)
      (by omega) (by omega) hpl hctx hrt_ctx hm hrt pext hslow hs5 fun r6 pa6 sa6 hs6 hpa6 hsa6 =>
        Reaches.mono_pre (by sep_frame) (hk r6 pa6 sa6 hs6 (by omega) (by omega))

set_option maxHeartbeats 400000 in
/-- Decodes a full canonical `encodeSessionStructure old_sd` (`old_sd.sessionVersion = 4#32`,
`SessionStructureArchiveBounded old_sd`, `msgVer32 ≠ 4#32`) from `+0x2154` through `+0x2070`. -/
theorem mdp_decode_old_session_at_2154 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m) (pops : CliProtocolModelOps) (a : MdpArgs)
    (old_sd : ProtoSessionData) (msgVer32 : BitVec 32) (prevBuf dataPtr : BitVec 64) (dq : Dfrac)
    (rem pa sa : Nat) (rb0 r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : 240 + chainMergeSubStack m pops ≤ rem)
    (hver4 : old_sd.sessionVersion = 4#32) (harch : SessionStructureArchiveBounded old_sd) (hver_ne : msgVer32 ≠ 4#32)
    (hpa : sessionDecodePhys pops old_sd ≤ pa) (hsa : sessionDecodeSlots pops old_sd ≤ sa)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl)
    (hwire : ProtocolExtWire onExit pl ctx m) {abortPre : SepProp} (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hs : MdpMergeSavedRegs rb0 a prevBuf r)
    (hk : ∀ (rOut : MachineRegs) (pa' sa' : Nat),
      rOut.sp = rb0.sp - 0xcf0#64 → rOut.x9 = msgVer32.zeroExtend 64 →
      rOut.x19 = a.futPtr → rOut.x20 = a.pollSretPtr → rOut.x24 = (rb0.sp - 0xcf0#64) + 0x940#64 →
      rOut.x25 = 0#64 → rOut.x26 = prevBuf → rOut.x28 = 1#64 → rOut.x29 = (rb0.sp - 0xcf0#64) + 0xc90#64 →
      SimdV10To15Eq rb0 rOut →
      pa - sessionDecodePhys pops old_sd ≤ pa' → sa - sessionDecodeSlots pops old_sd ≤ sa' →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2070#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow (rb0.sp - 0xcf0#64) rem ∗
          ptsToU128 ((rb0.sp - 0xcf0#64) + 0xd0#64) .full cst16Off20Val ∗
          ptsToU32 ((rb0.sp - 0xcf0#64) + 0xb8#64) .full msgVer32 ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0x570#64) 320 ∗ ptsToUninit ((rb0.sp - 0xcf0#64) + 0x6b0#64) 320 ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0x7f0#64) 320 ∗ ptsToUninit ((rb0.sp - 0xcf0#64) + 0x930#64) 16 ∗
          SessionStructureOwn m.Block ((rb0.sp - 0xcf0#64) + 0x940#64) .full old_sd ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0xaa0#64) 104 ∗ ptsToUninit ((rb0.sp - 0xcf0#64) + 0xbf8#64) 8 ∗
          ptsToUninit ((rb0.sp - 0xcf0#64) + 0xc00#64) 104 ∗
          ptsTo dataPtr dq (encodeSessionStructure old_sd) ∗ m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2154#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToU128 (spF + 0xd0#64) .full cst16Off20Val ∗
        ptsToU32 (spF + 0xb8#64) .full msgVer32 ∗
        ptsToUninit (spF + 0x570#64) 320 ∗ ptsToUninit (spF + 0x6b0#64) 320 ∗ ptsToUninit (spF + 0x7f0#64) 320 ∗
        MdpEmptySessionSlotsOwn spF ∗ ptsToUninit (spF + 0xaa0#64) 104 ∗ ptsToUninit (spF + 0xc00#64) 104 ∗
        CliProstBufCursorOwn (spF + 0xbf8#64) (spF + 0x930#64) dataPtr (encodeSessionStructure old_sd) ∗
        ptsTo dataPtr dq (encodeSessionStructure old_sd) ∗ m.Heap pa sa ∗ Frame) post := by
  intro spF
  refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun _ _ hdata_bd => ?_
  obtain ⟨hb_ik, hb_rik, hb_rk, hb_sc, hb_rc, hb_abk, hb_pq⟩ := sessionArchive_field_bounds harch
  obtain ⟨hppk, hpk, _, _, _, _, _, hrc5, hsc_b, hrc_b, htot21⟩ := harch
  have htot24 : (encodeSessionStructure old_sd).length ≤ 2 ^ 24 := Nat.le_trans htot21 (by decide)
  have hrc64 : old_sd.receiverChains.length ≤ 64 := Nat.le_trans hrc5 (by decide)
  dsimp only [sessionDecodePhys, sessionDecodeSlots] at hpa hsa
  refine Reaches.mono_pre (by sep_frame; with_reducible exact Entails.rfl) <|
    mdp_prep_empty_slots m old_sd _ spF _ post (by dsimp only [spF]; bv_omega) hppk hpk ?_
  let f1 := encodeProto3U32 0x08#8 4#32; let f2 := encodeProto3Bytes 0x12#8 old_sd.localIdentityPublic
  let f3 := encodeProto3Bytes 0x1a#8 old_sd.remoteIdentityPublic; let f4 := encodeProto3Bytes 0x22#8 old_sd.rootKey
  let f5 := encodeProto3U32 0x28#8 old_sd.previousCounter; let f6 := encodeOptChain old_sd.senderChain
  let f7 := encodeChainList old_sd.receiverChains; let f8 := encodeProto3U32 0x50#8 old_sd.remoteRegistrationId
  let f9 := encodeProto3U32 0x58#8 old_sd.localRegistrationId; let f10 := encodeProto3Bytes 0x6a#8 old_sd.aliceBaseKey
  let f11 := encodeProto3Bytes 0x7a#8 old_sd.pqRatchetState
  let t11 : List (BitVec 8) := []
  let t10 := f11 ++ t11; let t9 := f10 ++ t10; let t8 := f9 ++ t9; let t7 := f8 ++ t8
  let t6 := f7 ++ t7; let t5 := f6 ++ t6; let t4 := f5 ++ t5
  let t3 := f4 ++ t4; let t2 := f3 ++ t3; let t1 := f2 ++ t2
  have henc_eq : encodeSessionStructure old_sd = f1 ++ t1 := encodeSessionStructure_split hver4 hppk hpk
  have hl1 : (f1 ++ t1).length < 2 ^ 62 := henc_eq ▸ Nat.lt_of_le_of_lt htot24 (by decide)
  have hl7 : (f7 ++ t7).length < 2 ^ 62 :=
    tail_lt_pow62 (tail_lt_pow62 (tail_lt_pow62 (tail_lt_pow62 (tail_lt_pow62 (tail_lt_pow62 hl1)))))
  have hl8 : (f8 ++ t8).length < 2 ^ 62 := tail_lt_pow62 hl7
  have hl9 : (f9 ++ t9).length < 2 ^ 62 := tail_lt_pow62 hl8
  have hl10 : (f10 ++ t10).length < 2 ^ 62 := tail_lt_pow62 hl9
  have hl11 : (f11 ++ t11).length < 2 ^ 62 := tail_lt_pow62 hl10
  let p1 := dataPtr + BitVec.ofNat 64 f1.length; let p2 := p1 + BitVec.ofNat 64 f2.length
  let p3 := p2 + BitVec.ofNat 64 f3.length; let p4 := p3 + BitVec.ofNat 64 f4.length
  let p5 := p4 + BitVec.ofNat 64 f5.length; let p6 := p5 + BitVec.ofNat 64 f6.length
  let p7 := p6 + BitVec.ofNat 64 f7.length; let p8 := p7 + BitVec.ofNat 64 f8.length
  let p9 := p8 + BitVec.ofNat 64 f9.length; let p10 := p9 + BitVec.ofNat 64 f10.length
  let p11 := p10 + BitVec.ofNat 64 f11.length
  have hrecomb_pts :
      (ptsTo dataPtr dq f1 ∗ ptsTo p1 dq f2 ∗ ptsTo p2 dq f3 ∗ ptsTo p3 dq f4 ∗
        ptsTo p4 dq f5 ∗ ptsTo p5 dq f6 ∗ ptsTo p6 dq f7 ∗ ptsTo p7 dq f8 ∗
        ptsTo p8 dq f9 ∗ ptsTo p9 dq f10 ∗ ptsTo p10 dq f11) =
      ptsTo dataPtr dq (encodeSessionStructure old_sd) := by
    rw [henc_eq]
    exact recomb_ptsTo_11 dataPtr dq f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
      (by rwa [henc_eq] at hdata_bd)
  clear hdata_bd htot24
  rw [henc_eq]
  refine Reaches.mono_pre (by dsimp only [spF]; sep_frame; with_reducible exact Entails.rfl) <|
    mdp_decode_fields_1_to_6 m hpool pops a old_sd t6 prevBuf dataPtr dq rem pa sa rb0 r _ post
      hsp0 hf_le hrem hb_ik hb_rik hb_rk hb_sc (fun ch hch => (hsc_b ch hch).1) hl1
      (by omega) (by omega) hpl hctx hrt_ctx hm hrt hwire pext hslow hs fun r6 pa6 sa6 hs6 hpa6 hsa6 => ?_
  clear hb_ik hb_rik hb_rk hl1
  refine Reaches.mono_pre (by sep_frame; with_reducible exact Entails.rfl) <|
    ss_step_rchains_at_2148 m hpool pops a prevBuf dq t7 rem rb0 hsp0 hf_le hrem
      hpl hctx hrt_ctx hm hrt pext hslow old_sd.receiverChains [] p6 pa6 sa6 r6 _
      hb_rc hrc_b (by rw [List.length_nil, Nat.zero_add]; exact hrc64) hl7
      (by omega) (by omega) hs6 fun r7 pa7 sa7 hs7 hpa7 hsa7 => ?_
  rw [List.nil_append]
  have hp72_7 : mallocPhysCost 72 ≤ pa7 := by omega
  have hs72_7 : mallocSlotsCost 72 ≤ sa7 := by omega
  refine Reaches.mono_pre (by dsimp only [SsU32Tag.spOff]; sep_frame; with_reducible exact Entails.rfl) <|
    ss_step_u32_at_2148 m pops a .remReg old_sd.remoteRegistrationId prevBuf p7 dq t8
      rem pa7 sa7 rb0 r7 _ post hsp0 hf_le hrem hl8
      hp72_7 hs72_7 hpl hctx hwire hslow hs7 fun r8 hs8 => ?_
  refine Reaches.mono_pre (by dsimp only [SsU32Tag.spOff]; sep_frame; with_reducible exact Entails.rfl) <|
    ss_step_u32_at_2148 m pops a .locReg old_sd.localRegistrationId prevBuf p8 dq t9
      rem pa7 sa7 rb0 r8 _ post hsp0 hf_le hrem hl9
      hp72_7 hs72_7 hpl hctx hwire hslow hs8 fun r9 hs9 => ?_
  refine Reaches.mono_pre (by dsimp only [SsBytesTag.spOff]; sep_frame; with_reducible exact Entails.rfl) <|
    ss_step_bytes_at_2148 m pops a .aliceBk old_sd.aliceBaseKey t10 prevBuf p9 dq
      rem pa7 sa7 rb0 r9 _ post hsp0 hf_le hrem hb_abk hl10
      (by omega) (by omega) hpl hctx hrt_ctx hm hrt hwire hslow hs9 fun r10 hs10 => ?_
  refine Reaches.mono_pre (by dsimp only [SsBytesTag.spOff]; sep_frame; with_reducible exact Entails.rfl) <|
    ss_step_bytes_at_2148 m pops a .pqState old_sd.pqRatchetState t11 prevBuf p10 dq
      rem _ _ rb0 r10 _ post hsp0 hf_le hrem hb_pq hl11
      (by omega) (by omega) hpl hctx hrt_ctx hm hrt hwire hslow hs10 fun r11 hs11 => ?_
  dsimp only [t11]; simp only [ptsTo_nil]
  have hpack_mid :
      (RustVecU8Own m.Block ((rb0.sp - 0xcf0#64) + 0x958#64) .full old_sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block ((rb0.sp - 0xcf0#64) + 0x970#64) .full old_sd.rootKey ∗
        VecProtoChainOwn m.Block ((rb0.sp - 0xcf0#64) + 0x988#64) .full old_sd.receiverChains ∗
        RustVecU8Own m.Block ((rb0.sp - 0xcf0#64) + 0x9a0#64) .full old_sd.aliceBaseKey ∗
        RustVecU8Own m.Block ((rb0.sp - 0xcf0#64) + 0x9b8#64) .full old_sd.pqRatchetState ∗
        OptProtoChainOwn m.Block ((rb0.sp - 0xcf0#64) + 0x9d0#64) .full old_sd.senderChain ∗
        OptPendingPreKeyOwn m.Block ((rb0.sp - 0xcf0#64) + 0xa38#64) .full old_sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block ((rb0.sp - 0xcf0#64) + 0xa68#64) .full old_sd.pendingKyberPreKey) ⊢
      SessionMid304Own m.Block ((rb0.sp - 0xcf0#64) + 0x958#64) .full old_sd := by
    dsimp only [SessionMid304Own]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [hpack_mid]
  refine Reaches.mono_pre (by sep_frame; with_reducible exact Entails.rfl) <|
    mdp_exit_and_bounce_at_2148 m a old_sd msgVer32 prevBuf p11 rem rb0 r11 _ post
      hsp0 hf_le hver4 hver_ne hpl hctx hs11
      fun rOut hsp_o hx9_o hx19_o hx20_o hx24_o hx25_o hx26_o hx28_o hx29_o hsimd_o => ?_
  let paEnd := pa7 - proto3BytesDecodePhys old_sd.aliceBaseKey - proto3BytesDecodePhys old_sd.pqRatchetState
  let saEnd := sa7 - proto3BytesDecodeSlots old_sd.aliceBaseKey - proto3BytesDecodeSlots old_sd.pqRatchetState
  refine Reaches.mono_pre ?_
    (hk rOut paEnd saEnd hsp_o hx9_o hx19_o hx20_o hx24_o hx25_o hx26_o hx28_o hx29_o hsimd_o
      (by dsimp only [paEnd, sessionDecodePhys]; omega)
      (by dsimp only [saEnd, sessionDecodeSlots]; omega))
  dsimp only [paEnd, saEnd]; rw [← hrecomb_pts]; sep_frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2
