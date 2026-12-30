/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSignalMessage -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2d
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2e
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` Full Archived-Session Decode (`Cli.HandshakeDecryptPrekeyPrev2`)

Assembles all 11 encoded fields of `encodeSessionStructure old_sd` (`old_sd.sessionVersion = 4#32`,
`SessionStructureArchiveBounded old_sd`) together with the `b323 -> b440 -> b441 -> b311 -> b317`
`5 × 320`-byte `memcpy` bounce and version-mismatch guard (`4#32 ≠ msgVer32`) into
`mdp_decode_old_session_b324` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2

open Arm64 (leBytes32)
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open ProofLib.V4 (AllocaId Val)
open ProofLib.Core.V5 (wpBlockTerm_bupd_of_absorbs_false)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (cliHsMsgDecryptPrekey_hints)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  sepConj_assoc sepExists_intro sepImp_mp pure_sepConj_intro_left ptsTo_nil ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own ProtoChainData VecProtoChainOwn OptProtoChainOwn
  OptPendingPreKeyOwn OptPendingKyberOwn ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  RelocAt reloc_pair reloc_congr reloc_vecU8 reloc_vecChain reloc_optChain
  reloc_optPendingPreKey reloc_optPendingKyber
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs MdpEnv MdpHab mdpMcs mdpSymAddr mdpWpBlock mdpWpOps mdpRegsOfGprs
  ab0_bound mdp_envs_rhs mdp_wp_abi_1 mdp_reclaim_ptsTo_post u_reclaim8
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c (
  mdp_materialize_post mdp_wpBlock_elimUninit_of_pures_load
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  encodeProto3U32 encodeProto3Bytes encodeChainRaw encodeOptChain encodeChainList encodeDelimited
  encodeSessionStructure proto3BytesDecodePhys proto3BytesDecodeSlots optChainDecodePhys optChainDecodeSlots
  chainListDecodePhys chainListDecodeSlots sessionDecodePhys sessionDecodeSlots
  ProtoChainSmall64Bounded SessionStructureArchiveBounded
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  encodeProto3Bytes_len_ge encodeDelimited_len_ge
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a (mdpPrevLoopArgs)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2b (
  SsU32Tag SsBytesTag ss_step_ver_b324 ss_step_u32_b323 ss_step_bytes_b323
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c (
  cst16Off20Val pack_empty_vec_chain ss_step_opt_chain_b323
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2d (ss_step_rchains_b323)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2e (uninit_split_2)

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

/-- Freshly initialized empty `SessionStructure` slots at `ab 0 + 0x940..0xa98` (`344` bytes)
produced by `b309` (`+0x1ed0..+0x1f40`) before jumping to `b324` (`+0x2154`). -/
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

/-! ## 2. Exit & `5 × 320`-Byte `memcpy` Bounce (`b323 -> b440 -> b441 -> b311 -> b317`) -/

local instance instMdpElimUninitBlk323 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimUninit (mdpWpBlock pl ctx m pops sops ab retPost tailPost 323 args) :=
  mdp_wpBlock_elimUninit_of_pures_load
    [(.const .w64 18446744073709551464#64, []), (.bin .add .w64, [7, 0])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk441 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 441 args) :=
  ⟨wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩

local instance instMdpElimBupdBlk311 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 311 args) :=
  ⟨wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩

local instance instMdpElimBupdBlk317 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 317 args) :=
  ⟨wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩

set_option maxHeartbeats 400000 in
/-- Steps `b323` with `rest = []` (`cbz x8, +0x260c`) through `b440` (`1 × memcpy 320`), `b441`
(`2 × memcpy 320`), and `b311` (`2 × memcpy 320` + version-mismatch check `4#32 ≠ msgVer32`) to
`b317` (`+0x2070`). -/
theorem mdp_exit_and_bounce_b323 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    (old_sd : ProtoSessionData) (msgVer32 : BitVec 32)
    (prevBuf endPtr : BitVec 64) (v8 v9 : BitVec 128)
    (hver4 : old_sd.sessionVersion = 4#32) (hver_ne : msgVer32 ≠ 4#32) :
    (ctx ∗
     ptsToU32 (ab 0 + 0xb8#64) .full msgVer32 ∗
     ptsToUninit (ab 0 + 0x570#64) 320 ∗ ptsToUninit (ab 0 + 0x6b0#64) 320 ∗
     ptsToUninit (ab 0 + 0x7f0#64) 320 ∗
     CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) endPtr [] ∗
     RustVecU8Own m.Block (ab 0 + 0x940#64) .full old_sd.localIdentityPublic ∗
     SessionMid304Own m.Block (ab 0 + 0x958#64) .full old_sd ∗
     ptsToU32 (ab 0 + 0xa88#64) .full 4#32 ∗ ptsToU32 (ab 0 + 0xa8c#64) .full old_sd.previousCounter ∗
     ptsToU32 (ab 0 + 0xa90#64) .full old_sd.remoteRegistrationId ∗
     ptsToU32 (ab 0 + 0xa94#64) .full old_sd.localRegistrationId ∗
     (∀ₛ v8' v9' : BitVec 128,
       (ctx ∗
        ptsToU32 (ab 0 + 0xb8#64) .full msgVer32 ∗
        ptsToUninit (ab 0 + 0x570#64) 320 ∗ ptsToUninit (ab 0 + 0x6b0#64) 320 ∗
        ptsToUninit (ab 0 + 0x7f0#64) 320 ∗ ptsToUninit (ab 0 + 0x930#64) 16 ∗
        SessionStructureOwn m.Block (ab 0 + 0x940#64) .full old_sd ∗
        ptsToUninit (ab 0 + 0xbf8#64) 8) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 317
         [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 prevBuf, .int .w64 1#64,
          .int .w64 (ab 0 + 0xc90#64), .int .w64 (ab 0 + 0x940#64), .int .w64 (ab 0 + 0xa88#64),
          .int .w64 0#64, .int .w64 (msgVer32.zeroExtend 64), .v128 v8', .v128 v9'])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 323
      (mdpPrevLoopArgs ab a prevBuf v8 v9) := by
  have h940_bd : (ab 0 + 0x940#64).toNat + 344 ≤ 2 ^ 64 :=
    ab0_bound hab (off := 0x940) (len := 344) (by decide)
  have h958_bd : (ab 0 + 0x958#64).toNat + 304 ≤ 2 ^ 64 :=
    ab0_bound hab (off := 0x958) (len := 304) (by decide)
  have hb_958 : (ab 0 + 0x958#64).toNat + 320 ≤ 2 ^ 64 :=
    ab0_bound hab (off := 0x958) (len := 320) (by decide)
  have hb_7f0 : (ab 0 + 0x7f0#64).toNat + 320 ≤ 2 ^ 64 :=
    ab0_bound hab (off := 0x7f0) (len := 320) (by decide)
  have hb_6b0 : (ab 0 + 0x6b0#64).toNat + 320 ≤ 2 ^ 64 :=
    ab0_bound hab (off := 0x6b0) (len := 320) (by decide)
  have hb_570 : (ab 0 + 0x570#64).toNat + 320 ≤ 2 ^ 64 :=
    ab0_bound hab (off := 0x570) (len := 320) (by decide)
  ipm enter as [hctx, hmver, hu570, hu6b0, hu7f0, hcur, hik, hmid, hv4, hpc, hrr, hlr, hk]
  ipm have ⟨pure _hcur_p, hbf8, h930, h938⟩ consuming [hcur] by
    (show CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) endPtr [] ⊢ _ from Entails.rfl)
  ipm have h938 consuming [h938] by
    Entails.of_eq (by rw [BitVec.add_assoc]; rfl :
      ptsToU64 ((ab 0 + 0x930#64) + 8#64) .full (BitVec.ofNat 64 ([] : List (BitVec 8)).length) =
      ptsToU64 (ab 0 + 0x938#64) .full 0#64)
  v5_ipm_do prog_steps_block
  ipm have ⟨pure ikCap, pure ikBuf, pure hik_p, hik_cap, hik_buf, hik_len, hik_body⟩ consuming [hik] by
    (show RustVecU8Own m.Block (ab 0 + 0x940#64) .full old_sd.localIdentityPublic ⊢ _ from Entails.rfl)
  rcases hik_p with ⟨h940_24, hik_le, hik63, hik_ne, hik_bd⟩
  ipm have hik_buf consuming [hik_buf] by
    Entails.of_eq (by rw [BitVec.add_assoc]; rfl :
      ptsToU64 ((ab 0 + 0x940#64) + 8#64) .full ikBuf = ptsToU64 (ab 0 + 0x948#64) .full ikBuf)
  ipm have hik_len consuming [hik_len] by
    Entails.of_eq (by rw [BitVec.add_assoc]; rfl :
      ptsToU64 ((ab 0 + 0x940#64) + 16#64) .full (BitVec.ofNat 64 old_sd.localIdentityPublic.length) =
      ptsToU64 (ab 0 + 0x950#64) .full (BitVec.ofNat 64 old_sd.localIdentityPublic.length))
  ipm have ⟨pure mid304, pure hmid_len, hmid_raw, hmid_wand⟩ consuming [hmid] by
    reloc_sessionMid304 m.Block .full old_sd (ab 0 + 0x958#64) (ab 0 + 0x958#64) h958_bd
  let u32s16 := leBytes32 4#32 ++ leBytes32 old_sd.previousCounter ++
    leBytes32 old_sd.remoteRegistrationId ++ leBytes32 old_sd.localRegistrationId
  have hu32_len : u32s16.length = 16 := by simp [u32s16]
  let tail320 := mid304 ++ u32s16
  have h320_len : tail320.length = 320 := by dsimp only [tail320]; rw [List.length_append]; omega
  have hu32_quad :
      (ptsToU32 (ab 0 + 0xa88#64) .full 4#32 ∗ ptsToU32 (ab 0 + 0xa8c#64) .full old_sd.previousCounter ∗
       ptsToU32 (ab 0 + 0xa90#64) .full old_sd.remoteRegistrationId ∗
       ptsToU32 (ab 0 + 0xa94#64) .full old_sd.localRegistrationId) =
      ptsTo (ab 0 + 0xa88#64) .full u32s16 := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      u32_quad_ptsTo_eq (ab 0 + 0xa88#64) 4#32 old_sd.previousCounter
        old_sd.remoteRegistrationId old_sd.localRegistrationId
  have hmerge320 :
      (ptsTo (ab 0 + 0x958#64) .full mid304 ∗ ptsTo (ab 0 + 0xa88#64) .full u32s16) =
      ptsTo (ab 0 + 0x958#64) .full tail320 := by
    have ha := (ptsTo_append (addr := ab 0 + 0x958#64) (dq := .full)
      (bs1 := mid304) (bs2 := u32s16) (by omega)).symm
    rwa [hmid_len, show (ab 0 + 0x958#64) + 304#64 = ab 0 + 0xa88#64 by bv_solve] at ha
  ipm have hu32_raw consuming [hv4, hpc, hrr, hlr] by Entails.of_eq hu32_quad
  ipm have h958_raw consuming [hmid_raw, hu32_raw] by Entails.of_eq hmerge320
  -- b440 (already entered by b323's prog_steps_block): load ikCap/ikBuf/ikLen, memcpy 0x958 -> 0x7f0
  v5_ipm_do prog_steps
  mdp_exec 0, 3, 3, 1, (E.memcpyOk .full tail320), memcpyUninitSpec, [hu7f0, h958_raw] by
    ipm goal split left []
    · ipm goal pure; exact ⟨by rw [h320_len]; rfl, hb_7f0, hb_958⟩
    · rw [show (320#64).toNat = 320 from rfl]; ipm frame
  ipm intro pure _r0_1; ipm intro hmc1
  ipm have [h7f0_1, h958_1, pure _hmc1_p] from hyp hmc1
  mdp_step_ops
  dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
  have hne1 : (BitVec.ofNat 64 ikCap + 1#64 == 0#64) = false :=
    beq_eq_false_iff_ne.mpr (ofNat64_add_small_ne_zero hik63 (k := 1) (by decide) (by decide))
  rw [hne1]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- At b441: reclaim 0x958 (320B)
  ipm goal apply by mdp_reclaim_ptsTo_post (p := ab 0 + 0x958#64) h320_len
  ipm goal split left [h958_1]; · ipm goal exact h958_1
  ipm intro hu958
  -- b441 memcpy #1: 0x7f0 -> 0x6b0
  v5_ipm_do (prog_enter; prog_steps)
  mdp_exec 0, 3, 3, 1, (E.memcpyOk .full tail320), memcpyUninitSpec, [hu6b0, h7f0_1] by
    ipm goal split left []
    · ipm goal pure; exact ⟨by rw [h320_len]; rfl, hb_6b0, hb_7f0⟩
    · rw [show (320#64).toNat = 320 from rfl]; ipm frame
  ipm intro pure _r0_2; ipm intro hmc2
  ipm have [h6b0_2, h7f0_2, pure _hmc2_p] from hyp hmc2
  mdp_step_ops
  -- b441 memcpy #2: 0x6b0 -> 0x570 (reclaim 0x7f0 at Op.call 0!)
  ipm goal apply by mdp_reclaim_ptsTo_post (p := ab 0 + 0x7f0#64) h320_len
  ipm goal split left [h7f0_2]; · ipm goal exact h7f0_2
  ipm intro hu7f0_2
  mdp_exec 0, 3, 3, 1, (E.memcpyOk .full tail320), memcpyUninitSpec, [hu570, h6b0_2] by
    ipm goal split left []
    · ipm goal pure; exact ⟨by rw [h320_len]; rfl, hb_570, hb_6b0⟩
    · rw [show (320#64).toNat = 320 from rfl]; ipm frame
  ipm intro pure _r0_3; ipm intro hmc3
  ipm have [h570_3, h6b0_3, pure _hmc3_p] from hyp hmc3
  mdp_step_ops
  dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
  have hne2 : (BitVec.ofNat 64 ikCap + 2#64 == 0#64) = false :=
    beq_eq_false_iff_ne.mpr (ofNat64_add_small_ne_zero hik63 (k := 2) (by decide) (by decide))
  rw [hne2]; simp only [Bool.not_false, ↓reduceIte]
  -- At b311: reclaim 0x6b0 (320B)
  ipm goal apply by mdp_reclaim_ptsTo_post (p := ab 0 + 0x6b0#64) h320_len
  ipm goal split left [h6b0_3]; · ipm goal exact h6b0_3
  ipm intro hu6b0_3
  -- b311 memcpy #1: 0x570 -> 0x7f0
  v5_ipm_do (prog_enter; prog_steps)
  mdp_exec 0, 3, 3, 1, (E.memcpyOk .full tail320), memcpyUninitSpec, [hu7f0_2, h570_3] by
    ipm goal split left []
    · ipm goal pure; exact ⟨by rw [h320_len]; rfl, hb_7f0, hb_570⟩
    · rw [show (320#64).toNat = 320 from rfl]; ipm frame
  ipm intro pure _r0_4; ipm intro hmc4
  ipm have [h7f0_4, h570_4, pure _hmc4_p] from hyp hmc4
  mdp_step_ops
  -- b311 store 0x930 + memcpy #2: 0x7f0 -> 0x958 (reclaim 0x570 at Op.call 0!)
  ipm goal apply by mdp_reclaim_ptsTo_post (p := ab 0 + 0x570#64) h320_len
  ipm goal split left [h570_4]; · ipm goal exact h570_4
  ipm intro hu570_4
  mdp_exec 0, 3, 3, 1, (E.memcpyOk .full tail320), memcpyUninitSpec, [hu958, h7f0_4] by
    ipm goal split left []
    · ipm goal pure; exact ⟨by rw [h320_len]; rfl, hb_958, hb_7f0⟩
    · rw [show (320#64).toNat = 320 from rfl]; ipm frame
  ipm intro pure _r0_5; ipm intro hmc5
  ipm have [h958_5, h7f0_5, pure _hmc5_p] from hyp hmc5
  ipm have [hmid_5, hu32_5] consuming [h958_5] by Entails.of_eq hmerge320.symm
  ipm have [hv4_5, hpc_5, hrr_5, hlr_5] consuming [hu32_5] by Entails.of_eq hu32_quad.symm
  mdp_step_ops
  dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
  rename_i v8_5 _hv8 v9_5 _hv9
  have hver_sub : (4#32 - msgVer32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro heq
    exact hver_ne (by bv_omega : msgVer32 = 4#32)
  rw [hver_sub]; simp only [Bool.not_false, ↓reduceIte]
  -- At b317: reclaim 0x7f0 (320B), 0x930 (8B), 0x938 (8B), 0xbf8 (8B) and repack SessionStructureOwn
  ipm goal apply by mdp_reclaim_ptsTo_post (p := ab 0 + 0x7f0#64) h320_len
  ipm goal split left [h7f0_5]; · ipm goal exact h7f0_5
  ipm intro hu7f0_5
  ipm update hu930 consuming [H16] by u_reclaim8 _ _
  ipm update hu938 consuming [h938] by u_reclaim8 _ _
  ipm update hubf8 consuming [hbf8] by u_reclaim8 _ _
  have hmerge16 : (ptsToUninit (ab 0 + 0x930#64) 8 ∗ ptsToUninit (ab 0 + 0x938#64) 8) =
      ptsToUninit (ab 0 + 0x930#64) 16 := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (uninit_split_2 (ab 0 + 0x930#64) 8 8 (by decide)).symm
  ipm have hu930_16 consuming [hu930, hu938] by Entails.of_eq hmerge16
  ipm ctx rename H to hik_len_new
  have hpack_ik :
      (ptsToU64 (ab 0 + 0x940#64) .full (BitVec.ofNat 64 ikCap) ∗
       ptsToU64 (ab 0 + 0x948#64) .full ikBuf ∗
       ptsToU64 (ab 0 + 0x950#64) .full (BitVec.ofNat 64 old_sd.localIdentityPublic.length) ∗
       (if ikCap = 0 then emp
        else ptsTo ikBuf .full old_sd.localIdentityPublic ∗
          ptsToUninit (ikBuf + BitVec.ofNat 64 old_sd.localIdentityPublic.length)
            (ikCap - old_sd.localIdentityPublic.length) ∗ m.Block ikBuf ikCap)) ⊢
      RustVecU8Own m.Block (ab 0 + 0x940#64) .full old_sd.localIdentityPublic := by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ ikCap)
    refine Entails.trans ?_ (sepExists_intro _ ikBuf)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨h940_24, hik_le, hik63, hik_ne, hik_bd⟩ Entails.rfl
  ipm have hik_own consuming [H11, H1, hik_len_new, hik_body] by hpack_ik
  ipm have hmid_own consuming [hmid_wand, hmid_5] by
    sepImp_mp (ptsTo (ab 0 + 0x958#64) .full mid304) (SessionMid304Own m.Block (ab 0 + 0x958#64) .full old_sd)
  have hss_pack :
      (RustVecU8Own m.Block (ab 0 + 0x940#64) .full old_sd.localIdentityPublic ∗
       SessionMid304Own m.Block (ab 0 + 0x958#64) .full old_sd ∗
       ptsToU32 (ab 0 + 0xa88#64) .full 4#32 ∗ ptsToU32 (ab 0 + 0xa8c#64) .full old_sd.previousCounter ∗
       ptsToU32 (ab 0 + 0xa90#64) .full old_sd.remoteRegistrationId ∗
       ptsToU32 (ab 0 + 0xa94#64) .full old_sd.localRegistrationId) ⊢
      SessionStructureOwn m.Block (ab 0 + 0x940#64) .full old_sd := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      pack_sessionStructureOwn (block := m.Block) h940_bd hver4
  ipm have hss_own consuming [hik_own, hmid_own, hv4_5, hpc_5, hrr_5, hlr_5] by hss_pack
  ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ v8_5
  ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v9_5
  ipm goal apply hyp hk2
  ipm frame

/-! ## 3. Full 11-Field Archived `SessionStructure` Decode (`b324 -> b317`) -/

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

set_option maxHeartbeats 1200000 in
/-- Decodes a full canonical `encodeSessionStructure old_sd` (`old_sd.sessionVersion = 4#32`,
`SessionStructureArchiveBounded old_sd`, `msgVer32 ≠ 4#32`) from `b324` (`+0x2154`) through `b317`
(`+0x2070`). -/
theorem mdp_decode_old_session_b324 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (hpool : HandshakeSmallPool onExit pl ctx m)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    (old_sd : ProtoSessionData) (msgVer32 : BitVec 32)
    (prevBuf dataPtr : BitVec 64) (dq : Dfrac)
    (pa sa : Nat) (v8 v9 : BitVec 128)
    (hver4 : old_sd.sessionVersion = 4#32) (harch : SessionStructureArchiveBounded old_sd)
    (hver_ne : msgVer32 ≠ 4#32)
    (hpa : sessionDecodePhys pops old_sd ≤ pa) (hsa : sessionDecodeSlots pops old_sd ≤ sa) :
    (ctx ∗
     ptsToU128 (ab 0 + 0xd0#64) .full cst16Off20Val ∗
     ptsToU32 (ab 0 + 0xb8#64) .full msgVer32 ∗
     ptsToUninit (ab 0 + 0x570#64) 320 ∗ ptsToUninit (ab 0 + 0x6b0#64) 320 ∗
     ptsToUninit (ab 0 + 0x7f0#64) 320 ∗
     MdpEmptySessionSlotsOwn (ab 0) ∗
     ptsToUninit (ab 0 + 0xaa0#64) 104 ∗ ptsToUninit (ab 0 + 0xc00#64) 104 ∗
     CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) dataPtr (encodeSessionStructure old_sd) ∗
     ptsTo dataPtr dq (encodeSessionStructure old_sd) ∗
     m.Heap pa sa ∗
     (∀ₛ (v8' v9' : BitVec 128) (pa' sa' : Nat),
       (⌜pa - sessionDecodePhys pops old_sd ≤ pa' ∧
         sa - sessionDecodeSlots pops old_sd ≤ sa'⌝ ∗
        ctx ∗
        ptsToU128 (ab 0 + 0xd0#64) .full cst16Off20Val ∗
        ptsToU32 (ab 0 + 0xb8#64) .full msgVer32 ∗
        ptsToUninit (ab 0 + 0x570#64) 320 ∗ ptsToUninit (ab 0 + 0x6b0#64) 320 ∗
        ptsToUninit (ab 0 + 0x7f0#64) 320 ∗ ptsToUninit (ab 0 + 0x930#64) 16 ∗
        SessionStructureOwn m.Block (ab 0 + 0x940#64) .full old_sd ∗
        ptsToUninit (ab 0 + 0xaa0#64) 104 ∗ ptsToUninit (ab 0 + 0xbf8#64) 8 ∗
        ptsToUninit (ab 0 + 0xc00#64) 104 ∗
        ptsTo dataPtr dq (encodeSessionStructure old_sd) ∗
        m.Heap pa' sa') -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 317
         [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 prevBuf, .int .w64 1#64,
          .int .w64 (ab 0 + 0xc90#64), .int .w64 (ab 0 + 0x940#64), .int .w64 (ab 0 + 0xa88#64),
          .int .w64 0#64, .int .w64 (msgVer32.zeroExtend 64), .v128 v8', .v128 v9'])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 324
      (mdpPrevLoopArgs ab a prevBuf v8 v9) := by
  obtain ⟨hb_ik, hb_rik, hb_rk, hb_sc, hb_rc, hb_abk, hb_pq⟩ := sessionArchive_field_bounds harch
  obtain ⟨hppk, hpk, _, _, _, _, _, hrc5, hsc_b, hrc_b, htot21⟩ := harch
  have htot24 : (encodeSessionStructure old_sd).length ≤ 2 ^ 24 := Nat.le_trans htot21 (by decide)
  have hrc64 : old_sd.receiverChains.length ≤ 64 := Nat.le_trans hrc5 (by decide)
  dsimp only [sessionDecodePhys, sessionDecodeSlots] at hpa hsa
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
  have hl2 : (f2 ++ t2).length < 2 ^ 62 := tail_lt_pow62 hl1
  have hl3 : (f3 ++ t3).length < 2 ^ 62 := tail_lt_pow62 hl2
  have hl4 : (f4 ++ t4).length < 2 ^ 62 := tail_lt_pow62 hl3
  have hl5 : (f5 ++ t5).length < 2 ^ 62 := tail_lt_pow62 hl4
  have hl6 : (f6 ++ t6).length < 2 ^ 62 := tail_lt_pow62 hl5
  have hl7 : (f7 ++ t7).length < 2 ^ 62 := tail_lt_pow62 hl6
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
  ipm enter as [hctx, hc16, hmver, hu570, hu6b0, hu7f0, hslots, huaa0, huc00, hcur, hpts, hheap, hk]
  ipm have ⟨pure hcur_p, hbf8_0, h930_0, h938_0⟩ consuming [hcur] by
    (show CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) dataPtr (encodeSessionStructure old_sd) ⊢ _ from Entails.rfl)
  have hdata_bd : dataPtr.toNat + (encodeSessionStructure old_sd).length ≤ 2 ^ 64 := hcur_p.2.2
  have hrecomb_pts :
      (ptsTo dataPtr dq f1 ∗ ptsTo p1 dq f2 ∗ ptsTo p2 dq f3 ∗ ptsTo p3 dq f4 ∗
       ptsTo p4 dq f5 ∗ ptsTo p5 dq f6 ∗ ptsTo p6 dq f7 ∗ ptsTo p7 dq f8 ∗
       ptsTo p8 dq f9 ∗ ptsTo p9 dq f10 ∗ ptsTo p10 dq f11) =
      ptsTo dataPtr dq (encodeSessionStructure old_sd) := by
    rw [henc_eq]
    exact recomb_ptsTo_11 dataPtr dq f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
      (by rwa [henc_eq] at hdata_bd)
  ipm have hcur consuming [hbf8_0, h930_0, h938_0] by
    (show _ ⊢ CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) dataPtr (f1 ++ t1) by
      rw [← henc_eq]; exact pure_sepConj_intro_left hcur_p Entails.rfl)
  ipm have hpts consuming [hpts] by Entails.of_eq (congrArg (ptsTo dataPtr dq) henc_eq)
  ipm have [h940, h948, h950, h958, h960, h968, h970, h978, h980, h988, h990, h998,
    h9a0, h9a8, h9b0, h9b8, h9c0, h9c8, h9d0, hu9d8, ha38, hua40, ha68, hua70,
    ha88, ha8c, ha90, ha94] consuming [hslots] by
    (show MdpEmptySessionSlotsOwn (ab 0) ⊢ _ from Entails.rfl)
  -- Field 1: sessionVersion = 4 (b324 -> b323)
  ipm goal apply by ss_step_ver_b324 E hab retPost tailPost a prevBuf dataPtr dq t1 pa sa v8 v9
    hl1 (by omega) (by omega)
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [ha88]; · ipm goal exact ha88
  ipm goal split left [hcur]; · ipm goal exact hcur
  ipm goal split left [hpts]; · ipm goal exact hpts
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro pure v8_1; ipm intro pure v9_1; ipm intro hp1
  ipm have [hctx1, ha88_1, hcur1, hpts1, hf1, hheap1] from hyp hp1
  -- Now at b323 (ElimUninit!): pack empty Vec<Chain>, OptPendingPreKey none, OptPendingKyber none
  have h988_24 : (ab 0 + 0x988#64).toNat + 24 ≤ 2 ^ 64 := ab0_bound hab (off := 0x988) (len := 24) (by decide)
  have ha38_48 : (ab 0 + 0xa38#64).toNat + 48 ≤ 2 ^ 64 := ab0_bound hab (off := 0xa38) (len := 48) (by decide)
  have ha68_32 : (ab 0 + 0xa68#64).toNat + 32 ≤ 2 ^ 64 := ab0_bound hab (off := 0xa68) (len := 32) (by decide)
  have hpack_rc :
      (ptsToU64 (ab 0 + 0x988#64) .full 0#64 ∗ ptsToU64 (ab 0 + 0x990#64) .full 8#64 ∗
       ptsToU64 (ab 0 + 0x998#64) .full 0#64) ⊢ VecProtoChainOwn m.Block (ab 0 + 0x988#64) .full [] := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      pack_empty_vec_chain (block := m.Block) (hdrPtr := ab 0 + 0x988#64) (bufPtr := 8#64)
        h988_24 (by decide) (by decide)
  ipm have hrc_empty consuming [h988, h990, h998] by hpack_rc
  ipm goal apply by mdp_materialize_post (ab 0 + 0xa40#64) 40
  ipm goal split left [hua40]; · ipm goal exact hua40
  ipm intro pure tailPpk; ipm intro pure htPpk; ipm intro htailPpk
  ipm goal apply by mdp_materialize_post (ab 0 + 0xa70#64) 24
  ipm goal split left [hua70]; · ipm goal exact hua70
  ipm intro pure tailPk; ipm intro pure htPk; ipm intro htailPk
  have hpack_ppk : (ptsToU64 (ab 0 + 0xa38#64) .full vecNoneNicheWord ∗ ptsTo (ab 0 + 0xa40#64) .full tailPpk) ⊢
      OptPendingPreKeyOwn m.Block (ab 0 + 0xa38#64) .full old_sd.pendingPreKey := by
    rw [hppk]; unfold OptPendingPreKeyOwn; refine Entails.trans ?_ (sepExists_intro _ tailPpk)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left ⟨ha38_48, htPpk⟩ Entails.rfl
  have hpack_pk : (ptsToU64 (ab 0 + 0xa68#64) .full vecNoneNicheWord ∗ ptsTo (ab 0 + 0xa70#64) .full tailPk) ⊢
      OptPendingKyberOwn m.Block (ab 0 + 0xa68#64) .full old_sd.pendingKyberPreKey := by
    rw [hpk]; unfold OptPendingKyberOwn; refine Entails.trans ?_ (sepExists_intro _ tailPk)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left ⟨ha68_32, htPk⟩ Entails.rfl
  ipm have hppk_own consuming [ha38, htailPpk] by hpack_ppk
  ipm have hpk_own consuming [ha68, htailPk] by hpack_pk
  -- Field 2: localIdentityPublic
  have hvec_off : ∀ (off : BitVec 64),
      (ptsToU64 (ab 0 + off) .full 0#64 ∗ ptsToU64 (ab 0 + (off + 8#64)) .full 1#64 ∗
       ptsToU64 (ab 0 + (off + 16#64)) .full 0#64) =
      (ptsToU64 (ab 0 + off) .full 0#64 ∗ ptsToU64 ((ab 0 + off) + 8#64) .full 1#64 ∗
       ptsToU64 ((ab 0 + off) + 16#64) .full 0#64) := fun off => by simp only [BitVec.add_assoc]
  ipm have [h940, h948, h950] consuming [h940, h948, h950] by Entails.of_eq (hvec_off 0x940#64)
  ipm goal apply by ss_step_bytes_b323 E hab retPost tailPost a .localIk old_sd.localIdentityPublic t2
    prevBuf p1 dq pa sa v8_1 v9_1 hb_ik hl2 (by omega) (by omega)
  ipm goal split left [hctx1]; · ipm goal exact hctx1
  ipm goal split left [h940]; · ipm goal exact h940
  ipm goal split left [h948]; · ipm goal exact h948
  ipm goal split left [h950]; · ipm goal exact h950
  ipm goal split left [hcur1]; · ipm goal exact hcur1
  ipm goal split left [hpts1]; · ipm goal exact hpts1
  ipm goal split left [hheap1]; · ipm goal exact hheap1
  ipm intro pure v8_2; ipm intro pure v9_2; ipm intro hp2
  ipm have [hctx2, hik_own, hcur2, hpts2, hf2, hheap2] from hyp hp2
  -- Field 3: remoteIdentityPublic
  let pa2 := pa - proto3BytesDecodePhys old_sd.localIdentityPublic
  let sa2 := sa - proto3BytesDecodeSlots old_sd.localIdentityPublic
  ipm have [h958, h960, h968] consuming [h958, h960, h968] by Entails.of_eq (hvec_off 0x958#64)
  ipm goal apply by ss_step_bytes_b323 E hab retPost tailPost a .remoteIk old_sd.remoteIdentityPublic t3
    prevBuf p2 dq pa2 sa2 v8_2 v9_2 hb_rik hl3 (by dsimp [pa2]; omega) (by dsimp [sa2]; omega)
  ipm goal split left [hctx2]; · ipm goal exact hctx2
  ipm goal split left [h958]; · ipm goal exact h958
  ipm goal split left [h960]; · ipm goal exact h960
  ipm goal split left [h968]; · ipm goal exact h968
  ipm goal split left [hcur2]; · ipm goal exact hcur2
  ipm goal split left [hpts2]; · ipm goal exact hpts2
  ipm goal split left [hheap2]; · ipm goal exact hheap2
  ipm intro pure v8_3; ipm intro pure v9_3; ipm intro hp3
  ipm have [hctx3, hrik_own, hcur3, hpts3, hf3, hheap3] from hyp hp3
  -- Field 4: rootKey
  let pa3 := pa2 - proto3BytesDecodePhys old_sd.remoteIdentityPublic
  let sa3 := sa2 - proto3BytesDecodeSlots old_sd.remoteIdentityPublic
  ipm have [h970, h978, h980] consuming [h970, h978, h980] by Entails.of_eq (hvec_off 0x970#64)
  ipm goal apply by ss_step_bytes_b323 E hab retPost tailPost a .rootKey old_sd.rootKey t4
    prevBuf p3 dq pa3 sa3 v8_3 v9_3 hb_rk hl4 (by dsimp [pa3, pa2]; omega) (by dsimp [sa3, sa2]; omega)
  ipm goal split left [hctx3]; · ipm goal exact hctx3
  ipm goal split left [h970]; · ipm goal exact h970
  ipm goal split left [h978]; · ipm goal exact h978
  ipm goal split left [h980]; · ipm goal exact h980
  ipm goal split left [hcur3]; · ipm goal exact hcur3
  ipm goal split left [hpts3]; · ipm goal exact hpts3
  ipm goal split left [hheap3]; · ipm goal exact hheap3
  ipm intro pure v8_4; ipm intro pure v9_4; ipm intro hp4
  ipm have [hctx4, hrk_own, hcur4, hpts4, hf4, hheap4] from hyp hp4
  -- Field 5: previousCounter
  let pa4 := pa3 - proto3BytesDecodePhys old_sd.rootKey
  let sa4 := sa3 - proto3BytesDecodeSlots old_sd.rootKey
  ipm goal apply by ss_step_u32_b323 E hab retPost tailPost a .prevCtr old_sd.previousCounter
    prevBuf p4 dq t5 pa4 sa4 v8_4 v9_4 hl5 (by dsimp [pa4, pa3, pa2]; omega) (by dsimp [sa4, sa3, sa2]; omega)
  ipm goal split left [hctx4]; · ipm goal exact hctx4
  ipm goal split left [ha8c]; · ipm goal exact ha8c
  ipm goal split left [hcur4]; · ipm goal exact hcur4
  ipm goal split left [hpts4]; · ipm goal exact hpts4
  ipm goal split left [hheap4]; · ipm goal exact hheap4
  ipm intro pure v8_5; ipm intro pure v9_5; ipm intro hp5
  ipm have [hctx5, ha8c_5, hcur5, hpts5, hf5, hheap5] from hyp hp5
  -- Field 6: senderChain
  ipm goal apply by ss_step_opt_chain_b323 E hpool hab retPost tailPost a old_sd.senderChain t6
    prevBuf p5 dq pa4 sa4 v8_5 v9_5 hb_sc (fun ch hch => (hsc_b ch hch).1) hl6
    (by dsimp [pa4, pa3, pa2]; omega) (by dsimp [sa4, sa3, sa2]; omega)
  ipm goal split left [hctx5]; · ipm goal exact hctx5
  ipm goal split left [hc16]; · ipm goal exact hc16
  ipm goal split left [h9d0]; · ipm goal exact h9d0
  ipm goal split left [hu9d8]; · ipm goal exact hu9d8
  ipm goal split left [hcur5]; · ipm goal exact hcur5
  ipm goal split left [hpts5]; · ipm goal exact hpts5
  ipm goal split left [hheap5]; · ipm goal exact hheap5
  ipm intro pure v8_6; ipm intro pure v9_6; ipm intro pure pa6; ipm intro pure sa6; ipm intro hp6
  ipm have [pure hres6, hctx6, hc16_6, hsc_own, hcur6, hpts6, hf6, hheap6] from hyp hp6
  rcases hres6 with ⟨hpa6, hsa6⟩
  -- Field 7: receiverChains
  ipm goal apply by ss_step_rchains_b323 E hpool hab retPost tailPost a prevBuf dq t7
    old_sd.receiverChains [] p6 pa6 sa6 v8_6 v9_6 hb_rc hrc_b
    (by rw [List.length_nil, Nat.zero_add]; exact hrc64) hl7 (by omega) (by omega)
  ipm goal split left [hctx6]; · ipm goal exact hctx6
  ipm goal split left [hc16_6]; · ipm goal exact hc16_6
  ipm goal split left [hrc_empty]; · ipm goal exact hrc_empty
  ipm goal split left [huaa0]; · ipm goal exact huaa0
  ipm goal split left [huc00]; · ipm goal exact huc00
  ipm goal split left [hcur6]; · ipm goal exact hcur6
  ipm goal split left [hpts6]; · ipm goal exact hpts6
  ipm goal split left [hheap6]; · ipm goal exact hheap6
  ipm intro pure v8_7; ipm intro pure v9_7; ipm intro pure pa7; ipm intro pure sa7; ipm intro hp7
  ipm have [pure hres7, hctx7, hc16_7, hrc_own, huaa0_7, huc00_7, hcur7, hpts7, hf7, hheap7] from hyp hp7
  rcases hres7 with ⟨hpa7, hsa7⟩
  ipm have hrc_own consuming [hrc_own] by
    Entails.of_eq (by rw [List.nil_append] :
      VecProtoChainOwn m.Block (ab 0 + 0x988#64) .full ([] ++ old_sd.receiverChains) =
      VecProtoChainOwn m.Block (ab 0 + 0x988#64) .full old_sd.receiverChains)
  -- Field 8: remoteRegistrationId
  ipm goal apply by ss_step_u32_b323 E hab retPost tailPost a .remReg old_sd.remoteRegistrationId
    prevBuf p7 dq t8 pa7 sa7 v8_7 v9_7 hl8 (by omega) (by omega)
  ipm goal split left [hctx7]; · ipm goal exact hctx7
  ipm goal split left [ha90]; · ipm goal exact ha90
  ipm goal split left [hcur7]; · ipm goal exact hcur7
  ipm goal split left [hpts7]; · ipm goal exact hpts7
  ipm goal split left [hheap7]; · ipm goal exact hheap7
  ipm intro pure v8_8; ipm intro pure v9_8; ipm intro hp8
  ipm have [hctx8, ha90_8, hcur8, hpts8, hf8, hheap8] from hyp hp8
  -- Field 9: localRegistrationId
  ipm goal apply by ss_step_u32_b323 E hab retPost tailPost a .locReg old_sd.localRegistrationId
    prevBuf p8 dq t9 pa7 sa7 v8_8 v9_8 hl9 (by omega) (by omega)
  ipm goal split left [hctx8]; · ipm goal exact hctx8
  ipm goal split left [ha94]; · ipm goal exact ha94
  ipm goal split left [hcur8]; · ipm goal exact hcur8
  ipm goal split left [hpts8]; · ipm goal exact hpts8
  ipm goal split left [hheap8]; · ipm goal exact hheap8
  ipm intro pure v8_9; ipm intro pure v9_9; ipm intro hp9
  ipm have [hctx9, ha94_9, hcur9, hpts9, hf9, hheap9] from hyp hp9
  -- Field 10: aliceBaseKey
  ipm have [h9a0, h9a8, h9b0] consuming [h9a0, h9a8, h9b0] by Entails.of_eq (hvec_off 0x9a0#64)
  ipm goal apply by ss_step_bytes_b323 E hab retPost tailPost a .aliceBk old_sd.aliceBaseKey t10
    prevBuf p9 dq pa7 sa7 v8_9 v9_9 hb_abk hl10 (by omega) (by omega)
  ipm goal split left [hctx9]; · ipm goal exact hctx9
  ipm goal split left [h9a0]; · ipm goal exact h9a0
  ipm goal split left [h9a8]; · ipm goal exact h9a8
  ipm goal split left [h9b0]; · ipm goal exact h9b0
  ipm goal split left [hcur9]; · ipm goal exact hcur9
  ipm goal split left [hpts9]; · ipm goal exact hpts9
  ipm goal split left [hheap9]; · ipm goal exact hheap9
  ipm intro pure v8_10; ipm intro pure v9_10; ipm intro hp10
  ipm have [hctx10, habk_own, hcur10, hpts10, hf10, hheap10] from hyp hp10
  -- Field 11: pqRatchetState
  let pa10 := pa7 - proto3BytesDecodePhys old_sd.aliceBaseKey
  let sa10 := sa7 - proto3BytesDecodeSlots old_sd.aliceBaseKey
  ipm have [h9b8, h9c0, h9c8] consuming [h9b8, h9c0, h9c8] by Entails.of_eq (hvec_off 0x9b8#64)
  ipm goal apply by ss_step_bytes_b323 E hab retPost tailPost a .pqState old_sd.pqRatchetState t11
    prevBuf p10 dq pa10 sa10 v8_10 v9_10 hb_pq hl11 (by dsimp [pa10, pa4, pa3, pa2]; omega) (by dsimp [sa10, sa4, sa3, sa2]; omega)
  ipm goal split left [hctx10]; · ipm goal exact hctx10
  ipm goal split left [h9b8]; · ipm goal exact h9b8
  ipm goal split left [h9c0]; · ipm goal exact h9c0
  ipm goal split left [h9c8]; · ipm goal exact h9c8
  ipm goal split left [hcur10]; · ipm goal exact hcur10
  ipm goal split left [hpts10]; · ipm goal exact hpts10
  ipm goal split left [hheap10]; · ipm goal exact hheap10
  ipm intro pure v8_11; ipm intro pure v9_11; ipm intro hp11
  ipm have [hctx11, hpq_own, hcur11, hpts11, hf11, hheap11] from hyp hp11
  ipm have _hnil consuming [hpts11] by Entails.of_eq (ptsTo_nil p11 dq)
  ipm have hpts_all consuming [hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11] by
    Entails.of_eq hrecomb_pts
  have hpack_mid :
      (RustVecU8Own m.Block (ab 0 + 0x958#64) .full old_sd.remoteIdentityPublic ∗
       RustVecU8Own m.Block (ab 0 + 0x970#64) .full old_sd.rootKey ∗
       VecProtoChainOwn m.Block (ab 0 + 0x988#64) .full old_sd.receiverChains ∗
       RustVecU8Own m.Block (ab 0 + 0x9a0#64) .full old_sd.aliceBaseKey ∗
       RustVecU8Own m.Block (ab 0 + 0x9b8#64) .full old_sd.pqRatchetState ∗
       OptProtoChainOwn m.Block (ab 0 + 0x9d0#64) .full old_sd.senderChain ∗
       OptPendingPreKeyOwn m.Block (ab 0 + 0xa38#64) .full old_sd.pendingPreKey ∗
       OptPendingKyberOwn m.Block (ab 0 + 0xa68#64) .full old_sd.pendingKyberPreKey) ⊢
      SessionMid304Own m.Block (ab 0 + 0x958#64) .full old_sd := by
    dsimp only [SessionMid304Own]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  ipm have hmid_own consuming [hrik_own, hrk_own, hrc_own, habk_own, hpq_own, hsc_own, hppk_own, hpk_own] by hpack_mid
  -- Exit & 5 × 320-byte memcpy bounce (b323 -> b440 -> b441 -> b311 -> b317)
  ipm goal apply by mdp_exit_and_bounce_b323 E hab retPost tailPost a old_sd msgVer32 prevBuf p11 v8_11 v9_11 hver4 hver_ne
  ipm goal split left [hctx11]; · ipm goal exact hctx11
  ipm goal split left [hmver]; · ipm goal exact hmver
  ipm goal split left [hu570]; · ipm goal exact hu570
  ipm goal split left [hu6b0]; · ipm goal exact hu6b0
  ipm goal split left [hu7f0]; · ipm goal exact hu7f0
  ipm goal split left [hcur11]; · ipm goal exact hcur11
  ipm goal split left [hik_own]; · ipm goal exact hik_own
  ipm goal split left [hmid_own]; · ipm goal exact hmid_own
  ipm goal split left [ha88_1]; · ipm goal exact ha88_1
  ipm goal split left [ha8c_5]; · ipm goal exact ha8c_5
  ipm goal split left [ha90_8]; · ipm goal exact ha90_8
  ipm goal split left [ha94_9]; · ipm goal exact ha94_9
  ipm intro pure v8_12; ipm intro pure v9_12; ipm intro hp12
  ipm have [hctx12, hmver12, hu570_12, hu6b0_12, hu7f0_12, hu930_12, hss12, hubf8_12] from hyp hp12
  let paEnd := pa7 - proto3BytesDecodePhys old_sd.aliceBaseKey - proto3BytesDecodePhys old_sd.pqRatchetState
  let saEnd := sa7 - proto3BytesDecodeSlots old_sd.aliceBaseKey - proto3BytesDecodeSlots old_sd.pqRatchetState
  ipm have hk1 consuming [hk] by AtomSep.sepForall_elim _ v8_12
  ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v9_12
  ipm have hk3 consuming [hk2] by AtomSep.sepForall_elim _ paEnd
  ipm have hk4 consuming [hk3] by AtomSep.sepForall_elim _ saEnd
  ipm goal apply hyp hk4
  ipm goal split left []
  · ipm goal pure
    exact ⟨by dsimp only [paEnd, pa4, pa3, pa2, sessionDecodePhys]; omega,
           by dsimp only [saEnd, sa4, sa3, sa2, sessionDecodeSlots]; omega⟩
  · ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2
