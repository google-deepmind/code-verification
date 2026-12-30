/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` Archived-Session `.rodata` & Tag Dispatch (`Cli.HandshakeDecryptPrekeyPrev2a`)

ProofLib V5 `.rodata` projections, symbol address lemmas, loop-argument bundle (`mdpPrevLoopArgs`),
and shared tag-dispatch lemmas (`mdp_step_tag_b324` / `mdp_step_tag_b323`) for the archived-session
protobuf decode loop (`b323..b329`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a

open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU64 ptsToU128
  pers_dup sepConj_mono_right pure_sepConj_intro_left ptsTo_append)
open AtomSep.ObjLink (LinkPlacement roDataAtomLoaded_noRelocs roDataAtomLoaded_extract_slice)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open ProofLib.V4 (AllocaId Val wpOps)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (cliHsMsgDecryptPrekey_hints)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  cst8_off10Atom cst8_off10AtomId
  cst8_off18Atom cst8_off18AtomId
  cst8_off50Atom cst8_off50AtomId
  libsignal_cli_handshake_cst16_off0Atom
  libsignal_cli_handshake_cst16_off10Atom
  libsignal_cli_handshake_cst16_off20Atom
  libsignal_cli_handshake_cst16_off20AtomId
  libsignal_cli_handshake_cst16_off50AtomId
  libsignal_cli_handshake_cst16_off70AtomId
  libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHrmLoadedCtx CliHandshakeDataCtxPart1 CliHandshakeDataCtxPart3
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  messageDecryptPrekeyJtAtom hrm_ctx_hs_data1 hrm_ctx_hs_data3 hrm_ctx_mdp_jt ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (leBytes64_word64_exact leBytes128_word128_exact)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (hrm_ctx_hs_cst16_20)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpEnv MdpHab MdpArgs mdpMcs mdpSymAddr mdpEnvCtx mdpWpBlock mdpWpOps
  mdpCheckCalleeGpr mdpRegsOfGprs mdp_wp_abi_2 mdp_envs_rhs ofNat64_ne_zero
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  decodeVarint_tag_byte handshakeDecodeVarintSomeSpec
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a (handshake_decode_varint_some_ok)

/-! ## 1. `.rodata` Projections & `mdpSymAddr` Lemmas -/

theorem hrm_ctx_cst8_10_u64 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr cst8_off10AtomId) .discarded (word64OfBytesLE cst8_off10Atom.bytes 0) := by
  have hro : ctx ⊢ ptsTo (pl.atomAddr cst8_off10Atom.id) .discarded cst8_off10Atom.bytes :=
    Entails.trans (hrm_ctx_hs_data1 h) (Entails.trans
      (by unfold CliHandshakeDataCtxPart1; sep_cancel) (roDataAtomLoaded_noRelocs rfl (by decide)))
  dsimp only [ptsToU64]
  rwa [leBytes64_word64_exact (xs := cst8_off10Atom.bytes) (by decide)]

theorem hrm_ctx_cst8_18_u64 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr cst8_off18AtomId) .discarded (word64OfBytesLE cst8_off18Atom.bytes 0) := by
  have hro : ctx ⊢ ptsTo (pl.atomAddr cst8_off18Atom.id) .discarded cst8_off18Atom.bytes :=
    Entails.trans (hrm_ctx_hs_data1 h) (Entails.trans
      (by unfold CliHandshakeDataCtxPart1; sep_cancel) (roDataAtomLoaded_noRelocs rfl (by decide)))
  dsimp only [ptsToU64]
  rwa [leBytes64_word64_exact (xs := cst8_off18Atom.bytes) (by decide)]

theorem hrm_ctx_cst8_50_bytes {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst8_off50AtomId) .discarded cst8_off50Atom.bytes :=
  Entails.trans (hrm_ctx_hs_data1 h) (Entails.trans
    (by unfold CliHandshakeDataCtxPart1; sep_cancel)
    (roDataAtomLoaded_noRelocs (atom := cst8_off50Atom) rfl (by decide)))

theorem hrm_ctx_hs_cst16_20_u128 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU128 (pl.atomAddr libsignal_cli_handshake_cst16_off20AtomId) .discarded
      (word128OfBytesLE libsignal_cli_handshake_cst16_off20Atom.bytes 0) := by
  dsimp only [ptsToU128]
  rw [leBytes128_word128_exact (xs := libsignal_cli_handshake_cst16_off20Atom.bytes) (by decide)]
  exact hrm_ctx_hs_cst16_20 h

theorem hrm_ctx_hs_cst16_50_u128 {pl : LinkPlacement} {ctx : SepProp}
    (hpl : CliHrmPlacement pl) (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU128 (pl.atomAddr libsignal_cli_handshake_cst16_off50AtomId) .discarded
      (word128OfBytesLE libsignal_cli_handshake_cst16_off0Atom.bytes 0) := by
  have hro : ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off0Atom.id) .discarded
      libsignal_cli_handshake_cst16_off0Atom.bytes :=
    Entails.trans (hrm_ctx_hs_data3 h) (Entails.trans
      (by unfold CliHandshakeDataCtxPart3; sep_cancel) (roDataAtomLoaded_noRelocs rfl (by decide)))
  dsimp only [ptsToU128]
  rw [leBytes128_word128_exact (xs := libsignal_cli_handshake_cst16_off0Atom.bytes) (by decide)]
  change ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off50AtomId) .discarded _
  rwa [show pl.atomAddr libsignal_cli_handshake_cst16_off50AtomId =
    pl.atomAddr libsignal_cli_handshake_cst16_off0Atom.id from hpl.shf_libsignal_cli_handshake_cst16_off50]

theorem hrm_ctx_hs_cst16_70_u128 {pl : LinkPlacement} {ctx : SepProp}
    (hpl : CliHrmPlacement pl) (h : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ptsToU128 (pl.atomAddr libsignal_cli_handshake_cst16_off70AtomId) .discarded
      (word128OfBytesLE libsignal_cli_handshake_cst16_off10Atom.bytes 0) := by
  have hro : ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off10Atom.id) .discarded
      libsignal_cli_handshake_cst16_off10Atom.bytes :=
    Entails.trans (hrm_ctx_hs_data3 h) (Entails.trans
      (by unfold CliHandshakeDataCtxPart3; sep_cancel) (roDataAtomLoaded_noRelocs rfl (by decide)))
  dsimp only [ptsToU128]
  rw [leBytes128_word128_exact (xs := libsignal_cli_handshake_cst16_off10Atom.bytes) (by decide)]
  change ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off70AtomId) .discarded _
  rwa [show pl.atomAddr libsignal_cli_handshake_cst16_off70AtomId =
    pl.atomAddr libsignal_cli_handshake_cst16_off10Atom.id from hpl.shf_libsignal_cli_handshake_cst16_off70]

theorem cst16_20_u128_split (addr : BitVec 64) :
    ptsToU128 addr .full (word128OfBytesLE libsignal_cli_handshake_cst16_off20Atom.bytes 0) =
      (ptsToU64 addr .full 0#64 ∗ ptsToU64 (addr + 8#64) .full vecNoneNicheWord) := by
  dsimp only [ptsToU128]
  rw [show leBytes128 (word128OfBytesLE libsignal_cli_handshake_cst16_off20Atom.bytes 0) =
    leBytes64 0#64 ++ leBytes64 vecNoneNicheWord by decide, ← ptsToU64_pair_eq]

theorem mdpSymAddr_5 (pl : LinkPlacement) :
    mdpSymAddr pl 5 = pl.atomAddr libsignal_cli_handshake_cst16_off20AtomId := by
  dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
  simp only [Nat.reduceBEq]; exact LinkPlacement.resolveTarget_atom_zero _ _

theorem mdpSymAddr_42 (pl : LinkPlacement) :
    mdpSymAddr pl 42 = pl.atomAddr libsignal_cli_handshake_cst16_off50AtomId := by
  dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
  simp only [Nat.reduceBEq]; exact LinkPlacement.resolveTarget_atom_zero _ _

theorem mdpSymAddr_51 (pl : LinkPlacement) :
    mdpSymAddr pl 51 = pl.atomAddr libsignal_cli_handshake_cst16_off70AtomId := by
  dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
  simp only [Nat.reduceBEq]; exact LinkPlacement.resolveTarget_atom_zero _ _

theorem mdpSymAddr_52 (pl : LinkPlacement) :
    mdpSymAddr pl 52 = pl.atomAddr cst8_off18AtomId := by
  dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
  simp only [Nat.reduceBEq]; exact LinkPlacement.resolveTarget_atom_zero _ _

theorem mdpSymAddr_53 (pl : LinkPlacement) :
    mdpSymAddr pl 53 = pl.atomAddr cst8_off10AtomId := by
  dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
  simp only [Nat.reduceBEq]; exact LinkPlacement.resolveTarget_atom_zero _ _

theorem mdpSymAddr_54 (pl : LinkPlacement) :
    mdpSymAddr pl 54 = pl.atomAddr cst8_off50AtomId := by
  dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
  simp only [Nat.reduceBEq]; exact LinkPlacement.resolveTarget_atom_zero _ _

theorem mdpSymAddr_56 (pl : LinkPlacement) :
    mdpSymAddr pl 56 = pl.atomAddr libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId := by
  dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
  simp only [Nat.reduceBEq]; exact LinkPlacement.resolveTarget_atom_zero _ _

private theorem mdp_jt_slice_eq {idx : Nat} (hle : idx ≤ 14) :
    idx + 1 ≤ messageDecryptPrekeyJtAtom.size ∧
    (messageDecryptPrekeyJtAtom.bytes.drop idx).take 1 =
      [messageDecryptPrekeyJtAtom.bytes.getD idx 0#8] := by
  have hdec : ∀ i : Nat, i ≤ 14 →
      i + 1 ≤ messageDecryptPrekeyJtAtom.size ∧
      (messageDecryptPrekeyJtAtom.bytes.drop i).take 1 =
        [messageDecryptPrekeyJtAtom.bytes.getD i 0#8] := by decide
  exact hdec idx hle

theorem hrm_ctx_mdp_jt_byte {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliHrmLoadedCtx pl) (idx : Nat) (hle : idx ≤ 14) :
    ctx ⊢ ptsToU8 (pl.atomAddr libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId +
      BitVec.ofNat 64 idx) .discarded (messageDecryptPrekeyJtAtom.bytes.getD idx 0#8) := by
  have ⟨hsz, hdrop⟩ := mdp_jt_slice_eq hle
  have hslice := Entails.trans (hrm_ctx_mdp_jt h)
    (roDataAtomLoaded_extract_slice (atom := messageDecryptPrekeyJtAtom) (pl := pl)
      (off := idx) (len := 1) hsz rfl (by decide))
  rw [hdrop] at hslice
  exact hslice

/-! ## 2. Archived-Session Merge-Loop SSA Arguments & Tag Dispatch (`b323..b329`) -/

private def HeldCtx (P : SepProp) : SepProp := P

private theorem heldCtx_intro (P : SepProp) : P ⊢ HeldCtx P := Entails.rfl

private theorem heldCtx_elim (P : SepProp) : HeldCtx P ⊢ P := Entails.rfl

/-- Shared 12-argument SSA state carried across the archived-session merge loop (`b323`/`b324`). -/
@[expose] def mdpPrevLoopArgs (ab : AllocaId → BitVec 64) (a : MdpArgs) (prevBuf : BitVec 64)
    (v8 v9 : BitVec 128) : List Val :=
  [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 prevBuf,
   .int .w64 (ab 0 + 0x940#64), .int .w64 1#64, .int .w64 (ab 0 + 0xc90#64),
   .int .w64 (ab 0 + 0x940#64), .int .w64 (ab 0 + 0xa88#64),
   .int .w64 (ab 0 + 0xaa0#64), .int .w64 0#64, .v128 v8, .v128 v9]

/-- Target block IDs of the `b329` jump table (`0..14`) for the 11 active `SessionStructure` fields. -/
@[expose] def mdpPrevSwitchTarget : Nat → ProofLib.V4.BlockId
  | 0 => 330 | 1 => 358 | 2 => 356 | 3 => 352 | 4 => 336
  | 5 => 342 | 6 => 360 | 9 => 374 | 10 => 370 | 12 => 334 | 14 => 340
  | _ => 354

private theorem mdp_wpOps_assert_true {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {c : Bool} {env : List Val} {k : List Val → SepProp}
    (hc : c = true) :
    k (.bool c :: env) ⊢ mdpWpOps pl ctx m pops sops ab [.assert 0] (.bool c :: env) k := by
  subst hc
  dsimp only [mdpWpOps, wpOps, ProofLib.V4.wpOp, ProofLib.V4.envGet, Val.asBool]
  exact pure_sepConj_intro_left rfl Entails.rfl

private theorem mdp_jt_byte_val (idx : Nat) :
    (idx = 0 → messageDecryptPrekeyJtAtom.bytes.getD idx 0#8 = 0#8) ∧
    (idx = 1 → messageDecryptPrekeyJtAtom.bytes.getD idx 0#8 = 68#8) ∧
    (idx = 2 → messageDecryptPrekeyJtAtom.bytes.getD idx 0#8 = 63#8) ∧
    (idx = 3 → messageDecryptPrekeyJtAtom.bytes.getD idx 0#8 = 53#8) ∧
    (idx = 4 → messageDecryptPrekeyJtAtom.bytes.getD idx 0#8 = 11#8) ∧
    (idx = 5 → messageDecryptPrekeyJtAtom.bytes.getD idx 0#8 = 22#8) ∧
    (idx = 6 → messageDecryptPrekeyJtAtom.bytes.getD idx 0#8 = 73#8) ∧
    (idx = 9 → messageDecryptPrekeyJtAtom.bytes.getD idx 0#8 = 124#8) ∧
    (idx = 10 → messageDecryptPrekeyJtAtom.bytes.getD idx 0#8 = 118#8) ∧
    (idx = 12 → messageDecryptPrekeyJtAtom.bytes.getD idx 0#8 = 6#8) ∧
    (idx = 14 → messageDecryptPrekeyJtAtom.bytes.getD idx 0#8 = 17#8) := by
  refine ⟨fun h => by subst h; decide, fun h => by subst h; decide, fun h => by subst h; decide,
    fun h => by subst h; decide, fun h => by subst h; decide, fun h => by subst h; decide,
    fun h => by subst h; decide, fun h => by subst h; decide, fun h => by subst h; decide,
    fun h => by subst h; decide, fun h => by subst h; decide⟩

private theorem mdp_wpTerm_switch_arm {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {scrut : ProofLib.V4.VarId} {arms : List (ProofLib.V4.BlockId × List ProofLib.V4.VarId)}
    {defTgt : Option (ProofLib.V4.BlockId × List ProofLib.V4.VarId)} {env : List Val}
    {tgt : ProofLib.V4.BlockId} {armArgs : List ProofLib.V4.VarId} {vals : List Val}
    (hArm : arms[(ProofLib.V4.envGet env scrut).asNat]? = some (tgt, armArgs))
    (hVals : ProofLib.V4.envGetList env armArgs = vals) :
    mdpWpBlock pl ctx m pops sops ab retPost tailPost tgt vals ⊢
      ProofLib.V4.wpTerm
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ProofLib.Core.V5.MidProg.empty
          (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (mdpEnvCtx pl ctx m pops sops) 329
        (mdpWpBlock pl ctx m pops sops ab retPost tailPost) retPost tailPost
        (.switch scrut arms defTgt) env := by
  dsimp only [ProofLib.V4.wpTerm]; rw [hArm]; dsimp only; rw [hVals]
  change _ ⊢ emp ∗ _
  rw [AtomSep.emp_sepConj]; exact Entails.rfl

private theorem mdp_jt_assert_eq (base : BitVec 64) {idx off : Nat} {b : BitVec 8}
    (hb : messageDecryptPrekeyJtAtom.bytes.getD idx 0#8 = b)
    (heq : 8612#64 + (b.zeroExtend 64 <<< 2) = BitVec.ofNat 64 off) :
    (base + 8612#64 + (BitVec.zeroExtend 64 (messageDecryptPrekeyJtAtom.bytes.getD idx 0#8) <<< 2) ==
      base + BitVec.ofNat 64 off) = true := by
  rw [hb, BitVec.add_assoc, heq]; simp

set_option maxHeartbeats 400000 in
/-- Steps one single-byte protobuf tag (`b324 -> b325 -> b326 -> b327 -> b328 -> b329 -> target`)
for any of the 11 active `SessionStructure` fields (`idx ∈ {0,1,2,3,4,5,6,9,10,12,14}`). -/
theorem mdp_step_tag_b324 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    (tagByte : BitVec 8) (tagVal wireVal : BitVec 64) (idx : Nat)
    (prevBuf curPtr : BitVec 64) (dq : Dfrac) (afterTag : List (BitVec 8))
    (pa sa : Nat) (v8 v9 : BitVec 128)
    (htag_lt : tagByte.toNat < 128)
    (htag_ze : tagByte.zeroExtend 64 = tagVal)
    (hwire_eq : tagVal &&& 7#64 = wireVal)
    (hwire_lt : wireVal < 6#64)
    (hidx_active : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨
      idx = 6 ∨ idx = 9 ∨ idx = 10 ∨ idx = 12 ∨ idx = 14)
    (hfn_nz : BitVec.truncate 32 tagVal >>> 3 ≠ 0#32)
    (hidx_eq : (BitVec.truncate 32 tagVal >>> 3) - 1#32 = BitVec.ofNat 32 idx)
    (hlen62 : (tagByte :: afterTag).length < 2 ^ 62)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa) :
    (ctx ∗
     CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) curPtr (tagByte :: afterTag) ∗
     ptsTo curPtr dq (tagByte :: afterTag) ∗
     m.Heap pa sa ∗
     (∀ₛ v8' v9' : BitVec 128,
       (ctx ∗
        CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) (curPtr + 1#64) afterTag ∗
        ptsTo curPtr dq (tagByte :: afterTag) ∗
        m.Heap pa sa) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost (mdpPrevSwitchTarget idx)
         ([.int .w64 wireVal] ++ mdpPrevLoopArgs ab a prevBuf v8' v9'))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 324
      (mdpPrevLoopArgs ab a prevBuf v8 v9) := by
  have hdec := decodeVarint_tag_byte htag_lt afterTag
  have hcur_nz : ab 0 + 0xbf8#64 ≠ 0#64 := by rcases hab with ⟨_, _, _, hb, _⟩; bv_omega
  have hcur_al : (ab 0 + 0xbf8#64).toNat % 8 = 0 := by rcases hab with ⟨_, _, h16, hb, _⟩; bv_omega
  have hidx_le : idx ≤ 14 := by rcases hidx_active with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hjt_eq : ptsToU8 (pl.atomAddr libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId +
      BitVec.ofNat 64 idx) .discarded (messageDecryptPrekeyJtAtom.bytes.getD idx 0#8) =
      ptsToU8 ((ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ProofLib.Core.V5.MidProg.empty
        (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
        (mdpEnvCtx pl ctx m pops sops) 56 + BitVec.ofNat 64 idx) .discarded
        (messageDecryptPrekeyJtAtom.bytes.getD idx 0#8) := by
    change ptsToU8 _ _ _ = ptsToU8 (mdpSymAddr pl 56 + BitVec.ofNat 64 idx) _ _
    rw [mdpSymAddr_56]
  have hheld_jt : HeldCtx ctx ⊢ HeldCtx ctx ∗
      ptsToU8 ((ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ProofLib.Core.V5.MidProg.empty
        (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
        (mdpEnvCtx pl ctx m pops sops) 56 + BitVec.ofNat 64 idx) .discarded
        (messageDecryptPrekeyJtAtom.bytes.getD idx 0#8) := by
    rw [← hjt_eq]; dsimp only [HeldCtx]
    exact Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ (hrm_ctx_mdp_jt_byte E.hctx idx hidx_le))
  ipm enter as [hctx, hcur, hpts, hheap, hk]
  ipm have hheld consuming [hctx] by heldCtx_intro ctx
  v5_ipm_do (prog_enter; prog_steps)
  mdp_exec 55, 12, 1, 2,
    (handshake_decode_varint_some_ok m (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) curPtr dq
      (tagByte :: afterTag) afterTag (tagByte.zeroExtend 64) pa sa
      E.hpl E.hctx E.hproto.wire (E.hs.decode_varint_slow_ok _ _ _ .full dq _ pa sa)),
    handshakeDecodeVarintSomeSpec, [hcur, hpts, hheap] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, hdec, by omega, hp72, hs72⟩
    · ipm frame
  ipm intro pure r0; ipm intro pure r1; ipm intro hpost
  ipm have [pure hres, hcur', hpts', hheap'] from hyp hpost
  rcases hres with ⟨hr0, hr1⟩
  have hr1_eq : r1 = tagVal := hr1.trans htag_ze
  have hlen_sub : (tagByte :: afterTag).length - afterTag.length = 1 := by simp
  ipm have hcur' consuming [hcur'] by
    Entails.of_eq (by rw [hlen_sub] :
      CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64)
        (curPtr + BitVec.ofNat 64 ((tagByte :: afterTag).length - afterTag.length)) afterTag =
      CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) (curPtr + 1#64) afterTag)
  subst hr0; rw [hr1_eq]
  mdp_step_ops
  v5_ipm_do prog_steps_block
  have hhi0' : (tagVal >>> 32 != 0#64) = false := by rw [← htag_ze]; bv_solve
  simp only [hhi0', Bool.false_eq_true, ↓reduceIte]
  v5_ipm_do prog_steps_block
  have hw_ule : (6#64).ule wireVal = false := by
    rw [BitVec.ule]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_false_iff_not]
    have := BitVec.lt_def.mp hwire_lt; simp at this; omega
  rw [hwire_eq, hw_ule]; simp only [Bool.false_eq_true, ↓reduceIte]
  v5_ipm_do prog_steps_block
  have hfn_nz' : (BitVec.truncate 32 tagVal >>> 3 == 0#32) = false :=
    beq_eq_false_iff_ne.mpr hfn_nz
  rw [hfn_nz']; simp only [Bool.false_eq_true, ↓reduceIte]
  v5_ipm_do prog_steps_block
  have hsub15 : BitVec.truncate 32 tagVal >>> 3 - 15#32 = BitVec.ofNat 32 idx - 14#32 := by
    have h1 := congrArg (· - 14#32) hidx_eq; simpa [BitVec.sub_sub] using h1
  rw [hidx_eq, hsub15]
  have hcond14 : ((14#32).ule (BitVec.ofNat 32 idx) && !BitVec.ofNat 32 idx - 14#32 == 0#32) = false := by
    rcases hidx_active with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hcond14]; simp only [Bool.false_eq_true, ↓reduceIte]
  ipm have [hheld, hjt] consuming [hheld] by hheld_jt
  ipm have hctx' consuming [hheld] by heldCtx_elim ctx
  have hzext : BitVec.zeroExtend 64 (BitVec.ofNat 32 idx) = BitVec.ofNat 64 idx := by
    rcases hidx_active with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hzext]
  rename_i v8' _hv8 v9' _hv9
  have hjb := mdp_jt_byte_val idx
  rcases hidx_active with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (ipm have hjt consuming [hjt] by
      Entails.of_eq (by rw [BitVec.add_zero] :
        ptsToU8 ((ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ProofLib.Core.V5.MidProg.empty
          (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
          (mdpEnvCtx pl ctx m pops sops) 56 + 0#64) .discarded _ =
        ptsToU8 ((ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ProofLib.Core.V5.MidProg.empty
          (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
          (mdpEnvCtx pl ctx m pops sops) 56) .discarded _))
    v5_ipm_do (prog_enter; prog_pure_n 3; prog_load; prog_pure_n 63)
    refine mdp_envs_rhs (mdp_wpOps_assert_true (mdp_jt_assert_eq _
      (by first | exact hjb.1 rfl | exact hjb.2.1 rfl | exact hjb.2.2.1 rfl
                | exact hjb.2.2.2.1 rfl | exact hjb.2.2.2.2.1 rfl | exact hjb.2.2.2.2.2.1 rfl
                | exact hjb.2.2.2.2.2.2.1 rfl | exact hjb.2.2.2.2.2.2.2.1 rfl
                | exact hjb.2.2.2.2.2.2.2.2.1 rfl | exact hjb.2.2.2.2.2.2.2.2.2.1 rfl
                | exact hjb.2.2.2.2.2.2.2.2.2.2 rfl)
      (by decide))) ?_
    refine mdp_envs_rhs (mdp_wpTerm_switch_arm rfl rfl) ?_
    ipm have hk1 consuming [H2] by AtomSep.sepForall_elim _ v8'
    ipm have hk2 consuming [hk1] by AtomSep.sepForall_elim _ v9'
    ipm goal apply hyp hk2
    ipm frame

set_option maxHeartbeats 400000 in
/-- Steps one single-byte protobuf tag from the loop header `b323` (`+0x2148`) through `b324..b329`
to the switch target block `mdpPrevSwitchTarget idx`. -/
theorem mdp_step_tag_b323 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    (tagByte : BitVec 8) (tagVal wireVal : BitVec 64) (idx : Nat)
    (prevBuf curPtr : BitVec 64) (dq : Dfrac) (afterTag : List (BitVec 8))
    (pa sa : Nat) (v8 v9 : BitVec 128)
    (htag_lt : tagByte.toNat < 128)
    (htag_ze : tagByte.zeroExtend 64 = tagVal)
    (hwire_eq : tagVal &&& 7#64 = wireVal)
    (hwire_lt : wireVal < 6#64)
    (hidx_active : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨
      idx = 6 ∨ idx = 9 ∨ idx = 10 ∨ idx = 12 ∨ idx = 14)
    (hfn_nz : BitVec.truncate 32 tagVal >>> 3 ≠ 0#32)
    (hidx_eq : (BitVec.truncate 32 tagVal >>> 3) - 1#32 = BitVec.ofNat 32 idx)
    (hlen62 : (tagByte :: afterTag).length < 2 ^ 62)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa) :
    (ctx ∗
     CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) curPtr (tagByte :: afterTag) ∗
     ptsTo curPtr dq (tagByte :: afterTag) ∗
     m.Heap pa sa ∗
     (∀ₛ v8' v9' : BitVec 128,
       (ctx ∗
        CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) (curPtr + 1#64) afterTag ∗
        ptsTo curPtr dq (tagByte :: afterTag) ∗
        m.Heap pa sa) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost (mdpPrevSwitchTarget idx)
         ([.int .w64 wireVal] ++ mdpPrevLoopArgs ab a prevBuf v8' v9'))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 323
      (mdpPrevLoopArgs ab a prevBuf v8 v9) := by
  ipm enter as [hctx, hcur, hpts, hheap, hk]
  dsimp only [CliProstBufCursorOwn] at *
  ipm have ⟨pure hcur_p, houter, hdata, hlenw⟩ from hyp hcur
  v5_ipm_do prog_steps_block
  have hlen_ne : (BitVec.ofNat 64 (tagByte :: afterTag).length == 0#64) = false :=
    beq_eq_false_iff_ne.mpr (ofNat64_ne_zero (by simp) (by omega))
  rw [hlen_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
  ipm have hcur_back consuming [houter, hdata, hlenw] by
    (show (ptsToU64 (ab 0 + 0xbf8#64) .full (ab 0 + 0x930#64) ∗
        ptsToU64 (ab 0 + 0x930#64) .full curPtr ∗
        ptsToU64 ((ab 0 + 0x930#64) + 8#64) .full (BitVec.ofNat 64 (tagByte :: afterTag).length)) ⊢
        CliProstBufCursorOwn (ab 0 + 0xbf8#64) (ab 0 + 0x930#64) curPtr (tagByte :: afterTag) by
      unfold CliProstBufCursorOwn; exact pure_sepConj_intro_left hcur_p Entails.rfl)
  ipm goal apply by mdp_step_tag_b324 E hab retPost tailPost a tagByte tagVal wireVal idx prevBuf
    curPtr dq afterTag pa sa v8 v9 htag_lt htag_ze hwire_eq hwire_lt hidx_active hfn_nz hidx_eq
    hlen62 hp72 hs72
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [hcur_back]; · ipm goal exact hcur_back
  ipm goal split left [hpts]; · ipm goal exact hpts
  ipm goal split left [hheap]; · ipm goal exact hheap
  dsimp only [CliProstBufCursorOwn, List.singleton_append]
  ipm goal exact H4

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a
