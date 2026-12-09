/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2c -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7i
import LibsignalBinary.Proofs.Protocol.CodecsPksm2b
import LibsignalBinary.Proofs.Protocol.CodecsPksm2
import LibsignalBinary.Proofs.Protocol.CodecsPksm3b
import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs

/-!
# `P028` (`PreKeySignalMessage::try_from`) Prologue & Top-Level Contracts (`Protocol.CodecsPksm3`)

Proves `+0x000..+0x0d8` of `PreKeySignalMessage::try_from` and composes the VDec decode loop
(`Protocol.CodecsPksm2`) and VDec post-decode pipeline (`Protocol.CodecsPksm3b`), exporting
parameterized (`pksm_try_from_sym_ok`) and wired (`pksm_try_from_wired_sym_ok`) contracts in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm3

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open AtomSep (SepProp SepPersistent Dfrac Entails AbiCallOk MachineRegs CalleeSavedPreserved Reaches StackBelow
  emp regsOwn ptsTo ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add sepExists
  sepExists_intro sepExists_mono pure_sepConj_intro_left pure_sepConj_elim_left realizeRODataBytes roDataAtomLoaded_realizes_bytes)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (preKyberVersion currentVersion)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (emptyProto pksmParse)
open LibsignalBinary.Generated.Protocol (cst8_offc8Atom cst16_off580Atom cst16_off590Atom cst16_off5a0Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx ProtocolAllocDropCtx ProtocolMergedRoCtx maxLogLevelFilterSym
  ro_alias_cst8_offc8 ro_alias_cst16_off580 ro_alias_cst16_off590 ro_alias_cst16_off5a0)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (
  ProtocolCodecsCoreCtx ProtocolCodecsCoreNoTryFromCtx protocolCodecsCoreCtx_to_noTryFrom
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord isSpeCopyTag)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProtocolProstPrimitives)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (Simd9To15Eq smStepPhys smStepSlots smPostPhys)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a (ro16SpeTag)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7i (pack_optU32_none pack_optVecU8_none)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7 (DecodeVarintSlowOk RdlReallocShrinkOk
  smTryFromPhysNeed smTryFromSlotsNeed smTryFromStackNeed signalMessageTryFromFullSpec signal_message_try_from_full_sym_ok)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmTryFromAtom signalMessageTryFromSym pksmTryFromSym
  PreKeySignalMessageOptOwn signalMessageTryFromSpec pksmTryFromSpec)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (pksmFieldsBounded_empty
  pksmPostPhys pksmPostSlots pksmLocalPhysNeed pksmLocalSlotsNeed pksmSubStackNeed pksmTryFromStackNeed
  bytesMergeStepPhys_mono pksmStepPhys_mono PksmCalleeSavedArea PksmProtoFieldsOwn PksmLoopRegs
  PksmPostLoopRegs vb_lt_48_iff vb_gt_79_iff pksmOptNone_of_copyTag)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2b (reaches_with_regs reaches_forget_any reaches_materialize_any)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2c (add_off_bd pksm_epilogue_at_51c PksmLoopJoinAt474 PksmProtoFieldsL)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2 (pksm_decode_loop_at_0f8)
open LibsignalBinary.Proofs.Protocol.CodecsPksm3b (pksm_join_at_474)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (ProtoDeser4LoopIface)

attribute [local irreducible] PreKeySignalMessageOptOwn PksmCalleeSavedArea

/-! ## 1. `P028` Heap/Stack Budgets, Monotonicity, & `.rodata` Helpers -/

@[expose] def pksmTryFromPhysNeed (bsLen smPhys : Nat) : Nat := pksmLocalPhysNeed bsLen + smPhys
@[expose] def pksmTryFromSlotsNeed (bsLen smSlots : Nat) : Nat := pksmLocalSlotsNeed bsLen + smSlots
@[expose] def pksmTryFromWiredPhysNeed (bsLen : Nat) : Nat := pksmTryFromPhysNeed bsLen (smTryFromPhysNeed bsLen)
@[expose] def pksmTryFromWiredSlotsNeed (bsLen : Nat) : Nat := pksmTryFromSlotsNeed bsLen (smTryFromSlotsNeed bsLen)
@[expose] def pksmTryFromWiredStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat := pksmTryFromStackNeed m (smTryFromStackNeed m)

theorem smTryFromPhysNeed_mono {a b : Nat} (hle : a ≤ b) : smTryFromPhysNeed a ≤ smTryFromPhysNeed b := by
  unfold smTryFromPhysNeed smPostPhys
  have h1 := Nat.mul_le_mul hle (pksmStepPhys_mono hle); have h2 := bytesMergeStepPhys_mono hle; omega

theorem smTryFromSlotsNeed_mono {a b : Nat} (hle : a ≤ b) : smTryFromSlotsNeed a ≤ smTryFromSlotsNeed b := by
  unfold smTryFromSlotsNeed; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) _

private theorem ro_cst8_offc8_pts {pl : LinkPlacement} {ctx : SepProp}
    (hpl : ProtocolPlacementCore pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst8_offc8Atom.id) .discarded (leBytes64 1#64) := by
  have hro : ctx ⊢ RODataAtomLoaded cst8_offc8Atom pl :=
    Entails.trans (Entails.trans hmerged (by unfold ProtocolMergedRoCtx; sep_cancel)) (ro_alias_cst8_offc8 hpl)
  have hb : realizeRODataBytes cst8_offc8Atom pl = leBytes64 1#64 := by change cst8_offc8Atom.bytes = leBytes64 1#64; decide
  exact hb ▸ Entails.trans hro (roDataAtomLoaded_realizes_bytes cst8_offc8Atom pl)

private theorem ro_cst16_580_pts {pl : LinkPlacement} {ctx : SepProp} (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst16_off580Atom.id) .discarded (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off580Atom))) := by
  have hro : ctx ⊢ RODataAtomLoaded cst16_off580Atom pl := Entails.trans (Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)) (ro_alias_cst16_off580 hpl)
  have hb : realizeRODataBytes cst16_off580Atom pl = leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off580Atom)) := by change cst16_off580Atom.bytes = _; decide
  exact hb ▸ Entails.trans hro (roDataAtomLoaded_realizes_bytes cst16_off580Atom pl)
private theorem ro_cst16_590_pts {pl : LinkPlacement} {ctx : SepProp} (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst16_off590Atom.id) .discarded (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off590Atom))) := by
  have hro : ctx ⊢ RODataAtomLoaded cst16_off590Atom pl := Entails.trans (Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)) (ro_alias_cst16_off590 hpl)
  have hb : realizeRODataBytes cst16_off590Atom pl = leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off590Atom)) := by change cst16_off590Atom.bytes = _; decide
  exact hb ▸ Entails.trans hro (roDataAtomLoaded_realizes_bytes cst16_off590Atom pl)
private theorem ro_cst16_5a0_pts {pl : LinkPlacement} {ctx : SepProp} (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst16_off5a0Atom.id) .discarded (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off5a0Atom))) := by
  have hro : ctx ⊢ RODataAtomLoaded cst16_off5a0Atom pl := Entails.trans (Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)) (ro_alias_cst16_off5a0 hpl)
  have hb : realizeRODataBytes cst16_off5a0Atom pl = leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off5a0Atom)) := by change cst16_off5a0Atom.bytes = _; decide
  exact hb ▸ Entails.trans hro (roDataAtomLoaded_realizes_bytes cst16_off5a0Atom pl)

private theorem ro16_580_ok : isSpeCopyTag (ro16SpeTag cst16_off580Atom) = true := by decide
private theorem ro16_590_ok : isSpeCopyTag (ro16SpeTag cst16_off590Atom) = true := by decide
private theorem ro16_5a0_ok : isSpeCopyTag (ro16SpeTag cst16_off5a0Atom) = true := by decide

private theorem q0_split_of_eq (sretPtr w1 : BitVec 64)
    (h128 : leBytes128 (w1 ++ vecNoneNicheWord) = leBytes64 vecNoneNicheWord ++ leBytes64 w1) :
    ptsTo sretPtr .full (leBytes128 (w1 ++ vecNoneNicheWord)) = (ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToU64 (sretPtr + 8#64) .full w1) := by
  rw [h128, ptsTo_append (by dsimp [leBytes64]; omega), show (leBytes64 vecNoneNicheWord).length = 8 from rfl]; rfl

private theorem lsr4_trunc8_eq (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b >>> 4))) = b >>> 4 := by bv_omega

/-! ## 2. `+0x000..+0x0d8` Prologue & Top-Level `P028` Verification Theorems -/

private theorem split_spF_608 (spF : BitVec 64) :
    ptsToUninit spF 608 = (ptsToUninit spF 496 ∗ ptsToUninit (spF + 0x1f0#64) 8 ∗ ptsToUninit (spF + 0x1f8#64) 8 ∗
      ptsToUninit (spF + 0x200#64) 16 ∗ ptsToUninit (spF + 0x210#64) 16 ∗ ptsToUninit (spF + 0x220#64) 16 ∗
      ptsToUninit (spF + 0x230#64) 16 ∗ ptsToUninit (spF + 0x240#64) 16 ∗ ptsToUninit (spF + 0x250#64) 16) := by
  rw [ptsToUninit_add (addr := spF) (m := 496) (n := 112) (by decide), ptsToUninit_add (addr := spF + 496#64) (m := 8) (n := 104) (by decide),
    ptsToUninit_add (addr := spF + 496#64 + 8#64) (m := 8) (n := 96) (by decide), ptsToUninit_add (addr := spF + 496#64 + 8#64 + 8#64) (m := 16) (n := 80) (by decide),
    ptsToUninit_add (addr := spF + 496#64 + 8#64 + 8#64 + 16#64) (m := 16) (n := 64) (by decide), ptsToUninit_add (addr := spF + 496#64 + 8#64 + 8#64 + 16#64 + 16#64) (m := 16) (n := 48) (by decide),
    ptsToUninit_add (addr := spF + 496#64 + 8#64 + 8#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 32) (by decide), ptsToUninit_add (addr := spF + 496#64 + 8#64 + 8#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_spF_496_init (spF : BitVec 64) :
    ptsToUninit spF 496 = (ptsToUninit spF 280 ∗ ptsToUninit (spF + 0x118#64) 16 ∗
      ptsToUninit (spF + 0x128#64) 8 ∗ ptsToUninit (spF + 0x130#64) 16 ∗ ptsToUninit (spF + 0x140#64) 8 ∗ ptsToUninit (spF + 0x148#64) 16 ∗
      ptsToUninit (spF + 0x158#64) 8 ∗ ptsToUninit (spF + 0x160#64) 16 ∗ ptsToUninit (spF + 0x170#64) 8 ∗ ptsToUninit (spF + 0x178#64) 16 ∗
      ptsToUninit (spF + 0x188#64) 4 ∗ ptsToUninit (spF + 0x18c#64) 4 ∗ ptsToUninit (spF + 0x190#64) 4 ∗ ptsToUninit (spF + 0x194#64) 4 ∗
      ptsToUninit (spF + 0x198#64) 4 ∗ ptsToUninit (spF + 0x19c#64) 4 ∗ ptsToUninit (spF + 0x1a0#64) 4 ∗ ptsToUninit (spF + 0x1a4#64) 4 ∗
      ptsToUninit (spF + 0x1a8#64) 8 ∗ ptsToUninit (spF + 0x1b0#64) 64) := by
  rw [ptsToUninit_add (addr := spF) (m := 280) (n := 216) (by decide), ptsToUninit_add (addr := spF + 280#64) (m := 16) (n := 200) (by decide),
    ptsToUninit_add (addr := spF + 280#64 + 16#64) (m := 8) (n := 192) (by decide), ptsToUninit_add (addr := spF + 280#64 + 16#64 + 8#64) (m := 16) (n := 176) (by decide),
    ptsToUninit_add (addr := spF + 280#64 + 16#64 + 8#64 + 16#64) (m := 8) (n := 168) (by decide), ptsToUninit_add (addr := spF + 280#64 + 16#64 + 8#64 + 16#64 + 8#64) (m := 16) (n := 152) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x158#64) (m := 8) (n := 144) (by decide), ptsToUninit_add (addr := spF + 0x158#64 + 8#64) (m := 16) (n := 128) (by decide),
    ptsToUninit_add (addr := spF + 0x158#64 + 8#64 + 16#64) (m := 8) (n := 120) (by decide), ptsToUninit_add (addr := spF + 0x158#64 + 8#64 + 16#64 + 8#64) (m := 16) (n := 104) (by decide),
    ptsToUninit_add (addr := spF + 0x158#64 + 8#64 + 16#64 + 8#64 + 16#64) (m := 4) (n := 100) (by decide), ptsToUninit_add (addr := spF + 0x158#64 + 8#64 + 16#64 + 8#64 + 16#64 + 4#64) (m := 4) (n := 96) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x190#64) (m := 4) (n := 92) (by decide), ptsToUninit_add (addr := spF + 0x190#64 + 4#64) (m := 4) (n := 88) (by decide),
    ptsToUninit_add (addr := spF + 0x190#64 + 4#64 + 4#64) (m := 4) (n := 84) (by decide), ptsToUninit_add (addr := spF + 0x190#64 + 4#64 + 4#64 + 4#64) (m := 4) (n := 80) (by decide),
    ptsToUninit_add (addr := spF + 0x190#64 + 4#64 + 4#64 + 4#64 + 4#64) (m := 4) (n := 76) (by decide), ptsToUninit_add (addr := spF + 0x190#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64) (m := 4) (n := 72) (by decide),
    ptsToUninit_add (addr := spF + 0x190#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64) (m := 8) (n := 64) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem bv64_sub1_eq {n : Nat} (h1 : 1 ≤ n) (h32 : n < 2 ^ 32) : BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  have htn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ht1 : (BitVec.ofNat 64 (n - 1)).toNat = n - 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ (BitVec.ofNat 64 n).toNat; omega), htn, ht1]; rfl

set_option maxHeartbeats 400000 in
private theorem pksm_valid_ver_at_07c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx Post : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (rb0 r07c : MachineRegs) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (vb : BitVec 8) (protoBs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed smPhys smSlots smStack : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hshrink : RdlReallocShrinkOk ctx m)
    (hsm_ok : ∀ sretSm sliceSm dqSm bsSm paSm saSm, bsSm.length ≤ (vb :: protoBs).length →
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx (signalMessageTryFromSpec m.Heap m.Block sretSm sliceSm dqSm bsSm paSm saSm smPhys smSlots smStack))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h608_sp : 608 ≤ rb0.sp.toNat) (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hbs32 : (vb :: protoBs).length < 2 ^ 32) (hslice_bd : slicePtr.toNat + (vb :: protoBs).length ≤ 2 ^ 64)
    (hnlt48 : ¬ (vb.zeroExtend 32 < 48#32)) (hngt79 : ¬ (79#32 < vb.zeroExtend 32))
    (hpost_empty_p : pksmPostPhys (vb :: protoBs).length + smPhys + (physAvail - physNeed) ≤ physAvail)
    (hpost_empty_s : pksmPostSlots + smSlots + (slotsAvail - slotsNeed) ≤ slotsAvail)
    (hr07c : r07c.sp = rb0.sp - 608#64 ∧ r07c.x29 = (rb0.sp - 608#64) + 0x200#64 ∧ r07c.x1 = BitVec.ofNat 64 (vb :: protoBs).length ∧
      r07c.x19 = sretPtr ∧ r07c.x21 = slicePtr ∧ r07c.x27 = vb.zeroExtend 64 ∧ Simd9To15Eq rb0 r07c)
    (hpost_out : ∀ paOut saOut, physAvail - physNeed ≤ paOut → slotsAvail - slotsNeed ≤ saOut →
      PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse (vb :: protoBs)) ∗ (ptsTo slicePtr dqSlice (vb :: protoBs) ∗ emp) ∗ m.Heap paOut saOut ⊢ Post)
    (hloop : ∀ (r0f8 : MachineRegs) (b0 : BitVec 8) (protoTail : List (BitVec 8)),
      protoBs = b0 :: protoTail →
      (rb0.sp - 608#64).toNat % 16 = 0 → (rb0.sp - 608#64).toNat + 608 ≤ 2 ^ 64 →
      (slicePtr + 1#64).toNat + (b0 :: protoTail).length ≤ 2 ^ 64 →
      (b0 :: protoTail).length ≤ (vb :: b0 :: protoTail).length →
      PksmLoopRegs rb0 r0f8 (rb0.sp - 608#64) sretPtr slicePtr (vb :: b0 :: protoTail).length vb →
      r0f8.x26 = (rb0.sp - 608#64) + 0x118#64 → r0f8.x25 = (rb0.sp - 608#64) + 0x120#64 →
      r0f8.x2 = BitVec.ofNat 64 (b0 :: protoTail).length →
      PksmLoopJoinAt474 ctx m rb0 (rb0.sp - 608#64) sretPtr slicePtr (slicePtr + 1#64) dqSlice
        (vb :: b0 :: protoTail).length (pksmSubStackNeed m smStack) vb (b0 :: protoTail)
        (pksmPostPhys (vb :: b0 :: protoTail).length + smPhys + (physAvail - physNeed))
        (pksmPostSlots + smSlots + (slotsAvail - slotsNeed))
        (ptsTo slicePtr dqSlice [vb] ∗ ptsToUninit sretPtr 248 ∗ emp)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (pksmTryFromStackNeed m smStack) ∗ Post) →
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x0f8#64)
        (ctx ∗ regsOwn r0f8 ∗ StackBelow (rb0.sp - 608#64) (pksmSubStackNeed m smStack) ∗
          PksmCalleeSavedArea (rb0.sp - 608#64) rb0 ∗ ptsToUninit (rb0.sp - 608#64) 280 ∗
          PksmProtoFieldsOwn m.Block (rb0.sp - 608#64) emptyProto ∗ ptsToUninit ((rb0.sp - 608#64) + 0x1b0#64) 64 ∗
          ptsToUninit ((rb0.sp - 608#64) + 0x1f8#64) 8 ∗
          ProstBufCursorOwn ((rb0.sp - 608#64) + 0x1a8#64) ((rb0.sp - 608#64) + 0x118#64)
            ((slicePtr + 1#64) + BitVec.ofNat 64 ((b0 :: protoTail).length - (b0 :: protoTail).length))
            (b0 :: protoTail) ∗
          ptsTo (slicePtr + 1#64) dqSlice (b0 :: protoTail) ∗ m.Heap physAvail slotsAvail ∗
          (ptsTo slicePtr dqSlice [vb] ∗ ptsToUninit sretPtr 248 ∗ emp))
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (pksmTryFromStackNeed m smStack) ∗ Post)) :
    let spF := rb0.sp - 608#64
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x07c#64)
      (ctx ∗ regsOwn r07c ∗ StackBelow spF (pksmSubStackNeed m smStack) ∗ PksmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 496 ∗ ptsToUninit (spF + 0x1f8#64) 8 ∗
        ptsToUninit sretPtr 248 ∗ ptsTo slicePtr dqSlice [vb] ∗ ptsTo (slicePtr + 1#64) dqSlice protoBs ∗ m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (pksmTryFromStackNeed m smStack) ∗ Post) := by
  intro spF
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  have h608_need : 608 ≤ pksmTryFromStackNeed m smStack := by unfold pksmTryFromStackNeed; omega
  have hsub_eq : pksmTryFromStackNeed m smStack - 608 = pksmSubStackNeed m smStack := by unfold pksmTryFromStackNeed; omega
  have hspF : spF.toNat + 608 ≤ 2 ^ 64 := by dsimp [spF]; bv_omega
  have hsp_al : spF.toNat % 16 = 0 := by
    dsimp only [spF]; have hle : (608#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; change 608 ≤ rb0.sp.toNat; omega
    rw [BitVec.toNat_sub_of_le hle]; change (rb0.sp.toNat - 608) % 16 = 0; omega
  rcases hr07c with ⟨hsp_r, hx29_r, hx1_r, hx19_r, hx21_r, hx27_r, hsimd_r⟩
  conv in (regsOwn r07c) =>
    rw [show r07c = { r07c with sp := spF, x29 := spF + 0x200#64, x1 := BitVec.ofNat 64 (vb :: protoBs).length, x19 := sretPtr, x21 := slicePtr, x27 := vb.zeroExtend 64 } by
      cases r07c; dsimp at hsp_r hx29_r hx1_r hx19_r hx21_r hx27_r; subst hsp_r hx29_r hx1_r hx19_r hx21_r hx27_r; rfl]
  rw [split_spF_496_init spF]
  refine reaches_materialize_any (spF + 0x130#64) 16 (by sep_frame; exact Entails.rfl) fun tKct htKct =>
    reaches_materialize_any (spF + 0x148#64) 16 (by sep_frame; exact Entails.rfl) fun tBk htBk =>
    reaches_materialize_any (spF + 0x160#64) 16 (by sep_frame; exact Entails.rfl) fun tIk htIk =>
    reaches_materialize_any (spF + 0x178#64) 16 (by sep_frame; exact Entails.rfl) fun tMsg htMsg =>
    reaches_materialize_any (spF + 0x18c#64) 4 (by sep_frame; exact Entails.rfl) fun tReg htReg =>
    reaches_materialize_any (spF + 0x194#64) 4 (by sep_frame; exact Entails.rfl) fun tPk htPk =>
    reaches_materialize_any (spF + 0x19c#64) 4 (by sep_frame; exact Entails.rfl) fun tSid htSid =>
    reaches_materialize_any (spF + 0x1a4#64) 4 (by sep_frame; exact Entails.rfl) fun tKpk htKpk => ?_
  sym_steps to 0x0b8
  have hsub1 : BitVec.ofNat 64 (protoBs.length + 1) - 1#64 = BitVec.ofNat 64 protoBs.length := by
    have h32' : protoBs.length + 1 < 2 ^ 32 := by simpa only [List.length_cons] using hbs32
    simpa using bv64_sub1_eq (n := protoBs.length + 1) (by omega) h32'
  rw [hsub1, show (spF + 512#64) - 232#64 = spF + 0x118#64 by bv_omega]
  have hp_empty :
      (ptsTo (spF + 0x128#64) .full (leBytes64 0xffffffffffffffff#64) ∗ ptsTo (spF + 0x130#64) .full tKct ∗
        ptsTo (spF + 0x140#64) .full (leBytes64 0xffffffffffffffff#64) ∗ ptsTo (spF + 0x148#64) .full tBk ∗
        ptsTo (spF + 0x158#64) .full (leBytes64 0xffffffffffffffff#64) ∗ ptsTo (spF + 0x160#64) .full tIk ∗
        ptsTo (spF + 0x170#64) .full (leBytes64 0xffffffffffffffff#64) ∗ ptsTo (spF + 0x178#64) .full tMsg ∗
        ptsTo (spF + 0x188#64) .full (leBytes32 0#32) ∗ ptsTo (spF + 0x18c#64) .full tReg ∗
        ptsTo (spF + 0x190#64) .full (leBytes32 0#32) ∗ ptsTo (spF + 0x194#64) .full tPk ∗
        ptsTo (spF + 0x198#64) .full (leBytes32 0#32) ∗ ptsTo (spF + 0x19c#64) .full tSid ∗
        ptsTo (spF + 0x1a0#64) .full (leBytes32 0#32) ∗ ptsTo (spF + 0x1a4#64) .full tKpk) ⊢ PksmProtoFieldsOwn m.Block spF emptyProto := by
    unfold PksmProtoFieldsOwn; dsimp only [emptyProto]
    have h1 := pack_optVecU8_none m.Block (slot := spF + 0x128#64) (add_off_bd (off := 0x128) (by omega)) htKct
    have h2 := pack_optVecU8_none m.Block (slot := spF + 0x140#64) (add_off_bd (off := 0x140) (by omega)) htBk
    have h3 := pack_optVecU8_none m.Block (slot := spF + 0x158#64) (add_off_bd (off := 0x158) (by omega)) htIk
    have h4 := pack_optVecU8_none m.Block (slot := spF + 0x170#64) (add_off_bd (off := 0x170) (by omega)) htMsg
    have h5 := pack_optU32_none (slot := spF + 0x188#64) (add_off_bd (off := 0x188) (by omega)) htReg
    have h6 := pack_optU32_none (slot := spF + 0x190#64) (add_off_bd (off := 0x190) (by omega)) htPk
    have h7 := pack_optU32_none (slot := spF + 0x198#64) (add_off_bd (off := 0x198) (by omega)) htSid
    have h8 := pack_optU32_none (slot := spF + 0x1a0#64) (add_off_bd (off := 0x1a0) (by omega)) htKpk
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢; dsimp only [vecNoneNicheWord] at h1 h2 h3 h4
    sep_rw [h1]; sep_rw [h2]; sep_rw [h3]; sep_rw [h4]; sep_rw [h5]; sep_rw [h6]; sep_rw [h7]; sep_rw [h8]; sep_frame
  let physOut := physAvail - physNeed
  let slotsOut := slotsAvail - slotsNeed
  have hjoin := pksm_join_at_474 (PostRest := emp) (PostBody := Post) m rb0 sretPtr slicePtr dqSlice vb protoBs
    smStack smPhys smSlots physOut slotsOut
    hpl hcore hcodecs halloc hratchet hlog hrt hm hshrink hlog_align hlog_bnd hsm_ok
    hsp0 h608_sp hsret hbs32 hslice_bd hnlt48 hngt79 hpost_out
  rw [show rb0.sp - 608#64 = spF from rfl,
      show 608 + pksmSubStackNeed m smStack = pksmTryFromStackNeed m smStack by unfold pksmTryFromStackNeed; omega] at hjoin
  cases protoBs with
  | nil =>
    sym_branch heq1
    sym_steps to 0x474; refine reaches_with_regs fun r474 hr474 => ?_
    refine reaches_forget_any (spF + 0x118#64) _ 16 rfl (by sep_frame; exact Entails.rfl) <|
      reaches_forget_any (spF + 0x1a8#64) _ 8 rfl (by sep_frame; exact Entails.rfl) ?_
    have hm72 : (ptsToUninit (spF + 0x1a8#64) 8 ∗ ptsToUninit (spF + 0x1b0#64) 64) = ptsToUninit (spF + 0x1a8#64) 72 := by
      rw [ptsToUninit_add (addr := spF + 0x1a8#64) (m := 8) (n := 64) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hs474 : PksmPostLoopRegs rb0 r474 spF sretPtr slicePtr (vb :: []).length vb := by rw [hr474]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hsimd_r⟩
    have hj0 := hjoin r474 physAvail slotsAvail hs474 hpost_empty_p hpost_empty_s
    refine Reaches.mono_pre ?_ (hj0 (by rw [hr474]) (pksmFieldsBounded_empty (vb :: []).length))
    sep_rw [hp_empty]; sep_rw [Entails.of_eq hm72]; sep_frame
  | cons b0 protoTail =>
    sym_branch heq1
    · exfalso; rw [beq_iff_eq] at heq1; have ht := congrArg BitVec.toNat heq1
      simp only [List.length_cons] at hbs32 ht
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change _ = 1 at ht; omega
    · refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn _ ∗ StackBelow spF (pksmSubStackNeed m smStack) ∗ PksmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 280 ∗ PksmProtoFieldsOwn m.Block spF emptyProto ∗
          ptsToUninit (spF + 0x1b0#64) 64 ∗ ptsToUninit (spF + 0x1f8#64) 8 ∗ ptsTo (spF + 0x118#64) .full (leBytes64 (slicePtr + 1#64) ++ leBytes64 (BitVec.ofNat 64 (b0 :: protoTail).length)) ∗
          ptsTo (spF + 0x1a8#64) .full (leBytes64 (spF + 0x118#64)) ∗ ptsTo (slicePtr + 1#64) dqSlice (b0 :: protoTail) ∗ m.Heap physAvail slotsAvail ∗
          (ptsTo slicePtr dqSlice [vb] ∗ ptsToUninit sretPtr 248 ∗ emp) by sep_rw [hp_empty]; sep_frame) ?_
      sym_steps to 0x0c8; apply Reaches.with_ctx_ptsTo_discarded (ro_cst8_offc8_pts hpl hmerged)
      sym_step; apply Reaches.drop_discarded_after_regs; sym_steps to 0x0f8; refine reaches_with_regs fun r0f8 hr0f8 => ?_
      let protoPtr := slicePtr + 1#64
      have hproto_bd : protoPtr.toNat + (b0 :: protoTail).length ≤ 2 ^ 64 :=
        add_off_bd (spF := slicePtr) (off := 1) (sz := (b0 :: protoTail).length) (by simpa [Nat.add_comm] using hslice_bd) (by simp)
      have hcur_pack : (ptsTo (spF + 0x118#64) .full (leBytes64 protoPtr ++ leBytes64 (BitVec.ofNat 64 (b0 :: protoTail).length)) ∗ ptsTo (spF + 0x1a8#64) .full (leBytes64 (spF + 0x118#64))) ⊢
          ProstBufCursorOwn (spF + 0x1a8#64) (spF + 0x118#64) (protoPtr + BitVec.ofNat 64 ((b0 :: protoTail).length - (b0 :: protoTail).length)) (b0 :: protoTail) := by
        unfold ProstBufCursorOwn; rw [Nat.sub_self, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ptsTo_append (by dsimp [leBytes64]; omega), show (leBytes64 protoPtr).length = 8 from rfl]
        refine pure_sepConj_intro_left ⟨add_off_bd (off := 0x1a8) (by omega), add_off_bd (off := 0x118) (by omega), hproto_bd⟩ (by dsimp [ptsToU64]; sep_frame)
      have hpbs_le : (b0 :: protoTail).length ≤ (vb :: b0 :: protoTail).length := by simp
      have hs_loop : PksmLoopRegs rb0 r0f8 spF sretPtr slicePtr (vb :: b0 :: protoTail).length vb := by
        refine ⟨by rw [hr0f8], by rw [hr0f8], by rw [hr0f8], by rw [hr0f8]; simp, by rw [hr0f8], by rw [hr0f8]; bv_omega, by rw [hr0f8]; dsimp only; decide, by rw [hr0f8], by rw [hr0f8]; dsimp only; decide, ?_⟩
        rw [hr0f8]; exact hsimd_r
      refine Reaches.mono_pre ?_
        (hloop r0f8 b0 protoTail rfl hsp_al hspF hproto_bd hpbs_le hs_loop
          (by rw [hr0f8]; dsimp only [spF]; bv_omega) (by rw [hr0f8]) (by rw [hr0f8]) hjoin)
      sep_rw [hcur_pack]; sep_frame

set_option maxHeartbeats 400000 in
/-- Core `P028` (`PreKeySignalMessage::try_from`) prologue (`+0x000..+0x0f8`) and `+0x474`/`+0x8ac`
join contract, parameterized by an arbitrary length predicate `lenPred`, budget quintuple
`(physNeed, slotsNeed, smPhys, smSlots, smStack)`, and `+0x0f8` decode-loop continuation `hloop`. -/
theorem pksm_try_from_core_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed smPhys smSlots smStack : Nat)
    (lenPred : Prop) (hlen32 : lenPred → bs.length < 2 ^ 32)
    (hpost_empty_p : lenPred → physNeed ≤ physAvail →
      pksmPostPhys bs.length + smPhys + (physAvail - physNeed) ≤ physAvail)
    (hpost_empty_s : lenPred → slotsNeed ≤ slotsAvail →
      pksmPostSlots + smSlots + (slotsAvail - slotsNeed) ≤ slotsAvail)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hshrink : RdlReallocShrinkOk ctx m)
    (hsm_ok : lenPred → ∀ sretSm sliceSm dqSm bsSm paSm saSm, bsSm.length ≤ bs.length →
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx (signalMessageTryFromSpec m.Heap m.Block sretSm sliceSm dqSm bsSm paSm saSm smPhys smSlots smStack))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hloop : ∀ (rb0 r0f8 : MachineRegs) (spF : BitVec 64) (vb b0 : BitVec 8)
      (protoTail : List (BitVec 8)) (finalPost : BitVec 64 → SepProp),
      bs = vb :: b0 :: protoTail → lenPred → (vb :: b0 :: protoTail).length < 2 ^ 32 →
      physNeed ≤ physAvail → slotsNeed ≤ slotsAvail →
      spF.toNat % 16 = 0 → spF.toNat + 608 < 2 ^ 64 →
      (slicePtr + 1#64).toNat + (b0 :: protoTail).length ≤ 2 ^ 64 →
      (b0 :: protoTail).length ≤ (vb :: b0 :: protoTail).length →
      PksmLoopRegs rb0 r0f8 spF sretPtr slicePtr (vb :: b0 :: protoTail).length vb →
      r0f8.x26 = spF + 0x118#64 → r0f8.x25 = spF + 0x120#64 →
      r0f8.x2 = BitVec.ofNat 64 (b0 :: protoTail).length →
      PksmLoopJoinAt474 ctx m rb0 spF sretPtr slicePtr (slicePtr + 1#64) dqSlice
        (vb :: b0 :: protoTail).length (pksmSubStackNeed m smStack) vb (b0 :: protoTail)
        (pksmPostPhys (vb :: b0 :: protoTail).length + smPhys + (physAvail - physNeed))
        (pksmPostSlots + smSlots + (slotsAvail - slotsNeed))
        (ptsTo slicePtr dqSlice [vb] ∗ ptsToUninit sretPtr 248 ∗ emp) finalPost →
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x0f8#64)
        (ctx ∗ regsOwn r0f8 ∗ StackBelow spF (pksmSubStackNeed m smStack) ∗
          PksmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 280 ∗
          PksmProtoFieldsOwn m.Block spF emptyProto ∗ ptsToUninit (spF + 0x1b0#64) 64 ∗
          ptsToUninit (spF + 0x1f8#64) 8 ∗
          ProstBufCursorOwn (spF + 0x1a8#64) (spF + 0x118#64)
            ((slicePtr + 1#64) + BitVec.ofNat 64 ((b0 :: protoTail).length - (b0 :: protoTail).length))
            (b0 :: protoTail) ∗
          ptsTo (slicePtr + 1#64) dqSlice (b0 :: protoTail) ∗ m.Heap physAvail slotsAvail ∗
          (ptsTo slicePtr dqSlice [vb] ∗ ptsToUninit sretPtr 248 ∗ emp))
        finalPost) :
    AbiCallOk onExit (pl.atomAddr pksmTryFromAtom.id) ctx
      { stackNeed := pksmTryFromStackNeed m smStack
        pre := fun rb =>
          ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
            lenPred ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 248 ≤ 2 ^ 64 ∧
            slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
            physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
          ptsToUninit sretPtr 248 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
        post := fun _ _ =>
          ∃ₛ pa sa : Nat,
            ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
            PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗
            ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa } := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only
  sym_open_inv as ⟨hx8, hx0, hx1, hlen, _hsret_al, hsret, hslice_bd, hphys, hslots⟩
  have hbs32 : bs.length < 2 ^ 32 := hlen32 hlen
  conv in (regsOwn rb0) => rw [show rb0 = { rb0 with x0 := slicePtr, x1 := BitVec.ofNat 64 bs.length, x8 := sretPtr } by cases rb0; dsimp at hx0 hx1 hx8; subst hx0 hx1 hx8; rfl]
  have h608_need : 608 ≤ pksmTryFromStackNeed m smStack := by unfold pksmTryFromStackNeed; omega
  sym_stack_alloc 608; have h608_sp : 608 ≤ rb0.sp.toNat := by omega
  let spF := rb0.sp - 608#64; have hspF_def : spF = rb0.sp - 608#64 := rfl
  have hspF : spF.toNat + 608 < 2 ^ 64 := by dsimp [spF]; bv_omega
  have hsp_al : spF.toNat % 16 = 0 := by rw [hspF_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h608_sp)]; change (rb0.sp.toNat - 608) % 16 = 0; omega
  have hsub_eq : pksmTryFromStackNeed m smStack - 608 = pksmSubStackNeed m smStack := by unfold pksmTryFromStackNeed; omega
  rw [hsub_eq, ← hspF_def, split_spF_608 spF]; sym_steps to 0x028
  have hcallee_pack : (ptsTo (spF + 0x1f0#64) .full (leBytes64 (rb0.simd.v8.truncate 64)) ∗ ptsTo (spF + 0x200#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (spF + 0x210#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗ ptsTo (spF + 0x220#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
      ptsTo (spF + 0x230#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗ ptsTo (spF + 0x240#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
      ptsTo (spF + 0x250#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) = PksmCalleeSavedArea spF rb0 := by unfold PksmCalleeSavedArea; rfl
  let physOut := physAvail - physNeed; let slotsOut := slotsAvail - slotsNeed
  let Post : SepProp := ∃ₛ pa sa : Nat, ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗ PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa
  have hpost_out : ∀ paOut saOut, physOut ≤ paOut → slotsOut ≤ saOut → PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗ (ptsTo slicePtr dqSlice bs ∗ emp) ∗ m.Heap paOut saOut ⊢ Post := by
    intro paOut saOut hpaO hsaO
    let G : Nat → Nat → SepProp := fun pa sa => ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗ PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse bs) ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa
    refine Entails.trans ?_ (Entails.trans (sepExists_intro (G paOut) saOut) (sepExists_intro (fun pa => sepExists (G pa)) paOut))
    dsimp only [G]; exact pure_sepConj_intro_left ⟨hpaO, hsaO⟩ (by sep_frame)
  have hpost_none_avail : pksmParse bs = none → PreKeySignalMessageOptOwn m.Block sretPtr none ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail ⊢ Post := by
    intro hp0; have h := hpost_out physAvail slotsAvail (Nat.sub_le _ _) (Nat.sub_le _ _); rw [hp0] at h; exact Entails.trans (by sep_frame) h
  have hsret_sp1 : ptsToUninit sretPtr 248 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 1 ∗ ptsToUninit (sretPtr + 0x11#64) 39 ∗ ptsToUninit (sretPtr + 0x38#64) 192) := by
    rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 232) (by decide), ptsToUninit_add (addr := sretPtr + 16#64) (m := 1) (n := 231) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 1#64) (m := 39) (n := 192) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rcases bs with _ | ⟨vb, protoBs⟩
  · sym_branch hcbz
    have hsret_sp0 : ptsToUninit sretPtr 248 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 8 ∗ ptsToUninit (sretPtr + 0x18#64) 32 ∗ ptsToUninit (sretPtr + 0x38#64) 192) := by
      rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 232) (by decide), ptsToUninit_add (addr := sretPtr + 16#64) (m := 8) (n := 224) (by decide),
        ptsToUninit_add (addr := sretPtr + 16#64 + 8#64) (m := 32) (n := 192) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    conv => arg 3; rw [hsret_sp0]
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn _ ∗ ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 8 ∗ ptsToUninit (sretPtr + 0x18#64) 32 ∗ ptsToUninit (sretPtr + 0x38#64) 192 ∗
        StackBelow spF (pksmSubStackNeed m smStack) ∗ PksmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 496 ∗ ptsToUninit (spF + 0x1f8#64) 8 ∗ ptsTo slicePtr dqSlice [] ∗ m.Heap physAvail slotsAvail by
        sep_rw [Entails.of_eq hcallee_pack]; sep_frame) <|
      reaches_materialize_any (sretPtr + 0x18#64) 32 (by sep_frame; exact Entails.rfl) fun pad32 hpad32 =>
      reaches_materialize_any (sretPtr + 0x38#64) 192 (by sep_frame; exact Entails.rfl) fun tail192 ht192 => ?_
    sym_steps to 0x058; apply Reaches.with_ctx_ptsTo_discarded (ro_cst16_5a0_pts hpl hcodecs)
    sym_step; apply Reaches.drop_discarded_after_regs; sym_steps to 0x51c; refine reaches_with_regs fun r51c hr51c => ?_
    rw [q0_split_of_eq sretPtr _ (by decide)]
    have hj40 := (ptsTo_append (addr := sretPtr + 0x10#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := pad32) (by simp [hpad32])).symm
    rw [show (leBytes64 0#64).length = 8 by simp, show (sretPtr + 0x10#64) + 8#64 = sretPtr + 0x18#64 by bv_omega] at hj40
    have hpack := pksmOptNone_of_copyTag m.Block sretPtr (ro16SpeTag cst16_off5a0Atom) (leBytes64 0#64 ++ pad32) tail192 hsret ro16_5a0_ok (by simp [hpad32]) ht192
    refine Reaches.mono_pre ?_ (pksm_epilogue_at_51c rb0 r51c (pksmTryFromStackNeed m smStack) hcodecs hsp0 h608_sp h608_need (by rw [hr51c]; bv_omega) (by rw [hr51c]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (hpost_none_avail rfl))
    dsimp only [ptsToU64] at hpack ⊢; sep_rw [Entails.of_eq hj40]; sep_rw [hpack]; sep_frame
  · have h32' : protoBs.length + 1 < 2 ^ 32 := by simpa only [List.length_cons] using hbs32
    sym_branch hcbz
    · exfalso; rw [beq_iff_eq] at hcbz
      have ht := congrArg BitVec.toNat hcbz; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht
    · have hsplit_cons : ptsTo slicePtr dqSlice (vb :: protoBs) = (ptsTo slicePtr dqSlice [vb] ∗ ptsTo (slicePtr + 1#64) dqSlice protoBs) := by
        have h := ptsTo_append (addr := slicePtr) (dq := dqSlice) (bs1 := [vb]) (bs2 := protoBs) (by simp only [List.length_cons, List.length_nil] at hslice_bd ⊢; omega)
        rwa [show ([vb] : List (BitVec 8)).length = 1 from rfl] at h
      conv => arg 3; rw [hsplit_cons]
      sym_steps to 0x038
      by_cases hv3 : vb >>> 4 < preKyberVersion
      · sym_branch hhs
        · exfalso; revert hhs hv3; generalize vb = b; revert b; decide
        · conv => arg 3; rw [hsret_sp1]
          refine Reaches.mono_pre
            (show _ ⊢ ctx ∗ regsOwn _ ∗ ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 1 ∗ ptsToUninit (sretPtr + 0x11#64) 39 ∗ ptsToUninit (sretPtr + 0x38#64) 192 ∗
              StackBelow spF (pksmSubStackNeed m smStack) ∗ PksmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 496 ∗ ptsToUninit (spF + 0x1f8#64) 8 ∗
              ptsTo slicePtr dqSlice [vb] ∗ ptsTo (slicePtr + 1#64) dqSlice protoBs ∗ m.Heap physAvail slotsAvail by sep_rw [Entails.of_eq hcallee_pack]; sep_frame) <|
            reaches_materialize_any (sretPtr + 0x11#64) 39 (by sep_frame; exact Entails.rfl) fun pad39 hpad39 =>
            reaches_materialize_any (sretPtr + 0x38#64) 192 (by sep_frame; exact Entails.rfl) fun tail192 ht192 => ?_
          sym_steps to 0x044; apply Reaches.with_ctx_ptsTo_discarded (ro_cst16_590_pts hpl hcodecs)
          sym_step; apply Reaches.drop_discarded_after_regs; sym_steps to 0x51c; refine reaches_with_regs fun r51c hr51c => ?_
          rw [lsr4_trunc8_eq vb, q0_split_of_eq sretPtr _ (by decide)]
          have hj40 := (ptsTo_append (addr := sretPtr + 0x10#64) (dq := .full) (bs1 := [vb >>> 4]) (bs2 := pad39) (by simp [hpad39])).symm
          rw [show ([vb >>> 4] : List (BitVec 8)).length = 1 from rfl, show (sretPtr + 0x10#64) + 1#64 = sretPtr + 0x11#64 by bv_omega] at hj40
          have hpack := pksmOptNone_of_copyTag m.Block sretPtr (ro16SpeTag cst16_off590Atom) ((vb >>> 4) :: pad39) tail192 hsret ro16_590_ok (by simp [hpad39]) ht192
          have hp0 : pksmParse (vb :: protoBs) = none := by unfold pksmParse; simp [hv3]
          refine Reaches.mono_pre ?_ (pksm_epilogue_at_51c rb0 r51c (pksmTryFromStackNeed m smStack) hcodecs hsp0 h608_sp h608_need (by rw [hr51c]; bv_omega) (by rw [hr51c]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (hpost_none_avail hp0))
          dsimp only [ptsToU64] at hpack ⊢; sep_rw [Entails.of_eq hj40]; sep_rw [hpack]; sep_rw [Entails.of_eq hsplit_cons.symm]; sep_frame
      · have hnlt48 : ¬ (vb.zeroExtend 32 < 48#32) := fun h => hv3 ((vb_lt_48_iff vb).mp h)
        sym_branch hhs
        · sym_step; by_cases hv4 : currentVersion < vb >>> 4
          · have hgt79 : 79#32 < vb.zeroExtend 32 := (vb_gt_79_iff vb).mpr hv4
            sym_branch hls
            · exfalso; revert hls hgt79; generalize vb = b; revert b; decide
            · conv => arg 3; rw [hsret_sp1]
              refine Reaches.mono_pre
                (show _ ⊢ ctx ∗ regsOwn _ ∗ ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 1 ∗ ptsToUninit (sretPtr + 0x11#64) 39 ∗ ptsToUninit (sretPtr + 0x38#64) 192 ∗
                  StackBelow spF (pksmSubStackNeed m smStack) ∗ PksmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 496 ∗ ptsToUninit (spF + 0x1f8#64) 8 ∗
                  ptsTo slicePtr dqSlice [vb] ∗ ptsTo (slicePtr + 1#64) dqSlice protoBs ∗ m.Heap physAvail slotsAvail by sep_rw [Entails.of_eq hcallee_pack]; sep_frame) <|
                reaches_materialize_any (sretPtr + 0x11#64) 39 (by sep_frame; exact Entails.rfl) fun pad39 hpad39 =>
                reaches_materialize_any (sretPtr + 0x38#64) 192 (by sep_frame; exact Entails.rfl) fun tail192 ht192 => ?_
              sym_steps to 0x070; apply Reaches.with_ctx_ptsTo_discarded (ro_cst16_580_pts hpl hcodecs)
              sym_step; apply Reaches.drop_discarded_after_regs; sym_steps to 0x51c; refine reaches_with_regs fun r51c hr51c => ?_
              rw [lsr4_trunc8_eq vb, q0_split_of_eq sretPtr _ (by decide)]
              have hj40 := (ptsTo_append (addr := sretPtr + 0x10#64) (dq := .full) (bs1 := [vb >>> 4]) (bs2 := pad39) (by simp [hpad39])).symm
              rw [show ([vb >>> 4] : List (BitVec 8)).length = 1 from rfl, show (sretPtr + 0x10#64) + 1#64 = sretPtr + 0x11#64 by bv_omega] at hj40
              have hpack := pksmOptNone_of_copyTag m.Block sretPtr (ro16SpeTag cst16_off580Atom) ((vb >>> 4) :: pad39) tail192 hsret ro16_580_ok (by simp [hpad39]) ht192
              have hp0 : pksmParse (vb :: protoBs) = none := by unfold pksmParse; simp [hv3, hv4]
              refine Reaches.mono_pre ?_ (pksm_epilogue_at_51c rb0 r51c (pksmTryFromStackNeed m smStack) hcodecs hsp0 h608_sp h608_need (by rw [hr51c]; bv_omega) (by rw [hr51c]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (hpost_none_avail hp0))
              dsimp only [ptsToU64] at hpack ⊢; sep_rw [Entails.of_eq hj40]; sep_rw [hpack]; sep_rw [Entails.of_eq hsplit_cons.symm]; sep_frame
          · have hngt79 : ¬ (79#32 < vb.zeroExtend 32) := fun h => hv4 ((vb_gt_79_iff vb).mp h)
            sym_branch hls
            · refine reaches_with_regs fun r07c hr07c => ?_
              refine Reaches.mono_pre (by sep_rw [Entails.of_eq hcallee_pack]; sep_perm)
                (pksm_valid_ver_at_07c m rb0 r07c sretPtr slicePtr dqSlice vb protoBs
                  physAvail slotsAvail physNeed slotsNeed smPhys smSlots smStack
                  hpl hcore hcodecs halloc hratchet hmerged hlog hrt hm hshrink (hsm_ok hlen)
                  hlog_align hlog_bnd hsp0 h608_sp hsret hbs32 hslice_bd
                  hnlt48 hngt79 (hpost_empty_p hlen hphys) (hpost_empty_s hlen hslots)
                  (by rw [hr07c]; refine ⟨by bv_omega, by bv_omega, rfl, rfl, rfl, rfl, ?_⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                  hpost_out
                  (fun r0f8 b0 protoTail hpbs_eq hsp_al' _ hproto_bd hpbs_le hs_loop hx26 hx25 hx2 hjoin =>
                    hloop rb0 r0f8 spF vb b0 protoTail _ (by rw [hpbs_eq]) hlen
                      (by rw [← hpbs_eq]; exact hbs32) hphys hslots hsp_al' hspF hproto_bd hpbs_le
                      hs_loop hx26 hx25 hx2 hjoin))
            · exfalso; revert hls hngt79; generalize vb = b; revert b; decide
        · exfalso; revert hhs hnlt48; generalize vb = b; revert b; decide

private theorem pksm_try_from_exact_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail smPhys smSlots smStack : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hslow : DecodeVarintSlowOk ctx m) (hshrink : RdlReallocShrinkOk ctx m)
    (hsm_ok : ∀ sretSm sliceSm dqSm bsSm paSm saSm, bsSm.length ≤ bs.length →
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx (signalMessageTryFromSpec m.Heap m.Block sretSm sliceSm dqSm bsSm paSm saSm smPhys smSlots smStack))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.atomAddr pksmTryFromAtom.id) ctx
      (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs physAvail slotsAvail (pksmTryFromPhysNeed bs.length smPhys)
        (pksmTryFromSlotsNeed bs.length smSlots) (pksmTryFromStackNeed m smStack)) := by
  refine pksm_try_from_core_atom_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail
    (pksmTryFromPhysNeed bs.length smPhys) (pksmTryFromSlotsNeed bs.length smSlots)
    smPhys smSlots smStack (bs.length < 2 ^ 32) id
    (fun _ hphys => by unfold pksmTryFromPhysNeed pksmLocalPhysNeed at hphys ⊢; omega)
    (fun _ hslots => by unfold pksmTryFromSlotsNeed pksmLocalSlotsNeed at hslots ⊢; omega)
    hpl hcore hcodecs halloc hratchet hmerged hlog hrt hm hshrink (fun _ => hsm_ok)
    hlog_align hlog_bnd ?_
  intro rb0 r0f8 spF vb b0 protoTail finalPost hbs_eq _ hbs32 hphys hslots
    hsp_al hspF hproto_bd hpbs_le hs_loop hx26 hx25 hx2 hjoin
  subst hbs_eq
  let physOut := physAvail - pksmTryFromPhysNeed (vb :: b0 :: protoTail).length smPhys
  let slotsOut := slotsAvail - pksmTryFromSlotsNeed (vb :: b0 :: protoTail).length smSlots
  have hpa_loop : (b0 :: protoTail).length * smStepPhys (vb :: b0 :: protoTail).length +
      (pksmPostPhys (vb :: b0 :: protoTail).length + smPhys + physOut) ≤ physAvail := by
    have hm1 := Nat.mul_le_mul_right (smStepPhys (vb :: b0 :: protoTail).length) hpbs_le
    dsimp only [physOut]; unfold pksmTryFromPhysNeed pksmLocalPhysNeed at hphys ⊢; omega
  have hsa_loop : (b0 :: protoTail).length * smStepSlots +
      (pksmPostSlots + smSlots + slotsOut) ≤ slotsAvail := by
    have hm1 := Nat.mul_le_mul_right smStepSlots hpbs_le
    dsimp only [slotsOut]; unfold pksmTryFromSlotsNeed pksmLocalSlotsNeed at hslots ⊢; omega
  let L := ProtoDeser4LoopIface.ofStandard m (vb :: b0 :: protoTail).length
    (pksmSubStackNeed m smStack)
    (pksmPostPhys (vb :: b0 :: protoTail).length + smPhys + physOut)
    (pksmPostSlots + smSlots + slotsOut)
    (by unfold pksmSubStackNeed; exact Nat.le_max_left _ _) prost hslow
  have hp_L : PksmProtoFieldsOwn m.Block spF emptyProto =
      PksmProtoFieldsL L spF (physAvail, slotsAvail) emptyProto := rfl
  have hh_L : m.Heap physAvail slotsAvail = L.ops.LoopHeap (physAvail, slotsAvail) := rfl
  exact Reaches.mono_pre (by rw [hp_L, hh_L]; sep_frame)
    (pksm_decode_loop_at_0f8 L rb0 r0f8 spF sretPtr slicePtr (slicePtr + 1#64) dqSlice
      smStack vb b0 (b0 :: protoTail) protoTail emptyProto (physAvail, slotsAvail)
      (ptsTo slicePtr dqSlice [vb] ∗ ptsToUninit sretPtr 248 ∗ emp) finalPost
      hpl hcodecs wire hsp_al hspF (Nat.le_refl _) (Nat.le_refl _)
      (by rw [Nat.sub_self, List.drop_zero]) hpbs_le hbs32 hproto_bd
      (pksmFieldsBounded_empty _) rfl ⟨hpa_loop, hsa_loop⟩ hs_loop hx26 hx25 hx2 hjoin)

theorem pksm_try_from_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail smPhys smSlots smStack physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hslow : DecodeVarintSlowOk ctx m) (hshrink : RdlReallocShrinkOk ctx m)
    (hsm_ok : ∀ sretSm sliceSm dqSm bsSm paSm saSm, bsSm.length ≤ bs.length →
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx (signalMessageTryFromSpec m.Heap m.Block sretSm sliceSm dqSm bsSm paSm saSm smPhys smSlots smStack))
    (hphys : pksmTryFromPhysNeed bs.length smPhys ≤ physNeed := by omega) (hslots : pksmTryFromSlotsNeed bs.length smSlots ≤ slotsNeed := by omega)
    (hstk : pksmTryFromStackNeed m smStack ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr pksmTryFromAtom.id) ctx
      (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq hstk (fun _ => ?_) (fun _ _ => ?_)
    (pksm_try_from_exact_atom_ok m wire prost sretPtr slicePtr dqSlice bs physAvail slotsAvail smPhys smSlots smStack
      hpl hcore hcodecs halloc hratchet hmerged hlog hrt hm hslow hshrink hsm_ok hlog_align hlog_bnd)
  · dsimp only [pksmTryFromSpec]; exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, hp, hs⟩ => pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, by omega, by omega⟩ Entails.rfl
  · dsimp only [pksmTryFromSpec]; exact sepExists_mono fun pa => sepExists_mono fun sa => pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

theorem pksm_try_from_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail smPhys smSlots smStack physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hslow : DecodeVarintSlowOk ctx m) (hshrink : RdlReallocShrinkOk ctx m)
    (hsm_ok : ∀ sretSm sliceSm dqSm bsSm paSm saSm, bsSm.length ≤ bs.length →
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx (signalMessageTryFromSpec m.Heap m.Block sretSm sliceSm dqSm bsSm paSm saSm smPhys smSlots smStack))
    (hphys : pksmTryFromPhysNeed bs.length smPhys ≤ physNeed := by omega) (hslots : pksmTryFromSlotsNeed bs.length smSlots ≤ slotsNeed := by omega)
    (hstk : pksmTryFromStackNeed m smStack ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
      (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr pksmTryFromSym = pl.atomAddr pksmTryFromAtom.id from hpl.sym_56]
  exact pksm_try_from_atom_ok m wire prost sretPtr slicePtr dqSlice bs physAvail slotsAvail smPhys smSlots smStack physNeed slotsNeed stackNeed
    hpl hcore hcodecs halloc hratchet hmerged hlog hrt hm hslow hshrink hsm_ok hphys hslots hstk hlog_align hlog_bnd

theorem pksm_try_from_wired_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hslow : DecodeVarintSlowOk ctx m) (hshrink : RdlReallocShrinkOk ctx m)
    (hphys : pksmTryFromWiredPhysNeed bs.length ≤ physNeed := by omega) (hslots : pksmTryFromWiredSlotsNeed bs.length ≤ slotsNeed := by omega)
    (hstk : pksmTryFromWiredStackNeed m ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr pksmTryFromAtom.id) ctx
      (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine pksm_try_from_atom_ok m wire prost sretPtr slicePtr dqSlice bs physAvail slotsAvail
    (smTryFromPhysNeed bs.length) (smTryFromSlotsNeed bs.length) (smTryFromStackNeed m) physNeed slotsNeed stackNeed
    hpl hcore (Entails.trans hcodecs protocolCodecsCoreCtx_to_noTryFrom) halloc hratchet hmerged hlog hrt hm hslow hshrink (fun sretSm sliceSm dqSm bsSm paSm saSm hle => ?_) hphys hslots hstk hlog_align hlog_bnd
  have hp_le := smTryFromPhysNeed_mono hle; have hs_le := smTryFromSlotsNeed_mono hle
  refine AbiCallOk.conseq
    (spec := signalMessageTryFromFullSpec m.Heap m.Block sretSm sliceSm dqSm bsSm paSm saSm
      (smTryFromPhysNeed bsSm.length) (smTryFromSlotsNeed bsSm.length) (smTryFromStackNeed m))
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    (signal_message_try_from_full_sym_ok m wire prost sretSm sliceSm dqSm bsSm paSm saSm
      hpl hcore hcodecs halloc hratchet hmerged hlog hrt hm hslow hshrink hlog_align hlog_bnd)
  · dsimp only [signalMessageTryFromFullSpec, signalMessageTryFromSpec]; exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, hp, hs⟩ => pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, by omega, by omega⟩ Entails.rfl
  · dsimp only [signalMessageTryFromFullSpec, signalMessageTryFromSpec]; exact sepExists_mono fun pa => sepExists_mono fun sa => pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

theorem pksm_try_from_wired_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hslow : DecodeVarintSlowOk ctx m) (hshrink : RdlReallocShrinkOk ctx m)
    (hphys : pksmTryFromWiredPhysNeed bs.length ≤ physNeed := by omega) (hslots : pksmTryFromWiredSlotsNeed bs.length ≤ slotsNeed := by omega)
    (hstk : pksmTryFromWiredStackNeed m ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
      (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr pksmTryFromSym = pl.atomAddr pksmTryFromAtom.id from hpl.sym_56]
  exact pksm_try_from_wired_atom_ok m wire prost sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed
    hpl hcore hcodecs halloc hratchet hmerged hlog hrt hm hslow hshrink hphys hslots hstk hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.CodecsPksm3
