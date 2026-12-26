/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import GeneratedLean.ProtocolAtoms

/-!
# `P035` (`SignalMessage::try_from`) Loop Join Contracts & Shared Combinators (`CodecsWireMsg6d`)

Defines `smTryFromAtom`, `SmPostLoopRegs`, `SmLoopJoinAt3b8`, `SmErrJoinAt3b8`, `SmProtoFieldsL`,
and shared stack-bound / spatial extraction combinators for `P035` (`SignalMessage::try_from`)
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs
  StackBelow regsOwn ptsTo ptsToUninit Reaches
  sepConj_mono sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ProtoSignalMessage)
open CryptoVerification.LibsignalProtoCodec (recursionLimit protoSignalCodec)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorBoxOwn)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (OptU32WordAt)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  SmFieldsBounded smSubStackNeed SmCalleeSavedArea SmProtoFieldsOwn Simd9To15Eq SmLoopRegs
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (ProtoDeser4LoopIface)
open LibsignalBinary.Generated.Protocol (
  rNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom
)

abbrev smTryFromAtom :=
  rNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom

/-! ## 1. Post-Loop Join Contracts (`+0x3b8`) & Unified Field Layout -/

@[expose] def SmPostLoopRegs (rb0 r : MachineRegs)
    (spF sretPtr slicePtr : BitVec 64) (bsLen : Nat) (verByte : BitVec 8) : Prop :=
  r.sp = spF ∧ r.x19 = sretPtr ∧
  r.x20 = BitVec.ofNat 64 bsLen ∧ r.x21 = slicePtr ∧
  r.x26 = verByte.zeroExtend 64 ∧ Simd9To15Eq rb0 r

theorem SmLoopRegs.toPostLoop {rb0 r : MachineRegs}
    {spF sretPtr slicePtr : BitVec 64} {bsLen : Nat} {verByte : BitVec 8}
    (h : SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte) :
    SmPostLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

@[expose] def SmLoopJoinAt3b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl)
    (rb0 : MachineRegs) (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (bsLen : Nat) (verByte : BitVec 8) (protoBs : List (BitVec 8))
    (physOut slotsOut : Nat) (Frame : SepProp) (finalPost : BitVec 64 → SepProp) : Prop :=
  ∀ (r : MachineRegs) (pa sa : Nat),
    SmPostLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte →
    physOut ≤ pa → slotsOut ≤ sa →
    match protoSignalCodec.decode protoBs with
    | some pOut =>
      r.x24 = 0#64 → SmFieldsBounded bsLen pOut →
      Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x3b8#64)
        (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
          SmCalleeSavedArea spF rb0 ∗
          ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
          SmProtoFieldsOwn m.Block spF pOut ∗
          ptsToUninit (spF + 0x108#64) 56 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
          ptsTo protoPtr dqSlice protoBs ∗
          m.Heap pa sa ∗ Frame)
        finalPost
    | none =>
      r.x24 ≠ 0#64 → ∀ pErr : ProtoSignalMessage,
      Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x3b8#64)
        (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
          SmCalleeSavedArea spF rb0 ∗
          ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
          SmProtoFieldsOwn m.Block spF pErr ∗
          ptsToUninit (spF + 0x108#64) 56 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
          ProstDecodeErrorBoxOwn m.Block 4 r.x24 ∗
          ptsTo protoPtr dqSlice protoBs ∗
          m.Heap pa sa ∗ Frame)
        finalPost

/-- Error-only `+0x3b8` join at `(physOut, slotsOut)` (requiring `0` post-loop allocation headroom). -/
@[expose] def SmErrJoinAt3b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl)
    (rb0 : MachineRegs) (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (bsLen : Nat) (verByte : BitVec 8) (protoBs : List (BitVec 8))
    (physOut slotsOut : Nat) (Frame : SepProp) (finalPost : BitVec 64 → SepProp) : Prop :=
  protoSignalCodec.decode protoBs = none →
  ∀ (r : MachineRegs) (pa sa : Nat),
    SmPostLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte →
    physOut ≤ pa → slotsOut ≤ sa → r.x24 ≠ 0#64 → ∀ pErr : ProtoSignalMessage,
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x3b8#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
        SmProtoFieldsOwn m.Block spF pErr ∗
        ptsToUninit (spF + 0x108#64) 56 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        ProstDecodeErrorBoxOwn m.Block 4 r.x24 ∗
        ptsTo protoPtr dqSlice protoBs ∗
        m.Heap pa sa ∗ Frame)
      finalPost

theorem SmLoopJoinAt3b8.toErrJoin {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {rb0 : MachineRegs} {spF sretPtr slicePtr protoPtr : BitVec 64} {dqSlice : Dfrac}
    {bsLen : Nat} {verByte : BitVec 8} {protoBs : List (BitVec 8)}
    {physOut slotsOut : Nat} {Frame : SepProp} {finalPost : BitVec 64 → SepProp}
    (hjoin : SmLoopJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs physOut slotsOut Frame finalPost) :
    SmErrJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs physOut slotsOut Frame finalPost := by
  intro hnone r pa sa hs hpa hsa
  have hj := hjoin r pa sa hs hpa hsa
  rw [hnone] at hj
  exact hj

/-- Unified `SignalMessage` protobuf stack fields over `ProtoDeser4LoopIface`
(`0=ratchetKey`, `1=ciphertext`, `2=pqRatchet`, `3=addresses`). -/
@[expose] def SmProtoFieldsL {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    (spF : BitVec 64) (s : L.ops.State) (p : ProtoSignalMessage) : SepProp :=
  L.ops.OptVecSlot 0 s (spF + 0x98#64) p.ratchetKey ∗
  L.ops.OptVecSlot 1 s (spF + 0xb0#64) p.ciphertext ∗
  L.ops.OptVecSlot 2 s (spF + 0xc8#64) p.pqRatchet ∗
  L.ops.OptVecSlot 3 s (spF + 0xe0#64) p.addresses ∗
  OptU32WordAt (spF + 0xf8#64) .full p.counter ∗
  OptU32WordAt (spF + 0x100#64) .full p.previousCounter

theorem smProtoFieldsL_to_own {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    (spF : BitVec 64) (s : L.ops.State) (p : ProtoSignalMessage) :
    SmProtoFieldsL L spF s p ⊢ SmProtoFieldsOwn m.Block spF p := by
  unfold SmProtoFieldsL SmProtoFieldsOwn
  exact sepConj_mono (L.optVecSlot_to_own 0 s _ _)
    (sepConj_mono (L.optVecSlot_to_own 1 s _ _)
      (sepConj_mono (L.optVecSlot_to_own 2 s _ _)
        (sepConj_mono (L.optVecSlot_to_own 3 s _ _) Entails.rfl)))

/-! ## 2. Address Bounds, Spatial Helpers, & Sub-Stack Bounds -/

theorem add_off_bd {spF : BitVec 64} {off sz : Nat}
    (h : spF.toNat + (off + sz) ≤ 2 ^ 64) (hsz : 1 ≤ sz := by decide) :
    (spF + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have h1 : off < 2 ^ 64 := by omega
  have h2 : spF.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  omega

theorem reaches_sep_exists {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (body : α → SepProp) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ AtomSep.sepExists body ∗ F)
    (hk : ∀ x, Reaches onExit pc (body x ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_
  rw [sepExists_sepConj_left]
  exact Reaches.exists_left hk

theorem sm_subStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    32 + m.mallocStackNeed ≤ smSubStackNeed m ∧
    80 + 32 + m.mallocStackNeed ≤ smSubStackNeed m ∧
    96 + m.mallocStackNeed ≤ smSubStackNeed m ∧
    176 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ smSubStackNeed m ∧
    192 + m.mallocStackNeed ≤ smSubStackNeed m ∧
    224 + CodecsProstSpecs.prostBytesMergeSubStack m ≤ smSubStackNeed m ∧
    96 * (recursionLimit + 1) + 192 + m.mallocStackNeed ≤ smSubStackNeed m := by
  unfold smSubStackNeed CodecsProstSpecs.prostBytesMergeSubStack recursionLimit
  have hm0 : Nat.max m.mallocStackNeed m.reallocStackNeed ≤
      m.mallocStackNeed + m.reallocStackNeed :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm1 : Nat.max (32 + m.mallocStackNeed) (64 + m.reallocStackNeed) ≤
      64 + m.mallocStackNeed + m.reallocStackNeed :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm2 : Nat.max m.reallocStackNeed m.freeStackNeed ≤
      m.reallocStackNeed + m.freeStackNeed :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm3 : Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed) ≤
      m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm4 : Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤
      64 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed :=
    Nat.max_le.mpr ⟨by omega, hm3.trans (by omega)⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d
