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
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import

/-!
# `PreKeySignalMessage::try_from` Pure Codec Bridges, Frame Layout, & Helpers (`Protocol.CodecsPksm2a`)

Proves pure `Pksm` (`mergeProtoField`, `decodeProtoLoop`, `decodeProto`) field-length, fuel, and
version-byte equivalences, defines the `608`-byte stack frame layout and heap/stack budgets for
`P028` (`PreKeySignalMessage::try_from`), and provides `SignalProtocolErrorAnyOwn` / `SignalMessageOwn`
packing and byte-relocation lemmas in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm2a

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved Reaches
  emp ptsTo ptsToU64 ptsToUninit
  roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice
  ptsTo_append
  sepExists sepExists_intro sepExists_elim sepExists_mono
  sepExists_sepConj_left sepExists_sepConj_right
  sepImp_intro sepImp_mp
  sepConj_assoc emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left
  pure_sepConj_intro_left pure_sepConj_elim_left pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded ObjDataAtom)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (
  SignalProtocolError currentVersion preKyberVersion
)
open CryptoGames.LibsignalSessionApi (ProtoPreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeKey skipField recursionLimit
  mergeBytes mergeUint32
)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (
  emptyProto mergeProtoField decodeProtoLoop decodeProto
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord isSpeCopyTag isSpeStringTag
  RustVecU8Own OptVecU8Own
  SpeRuntimeVal SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (bytesMergeStepPhys prostBytesMergeSubStack)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (OptU32WordAt)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  Simd9To15Eq smStepPhys smStepSlots smSubStackNeed
  decodeKey_some_drop mergeBytes_some_suffix mergeUint32_some_suffix skipField_some_suffix
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  RelocAt reloc_ptsTo reloc_frame_r reloc_pair reloc_congr reloc_vecU8 pure_eq_emp
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (PreKeySignalMessageOptOwn)

/-! ## 1. Pure `Pksm` (`mergeProtoField`, `decodeProtoLoop`, `decodeProto`) & Wire Key Lemmas -/

/-- Every decoded `Some v` byte field in `ProtoPreKeySignalMessage` has length at most `maxLen`. -/
@[expose] def PksmFieldsBounded (maxLen : Nat) (p : ProtoPreKeySignalMessage) : Prop :=
  (∀ v, p.kyberCiphertext = some v → v.length ≤ maxLen) ∧
  (∀ v, p.baseKey = some v → v.length ≤ maxLen) ∧
  (∀ v, p.identityKey = some v → v.length ≤ maxLen) ∧
  (∀ v, p.message = some v → v.length ≤ maxLen)

theorem pksmFieldsBounded_empty (maxLen : Nat) : PksmFieldsBounded maxLen emptyProto := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ h <;> cases h

theorem pksm_mergeField_suffix_only {p p' : ProtoPreKeySignalMessage}
    {tag : Nat} {wt : WireType} {rest nextBs : List (BitVec 8)}
    (hok : mergeProtoField p tag wt rest = some (p', nextBs)) :
    nextBs.length ≤ rest.length ∧ nextBs = rest.drop (rest.length - nextBs.length) := by
  match tag with
  | 1 | 5 | 6 | 7 =>
    dsimp only [mergeProtoField] at hok
    cases hm : mergeUint32 wt rest with
    | none => rw [hm] at hok; cases hok
    | some _ => rw [hm] at hok; cases hok; exact mergeUint32_some_suffix hm
  | 2 | 3 | 4 | 8 =>
    dsimp only [mergeProtoField] at hok
    cases hm : mergeBytes wt rest with
    | none => rw [hm] at hok; cases hok
    | some _ => rw [hm] at hok; cases hok; exact (mergeBytes_some_suffix hm).2
  | 0 =>
    dsimp only [mergeProtoField] at hok
    cases hs : skipField (2 * rest.length + 2) recursionLimit 0 wt rest with
    | none => rw [hs] at hok; cases hok
    | some _ => rw [hs] at hok; cases hok; exact skipField_some_suffix _ _ _ _ _ _ hs
  | n + 9 =>
    dsimp only [mergeProtoField] at hok
    cases hs : skipField (2 * rest.length + 2) recursionLimit (n + 9) wt rest with
    | none => rw [hs] at hok; cases hok
    | some _ => rw [hs] at hok; cases hok; exact skipField_some_suffix _ _ _ _ _ _ hs

theorem pksm_mergeField_bounded {maxLen : Nat} {p p' : ProtoPreKeySignalMessage}
    {tag : Nat} {wt : WireType} {rest nextBs : List (BitVec 8)}
    (hp : PksmFieldsBounded maxLen p) (hrest : rest.length ≤ maxLen)
    (hok : mergeProtoField p tag wt rest = some (p', nextBs)) :
    PksmFieldsBounded maxLen p' := by
  match tag with
  | 1 | 5 | 6 | 7 =>
    dsimp only [mergeProtoField] at hok; cases hm : mergeUint32 wt rest with
    | none => rw [hm] at hok; cases hok
    | some _ => rw [hm] at hok; cases hok; exact hp
  | 2 =>
    dsimp only [mergeProtoField] at hok; cases hm : mergeBytes wt rest with
    | none => rw [hm] at hok; cases hok
    | some _ =>
      rw [hm] at hok; cases hok
      exact ⟨hp.1, fun _ h => by cases h; exact Nat.le_trans (mergeBytes_some_suffix hm).1 hrest,
        hp.2.2.1, hp.2.2.2⟩
  | 3 =>
    dsimp only [mergeProtoField] at hok; cases hm : mergeBytes wt rest with
    | none => rw [hm] at hok; cases hok
    | some _ =>
      rw [hm] at hok; cases hok
      exact ⟨hp.1, hp.2.1, fun _ h => by cases h; exact Nat.le_trans (mergeBytes_some_suffix hm).1 hrest,
        hp.2.2.2⟩
  | 4 =>
    dsimp only [mergeProtoField] at hok; cases hm : mergeBytes wt rest with
    | none => rw [hm] at hok; cases hok
    | some _ =>
      rw [hm] at hok; cases hok
      exact ⟨hp.1, hp.2.1, hp.2.2.1,
        fun _ h => by cases h; exact Nat.le_trans (mergeBytes_some_suffix hm).1 hrest⟩
  | 8 =>
    dsimp only [mergeProtoField] at hok; cases hm : mergeBytes wt rest with
    | none => rw [hm] at hok; cases hok
    | some _ =>
      rw [hm] at hok; cases hok
      exact ⟨fun _ h => by cases h; exact Nat.le_trans (mergeBytes_some_suffix hm).1 hrest,
        hp.2.1, hp.2.2.1, hp.2.2.2⟩
  | 0 =>
    dsimp only [mergeProtoField] at hok
    cases hs : skipField (2 * rest.length + 2) recursionLimit 0 wt rest with
    | none => rw [hs] at hok; cases hok
    | some _ => rw [hs] at hok; cases hok; exact hp
  | n + 9 =>
    dsimp only [mergeProtoField] at hok
    cases hs : skipField (2 * rest.length + 2) recursionLimit (n + 9) wt rest with
    | none => rw [hs] at hok; cases hok
    | some _ => rw [hs] at hok; cases hok; exact hp

theorem pksm_decodeLoop_fuel_irrel :
    ∀ (f1 f2 : Nat) (p : ProtoPreKeySignalMessage) (bs : List (BitVec 8)),
      bs.length ≤ f1 → bs.length ≤ f2 →
      decodeProtoLoop f1 p bs = decodeProtoLoop f2 p bs
  | f1, f2, _, [], _, _ => by cases f1 <;> cases f2 <;> rfl
  | 0, _, _, _ :: _, h1, _ => absurd h1 (by simp)
  | _ + 1, 0, _, _ :: _, _, h2 => absurd h2 (by simp)
  | f1 + 1, f2 + 1, p, b :: rest0, h1, h2 => by
    dsimp only [decodeProtoLoop]
    cases hdk : decodeKey (b :: rest0) with
    | none => rfl
    | some kr =>
      obtain ⟨⟨tag, wt⟩, rest⟩ := kr; obtain ⟨hlt, _⟩ := decodeKey_some_drop hdk
      dsimp only
      cases hmf : mergeProtoField p tag wt rest with
      | none => rfl
      | some pr =>
        obtain ⟨p', nextBs⟩ := pr; dsimp only
        obtain ⟨hn_le, _⟩ := pksm_mergeField_suffix_only hmf
        exact pksm_decodeLoop_fuel_irrel f1 f2 p' nextBs
          (by simp at h1 hlt; omega) (by simp at h2 hlt; omega)

theorem pksm_decodeLoop_fieldsBounded :
    ∀ (fuel maxLen : Nat) (p out : ProtoPreKeySignalMessage) (bs : List (BitVec 8)),
      bs.length ≤ maxLen → PksmFieldsBounded maxLen p →
      decodeProtoLoop fuel p bs = some out → PksmFieldsBounded maxLen out
  | 0, _, _, _, [], _, hp, h => by simp [decodeProtoLoop] at h; subst h; exact hp
  | _ + 1, _, _, _, [], _, hp, h => by simp [decodeProtoLoop] at h; subst h; exact hp
  | 0, _, _, _, _ :: _, _, _, h => by simp [decodeProtoLoop] at h
  | fuel + 1, maxLen, p, out, b :: rest0, hbs, hp, h => by
    dsimp only [decodeProtoLoop] at h
    cases hdk : decodeKey (b :: rest0) with
    | none => rw [hdk] at h; cases h
    | some kr =>
      obtain ⟨⟨tag, wt⟩, rest⟩ := kr; obtain ⟨hlt, _⟩ := decodeKey_some_drop hdk
      have hrest_le : rest.length ≤ maxLen := by simp at hbs hlt; omega
      rw [hdk] at h; dsimp only at h
      cases hmf : mergeProtoField p tag wt rest with
      | none => rw [hmf] at h; cases h
      | some pr =>
        obtain ⟨p', nextBs⟩ := pr; rw [hmf] at h; dsimp only at h
        exact pksm_decodeLoop_fieldsBounded fuel maxLen p' out nextBs
          (Nat.le_trans (pksm_mergeField_suffix_only hmf).1 hrest_le)
          (pksm_mergeField_bounded hp hrest_le hmf) h

theorem pksm_decode_fieldsBounded {maxLen : Nat} {protoBs : List (BitVec 8)}
    {p : ProtoPreKeySignalMessage}
    (hlen : protoBs.length ≤ maxLen) (hdec : decodeProto protoBs = some p) :
    PksmFieldsBounded maxLen p :=
  pksm_decodeLoop_fieldsBounded protoBs.length maxLen emptyProto p protoBs
    hlen (pksmFieldsBounded_empty maxLen) hdec

theorem wireType_ofNat_of_lt6 {n : Nat} (hlt : n < 6) :
    ∃ wt : WireType, WireType.ofNat? n = some wt ∧ wt.toNat = n := by
  match n with
  | 0 => exact ⟨.varint, rfl, rfl⟩
  | 1 => exact ⟨.sixtyFourBit, rfl, rfl⟩
  | 2 => exact ⟨.lengthDelimited, rfl, rfl⟩
  | 3 => exact ⟨.startGroup, rfl, rfl⟩
  | 4 => exact ⟨.endGroup, rfl, rfl⟩
  | 5 => exact ⟨.thirtyTwoBit, rfl, rfl⟩
  | _ + 6 => omega

theorem wireType_ofNat_of_ge6 {n : Nat} (hge : 6 ≤ n) : WireType.ofNat? n = none := by
  rcases n with _ | _ | _ | _ | _ | _ | _ <;> try omega
  rfl

theorem key_hi32_iff (k : BitVec 64) : (k >>> 32 == 0#64) = true ↔ k.toNat < 2 ^ 32 := by
  simp only [beq_iff_eq]
  have hlt : (k.toNat < 2 ^ 32) ↔ k < 0x100000000#64 := by rw [BitVec.lt_def]; rfl
  rw [hlt]; bv_omega

theorem key_and7_toNat (k : BitVec 64) : (k &&& 7#64).toNat = k.toNat % 8 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod k.toNat 3

theorem lsr_w_3_toNat {k : BitVec 64} (hk : k.toNat < 2 ^ 32) :
    ((k.truncate 32) >>> 3).toNat = k.toNat / 8 ∧ k.toNat / 8 < 2 ^ 29 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hk]
  exact ⟨by omega, by omega⟩

theorem vb_lt_48_iff (vb : BitVec 8) :
    (vb.zeroExtend 32 < 48#32) ↔ (vb >>> 4 < preKyberVersion) := by
  change vb.zeroExtend 32 < 48#32 ↔ vb >>> 4 < 3#8; bv_omega

theorem vb_gt_79_iff (vb : BitVec 8) :
    (79#32 < vb.zeroExtend 32) ↔ (currentVersion < vb >>> 4) := by
  change 79#32 < vb.zeroExtend 32 ↔ 4#8 < vb >>> 4; bv_omega

theorem vb_ge_64_iff {vb : BitVec 8} (_hlo : ¬ (vb.zeroExtend 32 < 48#32))
    (_hhi : ¬ (79#32 < vb.zeroExtend 32)) :
    (64#32 ≤ vb.zeroExtend 32) ↔ ¬ (vb >>> 4 ≤ preKyberVersion) := by
  change 64#32 ≤ vb.zeroExtend 32 ↔ ¬ (vb >>> 4 ≤ 3#8); bv_omega

theorem vb_lsr4_trunc8 (vb : BitVec 8) :
    (((vb.zeroExtend 32) >>> 4).zeroExtend 64).truncate 8 = vb >>> 4 := by
  bv_omega

/-! ## 2. `P028` `608`-Byte Stack Frame, Heap/Stack Budgets, & Branch Helpers -/

@[expose] def pksmPostPhys (bsLen : Nat) : Nat :=
  2 * bytesMergeStepPhys (Nat.max 72 bsLen)

@[expose] def pksmPostSlots : Nat := 72

@[expose] def pksmLocalPhysNeed (bsLen : Nat) : Nat :=
  bsLen * smStepPhys bsLen + pksmPostPhys bsLen

@[expose] def pksmLocalSlotsNeed (bsLen : Nat) : Nat :=
  bsLen * smStepSlots + pksmPostSlots

@[expose] def pksmSubStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (smStack : Nat) : Nat :=
  Nat.max (smSubStackNeed m) smStack

@[expose] def pksmTryFromStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (smStack : Nat) : Nat :=
  608 + pksmSubStackNeed m smStack

theorem bytesMergeStepPhys_mono {a b : Nat} (hle : a ≤ b) :
    bytesMergeStepPhys a ≤ bytesMergeStepPhys b := by
  unfold bytesMergeStepPhys Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  have hd : (a + 20 + (4096 - 1)) / 4096 ≤ (b + 20 + (4096 - 1)) / 4096 :=
    Nat.div_le_div_right (by omega)
  simp only [Nat.max_def]; split <;> split <;> omega

theorem pksmStepPhys_mono {a b : Nat} (hle : a ≤ b) :
    smStepPhys a ≤ smStepPhys b := by
  unfold smStepPhys
  have hab : Nat.max 72 (2 * a) ≤ Nat.max 72 (2 * b) := by
    simp only [Nat.max_def]; split <;> split <;> omega
  have h := bytesMergeStepPhys_mono hab
  omega

theorem pksmLocalPhysNeed_mono {a b : Nat} (hle : a ≤ b) :
    pksmLocalPhysNeed a ≤ pksmLocalPhysNeed b := by
  unfold pksmLocalPhysNeed pksmPostPhys
  have h1 : a * smStepPhys a ≤ b * smStepPhys b :=
    Nat.mul_le_mul hle (pksmStepPhys_mono hle)
  have hab : Nat.max 72 a ≤ Nat.max 72 b := by
    simp only [Nat.max_def]; split <;> split <;> omega
  have h2 := bytesMergeStepPhys_mono hab
  omega

theorem pksmLocalSlotsNeed_mono {a b : Nat} (hle : a ≤ b) :
    pksmLocalSlotsNeed a ≤ pksmLocalSlotsNeed b := by
  unfold pksmLocalSlotsNeed; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) _

theorem prostBytesMergeStack_le_smSub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    224 + prostBytesMergeSubStack m ≤ smSubStackNeed m := by
  unfold prostBytesMergeSubStack smSubStackNeed
  simp only [Nat.max_def]; split <;> split <;> split <;> omega

@[expose] def PksmCalleeSavedArea (spF : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsToU64 (spF + 0x1f0#64) .full (rb0.simd.v8.truncate 64) ∗
  ptsTo (spF + 0x200#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spF + 0x210#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (spF + 0x220#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (spF + 0x230#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (spF + 0x240#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spF + 0x250#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

@[expose] def PksmProtoFieldsOwn (block : BitVec 64 → Nat → SepProp)
    (spF : BitVec 64) (p : ProtoPreKeySignalMessage) : SepProp :=
  OptVecU8Own block (spF + 0x128#64) .full p.kyberCiphertext ∗
  OptVecU8Own block (spF + 0x140#64) .full p.baseKey ∗
  OptVecU8Own block (spF + 0x158#64) .full p.identityKey ∗
  OptVecU8Own block (spF + 0x170#64) .full p.message ∗
  OptU32WordAt (spF + 0x188#64) .full p.registrationId ∗
  OptU32WordAt (spF + 0x190#64) .full p.preKeyId ∗
  OptU32WordAt (spF + 0x198#64) .full p.signedPreKeyId ∗
  OptU32WordAt (spF + 0x1a0#64) .full p.kyberPreKeyId

@[expose] def PksmLoopRegs (rb0 r : MachineRegs)
    (spF sretPtr slicePtr : BitVec 64) (bsLen : Nat) (verByte : BitVec 8) : Prop :=
  r.sp = spF ∧ r.x29 = spF + 0x200#64 ∧ r.x19 = sretPtr ∧
  r.x20 = BitVec.ofNat 64 bsLen ∧ r.x21 = slicePtr ∧ r.x22 = spF + 0x128#64 ∧
  r.x23 = 1#64 ∧ r.x27 = verByte.zeroExtend 64 ∧
  r.simd.v8.truncate 64 = 1#64 ∧ Simd9To15Eq rb0 r

@[expose] def PksmPostLoopRegs (rb0 r : MachineRegs)
    (spF sretPtr slicePtr : BitVec 64) (bsLen : Nat) (verByte : BitVec 8) : Prop :=
  r.sp = spF ∧ r.x29 = spF + 0x200#64 ∧ r.x19 = sretPtr ∧
  r.x20 = BitVec.ofNat 64 bsLen ∧ r.x21 = slicePtr ∧
  r.x27 = verByte.zeroExtend 64 ∧ Simd9To15Eq rb0 r

theorem PksmLoopRegs.toPostLoop {rb0 r : MachineRegs}
    {spF sretPtr slicePtr : BitVec 64} {bsLen : Nat} {verByte : BitVec 8}
    (h : PksmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte) :
    PksmPostLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

theorem pksmLoopRegs_after_call {rb0 rPre rPost : MachineRegs}
    {spF sretPtr slicePtr : BitVec 64} {bsLen : Nat} {verByte : BitVec 8}
    (hs : PksmLoopRegs rb0 rPre spF sretPtr slicePtr bsLen verByte)
    (hcs : CalleeSavedPreserved rPre rPost) :
    PksmLoopRegs rb0 rPost spF sretPtr slicePtr bsLen verByte := by
  rcases hs with ⟨hsp, hx29, hx19, hx20, hx21, hx22, hx23, hx27, hd8,
    hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  rcases hcs with ⟨e19, e20, e21, e22, e23, _, _, _, e27, _, e29, esp,
    d8', d9', d10', d11', d12', d13', d14', d15'⟩
  exact ⟨esp.trans hsp, e29.trans hx29, e19.trans hx19,
    e20.trans hx20, e21.trans hx21, e22.trans hx22,
    e23.trans hx23, e27.trans hx27, d8'.trans hd8,
    d9'.trans hd9, d10'.trans hd10, d11'.trans hd11,
    d12'.trans hd12, d13'.trans hd13, d14'.trans hd14,
    d15'.trans hd15⟩

theorem simd9To15Eq_after_call {rb0 rPre rPost : MachineRegs}
    (hs : Simd9To15Eq rb0 rPre) (hcs : CalleeSavedPreserved rPre rPost) :
    Simd9To15Eq rb0 rPost := by
  rcases hs with ⟨d9, d10, d11, d12, d13, d14, d15⟩
  rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    d9', d10', d11', d12', d13', d14', d15'⟩
  exact ⟨d9'.trans d9, d10'.trans d10, d11'.trans d11, d12'.trans d12,
    d13'.trans d13, d14'.trans d14, d15'.trans d15⟩

theorem cmp1_slt_niche : ConditionHolds .LT (AtomSep.subPState vecNoneNicheWord 1#64) = true := by
  decide

theorem cmp1_slt_zero : ConditionHolds .LT (AtomSep.subPState 0#64 1#64) = true := by
  decide

private theorem ofNat64_range {cap : Nat} (hpos : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    1#64 ≤ BitVec.ofNat 64 cap ∧ BitVec.ofNat 64 cap < 0x8000000000000000#64 := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  constructor <;> [rw [BitVec.le_def]; rw [BitVec.lt_def]] <;> rw [htn]
  · exact hpos
  · exact h63

private theorem ofNat64_lt_pow63 {cap : Nat} (h63 : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap < 0x8000000000000000#64 := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h63

theorem cmp1_slt_pos {cap : Nat} (hpos : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    ConditionHolds .LT (AtomSep.subPState (BitVec.ofNat 64 cap) 1#64) = false := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [AtomSep.conditionHolds_LT_subPState]; unfold BitVec.slt
  rw [decide_eq_false_iff_not, BitVec.toInt, BitVec.toInt, htn,
    show (1#64 : BitVec 64).toNat = 1 from rfl]
  split <;> split <;> omega

theorem sub1_cmn3_hi_niche :
    ConditionHolds .HI (AtomSep.addPState (vecNoneNicheWord - 1#64) 3#64) = true := by decide

theorem sub1_cmn3_hi_zero :
    ConditionHolds .HI (AtomSep.addPState (0#64 - 1#64) 3#64) = true := by decide

theorem sub1_cmn3_hi_pos {cap : Nat} (hpos : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    ConditionHolds .HI (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false := by
  have htn : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := by
    rw [BitVec.toNat_sub_of_le]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    · exact (ofNat64_range hpos h63).1
  unfold AtomSep.addPState
  change (ConditionHolds .CS (AtomSep.AddWithCarry (BitVec.ofNat 64 cap - 1#64) 3#64 false).2 &&
    !(ConditionHolds .EQ (AtomSep.AddWithCarry (BitVec.ofNat 64 cap - 1#64) 3#64 false).2)) = false
  rw [AtomSep.conditionHolds_CS_add, Bool.and_eq_false_iff]
  left; rw [decide_eq_false_iff_not, htn]; change ¬ (2 ^ 64 ≤ (cap - 1) + 3); omega

theorem sub1_cmn2_hs_niche :
    ConditionHolds .CS (AtomSep.addPState (vecNoneNicheWord - 1#64) 2#64) = true := by decide

theorem sub1_cmn2_hs_zero :
    ConditionHolds .CS (AtomSep.addPState (0#64 - 1#64) 2#64) = true := by decide

theorem sub1_cmn2_hs_pos {cap : Nat} (hpos : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    ConditionHolds .CS (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 2#64) = false := by
  have htn : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := by
    rw [BitVec.toNat_sub_of_le]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    · exact (ofNat64_range hpos h63).1
  unfold AtomSep.addPState
  rw [AtomSep.conditionHolds_CS_add, decide_eq_false_iff_not, htn]
  change ¬ (2 ^ 64 ≤ (cap - 1) + 2); omega

theorem cmn2_ne_niche :
    ConditionHolds .NE (AtomSep.addPState vecNoneNicheWord 2#64) = true := by decide

theorem cmn2_ne_cap {cap : Nat} (h63 : cap < 2 ^ 63) :
    ConditionHolds .NE (AtomSep.addPState (BitVec.ofNat 64 cap) 2#64) = true := by
  have hw := ofNat64_lt_pow63 h63
  generalize BitVec.ofNat 64 cap = w at hw ⊢
  dsimp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry]
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; bv_omega

theorem cmn1_ne_cap {cap : Nat} (h63 : cap < 2 ^ 63) :
    ConditionHolds .NE (AtomSep.addPState (BitVec.ofNat 64 cap) 1#64) = true := by
  have hw := ofNat64_lt_pow63 h63
  generalize BitVec.ofNat 64 cap = w at hw ⊢
  dsimp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry]
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; bv_omega

theorem cmn1_eq_cap_false {cap : Nat} (h63 : cap < 2 ^ 63) :
    ConditionHolds .EQ (AtomSep.addPState (BitVec.ofNat 64 cap) 1#64) = false := by
  have hw := ofNat64_lt_pow63 h63
  generalize BitVec.ofNat 64 cap = w at hw ⊢
  dsimp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry]
  rw [beq_eq_false_iff_ne]; bv_omega

/-! ## 3. `.rodata` Extraction, `PreKeySignalMessageOptOwn ... none` Packers, & Byte Relocation -/

theorem roData_ptsTo_full {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = []) (hlen : atom.bytes.length = atom.size) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using
    roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size)
      (by omega) hrel hlen

theorem reaches_with_roData {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {callerAtom : AtomSep.ObjLink.CodeAtom} {atom : ObjDataAtom} {pl : LinkPlacement}
    {ctx state : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded callerAtom pl) (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hrel : atom.relocs = []) (hlen : atom.bytes.length = atom.size)
    (hsplit : state ⊢ state ∗ ctx)
    (hk : let ctx' := ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes
      (ctx' ⊢ ctx) → (ctx' ⊢ CodeAtomLoaded callerAtom pl) →
      (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      Reaches onExit pc (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) post) :
    Reaches onExit pc state post := by
  have hout : ctx ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono (Entails.trans hro (roDataAtomLoaded_bounds atom pl))
        (Entails.trans hro (roData_ptsTo_full hrel hlen)))
  have hpre : state ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes)) :=
    Entails.trans hsplit (Entails.trans (sepConj_mono_right state hout) (by sep_perm))
  refine Reaches.mono_pre hpre (Reaches.pure_left fun ⟨_, h48⟩ => ?_)
  have hsub : (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) ⊢ ctx :=
    sepConj_elim_left _ _
  exact hk hsub (Entails.trans hsub hcode) (by rw [hlen]; omega)

theorem pksmOptNone_of_copyTag (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (tag : Nat) (payload40 tail192 : List (BitVec 8))
    (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (hcopy : isSpeCopyTag tag = true)
    (hp40 : payload40.length = 40) (ht192 : tail192.length = 192) :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗
     ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
     ptsTo (sretPtr + 16#64) .full payload40 ∗
     ptsTo (sretPtr + 0x38#64) .full tail192) ⊢
    PreKeySignalMessageOptOwn block sretPtr none := by
  have hsret8 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; change (sretPtr.toNat + 8) % 2 ^ 64 + 48 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h16 : (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 := by bv_omega
  unfold PreKeySignalMessageOptOwn SignalProtocolErrorAnyOwn
  let body : List (BitVec 8) → SepProp := fun t =>
    ⌜sretPtr.toNat + 248 ≤ 2 ^ 64 ∧ t.length = 192⌝ ∗
    ptsToU64 sretPtr .full vecNoneNicheWord ∗
    (∃ₛ rv : SpeRuntimeVal, SignalProtocolErrorValOwn block (sretPtr + 8#64) .full rv) ∗
    ptsTo (sretPtr + 0x38#64) .full t
  refine Entails.trans ?_ (sepExists_intro body tail192)
  dsimp only [body]; refine pure_sepConj_intro_left ⟨hsret, ht192⟩ ?_
  have hval : (ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
      ptsTo (sretPtr + 16#64) .full payload40) ⊢
      ∃ₛ rv : SpeRuntimeVal, SignalProtocolErrorValOwn block (sretPtr + 8#64) .full rv := by
    refine Entails.trans ?_
      (sepExists_intro (SignalProtocolErrorValOwn block (sretPtr + 8#64) .full)
        (.copy tag payload40))
    dsimp only [SignalProtocolErrorValOwn]; rw [h16]
    exact pure_sepConj_intro_left ⟨hsret8, hcopy, hp40⟩ Entails.rfl
  sep_rw [hval]; sep_frame

theorem pksmOptNone_of_string24 (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (strBs tail16 tail192 : List (BitVec 8))
    (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (ht16 : tail16.length = 16) (ht192 : tail192.length = 192) :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗
     ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + 24#64) ∗
     RustVecU8Own block (sretPtr + 16#64) .full strBs ∗
     ptsTo (sretPtr + 40#64) .full tail16 ∗
     ptsTo (sretPtr + 0x38#64) .full tail192) ⊢
    PreKeySignalMessageOptOwn block sretPtr none := by
  have hsret8 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; change (sretPtr.toNat + 8) % 2 ^ 64 + 48 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h16 : (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 := by bv_omega
  have h32 : (sretPtr + 8#64) + 32#64 = sretPtr + 40#64 := by bv_omega
  unfold PreKeySignalMessageOptOwn SignalProtocolErrorAnyOwn
  let body : List (BitVec 8) → SepProp := fun t =>
    ⌜sretPtr.toNat + 248 ≤ 2 ^ 64 ∧ t.length = 192⌝ ∗
    ptsToU64 sretPtr .full vecNoneNicheWord ∗
    (∃ₛ rv : SpeRuntimeVal, SignalProtocolErrorValOwn block (sretPtr + 8#64) .full rv) ∗
    ptsTo (sretPtr + 0x38#64) .full t
  refine Entails.trans ?_ (sepExists_intro body tail192)
  dsimp only [body]; refine pure_sepConj_intro_left ⟨hsret, ht192⟩ ?_
  have hval : (ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + 24#64) ∗
      RustVecU8Own block (sretPtr + 16#64) .full strBs ∗
      ptsTo (sretPtr + 40#64) .full tail16) ⊢
      ∃ₛ rv : SpeRuntimeVal, SignalProtocolErrorValOwn block (sretPtr + 8#64) .full rv := by
    refine Entails.trans ?_
      (sepExists_intro (SignalProtocolErrorValOwn block (sretPtr + 8#64) .full)
        (.withString 24 strBs tail16))
    dsimp only [SignalProtocolErrorValOwn]; rw [h16, h32]
    exact pure_sepConj_intro_left ⟨hsret8, by decide, ht16⟩ Entails.rfl
  sep_rw [hval]; sep_frame

theorem reloc_hdr16 (dq : Dfrac) (w0 w1 : BitVec 64) :
    RelocAt (fun p => ptsToU64 p dq w0 ∗ ptsToU64 (p + 8#64) dq w1) dq 16 := by
  have hl : (leBytes64 w0).length = 8 := by simp
  refine reloc_congr (fun p => ?_)
    (reloc_pair (reloc_ptsTo dq (leBytes64 w0)) (reloc_ptsTo dq (leBytes64 w1)))
  rw [hl]; rfl

private theorem speTag_ne_neg2 {tag : Nat} (hle : tag ≤ 34) :
    speTagBaseWord + BitVec.ofNat 64 tag ≠ resultOkNeg2Word := by
  have hw : BitVec.ofNat 64 tag ≤ 34#64 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hle
  unfold speTagBaseWord resultOkNeg2Word
  generalize BitVec.ofNat 64 tag = w at hw ⊢; bv_omega

private theorem word64OfBytesLE_leBytes64_prefix (w0 : BitVec 64) (rest : List (BitVec 8)) :
    word64OfBytesLE (leBytes64 w0 ++ rest) 0 = w0 := by
  have h1 : word64OfBytesLE (leBytes64 w0 ++ rest) 0 = word64OfBytesLE (leBytes64 w0) 0 := rfl
  rw [h1]; simp

private theorem reloc_w0_tail40 {Q : BitVec 64 → SepProp} {w0 : BitVec 64}
    (hne : w0 ≠ resultOkNeg2Word) (hQ : RelocAt Q .full 40) (src dst : BitVec 64)
    (hdst : dst.toNat + 48 ≤ 2 ^ 64) :
    (ptsToU64 src .full w0 ∗ Q (src + 8#64)) ⊢
      ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = 48 ∧ word64OfBytesLE bs 0 ≠ resultOkNeg2Word⌝ ∗
        ptsTo src .full bs ∗
        (ptsTo dst .full bs -∗ (ptsToU64 dst .full w0 ∗ Q (dst + 8#64))) := by
  have hl8 : (leBytes64 w0).length = 8 := by simp
  have hdst8 : (dst + 8#64).toNat + 40 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; change (dst.toNat + 8) % 2 ^ 64 + 40 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine Entails.trans (sepConj_mono_right _ (hQ (src + 8#64) (dst + 8#64) hdst8)) ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun bs40 => ?_
  have hp0 : (ptsToU64 src .full w0 ∗ (⌜bs40.length = 40⌝ ∗ ptsTo (src + 8#64) .full bs40 ∗
      (ptsTo (dst + 8#64) .full bs40 -∗ Q (dst + 8#64)))) =
      (⌜bs40.length = 40⌝ ∗ (ptsTo src .full (leBytes64 w0) ∗ ptsTo (src + 8#64) .full bs40) ∗
       (ptsTo (dst + 8#64) .full bs40 -∗ Q (dst + 8#64))) := by dsimp only [ptsToU64]; sep_perm
  rw [hp0]; refine pure_sepConj_elim_left fun hl40 => ?_
  have happ_s := (ptsTo_append (addr := src) (dq := .full)
    (bs1 := leBytes64 w0) (bs2 := bs40) (by omega)).symm
  have happ_d := ptsTo_append (addr := dst) (dq := .full)
    (bs1 := leBytes64 w0) (bs2 := bs40) (by omega)
  rw [hl8] at happ_s happ_d
  have hpure : (leBytes64 w0 ++ bs40).length = 48 ∧
      word64OfBytesLE (leBytes64 w0 ++ bs40) 0 ≠ resultOkNeg2Word := by
    refine ⟨by rw [List.length_append, hl8, hl40], ?_⟩
    rw [word64OfBytesLE_leBytes64_prefix w0 bs40]; exact hne
  refine Entails.trans ?_ (sepExists_intro (fun bs =>
    ⌜bs.length = 48 ∧ word64OfBytesLE bs 0 ≠ resultOkNeg2Word⌝ ∗
    ptsTo src .full bs ∗ (ptsTo dst .full bs -∗ (ptsToU64 dst .full w0 ∗ Q (dst + 8#64))))
    (leBytes64 w0 ++ bs40))
  rw [pure_eq_emp hpure, emp_sepConj, happ_s]
  refine sepConj_mono_right _ (sepImp_intro ?_)
  rw [happ_d]
  have hp1 : ((ptsTo (dst + 8#64) .full bs40 -∗ Q (dst + 8#64)) ∗
      (ptsTo dst .full (leBytes64 w0) ∗ ptsTo (dst + 8#64) .full bs40)) =
      (ptsToU64 dst .full w0 ∗
        ((ptsTo (dst + 8#64) .full bs40 -∗ Q (dst + 8#64)) ∗ ptsTo (dst + 8#64) .full bs40)) := by
    dsimp only [ptsToU64]; sep_perm
  rw [hp1]; exact sepConj_mono_right _ (sepImp_mp _ _)

theorem reloc_speVal_and_ne_neg2 (block : BitVec 64 → Nat → SepProp) (rv : SpeRuntimeVal)
    (src dst : BitVec 64) (hdst : dst.toNat + 48 ≤ 2 ^ 64) :
    SignalProtocolErrorValOwn block src .full rv ⊢
      ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = 48 ∧ word64OfBytesLE bs 0 ≠ resultOkNeg2Word⌝ ∗
        ptsTo src .full bs ∗
        (ptsTo dst .full bs -∗ SignalProtocolErrorValOwn block dst .full rv) := by
  cases rv with
  | copy tag p40 =>
    dsimp only [SignalProtocolErrorValOwn]; refine pure_sepConj_elim_left fun ⟨_, hcopy, hp40⟩ => ?_
    have hle34 : tag ≤ 34 := by
      unfold isSpeCopyTag at hcopy; revert hcopy; by_cases h : tag ≤ 34 <;> simp [h]
    have hp40_r : RelocAt (fun q => ptsTo q .full p40) .full 40 := by
      rw [← hp40]; exact reloc_ptsTo .full p40
    refine Entails.trans (reloc_w0_tail40 (speTag_ne_neg2 hle34) hp40_r src dst hdst)
      (sepExists_mono fun bs => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    rw [pure_eq_emp ⟨hdst, hcopy, hp40⟩, emp_sepConj]; exact sepImp_mp _ _
  | withString tag strBs t16 =>
    dsimp only [SignalProtocolErrorValOwn]; refine pure_sepConj_elim_left fun ⟨_, hstr, ht16⟩ => ?_
    have hle34 : tag ≤ 34 := by
      unfold isSpeStringTag at hstr; revert hstr
      rcases tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
        _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp
    have ht16_r : RelocAt (fun q => ptsTo q .full t16) .full 16 := by
      rw [← ht16]; exact reloc_ptsTo .full t16
    have h32 : ∀ p : BitVec 64, (p + 8#64) + 24#64 = p + 32#64 := fun p => by bv_omega
    rw [← h32 src]
    refine Entails.trans (reloc_w0_tail40 (speTag_ne_neg2 hle34)
      (reloc_pair (reloc_vecU8 block .full strBs) ht16_r) src dst hdst)
      (sepExists_mono fun bs => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    rw [pure_eq_emp ⟨hdst, hstr, ht16⟩, emp_sepConj, ← h32 dst]; exact sepImp_mp _ _
  | sessionNotFound optName tail =>
    cases optName with
    | none =>
      dsimp only [SignalProtocolErrorValOwn]; refine pure_sepConj_elim_left fun ⟨_, ht40⟩ => ?_
      have ht40_r : RelocAt (fun q => ptsTo q .full tail) .full 40 := by
        rw [← ht40]; exact reloc_ptsTo .full tail
      refine Entails.trans (reloc_w0_tail40 (by decide) ht40_r src dst hdst)
        (sepExists_mono fun bs => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
      rw [pure_eq_emp ⟨hdst, ht40⟩, emp_sepConj]; exact sepImp_mp _ _
    | some nameBs =>
      dsimp only [SignalProtocolErrorValOwn, RustVecU8Own]
      refine pure_sepConj_elim_left fun ⟨_, ht24⟩ => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
      simp only [sepConj_assoc, ↓reduceIte]
      refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hbnz, hbbnd⟩ => ?_
      have hne : BitVec.ofNat 64 cap ≠ resultOkNeg2Word := by
        have hw := ofNat64_lt_pow63 hc63
        unfold resultOkNeg2Word; generalize BitVec.ofNat 64 cap = w at hw ⊢; bv_omega
      let H := if cap = 0 then emp else (ptsTo bufPtr .full nameBs ∗
        (ptsToUninit (bufPtr + BitVec.ofNat 64 nameBs.length) (cap - nameBs.length) ∗ block bufPtr cap))
      have ht24_r : RelocAt (fun r => ptsTo r .full tail) .full 24 := by
        rw [← ht24]; exact reloc_ptsTo .full tail
      have hQ40 : RelocAt (fun q => ptsToU64 q .full bufPtr ∗
          ptsToU64 (q + 8#64) .full (BitVec.ofNat 64 nameBs.length) ∗
          ptsTo (q + 16#64) .full tail ∗ H) .full 40 := by
        refine reloc_congr (fun q => ?_) (reloc_frame_r H
          (reloc_pair (reloc_hdr16 .full bufPtr (BitVec.ofNat 64 nameBs.length)) ht24_r))
        simp only [sepConj_assoc]
      have hp_s : (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bufPtr ∗
          ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 nameBs.length) ∗ H ∗
          ptsTo (src + 24#64) .full tail) =
          (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗
           (ptsToU64 (src + 8#64) .full bufPtr ∗
            ptsToU64 ((src + 8#64) + 8#64) .full (BitVec.ofNat 64 nameBs.length) ∗
            ptsTo ((src + 8#64) + 16#64) .full tail ∗ H)) := by
        rw [show (src + 8#64) + 8#64 = src + 16#64 by bv_omega,
            show (src + 8#64) + 16#64 = src + 24#64 by bv_omega]; sep_perm
      change (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bufPtr ∗
        ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 nameBs.length) ∗ H ∗
        ptsTo (src + 24#64) .full tail) ⊢ _
      rw [hp_s]
      refine Entails.trans (reloc_w0_tail40 hne hQ40 src dst hdst)
        (sepExists_mono fun bs => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
      refine Entails.trans (sepImp_mp _ _) ?_
      refine pure_sepConj_intro_left ⟨hdst, ht24⟩ ?_
      let innerB : Nat → BitVec 64 → SepProp := fun c bp =>
        ⌜dst.toNat + 24 ≤ 2 ^ 64 ∧ nameBs.length ≤ c ∧ c < 2 ^ 63 ∧ bp ≠ 0#64 ∧
          bp.toNat + c ≤ 2 ^ 64⌝ ∗
        ptsToU64 dst .full (BitVec.ofNat 64 c) ∗ ptsToU64 (dst + 8#64) .full bp ∗
        ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 nameBs.length) ∗
        (if c = 0 then emp else ptsTo bp .full nameBs ∗
          if True then
            ptsToUninit (bp + BitVec.ofNat 64 nameBs.length) (c - nameBs.length) ∗ block bp c
          else emp)
      have hex : (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
          ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 nameBs.length) ∗ H) ⊢
          ∃ₛ c, ∃ₛ bp, innerB c bp := by
        refine Entails.trans ?_
          (Entails.trans (sepExists_intro (innerB cap) bufPtr)
            (sepExists_intro (fun c => sepExists (innerB c)) cap))
        dsimp only [innerB, H]; simp only [↓reduceIte]
        exact pure_sepConj_intro_left ⟨by omega, hle, hc63, hbnz, hbbnd⟩ (by sep_frame)
      rw [show (dst + 8#64) + 8#64 = dst + 16#64 by bv_omega,
          show (dst + 8#64) + 16#64 = dst + 24#64 by bv_omega]
      have hp_d : (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
          (ptsToU64 (dst + 8#64) .full bufPtr ∗
           ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 nameBs.length) ∗
           ptsTo (dst + 24#64) .full tail ∗ H)) =
          ((ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
            ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 nameBs.length) ∗ H) ∗
           ptsTo (dst + 24#64) .full tail) := by sep_perm
      rw [hp_d]; exact sepConj_mono_left _ hex

theorem speOwn_unpack48 {block : BitVec 64 → Nat → SepProp} {err : SignalProtocolError}
    (src dst : BitVec 64) (hdst : dst.toNat + 48 ≤ 2 ^ 64) :
    SignalProtocolErrorOwn block src .full err ⊢
      ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = 48 ∧ word64OfBytesLE bs 0 ≠ resultOkNeg2Word⌝ ∗
        ptsTo src .full bs ∗
        (ptsTo dst .full bs -∗ SignalProtocolErrorAnyOwn block dst .full) := by
  unfold SignalProtocolErrorOwn SignalProtocolErrorAnyOwn
  refine sepExists_elim fun rv => pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (reloc_speVal_and_ne_neg2 block rv src dst hdst) (sepExists_mono fun bs => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  exact Entails.trans (sepImp_mp _ _)
    (sepExists_intro (SignalProtocolErrorValOwn block dst .full) rv)

end LibsignalBinary.Proofs.Protocol.CodecsPksm2a
