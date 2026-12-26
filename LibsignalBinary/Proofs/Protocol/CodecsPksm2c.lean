/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Protocol.CodecsPksm2b

/-!
# Epilogue & Loop Join Contracts (`Protocol.CodecsPksm2c`)

Proves the shared `+0x51c` epilogue and exports `PksmLoopJoinAt474` and `PksmProtoFieldsL`
for `P028` (`PreKeySignalMessage::try_from`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm2c

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved Reaches
  StackBelow regsOwn ptsTo ptsToU64 ptsToUninit
  ptsToUninit_add stackBelow_free_uninit bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSessionApi (ProtoPreKeySignalMessage)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (decodeProto)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorBoxOwn)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (OptU32WordAt)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (Simd9To15Eq)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmTryFromAtom)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (
  PksmFieldsBounded PksmCalleeSavedArea PksmProtoFieldsOwn PksmPostLoopRegs
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2b (reaches_forget_any)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (ProtoDeser4LoopIface)

/-! ## 1. Shared `+0x51c` Epilogue & Loop Continuation (`+0x474`) -/

theorem add_off_bd {spF : BitVec 64} {off sz : Nat}
    (h : spF.toNat + (off + sz) ≤ 2 ^ 64) (_hsz : 1 ≤ sz := by decide) :
    (spF + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ldp64_hi (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have h : AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    unfold AtomSep.Pure.readSlice
    rw [List.drop_zero, List.take_of_length_le (by simp [leBytes64])]
  rw [h, AtomSep.word64OfBytesLE_append_leBytes64_eight, AtomSep.word64OfBytesLE_leBytes64]

theorem pksm_epilogue_at_51c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out PostBody : SepProp} [SepPersistent ctx]
    (rb0 r : MachineRegs) (stackCap : Nat)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (h608_sp : 608 ≤ rb0.sp.toNat) (h608_cap : 608 ≤ stackCap)
    (hsp_r : r.sp = rb0.sp - 608#64) (hsimd : Simd9To15Eq rb0 r) (hOut : Out ⊢ PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x51c#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb0.sp - 608#64) (stackCap - 608) ∗
        ptsToUninit (rb0.sp - 608#64) 496 ∗ ptsToUninit ((rb0.sp - 608#64) + 0x1f8#64) 8 ∗
        PksmCalleeSavedArea (rb0.sp - 608#64) rb0 ∗ Out)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp stackCap ∗ PostBody) := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  have hsp608_bd : (rb0.sp - 608#64).toNat + 608 ≤ 2 ^ 64 := by
    have hle : (608#64 : BitVec 64) ≤ rb0.sp := by
      rw [BitVec.le_def]; change 608 ≤ rb0.sp.toNat; omega
    have hlt := rb0.sp.isLt
    rw [BitVec.toNat_sub_of_le hle]; change rb0.sp.toNat - 608 + 608 ≤ 2 ^ 64; omega
  have hb496 : ((rb0.sp - 608#64) + 496#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 496) (by omega)
  have hb16 : (((rb0.sp - 608#64) + 496#64) + 16#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [show ((rb0.sp - 608#64) + 496#64) + 16#64 = (rb0.sp - 608#64) + 512#64 by bv_omega]
    exact add_off_bd (off := 512) (by omega)
  have hb32 : (((rb0.sp - 608#64) + 496#64) + 32#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [show ((rb0.sp - 608#64) + 496#64) + 32#64 = (rb0.sp - 608#64) + 528#64 by bv_omega]
    exact add_off_bd (off := 528) (by omega)
  have hb48 : (((rb0.sp - 608#64) + 496#64) + 48#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [show ((rb0.sp - 608#64) + 496#64) + 48#64 = (rb0.sp - 608#64) + 544#64 by bv_omega]
    exact add_off_bd (off := 544) (by omega)
  have hb64 : (((rb0.sp - 608#64) + 496#64) + 64#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [show ((rb0.sp - 608#64) + 496#64) + 64#64 = (rb0.sp - 608#64) + 560#64 by bv_omega]
    exact add_off_bd (off := 560) (by omega)
  have hb80 : (((rb0.sp - 608#64) + 496#64) + 80#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [show ((rb0.sp - 608#64) + 496#64) + 80#64 = (rb0.sp - 608#64) + 576#64 by bv_omega]
    exact add_off_bd (off := 576) (by omega)
  have hb96 : (((rb0.sp - 608#64) + 496#64) + 96#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [show ((rb0.sp - 608#64) + 496#64) + 96#64 = (rb0.sp - 608#64) + 592#64 by bv_omega]
    exact add_off_bd (off := 592) (by omega)
  have hsp496_al : ((rb0.sp - 608#64) + 496#64).toNat % 16 = 0 := by
    have hle : (608#64 : BitVec 64) ≤ rb0.sp := by
      rw [BitVec.le_def]; change 608 ≤ rb0.sp.toNat; omega
    have hlt496 : (rb0.sp - 608#64).toNat + 496 < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hsp608_bd
    rw [BitVec.toNat_add]; change ((rb0.sp - 608#64).toNat + 496) % 2 ^ 64 % 16 = 0
    rw [Nat.mod_eq_of_lt hlt496, BitVec.toNat_sub_of_le hle]
    change (rb0.sp.toNat - 608 + 496) % 16 = 0; omega
  have hsp_rec : (rb0.sp - 608#64) + 608#64 = rb0.sp := by bv_omega
  have hoff16 : ((rb0.sp - 608#64) + 496#64) + 16#64 = (rb0.sp - 608#64) + 0x200#64 := by bv_omega
  have hoff32 : ((rb0.sp - 608#64) + 496#64) + 32#64 = (rb0.sp - 608#64) + 0x210#64 := by bv_omega
  have hoff48 : ((rb0.sp - 608#64) + 496#64) + 48#64 = (rb0.sp - 608#64) + 0x220#64 := by bv_omega
  have hoff64 : ((rb0.sp - 608#64) + 496#64) + 64#64 = (rb0.sp - 608#64) + 0x230#64 := by bv_omega
  have hoff80 : ((rb0.sp - 608#64) + 496#64) + 80#64 = (rb0.sp - 608#64) + 0x240#64 := by bv_omega
  have hoff96 : ((rb0.sp - 608#64) + 496#64) + 96#64 = (rb0.sp - 608#64) + 0x250#64 := by bv_omega
  have hoff112 : ((rb0.sp - 608#64) + 496#64) + 112#64 = rb0.sp := by
    rw [show ((rb0.sp - 608#64) + 496#64) + 112#64 = (rb0.sp - 608#64) + 608#64 by bv_omega, hsp_rec]
  dsimp only [PksmCalleeSavedArea, ptsToU64]
  rw [show (rb0.sp - 608#64) + 0x1f0#64 = (rb0.sp - 608#64) + 496#64 from rfl,
    ← hoff16, ← hoff32, ← hoff48, ← hoff64, ← hoff80, ← hoff96]
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb0.sp - 608#64 } by
    cases r; dsimp at hsp_r; subst hsp_r; rfl]
  sym_steps
  rw [hoff16, hoff32, hoff48, hoff64, hoff80, hoff96]
  let spF := rb0.sp - 608#64
  refine reaches_forget_any (spF + 496#64) (leBytes64 (rb0.simd.v8.truncate 64)) 8 (by simp)
    (by dsimp [spF]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (spF + 0x200#64) (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) 16 (by simp)
    (by dsimp [spF]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (spF + 0x210#64) (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) 16 (by simp)
    (by dsimp [spF]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (spF + 0x220#64) (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) 16 (by simp)
    (by dsimp [spF]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (spF + 0x230#64) (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) 16 (by simp)
    (by dsimp [spF]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (spF + 0x240#64) (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) 16 (by simp)
    (by dsimp [spF]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (spF + 0x250#64) (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) 16 (by simp)
    (by dsimp [spF]; sep_frame; exact Entails.rfl) ?_
  have hu608 : (ptsToUninit spF 496 ∗ ptsToUninit (spF + 496#64) 8 ∗
      ptsToUninit (spF + 0x1f8#64) 8 ∗ ptsToUninit (spF + 0x200#64) 16 ∗
      ptsToUninit (spF + 0x210#64) 16 ∗ ptsToUninit (spF + 0x220#64) 16 ∗
      ptsToUninit (spF + 0x230#64) 16 ∗ ptsToUninit (spF + 0x240#64) 16 ∗
      ptsToUninit (spF + 0x250#64) 16) = ptsToUninit spF 608 := by
    have h1 := (ptsToUninit_add (addr := spF + 0x240#64) (m := 16) (n := 16) (by decide)).symm
    rw [show (spF + 0x240#64) + 16#64 = spF + 0x250#64 by bv_omega] at h1
    have h2 := (ptsToUninit_add (addr := spF + 0x230#64) (m := 16) (n := 32) (by decide)).symm
    rw [show (spF + 0x230#64) + 16#64 = spF + 0x240#64 by bv_omega] at h2
    have h3 := (ptsToUninit_add (addr := spF + 0x220#64) (m := 16) (n := 48) (by decide)).symm
    rw [show (spF + 0x220#64) + 16#64 = spF + 0x230#64 by bv_omega] at h3
    have h4 := (ptsToUninit_add (addr := spF + 0x210#64) (m := 16) (n := 64) (by decide)).symm
    rw [show (spF + 0x210#64) + 16#64 = spF + 0x220#64 by bv_omega] at h4
    have h5 := (ptsToUninit_add (addr := spF + 0x200#64) (m := 16) (n := 80) (by decide)).symm
    rw [show (spF + 0x200#64) + 16#64 = spF + 0x210#64 by bv_omega] at h5
    have h6 := (ptsToUninit_add (addr := spF + 0x1f8#64) (m := 8) (n := 96) (by decide)).symm
    rw [show (spF + 0x1f8#64) + 8#64 = spF + 0x200#64 by bv_omega] at h6
    have h7 := (ptsToUninit_add (addr := spF + 496#64) (m := 8) (n := 104) (by decide)).symm
    rw [show (spF + 496#64) + 8#64 = spF + 0x1f8#64 by bv_omega] at h7
    have h8 := (ptsToUninit_add (addr := spF) (m := 496) (n := 112) (by decide)).symm
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
  have hfree : (StackBelow spF (stackCap - 608) ∗ ptsToUninit spF 608) =
      StackBelow rb0.sp stackCap := by
    have hf := stackBelow_free_uninit (sp := rb0.sp) (rem := stackCap - 608) (frame := 608) h608_sp
    rwa [show stackCap - 608 + 608 = stackCap by omega] at hf
  sym_bind_regs rbEnd
  have hd8_rt : (((rb0.simd.v8.truncate 64).zeroExtend 128)).truncate 64 =
      rb0.simd.v8.truncate 64 := by bv_omega
  have hcs_end : CalleeSavedPreserved rb0 rbEnd := by
    rcases hsimd with ⟨s9, s10, s11, s12, s13, s14, s15⟩
    exact {
      x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
      x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl,
      sp_eq := rfl, d8_eq := hd8_rt,
      d9_eq := s9, d10_eq := s10, d11_eq := s11,
      d12_eq := s12, d13_eq := s13, d14_eq := s14, d15_eq := s15 }
  refine AtomSep.Reaches.ret (rb := rbEnd)
    (Q := fun _ => StackBelow rb0.sp stackCap ∗ PostBody)
    (ldp64_hi rb0.x29 rb0.x30) hcs_end ?_
  refine Entails.trans ?_ (bupd_intro _)
  sep_rw [hOut]
  refine Entails.trans
    (show _ ⊢ ctx ∗ regsOwn rbEnd ∗ (StackBelow spF (stackCap - 608) ∗
      (ptsToUninit spF 496 ∗ ptsToUninit (spF + 496#64) 8 ∗
       ptsToUninit (spF + 0x1f8#64) 8 ∗ ptsToUninit (spF + 0x200#64) 16 ∗
       ptsToUninit (spF + 0x210#64) 16 ∗ ptsToUninit (spF + 0x220#64) 16 ∗
       ptsToUninit (spF + 0x230#64) 16 ∗ ptsToUninit (spF + 0x240#64) 16 ∗
       ptsToUninit (spF + 0x250#64) 16)) ∗ PostBody by dsimp [spF]; sep_perm) ?_
  rw [hu608, hfree]; sep_cancel

@[expose] def PksmLoopJoinAt474 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl)
    (rb0 : MachineRegs) (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (bsLen subStack : Nat) (verByte : BitVec 8) (protoBs : List (BitVec 8))
    (physOut slotsOut : Nat) (Frame : SepProp) (finalPost : BitVec 64 → SepProp) : Prop :=
  ∀ (r : MachineRegs) (pa sa : Nat),
    PksmPostLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte →
    physOut ≤ pa → slotsOut ≤ sa →
    match decodeProto protoBs with
    | some pOut =>
      r.x24 = 0#64 → PksmFieldsBounded bsLen pOut →
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x474#64)
        (ctx ∗ regsOwn r ∗ StackBelow spF subStack ∗
          PksmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 280 ∗ ptsToUninit (spF + 0x118#64) 16 ∗
          PksmProtoFieldsOwn m.Block spF pOut ∗
          ptsToUninit (spF + 0x1a8#64) 72 ∗ ptsToUninit (spF + 0x1f8#64) 8 ∗
          ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa sa ∗ Frame)
        finalPost
    | none =>
      r.x24 ≠ 0#64 → ∀ pErr : ProtoPreKeySignalMessage,
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x474#64)
        (ctx ∗ regsOwn r ∗ StackBelow spF subStack ∗
          PksmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 280 ∗ ptsToUninit (spF + 0x118#64) 16 ∗
          PksmProtoFieldsOwn m.Block spF pErr ∗
          ptsToUninit (spF + 0x1a8#64) 72 ∗ ptsToUninit (spF + 0x1f8#64) 8 ∗
          ProstDecodeErrorBoxOwn m.Block 4 r.x24 ∗
          ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa sa ∗ Frame)
        finalPost

@[expose] def PksmProtoFieldsL {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen subStack okP okS errP errS)
    (spF : BitVec 64) (s : L.ops.State) (p : ProtoPreKeySignalMessage) : SepProp :=
  L.ops.OptVecSlot 0 s (spF + 0x128#64) p.kyberCiphertext ∗
  L.ops.OptVecSlot 1 s (spF + 0x140#64) p.baseKey ∗
  L.ops.OptVecSlot 2 s (spF + 0x158#64) p.identityKey ∗
  L.ops.OptVecSlot 3 s (spF + 0x170#64) p.message ∗
  OptU32WordAt (spF + 0x188#64) .full p.registrationId ∗
  OptU32WordAt (spF + 0x190#64) .full p.preKeyId ∗
  OptU32WordAt (spF + 0x198#64) .full p.signedPreKeyId ∗
  OptU32WordAt (spF + 0x1a0#64) .full p.kyberPreKeyId

theorem pksmProtoFieldsL_to_own {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen subStack okP okS errP errS)
    (spF : BitVec 64) (s : L.ops.State) (p : ProtoPreKeySignalMessage) :
    PksmProtoFieldsL L spF s p ⊢ PksmProtoFieldsOwn m.Block spF p := by
  unfold PksmProtoFieldsL PksmProtoFieldsOwn
  sep_rw [L.optVecSlot_to_own 0 s (spF + 0x128#64) p.kyberCiphertext]
  sep_rw [L.optVecSlot_to_own 1 s (spF + 0x140#64) p.baseKey]
  sep_rw [L.optVecSlot_to_own 2 s (spF + 0x158#64) p.identityKey]
  sep_rw [L.optVecSlot_to_own 3 s (spF + 0x170#64) p.message]
  sep_frame

end LibsignalBinary.Proofs.Protocol.CodecsPksm2c
