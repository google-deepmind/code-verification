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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionClone2
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b
import LibsignalBinary.Proofs.Protocol.CodecsPksm4a

/-!
# `P028` (`PreKeySignalMessage::try_from`) Pure & Spatial Post-Decode Helpers (`Protocol.CodecsPksm3a`)

Defines `OptVecHeapOwn`, `CleanupVecOwn`, `SomeCleanupVecOwn`, `OptBoxSliceRegOwn`, and
`VecBorrowRest`, together with pure `pksmParse`, budget, borrow/cleanup, and byte-reconstruction
lemmas used by the VDec post-decode proof in `Protocol.CodecsPksm3b` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm3a

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open AtomSep (SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  bupd_intro bupd_mono bupd_frame_r sepConj_assoc emp_sepConj sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  sepImp_intro sepImp_mp pure_sepConj_intro_left pure_sepConj_elim_left)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (PublicKey SignalMessage SignalProtocolError preKyberVersion currentVersion)
open CryptoGames.LibsignalSessionApi (KyberPayload ProtoPreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (decodeProto kyberOk kyberPayloadOf pksmParse)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word
  RustBoxSliceOwn OptBoxSliceOwn RustVecU8Own OptVecU8Own PublicKeyAt
  SignalProtocolErrorAnyOwn SignalMessageOwn)
open LibsignalBinary.Proofs.Protocol.AllocGrow (BoxSliceRetOwn rustBoxSliceOwn_of_ret)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (RelocAt reloc_ptsTo reloc_frame_r reloc_pair reloc_congr)
open LibsignalBinary.Proofs.Protocol.SessionClone2 (leBytes128_slice leBytes64_slice drop_take_merge)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (optU32Tag)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (vecIntoBoxedPhysCost vecIntoBoxedSlotsCost)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (smSubStackNeed
  mallocPhysCost_le_stepPhys reallocPhysCost_le_stepPhys mallocSlotsCost_le_32 reallocSlotsCost_le_36)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (OptKyberPayloadOwn PreKeySignalMessageOptOwn)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (pksmPostPhys pksmPostSlots pksmSubStackNeed
  sub1_cmn3_hi_niche sub1_cmn3_hi_zero)
open LibsignalBinary.Proofs.Protocol.CodecsPksm4a (reloc_hdr16 reloc_boxSlice reloc_optBoxSlice reloc_publicKey)

/-! ## 1. `OptVecHeapOwn`, `CleanupVecOwn`, `SomeCleanupVecOwn`, & Budget Lemmas -/

@[expose] def OptVecHeapOwn (block : BitVec 64 → Nat → SepProp)
    (capW ptrW : BitVec 64) (opt : Option (List (BitVec 8))) : SepProp :=
  match opt with
  | none => ⌜capW = vecNoneNicheWord⌝ ∗ emp
  | some bs => ∃ₛ cap : Nat,
      ⌜capW = BitVec.ofNat 64 cap ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64⌝ ∗
      (if cap = 0 then emp else ptsTo ptrW .full bs ∗ ptsToUninit (ptrW + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptrW cap)

@[expose] def CleanupVecOwn (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) : SepProp :=
  ∃ₛ allocCap : Nat,
    ⌜(allocCap = 0 ∧ (capW = vecNoneNicheWord ∨ capW = 0#64)) ∨
      (1 ≤ allocCap ∧ allocCap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 allocCap ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + allocCap ≤ 2 ^ 64)⌝ ∗
    (if allocCap = 0 then emp else ptsToUninit ptrW allocCap ∗ block ptrW allocCap)

@[expose] def SomeCleanupVecOwn (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) : SepProp :=
  ∃ₛ allocCap : Nat,
    ⌜(allocCap = 0 ∧ capW = 0#64) ∨
      (1 ≤ allocCap ∧ allocCap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 allocCap ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + allocCap ≤ 2 ^ 64)⌝ ∗
    (if allocCap = 0 then emp else ptsToUninit ptrW allocCap ∗ block ptrW allocCap)

@[expose] def OptBoxSliceRegOwn (block : BitVec 64 → Nat → SepProp)
    (ptrW lenW : BitVec 64) (opt : Option KyberPayload) : SepProp :=
  match opt with | none => ⌜ptrW = 0#64⌝ ∗ emp | some kp => BoxSliceRetOwn block ptrW lenW kp.ciphertext

@[expose] def VecBorrowRest (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptrW : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp else ptsToUninit (ptrW + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptrW cap

theorem add_off_bd {base : BitVec 64} {tot off sz : Nat}
    (hb : base.toNat + tot ≤ 2 ^ 64) (h : off + sz ≤ tot) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  by_cases h0 : sz = 0
  · subst h0; exact Nat.le_of_lt (base + BitVec.ofNat 64 off).isLt
  · have h1 : base.toNat + off < 2 ^ 64 := by omega
    have h2 : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, h2, Nat.mod_eq_of_lt h1]; omega

theorem pksm_post_subStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {smStack subStack : Nat} (hsub : pksmSubStackNeed m smStack ≤ subStack) :
    m.freeStackNeed ≤ subStack ∧ 32 + m.freeStackNeed ≤ subStack ∧ 32 ≤ subStack ∧
    32 + Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed) ≤ subStack ∧
    m.mallocStackNeed ≤ subStack ∧ 96 ≤ subStack ∧ smStack ≤ subStack ∧ 48 + m.mallocStackNeed ≤ subStack := by
  have hsm_le : smSubStackNeed m ≤ subStack := by unfold pksmSubStackNeed at hsub; exact (Nat.le_max_left _ _).trans hsub
  have hcall_sm : smStack ≤ subStack := by unfold pksmSubStackNeed at hsub; exact (Nat.le_max_right _ _).trans hsub
  unfold smSubStackNeed at hsm_le
  have hmax : Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed) ≤ 64 + m.freeStackNeed + m.reallocStackNeed :=
    Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hcall_sm, by omega⟩

theorem pksm_post_heap_bounds {bsLen : Nat} (kct : List (BitVec 8)) (hkct : kct.length ≤ bsLen) :
    mallocPhysCost 68 ≤ pksmPostPhys bsLen ∧ mallocSlotsCost 68 ≤ pksmPostSlots ∧
    mallocPhysCost 54 ≤ pksmPostPhys bsLen ∧ mallocSlotsCost 54 ≤ pksmPostSlots ∧
    vecIntoBoxedPhysCost kct + (if bsLen = 0 then 0 else mallocPhysCost bsLen) ≤ pksmPostPhys bsLen ∧
    vecIntoBoxedSlotsCost kct + (if bsLen = 0 then 0 else mallocSlotsCost bsLen) ≤ pksmPostSlots := by
  unfold pksmPostPhys pksmPostSlots vecIntoBoxedPhysCost vecIntoBoxedSlotsCost
  have h68p := mallocPhysCost_le_stepPhys (maxReq := Nat.max 72 bsLen) ((by decide : 68 ≤ 72).trans (Nat.le_max_left 72 bsLen))
  have h54p := mallocPhysCost_le_stepPhys (maxReq := Nat.max 72 bsLen) ((by decide : 54 ≤ 72).trans (Nat.le_max_left 72 bsLen))
  have hkctp := reallocPhysCost_le_stepPhys (maxReq := Nat.max 72 bsLen) (hkct.trans (Nat.le_max_right 72 bsLen))
  have hbsp := mallocPhysCost_le_stepPhys (maxReq := Nat.max 72 bsLen) (Nat.le_max_right 72 bsLen)
  have h68s := mallocSlotsCost_le_32 68; have h54s := mallocSlotsCost_le_32 54
  have hkcts := reallocSlotsCost_le_36 kct.length; have hbss := mallocSlotsCost_le_32 bsLen
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩ <;> (split <;> split <;> omega)

/-! ## 2. Spatial `OptVecU8Own` / `CleanupVecOwn` / Borrow Lemmas -/

private theorem split_bytes16 (bs : List (BitVec 8)) (h : bs.length = 16) :
    bs = leBytes64 (Arm64.word64OfBytesLE bs 0) ++ leBytes64 (Arm64.word64OfBytesLE bs 8) := by
  have ht := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  have hd := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 8) (off := 0) (by simp [h])
  have hoff8 : Arm64.word64OfBytesLE (bs.drop 8) 0 = Arm64.word64OfBytesLE bs 8 := by
    rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h; rfl
  rw [List.drop_zero] at ht hd; rw [List.take_of_length_le (by simp [h]), hoff8] at hd
  conv => lhs; rw [← List.take_append_drop 8 bs]
  rw [ht, hd]

theorem optVecU8_to_words (block : BitVec 64 → Nat → SepProp) (slot : BitVec 64) (opt : Option (List (BitVec 8))) :
    OptVecU8Own block slot .full opt ⊢ ∃ₛ capW : BitVec 64, ∃ₛ ptrW : BitVec 64, ∃ₛ lenW : BitVec 64,
      ⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ (∀ bs, opt = some bs → lenW = BitVec.ofNat 64 bs.length)⌝ ∗
      ptsToU64 slot .full capW ∗ ptsToU64 (slot + 8#64) .full ptrW ∗ ptsToU64 (slot + 16#64) .full lenW ∗
      OptVecHeapOwn block capW ptrW opt := by
  let Body : BitVec 64 → BitVec 64 → BitVec 64 → SepProp := fun cW pW lW =>
    ⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ (∀ bs, opt = some bs → lW = BitVec.ofNat 64 bs.length)⌝ ∗
    ptsToU64 slot .full cW ∗ ptsToU64 (slot + 8#64) .full pW ∗ ptsToU64 (slot + 16#64) .full lW ∗
    OptVecHeapOwn block cW pW opt
  cases opt with
  | none =>
    dsimp only [OptVecU8Own]; refine sepExists_elim fun tail16 => pure_sepConj_elim_left fun ⟨hs24, ht16⟩ => ?_
    let pW := Arm64.word64OfBytesLE tail16 0; let lW := Arm64.word64OfBytesLE tail16 8
    have ht_split : ptsTo (slot + 8#64) .full tail16 = (ptsToU64 (slot + 8#64) .full pW ∗ ptsToU64 (slot + 16#64) .full lW) := by
      conv => lhs; rw [split_bytes16 tail16 ht16]
      rw [ptsTo_append (by dsimp [leBytes64]; omega), show (leBytes64 pW).length = 8 from rfl, show (slot + 8#64) + 8#64 = slot + 16#64 by bv_omega]; rfl
    refine Entails.trans ?_ (Entails.trans (sepExists_intro (Body vecNoneNicheWord pW) lW)
      (Entails.trans (sepExists_intro (fun p => sepExists (Body vecNoneNicheWord p)) pW) (sepExists_intro (fun c => sepExists fun p => sepExists (Body c p)) vecNoneNicheWord)))
    dsimp only [Body, OptVecHeapOwn]; rw [ht_split]
    have hp1 : slot.toNat + 24 ≤ 2 ^ 64 ∧ ∀ bs : List (BitVec 8), (none : Option (List (BitVec 8))) = some bs → lW = BitVec.ofNat 64 bs.length := ⟨hs24, fun _ h => nomatch h⟩
    have hp2 : vecNoneNicheWord = vecNoneNicheWord := rfl; sep_frame
  | some bs =>
    dsimp only [OptVecU8Own, RustVecU8Own]
    refine sepExists_elim fun cap => sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨hs24, hle, hc63, hnz, hbnd⟩ => ?_
    let cW := BitVec.ofNat 64 cap; let lW := BitVec.ofNat 64 bs.length
    refine Entails.trans ?_ (Entails.trans (sepExists_intro (Body cW bufPtr) lW)
      (Entails.trans (sepExists_intro (fun p => sepExists (Body cW p)) bufPtr) (sepExists_intro (fun c => sepExists fun p => sepExists (Body c p)) cW)))
    dsimp only [Body, OptVecHeapOwn]
    let H : Nat → SepProp := fun c => ⌜cW = BitVec.ofNat 64 c ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + c ≤ 2 ^ 64⌝ ∗
      (if c = 0 then emp else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ block bufPtr c)
    have hheap : (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
        (if (Dfrac.full : Dfrac) = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)) ⊢ sepExists H := by
      simp only [↓reduceIte]; exact Entails.trans (pure_sepConj_intro_left ⟨rfl, hle, hc63, hnz, hbnd⟩ Entails.rfl) (sepExists_intro H cap)
    have hp1 : slot.toNat + 24 ≤ 2 ^ 64 ∧ ∀ bs' : List (BitVec 8), some bs = some bs' → lW = BitVec.ofNat 64 bs'.length :=
      ⟨hs24, fun _ h => by injection h with h'; subst h'; rfl⟩
    sep_rw [hheap]; sep_frame

theorem optVecHeapOwn_some_to_cleanup (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) (bs : List (BitVec 8)) :
    OptVecHeapOwn block capW ptrW (some bs) ⊢ |==> SomeCleanupVecOwn block capW ptrW := by
  let C : Nat → SepProp := fun allocCap =>
    ⌜(allocCap = 0 ∧ capW = 0#64) ∨ (1 ≤ allocCap ∧ allocCap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 allocCap ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + allocCap ≤ 2 ^ 64)⌝ ∗
    (if allocCap = 0 then emp else ptsToUninit ptrW allocCap ∗ block ptrW allocCap)
  dsimp only [OptVecHeapOwn, SomeCleanupVecOwn]
  refine sepExists_elim fun cap => pure_sepConj_elim_left fun ⟨hcw, hle, hc63, hnz, hbnd⟩ => ?_
  by_cases hc0 : cap = 0
  · subst hc0; simp only [↓reduceIte] at hcw ⊢
    exact Entails.trans (pure_sepConj_intro_left (Or.inl ⟨rfl, hcw⟩) Entails.rfl) (Entails.trans (sepExists_intro C 0) (bupd_intro _))
  · simp only [hc0, ↓reduceIte]
    have hdem : (ptsTo ptrW .full bs ∗ ptsToUninit (ptrW + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptrW cap) ⊢ |==> (ptsToUninit ptrW cap ∗ block ptrW cap) := by
      refine Entails.trans (Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptrW bs)) (bupd_frame_r _ _)) (bupd_mono ?_)
      rw [← sepConj_assoc, ← ptsToUninit_add (by omega), show bs.length + (cap - bs.length) = cap by omega]; exact Entails.rfl
    refine Entails.trans hdem (bupd_mono ?_)
    have hp : (cap = 0 ∧ capW = 0#64) ∨ (1 ≤ cap ∧ cap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 cap ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64) := Or.inr ⟨by omega, hc63, hcw, hnz, hbnd⟩
    exact Entails.trans (by dsimp only [C]; rw [ite_eq_right_iff.mpr fun h => False.elim (hc0 h)]; exact pure_sepConj_intro_left hp Entails.rfl) (sepExists_intro C cap)

theorem someCleanup_to_cleanup (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) :
    SomeCleanupVecOwn block capW ptrW ⊢ CleanupVecOwn block capW ptrW := by
  unfold SomeCleanupVecOwn CleanupVecOwn; refine sepExists_elim fun allocCap => pure_sepConj_elim_left fun hor => ?_
  let C : Nat → SepProp := fun ac =>
    ⌜(ac = 0 ∧ (capW = vecNoneNicheWord ∨ capW = 0#64)) ∨ (1 ≤ ac ∧ ac < 2 ^ 63 ∧ capW = BitVec.ofNat 64 ac ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + ac ≤ 2 ^ 64)⌝ ∗
    (if ac = 0 then emp else ptsToUninit ptrW ac ∗ block ptrW ac)
  exact Entails.trans (pure_sepConj_intro_left (hor.imp (fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩) id) Entails.rfl) (sepExists_intro C allocCap)

theorem optVecHeapOwn_to_cleanup (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) (opt : Option (List (BitVec 8))) :
    OptVecHeapOwn block capW ptrW opt ⊢ |==> CleanupVecOwn block capW ptrW := by
  cases opt with
  | none =>
    let C : Nat → SepProp := fun ac =>
      ⌜(ac = 0 ∧ (capW = vecNoneNicheWord ∨ capW = 0#64)) ∨ (1 ≤ ac ∧ ac < 2 ^ 63 ∧ capW = BitVec.ofNat 64 ac ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + ac ≤ 2 ^ 64)⌝ ∗
      (if ac = 0 then emp else ptsToUninit ptrW ac ∗ block ptrW ac)
    dsimp only [OptVecHeapOwn, CleanupVecOwn]; refine pure_sepConj_elim_left fun hcw => ?_
    exact Entails.trans (pure_sepConj_intro_left (Or.inl ⟨rfl, Or.inl hcw⟩) Entails.rfl) (Entails.trans (sepExists_intro C 0) (bupd_intro _))
  | some bs => exact Entails.trans (optVecHeapOwn_some_to_cleanup block capW ptrW bs) (bupd_mono (someCleanup_to_cleanup block capW ptrW))

theorem optVecHeapOwn_info (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) (opt : Option (List (BitVec 8))) :
    OptVecHeapOwn block capW ptrW opt ⊢
      ⌜(opt = none ∧ capW = vecNoneNicheWord) ∨ (∃ bs cap, opt = some bs ∧ capW = BitVec.ofNat 64 cap ∧ bs.length ≤ cap ∧ cap < 2 ^ 63)⌝ ∗
      OptVecHeapOwn block capW ptrW opt := by
  cases opt with
  | none => dsimp only [OptVecHeapOwn]; exact pure_sepConj_elim_left fun hc => pure_sepConj_intro_left (Or.inl ⟨rfl, hc⟩) (pure_sepConj_intro_left hc Entails.rfl)
  | some bs =>
    let H : Nat → SepProp := fun c => ⌜capW = BitVec.ofNat 64 c ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + c ≤ 2 ^ 64⌝ ∗
      (if c = 0 then emp else ptsTo ptrW .full bs ∗ ptsToUninit (ptrW + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ block ptrW c)
    dsimp only [OptVecHeapOwn]; refine sepExists_elim fun cap => pure_sepConj_elim_left fun hp => ?_
    exact pure_sepConj_intro_left (Or.inr ⟨bs, cap, rfl, hp.1, hp.2.1, hp.2.2.1⟩) (Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (sepExists_intro H cap))

theorem optVecHeapOwn_borrow (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) (bs : List (BitVec 8)) :
    OptVecHeapOwn block capW ptrW (some bs) ⊢
      ∃ₛ cap : Nat, ⌜capW = BitVec.ofNat 64 cap ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64 ∧ ptrW.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsTo ptrW .full bs ∗ VecBorrowRest block cap ptrW bs := by
  let B : Nat → SepProp := fun c =>
    ⌜capW = BitVec.ofNat 64 c ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + c ≤ 2 ^ 64 ∧ ptrW.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo ptrW .full bs ∗ VecBorrowRest block c ptrW bs
  dsimp only [OptVecHeapOwn]; refine sepExists_elim fun cap => pure_sepConj_elim_left fun ⟨hcw, hle, h63, hnz, hbnd⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro B cap); dsimp only [B, VecBorrowRest]
  refine pure_sepConj_intro_left ⟨hcw, hle, h63, hnz, hbnd, by omega⟩ ?_
  by_cases h0 : cap = 0
  · have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst h0 hbs0; simp only [↓reduceIte, AtomSep.ptsTo_nil, emp_sepConj]; exact Entails.rfl
  · simp only [h0, ↓reduceIte]; exact Entails.rfl

theorem optVecHeapOwn_close_borrow (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hcw : capW = BitVec.ofNat 64 cap) (hle : bs.length ≤ cap) (h63 : cap < 2 ^ 63) (hnz : ptrW ≠ 0#64) (hbnd : ptrW.toNat + cap ≤ 2 ^ 64) :
    ptsTo ptrW .full bs ∗ VecBorrowRest block cap ptrW bs ⊢ |==> SomeCleanupVecOwn block capW ptrW := by
  let C : Nat → SepProp := fun ac =>
    ⌜(ac = 0 ∧ capW = 0#64) ∨ (1 ≤ ac ∧ ac < 2 ^ 63 ∧ capW = BitVec.ofNat 64 ac ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + ac ≤ 2 ^ 64)⌝ ∗
    (if ac = 0 then emp else ptsToUninit ptrW ac ∗ block ptrW ac)
  dsimp only [VecBorrowRest, SomeCleanupVecOwn]
  by_cases h0 : cap = 0
  · have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst h0 hbs0; simp only [↓reduceIte, AtomSep.ptsTo_nil, emp_sepConj] at hcw ⊢
    exact Entails.trans (pure_sepConj_intro_left (Or.inl ⟨rfl, hcw⟩) Entails.rfl) (Entails.trans (sepExists_intro C 0) (bupd_intro _))
  · simp only [h0, ↓reduceIte]; refine Entails.trans (Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptrW bs)) (bupd_frame_r _ _)) (bupd_mono ?_)
    rw [← sepConj_assoc, ← ptsToUninit_add (by omega), show bs.length + (cap - bs.length) = cap by omega]
    have hp : (cap = 0 ∧ capW = 0#64) ∨ (1 ≤ cap ∧ cap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 cap ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64) := Or.inr ⟨by omega, h63, hcw, hnz, hbnd⟩
    exact Entails.trans (by dsimp only [C]; rw [ite_eq_right_iff.mpr fun h => False.elim (h0 h)]; exact pure_sepConj_intro_left hp Entails.rfl) (sepExists_intro C cap)

theorem repack_rustVecU8_from_heapOwn (block : BitVec 64 → Nat → SepProp)
    {hdr capW ptrW : BitVec 64} {bs : List (BitVec 8)} (hhdr : hdr.toNat + 24 ≤ 2 ^ 64) :
    (OptVecHeapOwn block capW ptrW (some bs) ∗ ptsToU64 hdr .full capW ∗ ptsToU64 (hdr + 8#64) .full ptrW ∗
      ptsToU64 (hdr + 16#64) .full (BitVec.ofNat 64 bs.length)) ⊢ RustVecU8Own block hdr .full bs := by
  unfold OptVecHeapOwn; dsimp only; rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hcw, hle, hc63, hnz, hbnd⟩ => ?_
  subst hcw; unfold RustVecU8Own
  let V : Nat → BitVec 64 → SepProp := fun c p =>
    ⌜hdr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧ p ≠ 0#64 ∧ p.toNat + c ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdr .full (BitVec.ofNat 64 c) ∗ ptsToU64 (hdr + 8#64) .full p ∗ ptsToU64 (hdr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    (if c = 0 then emp else ptsTo p .full bs ∗ (if (Dfrac.full : Dfrac) = .full then ptsToUninit (p + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ block p c else emp))
  refine Entails.trans ?_ (Entails.trans (sepExists_intro (V cap) ptrW) (sepExists_intro (fun c => sepExists (V c)) cap))
  dsimp only [V]; simp only [↓reduceIte]
  exact pure_sepConj_intro_left ⟨hhdr, hle, hc63, hnz, hbnd⟩ (by sep_frame)

theorem boxSliceRetOwn_ptr_ne_zero {block : BitVec 64 → Nat → SepProp} {p l : BitVec 64} {bs : List (BitVec 8)} :
    BoxSliceRetOwn block p l bs ⊢ ⌜p ≠ 0#64⌝ ∗ BoxSliceRetOwn block p l bs := by
  dsimp only [BoxSliceRetOwn]; exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h.2.1 (pure_sepConj_intro_left h Entails.rfl)

/-! ## 3. Pure `pksmParse` & BitVec Arithmetic Lemmas -/

theorem pksmParse_none_of_missing {vb : BitVec 8} {body : List (BitVec 8)} {p : ProtoPreKeySignalMessage}
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4)) (hdec : decodeProto body = some p)
    (hmiss : p.baseKey = none ∨ p.identityKey = none ∨ p.message = none ∨ p.signedPreKeyId = none) :
    pksmParse (vb :: body) = none := by
  have hv : ¬ (vb >>> 4 < preKyberVersion ∨ currentVersion < vb >>> 4) := fun h => h.elim hlo hhi
  unfold pksmParse; simp only [hv, ↓reduceIte, hdec]; rcases hmiss with h | h | h | h <;> simp [h]

theorem pksmParse_none_of_deser_err {vb : BitVec 8} {body bk ik msg : List (BitVec 8)}
    {sid : BitVec 32} {p : ProtoPreKeySignalMessage} {err : SignalProtocolError}
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4)) (hdec : decodeProto body = some p)
    (hbk : p.baseKey = some bk) (hik : p.identityKey = some ik) (hmsg : p.message = some msg)
    (hsid : p.signedPreKeyId = some sid) (herr : PublicKey.deserialize bk = .error err) :
    pksmParse (vb :: body) = none := by
  have hv : ¬ (vb >>> 4 < preKyberVersion ∨ currentVersion < vb >>> 4) := fun h => h.elim hlo hhi
  unfold pksmParse; simp only [hv, ↓reduceIte, hdec, hbk, hik, hmsg, hsid, herr]; split <;> rfl

theorem pksmParse_none_of_kyber_false {vb : BitVec 8} {body bk ik msg : List (BitVec 8)}
    {sid : BitVec 32} {p : ProtoPreKeySignalMessage}
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4)) (hdec : decodeProto body = some p)
    (hbk : p.baseKey = some bk) (hik : p.identityKey = some ik) (hmsg : p.message = some msg)
    (hsid : p.signedPreKeyId = some sid) (hkyb : kyberOk (vb >>> 4) p = false) :
    pksmParse (vb :: body) = none := by
  have hv : ¬ (vb >>> 4 < preKyberVersion ∨ currentVersion < vb >>> 4) := fun h => h.elim hlo hhi
  unfold pksmParse; simp only [hv, ↓reduceIte, hdec, hbk, hik, hmsg, hsid, hkyb, Bool.false_eq_true]

theorem pksmParse_none_of_ik_err {vb : BitVec 8} {body bk ik msg : List (BitVec 8)} {sid : BitVec 32}
    {p : ProtoPreKeySignalMessage} {baseKey : PublicKey} {err : SignalProtocolError}
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4)) (hdec : decodeProto body = some p)
    (hbk : p.baseKey = some bk) (hik : p.identityKey = some ik) (hmsg : p.message = some msg) (hsid : p.signedPreKeyId = some sid)
    (hkyb : kyberOk (vb >>> 4) p = true) (hdes_bk : PublicKey.deserialize bk = .ok baseKey) (herr : PublicKey.deserialize ik = .error err) :
    pksmParse (vb :: body) = none := by unfold pksmParse; simp [hlo, hhi, hdec, hbk, hik, hmsg, hsid, hkyb, hdes_bk, herr]

theorem pksmParse_none_of_sm_err {vb : BitVec 8} {body bk ik msg : List (BitVec 8)} {sid : BitVec 32}
    {p : ProtoPreKeySignalMessage} {baseKey idKey : PublicKey} {err : SignalProtocolError}
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4)) (hdec : decodeProto body = some p)
    (hbk : p.baseKey = some bk) (hik : p.identityKey = some ik) (hmsg : p.message = some msg) (hsid : p.signedPreKeyId = some sid)
    (hkyb : kyberOk (vb >>> 4) p = true) (hdes_bk : PublicKey.deserialize bk = .ok baseKey) (hdes_ik : PublicKey.deserialize ik = .ok idKey)
    (herr : SignalMessage.tryFrom protoSignalCodec msg = .error err) :
    pksmParse (vb :: body) = none := by unfold pksmParse; simp [hlo, hhi, hdec, hbk, hik, hmsg, hsid, hkyb, hdes_bk, hdes_ik, herr]

theorem pksmParse_some_of_ok {vb : BitVec 8} {body bk ik msg : List (BitVec 8)} {sid : BitVec 32}
    {p : ProtoPreKeySignalMessage} {baseKey idKey : PublicKey} {inner : SignalMessage}
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4)) (hdec : decodeProto body = some p)
    (hbk : p.baseKey = some bk) (hik : p.identityKey = some ik) (hmsg : p.message = some msg) (hsid : p.signedPreKeyId = some sid)
    (hkyb : kyberOk (vb >>> 4) p = true) (hdes_bk : PublicKey.deserialize bk = .ok baseKey) (hdes_ik : PublicKey.deserialize ik = .ok idKey)
    (hsm : SignalMessage.tryFrom protoSignalCodec msg = .ok inner) :
    pksmParse (vb :: body) = some
      { messageVersion := vb >>> 4, registrationId := p.registrationId.getD 0#32, preKeyId := p.preKeyId,
        signedPreKeyId := sid, kyberPayload := kyberPayloadOf p.kyberPreKeyId p.kyberCiphertext,
        baseKey := baseKey, identityKey := ⟨idKey⟩, message := inner, serialized := vb :: body } := by
  unfold pksmParse; simp [hlo, hhi, hdec, hbk, hik, hmsg, hsid, hkyb, hdes_bk, hdes_ik, hsm]

theorem bv64_ne_zero_of_pos {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) : (BitVec.ofNat 64 cap == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro heq; rw [beq_iff_eq] at heq; have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; omega

theorem sub1_cmn3_hi_zero_or_niche {capW : BitVec 64} (h : capW = vecNoneNicheWord ∨ capW = 0#64) :
    ConditionHolds .HI (AtomSep.addPState (capW - 1#64) 3#64) = true := by
  rcases h with rfl | rfl <;> [exact sub1_cmn3_hi_niche; exact sub1_cmn3_hi_zero]

theorem cmn2_ne_of_ne_neg2 {w : BitVec 64} (hne : w ≠ resultOkNeg2Word) :
    ConditionHolds .NE (AtomSep.addPState w 2#64) = true := by
  rw [AtomSep.conditionHolds_NE_addPState, bne_iff_ne]; unfold resultOkNeg2Word at hne; bv_omega

theorem w64_readSlice0_eq (bs : List (BitVec 8)) (hbs : 8 ≤ bs.length) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0 = word64OfBytesLE bs 0 := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hbs; rfl

theorem and1_optU32Tag_32 (opt : Option (BitVec 32)) : (optU32Tag opt &&& 1#32) = optU32Tag opt := by
  cases opt <;> (dsimp only [optU32Tag]; decide)

theorem csel_optU32_getD (opt : Option (BitVec 32)) (val : BitVec 32) (hv : ∀ v, opt = some v → val = v) :
    (if ConditionHolds .NE (AtomSep.logicalPState (optU32Tag opt &&& 1#32)) = true then val else 0#32) = opt.getD 0#32 := by
  cases opt with
  | none =>
    simp only [AtomSep.conditionHolds_NE_logicalPState, Option.getD_none]
    dsimp only [optU32Tag]
    simp only [show ((0#32 &&& 1#32) != 0#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
  | some v =>
    rw [hv v rfl]
    simp only [AtomSep.conditionHolds_NE_logicalPState, Option.getD_some]
    dsimp only [optU32Tag]
    simp only [show ((1#32 &&& 1#32) != 0#32) = true by decide, ↓reduceIte]

/-! ## 4. Byte Reconstruction & `SignalMessageOwn` / `PreKeySignalMessageOwn` Packing -/

theorem reconstruct_32_from_16_16 (bs : List (BitVec 8)) (p : BitVec 64) (hbs : bs.length = 32) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 16) 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 16) 0))) ⊢ ptsTo p .full bs := by
  rw [leBytes128_slice bs 0 (by omega), leBytes128_slice bs 16 (by omega)]
  have j := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 16) (bs2 := (bs.drop 16).take 16) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 16).length = 16 by simp [hbs], drop_take_merge bs 0 16 16,
      List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 32)] at j
  exact Entails.of_eq j

theorem reconstruct_32_direct (bs : List (BitVec 8)) (p : BitVec 64) (hbs : bs.length = 32) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) ⊢ ptsTo p .full bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)]
  have j := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 16) (bs2 := (bs.drop 16).take 16) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 16).length = 16 by simp [hbs], drop_take_merge bs 0 16 16,
      List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 32)] at j
  exact Entails.of_eq j

theorem reconstruct_48_spe_ik (bs : List (BitVec 8)) (p : BitVec 64) (hbs : bs.length = 48) :
    (ptsTo p .full (leBytes64 (word64OfBytesLE bs 0)) ∗
     ptsTo (p + 8#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 8 16) 0)) ∗
     ptsTo (p + 24#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 24 16) 0)) ∗
     ptsTo (p + 40#64) .full (leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice bs 40 8) 0))) ⊢ ptsTo p .full bs := by
  have h0 : leBytes64 (word64OfBytesLE bs 0) = (bs.drop 0).take 8 := by rw [← w64_readSlice0_eq bs (by omega)]; exact leBytes64_slice bs 0 (by omega)
  rw [h0, leBytes128_slice bs 8 (by omega), leBytes128_slice bs 24 (by omega), leBytes64_slice bs 40 (by omega)]
  have j1 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := (bs.drop 8).take 16) (bs2 := (bs.drop 24).take 16) (by simp [hbs])).symm
  rw [show ((bs.drop 8).take 16).length = 16 by simp [hbs], show (p + 8#64) + 16#64 = p + 24#64 by bv_omega, drop_take_merge bs 8 16 16] at j1
  have j2 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 8) (bs2 := (bs.drop 8).take 32) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 8).length = 8 by simp [hbs], drop_take_merge bs 0 8 32] at j2
  have j3 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 40) (bs2 := (bs.drop 40).take 8) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 40).length = 40 by simp [hbs], drop_take_merge bs 0 40 8, List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 48)] at j3
  simp only [Nat.reduceAdd] at j1 j2 j3
  sep_rw [Entails.of_eq j1]; sep_rw [Entails.of_eq j2]; sep_rw [Entails.of_eq j3]; exact Entails.rfl

theorem reconstruct_48_q3 (bs : List (BitVec 8)) (p : BitVec 64) (hbs : bs.length = 48) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 16) 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 16) 0)) ∗
     ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 32 16) 0))) ⊢ ptsTo p .full bs := by
  rw [leBytes128_slice bs 0 (by omega), leBytes128_slice bs 16 (by omega), leBytes128_slice bs 32 (by omega)]
  have j1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 16) (bs2 := (bs.drop 16).take 16) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 16).length = 16 by simp [hbs], drop_take_merge bs 0 16 16] at j1
  have j2 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 32) (bs2 := (bs.drop 32).take 16) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 32).length = 32 by simp [hbs], drop_take_merge bs 0 32 16, List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 48)] at j2
  simp only [Nat.reduceAdd] at j1 j2; sep_rw [Entails.of_eq j1]; sep_rw [Entails.of_eq j2]; exact Entails.rfl

theorem reconstruct_112_q7 (bs : List (BitVec 8)) (p : BitVec 64) (hbs : bs.length = 112) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 16) 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 16) 0)) ∗
     ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 32 16) 0)) ∗
     ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 48 16) 0)) ∗
     ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 64 16) 0)) ∗
     ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 80 16) 0)) ∗
     ptsTo (p + 96#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 96 16) 0))) ⊢ ptsTo p .full bs := by
  rw [leBytes128_slice bs 0 (by omega), leBytes128_slice bs 16 (by omega), leBytes128_slice bs 32 (by omega),
      leBytes128_slice bs 48 (by omega), leBytes128_slice bs 64 (by omega), leBytes128_slice bs 80 (by omega),
      leBytes128_slice bs 96 (by omega)]
  have step : ∀ (off a b : Nat), off + a + b ≤ 112 →
      (ptsTo (p + BitVec.ofNat 64 off) .full ((bs.drop off).take a) ∗
       ptsTo (p + BitVec.ofNat 64 (off + a)) .full ((bs.drop (off + a)).take b)) =
      ptsTo (p + BitVec.ofNat 64 off) .full ((bs.drop off).take (a + b)) := by
    intro off a b hle
    have h := (ptsTo_append (addr := p + BitVec.ofNat 64 off) (dq := .full)
      (bs1 := (bs.drop off).take a) (bs2 := (bs.drop (off + a)).take b) (by simp [hbs]; omega)).symm
    rw [show ((bs.drop off).take a).length = a by simp [hbs]; omega, drop_take_merge bs off a b,
        show (p + BitVec.ofNat 64 off) + BitVec.ofNat 64 a = p + BitVec.ofNat 64 (off + a) by bv_omega] at h
    exact h
  have j1 := step 0 16 16 (by omega); have j2 := step 0 32 16 (by omega); have j3 := step 0 48 16 (by omega)
  have j4 := step 0 64 16 (by omega); have j5 := step 0 80 16 (by omega); have j6 := step 0 96 16 (by omega)
  simp only [Nat.reduceAdd, BitVec.add_zero] at j1 j2 j3 j4 j5 j6
  rw [List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 112)] at j6
  sep_rw [Entails.of_eq j1]; sep_rw [Entails.of_eq j2]; sep_rw [Entails.of_eq j3]
  sep_rw [Entails.of_eq j4]; sep_rw [Entails.of_eq j5]; sep_rw [Entails.of_eq j6]; exact Entails.rfl

theorem unpack_signalMessage_8_112 (block : BitVec 64 → Nat → SepProp)
    (sm : SignalMessage) (addrs : Option (List (BitVec 8))) (src dst : BitVec 64) (hdst : dst.toNat + 120 ≤ 2 ^ 64) :
    SignalMessageOwn block src .full sm addrs ⊢
      ∃ₛ cap : Nat, ∃ₛ raw112 : List (BitVec 8),
        ⌜cap < 2 ^ 63 ∧ raw112.length = 112⌝ ∗ ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsTo (src + 8#64) .full raw112 ∗
        ((ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsTo (dst + 8#64) .full raw112) -∗ SignalMessageOwn block dst .full sm addrs) := by
  conv_lhs => dsimp only [SignalMessageOwn, RustVecU8Own]
  refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_; rw [sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
  conv_lhs => simp only [sepConj_assoc, ↓reduceIte]
  refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hbnz, hbbnd⟩ => ?_
  let Hpq := if cap = 0 then emp else ptsTo bufPtr .full sm.pqRatchet ∗ (ptsToUninit (bufPtr + BitVec.ofNat 64 sm.pqRatchet.length) (cap - sm.pqRatchet.length) ∗ block bufPtr cap)
  have h1 := reloc_pair (reloc_frame_r Hpq (reloc_hdr16 .full bufPtr (BitVec.ofNat 64 sm.pqRatchet.length))) (reloc_boxSlice block .full sm.ciphertext)
  have h2 := reloc_pair (reloc_pair (reloc_pair h1 (reloc_boxSlice block .full sm.serialized)) (reloc_publicKey .full sm.senderRatchetKey)) (reloc_optBoxSlice block .full addrs)
  have h3 := reloc_pair (reloc_pair h2 ((show (leBytes32 sm.counter).length = 4 by simp) ▸ reloc_ptsTo .full (leBytes32 sm.counter))) ((show (leBytes32 sm.previousCounter).length = 4 by simp) ▸ reloc_ptsTo .full (leBytes32 sm.previousCounter))
  have h8 := reloc_pair (reloc_pair h3 ((show ([sm.messageVersion] : List (BitVec 8)).length = 1 from rfl) ▸ reloc_ptsTo .full [sm.messageVersion])) (hpad ▸ reloc_ptsTo .full pad)
  let TailAt : BitVec 64 → SepProp := fun q =>
    (ptsToU64 q .full bufPtr ∗ ptsToU64 (q + 8#64) .full (BitVec.ofNat 64 sm.pqRatchet.length) ∗ Hpq) ∗
    RustBoxSliceOwn block (q + 0x10#64) .full sm.ciphertext ∗ RustBoxSliceOwn block (q + 0x20#64) .full sm.serialized ∗
    PublicKeyAt (q + 0x30#64) .full sm.senderRatchetKey ∗ OptBoxSliceOwn block (q + 0x50#64) .full addrs ∗
    ptsToU32 (q + 0x60#64) .full sm.counter ∗ ptsToU32 (q + 0x64#64) .full sm.previousCounter ∗ ptsToU8 (q + 0x68#64) .full sm.messageVersion ∗ ptsTo (q + 0x69#64) .full pad
  have hrel112 : RelocAt TailAt .full 112 := reloc_congr (fun q => by dsimp only [TailAt]; simp only [Nat.reduceAdd, sepConj_assoc]; rfl) h8
  have hdst8 : (dst + 8#64).toNat + 112 ≤ 2 ^ 64 := add_off_bd (tot := 120) hdst (by omega)
  change (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bufPtr ∗ ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 sm.pqRatchet.length) ∗ Hpq ∗
    RustBoxSliceOwn block (src + 0x18#64) .full sm.ciphertext ∗ RustBoxSliceOwn block (src + 0x28#64) .full sm.serialized ∗ PublicKeyAt (src + 0x38#64) .full sm.senderRatchetKey ∗
    OptBoxSliceOwn block (src + 0x58#64) .full addrs ∗ ptsToU32 (src + 0x68#64) .full sm.counter ∗ ptsToU32 (src + 0x6c#64) .full sm.previousCounter ∗
    ptsToU8 (src + 0x70#64) .full sm.messageVersion ∗ ptsTo (src + 0x71#64) .full pad) ⊢ _
  rw [show (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bufPtr ∗ ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 sm.pqRatchet.length) ∗ Hpq ∗
    RustBoxSliceOwn block (src + 0x18#64) .full sm.ciphertext ∗ RustBoxSliceOwn block (src + 0x28#64) .full sm.serialized ∗ PublicKeyAt (src + 0x38#64) .full sm.senderRatchetKey ∗
    OptBoxSliceOwn block (src + 0x58#64) .full addrs ∗ ptsToU32 (src + 0x68#64) .full sm.counter ∗ ptsToU32 (src + 0x6c#64) .full sm.previousCounter ∗
    ptsToU8 (src + 0x70#64) .full sm.messageVersion ∗ ptsTo (src + 0x71#64) .full pad) = (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ TailAt (src + 8#64)) by
    dsimp only [TailAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]]
  refine Entails.trans (sepConj_mono_right _ (hrel112 (src + 8#64) (dst + 8#64) hdst8)) ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun raw112 => ?_
  rw [show (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ (⌜raw112.length = 112⌝ ∗ ptsTo (src + 8#64) .full raw112 ∗ (ptsTo (dst + 8#64) .full raw112 -∗ TailAt (dst + 8#64)))) =
    (⌜raw112.length = 112⌝ ∗ ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsTo (src + 8#64) .full raw112 ∗ (ptsTo (dst + 8#64) .full raw112 -∗ TailAt (dst + 8#64))) by sep_perm]
  refine pure_sepConj_elim_left fun hlen112 => ?_
  let OutB : Nat → List (BitVec 8) → SepProp := fun c r112 =>
    ⌜c < 2 ^ 63 ∧ r112.length = 112⌝ ∗ ptsToU64 src .full (BitVec.ofNat 64 c) ∗ ptsTo (src + 8#64) .full r112 ∗
    ((ptsToU64 dst .full (BitVec.ofNat 64 c) ∗ ptsTo (dst + 8#64) .full r112) -∗ SignalMessageOwn block dst .full sm addrs)
  refine Entails.trans ?_ (Entails.trans (sepExists_intro (OutB cap) raw112) (sepExists_intro (fun c => sepExists (OutB c)) cap))
  dsimp only [OutB]; refine pure_sepConj_intro_left ⟨hc63, hlen112⟩ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  have hmp : ((ptsTo (dst + 8#64) .full raw112 -∗ TailAt (dst + 8#64)) ∗ (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsTo (dst + 8#64) .full raw112)) ⊢
      ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ TailAt (dst + 8#64) := by
    rw [show ((ptsTo (dst + 8#64) .full raw112 -∗ TailAt (dst + 8#64)) ∗ (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsTo (dst + 8#64) .full raw112)) =
      (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ((ptsTo (dst + 8#64) .full raw112 -∗ TailAt (dst + 8#64)) ∗ ptsTo (dst + 8#64) .full raw112)) by sep_perm]
    exact sepConj_mono_right _ (sepImp_mp _ _)
  refine Entails.trans hmp ?_; dsimp only [SignalMessageOwn, TailAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (sepExists_intro _ pad); refine pure_sepConj_intro_left ⟨hdst, hpad⟩ ?_
  have hvec_dst : (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ (ptsToU64 (dst + 8#64) .full bufPtr ∗
      ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 sm.pqRatchet.length) ∗ Hpq)) ⊢ RustVecU8Own block dst .full sm.pqRatchet := by
    let VecB : Nat → BitVec 64 → SepProp := fun c bp =>
      ⌜dst.toNat + 24 ≤ 2 ^ 64 ∧ sm.pqRatchet.length ≤ c ∧ c < 2 ^ 63 ∧ bp ≠ 0#64 ∧ bp.toNat + c ≤ 2 ^ 64⌝ ∗
      ptsToU64 dst .full (BitVec.ofNat 64 c) ∗ ptsToU64 (dst + 8#64) .full bp ∗ ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 sm.pqRatchet.length) ∗
      (if c = 0 then emp else ptsTo bp .full sm.pqRatchet ∗
        if Dfrac.full = .full then ptsToUninit (bp + BitVec.ofNat 64 sm.pqRatchet.length) (c - sm.pqRatchet.length) ∗ block bp c else emp)
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (Entails.trans (sepExists_intro (VecB cap) bufPtr) (sepExists_intro (fun c => sepExists (VecB c)) cap))
    dsimp only [VecB, Hpq]; simp only [↓reduceIte]; exact pure_sepConj_intro_left ⟨by omega, hle, hc63, hbnz, hbbnd⟩ (by sep_frame)
  rw [← sepConj_assoc]; sep_rw [hvec_dst]; sep_frame

theorem pack_sret_none_wand {block : BitVec 64 → Nat → SepProp} {sretPtr : BitVec 64} {raw48 tail192 : List (BitVec 8)}
    (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (ht192 : tail192.length = 192) :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsTo (sretPtr + 8#64) .full raw48 ∗
      (ptsTo (sretPtr + 8#64) .full raw48 -∗ SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full) ∗
      ptsTo (sretPtr + 0x38#64) .full tail192) ⊢ PreKeySignalMessageOptOwn block sretPtr none := by
  have hmp : (ptsTo (sretPtr + 8#64) .full raw48 ∗ (ptsTo (sretPtr + 8#64) .full raw48 -∗ SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full)) ⊢
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full := by rw [AtomSep.sepConj_comm]; exact sepImp_mp _ _
  unfold PreKeySignalMessageOptOwn
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 sretPtr .full vecNoneNicheWord ∗
    (ptsTo (sretPtr + 8#64) .full raw48 ∗ (ptsTo (sretPtr + 8#64) .full raw48 -∗ SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full)) ∗ ptsTo (sretPtr + 0x38#64) .full tail192) ?_
  sep_rw [hmp]; refine Entails.trans ?_ (sepExists_intro _ tail192)
  exact pure_sepConj_intro_left ⟨hsret, ht192⟩ (by sep_frame)

theorem pack_baseKey_32 (p : BitVec 64) (pk : PublicKey)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (hp32 : p.toNat + 32 ≤ 2 ^ 64)
    (hbs : pk.bytes.toList = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) :
    (ptsTo p .full [b0, b1, b2] ∗ ptsTo (p + 3#64) .full [b3, b4, b5, b6] ∗ ptsTo (p + 7#64) .full [b7] ∗ ptsTo (p + 8#64) .full [b8] ∗
     ptsTo (p + 9#64) .full [b9, b10, b11, b12] ∗ ptsTo (p + 13#64) .full [b13, b14] ∗ ptsTo (p + 15#64) .full [b15, b16, b17, b18, b19, b20, b21, b22] ∗
     ptsTo (p + 23#64) .full [b23, b24, b25, b26, b27, b28, b29, b30] ∗ ptsTo (p + 31#64) .full [b31]) ⊢ PublicKeyAt p .full pk := by
  dsimp only [PublicKeyAt]; refine pure_sepConj_intro_left hp32 ?_; rw [hbs]
  have j1 := (ptsTo_append (addr := p + 23#64) (dq := .full) (bs1 := [b23, b24, b25, b26, b27, b28, b29, b30]) (bs2 := [b31]) (by simp)).symm
  rw [show ([b23, b24, b25, b26, b27, b28, b29, b30] : List (BitVec 8)).length = 8 from rfl, show (p + 23#64) + 8#64 = p + 31#64 by bv_omega] at j1
  have j2 := (ptsTo_append (addr := p + 15#64) (dq := .full) (bs1 := [b15, b16, b17, b18, b19, b20, b21, b22]) (bs2 := [b23, b24, b25, b26, b27, b28, b29, b30, b31]) (by simp)).symm
  rw [show ([b15, b16, b17, b18, b19, b20, b21, b22] : List (BitVec 8)).length = 8 from rfl, show (p + 15#64) + 8#64 = p + 23#64 by bv_omega] at j2
  have j3 := (ptsTo_append (addr := p + 13#64) (dq := .full) (bs1 := [b13, b14]) (bs2 := [b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) (by simp)).symm
  rw [show ([b13, b14] : List (BitVec 8)).length = 2 from rfl, show (p + 13#64) + 2#64 = p + 15#64 by bv_omega] at j3
  have j4 := (ptsTo_append (addr := p + 9#64) (dq := .full) (bs1 := [b9, b10, b11, b12]) (bs2 := [b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) (by simp)).symm
  rw [show ([b9, b10, b11, b12] : List (BitVec 8)).length = 4 from rfl, show (p + 9#64) + 4#64 = p + 13#64 by bv_omega] at j4
  have j5 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [b8]) (bs2 := [b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) (by simp)).symm
  rw [show ([b8] : List (BitVec 8)).length = 1 from rfl, show (p + 8#64) + 1#64 = p + 9#64 by bv_omega] at j5
  have j6 := (ptsTo_append (addr := p + 7#64) (dq := .full) (bs1 := [b7]) (bs2 := [b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) (by simp)).symm
  rw [show ([b7] : List (BitVec 8)).length = 1 from rfl, show (p + 7#64) + 1#64 = p + 8#64 by bv_omega] at j6
  have j7 := (ptsTo_append (addr := p + 3#64) (dq := .full) (bs1 := [b3, b4, b5, b6]) (bs2 := [b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) (by simp)).symm
  rw [show ([b3, b4, b5, b6] : List (BitVec 8)).length = 4 from rfl, show (p + 3#64) + 4#64 = p + 7#64 by bv_omega] at j7
  have j8 := (ptsTo_append (addr := p) (dq := .full) (bs1 := [b0, b1, b2]) (bs2 := [b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) (by simp)).symm
  rw [show ([b0, b1, b2] : List (BitVec 8)).length = 3 from rfl] at j8
  simp only [List.cons_append, List.nil_append] at j1 j2 j3 j4 j5 j6 j7 j8
  sep_rw [Entails.of_eq j1]; sep_rw [Entails.of_eq j2]; sep_rw [Entails.of_eq j3]; sep_rw [Entails.of_eq j4]
  sep_rw [Entails.of_eq j5]; sep_rw [Entails.of_eq j6]; sep_rw [Entails.of_eq j7]; sep_rw [Entails.of_eq j8]; exact Entails.rfl

private theorem pack_optKyber_none_at_90 (block : BitVec 64 → Nat → SepProp)
    (ptr ptrW lenW : BitVec 64) (kpkVal : BitVec 32) (pad4 : List (BitVec 8)) (h24 : ptr.toNat + 24 ≤ 2 ^ 64) (hpad : pad4.length = 4) :
    (ptsToU64 ptr .full ptrW ∗ ptsToU64 (ptr + 8#64) .full lenW ∗ ptsToU32 (ptr + 16#64) .full kpkVal ∗ ptsTo (ptr + 20#64) .full pad4 ∗ OptBoxSliceRegOwn block ptrW lenW none) ⊢
    OptKyberPayloadOwn block ptr .full none := by
  dsimp only [OptBoxSliceRegOwn, OptKyberPayloadOwn]
  rw [show (ptsToU64 ptr .full ptrW ∗ ptsToU64 (ptr + 8#64) .full lenW ∗ ptsToU32 (ptr + 16#64) .full kpkVal ∗ ptsTo (ptr + 20#64) .full pad4 ∗ (⌜ptrW = 0#64⌝ ∗ emp)) =
    (⌜ptrW = 0#64⌝ ∗ ptsToU64 ptr .full ptrW ∗ ptsToU64 (ptr + 8#64) .full lenW ∗ ptsToU32 (ptr + 16#64) .full kpkVal ∗ ptsTo (ptr + 20#64) .full pad4) by sep_perm]
  refine pure_sepConj_elim_left fun hp0 => ?_; subst hp0
  have j1 := (ptsTo_append (addr := ptr + 16#64) (dq := .full) (bs1 := leBytes32 kpkVal) (bs2 := pad4) (by simp [hpad])).symm
  rw [show (leBytes32 kpkVal).length = 4 by simp, show (ptr + 16#64) + 4#64 = ptr + 20#64 by bv_omega] at j1
  have j2 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := leBytes64 lenW) (bs2 := leBytes32 kpkVal ++ pad4) (by simp [hpad])).symm
  rw [show (leBytes64 lenW).length = 8 by simp, show (ptr + 8#64) + 8#64 = ptr + 16#64 by bv_omega] at j2
  dsimp only [ptsToU64, ptsToU32]; sep_rw [Entails.of_eq j1]; sep_rw [Entails.of_eq j2]
  refine Entails.trans ?_ (sepExists_intro _ (leBytes64 lenW ++ (leBytes32 kpkVal ++ pad4)))
  exact pure_sepConj_intro_left ⟨h24, by simp [hpad]⟩ (by sep_frame)

theorem pack_optKyber_at_90 (block : BitVec 64 → Nat → SepProp)
    (ptr ptrW lenW : BitVec 64) (kpkVal : BitVec 32) (pad4 : List (BitVec 8))
    (kpkOpt : Option (BitVec 32)) (kctOpt : Option (List (BitVec 8)))
    (h24 : ptr.toNat + 24 ≤ 2 ^ 64) (hpad : pad4.length = 4) (hkpk_v : ∀ k, kpkOpt = some k → kpkVal = k) :
    (ptsToU64 ptr .full ptrW ∗ ptsToU64 (ptr + 8#64) .full lenW ∗ ptsToU32 (ptr + 16#64) .full kpkVal ∗ ptsTo (ptr + 20#64) .full pad4 ∗
     OptBoxSliceRegOwn block ptrW lenW (kyberPayloadOf kpkOpt kctOpt)) ⊢ OptKyberPayloadOwn block ptr .full (kyberPayloadOf kpkOpt kctOpt) := by
  cases hkpk : kpkOpt with
  | none => exact pack_optKyber_none_at_90 block ptr ptrW lenW kpkVal pad4 h24 hpad
  | some kId =>
    cases hkct : kctOpt with
    | none => exact pack_optKyber_none_at_90 block ptr ptrW lenW kpkVal pad4 h24 hpad
    | some kct =>
      dsimp only [kyberPayloadOf, OptBoxSliceRegOwn, OptKyberPayloadOwn]; rw [hkpk_v kId hkpk]
      have hbox := rustBoxSliceOwn_of_ret (block := block) (hdrPtr := ptr) (retPtr := ptrW) (retLen := lenW) (bs := kct) (by omega)
      refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 ptr .full ptrW ∗ ptsToU64 (ptr + 8#64) .full lenW ∗ BoxSliceRetOwn block ptrW lenW kct) ∗ ptsToU32 (ptr + 16#64) .full kId ∗ ptsTo (ptr + 20#64) .full pad4) ?_
      sep_rw [hbox]; refine Entails.trans ?_ (sepExists_intro _ pad4)
      exact pure_sepConj_intro_left ⟨h24, hpad⟩ (by sep_frame)

end LibsignalBinary.Proofs.Protocol.CodecsPksm3a
