/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunReloc2 -- proof-setup: allow-public-import

/-!
# Message Byte-List Relocation & Slice-Read Helpers (`Cli.MainRunReloc3`)

Provides representation-polymorphic single-byte-list detach and reattach lemmas for
`SignalMessageOwn` (`120` B), `PreKeySignalMessageOwn` (`248` B), and `CiphertextMessageOwn`
(`248` B), plus SIMD `readSlice` / `ptsTo_join_slice` block-copy helpers for `Send` and `Recv` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunReloc3

open Arm64
open AtomSep (
  SepProp Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsTo_append
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc
)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord RustBoxSliceOwn OptBoxSliceOwn
  PublicKeyAt IdentityKeyAt SignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  OptPreKeyIdAt OptKyberPayloadOwn PreKeySignalMessageOwn
  CiphertextMessageVal CiphertextMessageOwn
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice
)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (
  pull_pure_2r pure_to_emp word64OfBytesLE_leBytes64_append
)

/-! ## 1. `readSlice` & `ptsTo` Block-Move Reassembly Helpers -/

theorem leBytes64_readSlice0 {bs : List (BitVec 8)} {off : Nat} (h : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice bs off 8) 0) =
      (bs.drop off).take 8 := by
  dsimp only [AtomSep.Pure.readSlice]
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := (bs.drop off).take 8) (off := 0)
    (by simp [Nat.min_eq_left (by omega : 8 ≤ bs.length - off)])]
  simp [List.take_take]

theorem leBytes128_readSlice0 {bs : List (BitVec 8)} {off : Nat} (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0) =
      (bs.drop off).take 16 := by
  dsimp only [AtomSep.Pure.readSlice]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := (bs.drop off).take 16) (off := 0)
    (by simp [Nat.min_eq_left (by omega : 16 ≤ bs.length - off)])]
  simp [List.take_take]

theorem ptsTo_join_slice64 {dst : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (hdst : dst.toNat + (off + 8) ≤ 2 ^ 64) (hlen : off + 8 ≤ bs.length) :
    (ptsTo dst .full (bs.take off) ∗
      ptsToU64 (dst + BitVec.ofNat 64 off) .full
        (word64OfBytesLE (AtomSep.Pure.readSlice bs off 8) 0)) =
      ptsTo dst .full (bs.take (off + 8)) := by
  dsimp only [ptsToU64]
  rw [leBytes64_readSlice0 hlen, List.take_add]
  have h1 : (bs.take off).length = off := by simp [Nat.min_eq_left (by omega : off ≤ bs.length)]
  have h2 : ((bs.drop off).take 8).length = 8 := by
    simp [Nat.min_eq_left (by omega : 8 ≤ bs.length - off)]
  symm
  rw [ptsTo_append (addr := dst) (by rw [h1, h2]; omega), h1]

theorem ptsTo_join_slice128 {dst : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (hdst : dst.toNat + (off + 16) ≤ 2 ^ 64) (hlen : off + 16 ≤ bs.length) :
    (ptsTo dst .full (bs.take off) ∗
      ptsToU128 (dst + BitVec.ofNat 64 off) .full
        (word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0)) =
      ptsTo dst .full (bs.take (off + 16)) := by
  dsimp only [ptsToU128]
  rw [leBytes128_readSlice0 hlen, List.take_add]
  have h1 : (bs.take off).length = off := by simp [Nat.min_eq_left (by omega : off ≤ bs.length)]
  have h2 : ((bs.drop off).take 16).length = 16 := by
    simp [Nat.min_eq_left (by omega : 16 ≤ bs.length - off)]
  symm
  rw [ptsTo_append (addr := dst) (by rw [h1, h2]; omega), h1]

/-! ## 2. `BoxSliceDetached` & `OptBoxSliceDetached` -/

@[expose] def BoxSliceDetached (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (bs16 : List (BitVec 8)) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜bs.length < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs16 = leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)⌝ ∗
    (if bs.length = 0 then emp else ptsTo bufPtr .full bs ∗ block bufPtr bs.length)

private theorem boxSlice_detach (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustBoxSliceOwn block ptr .full bs ⊢
      ∃ₛ bs16 : List (BitVec 8),
        ⌜bs16.length = 16⌝ ∗ ptsTo ptr .full bs16 ∗ BoxSliceDetached block bs bs16 := by
  unfold RustBoxSliceOwn BoxSliceDetached
  apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨_, hl63, hne, hbnd⟩
  let bs16 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)
  refine Entails.trans ?_ (sepExists_intro _ bs16)
  refine pure_sepConj_intro_left (by simp [bs16]) ?_
  have hj : (ptsToU64 ptr .full bufPtr ∗ ptsToU64 (ptr + 8#64) .full (BitVec.ofNat 64 bs.length)) =
      ptsTo ptr .full bs16 := by
    dsimp only [ptsToU64, bs16]; symm; rw [ptsTo_append (addr := ptr) (by simp)]; rfl
  rw [← sepConj_assoc, hj]; sep_cancel
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]; exact pure_sepConj_intro_left ⟨hl63, hne, hbnd, rfl⟩ Entails.rfl

private theorem boxSlice_reattach (block : BitVec 64 → Nat → SepProp)
    {dst : BitVec 64} {bs bs16 : List (BitVec 8)} (hdst : dst.toNat + 16 ≤ 2 ^ 64) :
    (ptsTo dst .full bs16 ∗ BoxSliceDetached block bs bs16) ⊢
      RustBoxSliceOwn block dst .full bs := by
  unfold BoxSliceDetached RustBoxSliceOwn
  rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro bufPtr
  apply pull_pure_2r; rintro ⟨hl63, hne, hbnd, hbs16⟩
  rw [hbs16, ptsTo_append (addr := dst) (by simp)]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [AtomSep.length_leBytes64, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨hdst, hl63, hne, hbnd⟩ (by dsimp only [ptsToU64]; sep_cancel)

@[expose] def OptBoxSliceDetached (block : BitVec 64 → Nat → SepProp)
    (opt : Option (List (BitVec 8))) (bs16 : List (BitVec 8)) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail8 : List (BitVec 8),
      ⌜tail8.length = 8 ∧ bs16 = leBytes64 0#64 ++ tail8⌝ ∗ emp
  | some bs => BoxSliceDetached block bs bs16

private theorem optBoxSlice_detach (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option (List (BitVec 8))) :
    OptBoxSliceOwn block ptr .full opt ⊢
      ∃ₛ bs16 : List (BitVec 8),
        ⌜bs16.length = 16⌝ ∗ ptsTo ptr .full bs16 ∗ OptBoxSliceDetached block opt bs16 := by
  cases opt with
  | none =>
    dsimp only [OptBoxSliceOwn, OptBoxSliceDetached]
    apply sepExists_elim; intro tail8; apply pure_sepConj_elim_left; rintro ⟨_, ht8⟩
    refine Entails.trans ?_ (sepExists_intro _ (leBytes64 0#64 ++ tail8))
    refine pure_sepConj_intro_left (by simp [ht8]) ?_
    have hj : (ptsToU64 ptr .full 0#64 ∗ ptsTo (ptr + 8#64) .full tail8) =
        ptsTo ptr .full (leBytes64 0#64 ++ tail8) := by
      dsimp only [ptsToU64]; symm; rw [ptsTo_append (addr := ptr) (by simp [ht8])]; rfl
    rw [hj]; sep_cancel; refine Entails.trans ?_ (sepExists_intro _ tail8)
    exact pure_sepConj_intro_left ⟨ht8, rfl⟩ Entails.rfl
  | some bs => exact boxSlice_detach block ptr bs

private theorem optBoxSlice_reattach (block : BitVec 64 → Nat → SepProp)
    {dst : BitVec 64} {opt : Option (List (BitVec 8))} {bs16 : List (BitVec 8)}
    (hdst : dst.toNat + 16 ≤ 2 ^ 64) :
    (ptsTo dst .full bs16 ∗ OptBoxSliceDetached block opt bs16) ⊢
      OptBoxSliceOwn block dst .full opt := by
  cases opt with
  | none =>
    dsimp only [OptBoxSliceDetached, OptBoxSliceOwn]
    rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro tail8
    apply pull_pure_2r; rintro ⟨ht8, hbs16⟩
    rw [hbs16, ptsTo_append (addr := dst) (by simp [ht8])]
    refine Entails.trans ?_ (sepExists_intro _ tail8)
    exact pure_sepConj_intro_left ⟨hdst, ht8⟩ (by dsimp only [ptsToU64]; sep_cancel)
  | some bs => exact boxSlice_reattach block hdst

/-! ## 3. `SignalMessageOwn` (`120` B) Detach & Reattach -/

/-- Detached heap ownership of `SignalMessageOwn` (`120` B) separated from `bs120`. -/
@[expose] def SmDetached (block : BitVec 64 → Nat → SepProp)
    (sm : SignalMessage) (addrs : Option (List (BitVec 8))) (bs120 : List (BitVec 8)) : SepProp :=
  ∃ₛ (pqCap : Nat) (pqPtr : BitVec 64) (bCt bSer bAddr pad7 : List (BitVec 8)),
    ⌜pad7.length = 7 ∧ sm.pqRatchet.length ≤ pqCap ∧ pqCap < 2 ^ 63 ∧
      pqPtr ≠ 0#64 ∧ pqPtr.toNat + pqCap ≤ 2 ^ 64 ∧
      bCt.length = 16 ∧ bSer.length = 16 ∧ bAddr.length = 16 ∧
      bs120 = (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqPtr ++
        leBytes64 (BitVec.ofNat 64 sm.pqRatchet.length)) ++
        bCt ++ bSer ++ sm.senderRatchetKey.bytes.toList ++ bAddr ++
        (leBytes32 sm.counter ++ leBytes32 sm.previousCounter ++
          (sm.messageVersion :: pad7))⌝ ∗
    ptsTo pqPtr .full sm.pqRatchet ∗ VecU8Tail block pqCap pqPtr .full sm.pqRatchet ∗
    BoxSliceDetached block sm.ciphertext bCt ∗
    BoxSliceDetached block sm.serialized bSer ∗
    OptBoxSliceDetached block addrs bAddr

theorem smOwn_detach (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sm : SignalMessage) (addrs : Option (List (BitVec 8))) :
    SignalMessageOwn block ptr .full sm addrs ⊢
      ∃ₛ (pqCap : Nat) (bs120 : List (BitVec 8)),
        ⌜ptr.toNat + 120 ≤ 2 ^ 64 ∧ bs120.length = 120 ∧ pqCap < 2 ^ 63 ∧
          word64OfBytesLE bs120 0 = BitVec.ofNat 64 pqCap⌝ ∗
        ptsTo ptr .full bs120 ∗ SmDetached block sm addrs bs120 := by
  unfold SignalMessageOwn PublicKeyAt
  apply sepExists_elim; intro pad7; apply pure_sepConj_elim_left; rintro ⟨hp120, hpad7⟩
  sep_rw [rustVecU8Own_open_slice block ptr .full sm.pqRatchet]
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pqCap
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pqPtr
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hpq_le, hpq63, hpq_ne, hpq_bnd, _⟩
  sep_rw [boxSlice_detach block (ptr + 0x18#64) sm.ciphertext]
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bCt
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hbCt
  sep_rw [boxSlice_detach block (ptr + 0x28#64) sm.serialized]
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bSer
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hbSer
  sep_rw [optBoxSlice_detach block (ptr + 0x58#64) addrs]
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bAddr
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hbAddr
  sep_rw [pure_to_emp ((ptr + 0x38#64).toNat + 32 ≤ 2 ^ 64)]
  let bPq := leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqPtr ++
    leBytes64 (BitVec.ofNat 64 sm.pqRatchet.length)
  let bPk := sm.senderRatchetKey.bytes.toList
  let bEnd := leBytes32 sm.counter ++ leBytes32 sm.previousCounter ++ (sm.messageVersion :: pad7)
  let bs120 := bPq ++ bCt ++ bSer ++ bPk ++ bAddr ++ bEnd
  have hbPq : bPq.length = 24 := by simp [bPq]
  have hbPk : bPk.length = 32 := by simp [bPk]
  have hbEnd : bEnd.length = 16 := by simp [bEnd, hpad7]
  have hbs120 : bs120.length = 120 := by simp [bs120, hbPq, hbCt, hbSer, hbPk, hbAddr, hbEnd]
  have hw0 : word64OfBytesLE bs120 0 = BitVec.ofNat 64 pqCap := by
    have hflat : bs120 = leBytes64 (BitVec.ofNat 64 pqCap) ++
        (leBytes64 pqPtr ++ leBytes64 (BitVec.ofNat 64 sm.pqRatchet.length) ++
          bCt ++ bSer ++ bPk ++ bAddr ++ bEnd) := by
      simp [bs120, bPq, List.append_assoc]
    rw [hflat]; exact word64OfBytesLE_leBytes64_append _ _
  have hjoin : (ptsToU64 ptr .full (BitVec.ofNat 64 pqCap) ∗
      ptsToU64 (ptr + 8#64) .full pqPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 sm.pqRatchet.length) ∗
      ptsTo (ptr + 0x18#64) .full bCt ∗ ptsTo (ptr + 0x28#64) .full bSer ∗
      ptsTo (ptr + 0x38#64) .full bPk ∗ ptsTo (ptr + 0x58#64) .full bAddr ∗
      ptsToU32 (ptr + 0x68#64) .full sm.counter ∗
      ptsToU32 (ptr + 0x6c#64) .full sm.previousCounter ∗
      ptsToU8 (ptr + 0x70#64) .full sm.messageVersion ∗
      ptsTo (ptr + 0x71#64) .full pad7) = ptsTo ptr .full bs120 := by
    dsimp only [ptsToU64, ptsToU32, ptsToU8, bs120, bPq, bEnd]; symm
    rw [ptsTo_append (addr := ptr) (by simp [hbCt, hbSer, hbPk, hbAddr, hpad7])]
    rw [ptsTo_append (addr := ptr) (by simp [hbCt, hbSer, hbPk, hbAddr])]
    rw [ptsTo_append (addr := ptr) (by simp [hbCt, hbSer, hbPk])]
    rw [ptsTo_append (addr := ptr) (by simp [hbCt, hbSer])]
    rw [ptsTo_append (addr := ptr) (by simp [hbCt])]
    rw [ptsTo_append (addr := ptr) (by simp)]
    rw [ptsTo_append (addr := ptr) (by simp)]
    simp only [List.length_append, AtomSep.length_leBytes64, hbCt, hbSer, hbPk, hbAddr,
      Nat.reduceAdd]
    rw [ptsTo_append (addr := ptr + 0x68#64) (by simp [hpad7])]
    rw [ptsTo_append (addr := ptr + 0x68#64) (by simp)]
    simp only [List.length_append, AtomSep.length_leBytes32,
      Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    have h70 := ptsTo_append (addr := ptr + 0x70#64) (dq := .full)
      (bs1 := [sm.messageVersion]) (bs2 := pad7) (by simp [hpad7])
    simp only [List.singleton_append, List.length_cons, List.length_nil, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at h70
    rw [h70]; simp only [sepConj_assoc]
  refine Entails.trans ?_ (sepExists_intro _ pqCap)
  refine Entails.trans ?_ (sepExists_intro _ bs120)
  refine pure_sepConj_intro_left ⟨hp120, hbs120, hpq63, hw0⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 ptr .full (BitVec.ofNat 64 pqCap) ∗
      ptsToU64 (ptr + 8#64) .full pqPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 sm.pqRatchet.length) ∗
      ptsTo (ptr + 0x18#64) .full bCt ∗ ptsTo (ptr + 0x28#64) .full bSer ∗
      ptsTo (ptr + 0x38#64) .full bPk ∗ ptsTo (ptr + 0x58#64) .full bAddr ∗
      ptsToU32 (ptr + 0x68#64) .full sm.counter ∗
      ptsToU32 (ptr + 0x6c#64) .full sm.previousCounter ∗
      ptsToU8 (ptr + 0x70#64) .full sm.messageVersion ∗
      ptsTo (ptr + 0x71#64) .full pad7) ∗
    (ptsTo pqPtr .full sm.pqRatchet ∗ VecU8Tail block pqCap pqPtr .full sm.pqRatchet ∗
      BoxSliceDetached block sm.ciphertext bCt ∗
      BoxSliceDetached block sm.serialized bSer ∗
      OptBoxSliceDetached block addrs bAddr)) ?_
  rw [hjoin]; sep_cancel; unfold SmDetached
  refine Entails.trans ?_ (sepExists_intro _ pqCap)
  refine Entails.trans ?_ (sepExists_intro _ pqPtr)
  refine Entails.trans ?_ (sepExists_intro _ bCt)
  refine Entails.trans ?_ (sepExists_intro _ bSer)
  refine Entails.trans ?_ (sepExists_intro _ bAddr)
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  exact pure_sepConj_intro_left
    ⟨hpad7, hpq_le, hpq63, hpq_ne, hpq_bnd, hbCt, hbSer, hbAddr, rfl⟩ (by sep_cancel)

theorem smOwn_reattach (block : BitVec 64 → Nat → SepProp)
    {dst : BitVec 64} {sm : SignalMessage} {addrs : Option (List (BitVec 8))} {bs120 : List (BitVec 8)}
    (hdst : dst.toNat + 120 ≤ 2 ^ 64) :
    (ptsTo dst .full bs120 ∗ SmDetached block sm addrs bs120) ⊢
      SignalMessageOwn block dst .full sm addrs := by
  unfold SmDetached SignalMessageOwn PublicKeyAt
  simp only [AtomSep.sepExists_sepConj_right]
  apply sepExists_elim; intro pqCap; apply sepExists_elim; intro pqPtr
  apply sepExists_elim; intro bCt; apply sepExists_elim; intro bSer
  apply sepExists_elim; intro bAddr; apply sepExists_elim; intro pad7
  apply pull_pure_2r
  rintro ⟨hpad7, hpq_le, hpq63, hpq_ne, hpq_bnd, hbCt, hbSer, hbAddr, hbs120⟩
  have hbPk : sm.senderRatchetKey.bytes.toList.length = 32 := by simp
  have hsplit : ptsTo dst .full bs120 =
      (ptsToU64 dst .full (BitVec.ofNat 64 pqCap) ∗
        ptsToU64 (dst + 8#64) .full pqPtr ∗
        ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 sm.pqRatchet.length) ∗
        ptsTo (dst + 0x18#64) .full bCt ∗ ptsTo (dst + 0x28#64) .full bSer ∗
        ptsTo (dst + 0x38#64) .full sm.senderRatchetKey.bytes.toList ∗
        ptsTo (dst + 0x58#64) .full bAddr ∗
        ptsToU32 (dst + 0x68#64) .full sm.counter ∗
        ptsToU32 (dst + 0x6c#64) .full sm.previousCounter ∗
        ptsToU8 (dst + 0x70#64) .full sm.messageVersion ∗
        ptsTo (dst + 0x71#64) .full pad7) := by
    rw [hbs120]; dsimp only [ptsToU64, ptsToU32, ptsToU8]
    rw [ptsTo_append (addr := dst) (by simp [hbCt, hbSer, hbPk, hbAddr, hpad7])]
    rw [ptsTo_append (addr := dst) (by simp [hbCt, hbSer, hbPk, hbAddr])]
    rw [ptsTo_append (addr := dst) (by simp [hbCt, hbSer, hbPk])]
    rw [ptsTo_append (addr := dst) (by simp [hbCt, hbSer])]
    rw [ptsTo_append (addr := dst) (by simp [hbCt])]
    rw [ptsTo_append (addr := dst) (by simp)]
    rw [ptsTo_append (addr := dst) (by simp)]
    simp only [List.length_append, AtomSep.length_leBytes64, hbCt, hbSer, hbPk, hbAddr,
      Nat.reduceAdd]
    rw [ptsTo_append (addr := dst + 0x68#64) (by simp [hpad7])]
    rw [ptsTo_append (addr := dst + 0x68#64) (by simp)]
    simp only [List.length_append, AtomSep.length_leBytes32,
      Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    have h70 := ptsTo_append (addr := dst + 0x70#64) (dq := .full)
      (bs1 := [sm.messageVersion]) (bs2 := pad7) (by simp [hpad7])
    simp only [List.singleton_append, List.length_cons, List.length_nil, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at h70
    rw [h70]; simp only [sepConj_assoc]
  rw [hsplit]
  have hbnd (k n : Nat) (hkn : k + n ≤ 120 ∧ 0 < n) : (dst + BitVec.ofNat 64 k).toNat + n ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : dst.toNat + k < 2 ^ 64)]; omega
  have rPq := rustVecU8Own_close_slice block (hdrPtr := dst) (bufPtr := pqPtr) (cap := pqCap)
    (dq := .full) (bs := sm.pqRatchet) (by omega) hpq_le hpq63 hpq_ne hpq_bnd
  have rCt := boxSlice_reattach block (dst := dst + 0x18#64) (bs := sm.ciphertext) (bs16 := bCt)
    (hbnd 0x18 16 (by omega))
  have rSer := boxSlice_reattach block (dst := dst + 0x28#64) (bs := sm.serialized) (bs16 := bSer)
    (hbnd 0x28 16 (by omega))
  have rAddr := optBoxSlice_reattach block (dst := dst + 0x58#64) (opt := addrs) (bs16 := bAddr)
    (hbnd 0x58 16 (by omega))
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hdst, hpad7⟩ ?_
  sep_rw [rPq]; sep_rw [rCt]; sep_rw [rSer]; sep_rw [rAddr]
  have rPk : ptsTo (dst + 0x38#64) .full sm.senderRatchetKey.bytes.toList ⊢
      ⌜(dst + 0x38#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsTo (dst + 0x38#64) .full sm.senderRatchetKey.bytes.toList :=
    pure_sepConj_intro_left (hbnd 0x38 32 (by omega)) Entails.rfl
  sep_rw [rPk]; sep_cancel

/-! ## 4. `PreKeySignalMessageOwn` (`248` B) & `CiphertextMessageOwn` (`248` B) Detach & Reattach -/

@[expose] def OptPreKeyIdDetached (opt : Option (BitVec 32)) (bs8 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ∃ₛ tail4 : List (BitVec 8), ⌜tail4.length = 4 ∧ bs8 = leBytes32 0#32 ++ tail4⌝ ∗ emp
  | some id => ⌜bs8 = leBytes32 1#32 ++ leBytes32 id⌝ ∗ emp

private theorem optPreKeyId_detach (ptr : BitVec 64) (opt : Option (BitVec 32)) :
    OptPreKeyIdAt ptr .full opt ⊢
      ∃ₛ bs8 : List (BitVec 8), ⌜bs8.length = 8⌝ ∗ ptsTo ptr .full bs8 ∗ OptPreKeyIdDetached opt bs8 := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt, OptPreKeyIdDetached]
    apply sepExists_elim; intro t4; apply pure_sepConj_elim_left; rintro ⟨_, ht4⟩
    refine Entails.trans ?_ (sepExists_intro _ (leBytes32 0#32 ++ t4))
    refine pure_sepConj_intro_left (by simp [ht4]) ?_
    have hj : (ptsToU32 ptr .full 0#32 ∗ ptsTo (ptr + 4#64) .full t4) =
        ptsTo ptr .full (leBytes32 0#32 ++ t4) := by
      dsimp only [ptsToU32]; symm; rw [ptsTo_append (addr := ptr) (by simp [ht4])]; rfl
    rw [hj]; sep_cancel; refine Entails.trans ?_ (sepExists_intro _ t4)
    exact pure_sepConj_intro_left ⟨ht4, rfl⟩ Entails.rfl
  | some id =>
    dsimp only [OptPreKeyIdAt, OptPreKeyIdDetached]
    apply pure_sepConj_elim_left; intro _
    refine Entails.trans ?_ (sepExists_intro _ (leBytes32 1#32 ++ leBytes32 id))
    refine pure_sepConj_intro_left (by simp) ?_
    have hj : (ptsToU32 ptr .full 1#32 ∗ ptsToU32 (ptr + 4#64) .full id) =
        ptsTo ptr .full (leBytes32 1#32 ++ leBytes32 id) := by
      dsimp only [ptsToU32]; symm; rw [ptsTo_append (addr := ptr) (by simp)]; rfl
    rw [hj]; sep_cancel

private theorem optPreKeyId_reattach {dst : BitVec 64} {opt : Option (BitVec 32)} {bs8 : List (BitVec 8)}
    (hdst : dst.toNat + 8 ≤ 2 ^ 64) :
    (ptsTo dst .full bs8 ∗ OptPreKeyIdDetached opt bs8) ⊢ OptPreKeyIdAt dst .full opt := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdDetached, OptPreKeyIdAt]
    rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro t4
    apply pull_pure_2r; rintro ⟨ht4, hbs8⟩
    rw [hbs8, ptsTo_append (addr := dst) (by simp [ht4])]
    refine Entails.trans ?_ (sepExists_intro _ t4)
    exact pure_sepConj_intro_left ⟨hdst, ht4⟩ (by dsimp only [ptsToU32]; sep_cancel)
  | some id =>
    dsimp only [OptPreKeyIdDetached, OptPreKeyIdAt]
    apply pull_pure_2r; intro hbs8
    rw [hbs8, ptsTo_append (addr := dst) (by simp)]
    exact pure_sepConj_intro_left hdst (by dsimp only [ptsToU32]; sep_cancel)

@[expose] def OptKyberDetached (block : BitVec 64 → Nat → SepProp)
    (opt : Option KyberPayload) (bs24 : List (BitVec 8)) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail16 : List (BitVec 8), ⌜tail16.length = 16 ∧ bs24 = leBytes64 0#64 ++ tail16⌝ ∗ emp
  | some kp =>
    ∃ₛ bCt pad4 : List (BitVec 8),
      ⌜bCt.length = 16 ∧ pad4.length = 4 ∧ bs24 = bCt ++ leBytes32 kp.preKeyId ++ pad4⌝ ∗
      BoxSliceDetached block kp.ciphertext bCt

private theorem optKyber_detach (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option KyberPayload) :
    OptKyberPayloadOwn block ptr .full opt ⊢
      ∃ₛ bs24 : List (BitVec 8),
        ⌜bs24.length = 24⌝ ∗ ptsTo ptr .full bs24 ∗ OptKyberDetached block opt bs24 := by
  cases opt with
  | none =>
    dsimp only [OptKyberPayloadOwn, OptKyberDetached]
    apply sepExists_elim; intro t16; apply pure_sepConj_elim_left; rintro ⟨_, ht16⟩
    refine Entails.trans ?_ (sepExists_intro _ (leBytes64 0#64 ++ t16))
    refine pure_sepConj_intro_left (by simp [ht16]) ?_
    have hj : (ptsToU64 ptr .full 0#64 ∗ ptsTo (ptr + 8#64) .full t16) =
        ptsTo ptr .full (leBytes64 0#64 ++ t16) := by
      dsimp only [ptsToU64]; symm; rw [ptsTo_append (addr := ptr) (by simp [ht16])]; rfl
    rw [hj]; sep_cancel; refine Entails.trans ?_ (sepExists_intro _ t16)
    exact pure_sepConj_intro_left ⟨ht16, rfl⟩ Entails.rfl
  | some kp =>
    dsimp only [OptKyberPayloadOwn, OptKyberDetached]
    apply sepExists_elim; intro pad4; apply pure_sepConj_elim_left; rintro ⟨_, hpad4⟩
    sep_rw [boxSlice_detach block ptr kp.ciphertext]
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bCt
    rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hbCt
    let bs24 := bCt ++ leBytes32 kp.preKeyId ++ pad4
    refine Entails.trans ?_ (sepExists_intro _ bs24)
    refine pure_sepConj_intro_left (by simp [bs24, hbCt, hpad4]) ?_
    have hj : (ptsTo ptr .full bCt ∗ ptsToU32 (ptr + 16#64) .full kp.preKeyId ∗
        ptsTo (ptr + 20#64) .full pad4) = ptsTo ptr .full bs24 := by
      dsimp only [ptsToU32, bs24]; symm
      rw [ptsTo_append (addr := ptr) (by simp [hbCt, hpad4])]
      rw [ptsTo_append (addr := ptr) (by simp [hbCt])]
      simp only [List.length_append, hbCt, AtomSep.length_leBytes32, sepConj_assoc]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo ptr .full bCt ∗ ptsToU32 (ptr + 16#64) .full kp.preKeyId ∗
        ptsTo (ptr + 20#64) .full pad4) ∗ BoxSliceDetached block kp.ciphertext bCt) ?_
    rw [hj]; sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ bCt)
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    exact pure_sepConj_intro_left ⟨hbCt, hpad4, rfl⟩ Entails.rfl

private theorem optKyber_reattach (block : BitVec 64 → Nat → SepProp)
    {dst : BitVec 64} {opt : Option KyberPayload} {bs24 : List (BitVec 8)}
    (hdst : dst.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo dst .full bs24 ∗ OptKyberDetached block opt bs24) ⊢
      OptKyberPayloadOwn block dst .full opt := by
  cases opt with
  | none =>
    dsimp only [OptKyberDetached, OptKyberPayloadOwn]
    rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro t16
    apply pull_pure_2r; rintro ⟨ht16, hbs24⟩
    rw [hbs24, ptsTo_append (addr := dst) (by simp [ht16])]
    refine Entails.trans ?_ (sepExists_intro _ t16)
    exact pure_sepConj_intro_left ⟨hdst, ht16⟩ (by dsimp only [ptsToU64]; sep_cancel)
  | some kp =>
    dsimp only [OptKyberDetached, OptKyberPayloadOwn]
    rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro bCt
    rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro pad4
    apply pull_pure_2r; rintro ⟨hbCt, hpad4, hbs24⟩
    rw [hbs24, ptsTo_append (addr := dst) (by simp [hbCt, hpad4]),
        ptsTo_append (addr := dst) (by simp [hbCt])]
    simp only [List.length_append, hbCt, AtomSep.length_leBytes32]
    have rCt := boxSlice_reattach block (dst := dst) (bs := kp.ciphertext) (bs16 := bCt) (by omega)
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    refine pure_sepConj_intro_left ⟨hdst, hpad4⟩ ?_
    dsimp only [ptsToU32]; sep_rw [rCt]; sep_cancel

/-- Detached heap ownership of `PreKeySignalMessageOwn` (`248` B) separated from `bs248`. -/
@[expose] def PksmDetached (block : BitVec 64 → Nat → SepProp)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (bs248 : List (BitVec 8)) : SepProp :=
  ∃ₛ bSm bOptId bSer bKyb pad7 : List (BitVec 8),
    ⌜bSm.length = 120 ∧ bOptId.length = 8 ∧ bSer.length = 16 ∧ bKyb.length = 24 ∧ pad7.length = 7 ∧
      bs248 = bSm ++ bOptId ++ bSer ++ bKyb ++ pm.baseKey.bytes.toList ++
        pm.identityKey.publicKey.bytes.toList ++
        (leBytes32 pm.registrationId ++ leBytes32 pm.signedPreKeyId ++ (pm.messageVersion :: pad7))⌝ ∗
    SmDetached block pm.message innerAddrs bSm ∗
    OptPreKeyIdDetached pm.preKeyId bOptId ∗
    BoxSliceDetached block pm.serialized bSer ∗
    OptKyberDetached block pm.kyberPayload bKyb

theorem pksmOwn_detach (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8))) :
    PreKeySignalMessageOwn block ptr .full pm innerAddrs ⊢
      ∃ₛ (pqCap : Nat) (bs248 : List (BitVec 8)),
        ⌜ptr.toNat + 248 ≤ 2 ^ 64 ∧ bs248.length = 248 ∧ pqCap < 2 ^ 63 ∧
          word64OfBytesLE bs248 0 = BitVec.ofNat 64 pqCap⌝ ∗
        ptsTo ptr .full bs248 ∗ PksmDetached block pm innerAddrs bs248 := by
  unfold PreKeySignalMessageOwn IdentityKeyAt PublicKeyAt
  apply sepExists_elim; intro pad7; apply pure_sepConj_elim_left; rintro ⟨hp248, hpad7⟩
  sep_rw [smOwn_detach block ptr pm.message innerAddrs]
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pqCap
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bSm
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hbSm, hpq63, hw0_sm⟩
  sep_rw [optPreKeyId_detach (ptr + 0x78#64) pm.preKeyId]
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bOptId
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hbOptId
  sep_rw [boxSlice_detach block (ptr + 0x80#64) pm.serialized]
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bSer
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hbSer
  sep_rw [optKyber_detach block (ptr + 0x90#64) pm.kyberPayload]
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bKyb
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hbKyb
  sep_rw [pure_to_emp ((ptr + 0xa8#64).toNat + 32 ≤ 2 ^ 64)]
  sep_rw [pure_to_emp ((ptr + 0xc8#64).toNat + 32 ≤ 2 ^ 64)]
  let bBk := pm.baseKey.bytes.toList
  let bIk := pm.identityKey.publicKey.bytes.toList
  let bEnd := leBytes32 pm.registrationId ++ leBytes32 pm.signedPreKeyId ++
    (pm.messageVersion :: pad7)
  let bs248 := bSm ++ bOptId ++ bSer ++ bKyb ++ bBk ++ bIk ++ bEnd
  have hbBk : bBk.length = 32 := by simp [bBk]
  have hbIk : bIk.length = 32 := by simp [bIk]
  have hbEnd : bEnd.length = 16 := by simp [bEnd, hpad7]
  have hbs248 : bs248.length = 248 := by
    simp [bs248, hbSm, hbOptId, hbSer, hbKyb, hbBk, hbIk, hbEnd]
  have hw0 : word64OfBytesLE bs248 0 = BitVec.ofNat 64 pqCap := by
    have hsm8 : bSm = leBytes64 (word64OfBytesLE bSm 0) ++ bSm.drop 8 := by
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bSm) (off := 0) (by omega),
        List.drop_zero, List.take_append_drop]
    have hflat : bs248 = leBytes64 (BitVec.ofNat 64 pqCap) ++
        (bSm.drop 8 ++ bOptId ++ bSer ++ bKyb ++ bBk ++ bIk ++ bEnd) := by
      simp only [bs248]; conv_lhs => rw [hsm8, hw0_sm]
      simp [List.append_assoc]
    rw [hflat]; exact word64OfBytesLE_leBytes64_append _ _
  have hjoin : (ptsTo ptr .full bSm ∗ ptsTo (ptr + 0x78#64) .full bOptId ∗
      ptsTo (ptr + 0x80#64) .full bSer ∗ ptsTo (ptr + 0x90#64) .full bKyb ∗
      ptsTo (ptr + 0xa8#64) .full bBk ∗ ptsTo (ptr + 0xc8#64) .full bIk ∗
      ptsToU32 (ptr + 0xe8#64) .full pm.registrationId ∗
      ptsToU32 (ptr + 0xec#64) .full pm.signedPreKeyId ∗
      ptsToU8 (ptr + 0xf0#64) .full pm.messageVersion ∗
      ptsTo (ptr + 0xf1#64) .full pad7) = ptsTo ptr .full bs248 := by
    dsimp only [ptsToU32, ptsToU8, bs248, bEnd]; symm
    rw [ptsTo_append (addr := ptr) (by simp [hbSm, hbOptId, hbSer, hbKyb, hbBk, hbIk, hpad7])]
    rw [ptsTo_append (addr := ptr) (by simp [hbSm, hbOptId, hbSer, hbKyb, hbBk, hbIk])]
    rw [ptsTo_append (addr := ptr) (by simp [hbSm, hbOptId, hbSer, hbKyb, hbBk])]
    rw [ptsTo_append (addr := ptr) (by simp [hbSm, hbOptId, hbSer, hbKyb])]
    rw [ptsTo_append (addr := ptr) (by simp [hbSm, hbOptId, hbSer])]
    rw [ptsTo_append (addr := ptr) (by simp [hbSm, hbOptId])]
    simp only [List.length_append, hbSm, hbOptId, hbSer, hbKyb, hbBk, hbIk,
      Nat.reduceAdd]
    rw [ptsTo_append (addr := ptr + 0xe8#64) (by simp [hpad7])]
    rw [ptsTo_append (addr := ptr + 0xe8#64) (by simp)]
    simp only [List.length_append, AtomSep.length_leBytes32,
      Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    have hf0 := ptsTo_append (addr := ptr + 0xf0#64) (dq := .full)
      (bs1 := [pm.messageVersion]) (bs2 := pad7) (by simp [hpad7])
    simp only [List.singleton_append, List.length_cons, List.length_nil, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at hf0
    rw [hf0]; simp only [sepConj_assoc]
  refine Entails.trans ?_ (sepExists_intro _ pqCap)
  refine Entails.trans ?_ (sepExists_intro _ bs248)
  refine pure_sepConj_intro_left ⟨hp248, hbs248, hpq63, hw0⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo ptr .full bSm ∗ ptsTo (ptr + 0x78#64) .full bOptId ∗
      ptsTo (ptr + 0x80#64) .full bSer ∗ ptsTo (ptr + 0x90#64) .full bKyb ∗
      ptsTo (ptr + 0xa8#64) .full bBk ∗ ptsTo (ptr + 0xc8#64) .full bIk ∗
      ptsToU32 (ptr + 0xe8#64) .full pm.registrationId ∗
      ptsToU32 (ptr + 0xec#64) .full pm.signedPreKeyId ∗
      ptsToU8 (ptr + 0xf0#64) .full pm.messageVersion ∗
      ptsTo (ptr + 0xf1#64) .full pad7) ∗
    (SmDetached block pm.message innerAddrs bSm ∗
      OptPreKeyIdDetached pm.preKeyId bOptId ∗
      BoxSliceDetached block pm.serialized bSer ∗
      OptKyberDetached block pm.kyberPayload bKyb)) ?_
  rw [hjoin]; sep_cancel; unfold PksmDetached
  refine Entails.trans ?_ (sepExists_intro _ bSm)
  refine Entails.trans ?_ (sepExists_intro _ bOptId)
  refine Entails.trans ?_ (sepExists_intro _ bSer)
  refine Entails.trans ?_ (sepExists_intro _ bKyb)
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  exact pure_sepConj_intro_left ⟨hbSm, hbOptId, hbSer, hbKyb, hpad7, rfl⟩ (by sep_cancel)

theorem pksmOwn_reattach (block : BitVec 64 → Nat → SepProp)
    {dst : BitVec 64} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {bs248 : List (BitVec 8)} (hdst : dst.toNat + 248 ≤ 2 ^ 64) :
    (ptsTo dst .full bs248 ∗ PksmDetached block pm innerAddrs bs248) ⊢
      PreKeySignalMessageOwn block dst .full pm innerAddrs := by
  unfold PksmDetached PreKeySignalMessageOwn IdentityKeyAt PublicKeyAt
  simp only [AtomSep.sepExists_sepConj_right]
  apply sepExists_elim; intro bSm; apply sepExists_elim; intro bOptId
  apply sepExists_elim; intro bSer; apply sepExists_elim; intro bKyb
  apply sepExists_elim; intro pad7
  apply pull_pure_2r; rintro ⟨hbSm, hbOptId, hbSer, hbKyb, hpad7, hbs248⟩
  have hbBk : pm.baseKey.bytes.toList.length = 32 := by simp
  have hbIk : pm.identityKey.publicKey.bytes.toList.length = 32 := by simp
  have hsplit : ptsTo dst .full bs248 =
      (ptsTo dst .full bSm ∗ ptsTo (dst + 0x78#64) .full bOptId ∗
        ptsTo (dst + 0x80#64) .full bSer ∗ ptsTo (dst + 0x90#64) .full bKyb ∗
        ptsTo (dst + 0xa8#64) .full pm.baseKey.bytes.toList ∗
        ptsTo (dst + 0xc8#64) .full pm.identityKey.publicKey.bytes.toList ∗
        ptsToU32 (dst + 0xe8#64) .full pm.registrationId ∗
        ptsToU32 (dst + 0xec#64) .full pm.signedPreKeyId ∗
        ptsToU8 (dst + 0xf0#64) .full pm.messageVersion ∗
        ptsTo (dst + 0xf1#64) .full pad7) := by
    rw [hbs248]; dsimp only [ptsToU32, ptsToU8]
    rw [ptsTo_append (addr := dst) (by simp [hbSm, hbOptId, hbSer, hbKyb, hbBk, hbIk, hpad7])]
    rw [ptsTo_append (addr := dst) (by simp [hbSm, hbOptId, hbSer, hbKyb, hbBk, hbIk])]
    rw [ptsTo_append (addr := dst) (by simp [hbSm, hbOptId, hbSer, hbKyb, hbBk])]
    rw [ptsTo_append (addr := dst) (by simp [hbSm, hbOptId, hbSer, hbKyb])]
    rw [ptsTo_append (addr := dst) (by simp [hbSm, hbOptId, hbSer])]
    rw [ptsTo_append (addr := dst) (by simp [hbSm, hbOptId])]
    simp only [List.length_append, hbSm, hbOptId, hbSer, hbKyb, hbBk, hbIk,
      Nat.reduceAdd]
    rw [ptsTo_append (addr := dst + 0xe8#64) (by simp [hpad7])]
    rw [ptsTo_append (addr := dst + 0xe8#64) (by simp)]
    simp only [List.length_append, AtomSep.length_leBytes32,
      Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    have hf0 := ptsTo_append (addr := dst + 0xf0#64) (dq := .full)
      (bs1 := [pm.messageVersion]) (bs2 := pad7) (by simp [hpad7])
    simp only [List.singleton_append, List.length_cons, List.length_nil, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at hf0
    rw [hf0]; simp only [sepConj_assoc]
  rw [hsplit]
  have hbnd (k n : Nat) (hkn : k + n ≤ 248 ∧ 0 < n) : (dst + BitVec.ofNat 64 k).toNat + n ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : dst.toNat + k < 2 ^ 64)]; omega
  have rSm := smOwn_reattach block (dst := dst) (sm := pm.message) (addrs := innerAddrs)
    (bs120 := bSm) (by omega)
  have rId := optPreKeyId_reattach (dst := dst + 0x78#64) (opt := pm.preKeyId) (bs8 := bOptId)
    (hbnd 0x78 8 (by omega))
  have rSer := boxSlice_reattach block (dst := dst + 0x80#64) (bs := pm.serialized) (bs16 := bSer)
    (hbnd 0x80 16 (by omega))
  have rKyb := optKyber_reattach block (dst := dst + 0x90#64) (opt := pm.kyberPayload)
    (bs24 := bKyb) (hbnd 0x90 24 (by omega))
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hdst, hpad7⟩ ?_
  sep_rw [rSm]; sep_rw [rId]; sep_rw [rSer]; sep_rw [rKyb]
  have rBk : ptsTo (dst + 0xa8#64) .full pm.baseKey.bytes.toList ⊢
      ⌜(dst + 0xa8#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (dst + 0xa8#64) .full pm.baseKey.bytes.toList :=
    pure_sepConj_intro_left (hbnd 0xa8 32 (by omega)) Entails.rfl
  have rIk : ptsTo (dst + 0xc8#64) .full pm.identityKey.publicKey.bytes.toList ⊢
      ⌜(dst + 0xc8#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsTo (dst + 0xc8#64) .full pm.identityKey.publicKey.bytes.toList :=
    pure_sepConj_intro_left (hbnd 0xc8 32 (by omega)) Entails.rfl
  sep_rw [rBk]; sep_rw [rIk]; sep_cancel

/-- Detached heap ownership of `CiphertextMessageOwn` (`248` B) separated from `bs248`. -/
@[expose] def CmDetached (block : BitVec 64 → Nat → SepProp)
    (cm : CiphertextMessageVal) (bs248 : List (BitVec 8)) : SepProp :=
  match cm with
  | .signal sm addrs =>
    ∃ₛ bSm tail120 : List (BitVec 8),
      ⌜bSm.length = 120 ∧ tail120.length = 120 ∧
        bs248 = leBytes64 speTagBaseWord ++ bSm ++ tail120⌝ ∗
      SmDetached block sm addrs bSm
  | .preKey pm innerAddrs =>
    PksmDetached block pm innerAddrs bs248

theorem cmOwn_detach (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cm : CiphertextMessageVal) :
    CiphertextMessageOwn block ptr .full cm ⊢
      ∃ₛ bs248 : List (BitVec 8),
        ⌜ptr.toNat + 248 ≤ 2 ^ 64 ∧ bs248.length = 248 ∧
          (match cm with
           | .signal _ _ => word64OfBytesLE bs248 0 = speTagBaseWord
           | .preKey _ _ => ∃ cap : Nat, cap < 2 ^ 63 ∧
               word64OfBytesLE bs248 0 = BitVec.ofNat 64 cap)⌝ ∗
        ptsTo ptr .full bs248 ∗ CmDetached block cm bs248 := by
  cases cm with
  | signal sm addrs =>
    dsimp only [CiphertextMessageOwn, CmDetached]
    apply sepExists_elim; intro tail120; apply pure_sepConj_elim_left; rintro ⟨hp248, htail⟩
    sep_rw [smOwn_detach block (ptr + 8#64) sm addrs]
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro _pqCap
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bSm
    rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hbSm, _, _⟩
    let bs248 := leBytes64 speTagBaseWord ++ bSm ++ tail120
    have hw0 : word64OfBytesLE bs248 0 = speTagBaseWord := by
      have hflat : bs248 = leBytes64 speTagBaseWord ++ (bSm ++ tail120) := by
        simp [bs248, List.append_assoc]
      rw [hflat]; exact word64OfBytesLE_leBytes64_append _ _
    have hjoin : (ptsToU64 ptr .full speTagBaseWord ∗ ptsTo (ptr + 8#64) .full bSm ∗
        ptsTo (ptr + 0x80#64) .full tail120) = ptsTo ptr .full bs248 := by
      dsimp only [ptsToU64, bs248]; symm
      rw [ptsTo_append (addr := ptr) (by simp [hbSm, htail])]
      rw [ptsTo_append (addr := ptr) (by simp [hbSm])]
      simp only [List.length_append, AtomSep.length_leBytes64, hbSm, sepConj_assoc]
    refine Entails.trans ?_ (sepExists_intro _ bs248)
    refine pure_sepConj_intro_left ⟨hp248, by simp [bs248, hbSm, htail], hw0⟩ ?_
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 ptr .full speTagBaseWord ∗ ptsTo (ptr + 8#64) .full bSm ∗
        ptsTo (ptr + 0x80#64) .full tail120) ∗ SmDetached block sm addrs bSm) ?_
    rw [hjoin]; sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ bSm)
    refine Entails.trans ?_ (sepExists_intro _ tail120)
    exact pure_sepConj_intro_left ⟨hbSm, htail, rfl⟩ Entails.rfl
  | preKey pm innerAddrs =>
    dsimp only [CiphertextMessageOwn, CmDetached]
    refine Entails.trans (pksmOwn_detach block ptr pm innerAddrs) ?_
    apply sepExists_elim; intro pqCap; apply sepExists_elim; intro bs248
    apply pure_sepConj_elim_left; rintro ⟨hp248, hbs248, hpq63, hw0⟩
    refine Entails.trans ?_ (sepExists_intro _ bs248)
    exact pure_sepConj_intro_left ⟨hp248, hbs248, ⟨pqCap, hpq63, hw0⟩⟩ Entails.rfl

theorem cmOwn_reattach (block : BitVec 64 → Nat → SepProp)
    {dst : BitVec 64} {cm : CiphertextMessageVal} {bs248 : List (BitVec 8)}
    (hdst : dst.toNat + 248 ≤ 2 ^ 64) :
    (ptsTo dst .full bs248 ∗ CmDetached block cm bs248) ⊢
      CiphertextMessageOwn block dst .full cm := by
  cases cm with
  | signal sm addrs =>
    dsimp only [CmDetached, CiphertextMessageOwn]
    rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro bSm
    rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro tail120
    apply pull_pure_2r; rintro ⟨hbSm, htail, hbs248⟩
    rw [hbs248, ptsTo_append (addr := dst) (by simp [hbSm, htail]),
        ptsTo_append (addr := dst) (by simp [hbSm])]
    simp only [List.length_append, AtomSep.length_leBytes64, hbSm]
    have hd8 : (dst + 8#64).toNat + 120 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have rSm := smOwn_reattach block (dst := dst + 8#64) (sm := sm) (addrs := addrs)
      (bs120 := bSm) hd8
    refine Entails.trans ?_ (sepExists_intro _ tail120)
    refine pure_sepConj_intro_left ⟨hdst, htail⟩ ?_
    dsimp only [ptsToU64]; sep_rw [rSm]; sep_cancel
  | preKey pm innerAddrs =>
    exact pksmOwn_reattach block hdst

end LibsignalBinary.Proofs.Cli.MainRunReloc3
