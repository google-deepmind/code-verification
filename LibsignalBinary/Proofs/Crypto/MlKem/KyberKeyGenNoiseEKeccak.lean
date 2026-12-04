/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseEBase -- proof-setup: allow-public-import
import ProofLib
import VerifiedLibraries.MuslRust
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep

/-!
# `eHat` `SHAKE-256(sigma ‖ [4..7])` (`KyberKeyGenNoiseEKeccak`)

Proves `kg_noiseE_keccak_ok : KgNoiseEKeccakSpec` (`+0x5114 .. +0x527c` of `kyberKeyGenNeonAtom`,
`90` straight-line instructions): zeroes `[sp + 0x0950 .. sp + 0x1150)` via `memset`, materializes
the 4 × 33-byte inputs `sigma ‖ [4..7]` at `[sp + 0x61d0 .. sp + 0x6254)`, invokes `keccak2<136, 0x1f>`
twice for `SHAKE-256` (`128` B each) into `kgNoiseE4Bufs sp sigma`, and restores the temporary stack
ranges to `ptsToUninit`. Slices the `0x168`-byte region out of `kyberKeyGenNeonAtom.bytes`, carves
the 4 relocation-free runs around the 3 `bl` sites (`0x5124` `memset`, `0x523c` and `0x5278`
`keccak2_136_1f`), and dispatches calls via `step_call26_fast`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseEKeccak

open Arm64 (leBytes64 leBytes128 word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac SepProp MachineRegs StackBelow CalleeSavedPreserved AbiCallOk Entails Reaches
  regsOwn ptsTo ptsTo_append ptsToUninit ptsToUninit_add ptsTo_uninit_of_full
  sepConj_mono_left sepConj_mono_right sepConj_elim_right bupd_frame_r
)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded relocSiteAt)
open VerifiedLibraries.MuslRust (
  memsetUninitSpec memsetUninitSpec_frameX30 memset_uninit_sym_ok
)
open CryptoGames.SHA3 (shake256List)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  SubLink bind_regs step_call26_fast reaches_enter_named_subAtom reaches_exit_named_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes keccakSlicePairBytes_length
  keccak2_136_1fSpec keccak2_136_1fSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  ctx_kyberKeyGenNeon ctx_memset ctx_keccak kgCbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseEBase (
  kgNoiseEPostKeccakOff kgNoiseE4Bufs KgNoiseEKeccakSpec
)

/-! ## 1. Tight Region Slice & Relocation-Free Sub-Atoms (`+0x5114 .. +0x527c`) -/

private theorem kyberKeyGenNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 29396 := by
  decide +kernel

private def noiseERegionBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x5114 0x168

private theorem noiseERegionBytes_eq :
    noiseERegionBytes = (kyberKeyGenNeonAtom.bytes.drop 0x5114).take 0x168 := by
  decide +kernel

private theorem kg_drop_take_of_region (rel len : Nat) (h : rel + len ≤ 0x168 := by decide) :
    (kyberKeyGenNeonAtom.bytes.drop (0x5114 + rel)).take len =
      (noiseERegionBytes.drop rel).take len := by
  rw [noiseERegionBytes_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega)]

private theorem kg_getD_of_region (k : Nat) (hk : k < 0x168) :
    kyberKeyGenNeonAtom.bytes.getD (0x5114 + k) 0#8 = noiseERegionBytes.getD k 0#8 := by
  rw [noiseERegionBytes_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getElem?_drop]

private theorem kg_word32_of_region (rel : Nat) (h : rel + 4 ≤ 0x168 := by decide) :
    word32OfBytesLE kyberKeyGenNeonAtom.bytes (0x5114 + rel) =
      word32OfBytesLE noiseERegionBytes rel := by
  unfold word32OfBytesLE
  simp only [Nat.add_assoc,
    kg_getD_of_region rel (by omega),
    kg_getD_of_region (rel + 1) (by omega),
    kg_getD_of_region (rel + 2) (by omega),
    kg_getD_of_region (rel + 3) (by omega)]

private theorem kg_call_bl_of_region {off : Nat} (hoff : 0x5114 ≤ off := by decide)
    (hr : (off - 0x5114) + 4 ≤ 0x168 := by decide)
    (hw : word32OfBytesLE noiseERegionBytes (off - 0x5114) &&& 0xfc000000#32 = 0x94000000#32 :=
      by decide +kernel) :
    word32OfBytesLE kyberKeyGenNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  have h : off = 0x5114 + (off - 0x5114) := by omega
  rw [h, kg_word32_of_region (off - 0x5114) hr]
  exact hw

private def noiseEBlk1Bytes : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x5114 0x10
private def noiseEBlk1SubAtom : CodeAtom := subAtom 7301 noiseEBlk1Bytes

private def noiseEBlk2aBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x5128 0x84
private def noiseEBlk2aSubAtom : CodeAtom := subAtom 7302 noiseEBlk2aBytes

private def noiseEBlk2bBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x51ac 0x90
private def noiseEBlk2bSubAtom : CodeAtom := subAtom 7303 noiseEBlk2bBytes

private def noiseEBlk3Bytes : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x5240 0x38
private def noiseEBlk3SubAtom : CodeAtom := subAtom 7304 noiseEBlk3Bytes

private theorem noiseEBlk1_eq :
    noiseEBlk1Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x5114).take 0x10 := by
  rw [show (0x5114 : Nat) = 0x5114 + 0 from rfl, kg_drop_take_of_region 0 0x10 (by decide)]
  decide +kernel

private theorem noiseEBlk2a_eq :
    noiseEBlk2aBytes = (kyberKeyGenNeonAtom.bytes.drop 0x5128).take 0x84 := by
  rw [show (0x5128 : Nat) = 0x5114 + 0x14 from rfl, kg_drop_take_of_region 0x14 0x84 (by decide)]
  decide +kernel

private theorem noiseEBlk2b_eq :
    noiseEBlk2bBytes = (kyberKeyGenNeonAtom.bytes.drop 0x51ac).take 0x90 := by
  rw [show (0x51ac : Nat) = 0x5114 + 0x98 from rfl, kg_drop_take_of_region 0x98 0x90 (by decide)]
  decide +kernel

private theorem noiseEBlk3_eq :
    noiseEBlk3Bytes = (kyberKeyGenNeonAtom.bytes.drop 0x5240).take 0x38 := by
  rw [show (0x5240 : Nat) = 0x5114 + 0x12c from rfl, kg_drop_take_of_region 0x12c 0x38 (by decide)]
  decide +kernel

/-! ## 2. Stack Split/Merge, Demote, & Sub-Atom/Call Combinators -/

private theorem sp_off_len_bound {sp : BitVec 64} (hbnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (off len : Nat) (h : off + len ≤ 0x6400 ∧ 0 < len := by decide) :
    (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : sp.toNat + off < 2 ^ 64)]
  omega

private theorem uninit_split_at (ptr : BitVec 64) (off m n : Nat)
    (hbnd : m + n ≤ 2 ^ 64 := by decide) :
    ptsToUninit (ptr + BitVec.ofNat 64 off) (m + n) =
      (ptsToUninit (ptr + BitVec.ofNat 64 off) m ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (off + m)) n) := by
  rw [ptsToUninit_add hbnd, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_merge_at {ptr : BitVec 64} {off : Nat} {dq : Dfrac}
    {bs1 bs2 : List (BitVec 8)} (hbnd : bs1.length + bs2.length ≤ 2 ^ 64) :
    (ptsTo (ptr + BitVec.ofNat 64 off) dq bs1 ∗
     ptsTo (ptr + BitVec.ofNat 64 (off + bs1.length)) dq bs2) =
    ptsTo (ptr + BitVec.ofNat 64 off) dq (bs1 ++ bs2) := by
  have h := (ptsTo_append (addr := ptr + BitVec.ofNat 64 off) (dq := dq)
    (bs1 := bs1) (bs2 := bs2) hbnd).symm
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h

private theorem ptsTo_split32_16_16 (sp : BitVec 64) (off : Nat) {bs : List (BitVec 8)}
    (hbs : bs.length = 32) :
    ptsTo (sp + BitVec.ofNat 64 off) .full bs =
      (ptsTo (sp + BitVec.ofNat 64 off) .full (bs.take 16) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (bs.drop 16)) := by
  have h16 : (bs.take 16).length = 16 := by simp [hbs]
  have h := ptsTo_merge_at (ptr := sp) (off := off) (dq := .full)
    (bs1 := bs.take 16) (bs2 := bs.drop 16) (by simp [hbs])
  rw [h16, List.take_append_drop] at h
  exact h.symm

private theorem readSlice_self_16 {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 16) 0) = bs := by
  have hr : Carbon.Pure.readSlice bs 0 16 = bs := by
    unfold Carbon.Pure.readSlice
    rw [List.drop_zero, List.take_of_length_le (by omega)]
  rw [hr, Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]

private theorem merge_sigma_nonce (sp : BitVec 64) (off : Nat) {sigma : List (BitVec 8)}
    (hsig : sigma.length = 32) (b : BitVec 8) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full
       (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice (sigma.take 16) 0 16) 0)) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full
       (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice (sigma.drop 16) 0 16) 0)) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 32)) .full [b]) =
    ptsTo (sp + BitVec.ofNat 64 off) .full (sigma ++ [b]) := by
  have hl0 : (sigma.take 16).length = 16 := by simp [hsig]
  have hl1 : (sigma.drop 16).length = 16 := by simp [hsig]
  rw [readSlice_self_16 hl0, readSlice_self_16 hl1]
  have hm1 := ptsTo_merge_at (ptr := sp) (off := off) (dq := .full)
    (bs1 := sigma.take 16) (bs2 := sigma.drop 16) (by omega)
  rw [hl0, List.take_append_drop] at hm1
  have hm2 := ptsTo_merge_at (ptr := sp) (off := off) (dq := .full)
    (bs1 := sigma) (bs2 := [b]) (by simp [hsig])
  rw [hsig] at hm2
  rw [← Carbon.sepConj_assoc, hm1, hm2]

private theorem keccak_desc_merge (sp : BitVec 64) (off : Nat)
    (p0 : BitVec 64) (len0 : Nat) (p1 : BitVec 64) (len1 : Nat) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes64 p0) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 8)) .full (leBytes64 (BitVec.ofNat 64 len0)) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes64 p1) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 24)) .full (leBytes64 (BitVec.ofNat 64 len1))) =
    ptsTo (sp + BitVec.ofNat 64 off) .full (keccakSlicePairBytes p0 len0 p1 len1) := by
  dsimp only [keccakSlicePairBytes]
  have h1 := ptsTo_merge_at (ptr := sp) (off := off + 16) (dq := .full)
    (bs1 := leBytes64 p1) (bs2 := leBytes64 (BitVec.ofNat 64 len1)) (by simp)
  simp only [Carbon.Pure.leBytes64_length, show off + 16 + 8 = off + 24 by omega] at h1
  have h2 := ptsTo_merge_at (ptr := sp) (off := off + 8) (dq := .full)
    (bs1 := leBytes64 (BitVec.ofNat 64 len0))
    (bs2 := leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 len1)) (by simp)
  simp only [Carbon.Pure.leBytes64_length, show off + 8 + 8 = off + 16 by omega] at h2
  have h3 := ptsTo_merge_at (ptr := sp) (off := off) (dq := .full)
    (bs1 := leBytes64 p0)
    (bs2 := leBytes64 (BitVec.ofNat 64 len0) ++
      (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 len1))) (by simp)
  simp only [Carbon.Pure.leBytes64_length] at h3
  rw [h1, h2, h3]
  simp only [List.append_assoc]

private theorem uninit_32_u64s (sp : BitVec 64) (off : Nat) :
    ptsToUninit (sp + BitVec.ofNat 64 off) 32 =
      (ptsToUninit (sp + BitVec.ofNat 64 off) 8 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + 8)) 8 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + 16)) 8 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + 24)) 8) := by
  rw [uninit_split_at sp off 8 24, uninit_split_at sp (off + 8) 8 16,
      uninit_split_at sp (off + 8 + 8) 8 8]

private theorem uninit_128_u128s (sp : BitVec 64) (off : Nat) :
    ptsToUninit (sp + BitVec.ofNat 64 off) 128 =
      (ptsToUninit (sp + BitVec.ofNat 64 off) 16 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + 16)) 16 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + 32)) 16 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + 48)) 16 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + 64)) 16 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + 80)) 16 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + 96)) 16 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + 112)) 16) := by
  rw [uninit_split_at sp off 16 112,
      uninit_split_at sp (off + 16) 16 96,
      uninit_split_at sp (off + 16 + 16) 16 80,
      uninit_split_at sp (off + 16 + 16 + 16) 16 64,
      uninit_split_at sp (off + 16 + 16 + 16 + 16) 16 48,
      uninit_split_at sp (off + 16 + 16 + 16 + 16 + 16) 16 32,
      uninit_split_at sp (off + 16 + 16 + 16 + 16 + 16 + 16) 16 16]

private theorem uninit_33_slots (sp : BitVec 64) (off : Nat) :
    ptsToUninit (sp + BitVec.ofNat 64 off) 33 =
      (ptsToUninit (sp + BitVec.ofNat 64 off) 16 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + 16)) 16 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + 32)) 1) := by
  rw [uninit_split_at sp off 16 17, uninit_split_at sp (off + 16) 16 1]

private theorem slots16_8_to_uninit (sp : BitVec 64) (off : Nat) (v : BitVec 128) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 v) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes128 v) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 32)) .full (leBytes128 v) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 48)) .full (leBytes128 v) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 64)) .full (leBytes128 v) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 80)) .full (leBytes128 v) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 96)) .full (leBytes128 v) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 112)) .full (leBytes128 v)) ⊢
    |==> ptsToUninit (sp + BitVec.ofNat 64 off) 128 := by
  have hl : (leBytes128 v).length = 16 := Carbon.Pure.leBytes128_length v
  have h1 := ptsTo_merge_at (ptr := sp) (off := off + 96) (dq := .full)
    (bs1 := leBytes128 v) (bs2 := leBytes128 v) (by omega)
  have h2 := ptsTo_merge_at (ptr := sp) (off := off + 80) (dq := .full)
    (bs1 := leBytes128 v) (bs2 := leBytes128 v ++ leBytes128 v) (by simp [hl])
  have h3 := ptsTo_merge_at (ptr := sp) (off := off + 64) (dq := .full)
    (bs1 := leBytes128 v) (bs2 := leBytes128 v ++ (leBytes128 v ++ leBytes128 v)) (by simp [hl])
  have h4 := ptsTo_merge_at (ptr := sp) (off := off + 48) (dq := .full)
    (bs1 := leBytes128 v)
    (bs2 := leBytes128 v ++ (leBytes128 v ++ (leBytes128 v ++ leBytes128 v))) (by simp [hl])
  have h5 := ptsTo_merge_at (ptr := sp) (off := off + 32) (dq := .full)
    (bs1 := leBytes128 v)
    (bs2 := leBytes128 v ++ (leBytes128 v ++ (leBytes128 v ++ (leBytes128 v ++ leBytes128 v))))
    (by simp [hl])
  have h6 := ptsTo_merge_at (ptr := sp) (off := off + 16) (dq := .full)
    (bs1 := leBytes128 v)
    (bs2 := leBytes128 v ++ (leBytes128 v ++ (leBytes128 v ++
      (leBytes128 v ++ (leBytes128 v ++ leBytes128 v))))) (by simp [hl])
  have h7 := ptsTo_merge_at (ptr := sp) (off := off) (dq := .full)
    (bs1 := leBytes128 v)
    (bs2 := leBytes128 v ++ (leBytes128 v ++ (leBytes128 v ++
      (leBytes128 v ++ (leBytes128 v ++ (leBytes128 v ++ leBytes128 v)))))) (by simp [hl])
  simp only [hl, Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, h4, h5, h6, h7]
  have hu := ptsTo_uninit_of_full (sp + BitVec.ofNat 64 off)
    (leBytes128 v ++ (leBytes128 v ++ (leBytes128 v ++
      (leBytes128 v ++ (leBytes128 v ++ (leBytes128 v ++ (leBytes128 v ++ leBytes128 v)))))))
  simpa only [List.length_append, hl] using hu

private theorem reaches_bupd_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A A' P Q : SepProp} {post : BitVec 64 → SepProp}
    (hb : A ⊢ |==> A')
    (hcont : Reaches onExit pc (A' ∗ Q) post)
    (hperm : P ⊢ A ∗ Q := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm
    (Reaches.bupd_left (Entails.trans (sepConj_mono_left Q hb) (bupd_frame_r A' Q)) hcont)

private theorem reaches_forget_at {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hlen : bs.length = n)
    (hcont : Reaches onExit pc (ptsToUninit addr n ∗ Q) post)
    (hperm : P ⊢ ptsTo addr .full bs ∗ Q := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post := by
  have hu := ptsTo_uninit_of_full addr bs
  rw [hlen] at hu
  exact reaches_bupd_at hu hcont hperm

private theorem reaches_with_kg_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) post) :
    Reaches onExit pc (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ P) post := by
  refine Reaches.dupl_pers ?_
  rw [show (KyberKeyGenLoadedCtx pl ∗ KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ P) =
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) by sep_perm]
  exact Reaches.mono_pre (sepConj_mono_left _ (ctx_kyberKeyGenNeon pl)) h

private theorem reaches_drop_kg_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {rb : MachineRegs} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ P) post)
    (hperm : Q ⊢ CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ P) :=
      by sep_frame) :
    Reaches onExit pc Q post :=
  Reaches.mono_pre (hperm.trans (sepConj_elim_right _ _)) h

private theorem reaches_enter_kg_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {idx start len : Nat} {bs : List (BitVec 8)} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (sub : CodeAtom) (hsub : sub = subAtom idx bs)
    (hbs : bs = (kyberKeyGenNeonAtom.bytes.drop start).take len)
    (hbody : ∀ pl' : LinkPlacement, SubLink kyberKeyGenNeonAtom pl start pl' →
      Reaches onExit (pl'.atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub pl' ∗ regsOwn rb ∗
         CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ P) post)
    (hlen4 : len % 4 = 0 := by decide +kernel)
    (hstart4 : start % 4 = 0 := by decide +kernel)
    (hbnd : start + len ≤ 29396 := by decide +kernel)
    (hrel : kyberKeyGenNeonAtom.relocs.all
      (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide +kernel) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ P) post :=
  reaches_enter_named_subAtom sub hsub kyberKeyGenNeonAtom_len hbs hbody
    hlen4 hstart4 (by decide +kernel) hbnd hrel

private theorem pull_code_ctx_1 (A C K T : SepProp) :
    (A ∗ (C ∗ K ∗ T)) ⊢ C ∗ (K ∗ (A ∗ T)) := by sep_perm

private theorem pull_code_ctx_5 (A1 A2 A3 A4 A5 C K T : SepProp) :
    (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ (C ∗ K ∗ T)) ⊢ C ∗ (K ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ T)) := by
  sep_perm

private theorem reaches_exit_kg_subAtom {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    {idx start stopOff endOff : Nat} {bs : List (BitVec 8)}
    {Q P' : SepProp} {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (sub : CodeAtom) (hsub : sub = subAtom idx bs)
    (hlink : SubLink kyberKeyGenNeonAtom pl start pl')
    (hend : start + stopOff = endOff := by decide)
    (hcont : Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 endOff)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ P') post)
    (hperm : Q ⊢ CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ P') :
    Reaches onExit (pl'.atomAddr sub.id + BitVec.ofNat 64 stopOff)
      (CodeAtomLoaded sub pl' ∗ regsOwn rb' ∗ Q) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) ?_
  exact reaches_exit_named_subAtom sub hsub hlink hend hcont rfl

private theorem step_kg_memset_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl) {dst : BitVec 64} {len : Nat}
    {off : Nat}
    {sp : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt kyberKeyGenNeonAtom.id off = none)
    (hsp_rb : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hx0 : rb.x0 = dst) (hx1 : rb.x1.truncate 8 = 0#8) (hx2 : rb.x2.toNat = len)
    (hdst_bnd : dst.toNat + len ≤ 2 ^ 64)
    (hrel : relocSiteAt kyberKeyGenNeonAtom.relocs off =
      some { offset := off, kind := .call26, target := .sym "memset" false, addend := 0 } :=
      by decide +kernel)
    (hw : word32OfBytesLE kyberKeyGenNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 :=
      by exact kg_call_bl_of_region)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (off + 4))
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗ ptsTo dst .full (List.replicate len 0#8) ∗ Frame) post)
    (hperm : P ⊢ StackBelow sp cap ∗ ptsToUninit dst len ∗ Frame := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) post := by
  have hok : AbiCallOk onExit (pl.symAddr "memset") (KyberKeyGenLoadedCtx pl) memsetUninitSpec :=
    AbiCallOk.mono_ctx (ctx_memset pl) (memset_uninit_sym_ok hpl.sym_memset)
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
      (StackBelow rb.sp cap ∗ memsetUninitSpec.pre rb ∗
       (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ Frame))) ?_ ?_
  · refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hperm))).trans ?_
    dsimp only [memsetUninitSpec]
    rw [hsp_rb, hx0, hx2]
    sep_frame
  · refine step_call26_fast memsetUninitSpec_frameX30 (ctx_kyberKeyGenNeon pl)
      hrel hven rfl hok rfl rfl rfl hw (by decide)
      (hsp_rb ▸ hsp16) (Nat.zero_le _) Entails.rfl fun rb' hcs => ?_
    dsimp only [memsetUninitSpec]
    rw [hsp_rb, hx0, hx1, hx2]
    refine Reaches.mono_pre
      (P' := ⌜rb'.x0 = dst⌝ ∗
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗ ptsTo dst .full (List.replicate len 0#8) ∗ Frame))
      (by sep_frame) ?_
    exact Reaches.pure_left fun _ => hcont rb' hcs

private theorem step_kg_keccak2_1f {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) {descPtr p0 p1 out1 out2 : BitVec 64}
    (msg0 msg1 : List (BitVec 8))
    {off : Nat}
    {sp : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt kyberKeyGenNeonAtom.id off = none)
    (hsp_rb : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hcap : 1136 ≤ cap)
    (hlen0 : msg0.length = 33) (hlen1 : msg1.length = 33)
    (hp0_bnd : p0.toNat + 33 ≤ 2 ^ 64) (hp1_bnd : p1.toNat + 33 ≤ 2 ^ 64)
    (hx0 : rb.x0 = descPtr) (hx1 : rb.x1 = out1) (hx2 : rb.x2 = 128#64)
    (hx3 : rb.x3 = out2) (hx4 : rb.x4 = 128#64)
    (hrel : relocSiteAt kyberKeyGenNeonAtom.relocs off =
      some { offset := off, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 } :=
      by decide +kernel)
    (hw : word32OfBytesLE kyberKeyGenNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 :=
      by exact kg_call_bl_of_region)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (off + 4))
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb' ∗ KyberKeyGenLoadedCtx pl ∗
         StackBelow sp cap ∗
         ptsTo descPtr .full (keccakSlicePairBytes p0 33 p1 33) ∗
         ptsTo p0 .full msg0 ∗ ptsTo p1 .full msg1 ∗
         ptsTo out1 .full (shake256List 128 msg0) ∗
         ptsTo out2 .full (shake256List 128 msg1) ∗ Frame) post)
    (hperm : P ⊢ StackBelow sp cap ∗
        ptsTo descPtr .full (keccakSlicePairBytes p0 33 p1 33) ∗
        ptsTo p0 .full msg0 ∗ ptsTo p1 .full msg1 ∗
        ptsToUninit out1 128 ∗ ptsToUninit out2 128 ∗ Frame := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗ KyberKeyGenLoadedCtx pl ∗ P) post := by
  have hok : AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id)
      (KyberKeyGenLoadedCtx pl) (keccak2_136_1fSpec 128 .full .full .full p0 p1 msg0 msg1) :=
    AbiCallOk.mono_ctx (ctx_keccak pl)
      (hk.keccak2_136_1f_ok onExit 128 .full .full .full p0 p1 msg0 msg1)
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
      (StackBelow rb.sp cap ∗
       (keccak2_136_1fSpec 128 .full .full .full p0 p1 msg0 msg1).pre rb ∗
       (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ Frame))) ?_ ?_
  · refine (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hperm))).trans ?_
    dsimp only [keccak2_136_1fSpec]
    rw [hsp_rb, hx0, hx1, hx2, hx3, hx4, hlen0, hlen1]
    have hpure : (128 = 32 ∨ 128 = 128) ∧ (128#64 : BitVec 64) = BitVec.ofNat 64 128 ∧
        (128#64 : BitVec 64) = BitVec.ofNat 64 128 ∧ 33 = 33 ∧ 33 < 2 ^ 32 ∧
        p0.toNat + 33 ≤ 2 ^ 64 ∧ p1.toNat + 33 ≤ 2 ^ 64 :=
      ⟨Or.inr rfl, rfl, rfl, rfl, by decide, hp0_bnd, hp1_bnd⟩
    sep_frame
  · refine step_call26_fast (keccak2_136_1fSpec_frameX30 128 .full .full .full p0 p1 msg0 msg1)
      (ctx_kyberKeyGenNeon pl) hrel hven (by simp [LinkPlacement.targetBase]) hok
      rfl rfl rfl hw (by decide) (hsp_rb ▸ hsp16) hcap Entails.rfl
      fun rb' hcs => ?_
    dsimp only [keccak2_136_1fSpec]
    rw [hsp_rb, hx0, hx1, hx3, hlen0, hlen1]
    exact Reaches.mono_pre (by sep_frame) (hcont rb' hcs)

/-! ## 3. Straight-Line Sub-Atom Block Proofs (`noiseEBlk1 .. noiseEBlk3`) -/

private theorem step_blk1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x29 = rb.x29 → rb1.x19 = rb.x19 → rb1.x24 = rb.x24 →
      rb1.x0 = sp + 0x0950#64 → rb1.x1.truncate 8 = 0#8 → rb1.x2.toNat = 0x0800 →
      rb1.x23 = sp + 0x0950#64 →
      Reaches onExit (pl.atomAddr noiseEBlk1SubAtom.id + 0x10#64)
        (CodeAtomLoaded noiseEBlk1SubAtom pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr noiseEBlk1SubAtom.id + 0#64)
      (CodeAtomLoaded noiseEBlk1SubAtom pl ∗ regsOwn rb ∗ R) post := by
  subst hsp
  mlkem_chunk_steps (maxChunks := 2) to 0x10
  apply bind_regs; intro rb1 hrb1
  exact hcont rb1
    (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
    (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)

private theorem step_blk2a {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {sp : BitVec 64} {sigma : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsig : sigma.length = 32)
    (hsp : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hx24 : rb.x24 = sp + 0x61d0#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x29 = rb.x29 → rb1.x19 = rb.x19 → rb1.x23 = rb.x23 →
      rb1.x0 = sp + 0x5bd0#64 → rb1.x1 = sp + 0x5a30#64 → rb1.x2 = 128#64 →
      rb1.x3 = sp + 0x5ab0#64 → rb1.x4 = 128#64 →
      rb1.x8 = sp + 0x61d0#64 → rb1.x9 = sp + 0x61f1#64 →
      rb1.x20 = 33#64 → rb1.x21 = sp + 0x6212#64 → rb1.x22 = sp + 0x6233#64 →
      Reaches onExit (pl.atomAddr noiseEBlk2aSubAtom.id + 0x84#64)
        (CodeAtomLoaded noiseEBlk2aSubAtom pl ∗ regsOwn rb1 ∗
         ptsTo (sp + 0x5210#64) .full sigma ∗
         ptsTo (sp + 0x61d0#64) .full (sigma ++ [4#8]) ∗
         ptsTo (sp + 0x61f1#64) .full (sigma ++ [5#8]) ∗
         ptsTo (sp + 0x6212#64) .full (sigma ++ [6#8]) ∗
         ptsTo (sp + 0x6233#64) .full (sigma ++ [7#8]) ∗ R) post) :
    Reaches onExit (pl.atomAddr noiseEBlk2aSubAtom.id + 0#64)
      (CodeAtomLoaded noiseEBlk2aSubAtom pl ∗ regsOwn rb ∗
       ptsTo (sp + 0x5210#64) .full sigma ∗
       ptsToUninit (sp + 0x61d0#64) 132 ∗ R) post := by
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp0, pst, fpsr, sr⟩
  dsimp only at hsp hx24
  subst hsp hx24
  have hsig_sp := ptsTo_split32_16_16 sp0 0x5210 hsig
  have h132 : ptsToUninit (sp0 + 0x61d0#64) 132 =
      (ptsToUninit (sp0 + 0x61d0#64) 16 ∗ ptsToUninit (sp0 + 0x61e0#64) 16 ∗
       ptsToUninit (sp0 + 0x61f0#64) 1 ∗
       ptsToUninit (sp0 + 0x61f1#64) 16 ∗ ptsToUninit (sp0 + 0x6201#64) 16 ∗
       ptsToUninit (sp0 + 0x6211#64) 1 ∗
       ptsToUninit (sp0 + 0x6212#64) 16 ∗ ptsToUninit (sp0 + 0x6222#64) 16 ∗
       ptsToUninit (sp0 + 0x6232#64) 1 ∗
       ptsToUninit (sp0 + 0x6233#64) 16 ∗ ptsToUninit (sp0 + 0x6243#64) 16 ∗
       ptsToUninit (sp0 + 0x6253#64) 1) := by
    rw [uninit_split_at sp0 0x61d0 33 99, uninit_split_at sp0 0x61f1 33 66,
        uninit_split_at sp0 0x6212 33 33,
        uninit_33_slots sp0 0x61d0, uninit_33_slots sp0 0x61f1,
        uninit_33_slots sp0 0x6212, uninit_33_slots sp0 0x6233]
    simp only [Nat.reduceAdd, Carbon.sepConj_assoc]
  sep_rw [hsig_sp]
  sep_rw [h132]
  mlkem_chunk_steps (maxChunks := 4) to 0x84
  apply bind_regs; intro rb1 hrb1
  have h4b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) = 4#8 := rfl
  have h5b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 5#64)) = 5#8 := rfl
  have h6b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 6#64)) = 6#8 := rfl
  have h7b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 7#64)) = 7#8 := rfl
  have hm4 := merge_sigma_nonce sp0 0x61d0 hsig 4#8
  have hm5 := merge_sigma_nonce sp0 0x61f1 hsig 5#8
  have hm6 := merge_sigma_nonce sp0 0x6212 hsig 6#8
  have hm7 := merge_sigma_nonce sp0 0x6233 hsig 7#8
  simp only [Nat.reduceAdd] at hm4 hm5 hm6 hm7
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl))
  rw [h4b, h5b, h6b, h7b]
  sep_rw [← hsig_sp]
  sep_rw [hm4]; sep_rw [hm5]; sep_rw [hm6]; sep_rw [hm7]
  sep_frame

private theorem step_blk2b {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hx8 : rb.x8 = sp + 0x61d0#64) (hx9 : rb.x9 = sp + 0x61f1#64) (hx20 : rb.x20 = 33#64)
    (hcont :
      Reaches onExit (pl.atomAddr noiseEBlk2bSubAtom.id + 0x90#64)
        (CodeAtomLoaded noiseEBlk2bSubAtom pl ∗ regsOwn rb ∗
         ptsToUninit (sp + 0x5250#64) 128 ∗
         ptsToUninit (sp + 0x5a30#64) 128 ∗
         ptsToUninit (sp + 0x5ab0#64) 128 ∗
         ptsToUninit (sp + 0x5b30#64) 128 ∗
         ptsTo (sp + 0x5bd0#64) .full
           (keccakSlicePairBytes (sp + 0x61d0#64) 33 (sp + 0x61f1#64) 33) ∗ R) post) :
    Reaches onExit (pl.atomAddr noiseEBlk2bSubAtom.id + 0#64)
      (CodeAtomLoaded noiseEBlk2bSubAtom pl ∗ regsOwn rb ∗
       ptsToUninit (sp + 0x5250#64) 128 ∗
       ptsToUninit (sp + 0x5a30#64) 128 ∗
       ptsToUninit (sp + 0x5ab0#64) 128 ∗
       ptsToUninit (sp + 0x5b30#64) 128 ∗
       ptsToUninit (sp + 0x5bd0#64) 32 ∗ R) post := by
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp0, pst, fpsr, sr⟩
  dsimp only at hsp hx8 hx9 hx20
  subst hsp hx8 hx9 hx20
  have h5250 := uninit_128_u128s sp0 0x5250
  have h5a30 := uninit_128_u128s sp0 0x5a30
  have h5ab0 := uninit_128_u128s sp0 0x5ab0
  have h5b30 := uninit_128_u128s sp0 0x5b30
  have h5bd0 := uninit_32_u64s sp0 0x5bd0
  simp only [Nat.reduceAdd] at h5250 h5a30 h5ab0 h5b30 h5bd0
  sep_rw [h5250]; sep_rw [h5a30]; sep_rw [h5ab0]; sep_rw [h5b30]; sep_rw [h5bd0]
  mlkem_chunk_steps (maxChunks := 4) to 0x90
  have hd5250 := slots16_8_to_uninit sp0 0x5250 sr.v0
  have hd5a30 := slots16_8_to_uninit sp0 0x5a30 sr.v0
  have hd5ab0 := slots16_8_to_uninit sp0 0x5ab0 sr.v0
  have hd5b30 := slots16_8_to_uninit sp0 0x5b30 sr.v0
  simp only [Nat.reduceAdd] at hd5250 hd5a30 hd5ab0 hd5b30
  refine reaches_bupd_at hd5250 ?_
  refine reaches_bupd_at hd5a30 ?_
  refine reaches_bupd_at hd5ab0 ?_
  refine reaches_bupd_at hd5b30 ?_
  have hdesc := keccak_desc_merge sp0 0x5bd0 (sp0 + 0x61d0#64) 33 (sp0 + 0x61f1#64) 33
  simp only [Nat.reduceAdd] at hdesc
  refine Reaches.mono_pre ?_ hcont
  sep_rw [hdesc]
  sep_frame

private theorem step_blk3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hx20 : rb.x20 = 33#64) (hx21 : rb.x21 = sp + 0x6212#64) (hx22 : rb.x22 = sp + 0x6233#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x29 = rb.x29 → rb1.x19 = rb.x19 → rb1.x23 = rb.x23 →
      rb1.x0 = sp + 0x5bd0#64 → rb1.x1 = sp + 0x5b30#64 → rb1.x2 = 128#64 →
      rb1.x3 = sp + 0x5250#64 → rb1.x4 = 128#64 → rb1.x21 = sp + 0x5250#64 →
      Reaches onExit (pl.atomAddr noiseEBlk3SubAtom.id + 0x38#64)
        (CodeAtomLoaded noiseEBlk3SubAtom pl ∗ regsOwn rb1 ∗
         ptsTo (sp + 0x5bd0#64) .full
           (keccakSlicePairBytes (sp + 0x6212#64) 33 (sp + 0x6233#64) 33) ∗ R) post) :
    Reaches onExit (pl.atomAddr noiseEBlk3SubAtom.id + 0#64)
      (CodeAtomLoaded noiseEBlk3SubAtom pl ∗ regsOwn rb ∗
       ptsToUninit (sp + 0x5bd0#64) 32 ∗ R) post := by
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp0, pst, fpsr, sr⟩
  dsimp only at hsp hx20 hx21 hx22
  subst hsp hx20 hx21 hx22
  have h5bd0 := uninit_32_u64s sp0 0x5bd0
  simp only [Nat.reduceAdd] at h5bd0
  sep_rw [h5bd0]
  mlkem_chunk_steps (maxChunks := 2) to 0x38
  apply bind_regs; intro rb1 hrb1
  have hdesc := keccak_desc_merge sp0 0x5bd0 (sp0 + 0x6212#64) 33 (sp0 + 0x6233#64) 33
  simp only [Nat.reduceAdd] at hdesc
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl))
  sep_rw [hdesc]
  sep_frame

/-! ## 4. Main Theorem (`kg_noiseE_keccak_ok`) -/

attribute [local irreducible] KyberKeyGenLoadedCtx kgCbd2CstSlots shake256List

/-- Discharges `KgNoiseEKeccakSpec` (`+0x5114 → +0x527c`). -/
theorem kg_noiseE_keccak_ok : KgNoiseEKeccakSpec := by
  constructor
  intro onExit pl hpl hk sp remCap sigma rb2 R post
    hsig hsp16 hsp_bnd hrem hrb_sp hrb_fp hrb_x19 hrb_x24 hcont
  have hsig32 : sigma.take 32 = sigma := List.take_of_length_le (by omega)
  have hlen4 : (sigma ++ [4#8]).length = 33 := by simp [hsig]
  have hlen5 : (sigma ++ [5#8]).length = 33 := by simp [hsig]
  have hlen6 : (sigma ++ [6#8]).length = 33 := by simp [hsig]
  have hlen7 : (sigma ++ [7#8]).length = 33 := by simp [hsig]
  -- Partition initial uninit regions `[sp+0x0950..0x21d0)` and `[sp+0x5230..0x6360)`
  have hsplit_0950 : ptsToUninit (sp + 0x0950#64) 0x1880 =
      (ptsToUninit (sp + 0x0950#64) 0x0800 ∗ ptsToUninit (sp + 0x1150#64) 0x1080) :=
    uninit_split_at sp 0x0950 0x0800 0x1080
  have hsplit_5230 : ptsToUninit (sp + 0x5230#64) 0x1130 =
      (ptsToUninit (sp + 0x5230#64) 0x0020 ∗
       ptsToUninit (sp + 0x5250#64) 128 ∗
       ptsToUninit (sp + 0x52d0#64) 0x0760 ∗
       ptsToUninit (sp + 0x5a30#64) 128 ∗
       ptsToUninit (sp + 0x5ab0#64) 128 ∗
       ptsToUninit (sp + 0x5b30#64) 128 ∗
       ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗
       ptsToUninit (sp + 0x5bd0#64) 32 ∗
       ptsToUninit (sp + 0x5bf0#64) 0x05e0 ∗
       ptsToUninit (sp + 0x61d0#64) 132 ∗
       ptsToUninit (sp + 0x6254#64) 0x010c) := by
    rw [uninit_split_at sp 0x5230 0x0020 0x1110,
        uninit_split_at sp 0x5250 128 0x1090,
        uninit_split_at sp 0x52d0 0x0760 0x0930,
        uninit_split_at sp 0x5a30 128 0x08b0,
        uninit_split_at sp 0x5ab0 128 0x0830,
        uninit_split_at sp 0x5b30 128 0x07b0,
        uninit_split_at sp 0x5bb0 0x0020 0x0790,
        uninit_split_at sp 0x5bd0 32 0x0770,
        uninit_split_at sp 0x5bf0 0x05e0 0x0190,
        uninit_split_at sp 0x61d0 132 0x010c]
  rw [hsplit_0950, hsplit_5230]
  refine reaches_with_kg_code ?_
  -- 1. `noiseEBlk1`: `+0x5114 → +0x5124`
  refine reaches_enter_kg_subAtom noiseEBlk1SubAtom rfl noiseEBlk1_eq fun pl1 hlink1 => ?_
  refine step_blk1 hrb_sp fun rb_1 hsp1 hfp1 hx19_1 hx24_1 hx0_1 hx1_1 hx2_1 hx23_1 => ?_
  refine reaches_exit_kg_subAtom noiseEBlk1SubAtom rfl hlink1
    (stopOff := 0x10) (endOff := 0x5124) (hperm := Entails.refl _) (hcont := ?_)
  -- 2. Call 1 (`+0x5124`): `memset(sp + 0x0950, 0, 0x0800)`
  refine step_kg_memset_uninit (cap := remCap) hpl (hpl.veneerAt_none (off := 0x5124))
    hsp1 hsp16 hx0_1 hx1_1 hx2_1 (sp_off_len_bound hsp_bnd 0x0950 0x0800)
    (hcont := fun rb_2 hcs2 => ?_)
  have hsp2 : rb_2.sp = sp := hcs2.sp_eq.trans hsp1
  have hfp2 : rb_2.x29 = sp + 0x63a0#64 := hcs2.x29_eq.trans (hfp1.trans hrb_fp)
  have hx19_2 : rb_2.x19 = pl.atomAddr zetaAtom.id := hcs2.x19_eq.trans (hx19_1.trans hrb_x19)
  have hx23_2 : rb_2.x23 = sp + 0x0950#64 := hcs2.x23_eq.trans hx23_1
  have hx24_2 : rb_2.x24 = sp + 0x61d0#64 := hcs2.x24_eq.trans (hx24_1.trans hrb_x24)
  -- 3. `noiseEBlk2a`: `+0x5128 → +0x51ac`
  refine reaches_enter_kg_subAtom noiseEBlk2aSubAtom rfl noiseEBlk2a_eq fun pl2a hlink2a => ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded noiseEBlk2aSubAtom pl2a ∗ regsOwn rb_2 ∗
      ptsTo (sp + 0x5210#64) .full sigma ∗ ptsToUninit (sp + 0x61d0#64) 132 ∗
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
       ptsToUninit (sp + 0x0040#64) 0x0620 ∗ ptsToUninit (sp + 0x0680#64) 0x0170 ∗
       kgCbd2CstSlots sp ∗
       ptsTo (sp + 0x0950#64) .full (List.replicate 0x0800 0#8) ∗
       ptsToUninit (sp + 0x1150#64) 0x1080 ∗
       ptsToUninit (sp + 0x51d0#64) 0x0040 ∗ ptsToUninit (sp + 0x5230#64) 0x0020 ∗
       ptsToUninit (sp + 0x5250#64) 128 ∗ ptsToUninit (sp + 0x52d0#64) 0x0760 ∗
       ptsToUninit (sp + 0x5a30#64) 128 ∗ ptsToUninit (sp + 0x5ab0#64) 128 ∗
       ptsToUninit (sp + 0x5b30#64) 128 ∗ ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗
       ptsToUninit (sp + 0x5bd0#64) 32 ∗ ptsToUninit (sp + 0x5bf0#64) 0x05e0 ∗
       ptsToUninit (sp + 0x6254#64) 0x010c ∗ R))
    (by sep_frame) ?_
  refine step_blk2a hsig hsp2 hsp16 hx24_2
    fun rb_3 hsp3 hfp3 hx19_3 hx23_3 hx0_3 hx1_3 hx2_3 hx3_3 hx4_3
        hx8_3 hx9_3 hx20_3 hx21_3 hx22_3 => ?_
  refine reaches_exit_kg_subAtom noiseEBlk2aSubAtom rfl hlink2a
    (stopOff := 0x84) (endOff := 0x51ac) (hperm := pull_code_ctx_5 ..) (hcont := ?_)
  -- 4. `noiseEBlk2b`: `+0x51ac → +0x523c`
  refine reaches_enter_kg_subAtom noiseEBlk2bSubAtom rfl noiseEBlk2b_eq fun pl2b hlink2b => ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded noiseEBlk2bSubAtom pl2b ∗ regsOwn rb_3 ∗
      ptsToUninit (sp + 0x5250#64) 128 ∗ ptsToUninit (sp + 0x5a30#64) 128 ∗
      ptsToUninit (sp + 0x5ab0#64) 128 ∗ ptsToUninit (sp + 0x5b30#64) 128 ∗
      ptsToUninit (sp + 0x5bd0#64) 32 ∗
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
       ptsToUninit (sp + 0x0040#64) 0x0620 ∗ ptsToUninit (sp + 0x0680#64) 0x0170 ∗
       kgCbd2CstSlots sp ∗
       ptsTo (sp + 0x0950#64) .full (List.replicate 0x0800 0#8) ∗
       ptsToUninit (sp + 0x1150#64) 0x1080 ∗
       ptsToUninit (sp + 0x51d0#64) 0x0040 ∗ ptsTo (sp + 0x5210#64) .full sigma ∗
       ptsToUninit (sp + 0x5230#64) 0x0020 ∗ ptsToUninit (sp + 0x52d0#64) 0x0760 ∗
       ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗ ptsToUninit (sp + 0x5bf0#64) 0x05e0 ∗
       ptsTo (sp + 0x61d0#64) .full (sigma ++ [4#8]) ∗
       ptsTo (sp + 0x61f1#64) .full (sigma ++ [5#8]) ∗
       ptsTo (sp + 0x6212#64) .full (sigma ++ [6#8]) ∗
       ptsTo (sp + 0x6233#64) .full (sigma ++ [7#8]) ∗
       ptsToUninit (sp + 0x6254#64) 0x010c ∗ R))
    (by sep_frame) ?_
  refine step_blk2b hsp3 hsp16 hx8_3 hx9_3 hx20_3 ?_
  refine reaches_exit_kg_subAtom noiseEBlk2bSubAtom rfl hlink2b
    (stopOff := 0x90) (endOff := 0x523c) (hperm := pull_code_ctx_5 ..) (hcont := ?_)
  -- 5. Call 2 (`+0x523c`): `keccak2<136, 0x1f>` (`sigma ‖ [4]`, `sigma ‖ [5]`)
  refine step_kg_keccak2_1f (cap := remCap) hk (sigma ++ [4#8]) (sigma ++ [5#8])
    (hpl.veneerAt_none (off := 0x523c)) hsp3 hsp16 hrem hlen4 hlen5
    (sp_off_len_bound hsp_bnd 0x61d0 33) (sp_off_len_bound hsp_bnd 0x61f1 33)
    hx0_3 hx1_3 hx2_3 hx3_3 hx4_3 (hcont := fun rb_5 hcs5 => ?_)
  have hsp5 : rb_5.sp = sp := hcs5.sp_eq.trans hsp3
  have hfp5 : rb_5.x29 = sp + 0x63a0#64 := hcs5.x29_eq.trans (hfp3.trans hfp2)
  have hx19_5 : rb_5.x19 = pl.atomAddr zetaAtom.id := hcs5.x19_eq.trans (hx19_3.trans hx19_2)
  have hx20_5 : rb_5.x20 = 33#64 := hcs5.x20_eq.trans hx20_3
  have hx21_5 : rb_5.x21 = sp + 0x6212#64 := hcs5.x21_eq.trans hx21_3
  have hx22_5 : rb_5.x22 = sp + 0x6233#64 := hcs5.x22_eq.trans hx22_3
  have hx23_5 : rb_5.x23 = sp + 0x0950#64 := hcs5.x23_eq.trans (hx23_3.trans hx23_2)
  refine reaches_forget_at (addr := sp + 0x5bd0#64) (n := 32)
    (keccakSlicePairBytes_length (sp + 0x61d0#64) 33 (sp + 0x61f1#64) 33) ?_
  -- 6. `noiseEBlk3`: `+0x5240 → +0x5278`
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb_5 ∗
      (KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
       ptsToUninit (sp + 0x0040#64) 0x0620 ∗ ptsToUninit (sp + 0x0680#64) 0x0170 ∗
       kgCbd2CstSlots sp ∗
       ptsTo (sp + 0x0950#64) .full (List.replicate 0x0800 0#8) ∗
       ptsToUninit (sp + 0x1150#64) 0x1080 ∗
       ptsToUninit (sp + 0x51d0#64) 0x0040 ∗ ptsTo (sp + 0x5210#64) .full sigma ∗
       ptsToUninit (sp + 0x5230#64) 0x0020 ∗
       ptsToUninit (sp + 0x5250#64) 128 ∗ ptsToUninit (sp + 0x52d0#64) 0x0760 ∗
       ptsTo (sp + 0x5a30#64) .full (shake256List 128 (sigma ++ [4#8])) ∗
       ptsTo (sp + 0x5ab0#64) .full (shake256List 128 (sigma ++ [5#8])) ∗
       ptsToUninit (sp + 0x5b30#64) 128 ∗
       ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗ ptsToUninit (sp + 0x5bd0#64) 32 ∗
       ptsToUninit (sp + 0x5bf0#64) 0x05e0 ∗
       ptsTo (sp + 0x61d0#64) .full (sigma ++ [4#8]) ∗
       ptsTo (sp + 0x61f1#64) .full (sigma ++ [5#8]) ∗
       ptsTo (sp + 0x6212#64) .full (sigma ++ [6#8]) ∗
       ptsTo (sp + 0x6233#64) .full (sigma ++ [7#8]) ∗
       ptsToUninit (sp + 0x6254#64) 0x010c ∗ R))
    (by sep_frame) ?_
  refine reaches_enter_kg_subAtom noiseEBlk3SubAtom rfl noiseEBlk3_eq fun pl3 hlink3 => ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded noiseEBlk3SubAtom pl3 ∗ regsOwn rb_5 ∗
      ptsToUninit (sp + 0x5bd0#64) 32 ∗
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
       ptsToUninit (sp + 0x0040#64) 0x0620 ∗ ptsToUninit (sp + 0x0680#64) 0x0170 ∗
       kgCbd2CstSlots sp ∗
       ptsTo (sp + 0x0950#64) .full (List.replicate 0x0800 0#8) ∗
       ptsToUninit (sp + 0x1150#64) 0x1080 ∗
       ptsToUninit (sp + 0x51d0#64) 0x0040 ∗ ptsTo (sp + 0x5210#64) .full sigma ∗
       ptsToUninit (sp + 0x5230#64) 0x0020 ∗
       ptsToUninit (sp + 0x5250#64) 128 ∗ ptsToUninit (sp + 0x52d0#64) 0x0760 ∗
       ptsTo (sp + 0x5a30#64) .full (shake256List 128 (sigma ++ [4#8])) ∗
       ptsTo (sp + 0x5ab0#64) .full (shake256List 128 (sigma ++ [5#8])) ∗
       ptsToUninit (sp + 0x5b30#64) 128 ∗
       ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗ ptsToUninit (sp + 0x5bf0#64) 0x05e0 ∗
       ptsTo (sp + 0x61d0#64) .full (sigma ++ [4#8]) ∗
       ptsTo (sp + 0x61f1#64) .full (sigma ++ [5#8]) ∗
       ptsTo (sp + 0x6212#64) .full (sigma ++ [6#8]) ∗
       ptsTo (sp + 0x6233#64) .full (sigma ++ [7#8]) ∗
       ptsToUninit (sp + 0x6254#64) 0x010c ∗ R))
    (by sep_frame) ?_
  refine step_blk3 hsp5 hsp16 hx20_5 hx21_5 hx22_5
    fun rb_6 hsp6 hfp6 hx19_6 hx23_6 hx0_6 hx1_6 hx2_6 hx3_6 hx4_6 hx21_6 => ?_
  refine reaches_exit_kg_subAtom noiseEBlk3SubAtom rfl hlink3
    (stopOff := 0x38) (endOff := 0x5278) (hperm := pull_code_ctx_1 ..) (hcont := ?_)
  -- 7. Call 3 (`+0x5278`): `keccak2<136, 0x1f>` (`sigma ‖ [6]`, `sigma ‖ [7]`)
  refine step_kg_keccak2_1f (cap := remCap) hk (sigma ++ [6#8]) (sigma ++ [7#8])
    (hpl.veneerAt_none (off := 0x5278)) hsp6 hsp16 hrem hlen6 hlen7
    (sp_off_len_bound hsp_bnd 0x6212 33) (sp_off_len_bound hsp_bnd 0x6233 33)
    hx0_6 hx1_6 hx2_6 hx3_6 hx4_6 (hcont := fun rbK hcsK => ?_)
  -- 8. Demote `sigma`, descriptor, & 4 inputs; merge uninit ranges; hand off to `hcont`
  refine reaches_forget_at (addr := sp + 0x5210#64) (n := 32) hsig ?_
  refine reaches_forget_at (addr := sp + 0x5bd0#64) (n := 32)
    (keccakSlicePairBytes_length (sp + 0x6212#64) 33 (sp + 0x6233#64) 33) ?_
  refine reaches_forget_at (addr := sp + 0x61d0#64) (n := 33) hlen4 ?_
  refine reaches_forget_at (addr := sp + 0x61f1#64) (n := 33) hlen5 ?_
  refine reaches_forget_at (addr := sp + 0x6212#64) (n := 33) hlen6 ?_
  refine reaches_forget_at (addr := sp + 0x6233#64) (n := 33) hlen7 ?_
  have hm51d0 :
      (ptsToUninit (sp + 0x51d0#64) 0x0040 ∗
       ptsToUninit (sp + 0x5210#64) 32 ∗
       ptsToUninit (sp + 0x5230#64) 0x0020) =
      ptsToUninit (sp + 0x51d0#64) 0x0080 := by
    rw [uninit_split_at sp 0x51d0 0x0040 0x0040, uninit_split_at sp 0x5210 32 0x0020]
  have hm5bb0 :
      (ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗
       ptsToUninit (sp + 0x5bd0#64) 32 ∗
       ptsToUninit (sp + 0x5bf0#64) 0x05e0 ∗
       ptsToUninit (sp + 0x61d0#64) 33 ∗
       ptsToUninit (sp + 0x61f1#64) 33 ∗
       ptsToUninit (sp + 0x6212#64) 33 ∗
       ptsToUninit (sp + 0x6233#64) 33 ∗
       ptsToUninit (sp + 0x6254#64) 0x010c) =
      ptsToUninit (sp + 0x5bb0#64) 0x07b0 := by
    rw [uninit_split_at sp 0x5bb0 0x0020 0x0790,
        uninit_split_at sp 0x5bd0 32 0x0770,
        uninit_split_at sp 0x5bf0 0x05e0 0x0190,
        uninit_split_at sp 0x61d0 33 0x016f,
        uninit_split_at sp 0x61f1 33 0x014e,
        uninit_split_at sp 0x6212 33 0x012d,
        uninit_split_at sp 0x6233 33 0x010c]
  change Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseEPostKeccakOff) _ _
  refine reaches_drop_kg_code
    (hcont rbK
      (hcsK.sp_eq.trans hsp6)
      (hcsK.x29_eq.trans (hfp6.trans hfp5))
      (hcsK.x19_eq.trans (hx19_6.trans hx19_5))
      (hcsK.x21_eq.trans hx21_6)
      (hcsK.x23_eq.trans (hx23_6.trans hx23_5)))
    (by
      unfold kgNoiseE4Bufs
      dsimp only
      rw [hsig32]
      sep_rw [hm51d0]
      sep_rw [hm5bb0]
      sep_frame)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseEKeccak
