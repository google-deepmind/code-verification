/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc -- proof-setup: allow-public-import

/-!
# Phase 2 `rHat` Sub-Atom Infrastructure & Framing Helpers (`Encaps1NoiseR0Base`)

Relocation-preserving `CodeAtom` sub-slicing (`subAtomRel`, `codeAtomLoaded_subslice`), `.rodata`
placement congruence (`roData_shiftPlSub`, `cbdRo_shiftPlSub`), outer-loop register invariant
`p2OuterRegs`, and stack/framing combinators for `encapsulate1SerializedAtom` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base

open Arm64 (leBytes64 leBytes128 word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs SepProp Dfrac Entails Reaches
  ptsTo ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full bupd_frame_r
)
open AtomSep.ObjLink (
  AtomId TargetRef RelocSite CodeAtom ObjDataAtom LinkPlacement
  CodeAtomLoaded RODataAtomLoaded relocSiteAt
)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom zetaAtom Encaps1LoadedCtx Encaps1CbdRoCtxA Encaps1CbdRoCtxB
  ctx_ser ctx_cbdRoA ctx_cbdRoB dup_ctx_roData
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)

/-! ## 1. Outer-Loop Register Invariant & Framing Helpers -/

/-- Live-in register state at the `rHat` outer loop header `+0x3638` for iteration `i ∈ {0, 1, 2}`. -/
@[expose] def p2OuterRegs (rb : MachineRegs) (pl : LinkPlacement)
    (sp : BitVec 64) (i : Nat) : MachineRegs :=
  { rb with
    sp := sp, x1 := (sp + 0x8b0#64) + BitVec.ofNat 64 (128 * i)
    x3 := 0xfbb2#64, x4 := 0xf9be#64, x5 := 0x53be#64, x6 := 0x997e#64, x7 := 0xfd57#64
    x8 := (sp + 0x30d0#64) + BitVec.ofNat 64 (512 * i), x10 := 0x19b#64, x11 := 0x229b#64
    x12 := 0x6833#64, x13 := 0xf9dd#64, x14 := 0xc0dd#64, x15 := 0xf301#64, x16 := 0x4ebf#64
    x17 := BitVec.ofNat 64 i, x19 := 0x47fa#64, x20 := sp + 0x10d0#64, x21 := 0x9257#64
    x22 := 0x3f9#64, x23 := 0x5ef9#64, x24 := 0x2dc#64, x25 := 0xd6dc#64
    x26 := pl.atomAddr zetaAtom.id, x27 := 0x260#64, x28 := 0x2260#64
    x29 := sp + 0x4240#64, x30 := 0xf9fa#64 }

theorem leBytes128_pair_32 {bs : List (BitVec 8)} (hbs : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      show (bs.drop 16).take 16 = bs.drop 16 by apply List.take_of_length_le; simp [hbs],
      List.take_append_drop]

theorem coins_pair_sp (sp : BitVec 64) (off : Nat) (dq : Dfrac)
    {coins : List (BitVec 8)} (hcoins : coins.length = 32) :
    ptsTo (sp + BitVec.ofNat 64 off) dq coins =
      (ptsTo (sp + BitVec.ofNat 64 off) dq (leBytes128 (word128OfBytesLE coins 0)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 16)) dq (leBytes128 (word128OfBytesLE coins 16))) := by
  conv => lhs; rw [← leBytes128_pair_32 hcoins, ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem coins_msg33_sp (sp : BitVec 64) (off : Nat) {coins : List (BitVec 8)}
    (b : BitVec 8) (hcoins : coins.length = 32) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE coins 0)) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes128 (word128OfBytesLE coins 16)) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 32)) .full [b]) =
    ptsTo (sp + BitVec.ofNat 64 off) .full (coins ++ [b]) := by
  conv => rhs; rw [ptsTo_append (by simp [hcoins])]
  rw [hcoins, BitVec.add_assoc, ← BitVec.ofNat_add, coins_pair_sp sp off .full hcoins]
  sep_perm

theorem slicePair_sp (sp : BitVec 64) (off : Nat) (p0 p1 : BitVec 64)
    {coins : List (BitVec 8)} (hcoins : coins.length = 32) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes64 p0) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 8)) .full (leBytes64 33#64) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes64 p1) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 24)) .full (leBytes64 33#64)) =
    ptsTo (sp + BitVec.ofNat 64 off) .full
      (keccakSlicePairBytes p0 (coins.length + 1) p1 (coins.length + 1)) := by
  rw [hcoins]; unfold keccakSlicePairBytes
  have h64_len : ∀ x : BitVec 64, (leBytes64 x).length = 8 := fun _ => AtomSep.length_leBytes64 _
  rw [ptsTo_append (by simp [h64_len]), ptsTo_append (by simp [h64_len]),
      ptsTo_append (by simp [h64_len])]
  simp only [List.length_append, h64_len, BitVec.add_assoc, ← BitVec.ofNat_add]
  sep_perm

theorem oct_128_bytes {bs : List (BitVec 8)} (hbs : bs.length = 128) :
    leBytes128 (word128OfBytesLE bs 0) ++ (leBytes128 (word128OfBytesLE bs 16) ++
    (leBytes128 (word128OfBytesLE bs 32) ++ (leBytes128 (word128OfBytesLE bs 48) ++
    (leBytes128 (word128OfBytesLE bs 64) ++ (leBytes128 (word128OfBytesLE bs 80) ++
    (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112))))))) = bs := by
  repeat rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  apply List.ext_getElem
  · simp [hbs]
  · intro idx h1 h2
    simp only [List.getElem_append, List.length_append, List.length_take, List.length_drop,
      hbs] at h1 ⊢
    split_ifs <;> simp [List.getElem_take, List.getElem_drop] <;> congr 1 <;> omega

theorem oct_128_ptsTo (sp : BitVec 64) (off : Nat) (dq : Dfrac) {bs : List (BitVec 8)}
    (hbs : bs.length = 128) :
    ptsTo (sp + BitVec.ofNat 64 off) dq bs =
      (ptsTo (sp + BitVec.ofNat 64 off) dq (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 16)) dq (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 32)) dq (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 48)) dq (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 64)) dq (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 80)) dq (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 96)) dq (leBytes128 (word128OfBytesLE bs 96)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 112)) dq (leBytes128 (word128OfBytesLE bs 112))) := by
  conv => lhs; rw [← oct_128_bytes hbs]
  repeat rw [ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem forget_ptsTo_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {addr : BitVec 64} {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit addr bs.length ∗ R) post)
    (hp : P ⊢ ptsTo addr .full bs ∗ R := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (hp.trans (Entails.trans (AtomSep.sepConj_mono_left _ (ptsTo_uninit_of_full addr bs))
      (bupd_frame_r _ _))) hcont

theorem rw_sep_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (heq : A = B) (hcont : Reaches onExit pc (B ∗ R) post)
    (hp : P ⊢ A ∗ R := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (hp.trans (by rw [heq]; exact Entails.refl _)) hcont

theorem sp_uninit_split (sp : BitVec 64) (m n k : Nat) (hnk : n + k ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 m) (n + k) =
      (ptsToUninit (sp + BitVec.ofNat 64 m) n ∗ ptsToUninit (sp + BitVec.ofNat 64 (m + n)) k) := by
  rw [ptsToUninit_add hnk, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem enter_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len : Nat) (bs : List (BitVec 8)) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsub : Reaches onExit
      ((shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id)
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)) ∗
        Encaps1LoadedCtx pl ∗ R) post)
    (hbs : bs = (encapsulate1SerializedAtom.bytes.drop start).take len := by rfl)
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide)
    (hbnd : start + len ≤ encapsulate1SerializedAtom.bytes.length := by decide)
    (hrel : encapsulate1SerializedAtom.relocs.all
      (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)
      (Encaps1LoadedCtx pl ∗ R) post := by
  have hcode := (ctx_ser pl).trans
    (codeAtomLoaded_subslice_noRelocs (idx := idx) hbs hlen4 hstart4 (by decide) hbnd hrel)
  exact Reaches.mono_pre
    (Entails.trans (AtomSep.sepConj_mono_left _ (dup_ctx_roData hcode)) (by sep_perm)) hsub

theorem exit_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len endOff : Nat) (bs : List (BitVec 8)) {R : SepProp} {post : BitVec 64 → SepProp}
    (hend : start + len = endOff := by rfl)
    (hcont : Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 endOff)
      R post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + BitVec.ofNat 64 len)
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)) ∗ R)
      post := by
  have hpc : (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)).atomAddr
      (subAtom idx bs).id + BitVec.ofNat 64 len =
      pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 endOff := by
    change (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start) +
      BitVec.ofNat 64 len = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc]; exact Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) hcont

/-! ## 2. Relocation-Preserving Sub-Atom Slicing (re-exported from `Decaps768SubReloc`) -/

export LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (
  subRelId subAtomRel shiftPlSub shiftRelocs targetNotId
)

theorem codeAtomLoaded_subslice {atom : CodeAtom} {pl : LinkPlacement}
    {idx start len : Nat} {bs : List (BitVec 8)} {rels : List RelocSite}
    (hbs : bs = (atom.bytes.drop start).take len := by rfl)
    (hrels : rels = shiftRelocs atom.relocs start len := by rfl)
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hbnd : start + len ≤ atom.bytes.length := by decide)
    (hrel_ok : rels.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ len)) = true := by decide)
    (htgt : atom.relocs.all (fun r => targetNotId (subRelId idx) r.target) = true := by decide)
    (hpre : (!decide (4 ≤ start) ||
      ((AtomSep.ObjLink.relaxableAdrpAddAt atom (start - 4)).isNone &&
       (AtomSep.ObjLink.relaxableGotPairAt atom (start - 4)).isNone)) = true := by decide)
    (hpost : (!decide (4 ≤ len) ||
      ((AtomSep.ObjLink.relaxableAdrpAddAt atom (start + len - 4)).isNone &&
       (AtomSep.ObjLink.relaxableGotPairAt atom (start + len - 4)).isNone)) = true := by decide) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded (subAtomRel idx bs rels) (shiftPlSub pl (subRelId idx) atom.id start) :=
  Decaps768SubReloc.codeAtomLoaded_subslice hbs hrels hlen4 hstart4 halign hbnd hrel_ok htgt hpre hpost

theorem enter_subAtomRel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len : Nat) (bs : List (BitVec 8)) (rels : List RelocSite)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsub : Reaches onExit
      ((shiftPlSub pl (subRelId idx) encapsulate1SerializedAtom.id start).atomAddr
        (subAtomRel idx bs rels).id)
      (CodeAtomLoaded (subAtomRel idx bs rels)
        (shiftPlSub pl (subRelId idx) encapsulate1SerializedAtom.id start) ∗
        Encaps1LoadedCtx pl ∗ R) post)
    (hbs : bs = (encapsulate1SerializedAtom.bytes.drop start).take len := by rfl)
    (hrels : rels = shiftRelocs encapsulate1SerializedAtom.relocs start len := by rfl)
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide)
    (hbnd : start + len ≤ encapsulate1SerializedAtom.bytes.length := by decide)
    (hrel_ok : rels.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ len)) = true := by decide)
    (htgt : encapsulate1SerializedAtom.relocs.all
      (fun r => targetNotId (subRelId idx) r.target) = true := by decide)
    (hpre : (!decide (4 ≤ start) ||
      ((AtomSep.ObjLink.relaxableAdrpAddAt encapsulate1SerializedAtom (start - 4)).isNone &&
       (AtomSep.ObjLink.relaxableGotPairAt encapsulate1SerializedAtom (start - 4)).isNone)) = true := by decide)
    (hpost : (!decide (4 ≤ len) ||
      ((AtomSep.ObjLink.relaxableAdrpAddAt encapsulate1SerializedAtom (start + len - 4)).isNone &&
       (AtomSep.ObjLink.relaxableGotPairAt encapsulate1SerializedAtom (start + len - 4)).isNone)) = true := by decide) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)
      (Encaps1LoadedCtx pl ∗ R) post := by
  have hpc : (shiftPlSub pl (subRelId idx) encapsulate1SerializedAtom.id start).atomAddr
      (subAtomRel idx bs rels).id =
      pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start := by
    simp [subAtomRel, shiftPlSub]
  have hcode := (ctx_ser pl).trans
    (codeAtomLoaded_subslice hbs hrels hlen4 hstart4 (by decide) hbnd hrel_ok htgt hpre hpost)
  rw [← hpc]
  exact Reaches.mono_pre
    (Entails.trans (AtomSep.sepConj_mono_left _ (dup_ctx_roData hcode)) (by sep_perm)) hsub

theorem exit_subAtomRel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len endOff : Nat) (bs : List (BitVec 8)) (rels : List RelocSite)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hend : start + len = endOff := by rfl)
    (hcont : Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 endOff)
      R post) :
    Reaches onExit
      ((shiftPlSub pl (subRelId idx) encapsulate1SerializedAtom.id start).atomAddr
        (subAtomRel idx bs rels).id + BitVec.ofNat 64 len)
      (CodeAtomLoaded (subAtomRel idx bs rels)
        (shiftPlSub pl (subRelId idx) encapsulate1SerializedAtom.id start) ∗ R) post := by
  have hpc : (shiftPlSub pl (subRelId idx) encapsulate1SerializedAtom.id start).atomAddr
      (subAtomRel idx bs rels).id + BitVec.ofNat 64 len =
      pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 endOff := by
    have h0 : (shiftPlSub pl (subRelId idx) encapsulate1SerializedAtom.id start).atomAddr
        (subAtomRel idx bs rels).id =
        pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start := by
      simp [subAtomRel, shiftPlSub]
    rw [h0, BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc]; exact Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) hcont

private theorem dataBytes_congr_pl {atom : ObjDataAtom} (pl pl' : LinkPlacement)
    {base : BitVec 64} (hnorel : atom.relocs = []) :
    ∀ (fuel off : Nat) (a s : List (BitVec 8)),
      AtomSep.ObjLink.dataAtomRealizesBytes atom pl base fuel off a s =
        AtomSep.ObjLink.dataAtomRealizesBytes atom pl' base fuel off a s := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ _ ih =>
    intro off a s; unfold AtomSep.ObjLink.dataAtomRealizesBytes
    split_ifs
    · rfl
    · simp only [relocSiteAt, hnorel, List.find?_nil, ih (off + 1)]

theorem roData_shiftPlSub {atom : ObjDataAtom} {pl : LinkPlacement}
    {idx : Nat} {parentId : AtomId} {start : Nat}
    (hnorel : atom.relocs = [] := by rfl) (hne : (atom.id == subRelId idx) = false := by rfl) :
    RODataAtomLoaded atom pl =
      RODataAtomLoaded atom (shiftPlSub pl (subRelId idx) parentId start) := by
  have haddr : (shiftPlSub pl (subRelId idx) parentId start).atomAddr atom.id =
      pl.atomAddr atom.id := by simp [shiftPlSub, beq_eq_false_iff_ne.mp hne]
  unfold RODataAtomLoaded AtomSep.ObjLink.dataAtomRealizesSlice; simp only [haddr]
  congr 1; funext slice
  rw [dataBytes_congr_pl pl (shiftPlSub pl (subRelId idx) parentId start) hnorel]

theorem cbdRo_shiftPlSub (pl : LinkPlacement) (idx start : Nat) :
    (Encaps1LoadedCtx pl ⊢
      Encaps1CbdRoCtxA (shiftPlSub pl (subRelId idx) encapsulate1SerializedAtom.id start)) ∧
    (Encaps1LoadedCtx pl ⊢
      Encaps1CbdRoCtxB (shiftPlSub pl (subRelId idx) encapsulate1SerializedAtom.id start)) := by
  have hA := ctx_cbdRoA pl; have hB := ctx_cbdRoB pl
  unfold Encaps1CbdRoCtxA at hA ⊢; unfold Encaps1CbdRoCtxB at hB ⊢
  repeat rw [← roData_shiftPlSub (pl := pl) (idx := idx)
    (parentId := encapsulate1SerializedAtom.id) (start := start)]
  exact ⟨hA, hB⟩

@[expose] def p2SetupBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x3280 0x170

@[expose] def p2SetupRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x3280 0x170

@[expose] def p2RodataBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x33f0 0x248

@[expose] def p2RodataRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x33f0 0x248

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base
