/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States::from_pb` Reloc-Free Sub-Atom Slicing (`StatesFromPbSlice`)

Slices reloc-free instruction windows out of `statesFromPbAtom` (`2,886` insns, `11,544` B) into
compact `CodeAtom`s so `sym_steps` at high offsets (`0x1000..0x2cc4`) fetches from offset `0` of a
small word list rather than traversing `10,000+` bytes per instruction in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbSlice

open Arm64 (leBytes32 word32OfBytesLE)
open Carbon (
  SepProp Entails codeAt
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
)
open Carbon.ObjLink (
  AtomId CodeAtom LinkPlacement CodeAtomLoaded codeAt_subslice
  codeAtomRealizesSlice codeAtomRealizesSlice_bounds codeAtomRealizesSlice_noReloc
  codeAtomRealizesWords relocSiteAt relocSiteAt_some relaxableAdrpAddAt relaxableGotPairAt
  relaxableTlsIePairAt
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom)

@[expose] def shiftStatesAt (pl : LinkPlacement) (off : BitVec 64) : LinkPlacement :=
  { atomAddr := fun _ => pl.atomAddr statesFromPbAtom.id + off }

theorem shiftStatesAt_addr (pl : LinkPlacement) {id : AtomId} (base off full : BitVec 64)
    (h : base + off = full := by rfl) :
    (shiftStatesAt pl base).atomAddr id + off = pl.atomAddr statesFromPbAtom.id + full := by
  subst h; dsimp only [shiftStatesAt]; rw [BitVec.add_assoc]

theorem flatMap_leBytes32_len (ws : List (BitVec 32)) :
    (ws.flatMap leBytes32).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => simp [List.flatMap_cons, leBytes32, ih]; omega

private theorem subslice_eq_of_noReloc {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} (hreal : codeAtomRealizesSlice atom pl slice = true) :
    ∀ (nw off : Nat), off % 4 = 0 → off + 4 * nw ≤ atom.bytes.length →
      (∀ r ∈ atom.relocs, r.offset < off ∨ off + 4 * nw ≤ r.offset) →
      (slice.drop off).take (4 * nw) = (atom.bytes.drop off).take (4 * nw) := by
  intro nw
  induction nw with
  | zero => intros; simp
  | succ nw ih =>
    intro off hoff4 hbnd hall
    have hslen : slice.length = atom.bytes.length := (codeAtomRealizesSlice_bounds hreal).2.1
    have hnone : relocSiteAt atom.relocs off = none := by
      cases hr : relocSiteAt atom.relocs off with
      | none => rfl
      | some r => obtain ⟨hm, _⟩ := relocSiteAt_some hr; have := hall r hm; omega
    have hw := codeAtomRealizesSlice_noReloc hreal hoff4 (by omega) hnone
    have hhead : (slice.drop off).take 4 = (atom.bytes.drop off).take 4 := by
      rw [← Carbon.Pure.leBytes32_word32OfBytesLE (xs := slice) (off := off) (by omega), hw,
        Carbon.Pure.leBytes32_word32OfBytesLE (xs := atom.bytes) (off := off) (by omega)]
    have htail := ih (off + 4) (by omega) (by omega) (fun r hr => by have := hall r hr; omega)
    rw [show 4 * (nw + 1) = 4 + 4 * nw by omega, List.take_add, List.take_add,
      List.drop_drop, List.drop_drop, hhead, htail]

private theorem realizesWords_noReloc {atom : CodeAtom} (hn : atom.relocs = [])
    (pl : LinkPlacement) (base : BitVec 64) (n : Nat) :
    ∀ (off : Nat) (rest : List (BitVec 8)),
      codeAtomRealizesWords atom pl base n off rest rest = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro off rest
    match n with
    | 0 => rfl
    | 1 => simp [codeAtomRealizesWords.eq_2, relocSiteAt, hn]
    | k + 2 =>
      have hk := ih (k + 1) (by omega) (off + 4) (rest.drop 4)
      simp [codeAtomRealizesWords.eq_3, relaxableAdrpAddAt, relaxableGotPairAt,
        relaxableTlsIePairAt, relocSiteAt, hn, hk]

theorem statesCodeAtomLoaded_subslice {sub : CodeAtom} {off nw : Nat} (hnw : 0 < nw)
    (hrel : sub.relocs = []) (hal_eq : Nat.max sub.align 4 = 4) (hlen : sub.bytes.length = 4 * nw)
    (hbytes : sub.bytes = (statesFromPbAtom.bytes.drop off).take (4 * nw)) (hoff4 : off % 4 = 0)
    (hno_rel : statesFromPbAtom.relocs.all
      (fun r => decide (r.offset < off ∨ off + 4 * nw ≤ r.offset)) = true)
    {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢
      CodeAtomLoaded sub (shiftStatesAt pl (BitVec.ofNat 64 off)) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  have ⟨_, _, hal, hbnd, _⟩ := codeAtomRealizesSlice_bounds hreal
  have hmlen_lo : off + 4 * nw ≤ statesFromPbAtom.bytes.length := by
    have h1 := congrArg List.length hbytes
    rw [hlen, List.length_take, List.length_drop] at h1; omega
  have hal_mod4 : Nat.max statesFromPbAtom.align 4 % 4 = 0 := by decide
  have hsub_eq : (slice.drop off).take (4 * nw) = sub.bytes := by
    rw [hbytes]
    exact subslice_eq_of_noReloc hreal nw off hoff4 hmlen_lo
      (fun r hm => of_decide_eq_true (List.all_eq_true.mp hno_rel r hm))
  have hsub := codeAt_subslice (base := pl.atomAddr statesFromPbAtom.id)
    (bs := slice) (off := off) (len := 4 * nw) (by omega) (by omega)
  rw [hsub_eq] at hsub
  have hreal_sub : codeAtomRealizesSlice sub (shiftStatesAt pl (BitVec.ofNat 64 off)) sub.bytes = true := by
    have hbase_nat :
        (pl.atomAddr statesFromPbAtom.id + BitVec.ofNat 64 off).toNat =
          (pl.atomAddr statesFromPbAtom.id).toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hdiv4 : (pl.atomAddr statesFromPbAtom.id).toNat % 4 = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal_mod4) (Nat.dvd_of_mod_eq_zero hal))
    unfold codeAtomRealizesSlice; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨by rw [hlen]; omega, trivial⟩,
      by dsimp only [shiftStatesAt]; rw [hal_eq, hbase_nat]; omega⟩,
      by dsimp only [shiftStatesAt]; rw [hbase_nat, hlen]; omega⟩,
      by rw [hrel]; rfl⟩, realizesWords_noReloc hrel _ _ _ 0 _⟩
  exact hsub.trans ((pure_sepConj_intro_left hreal_sub Entails.rfl).trans
    (sepExists_intro
      (fun s => ⌜codeAtomRealizesSlice sub (shiftStatesAt pl (BitVec.ofNat 64 off)) s = true⌝ ∗
        codeAt ((shiftStatesAt pl (BitVec.ofNat 64 off)).atomAddr sub.id) s) sub.bytes))

@[expose] def ok26d0Words : List (BitVec 32) :=
  [0xad5987e0#32, 0x9102a268#32, 0xf9000a69#32, 0xd360ff89#32, 0xa9048261#32, 0x9108c260#32, 0x910403e1#32,
   0xad060500#32, 0xad5783e2#32, 0x78065269#32, 0xf941c3e9#32, 0xa91dee62#32, 0x52802902#32, 0xad040102#32,
   0xad5887e0#32, 0xa9004a74#32, 0x3c868263#32, 0xad050500#32, 0xad568be0#32, 0xa901fa6c#32, 0xa9029e70#32,
   0xad030900#32, 0xd370ff88#32, 0x3dc0dbe0#32, 0xa903be6d#32, 0x39019e68#32, 0xf84272e8#32, 0x3c891260#32,
   0xad5503e1#32, 0xa9081268#32, 0xf840f2e8#32, 0xf8079269#32, 0xb940bfe9#32, 0xf9005268#32, 0xf941abe8#32,
   0x3c8d8261#32, 0x3dc0b3e1#32, 0xa9189668#32, 0xf9407be8#32, 0x3c8e8260#32, 0x3dc09fe0#32, 0xa919a26b#32,
   0xf85f83a8#32, 0x3c8f8261#32, 0xad540be1#32, 0xa91aa278#32, 0xf94063e8#32, 0x39024269#32, 0xb94097e9#32,
   0xa91ba26a#32, 0xf9406fe8#32, 0x3c8a8260#32, 0x3dc097e0#32, 0xa91ea26e#32, 0xf94057e8#32, 0x39086269#32,
   0x91086669#32, 0xf9010a68#32, 0xf840f328#32, 0x3c8b8261#32, 0xf9002e63#32, 0x39018266#32, 0xb806127c#32,
   0x3901e275#32, 0x3c8c8262#32, 0xa91cda7a#32, 0xf900fe71#32, 0x3d808264#32, 0xf9011668#32, 0x3d800120#32]

@[expose] def ok26d0Atom : CodeAtom :=
  { id := { unit := "_spqr_ok_26d0", idx := 0 }, align := 4,
    bytes := ok26d0Words.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
theorem codeAtomLoaded_ok26d0 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢
      CodeAtomLoaded ok26d0Atom (shiftStatesAt pl 0x26d0#64) :=
  statesCodeAtomLoaded_subslice (off := 0x26d0) (nw := 70) (by omega) rfl rfl
    (flatMap_leBytes32_len ok26d0Words) (by decide) (by omega) (by decide)

end LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
