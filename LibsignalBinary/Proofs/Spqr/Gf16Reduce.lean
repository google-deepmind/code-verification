/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `REDUCE_BYTES` Table & `.rodata` Helpers (`LibsignalBinary.Proofs.Spqr.Gf16Reduce`)

Shared `SHF_MERGE` `.rodata` transfer (`roDataAtomLoaded_of_eq_addr`), `reduce::REDUCE_BYTES`
2-byte lookup extraction (`roData_reduceBytes_entry`, `dup_roData_reduceBytes`), and bit-extract
identities (`lsr24_x9_eq`, `ubfx16_x9_eq`, `zext64_trunc32_xor`) used by both accelerated (`PMULL`)
and portable SPQR `GF(2^16)` operations in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.Gf16Reduce

open Arm64
open AtomSep (
  SepProp SepPersistent Entails
  ptsTo ptsToU16
  sepExists_elim sepExists_intro sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup
)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom RODataAtomLoaded
  dataAtomRealizesBytes dataAtomRealizesSlice roDataAtomLoaded_extract_slice
)
open CryptoVerification.LibsignalSpqrV1.reduce (reduceByteEntry)
open LibsignalBinary.Generated.Spqr (
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_234Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_234AtomId
)

abbrev reduceBytesAtom := lanon_ee2a7c9dd87421076c4efda6f1cccc03_234Atom

private theorem dataAtomRealizesBytes_congr {a1 a2 : ObjDataAtom} (pl : LinkPlacement)
    (base : BitVec 64) (hsz : a2.size = a1.size) (hrel : a2.relocs = a1.relocs) :
    ∀ fuel off ar sr,
      dataAtomRealizesBytes a2 pl base fuel off ar sr =
        dataAtomRealizesBytes a1 pl base fuel off ar sr
  | 0, off, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, off, ar, sr => by
    simp only [dataAtomRealizesBytes, hsz, hrel]
    split
    · rfl
    · split
      · split <;> simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]
      · simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]

/-- Transfer `RODataAtomLoaded` across identical relocation-free `.rodata` atoms co-located by
`SHF_MERGE`. -/
theorem roDataAtomLoaded_of_eq_addr {primary secondary : ObjDataAtom} {pl : LinkPlacement}
    (haddr : pl.atomAddr secondary.id = pl.atomAddr primary.id)
    (halign : secondary.align = primary.align := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hr1 : primary.relocs = [] := by rfl)
    (hr2 : secondary.relocs = [] := by rfl) :
    RODataAtomLoaded primary pl ⊢ RODataAtomLoaded secondary pl := by
  unfold RODataAtomLoaded
  apply sepExists_elim
  intro slice
  apply pure_sepConj_elim_left
  intro hreal
  have hreal2 : dataAtomRealizesSlice secondary pl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    rw [haddr, halign, hsz, hbs]
    dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_congr pl (pl.atomAddr primary.id) hsz (hr2.trans hr1.symm)]
    exact hreal
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice secondary pl s = true⌝ ∗
      ptsTo (pl.atomAddr secondary.id) .discarded s) slice)

private def checkReduceBytesTable : Bool :=
  (List.finRange 256).all fun i =>
    let idx : BitVec 8 := BitVec.ofNat 8 i.val
    (reduceBytesAtom.bytes.drop (idx.toNat * 2)).take 2 ==
      leBytes16 (reduceByteEntry idx)

set_option maxRecDepth 32768 in
private theorem checkReduceBytesTable_ok : checkReduceBytesTable = true := by decide

theorem reduceBytesAtom_entry (idx : BitVec 8) :
    (reduceBytesAtom.bytes.drop (idx.toNat * 2)).take 2 =
      leBytes16 (reduceByteEntry idx) := by
  have hall := List.all_eq_true.mp checkReduceBytesTable_ok ⟨idx.toNat, idx.isLt⟩ (List.mem_finRange _)
  have hb : BitVec.ofNat 8 idx.toNat = idx := by simp
  rw [hb] at hall
  exact eq_of_beq hall

set_option maxRecDepth 32768 in
private theorem reduceBytesAtom_len_eq : reduceBytesAtom.bytes.length = reduceBytesAtom.size := rfl

set_option maxRecDepth 32768 in
private theorem reduceBytesAtom_relocs_eq : reduceBytesAtom.relocs = [] := rfl

theorem roData_reduceBytes_entry (pl : LinkPlacement) (idx : BitVec 8) :
    RODataAtomLoaded reduceBytesAtom pl ⊢
      ptsToU16 (pl.atomAddr reduceBytesAtom.id + BitVec.ofNat 64 (idx.toNat * 2)) .discarded
        (reduceByteEntry idx) := by
  have hsub : idx.toNat * 2 + 2 ≤ reduceBytesAtom.size := by
    have := idx.isLt
    change idx.toNat * 2 + 2 ≤ 512
    omega
  have hex := roDataAtomLoaded_extract_slice (atom := reduceBytesAtom) (pl := pl)
    (off := idx.toNat * 2) (len := 2) hsub reduceBytesAtom_relocs_eq reduceBytesAtom_len_eq
  rw [reduceBytesAtom_entry idx] at hex
  exact hex

theorem uxtw1_idx_offset (idx : BitVec 8) :
    BitVec.ofNat 64 (idx.toNat * 2) = (BitVec.zeroExtend 64 idx) <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  have := idx.isLt
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show idx.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show idx.toNat * 2 < 2 ^ 64 by omega)]

theorem dup_roData_reduceBytes {pl : LinkPlacement} {ctx regs R : SepProp} [SepPersistent ctx]
    (hroRed : ctx ⊢ RODataAtomLoaded reduceBytesAtom pl) (idx : BitVec 8) :
    (ctx ∗ regs ∗ R) ⊢
      (ctx ∗ regs ∗ ptsToU16
        (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_234AtomId +
          (BitVec.zeroExtend 64 idx <<< 1))
        .discarded (reduceByteEntry idx) ∗ R) := by
  have hent := Entails.trans hroRed (roData_reduceBytes_entry pl idx)
  rw [uxtw1_idx_offset idx] at hent
  change ctx ⊢ ptsToU16
    (pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_234AtomId +
      (BitVec.zeroExtend 64 idx <<< 1))
    .discarded (reduceByteEntry idx) at hent
  refine Entails.trans (sepConj_mono_left (regs ∗ R) (Entails.of_eq (pers_dup ctx))) ?_
  refine Entails.trans (sepConj_mono_left (regs ∗ R) (sepConj_mono_right ctx hent)) ?_
  sep_perm

theorem lsr24_x9_eq (p : BitVec 32) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 p >>> 24))
        else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
          BitVec.zeroExtend 64 (p.sshiftRight 24)
        else
          BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64 p >>> 24 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1))))) =
      BitVec.zeroExtend 64 ((p >>> 24).truncate 8) := by
  change BitVec.zeroExtend 64
    (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 p >>> 24)))) = _
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases hk32 : k < 32
  · by_cases hk8 : k < 8
    · simp [hk, hk32, hk8, show 24 + k < 64 by omega]
    · rw [BitVec.getLsbD_of_ge p (24 + k) (by omega)]
      simp [hk, hk32, hk8, show 24 + k < 64 by omega]
  · simp [hk, hk32, show ¬ (k < 8) by omega]

theorem ubfx16_x9_eq (v1 : BitVec 32) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 v1 >>> 16 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1))) =
      BitVec.zeroExtend 64 ((v1 >>> 16).truncate 8) := by
  have hm : BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) = 255#64 := rfl
  rw [hm]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight]
  by_cases hk8 : k < 8
  · have hc : (255#64).getLsbD k = true := by
      have hall : ∀ i : Fin 8, (255#64).getLsbD i.val = true := by decide
      exact hall ⟨k, hk8⟩
    simp [hk, hk8, hc, show k < 32 by omega, show 16 + k < 64 by omega]
  · have hc : (255#64).getLsbD k = false := by
      have hall : ∀ i : Fin 64, ¬ (i.val < 8) → (255#64).getLsbD i.val = false := by decide
      exact hall ⟨k, hk⟩ hk8
    rw [hc]; simp [hk, hk8]

theorem zext64_trunc32_xor (u w : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 u ^^^ BitVec.zeroExtend 64 w)) =
      BitVec.zeroExtend 64 (u ^^^ w) := by
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, hk]

end LibsignalBinary.Proofs.Spqr.Gf16Reduce
