/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.CopyTlsV4
import VerifiedLibraries.Musl.Proofs.V5Helpers

/-!
# Musl `__copy_tls` Zero-`PT_TLS` Proof (`VerifiedLibraries.Musl.Proofs.CopyTls`)

Verifies `copy_tlsAtom` (`__copy_tls(mem)`) via ProofLib V5 Tier 1 (`BufReaches` +
`Mem2RegPlan.empty`) over the out-of-source generated `NoTpidr` certificate
(`Generated.CopyTlsV4.copyTls_lowerSound`) on the static zero-`PT_TLS` state where `__libc` holds:
- `tls_head = 0#64` at `__libc + 0x10`,
- `tls_size = tlsSize` (`0xe0 ≤ tlsSize.toNat ≤ 0x150`) at `__libc + 0x18`,
- `tls_align = 8#64` at `__libc + 0x20`,
- `tls_cnt = 0#64` at `__libc + 0x28`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Generated.CopyTlsV4
open VerifiedLibraries.Musl.V5Helpers

public section

/-- Prefix padding bytes `[mem, td)` (`pad = (Pure.copyTlsPad8 mem).toNat` bytes) preserved by
    `__copy_tls(mem)`. -/
def copyTlsPrefixBs (mem : BitVec 64) (memBs : List (BitVec 8)) : List (BitVec 8) :=
  memBs.take (Pure.copyTlsPad8 mem).toNat

/-- `200`-byte thread-descriptor slice `[td, td + 0xc8)` produced by `__copy_tls(mem)` on the
    zero-`PT_TLS` path (with `td->dtv = mem + (tlsSize - 8#64)` stored at `+0xc0`). -/
def copyTlsTdBs (mem tlsSize : BitVec 64) (memBs : List (BitVec 8)) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice ((memBs.drop (Pure.copyTlsPad8 mem).toNat).take 200) 192
    (leBytes64 (mem + (tlsSize - 8#64)))

/-- Any slice strictly below the `dtv` slot (`off + len ≤ 192`) of `copyTlsTdBs` over a
    zero-initialized `.bss` buffer remains all zeros. -/
theorem copyTlsTdBs_readSlice_zero_of_lt_192 (mem tlsSize : BitVec 64) {n off len : Nat}
    (hn : (Pure.copyTlsPad8 mem).toNat + 200 ≤ n) (hlt : off + len ≤ 192) :
    AtomSep.Pure.readSlice (copyTlsTdBs mem tlsSize (List.replicate n 0#8)) off len =
      List.replicate len 0#8 := by
  unfold copyTlsTdBs
  have hrep : ((List.replicate n 0#8).drop (Pure.copyTlsPad8 mem).toNat).take 200 =
      List.replicate 200 0#8 := by
    rw [List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
  have hw : 192 + (leBytes64 (mem + (tlsSize - 8#64))).length ≤
      (List.replicate 200 0#8).length := by
    rw [AtomSep.Pure.leBytes64_length, List.length_replicate]; decide
  rw [hrep, AtomSep.Pure.readSlice_writeSlice_disjoint hw (Or.inl hlt)]
  unfold AtomSep.Pure.readSlice
  rw [List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]

/-- Trailing bytes `[td + 0xc8, mem + 0x150)` (`336 - pad - 200` bytes, containing the zeroed DTV
    header at `mem + (tlsSize - 8#64)`) after `__copy_tls(mem)`. -/
def copyTlsSuffixBs (mem tlsSize : BitVec 64) (memBs : List (BitVec 8)) : List (BitVec 8) :=
  let pad := (Pure.copyTlsPad8 mem).toNat
  let gap := (tlsSize.toNat - 8) - (pad + 200)
  let r2 := (memBs.drop pad).drop 200
  r2.take gap ++ (leBytes64 0#64 ++ (r2.drop gap).drop 8)

/-- AAPCS64 contract for `__copy_tls(mem)` on the zero-`PT_TLS` static binary state. -/
@[expose] def copyTlsZeroSpec (pl : LinkPlacement) (tlsSize : BitVec 64)
    (memBs : List (BitVec 8)) (libcDq : Dfrac) (libcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0.toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      memBs.length = Pure.builtinTlsBytes ∧
      0xe0 ≤ tlsSize.toNat ∧
      tlsSize.toNat ≤ Pure.builtinTlsBytes ∧
      libcBs.length = libcAtom.size ∧
      AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64 ∧
      AtomSep.Pure.readSlice libcBs 0x18 16 = leBytes64 tlsSize ++ leBytes64 8#64 ∧
      AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64⌝ ∗
    ptsTo rb.x0 .full memBs ∗
    ptsTo (pl.symAddr "__libc") libcDq libcBs
  post := fun rb rb' =>
    let mem := rb.x0
    let pad := (Pure.copyTlsPad8 mem).toNat
    let td := Pure.copyTlsTd8 mem
    ⌜rb'.x0 = td ∧
      td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      (copyTlsPrefixBs mem memBs).length = pad ∧
      (copyTlsTdBs mem tlsSize memBs).length = Pure.pthreadPrefixBytes ∧
      (copyTlsSuffixBs mem tlsSize memBs).length =
        Pure.builtinTlsBytes - pad - Pure.pthreadPrefixBytes⌝ ∗
    ptsTo mem .full (copyTlsPrefixBs mem memBs) ∗
    ptsTo td .full (copyTlsTdBs mem tlsSize memBs) ∗
    ptsTo (td + 0xc8#64) .full (copyTlsSuffixBs mem tlsSize memBs) ∗
    ptsTo (pl.symAddr "__libc") libcDq libcBs

#derive_abi_frames copyTlsZeroSpec

end

/-! ## 1. Auxiliary Placement Transport (Dead `memcpy` Veneer Elimination) -/

/-- Auxiliary placement folding any veneer at dead offset `0x70` (`bl memcpy`, unreachable when
    `tls_head = 0`) into `symAddr "memcpy"`, discharging `AtomVeneersLoaded` from `emp` while
    preserving `CodeAtomLoaded copy_tlsAtom`, `atomAddr`, and `symAddr "__libc"`. -/
private def stripCopyTlsVeneer (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    veneerAt := fun _ _ => none
    symAddr := fun name =>
      if name == "memcpy" then
        (pl.veneerAt copy_tlsAtom.id 0x70).getD (pl.symAddr name)
      else pl.symAddr name }

private theorem copy_tlsAtom_relocs_eq :
    copy_tlsAtom.relocs =
      [{ offset := 0x14, kind := .adrpHi21, target := .sym "__libc" false, addend := 16 },
       { offset := 0x18, kind := .addLo12, target := .sym "__libc" false, addend := 16 },
       { offset := 0x70, kind := .call26, target := .sym "memcpy" false, addend := 0 },
       { offset := 0x7c, kind := .adrpHi21, target := .sym "__libc" false, addend := 40 },
       { offset := 0x80, kind := .ldst64Lo12, target := .sym "__libc" false, addend := 40 }] := by
  decide

private theorem relocSiteAt_copy_tlsAtom (off : Nat) (r : RelocSite)
    (h : relocSiteAt copy_tlsAtom.relocs off = some r) :
    (off = 0x14 ∧ r = { offset := 0x14, kind := .adrpHi21, target := .sym "__libc" false, addend := 16 }) ∨
    (off = 0x18 ∧ r = { offset := 0x18, kind := .addLo12, target := .sym "__libc" false, addend := 16 }) ∨
    (off = 0x70 ∧ r = { offset := 0x70, kind := .call26, target := .sym "memcpy" false, addend := 0 }) ∨
    (off = 0x7c ∧ r = { offset := 0x7c, kind := .adrpHi21, target := .sym "__libc" false, addend := 40 }) ∨
    (off = 0x80 ∧ r = { offset := 0x80, kind := .ldst64Lo12, target := .sym "__libc" false, addend := 40 }) := by
  rw [copy_tlsAtom_relocs_eq] at h
  unfold relocSiteAt at h
  simp only [List.find?_cons, List.find?_nil] at h
  split at h
  · rename_i hEq; left; exact ⟨(by simpa using hEq : (0x14 : Nat) = off).symm, (Option.some.inj h).symm⟩
  · split at h
    · rename_i hEq; right; left; exact ⟨(by simpa using hEq : (0x18 : Nat) = off).symm, (Option.some.inj h).symm⟩
    · split at h
      · rename_i hEq; right; right; left; exact ⟨(by simpa using hEq : (0x70 : Nat) = off).symm, (Option.some.inj h).symm⟩
      · split at h
        · rename_i hEq; right; right; right; left; exact ⟨(by simpa using hEq : (0x7c : Nat) = off).symm, (Option.some.inj h).symm⟩
        · split at h
          · rename_i hEq; right; right; right; right; exact ⟨(by simpa using hEq : (0x80 : Nat) = off).symm, (Option.some.inj h).symm⟩
          · cases h

private theorem singleRelocRealizesWord_stripCopyTlsVeneer
    (pl : LinkPlacement) (pc : BitVec 64) (off : Nat) (w0 wElf : BitVec 32) (r : RelocSite)
    (h : relocSiteAt copy_tlsAtom.relocs off = some r) :
    singleRelocRealizesWord copy_tlsAtom.id (stripCopyTlsVeneer pl) pc off w0 wElf r =
    singleRelocRealizesWord copy_tlsAtom.id pl pc off w0 wElf r := by
  rcases relocSiteAt_copy_tlsAtom off r h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [singleRelocRealizesWord, stripCopyTlsVeneer, LinkPlacement.isUndefWeakTarget,
      LinkPlacement.resolveTarget, LinkPlacement.targetBase]

private theorem relaxable_copy_tlsAtom_stripCopyTlsVeneer (pl : LinkPlacement) (off : Nat) :
    (∀ rd r1, relaxableAdrpAddAt copy_tlsAtom off = some (rd, r1) →
      (stripCopyTlsVeneer pl).resolveTarget r1.target r1.addend = pl.resolveTarget r1.target r1.addend) ∧
    relaxableGotPairAt copy_tlsAtom off = none ∧
    relaxableTlsIePairAt copy_tlsAtom off = none := by
  refine ⟨?_, ?_, ?_⟩
  · intro rd r1 h
    unfold relaxableAdrpAddAt at h
    cases hr : relocSiteAt copy_tlsAtom.relocs off with
    | none => simp [hr] at h
    | some r =>
      rw [hr] at h
      rcases relocSiteAt_copy_tlsAtom off r hr with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hr2 : relocSiteAt copy_tlsAtom.relocs (0x14 + 4) with
        | none => simp [hr2] at h
        | some r2 =>
          rw [hr2] at h
          rcases relocSiteAt_copy_tlsAtom (0x14 + 4) r2 hr2 with
            ⟨hO, _⟩ | ⟨_, rfl⟩ | ⟨hO, _⟩ | ⟨hO, _⟩ | ⟨hO, _⟩ <;> try omega
          cases h
          simp [stripCopyTlsVeneer, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      · simp at h
      · simp at h
      · cases hr2 : relocSiteAt copy_tlsAtom.relocs (0x7c + 4) with
        | none => simp [hr2] at h
        | some r2 =>
          rw [hr2] at h
          rcases relocSiteAt_copy_tlsAtom (0x7c + 4) r2 hr2 with
            ⟨hO, _⟩ | ⟨hO, _⟩ | ⟨hO, _⟩ | ⟨hO, _⟩ | ⟨_, rfl⟩ <;> try omega
          simp at h
      · simp at h
  · unfold relaxableGotPairAt
    cases hr : relocSiteAt copy_tlsAtom.relocs off with
    | none => rfl
    | some r =>
      rcases relocSiteAt_copy_tlsAtom off r hr with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · unfold relaxableTlsIePairAt
    cases hr : relocSiteAt copy_tlsAtom.relocs off with
    | none => rfl
    | some r =>
      rcases relocSiteAt_copy_tlsAtom off r hr with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem codeAtomRealizesWords_stripCopyTlsVeneer
    (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords copy_tlsAtom (stripCopyTlsVeneer pl) base n off atomRest sliceRest =
      codeAtomRealizesWords copy_tlsAtom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    unfold codeAtomRealizesWords
    cases h : relocSiteAt copy_tlsAtom.relocs off with
    | none => rfl
    | some r => exact singleRelocRealizesWord_stripCopyTlsVeneer pl _ off _ _ r h
  | k + 2, off, atomRest, sliceRest => by
    unfold codeAtomRealizesWords
    obtain ⟨hAdrp, hGot, hTls⟩ := relaxable_copy_tlsAtom_stripCopyTlsVeneer pl off
    cases hA : relaxableAdrpAddAt copy_tlsAtom off with
    | some pair =>
      rcases pair with ⟨rd, r1⟩
      dsimp only []
      rw [hAdrp rd r1 hA,
        codeAtomRealizesWords_stripCopyTlsVeneer pl base k (off + 8)
          (atomRest.drop 8) (sliceRest.drop 8)]
    | none =>
      rw [hGot, hTls]
      dsimp only []
      have hRec := codeAtomRealizesWords_stripCopyTlsVeneer pl base (k + 1) (off + 4)
        (atomRest.drop 4) (sliceRest.drop 4)
      cases h : relocSiteAt copy_tlsAtom.relocs off with
      | none => dsimp only []; rw [hRec]
      | some r =>
        dsimp only []
        rw [singleRelocRealizesWord_stripCopyTlsVeneer pl _ off _ _ r h, hRec]

private theorem codeAtomLoaded_stripCopyTlsVeneer (pl : LinkPlacement) :
    CodeAtomLoaded copy_tlsAtom pl ⊢ CodeAtomLoaded copy_tlsAtom (stripCopyTlsVeneer pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => Entails.trans ?_ (sepExists_intro _ slice)
  have hReal : codeAtomRealizesSlice copy_tlsAtom (stripCopyTlsVeneer pl) slice =
      codeAtomRealizesSlice copy_tlsAtom pl slice := by
    unfold codeAtomRealizesSlice
    have hW := codeAtomRealizesWords_stripCopyTlsVeneer pl (pl.atomAddr copy_tlsAtom.id)
      (copy_tlsAtom.bytes.length / 4) 0 copy_tlsAtom.bytes slice
    change (_ && codeAtomRealizesWords copy_tlsAtom (stripCopyTlsVeneer pl)
      (pl.atomAddr copy_tlsAtom.id) (copy_tlsAtom.bytes.length / 4) 0 copy_tlsAtom.bytes slice) = _
    rw [hW]; rfl
  rw [hReal]; exact Entails.refl _

/-! ## 2. Pure Byte-Slice & Address Helpers -/

private theorem decodeLE_w64_leBytes64 (v : BitVec 64) :
    Val.decodeLE .w64 (leBytes64 v) = .int .w64 v := by
  have hEnc : Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := rfl
  rw [← hEnc]; exact Val.decodeLE_encodeLE .w64 rfl

private theorem readSlice_16_lo {bs : List (BitVec 8)} {off : Nat} {a b : BitVec 64}
    (h : AtomSep.Pure.readSlice bs off 16 = leBytes64 a ++ leBytes64 b) :
    AtomSep.Pure.readSlice bs off 8 = leBytes64 a := by
  unfold AtomSep.Pure.readSlice at h ⊢
  have h1 := congrArg (List.take 8) h
  rw [List.take_take, Nat.min_eq_left (by decide : 8 ≤ 16),
    List.take_append_of_le_length (by rw [length_leBytes64]; decide),
    List.take_of_length_le (l := leBytes64 a) (by rw [length_leBytes64]; decide)] at h1
  exact h1

private theorem readSlice_16_hi {bs : List (BitVec 8)} {off : Nat} {a b : BitVec 64}
    (h : AtomSep.Pure.readSlice bs off 16 = leBytes64 a ++ leBytes64 b) :
    AtomSep.Pure.readSlice bs (off + 8) 8 = leBytes64 b := by
  unfold AtomSep.Pure.readSlice at h ⊢
  have h1 := congrArg (List.drop 8) h
  have hDropA : (leBytes64 a).drop 8 = [] :=
    List.drop_eq_nil_of_le (by rw [length_leBytes64]; decide)
  rw [List.drop_take, List.drop_drop, List.drop_append, length_leBytes64, hDropA] at h1
  simpa using h1

private theorem copyTls_dtv_bv (mem tlsSize : BitVec 64) (hlo : 0xe0 ≤ tlsSize.toNat) :
    mem + (tlsSize - 8#64) = mem + BitVec.ofNat 64 (tlsSize.toNat - 8) := by
  have hlt := tlsSize.isLt
  have hsub_lt : tlsSize.toNat - 8 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt
  have hsub : tlsSize - 8#64 = BitVec.ofNat 64 (tlsSize.toNat - 8) := by
    apply BitVec.eq_of_toNat_eq
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h8]; omega), h8,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub_lt]
  rw [hsub]

private theorem copyTls_td_c0_bv (mem : BitVec 64) :
    Pure.copyTlsTd8 mem + 0xc0#64 = mem + BitVec.ofNat 64 ((Pure.copyTlsPad8 mem).toNat + 192) := by
  have htd : mem + BitVec.ofNat 64 (Pure.copyTlsPad8 mem).toNat = Pure.copyTlsTd8 mem := by
    unfold Pure.copyTlsTd8; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← htd, BitVec.add_assoc, show (0xc0#64 : BitVec 64) = BitVec.ofNat 64 192 from rfl,
    ← BitVec.ofNat_add]

private theorem updateBytes_length {bs patch : List (BitVec 8)} {off : Nat}
    (hbnd : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  unfold updateBytes
  rw [List.length_append, List.length_append, List.length_take_of_le (by omega), List.length_drop]
  omega

/-- Two disjoint 8-byte `updateBytes` updates to `memBs` (at `tlsSize - 8` and `pad + 192`)
    decompose into `copyTlsPrefixBs ++ copyTlsTdBs ++ copyTlsSuffixBs`. -/
private theorem copyTls_double_update_eq (mem tlsSize : BitVec 64) (memBs : List (BitVec 8))
    (hmem_len : memBs.length = Pure.builtinTlsBytes)
    (htls_lo : 0xe0 ≤ tlsSize.toNat) (htls_hi : tlsSize.toNat ≤ Pure.builtinTlsBytes) :
    let pad := (Pure.copyTlsPad8 mem).toNat
    let dtv := mem + (tlsSize - 8#64)
    updateBytes (updateBytes memBs (tlsSize.toNat - 8) (leBytes64 0#64))
        (pad + 192) (leBytes64 dtv) =
      copyTlsPrefixBs mem memBs ++ copyTlsTdBs mem tlsSize memBs ++ copyTlsSuffixBs mem tlsSize memBs := by
  have h336 : Pure.builtinTlsBytes = 336 := rfl
  have hpad : (Pure.copyTlsPad8 mem).toNat < 8 := Pure.copyTlsPad8_toNat_lt mem
  let pad := (Pure.copyTlsPad8 mem).toNat
  let dtvOff := tlsSize.toNat - 8
  let gap := dtvOff - (pad + 200)
  let b0 := leBytes64 0#64
  let bd := leBytes64 (mem + (tlsSize - 8#64))
  have hb0 : b0.length = 8 := length_leBytes64 _
  have hbd : bd.length = 8 := length_leBytes64 _
  have h1 : (memBs.take dtvOff).length = dtvOff := List.length_take_of_le (by omega)
  have h2 : (memBs.take pad).length = pad := List.length_take_of_le (by omega)
  have h3 : ((memBs.drop pad).take 200).length = 200 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hMid : memBs.take (pad + 192) = memBs.take pad ++ (memBs.drop pad).take 192 := by
    rw [← List.take_append_drop pad (memBs.take (pad + 192)),
      List.take_take, Nat.min_eq_left (by omega),
      List.drop_take, show pad + 192 - pad = 192 by omega]
  have hTake1 : (updateBytes memBs dtvOff b0).take (pad + 192) =
      memBs.take pad ++ (memBs.drop pad).take 192 := by
    unfold updateBytes
    rw [List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_take, Nat.min_eq_left (by omega), hMid]
  have hDrop1 : (updateBytes memBs dtvOff b0).drop (pad + 200) =
      ((memBs.drop pad).drop 200).take gap ++ (b0 ++ (((memBs.drop pad).drop 200).drop gap).drop 8) := by
    unfold updateBytes
    rw [hb0, List.append_assoc, List.drop_append, h1,
      show pad + 200 - dtvOff = 0 by omega, List.drop_zero,
      List.drop_take, List.drop_drop, List.drop_drop, List.drop_drop,
      show pad + 200 = 200 + pad by omega,
      show dtvOff - (200 + pad) = gap by omega,
      show 200 + pad + (gap + 8) = dtvOff + 8 by omega]
  have hTdTail : (((memBs.drop pad).take 200).drop (192 + 8)) = [] := by
    rw [List.drop_eq_nil_of_le (by rw [h3]; omega)]
  unfold updateBytes copyTlsPrefixBs copyTlsTdBs copyTlsSuffixBs AtomSep.Pure.writeSlice
  rw [hbd, hTdTail, List.append_nil, List.take_take, Nat.min_eq_left (by omega : 192 ≤ 200)]
  change (updateBytes memBs dtvOff b0).take (pad + 192) ++ bd ++
      (updateBytes memBs dtvOff b0).drop (pad + 192 + 8) = _
  rw [hTake1, show pad + 192 + 8 = pad + 200 by omega, hDrop1]
  simp only [List.append_assoc, pad, dtvOff, gap, b0, bd]

private theorem ptsTo_split3_copyTls_post (mem tlsSize : BitVec 64) (memBs : List (BitVec 8))
    (hmem_len : memBs.length = Pure.builtinTlsBytes)
    (htls_lo : 0xe0 ≤ tlsSize.toNat) (htls_hi : tlsSize.toNat ≤ Pure.builtinTlsBytes) :
    ptsTo mem .full
        (copyTlsPrefixBs mem memBs ++ copyTlsTdBs mem tlsSize memBs ++ copyTlsSuffixBs mem tlsSize memBs) =
      (ptsTo mem .full (copyTlsPrefixBs mem memBs) ∗
        ptsTo (Pure.copyTlsTd8 mem) .full (copyTlsTdBs mem tlsSize memBs) ∗
        ptsTo (Pure.copyTlsTd8 mem + 0xc8#64) .full (copyTlsSuffixBs mem tlsSize memBs)) := by
  have h336 : Pure.builtinTlsBytes = 336 := rfl
  have hpad : (Pure.copyTlsPad8 mem).toNat < 8 := Pure.copyTlsPad8_toNat_lt mem
  let pad := (Pure.copyTlsPad8 mem).toNat
  have htd : mem + BitVec.ofNat 64 pad = Pure.copyTlsTd8 mem := by
    unfold Pure.copyTlsTd8; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hPreLen : (copyTlsPrefixBs mem memBs).length = pad := List.length_take_of_le (by omega)
  have hTd0Len : ((memBs.drop pad).take 200).length = 200 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hTdLen : (copyTlsTdBs mem tlsSize memBs).length = 200 := by
    unfold copyTlsTdBs
    rw [AtomSep.Pure.writeSlice_length (by rw [hTd0Len, length_leBytes64]; decide)]; exact hTd0Len
  have hSufLen : (copyTlsSuffixBs mem tlsSize memBs).length = 336 - pad - 200 := by
    unfold copyTlsSuffixBs
    rw [List.length_append, List.length_append, length_leBytes64,
      List.length_take_of_le (by rw [List.length_drop, List.length_drop]; omega),
      List.length_drop, List.length_drop, List.length_drop, List.length_drop]; omega
  rw [List.append_assoc,
    ptsTo_append (by rw [hPreLen, List.length_append, hTdLen, hSufLen]; omega),
    hPreLen, htd,
    ptsTo_append (by rw [hTdLen, hSufLen]; omega), hTdLen]

/-! ## 3. ProofLib V5 Tier 1 (`BufReaches`) Proof of `copy_tlsAtom` -/

private def copyTlsV4Spec (pl : LinkPlacement) (tlsSize : BitVec 64)
    (memBs : List (BitVec 8)) (libcDq : Dfrac) (libcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args => match args with
    | [.int .w64 mem] =>
      ⌜mem.toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
        memBs.length = Pure.builtinTlsBytes ∧
        0xe0 ≤ tlsSize.toNat ∧
        tlsSize.toNat ≤ Pure.builtinTlsBytes ∧
        libcBs.length = libcAtom.size ∧
        AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64 ∧
        AtomSep.Pure.readSlice libcBs 0x18 16 = leBytes64 tlsSize ++ leBytes64 8#64 ∧
        AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64⌝ ∗
      ptsTo mem .full memBs ∗
      ptsTo (pl.symAddr "__libc") libcDq libcBs
    | _ => ⌜False⌝
  post := fun args rets => match args, rets with
    | [.int .w64 mem], [.int .w64 ret0] =>
      let pad := (Pure.copyTlsPad8 mem).toNat
      let td := Pure.copyTlsTd8 mem
      ⌜ret0 = td ∧
        td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
        (copyTlsPrefixBs mem memBs).length = pad ∧
        (copyTlsTdBs mem tlsSize memBs).length = Pure.pthreadPrefixBytes ∧
        (copyTlsSuffixBs mem tlsSize memBs).length =
          Pure.builtinTlsBytes - pad - Pure.pthreadPrefixBytes⌝ ∗
      ptsTo mem .full (copyTlsPrefixBs mem memBs) ∗
      ptsTo td .full (copyTlsTdBs mem tlsSize memBs) ∗
      ptsTo (td + 0xc8#64) .full (copyTlsSuffixBs mem tlsSize memBs) ∗
      ptsTo (pl.symAddr "__libc") libcDq libcBs
    | _, _ => ⌜False⌝

private theorem copyTls_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (mem libc tlsSize : BitVec 64) (memBs : List (BitVec 8))
    (libcDq : Dfrac) (libcBs : List (BitVec 8))
    (hSym0 : symAddr 0 = libc + 16#64)
    (hmem_len : memBs.length = Pure.builtinTlsBytes)
    (htls_lo : 0xe0 ≤ tlsSize.toNat) (htls_hi : tlsSize.toNat ≤ Pure.builtinTlsBytes)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc16 : AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64)
    (hlibc24 : AtomSep.Pure.readSlice libcBs 0x18 16 = leBytes64 tlsSize ++ leBytes64 8#64)
    (hlibc40 : AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64) :
    let m₀ : BufMem := [.init mem .full memBs, .init libc libcDq libcBs]
    let memBs' :=
      updateBytes (updateBytes memBs (tlsSize.toNat - 8) (leBytes64 0#64))
        ((Pure.copyTlsPad8 mem).toNat + 192) (leBytes64 (mem + (tlsSize - 8#64)))
    let m₁ : BufMem := [.init mem .full memBs', .init libc libcDq libcBs]
    BufReaches (promoteFn copyTls_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 (Pure.copyTlsTd8 mem)] nrs) ∧ m' = m₁)
      0 [.int .w64 mem] (initRegs Mem2RegPlan.empty) m₀ := by
  intro m₀ memBs' m₁
  have h336 : Pure.builtinTlsBytes = 336 := rfl
  have hlibc_len' : libcBs.length = 104 := hlibc_len
  have hpad : (Pure.copyTlsPad8 mem).toNat < 8 := Pure.copyTlsPad8_toNat_lt mem
  have hlibc24_lo := readSlice_16_lo hlibc24
  have hlibc32_hi := readSlice_16_hi hlibc24
  have hRead : ∀ (off : Nat) (v : BitVec 64),
      off + 8 ≤ 104 → AtomSep.Pure.readSlice libcBs off 8 = leBytes64 v →
      (BufCell.init libc libcDq libcBs).read (libc + BitVec.ofNat 64 off) .w64 =
        some (.int .w64 v) := fun off v hOff hSl => by
    rw [BufCell.read_init_at libc libcDq libcBs off .w64 (by omega) (by dsimp [MemW.bytes]; omega)]
    change some (Val.decodeLE .w64 (AtomSep.Pure.readSlice libcBs off 8)) = _
    rw [hSl, decodeLE_w64_leBytes64]
  -- Block 0: load `__libc.{tls_size, tls_align, tls_cnt, tls_head}` and branch to Block 4
  buf_enter
  buf_pure 4
  buf_load 1
  · rw [hSym0, BitVec.add_assoc]
    exact hRead 24 tlsSize (by omega) hlibc24_lo
  buf_pure 2
  buf_load 1
  · rw [hSym0, BitVec.add_assoc]
    exact hRead 32 8#64 (by omega) hlibc32_hi
  buf_pure 2
  buf_load 1
  · rw [hSym0, BitVec.add_assoc]
    exact hRead 40 0#64 (by omega) hlibc40
  buf_load 1
  · rw [hSym0]
    exact hRead 16 0#64 (by omega) hlibc16
  buf_pure
  buf_branch
  · -- Block 4: store `0` at `dtv`, store `dtv` at `td + 0xc0`, return `td`
    have hdtv_eq :
        (mem + tlsSize) + (~~~(0#64 : BitVec 64) <<< 3) = mem + (tlsSize - 8#64) := by
      rw [show (~~~(0#64 : BitVec 64) <<< 3) = -8#64 by decide,
        BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
    have htd_eq :
        mem + (7#64 &&& (0xffffffffffffff38#64 - mem)) = Pure.copyTlsTd8 mem := by
      rw [show (0xffffffffffffff38#64 : BitVec 64) = -0xc8#64 from rfl, BitVec.and_comm]; rfl
    rw [hdtv_eq, htd_eq]
    buf_enter
    buf_store 0
    · rw [copyTls_dtv_bv mem tlsSize htls_lo]
      exact BufCell.write_init_at mem memBs (tlsSize.toNat - 8) .w64 (.int .w64 0#64)
        (by omega) (by dsimp [MemW.bytes]; omega)
    buf_pure
    buf_store 0
    · rw [copyTls_td_c0_bv mem]
      have hLen1 : (updateBytes memBs (tlsSize.toNat - 8) (Val.encodeLE .w64 (.int .w64 0#64))).length =
          memBs.length := updateBytes_length (by change tlsSize.toNat - 8 + (leBytes64 0#64).length ≤ _; rw [length_leBytes64]; omega)
      exact BufCell.write_init_at mem _ ((Pure.copyTlsPad8 mem).toNat + 192) .w64
        (.int .w64 (mem + (tlsSize - 8#64))) (by omega) (by dsimp [MemW.bytes]; omega)
    buf_pure
    exact ⟨⟨[], rfl⟩, rfl⟩
  · rename_i hF; simp at hF

public section

/-- General `copy_tlsAtom` zero-`PT_TLS` contract parameterized over any persistent context `ctx`. -/
theorem copy_tls_zero_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (tlsSize : BitVec 64) (memBs : List (BitVec 8))
    (libcDq : Dfrac) (libcBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl) :
    AbiCallOk onExit (pl.atomAddr copy_tlsAtom.id) ctx
      (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs) := by
  let pl' := stripCopyTlsVeneer pl
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun
        | 0 => pl.symAddr "__libc" + 16#64
        | 2 => pl.symAddr "__libc"
        | _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := copyTls_ccTable }
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr copy_tlsAtom.id) ctx envCtx
      copyTls_cc 64 .sysv copyTls_l2 :=
    copyTls_lowerSound onExit pl' ctx envCtx
      (Entails.trans hcode (codeAtomLoaded_stripCopyTlsVeneer pl))
      (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers fun _ => rfl))
      (fun _ _ _ _ _ _ _ hFalse => False.elim hFalse)
      (by
        intro desc hMem
        simp only [copyTls_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        subst hMem
        simp [envCtx, pl', stripCopyTlsVeneer, LinkPlacement.resolveTarget, LinkPlacement.targetBase])
      (by
        intro desc hMem
        simp only [copyTls_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        subst hMem
        simp [envCtx, pl', stripCopyTlsVeneer, LinkPlacement.resolveTarget, LinkPlacement.targetBase])
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty _) rfl (Nat.le_refl 64) hLower
    (copyTlsV4Spec pl tlsSize memBs libcDq libcBs)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun args ab => ?_
  dsimp only [copyTlsV4Spec]
  split
  · rename_i mem
    refine pure_sepConj_elim_left fun ⟨hmb, hml, hlo, hhi, hll, h16, h24, h40⟩ => ?_
    have h336 : Pure.builtinTlsBytes = 336 := rfl
    have hc8 : Pure.pthreadPrefixBytes = 200 := rfl
    have ⟨hpad_lt, htd_toNat, htd_end_le, _, _⟩ := Pure.copyTls_builtin_bounds hmb
    let libc := pl.symAddr "__libc"
    let m₀ : BufMem := [.init mem .full memBs, .init libc libcDq libcBs]
    let memBs' :=
      updateBytes (updateBytes memBs (tlsSize.toNat - 8) (leBytes64 0#64))
        ((Pure.copyTlsPad8 mem).toNat + 192) (leBytes64 (mem + (tlsSize - 8#64)))
    let m₁ : BufMem := [.init mem .full memBs', .init libc libcDq libcBs]
    refine bufWitness_intro (m₀ := m₀) (m₁ := m₁) (F := emp)
      (rets := [.int .w64 (Pure.copyTlsTd8 mem)])
      (copyTls_bufReaches envCtx.symAddr ab mem libc tlsSize memBs libcDq libcBs
        rfl hml hlo hhi hll h16 h24 h40)
      (by simp only [m₀, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      ?_
    simp only [m₁, interpBufMem_arm64_init, interpBufMem_arm64_nil]
    have hEqBs : memBs' =
        copyTlsPrefixBs mem memBs ++ copyTlsTdBs mem tlsSize memBs ++ copyTlsSuffixBs mem tlsSize memBs :=
      copyTls_double_update_eq mem tlsSize memBs hml hlo hhi
    rw [hEqBs, ptsTo_split3_copyTls_post mem tlsSize memBs hml hlo hhi]
    have hTd0Len : ((memBs.drop (Pure.copyTlsPad8 mem).toNat).take 200).length = 200 :=
      List.length_take_of_le (by rw [List.length_drop]; omega)
    refine pure_sepConj_intro_left ⟨trivial, by omega, ?_, ?_, ?_⟩ (by sep_perm)
    · unfold copyTlsPrefixBs; exact List.length_take_of_le (by omega)
    · unfold copyTlsTdBs
      rw [AtomSep.Pure.writeSlice_length (by rw [hTd0Len, length_leBytes64]; decide), hc8]; exact hTd0Len
    · unfold copyTlsSuffixBs
      rw [List.length_append, List.length_append, length_leBytes64,
        List.length_take_of_le (by rw [List.length_drop, List.length_drop]; omega),
        List.length_drop, List.length_drop, List.length_drop, List.length_drop]; omega
  · exact pure_elim False.elim

/-- Concrete `copy_tlsAtom` zero-`PT_TLS` contract. -/
theorem copy_tls_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tlsSize : BitVec 64) (memBs : List (BitVec 8))
    (libcDq : Dfrac) (libcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr copy_tlsAtom.id)
      (CodeAtomLoaded copy_tlsAtom pl)
      (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs) :=
  copy_tls_zero_ok_of_ctx onExit pl (CodeAtomLoaded copy_tlsAtom pl)
    tlsSize memBs libcDq libcBs (Entails.refl _)

@[fn_spec "__copy_tls"]
theorem copy_tls_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tlsSize : BitVec 64) (memBs : List (BitVec 8))
    (libcDq : Dfrac) (libcBs : List (BitVec 8))
    (hsym : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id) :
    AbiCallOk onExit (pl.symAddr "__copy_tls")
      (CodeAtomLoaded copy_tlsAtom pl)
      (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs) := by
  rw [hsym]
  exact copy_tls_zero_atom_ok onExit pl tlsSize memBs libcDq libcBs

end

end VerifiedLibraries.Musl
