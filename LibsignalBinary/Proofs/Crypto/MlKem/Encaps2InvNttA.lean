/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P5Loop -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2DeserMul
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep

/-!
# Phases `P6` & `P7`: InvNTT Layers 1 (`len = 2`) & 2 (`len = 4`) (`+0x0f5c .. +0x1078`) (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttA`)

Steps the two 16-iteration NEON InvNTT loops (`P6` `+0x0f5c..+0x0ff8` and `P7` `+0x0ff8..+0x1078`)
using `InvNtt.invNttLayer2VecPair` and `InvNtt.invNttLayer4VecPair`, advancing `dot` to
`s2 := (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1` at `+0x1078`
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttA

open Arm64 (word32OfBytesLE word64OfBytesLE word128OfBytesLE leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp SepPersistent Entails MachineRegs Reaches emp
  ptsTo ptsTo_append ptsToUninit regsOwn StackBelow sepConj_mono_left)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom)
open CryptoGames.MLKEM (Poly16 byteDecodeRaw bytesToPoly16 decodeAndDecompress
  neonPolyNttMul16 neonBarrettReduce16 neonMontgomeryReduce16 neonMontgomeryMul16
  neonInvNttStage16 zetasTimesMontgomeryR)
open LibsignalBinary.Generated.Crypto (cst16_off3b70Atom cst16_off3b80Atom cst16_off3b90Atom
  cst16_off3ba0Atom cst16_off3b90AtomId cst16_off3ba0AtomId
  lanon_20fd3809e27370e8d94213001821c248_0Atom lanon_20fd3809e27370e8d94213001821c248_0AtomId)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane16 pack8x16 pack2x64 lane64
  dup8x16 ext_lane16 lane16_pack8x16 lane16_dup8x16 PolyVec128 lane16_polyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdAdd8h simdSub8h simdMul8h
  simdMla8h simdSqdmulh8h simdSshr8h simdTbl16b simdTrn1_4s simdTrn2_4s
  lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h lane16_simdSqdmulh8h lane16_simdSshr8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt montgomery_precomp_mul)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (foldl_range_stepK butterflyStage
  butterflyStage_size butterflyStage_getD simdMontMul8h lane16_simdMontMul8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (simdBarrett8h simdBarrett8h_eq_mla
  invNttLayer2VecPair lane16_invNttLayer2VecPair invNttLayer4VecPair lane16_invNttLayer4VecPair)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl
  codeAtomLoaded_subslice_noRelocs simdZip1_2d simdZip2_2d lane16_mapSimdLanes)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (cst3b90Vec cst3ba0Vec pairSlots
  pairSlots_congr pairSlots_eq_ptsTo poly16ToBytes poly16ToBytes_length bytesToPoly16_poly16ToBytes
  ptsTo512_eq_pairSlots16 zetas_atom_length layer1_tbl_zeta_eq layer2_tbl_zeta_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue (encaps2Atom encaps2_bytes_len bind_regs2
  drop_pers calleeSaveFrame with_roData_ptsTo with_subAtom pairSlots32 pairSlots32_eq_pairSlots
  pairSlots32_congr)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P5Loop (polyPairFn)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2DeserMul (step_encaps2_p0_p5)

/-! ## 1. Sub-Atoms `segP6` / `segP7` & Pure Stage-Equivalence Lemmas -/

@[expose] def segP6 : CodeAtom := subAtom 10 (slice_sub_atom% encaps2Atom 0x0f88 0x0070)
@[expose] def segP7 : CodeAtom := subAtom 11 (slice_sub_atom% encaps2Atom 0x1020 0x0058)
private def p6SetupBytes : List (BitVec 8) := slice_sub_atom% encaps2Atom 0x0f5c 0x002c
private def p7SetupBytes : List (BitVec 8) := slice_sub_atom% encaps2Atom 0x0ff8 0x0028
private def p6SetupRelocs : List AtomSep.ObjLink.RelocSite := [
  { offset := 0x00, kind := .adrpHi21, target := .atom cst16_off3b90AtomId 0, addend := 0 },
  { offset := 0x08, kind := .adrpHi21, target := .atom lanon_20fd3809e27370e8d94213001821c248_0AtomId 0, addend := 248 },
  { offset := 0x0c, kind := .addLo12, target := .atom lanon_20fd3809e27370e8d94213001821c248_0AtomId 0, addend := 248 },
  { offset := 0x10, kind := .ldst128Lo12, target := .atom cst16_off3b90AtomId 0, addend := 0 }
]
private def p7SetupRelocs : List AtomSep.ObjLink.RelocSite := [
  { offset := 0x08, kind := .adrpHi21, target := .atom cst16_off3ba0AtomId 0, addend := 0 },
  { offset := 0x14, kind := .ldst128Lo12, target := .atom cst16_off3ba0AtomId 0, addend := 0 },
  { offset := 0x1c, kind := .adrpHi21, target := .atom lanon_20fd3809e27370e8d94213001821c248_0AtomId 0, addend := 124 },
  { offset := 0x20, kind := .addLo12, target := .atom lanon_20fd3809e27370e8d94213001821c248_0AtomId 0, addend := 124 }
]
private def p6SetupSubAtom : CodeAtom := Decaps768SubReloc.subAtomRel 901 p6SetupBytes p6SetupRelocs
private def p7SetupSubAtom : CodeAtom := Decaps768SubReloc.subAtomRel 902 p7SetupBytes p7SetupRelocs

private noncomputable def fastMatchAll : List (List (BitVec 8)) → List (BitVec 8) → Bool
  | [], _ => true
  | s :: ss, rest =>
    match AtomSep.Process.fastMatchBytes s rest with
    | none => false
    | some rem => fastMatchAll ss rem

private theorem fastMatchAll_sound :
    ∀ (ss : List (List (BitVec 8))) (rest : List (BitVec 8)),
      fastMatchAll ss rest = true → ∃ tail, rest = ss.flatten ++ tail
  | [], rest, _ => ⟨rest, rfl⟩
  | s :: ss, rest, h => by
    unfold fastMatchAll at h
    cases hm : AtomSep.Process.fastMatchBytes s rest with
    | none => rw [hm] at h; cases h
    | some rem =>
      rw [hm] at h
      have hs := AtomSep.Process.fastMatchBytes_sound s hm
      rcases fastMatchAll_sound ss rem h with ⟨tail, ht⟩
      exact ⟨tail, by rw [hs, ht, List.flatten_cons, List.append_assoc]⟩

private theorem p67_all_slices :
    p6SetupBytes = (encaps2Atom.bytes.drop 0x0f5c).take 0x002c ∧
    segP6.bytes = (encaps2Atom.bytes.drop 0x0f88).take 0x0070 ∧
    p7SetupBytes = (encaps2Atom.bytes.drop 0x0ff8).take 0x0028 ∧
    segP7.bytes = (encaps2Atom.bytes.drop 0x1020).take 0x0058 := by
  have hm : fastMatchAll [p6SetupBytes, segP6.bytes, p7SetupBytes, segP7.bytes]
      (AtomSep.Process.fastDropBytes 0x0f5c encaps2Atom.bytes) = true := rfl
  rcases fastMatchAll_sound _ _ hm with ⟨tail, htail⟩
  rw [AtomSep.Process.fastDropBytes_eq_drop] at htail
  have step : ∀ {s rest : List (BitVec 8)} {off len : Nat},
      encaps2Atom.bytes.drop off = s ++ rest →
      AtomSep.Process.fastLenBytes s = len →
      s = (encaps2Atom.bytes.drop off).take len ∧
      encaps2Atom.bytes.drop (off + len) = rest := by
    intro s rest off len h hlen
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    refine ⟨by rw [h, ← hlen, List.take_left], ?_⟩
    rw [← List.drop_drop, h, ← hlen, List.drop_left]
  simp only [List.flatten_cons, List.flatten_nil, List.nil_append, List.append_assoc] at htail
  obtain ⟨h0, r0⟩ := step htail (len := 0x002c) rfl
  obtain ⟨h1, r1⟩ := step r0 (len := 0x0070) rfl
  obtain ⟨h2, r2⟩ := step r1 (len := 0x0028) rfl
  obtain ⟨h3, _⟩ := step r2 (len := 0x0058) rfl
  exact ⟨h0, h1, h2, h3⟩

private theorem segP6_len : segP6.bytes.length = 0x0070 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
private theorem segP6_norel : segP6.relocs = [] := rfl
private theorem segP6_al : Nat.max segP6.align 4 % 4 = 0 := rfl
private theorem segP7_len : segP7.bytes.length = 0x0058 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
private theorem segP7_norel : segP7.relocs = [] := rfl
private theorem segP7_al : Nat.max segP7.align 4 % 4 = 0 := rfl
private theorem subslice_p6 (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP6 (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x0f88#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0f88) (len := 0x0070) p67_all_slices.2.1 (hbnd := by rw [encaps2_bytes_len]; decide)
private theorem subslice_p7 (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP7 (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1020#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x1020) (len := 0x0058) p67_all_slices.2.2.2 (hbnd := by rw [encaps2_bytes_len]; decide)
private theorem subslice_p6Setup (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded p6SetupSubAtom
        (Decaps768SubReloc.shiftPlSub pl (Decaps768SubReloc.subRelId 901) encaps2Atom.id 0x0f5c) :=
  Decaps768SubReloc.codeAtomLoaded_subslice (idx := 901) (start := 0x0f5c) (len := 0x002c)
    p67_all_slices.1 rfl (by decide) (by decide) (by decide)
    (by rw [encaps2_bytes_len]; omega)
    (by decide) (by decide) (by decide) (by decide)
private theorem subslice_p7Setup (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded p7SetupSubAtom
        (Decaps768SubReloc.shiftPlSub pl (Decaps768SubReloc.subRelId 902) encaps2Atom.id 0x0ff8) :=
  Decaps768SubReloc.codeAtomLoaded_subslice (idx := 902) (start := 0x0ff8) (len := 0x0028)
    p67_all_slices.2.2.1 rfl (by decide) (by decide) (by decide)
    (by rw [encaps2_bytes_len]; omega)
    (by decide) (by decide) (by decide) (by decide)

private theorem neonInvNttStage16_eq_butterfly_pub (len kInit : Nat) (barrettFirst : Bool) (p : Poly16) :
    neonInvNttStage16 len kInit barrettFirst p =
      (butterflyStage len (fun blk a b =>
          let sum := a + b
          let a' := if barrettFirst then neonBarrettReduce16 sum else sum
          let b' := neonMontgomeryMul16 (b - a) (zetasTimesMontgomeryR.getD (kInit - blk) 0#16)
          (a', b')) 0#16 p, kInit - 256 / (2 * len)) := by
  unfold neonInvNttStage16 butterflyStage
  exact foldl_range_stepK (256 / (2 * len)) (fun cur k blk =>
      let start := blk * 2 * len
      (List.range len).foldl (fun arr off =>
          let j := start + off; let a := arr.getD j 0#16; let b := arr.getD (j + len) 0#16
          let sum := a + b
          let a' := if barrettFirst then neonBarrettReduce16 sum else sum
          let b' := neonMontgomeryMul16 (b - a) (zetasTimesMontgomeryR.getD k 0#16)
          (arr.set! j a').set! (j + len) b') cur)
    (· - 1) (kInit - ·) kInit (Nat.sub_zero kInit) (fun b => Nat.sub_sub kInit b 1) p

private theorem neonInvNttStage16_size (len kInit : Nat) (barrettFirst : Bool) {p : Poly16}
    (hp : p.size = 256) (hlen : 0 < len) (hdiv : 2 * len ∣ 256) :
    (neonInvNttStage16 len kInit barrettFirst p).1.size = 256 := by
  rw [neonInvNttStage16_eq_butterfly_pub]; dsimp only; exact butterflyStage_size _ 0#16 hp hlen hdiv

private theorem simdAdd8h_comm (a b : BitVec 128) : simdAdd8h a b = simdAdd8h b a := by
  apply ext_lane16; intro i; simp [lane16_simdAdd8h, BitVec.add_comm]

private theorem simdMontMul8h_precomp (d zVec : BitVec 128) :
    simdSub8h
      (simdSshr8h (simdSqdmulh8h d zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h d (simdMul8h zVec (dup8x16 62209#16))) (dup8x16 3329#16)) 1) =
    simdMontMul8h d zVec := by
  apply ext_lane16; intro i
  simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h,
    lane16_simdMul8h, lane16_dup8x16, lane16_simdMontMul8h,
    neonMontgomeryMul16, neonMontgomeryReduce16, montgomery_precomp_mul]

private theorem p6_chunk_eq_stage16 {p : Poly16} (hp : p.size = 256) {c : Nat} (hc : c < 16) :
    invNttLayer2VecPair (polyPairFn p c).1 (polyPairFn p c).2 (127 - 4 * c) =
      polyPairFn (neonInvNttStage16 2 127 true p).1 c := by
  have hmod0 : (2 * c) % 32 = 2 * c := Nat.mod_eq_of_lt (by omega)
  have hmod1 : (2 * c + 1) % 32 = 2 * c + 1 := Nat.mod_eq_of_lt (by omega)
  dsimp only [polyPairFn]
  rw [neonInvNttStage16_eq_butterfly_pub]
  apply Prod.ext <;> (apply ext_lane16; intro i; dsimp only)
  · conv_rhs => rw [lane16_polyVec128, butterflyStage_getD (len := 2) _ 0#16 hp (by decide) (by decide) (by omega)]
    rw [(lane16_invNttLayer2VecPair (by omega) (by omega) _ _ i).1]
    simp only [lane16_polyVec128, hmod0, ↓reduceIte]
    have hblk : (8 * (2 * c) + i.val) / (2 * 2) = 4 * c + i.val / 4 := by omega
    have hrem : (8 * (2 * c) + i.val) % (2 * 2) = i.val % 4 := by omega
    have hksub : 127 - 4 * c - i.val / 4 = 127 - (4 * c + i.val / 4) := by omega
    rw [hblk, hrem, hksub]
    split <;> [exact congrArg neonBarrettReduce16 (congrArg _ (congrArg (p.getD · 0#16) (by omega)));
               exact congrArg (neonMontgomeryMul16 · _) (congrArg (_ - ·) (congrArg (p.getD · 0#16) (by omega)))]
  · conv_rhs => rw [lane16_polyVec128, butterflyStage_getD (len := 2) _ 0#16 hp (by decide) (by decide) (by omega)]
    rw [(lane16_invNttLayer2VecPair (by omega) (by omega) _ _ i).2]
    simp only [lane16_polyVec128, hmod1, ↓reduceIte]
    have hblk : (8 * (2 * c + 1) + i.val) / (2 * 2) = 4 * c + 2 + i.val / 4 := by omega
    have hrem : (8 * (2 * c + 1) + i.val) % (2 * 2) = i.val % 4 := by omega
    have hksub : 127 - 4 * c - (2 + i.val / 4) = 127 - (4 * c + 2 + i.val / 4) := by omega
    rw [hblk, hrem, hksub]
    split <;> [exact congrArg neonBarrettReduce16 (congrArg _ (congrArg (p.getD · 0#16) (by omega)));
               exact congrArg (neonMontgomeryMul16 · _) (congrArg (_ - ·) (congrArg (p.getD · 0#16) (by omega)))]

private theorem p7_chunk_eq_stage16 {p : Poly16} (hp : p.size = 256) {c : Nat} (hc : c < 16) :
    invNttLayer4VecPair (polyPairFn p c).1 (polyPairFn p c).2 (63 - 2 * c) =
      polyPairFn (neonInvNttStage16 4 63 false p).1 c := by
  have hmod0 : (2 * c) % 32 = 2 * c := Nat.mod_eq_of_lt (by omega)
  have hmod1 : (2 * c + 1) % 32 = 2 * c + 1 := Nat.mod_eq_of_lt (by omega)
  dsimp only [polyPairFn]
  rw [neonInvNttStage16_eq_butterfly_pub]
  apply Prod.ext <;> (apply ext_lane16; intro i; dsimp only)
  · conv_rhs => rw [lane16_polyVec128, butterflyStage_getD (len := 4) _ 0#16 hp (by decide) (by decide) (by omega)]
    rw [(lane16_invNttLayer4VecPair (by omega) (by omega) _ _ i).1]
    simp only [lane16_polyVec128, hmod0, Bool.false_eq_true, ↓reduceIte]
    have hblk : (8 * (2 * c) + i.val) / (2 * 4) = 2 * c := by omega
    have hrem : (8 * (2 * c) + i.val) % (2 * 4) = i.val := by omega
    rw [hblk, hrem]
    split <;> [exact congrArg _ (congrArg (p.getD · 0#16) (by omega));
               exact congrArg (neonMontgomeryMul16 · _) (congrArg (_ - ·) (congrArg (p.getD · 0#16) (by omega)))]
  · conv_rhs => rw [lane16_polyVec128, butterflyStage_getD (len := 4) _ 0#16 hp (by decide) (by decide) (by omega)]
    rw [(lane16_invNttLayer4VecPair (by omega) (by omega) _ _ i).2]
    simp only [lane16_polyVec128, hmod1, Bool.false_eq_true, ↓reduceIte]
    have hblk : (8 * (2 * c + 1) + i.val) / (2 * 4) = 2 * c + 1 := by omega
    have hrem : (8 * (2 * c + 1) + i.val) % (2 * 4) = i.val := by omega
    have hksub : 63 - 2 * c - 1 = 63 - (2 * c + 1) := by omega
    rw [hblk, hrem, hksub]
    split <;> [exact congrArg _ (congrArg (p.getD · 0#16) (by omega));
               exact congrArg (neonMontgomeryMul16 · _) (congrArg (_ - ·) (congrArg (p.getD · 0#16) (by omega)))]

/-! ## 2. Descending `.rodata` Zeta Slots for `P6` (`8`-B) and `P7` (`4`-B) -/

@[expose] def zetasDesc8 (zBase : BitVec 64) : Nat → Nat → SepProp
  | 0, _ => emp
  | n + 1, c =>
    ptsTo (zBase + BitVec.ofNat 64 (248 - 8 * c)) .discarded
      (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (248 - 8 * c) 8) ∗
    zetasDesc8 zBase n (c + 1)

@[expose] def zetasDesc4 (zBase : BitVec 64) : Nat → Nat → SepProp
  | 0, _ => emp
  | n + 1, c =>
    ptsTo (zBase + BitVec.ofNat 64 (124 - 4 * c)) .discarded
      (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (124 - 4 * c) 4) ∗
    zetasDesc4 zBase n (c + 1)

private def zetasAsc (bs : List (BitVec 8)) (zBase : BitVec 64) (start stride : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (zBase + BitVec.ofNat 64 start) .discarded (AtomSep.Pure.readSlice bs start stride) ∗
    zetasAsc bs zBase (start + stride) stride n

private theorem zetas_asc_slots (bs : List (BitVec 8)) (hbs : bs.length = 256)
    (zBase : BitVec 64) (start stride : Nat) :
    ∀ n : Nat, start + stride * n ≤ 256 →
      ptsTo (zBase + BitVec.ofNat 64 start) .discarded
        (AtomSep.Pure.readSlice bs start (stride * n)) =
      zetasAsc bs zBase start stride n := by
  intro n
  induction n generalizing start with
  | zero => intro _; simp [AtomSep.Pure.readSlice, zetasAsc]
  | succ m ih =>
    intro hbnd
    have hmul : stride * (m + 1) = stride + stride * m := by rw [Nat.mul_succ, Nat.add_comm]
    have h256 : 256 ≤ 2 ^ 64 := by decide
    have hle1 : start + stride ≤ bs.length := by
      have : stride + stride * m ≤ 256 := by rw [← hmul]; omega
      omega
    have hle2 : start + stride + stride * m ≤ bs.length := by
      rw [Nat.add_assoc, ← hmul]; omega
    have hsl :
        AtomSep.Pure.readSlice bs start (stride * (m + 1)) =
        AtomSep.Pure.readSlice bs start stride ++
        AtomSep.Pure.readSlice bs (start + stride) (stride * m) := by
      unfold AtomSep.Pure.readSlice
      rw [hmul, ← List.take_append_drop stride ((bs.drop start).take (stride + stride * m)),
          List.take_take, Nat.min_eq_left (Nat.le_add_right stride (stride * m)),
          List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]
    have hl1 : (AtomSep.Pure.readSlice bs start stride).length = stride :=
      AtomSep.Pure.readSlice_length hle1
    have hl2 : (AtomSep.Pure.readSlice bs (start + stride) (stride * m)).length = stride * m :=
      AtomSep.Pure.readSlice_length hle2
    have hlen64 : (AtomSep.Pure.readSlice bs start stride).length +
        (AtomSep.Pure.readSlice bs (start + stride) (stride * m)).length ≤ 2 ^ 64 := by
      rw [hl1, hl2, ← hmul]; exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ start) hbnd) h256
    rw [hsl, ptsTo_append hlen64, hl1,
        show (zBase + BitVec.ofNat 64 start) + BitVec.ofNat 64 stride = zBase + BitVec.ofNat 64 (start + stride) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add],
        ih (start + stride) (by rw [Nat.add_assoc, ← hmul]; exact hbnd)]
    rfl

private theorem zetas_to_desc8_desc4 (zBase : BitVec 64) :
    ptsTo zBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ⊢
      zetasDesc4 zBase 16 0 ∗ zetasDesc8 zBase 16 0 := by
  have hzlen := zetas_atom_length
  dsimp only [zetasDesc4, zetasDesc8, Nat.mul_zero, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub]
  generalize lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes = zbs at hzlen ⊢
  have heq : zbs =
      AtomSep.Pure.readSlice zbs 0 (4 * 32) ++
      AtomSep.Pure.readSlice zbs 128 (8 * 16) := by
    unfold AtomSep.Pure.readSlice
    rw [List.drop_zero,
        show (zbs.drop 128).take 128 = zbs.drop 128 by
          apply List.take_of_length_le; simp [hzlen],
        List.take_append_drop]
  have hl1 : (AtomSep.Pure.readSlice zbs 0 128).length = 128 :=
    AtomSep.Pure.readSlice_length (by omega)
  have hl2 : (AtomSep.Pure.readSlice zbs 128 128).length = 128 :=
    AtomSep.Pure.readSlice_length (by omega)
  conv_lhs => rw [heq]
  rw [ptsTo_append (by dsimp; rw [hl1, hl2]; decide), hl1,
       ← BitVec.add_zero zBase, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      zetas_asc_slots zbs hzlen zBase 0 4 32 (by decide),
      show (zBase + BitVec.ofNat 64 0) + BitVec.ofNat 64 128 = zBase + BitVec.ofNat 64 128 by
        rw [BitVec.add_assoc]; rfl,
      zetas_asc_slots zbs hzlen zBase 128 8 16 (by decide)]
  dsimp only [zetasAsc, Nat.zero_add, Nat.reduceAdd]
  sep_cancel

/-! ## 3. Stepping `P6` (`+0x0f88 .. +0x0ff8`) and `P7` (`+0x1020 .. +0x1078`) -/

private theorem bv_mul32_succ (c : Nat) :
    BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]; omega

private theorem eq_set_sp (rb : MachineRegs) {s : BitVec 64} (h : rb.sp = s) :
    rb = { rb with sp := s } := by
  cases rb; subst h; rfl

private theorem with_codeAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl)
    (hhas_ctx : P ⊢ ctx ∗ P := by sep_cancel)
    (hk : Reaches onExit pc (CodeAtomLoaded encaps2Atom pl ∗ P) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hhas_ctx (sepConj_mono_left P hcode)) hk

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_p6_iter {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {p : Poly16} {c : Nat}
    {rb : MachineRegs} {polyBase zBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hp : p.size = 256) (hc : c < 16)
    (hx8 : rb.x8 = BitVec.ofNat 64 (32 * c))
    (hx9 : rb.x9 = zBase + BitVec.ofNat 64 (248 - 8 * c))
    (hx10 : rb.x10 = polyBase)
    (hx11 : rb.x11 = 20159#64) (hx12 : rb.x12 = 62209#64) (hx13 : rb.x13 = 3329#64)
    (hv0 : rb.simd.v0 = dup8x16 1024#16)
    (hv1 : rb.simd.v1 = dup8x16 0xf2ff#16)
    (hv2 : rb.simd.v2 = cst3b90Vec)
    (hcont_next : c + 1 < 16 → ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x8 = BitVec.ofNat 64 (32 * (c + 1)) →
      rb1.x9 = zBase + BitVec.ofNat 64 (248 - 8 * (c + 1)) →
      rb1.x10 = polyBase →
      rb1.x11 = 20159#64 → rb1.x12 = 62209#64 → rb1.x13 = 3329#64 →
      rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.simd.v0 = dup8x16 1024#16 → rb1.simd.v1 = dup8x16 0xf2ff#16 → rb1.simd.v2 = cst3b90Vec →
      Reaches onExit (pl.atomAddr segP6.id + 0#64)
        (CodeAtomLoaded segP6 pl ∗ regsOwn rb1 ∗
          ptsTo (zBase + BitVec.ofNat 64 (248 - 8 * c)) .discarded
            (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (248 - 8 * c) 8) ∗
          ptsTo (polyBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (polyPairFn (neonInvNttStage16 2 127 true p).1 c).1 ++
             leBytes128 (polyPairFn (neonInvNttStage16 2 127 true p).1 c).2) ∗ R) post)
    (hcont_done : c = 15 → ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr segP6.id + 0x0070#64)
        (CodeAtomLoaded segP6 pl ∗ regsOwn rb1 ∗
          ptsTo (zBase + BitVec.ofNat 64 (248 - 8 * c)) .discarded
            (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (248 - 8 * c) 8) ∗
          ptsTo (polyBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (polyPairFn (neonInvNttStage16 2 127 true p).1 c).1 ++
             leBytes128 (polyPairFn (neonInvNttStage16 2 127 true p).1 c).2) ∗ R) post) :
    Reaches onExit (pl.atomAddr segP6.id + 0#64)
      (CodeAtomLoaded segP6 pl ∗ regsOwn rb ∗
        ptsTo (zBase + BitVec.ofNat 64 (248 - 8 * c)) .discarded
          (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (248 - 8 * c) 8) ∗
        ptsTo (polyBase + BitVec.ofNat 64 (32 * c)) .full
          (leBytes128 (polyPairFn p c).1 ++ leBytes128 (polyPairFn p c).2) ∗ R) post := by
  subst hx10
  have hzlen := zetas_atom_length
  have hz8_len : (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (248 - 8 * c) 8).length = 8 :=
    AtomSep.Pure.readSlice_length (by omega)
  have hp32_len : (leBytes128 (polyPairFn p c).1 ++ leBytes128 (polyPairFn p c).2).length = 32 := by simp
  have htbl := layer1_tbl_zeta_eq ⟨c, hc⟩
  have hchunk := p6_chunk_eq_stage16 hp hc
  have hc0 := congrArg Prod.fst hchunk; have hc1 := congrArg Prod.snd hchunk
  rw [← hx8, ← hx9]
  sym_encaps2_seg segP6 segP6_len segP6_norel segP6_al to 0x006c
  sym_branch hb
  · have hc_lt : c + 1 < 16 := by
      by_contra hge; have hc15 : c = 15 := by omega
      subst hc15; simp [hx8] at hb
    have hx9_step : (zBase + BitVec.ofNat 64 (248 - 8 * c)) - 8#64 =
        zBase + BitVec.ofNat 64 (248 - 8 * (c + 1)) := by
      have hsub : 248 - 8 * c = (248 - 8 * (c + 1)) + 8 := by omega
      rw [hsub, BitVec.ofNat_add, ← BitVec.add_assoc,
          show BitVec.ofNat 64 8 = 8#64 from rfl, BitVec.add_sub_cancel]
    apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hcont_next hc_lt rb1
        (by subst hrb1; rfl) (by subst hrb1; rw [hx8, bv_mul32_succ])
        (by subst hrb1; dsimp only; rw [hx9]; exact hx9_step)
        (by subst hrb1; rfl) (by subst hrb1; exact hx11) (by subst hrb1; exact hx12) (by subst hrb1; exact hx13)
        (by subst hrb1; rfl) (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
        (by subst hrb1; exact hv0) (by subst hrb1; exact hv1) (by subst hrb1; exact hv2))
    simp +zetaDelta only [hx8, hx9, hx11, hx12, hx13, hv0, hv1, hv2,
      show BitVec.truncate 16 20159#64 = 20159#16 from rfl,
      show BitVec.truncate 16 62209#64 = 62209#16 from rfl,
      show BitVec.truncate 16 3329#64 = 3329#16 from rfl]
    rw [htbl, simdAdd8h_comm (simdTrn2_4s _ _) (simdTrn1_4s _ _),
        simdBarrett8h_eq_mla, simdMontMul8h_precomp, ← hc0, ← hc1]
    dsimp only [invNttLayer2VecPair]; sep_frame
  · have hc15 : c = 15 := by
      by_contra hne; have hlt : c + 1 < 16 := by omega
      rw [hx8, bv_mul32_succ] at hb
      have hne_bv : BitVec.ofNat 64 (32 * (c + 1)) ≠ 512#64 := by
        intro heq; have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht; omega
      exact absurd hb (by simp [hne_bv])
    apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hcont_done hc15 rb1 (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩))
    simp +zetaDelta only [hx8, hx9, hx11, hx12, hx13, hv0, hv1, hv2,
      show BitVec.truncate 16 20159#64 = 20159#16 from rfl,
      show BitVec.truncate 16 62209#64 = 62209#16 from rfl,
      show BitVec.truncate 16 3329#64 = 3329#16 from rfl]
    rw [htbl, simdAdd8h_comm (simdTrn2_4s _ _) (simdTrn1_4s _ _),
        simdBarrett8h_eq_mla, simdMontMul8h_precomp, ← hc0, ← hc1]
    dsimp only [invNttLayer2VecPair]; sep_frame

private theorem step_p6_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {p : Poly16}
    {rb : MachineRegs} {polyBase zBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hp : p.size = 256) (rem c : Nat) (hsum : c + rem = 16) (hrem_pos : 0 < rem)
    (hx8 : rb.x8 = BitVec.ofNat 64 (32 * c))
    (hx9 : rb.x9 = zBase + BitVec.ofNat 64 (248 - 8 * c))
    (hx10 : rb.x10 = polyBase)
    (hx11 : rb.x11 = 20159#64) (hx12 : rb.x12 = 62209#64) (hx13 : rb.x13 = 3329#64)
    (hv0 : rb.simd.v0 = dup8x16 1024#16) (hv1 : rb.simd.v1 = dup8x16 0xf2ff#16)
    (hv2 : rb.simd.v2 = cst3b90Vec)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr segP6.id + 0x0070#64)
        (CodeAtomLoaded segP6 pl ∗ regsOwn rb1 ∗
          zetasDesc8 zBase rem c ∗
          pairSlots32 rem (polyBase + BitVec.ofNat 64 (32 * c))
            (fun i => polyPairFn (neonInvNttStage16 2 127 true p).1 (c + i)) ∗ R) post) :
    Reaches onExit (pl.atomAddr segP6.id + 0#64)
      (CodeAtomLoaded segP6 pl ∗ regsOwn rb ∗
        zetasDesc8 zBase rem c ∗
        pairSlots32 rem (polyBase + BitVec.ofNat 64 (32 * c)) (fun i => polyPairFn p (c + i)) ∗ R) post := by
  induction rem generalizing c rb R with
  | zero => exact absurd hrem_pos (Nat.lt_irrefl 0)
  | succ k ih =>
    have hc : c < 16 := by omega
    dsimp only [zetasDesc8, pairSlots32]; simp only [Nat.add_zero]
    refine Reaches.mono_pre (by sep_perm)
      (step_p6_iter (rb := rb)
        (R := zetasDesc8 zBase k (c + 1) ∗
              pairSlots32 k ((polyBase + BitVec.ofNat 64 (32 * c)) + 32#64) (fun i => polyPairFn p (c + (i + 1))) ∗ R)
        hp hc hx8 hx9 hx10 hx11 hx12 hx13 hv0 hv1 hv2
        (fun hc_lt rb1 hsp1 hx8_1 hx9_1 hx10_1 hx11_1 hx12_1 hx13_1 hx19_1 hx24_1 hv0_1 hv1_1 hv2_1 => ?_)
        (fun _ rb1 hsp1 hx19_1 hx24_1 => ?_))
    · have hk_pos : 0 < k := by omega
      have hadd_p : (polyBase + BitVec.ofNat 64 (32 * c)) + 32#64 = polyBase + BitVec.ofNat 64 (32 * (c + 1)) := by
        rw [BitVec.add_assoc, bv_mul32_succ]
      have hfn (q : Poly16) : (fun i => polyPairFn q (c + (i + 1))) = (fun i => polyPairFn q (c + 1 + i)) := by
        funext i; congr 1; omega
      rw [hadd_p, hfn p]
      refine Reaches.mono_pre (by sep_perm)
        (ih (c + 1)
          (R := ptsTo (zBase + BitVec.ofNat 64 (248 - 8 * c)) .discarded
                  (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (248 - 8 * c) 8) ∗
                ptsTo (polyBase + BitVec.ofNat 64 (32 * c)) .full
                  (leBytes128 (polyPairFn (neonInvNttStage16 2 127 true p).1 c).1 ++
                   leBytes128 (polyPairFn (neonInvNttStage16 2 127 true p).1 c).2) ∗ R)
          (by omega) hk_pos hx8_1 hx9_1 hx10_1 hx11_1 hx12_1 hx13_1 hv0_1 hv1_1 hv2_1
          fun rb2 hsp2 hx19_2 hx24_2 => ?_)
      have hGoal := hcont rb2 (hsp2.trans hsp1) (hx19_2.trans hx19_1)
        ⟨hx24_2.1.trans hx24_1.1, hx24_2.2.1.trans hx24_1.2.1,
         hx24_2.2.2.1.trans hx24_1.2.2.1, hx24_2.2.2.2.trans hx24_1.2.2.2⟩
      dsimp only [zetasDesc8, pairSlots32] at hGoal
      simp only [Nat.add_zero] at hGoal
      rw [hadd_p, hfn (neonInvNttStage16 2 127 true p).1] at hGoal
      exact Reaches.mono_pre (by sep_perm) hGoal
    · have hk0 : k = 0 := by omega
      subst hk0
      have hGoal := hcont rb1 hsp1 hx19_1 hx24_1
      dsimp only [zetasDesc8, pairSlots32] at hGoal ⊢
      simp only [Nat.add_zero] at hGoal
      exact Reaches.mono_pre (by sep_perm) hGoal

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_p7_iter {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {p : Poly16} {c : Nat}
    {rb : MachineRegs} {polyBase zBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hp : p.size = 256) (hc : c < 16)
    (hx8 : rb.x8 = BitVec.ofNat 64 (32 * c))
    (hx9 : rb.x9 = zBase + BitVec.ofNat 64 (124 - 4 * c))
    (hx10 : rb.x10 = polyBase)
    (hv0 : rb.simd.v0 = dup8x16 62209#16)
    (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv2 : rb.simd.v2 = cst3ba0Vec)
    (hcont_next : c + 1 < 16 → ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x8 = BitVec.ofNat 64 (32 * (c + 1)) →
      rb1.x9 = zBase + BitVec.ofNat 64 (124 - 4 * (c + 1)) →
      rb1.x10 = polyBase → rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.simd.v0 = dup8x16 62209#16 → rb1.simd.v1 = dup8x16 3329#16 → rb1.simd.v2 = cst3ba0Vec →
      Reaches onExit (pl.atomAddr segP7.id + 0#64)
        (CodeAtomLoaded segP7 pl ∗ regsOwn rb1 ∗
          ptsTo (zBase + BitVec.ofNat 64 (124 - 4 * c)) .discarded
            (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (124 - 4 * c) 4) ∗
          ptsTo (polyBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (polyPairFn (neonInvNttStage16 4 63 false p).1 c).1 ++
             leBytes128 (polyPairFn (neonInvNttStage16 4 63 false p).1 c).2) ∗ R) post)
    (hcont_done : c = 15 → ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr segP7.id + 0x0058#64)
        (CodeAtomLoaded segP7 pl ∗ regsOwn rb1 ∗
          ptsTo (zBase + BitVec.ofNat 64 (124 - 4 * c)) .discarded
            (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (124 - 4 * c) 4) ∗
          ptsTo (polyBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (polyPairFn (neonInvNttStage16 4 63 false p).1 c).1 ++
             leBytes128 (polyPairFn (neonInvNttStage16 4 63 false p).1 c).2) ∗ R) post) :
    Reaches onExit (pl.atomAddr segP7.id + 0#64)
      (CodeAtomLoaded segP7 pl ∗ regsOwn rb ∗
        ptsTo (zBase + BitVec.ofNat 64 (124 - 4 * c)) .discarded
          (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (124 - 4 * c) 4) ∗
        ptsTo (polyBase + BitVec.ofNat 64 (32 * c)) .full
          (leBytes128 (polyPairFn p c).1 ++ leBytes128 (polyPairFn p c).2) ∗ R) post := by
  subst hx10
  have hzlen := zetas_atom_length
  have hz4_len : (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (124 - 4 * c) 4).length = 4 :=
    AtomSep.Pure.readSlice_length (by omega)
  have hp32_len : (leBytes128 (polyPairFn p c).1 ++ leBytes128 (polyPairFn p c).2).length = 32 := by simp
  have htbl := layer2_tbl_zeta_eq ⟨c, hc⟩
  have hchunk := p7_chunk_eq_stage16 hp hc
  have hc0 := congrArg Prod.fst hchunk; have hc1 := congrArg Prod.snd hchunk
  rw [← hx8, ← hx9]
  sym_encaps2_seg segP7 segP7_len segP7_norel segP7_al to 0x0054
  sym_branch hb
  · have hc_lt : c + 1 < 16 := by
      by_contra hge; have hc15 : c = 15 := by omega
      subst hc15; simp [hx8] at hb
    have hx9_step : (zBase + BitVec.ofNat 64 (124 - 4 * c)) - 4#64 =
        zBase + BitVec.ofNat 64 (124 - 4 * (c + 1)) := by
      have hsub : 124 - 4 * c = (124 - 4 * (c + 1)) + 4 := by omega
      rw [hsub, BitVec.ofNat_add, ← BitVec.add_assoc,
          show BitVec.ofNat 64 4 = 4#64 from rfl, BitVec.add_sub_cancel]
    apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hcont_next hc_lt rb1
        (by subst hrb1; rfl) (by subst hrb1; rw [hx8, bv_mul32_succ])
        (by subst hrb1; dsimp only; rw [hx9]; exact hx9_step)
        (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
        (by subst hrb1; exact hv0) (by subst hrb1; exact hv1) (by subst hrb1; exact hv2))
    simp +zetaDelta only [hx8, hx9, hv0, hv1, hv2]
    rw [htbl, simdAdd8h_comm (simdZip2_2d _ _) (simdZip1_2d _ _), simdMontMul8h_precomp, ← hc0, ← hc1]
    dsimp only [simdZip1_2d, simdZip2_2d, invNttLayer4VecPair]; sep_frame
  · have hc15 : c = 15 := by
      by_contra hne; have hlt : c + 1 < 16 := by omega
      rw [hx8, bv_mul32_succ] at hb
      have hne_bv : BitVec.ofNat 64 (32 * (c + 1)) ≠ 512#64 := by
        intro heq; have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht; omega
      exact absurd hb (by simp [hne_bv])
    apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hcont_done hc15 rb1 (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩))
    simp +zetaDelta only [hx8, hx9, hv0, hv1, hv2]
    rw [htbl, simdAdd8h_comm (simdZip2_2d _ _) (simdZip1_2d _ _), simdMontMul8h_precomp, ← hc0, ← hc1]
    dsimp only [simdZip1_2d, simdZip2_2d, invNttLayer4VecPair]; sep_frame

private theorem step_p7_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {p : Poly16}
    {rb : MachineRegs} {polyBase zBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hp : p.size = 256) (rem c : Nat) (hsum : c + rem = 16) (hrem_pos : 0 < rem)
    (hx8 : rb.x8 = BitVec.ofNat 64 (32 * c))
    (hx9 : rb.x9 = zBase + BitVec.ofNat 64 (124 - 4 * c))
    (hx10 : rb.x10 = polyBase)
    (hv0 : rb.simd.v0 = dup8x16 62209#16) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv2 : rb.simd.v2 = cst3ba0Vec)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr segP7.id + 0x0058#64)
        (CodeAtomLoaded segP7 pl ∗ regsOwn rb1 ∗
          zetasDesc4 zBase rem c ∗
          pairSlots32 rem (polyBase + BitVec.ofNat 64 (32 * c))
            (fun i => polyPairFn (neonInvNttStage16 4 63 false p).1 (c + i)) ∗ R) post) :
    Reaches onExit (pl.atomAddr segP7.id + 0#64)
      (CodeAtomLoaded segP7 pl ∗ regsOwn rb ∗
        zetasDesc4 zBase rem c ∗
        pairSlots32 rem (polyBase + BitVec.ofNat 64 (32 * c)) (fun i => polyPairFn p (c + i)) ∗ R) post := by
  induction rem generalizing c rb R with
  | zero => exact absurd hrem_pos (Nat.lt_irrefl 0)
  | succ k ih =>
    have hc : c < 16 := by omega
    dsimp only [zetasDesc4, pairSlots32]; simp only [Nat.add_zero]
    refine Reaches.mono_pre (by sep_perm)
      (step_p7_iter (rb := rb)
        (R := zetasDesc4 zBase k (c + 1) ∗
              pairSlots32 k ((polyBase + BitVec.ofNat 64 (32 * c)) + 32#64) (fun i => polyPairFn p (c + (i + 1))) ∗ R)
        hp hc hx8 hx9 hx10 hv0 hv1 hv2
        (fun hc_lt rb1 hsp1 hx8_1 hx9_1 hx10_1 hx19_1 hx24_1 hv0_1 hv1_1 hv2_1 => ?_)
        (fun _ rb1 hsp1 hx19_1 hx24_1 => ?_))
    · have hk_pos : 0 < k := by omega
      have hadd_p : (polyBase + BitVec.ofNat 64 (32 * c)) + 32#64 = polyBase + BitVec.ofNat 64 (32 * (c + 1)) := by
        rw [BitVec.add_assoc, bv_mul32_succ]
      have hfn (q : Poly16) : (fun i => polyPairFn q (c + (i + 1))) = (fun i => polyPairFn q (c + 1 + i)) := by
        funext i; congr 1; omega
      rw [hadd_p, hfn p]
      refine Reaches.mono_pre (by sep_perm)
        (ih (c + 1)
          (R := ptsTo (zBase + BitVec.ofNat 64 (124 - 4 * c)) .discarded
                  (AtomSep.Pure.readSlice lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes (124 - 4 * c) 4) ∗
                ptsTo (polyBase + BitVec.ofNat 64 (32 * c)) .full
                  (leBytes128 (polyPairFn (neonInvNttStage16 4 63 false p).1 c).1 ++
                   leBytes128 (polyPairFn (neonInvNttStage16 4 63 false p).1 c).2) ∗ R)
          (by omega) hk_pos hx8_1 hx9_1 hx10_1 hv0_1 hv1_1 hv2_1
          fun rb2 hsp2 hx19_2 hx24_2 => ?_)
      have hGoal := hcont rb2 (hsp2.trans hsp1) (hx19_2.trans hx19_1)
        ⟨hx24_2.1.trans hx24_1.1, hx24_2.2.1.trans hx24_1.2.1,
         hx24_2.2.2.1.trans hx24_1.2.2.1, hx24_2.2.2.2.trans hx24_1.2.2.2⟩
      dsimp only [zetasDesc4, pairSlots32] at hGoal
      simp only [Nat.add_zero] at hGoal
      rw [hadd_p, hfn (neonInvNttStage16 4 63 false p).1] at hGoal
      exact Reaches.mono_pre (by sep_perm) hGoal
    · have hk0 : k = 0 := by omega
      subst hk0
      have hGoal := hcont rb1 hsp1 hx19_1 hx24_1
      dsimp only [zetasDesc4, pairSlots32] at hGoal ⊢
      simp only [Nat.add_zero] at hGoal
      exact Reaches.mono_pre (by sep_perm) hGoal

/-! ## 4. Combined Phases `P0..P7` (`+0x0000 .. +0x1078`) -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_p6_setup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp} (hsp : rb.sp = sp)
    (_hal_90 : (pl.atomAddr cst16_off3b90Atom.id).toNat % Nat.max cst16_off3b90Atom.align 1 = 0)
    (_hbnd_90 : (pl.atomAddr cst16_off3b90Atom.id).toNat + cst16_off3b90Atom.size ≤ 2 ^ 48)
    (_hbnd_z : (pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id).toNat +
      lanon_20fd3809e27370e8d94213001821c248_0Atom.size ≤ 2 ^ 48)
    (hcont : ∀ rb1 : MachineRegs, rb1.sp = sp → rb1.x8 = 0#64 →
      rb1.x9 = pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id + 248#64 →
      rb1.x10 = sp + 0xb70#64 → rb1.x11 = 20159#64 → rb1.x12 = 62209#64 → rb1.x13 = 3329#64 →
      rb1.x19 = rb.x19 → rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.simd.v0 = dup8x16 1024#16 → rb1.simd.v1 = dup8x16 0xf2ff#16 → rb1.simd.v2 = cst3b90Vec →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x0f88#64)
        (CodeAtomLoaded encaps2Atom pl ∗ regsOwn rb1 ∗
          ptsTo (pl.atomAddr cst16_off3b90Atom.id) .discarded cst16_off3b90Atom.bytes ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id + 0x0f5c#64)
      (CodeAtomLoaded encaps2Atom pl ∗ regsOwn rb ∗
        ptsTo (pl.atomAddr cst16_off3b90Atom.id) .discarded cst16_off3b90Atom.bytes ∗ R) post := by
  have hcst90_len : cst16_off3b90Atom.bytes.length = 16 := rfl
  have h3b90_bytes : word128OfBytesLE cst16_off3b90Atom.bytes 0 = cst3b90Vec := rfl
  let plSub := Decaps768SubReloc.shiftPlSub pl (Decaps768SubReloc.subRelId 901) encaps2Atom.id 0x0f5c
  have hSubAddr : plSub.atomAddr p6SetupSubAtom.id = pl.atomAddr encaps2Atom.id + 0x0f5c#64 := by
    simp only [plSub, p6SetupSubAtom, Decaps768SubReloc.subAtomRel, Decaps768SubReloc.shiftPlSub,
      beq_self_eq_true, ↓reduceIte]
  have hdup : (CodeAtomLoaded encaps2Atom pl ∗ regsOwn rb ∗
      ptsTo (pl.atomAddr cst16_off3b90Atom.id) .discarded cst16_off3b90Atom.bytes ∗ R) ⊢
      CodeAtomLoaded p6SetupSubAtom plSub ∗ regsOwn rb ∗
      ptsTo (pl.atomAddr cst16_off3b90Atom.id) .discarded cst16_off3b90Atom.bytes ∗
      (CodeAtomLoaded encaps2Atom pl ∗ R) := by
    conv => lhs; lhs; rw [AtomSep.pers_dup (CodeAtomLoaded encaps2Atom pl)]
    exact Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_mono (subslice_p6Setup pl) (Entails.refl _)) (Entails.refl _)) (by sep_perm)
  refine Reaches.mono_pre hdup ?_
  rw [← hSubAddr, eq_set_sp rb hsp]
  mlkem_chunk_steps to 0x002c; apply bind_regs2; intro rb1 hrb1
  rw [show plSub.atomAddr p6SetupSubAtom.id + 0x002c#64 = pl.atomAddr encaps2Atom.id + 0x0f88#64 by
    rw [hSubAddr, BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (Entails.trans (AtomSep.sepConj_elim_right _ _) (by sep_perm))
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, plSub, Decaps768SubReloc.shiftPlSub]; simp only [BitVec.add_zero]; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; dsimp only; rfl)
      (by subst hrb1; dsimp only; rfl)
      (by subst hrb1; exact h3b90_bytes))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_p7_setup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp} (hsp : rb.sp = sp)
    (_hal_a0 : (pl.atomAddr cst16_off3ba0Atom.id).toNat % Nat.max cst16_off3ba0Atom.align 1 = 0)
    (_hbnd_a0 : (pl.atomAddr cst16_off3ba0Atom.id).toNat + cst16_off3ba0Atom.size ≤ 2 ^ 48)
    (_hbnd_z : (pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id).toNat +
      lanon_20fd3809e27370e8d94213001821c248_0Atom.size ≤ 2 ^ 48)
    (hcont : ∀ rb1 : MachineRegs, rb1.sp = sp → rb1.x8 = 0#64 →
      rb1.x9 = pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id + 124#64 →
      rb1.x10 = sp + 0xb70#64 → rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.simd.v0 = dup8x16 62209#16 → rb1.simd.v1 = dup8x16 3329#16 → rb1.simd.v2 = cst3ba0Vec →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x1020#64)
        (CodeAtomLoaded encaps2Atom pl ∗ regsOwn rb1 ∗
          ptsTo (pl.atomAddr cst16_off3ba0Atom.id) .discarded cst16_off3ba0Atom.bytes ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id + 0x0ff8#64)
      (CodeAtomLoaded encaps2Atom pl ∗ regsOwn rb ∗
        ptsTo (pl.atomAddr cst16_off3ba0Atom.id) .discarded cst16_off3ba0Atom.bytes ∗ R) post := by
  have hcsta0_len : cst16_off3ba0Atom.bytes.length = 16 := rfl
  have h3ba0_bytes : word128OfBytesLE cst16_off3ba0Atom.bytes 0 = cst3ba0Vec := rfl
  let plSub := Decaps768SubReloc.shiftPlSub pl (Decaps768SubReloc.subRelId 902) encaps2Atom.id 0x0ff8
  have hSubAddr : plSub.atomAddr p7SetupSubAtom.id = pl.atomAddr encaps2Atom.id + 0x0ff8#64 := by
    simp only [plSub, p7SetupSubAtom, Decaps768SubReloc.subAtomRel, Decaps768SubReloc.shiftPlSub,
      beq_self_eq_true, ↓reduceIte]
  have hdup : (CodeAtomLoaded encaps2Atom pl ∗ regsOwn rb ∗
      ptsTo (pl.atomAddr cst16_off3ba0Atom.id) .discarded cst16_off3ba0Atom.bytes ∗ R) ⊢
      CodeAtomLoaded p7SetupSubAtom plSub ∗ regsOwn rb ∗
      ptsTo (pl.atomAddr cst16_off3ba0Atom.id) .discarded cst16_off3ba0Atom.bytes ∗
      (CodeAtomLoaded encaps2Atom pl ∗ R) := by
    conv => lhs; lhs; rw [AtomSep.pers_dup (CodeAtomLoaded encaps2Atom pl)]
    exact Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_mono (subslice_p7Setup pl) (Entails.refl _)) (Entails.refl _)) (by sep_perm)
  refine Reaches.mono_pre hdup ?_
  rw [← hSubAddr, eq_set_sp rb hsp]
  mlkem_chunk_steps to 0x0028; apply bind_regs2; intro rb1 hrb1
  rw [show plSub.atomAddr p7SetupSubAtom.id + 0x0028#64 = pl.atomAddr encaps2Atom.id + 0x1020#64 by
    rw [hSubAddr, BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (Entails.trans (AtomSep.sepConj_elim_right _ _) (by sep_perm))
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, plSub, Decaps768SubReloc.shiftPlSub]; simp only [BitVec.add_zero]; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; dsimp only; apply ext_lane16; intro i; rw [lane16_mapSimdLanes, lane16_dup8x16]; rfl)
      (by subst hrb1; dsimp only; apply ext_lane16; intro i; rw [lane16_mapSimdLanes, lane16_dup8x16]; rfl)
      (by subst hrb1; exact h3ba0_bytes))

attribute [local irreducible]
  CodeAtomLoaded RODataAtomLoaded StackBelow calleeSaveFrame
  pairSlots pairSlots32 zetasDesc4 zetasDesc8
  neonPolyNttMul16 neonInvNttStage16 byteDecodeRaw bytesToPoly16 decodeAndDecompress poly16ToBytes

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
theorem step_encaps2_p0_p7 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {dqEs dqEk : Dfrac} {es ek : List (BitVec 8)}
    {rb0 : MachineRegs} {cap : Nat} {sretPtr esPtr ekPtr : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl) (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hro_3b70 : ctx ⊢ RODataAtomLoaded cst16_off3b70Atom pl)
    (hro_3b80 : ctx ⊢ RODataAtomLoaded cst16_off3b80Atom pl)
    (hro_3b90 : ctx ⊢ RODataAtomLoaded cst16_off3b90Atom pl)
    (hro_3ba0 : ctx ⊢ RODataAtomLoaded cst16_off3ba0Atom pl)
    (hro_zetas : ctx ⊢ RODataAtomLoaded lanon_20fd3809e27370e8d94213001821c248_0Atom pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hven0 : pl.veneerAt encaps2Atom.id 0x051c = none) (hven1 : pl.veneerAt encaps2Atom.id 0x0610 = none)
    (hven2 : pl.veneerAt encaps2Atom.id 0x070c = none)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hcap : 6128 ≤ cap)
    (hesLen : es.length = 2080) (hekLen : ek.length = 1152)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = esPtr) (hx1 : rb0.x1 = ekPtr)
    (hcont : ∀ rb : MachineRegs,
      let spCS := rb0.sp - 128#64; let sp := (spCS - 4096#64) - 0x770#64
      let tHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        (byteDecodeRaw 12 ((ek.drop (384 * i)).take 384)).map fun c => BitVec.ofNat 16 c
      let rHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ => bytesToPoly16 ((es.drop (512 * i)).take 512)
      let msgPoly : Poly16 := (decodeAndDecompress 1 ((es.drop 2048).take 32)).map (BitVec.ofNat 16 ·)
      let dot : Poly16 := (List.range 3).foldl (fun acc j =>
        let prod := neonPolyNttMul16 (tHat.getD j #[]) (rHat.getD j #[])
        Array.ofFn (n := 256) fun ⟨i, _⟩ => acc.getD i 0#16 + prod.getD i 0#16) (Array.replicate 256 0#16)
      let s1 : Poly16 := (neonInvNttStage16 2 127 true dot).1
      let s2 : Poly16 := (neonInvNttStage16 4 63 false s1).1
      sp.toNat + 6128 ≤ 2 ^ 64 → sp.toNat % 16 = 0 → rb.sp = sp → rb.x19 = sretPtr →
      rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x1078#64)
        (ctx ∗ regsOwn rb ∗ StackBelow sp (cap - 6128) ∗ calleeSaveFrame spCS rb0 ∗
          ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ ptsToUninit sp 0xd0 ∗
          ptsTo (sp + 0xd0#64) .full es ∗ ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
          ptsTo (sp + 0x970#64) .full (poly16ToBytes msgPoly) ∗
          pairSlots 16 (sp + 0xb70#64) (polyPairFn s2) ∗
          ptsToUninit (sp + 0xd70#64) 512 ∗ ptsToUninit (sp + 0xf70#64) 2048 ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ R) post := by
  refine step_encaps2_p0_p5 hcode hmc_code hro_3b70 hro_3b80 hro_zetas hsym_mc hven0 hven1 hven2
    hsp0_al hcap hesLen hekLen hx8 hx0 hx1 fun rb5 hsp_va hsp_al hsp5 hx19_5 hx24_5 => ?_
  set spCS := rb0.sp - 128#64; set sp := (spCS - 4096#64) - 0x770#64
  have hsp_off (off : Nat) (hoff : off < 6128) : (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := by
    have ho : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add_of_lt (by rw [ho]; omega), ho]
  let tHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    (byteDecodeRaw 12 ((ek.drop (384 * i)).take 384)).map fun c => BitVec.ofNat 16 c
  let rHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ => bytesToPoly16 ((es.drop (512 * i)).take 512)
  let dot : Poly16 := (List.range 3).foldl (fun acc j =>
    let prod := neonPolyNttMul16 (tHat.getD j #[]) (rHat.getD j #[])
    Array.ofFn (n := 256) fun ⟨i, _⟩ => acc.getD i 0#16 + prod.getD i 0#16) (Array.replicate 256 0#16)
  have hdot_sz : dot.size = 256 := by
    have hr3 : List.range 3 = [0, 1, 2] := rfl; dsimp only [dot]; rw [hr3]; simp
  let s1 : Poly16 := (neonInvNttStage16 2 127 true dot).1
  have hs1_sz : s1.size = 256 := neonInvNttStage16_size 2 127 true hdot_sz (by decide) (by decide)
  have hdot_slots : ptsTo (sp + 0xb70#64) .full (poly16ToBytes dot) =
      pairSlots32 16 ((sp + 0xb70#64) + BitVec.ofNat 64 (32 * 0)) (fun i => polyPairFn dot (0 + i)) := by
    simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
    rw [ptsTo512_eq_pairSlots16 (sp + 0xb70#64) (poly16ToBytes dot) (poly16ToBytes_length dot)
          (by rw [hsp_off 0xb70 (by decide)]; omega),
        ← pairSlots32_eq_pairSlots]
    simp only [bytesToPoly16_poly16ToBytes hdot_sz]; rfl
  refine with_roData_ptsTo cst16_off3b90Atom hro_3b90 (hk := fun hal_90 hbnd_90 => ?_)
  refine with_roData_ptsTo cst16_off3ba0Atom hro_3ba0 (hk := fun hal_a0 hbnd_a0 => ?_)
  refine with_roData_ptsTo lanon_20fd3809e27370e8d94213001821c248_0Atom hro_zetas (hlen := rfl)
    (hk := fun _hal_z hbnd_z => ?_)
  let zBase := pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (zetas_to_desc8_desc4 zBase)) ?_
  sep_rw [hdot_slots]
  refine with_codeAtom hcode (hk := ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
    (step_p6_setup hsp5 hal_90 hbnd_90 hbnd_z
      fun rb6_0 hsp6_0 hx8_6 hx9_6 hx10_6 hx11_6 hx12_6 hx13_6 hx19_60 hx24_60 hv0_6 hv1_6 hv2_6 => ?_)
  refine with_subAtom hcode (subslice_p6 pl) (hstep := ?_)
  let pl6 := shiftPl pl (pl.atomAddr encaps2Atom.id + 0xf88#64)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
    (step_p6_loop (pl := pl6) (rb := rb6_0) (polyBase := sp + 0xb70#64) (zBase := zBase)
      hdot_sz 16 0 rfl (by decide) hx8_6 hx9_6 hx10_6 hx11_6 hx12_6 hx13_6 hv0_6 hv1_6 hv2_6
      fun rb6 hsp6 hx19_6 hx24_6 => ?_)
  rw [show pl6.atomAddr segP6.id + 0x70#64 =
      pl.atomAddr encaps2Atom.id + 0x0ff8#64 by dsimp [pl6, shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine with_codeAtom hcode (hk := ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
    (step_p7_setup (hsp6.trans hsp6_0) hal_a0 hbnd_a0 hbnd_z
      fun rb7_0 hsp7_0 hx8_7 hx9_7 hx10_7 hx19_70 hx24_70 hv0_7 hv1_7 hv2_7 => ?_)
  refine with_subAtom hcode (subslice_p7 pl) (hstep := ?_)
  let pl7 := shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1020#64)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
    (step_p7_loop (pl := pl7) (rb := rb7_0) (polyBase := sp + 0xb70#64) (zBase := zBase)
      hs1_sz 16 0 rfl (by decide) hx8_7 hx9_7 hx10_7 hv0_7 hv1_7 hv2_7
      fun rb7 hsp7 hx19_7 hx24_7 => ?_)
  rw [show pl7.atomAddr segP7.id + 0x58#64 =
      pl.atomAddr encaps2Atom.id + 0x1078#64 by dsimp [pl7, shiftPl]; rw [BitVec.add_assoc]; rfl]
  have hs2_16 : pairSlots32 16 ((sp + 0xb70#64) + BitVec.ofNat 64 (32 * 0))
      (fun i => polyPairFn (neonInvNttStage16 4 63 false s1).1 (0 + i)) =
      pairSlots 16 (sp + 0xb70#64) (polyPairFn (neonInvNttStage16 4 63 false s1).1) := by
    simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
    exact pairSlots32_eq_pairSlots _ _ _
  sep_rw [hs2_16]
  refine Reaches.mono_pre (by sep_cancel)
    (hcont rb7 hsp_va hsp_al (hsp7.trans hsp7_0)
      (hx19_7.trans (hx19_70.trans (hx19_6.trans (hx19_60.trans hx19_5))))
      ⟨hx24_7.1.trans (hx24_70.1.trans (hx24_6.1.trans (hx24_60.1.trans hx24_5.1))),
       hx24_7.2.1.trans (hx24_70.2.1.trans (hx24_6.2.1.trans (hx24_60.2.1.trans hx24_5.2.1))),
       hx24_7.2.2.1.trans (hx24_70.2.2.1.trans (hx24_6.2.2.1.trans (hx24_60.2.2.1.trans hx24_5.2.2.1))),
       hx24_7.2.2.2.trans (hx24_70.2.2.2.trans (hx24_6.2.2.2.trans (hx24_60.2.2.2.trans hx24_5.2.2.2)))⟩)

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttA
