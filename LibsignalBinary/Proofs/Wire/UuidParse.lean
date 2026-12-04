/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Wire.Uuid -- proof-setup: allow-public-import
import ProofLib

/-!
# `uuid::parser::try_parse` & `Uuid::try_parse` Verification (`Wire.UuidParse`)

Completes the remaining two exported `uuid` entrypoints in `GeneratedLean.WireAtoms`
(`LibsignalBinary`):
- `_RNvNtCs5kWHGNG4FWL_4uuid6parser9try_parse` (`uuidParserTryParseSym`),
- `_RNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parse` (`uuidTryParseSym`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.UuidParse

open Arm64 (
  leBytes32 leBytes64 leBytes128
  word32OfBytesLE word64OfBytesLE word128OfBytesLE
)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk Reaches MachineRegs
  regsOwn StackBelow ptsTo ptsToUninit CodeAtomLoaded emp
)
open Carbon.ObjLink (LinkPlacement)
open Carbon.Pure (
  leBytes32_word32OfBytesLE leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE
)
open LibsignalBinary.Generated.Wire (
  rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom
  rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom
  rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom
)
open LibsignalBinary.Proofs.Wire.Uuid (
  uuidParserTryParseSym uuidTryParseSym
  parseHex32 parseHyphenated36 uuidUrnPrefix uuidTryParse
  UuidDecodeHex32ResultOwn UuidParserResultOwn UuidTryParseResultOwn
  uuid_decode_hex32_atom_ok
)

/-! ## 1. Public `AbiSpec` Contracts -/

/-- AAPCS64 contract for `uuid::parser::try_parse` (`sret` in `x8`, `&str` in `(x0, x1)`). -/
@[expose] def uuidParserTryParseSpec (sretPtr srcPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = srcPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 17 ≤ 2 ^ 64 ∧
      srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 17 ∗
    ptsTo srcPtr dq bs
  post := fun _ _ =>
    ptsTo srcPtr dq bs ∗
    UuidParserResultOwn sretPtr (uuidTryParse bs)

theorem uuidParserTryParseSpec_frameX16 (sretPtr srcPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) :
    (uuidParserTryParseSpec sretPtr srcPtr dq bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem uuidParserTryParseSpec_frameX30 (sretPtr srcPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) :
    (uuidParserTryParseSpec sretPtr srcPtr dq bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 contract for `Uuid::try_parse` (`sret` in `x8`, `&str` in `(x0, x1)`). -/
@[expose] def uuidTryParseSpec (outPtr srcPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 160
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧ rb.x0 = srcPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      outPtr.toNat + 20 ≤ 2 ^ 64 ∧
      srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < 2 ^ 64⌝ ∗
    ptsToUninit outPtr 20 ∗
    ptsTo srcPtr dq bs
  post := fun _ _ =>
    ptsTo srcPtr dq bs ∗
    UuidTryParseResultOwn outPtr (uuidTryParse bs)

theorem uuidTryParseSpec_frameX16 (outPtr srcPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) :
    (uuidTryParseSpec outPtr srcPtr dq bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem uuidTryParseSpec_frameX30 (outPtr srcPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) :
    (uuidTryParseSpec outPtr srcPtr dq bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Pure Slice, Chunking, & Spatial Packing Helpers -/

private theorem reaches_pull_pure_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

private theorem stack_slot_bound {sp : BitVec 64} {frame off len : Nat}
    (hf : frame ≤ sp.toNat) (hsub : off + len ≤ frame) (hf64 : frame < 2 ^ 64) :
    (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hlt : sp.toNat < 2 ^ 64 := sp.isLt
  have h1 : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
    rw [BitVec.toNat_sub_of_le]
    · simp [Nat.mod_eq_of_lt hf64]
    · rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hf64, hf]
  have h2 : (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat = sp.toNat - frame + off := by
    rw [BitVec.toNat_add, h1]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  omega

private theorem drop_take_one_getD {bs : List (BitVec 8)} {k : Nat} (hk : k < bs.length) :
    (bs.drop k).take 1 = [bs.getD k 0#8] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  cases hdrop : bs.drop k with
  | nil =>
    have hlen := congrArg List.length hdrop
    simp only [List.length_drop, List.length_nil] at hlen; omega
  | cons b rest =>
    have h0 : (bs.drop k)[0]? = some b := by simp [hdrop]
    rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hk] at h0
    injection h0 with hb; subst hb; rfl

private theorem split_hyphenated36 {hbs : List (BitVec 8)} (h : hbs.length = 36) :
    hbs = hbs.take 8 ++ [hbs.getD 8 0#8] ++
          (hbs.drop 9).take 4 ++ [hbs.getD 13 0#8] ++
          (hbs.drop 14).take 4 ++ [hbs.getD 18 0#8] ++
          (hbs.drop 19).take 4 ++ [hbs.getD 23 0#8] ++
          (hbs.drop 24).take 8 ++ (hbs.drop 32).take 4 ∧
    (hbs.drop 24).take 8 ++ (hbs.drop 32).take 4 = (hbs.drop 24).take 12 := by
  have ht36 : hbs = hbs.take 36 := (List.take_of_length_le (by omega)).symm
  have hd8 := drop_take_one_getD (bs := hbs) (k := 8) (by omega)
  have hd13 := drop_take_one_getD (bs := hbs) (k := 13) (by omega)
  have hd18 := drop_take_one_getD (bs := hbs) (k := 18) (by omega)
  have hd23 := drop_take_one_getD (bs := hbs) (k := 23) (by omega)
  have htail : (hbs.drop 24).take 12 = (hbs.drop 24).take 8 ++ (hbs.drop 32).take 4 := by
    have := List.take_add (l := hbs.drop 24) (i := 8) (j := 4)
    simpa [List.drop_drop] using this
  constructor
  · calc hbs
      _ = hbs.take (24 + 12) := ht36
      _ = hbs.take 24 ++ (hbs.drop 24).take 12 := List.take_add
      _ = hbs.take (23 + 1) ++ ((hbs.drop 24).take 8 ++ (hbs.drop 32).take 4) := by rw [htail]
      _ = (hbs.take (19 + 4) ++ [hbs.getD 23 0#8]) ++
            ((hbs.drop 24).take 8 ++ (hbs.drop 32).take 4) := by
          rw [List.take_add, hd23]
      _ = (hbs.take (18 + 1) ++ (hbs.drop 19).take 4 ++ [hbs.getD 23 0#8]) ++
            ((hbs.drop 24).take 8 ++ (hbs.drop 32).take 4) := by
          rw [List.take_add]
      _ = (hbs.take (14 + 4) ++ [hbs.getD 18 0#8] ++ (hbs.drop 19).take 4 ++ [hbs.getD 23 0#8]) ++
            ((hbs.drop 24).take 8 ++ (hbs.drop 32).take 4) := by
          rw [List.take_add, hd18]
      _ = (hbs.take (13 + 1) ++ (hbs.drop 14).take 4 ++ [hbs.getD 18 0#8] ++
            (hbs.drop 19).take 4 ++ [hbs.getD 23 0#8]) ++
            ((hbs.drop 24).take 8 ++ (hbs.drop 32).take 4) := by
          rw [List.take_add]
      _ = (hbs.take (9 + 4) ++ [hbs.getD 13 0#8] ++ (hbs.drop 14).take 4 ++ [hbs.getD 18 0#8] ++
            (hbs.drop 19).take 4 ++ [hbs.getD 23 0#8]) ++
            ((hbs.drop 24).take 8 ++ (hbs.drop 32).take 4) := by
          rw [List.take_add, hd13]
      _ = (hbs.take (8 + 1) ++ (hbs.drop 9).take 4 ++ [hbs.getD 13 0#8] ++ (hbs.drop 14).take 4 ++
            [hbs.getD 18 0#8] ++ (hbs.drop 19).take 4 ++ [hbs.getD 23 0#8]) ++
            ((hbs.drop 24).take 8 ++ (hbs.drop 32).take 4) := by
          rw [List.take_add]
      _ = hbs.take 8 ++ [hbs.getD 8 0#8] ++
            (hbs.drop 9).take 4 ++ [hbs.getD 13 0#8] ++
            (hbs.drop 14).take 4 ++ [hbs.getD 18 0#8] ++
            (hbs.drop 19).take 4 ++ [hbs.getD 23 0#8] ++
            (hbs.drop 24).take 8 ++ (hbs.drop 32).take 4 := by
          rw [List.take_add, hd8]; simp only [List.append_assoc]
  · exact htail.symm

private theorem split_braced38 {bs : List (BitVec 8)} (h : bs.length = 38) :
    bs = [bs.getD 0 0#8] ++ (bs.drop 1).take 36 ++ [bs.getD 37 0#8] := by
  have ht38 : bs = bs.take 38 := (List.take_of_length_le (by omega)).symm
  have hd0 : bs.take 1 = [bs.getD 0 0#8] := by
    simpa using drop_take_one_getD (bs := bs) (k := 0) (by omega)
  have hd37 := drop_take_one_getD (bs := bs) (k := 37) (by omega)
  calc bs
    _ = bs.take (37 + 1) := ht38
    _ = bs.take (1 + 36) ++ [bs.getD 37 0#8] := by rw [List.take_add, hd37]
    _ = [bs.getD 0 0#8] ++ (bs.drop 1).take 36 ++ [bs.getD 37 0#8] := by
        rw [List.take_add, hd0]

private theorem split_urn45 {bs : List (BitVec 8)} (h : bs.length = 45) :
    bs.take 9 = [bs.getD 0 0#8, bs.getD 1 0#8, bs.getD 2 0#8, bs.getD 3 0#8,
                 bs.getD 4 0#8, bs.getD 5 0#8, bs.getD 6 0#8, bs.getD 7 0#8, bs.getD 8 0#8] ∧
    bs = bs.take 9 ++ bs.drop 9 := by
  have d0 : bs.take 1 = [bs.getD 0 0#8] := by
    simpa using drop_take_one_getD (bs := bs) (k := 0) (by omega)
  have d1 := drop_take_one_getD (bs := bs) (k := 1) (by omega)
  have d2 := drop_take_one_getD (bs := bs) (k := 2) (by omega)
  have d3 := drop_take_one_getD (bs := bs) (k := 3) (by omega)
  have d4 := drop_take_one_getD (bs := bs) (k := 4) (by omega)
  have d5 := drop_take_one_getD (bs := bs) (k := 5) (by omega)
  have d6 := drop_take_one_getD (bs := bs) (k := 6) (by omega)
  have d7 := drop_take_one_getD (bs := bs) (k := 7) (by omega)
  have d8 := drop_take_one_getD (bs := bs) (k := 8) (by omega)
  refine ⟨?_, (List.take_append_drop 9 bs).symm⟩
  calc bs.take 9
    _ = bs.take (8 + 1) := rfl
    _ = bs.take (7 + 1) ++ [bs.getD 8 0#8] := by rw [List.take_add, d8]
    _ = bs.take (6 + 1) ++ [bs.getD 7 0#8, bs.getD 8 0#8] := by
        rw [List.take_add, d7]; simp only [List.append_assoc, List.singleton_append]
    _ = bs.take (5 + 1) ++ [bs.getD 6 0#8, bs.getD 7 0#8, bs.getD 8 0#8] := by
        rw [List.take_add, d6]; simp only [List.append_assoc, List.singleton_append]
    _ = bs.take (4 + 1) ++ [bs.getD 5 0#8, bs.getD 6 0#8, bs.getD 7 0#8, bs.getD 8 0#8] := by
        rw [List.take_add, d5]; simp only [List.append_assoc, List.singleton_append]
    _ = bs.take (3 + 1) ++
          [bs.getD 4 0#8, bs.getD 5 0#8, bs.getD 6 0#8, bs.getD 7 0#8, bs.getD 8 0#8] := by
        rw [List.take_add, d4]; simp only [List.append_assoc, List.singleton_append]
    _ = bs.take (2 + 1) ++
          [bs.getD 3 0#8, bs.getD 4 0#8, bs.getD 5 0#8, bs.getD 6 0#8, bs.getD 7 0#8,
           bs.getD 8 0#8] := by
        rw [List.take_add, d3]; simp only [List.append_assoc, List.singleton_append]
    _ = bs.take (1 + 1) ++
          [bs.getD 2 0#8, bs.getD 3 0#8, bs.getD 4 0#8, bs.getD 5 0#8, bs.getD 6 0#8,
           bs.getD 7 0#8, bs.getD 8 0#8] := by
        rw [List.take_add, d2]; simp only [List.append_assoc, List.singleton_append]
    _ = [bs.getD 0 0#8, bs.getD 1 0#8, bs.getD 2 0#8, bs.getD 3 0#8,
         bs.getD 4 0#8, bs.getD 5 0#8, bs.getD 6 0#8, bs.getD 7 0#8, bs.getD 8 0#8] := by
        rw [List.take_add, d1, d0]; rfl

private theorem readSlice_exact {c : List (BitVec 8)} {k : Nat} (hc : c.length = k) :
    Carbon.Pure.readSlice c 0 k = c := by
  subst hc; unfold Carbon.Pure.readSlice; simp

private theorem roundtrip_u32 {c : List (BitVec 8)} (hc : c.length = 4) :
    leBytes32 (word32OfBytesLE c 0) = c := by
  rw [leBytes32_word32OfBytesLE (by omega)]
  simp only [List.drop_zero, ← hc, List.take_length]

private theorem roundtrip_u64 {c : List (BitVec 8)} (hc : c.length = 8) :
    leBytes64 (word64OfBytesLE c 0) = c := by
  rw [leBytes64_word64OfBytesLE (by omega)]
  simp only [List.drop_zero, ← hc, List.take_length]

private theorem roundtrip_u128 {c : List (BitVec 8)} (hc : c.length = 16) :
    leBytes128 (word128OfBytesLE c 0) = c := by
  rw [leBytes128_word128OfBytesLE (by omega)]
  simp only [List.drop_zero, ← hc, List.take_length]

private theorem bv_ofNat_ne {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) (hne : n ≠ m) :
    BitVec.ofNat 64 n ≠ BitVec.ofNat 64 m := by
  intro heq
  have htn := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at htn
  exact hne htn

private theorem byte_beq_false {b c : BitVec 8}
    (h : (BitVec.zeroExtend 32 b != BitVec.zeroExtend 32 c) = true) : (b == c) = false := by
  cases heq : (b == c)
  · rfl
  · rw [beq_iff_eq] at heq; subst heq; simp at h

private theorem byte_eq_of_zext32_eq {b c : BitVec 8}
    (h : BitVec.zeroExtend 32 b = BitVec.zeroExtend 32 c) : b = c := by
  ext i hi
  have hi32 : i < 32 := by omega
  have hbit := congrArg (fun x => x.getLsbD i) h
  simpa [hi, hi32] using hbit

private theorem byte_eq_of_bne_false {b c : BitVec 8}
    (h : (BitVec.zeroExtend 32 b != BitVec.zeroExtend 32 c) = false) : b = c := by
  simp only [bne_eq_false_iff_eq] at h
  exact byte_eq_of_zext32_eq h

private theorem pack_parser_ok (sretPtr : BitVec 64) (uuid : List (BitVec 8))
    (huuid16 : uuid.length = 16) :
    (ptsTo sretPtr .full uuid ∗ ptsTo (sretPtr + 16#64) .full [0xff#8]) ⊢
      UuidParserResultOwn sretPtr (some uuid) := by
  dsimp only [UuidParserResultOwn]
  have happ := Carbon.ptsTo_append (addr := sretPtr) (dq := .full)
    (bs1 := uuid) (bs2 := [0xff#8]) (by simp [huuid16])
  rw [huuid16] at happ
  exact Entails.trans (Entails.of_eq happ.symm)
    (Carbon.pure_sepConj_intro_left huuid16 Entails.rfl)

private theorem pack_parser_err (sretPtr w0 w1 : BitVec 64) (tag : BitVec 8)
    (htag : tag ≠ 0xff#8) :
    (ptsTo sretPtr .full (leBytes64 w0 ++ leBytes64 w1) ∗
      ptsTo (sretPtr + 16#64) .full [tag]) ⊢
      UuidParserResultOwn sretPtr none := by
  dsimp only [UuidParserResultOwn]
  have h16 : (leBytes64 w0 ++ leBytes64 w1).length = 16 := by simp
  have happ := Carbon.ptsTo_append (addr := sretPtr) (dq := .full)
    (bs1 := leBytes64 w0 ++ leBytes64 w1) (bs2 := [tag]) (by simp [h16])
  rw [h16] at happ
  refine Entails.trans (Entails.of_eq happ.symm) ?_
  refine Entails.trans ?_ (Carbon.sepExists_intro _ (leBytes64 w0 ++ leBytes64 w1))
  refine Entails.trans ?_ (Carbon.sepExists_intro _ tag)
  exact Carbon.pure_sepConj_intro_left ⟨h16, htag⟩ Entails.rfl

/-! ## 3. Shared `+0x02c` Hyphenated-36 Continuation (`36`, `38`, & `45` Byte Paths) -/

private theorem split_ptsTo_hyp36 (hypPtr : BitVec 64) (dq : Dfrac) (hbs : List (BitVec 8))
    (h36 : hbs.length = 36) :
    ptsTo hypPtr dq hbs =
      (ptsTo hypPtr dq (hbs.take 8) ∗
       ptsTo (hypPtr + 8#64) dq [hbs.getD 8 0#8] ∗
       ptsTo (hypPtr + 9#64) dq ((hbs.drop 9).take 4) ∗
       ptsTo (hypPtr + 13#64) dq [hbs.getD 13 0#8] ∗
       ptsTo (hypPtr + 14#64) dq ((hbs.drop 14).take 4) ∗
       ptsTo (hypPtr + 18#64) dq [hbs.getD 18 0#8] ∗
       ptsTo (hypPtr + 19#64) dq ((hbs.drop 19).take 4) ∗
       ptsTo (hypPtr + 23#64) dq [hbs.getD 23 0#8] ∗
       ptsTo (hypPtr + 24#64) dq ((hbs.drop 24).take 8) ∗
       ptsTo (hypPtr + 32#64) dq ((hbs.drop 32).take 4)) := by
  have ⟨hsplit, _⟩ := split_hyphenated36 h36
  have lc0 : (hbs.take 8).length = 8 := by simp [h36]
  have lc1 : ((hbs.drop 9).take 4).length = 4 := by simp [h36]
  have lc2 : ((hbs.drop 14).take 4).length = 4 := by simp [h36]
  have lc3 : ((hbs.drop 19).take 4).length = 4 := by simp [h36]
  have lc4a : ((hbs.drop 24).take 8).length = 8 := by simp [h36]
  have lc4b : ((hbs.drop 32).take 4).length = 4 := by simp [h36]
  conv => lhs; rw [hsplit]
  simp only [List.append_assoc]
  rw [Carbon.ptsTo_append (by simp [lc0, lc1, lc2, lc3, lc4a, lc4b]), lc0,
      Carbon.ptsTo_append (by simp [lc1, lc2, lc3, lc4a, lc4b]),
      Carbon.ptsTo_append (by simp [lc1, lc2, lc3, lc4a, lc4b]), lc1,
      Carbon.ptsTo_append (by simp [lc2, lc3, lc4a, lc4b]),
      Carbon.ptsTo_append (by simp [lc2, lc3, lc4a, lc4b]), lc2,
      Carbon.ptsTo_append (by simp [lc3, lc4a, lc4b]),
      Carbon.ptsTo_append (by simp [lc3, lc4a, lc4b]), lc3,
      Carbon.ptsTo_append (by simp [lc4a, lc4b]),
      Carbon.ptsTo_append (by simp [lc4a, lc4b]), lc4a]
  simp only [List.length_singleton, BitVec.add_assoc]
  rfl

private theorem try_parse_err_1bc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frameSrc rest : SepProp} [SepPersistent ctx]
    (rb rbCur : MachineRegs) (sretPtr hypPtr : BitVec 64) (dq : Dfrac) (hbs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom pl)
    (hsp_al : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat)
    (hsret17 : sretPtr.toNat + 17 ≤ 2 ^ 64) (h36 : hbs.length = 36)
    (hparse_none : parseHyphenated36 hbs = none)
    (hmem : rest ⊢
      ptsToUninit (rb.sp - 96#64) 64 ∗
      ptsTo (rb.sp - 96#64 + 64#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo (rb.sp - 96#64 + 80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
      StackBelow (rb.sp - 96#64) 0 ∗
      ptsToUninit sretPtr 17 ∗
      (ptsTo hypPtr dq (hbs.take 8) ∗
       ptsTo (hypPtr + 8#64) dq [hbs.getD 8 0#8] ∗
       ptsTo (hypPtr + 9#64) dq ((hbs.drop 9).take 4) ∗
       ptsTo (hypPtr + 13#64) dq [hbs.getD 13 0#8] ∗
       ptsTo (hypPtr + 14#64) dq ((hbs.drop 14).take 4) ∗
       ptsTo (hypPtr + 18#64) dq [hbs.getD 18 0#8] ∗
       ptsTo (hypPtr + 19#64) dq ((hbs.drop 19).take 4) ∗
       ptsTo (hypPtr + 23#64) dq [hbs.getD 23 0#8] ∗
       ptsTo (hypPtr + 24#64) dq ((hbs.drop 24).take 8) ∗
       ptsTo (hypPtr + 32#64) dq ((hbs.drop 32).take 4)) ∗
      frameSrc)
    (hx8 : rbCur.x8 = sretPtr) (hx19 : rbCur.x19 = hypPtr) (hsp_cur : rbCur.sp = rb.sp - 96#64)
    (hcs : Carbon.CalleeSavedPreserved
      { rb with x19 := rbCur.x19, x20 := rbCur.x20, x29 := rbCur.x29, sp := rbCur.sp } rbCur) :
    Reaches onExit
      (pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id + 0x1bc#64)
      (ctx ∗ regsOwn rbCur ∗ rest)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        Carbon.sepExists fun rb' =>
          ⌜Carbon.CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 96 ∗
          (ptsTo hypPtr dq hbs ∗ frameSrc) ∗
          UuidParserResultOwn sretPtr (parseHyphenated36 hbs)) := by
  refine Reaches.mono_pre (Carbon.sepConj_mono Entails.rfl (Carbon.sepConj_mono Entails.rfl hmem)) ?_
  have hsp_cur_al : rbCur.sp.toNat % 16 = 0 := by
    rw [hsp_cur, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (96#64).toNat ≤ rb.sp.toNat from hsp_bound))]
    change (rb.sp.toNat - 96) % 16 = 0; omega
  have _ := hsret17
  have h64_bnd := stack_slot_bound hsp_bound (off := 64) (len := 16) (by decide) (by decide)
  have h80_bnd := stack_slot_bound hsp_bound (off := 80) (len := 16) (by decide) (by decide)
  cases rbCur
  dsimp only at hx8 hx19 hsp_cur hsp_cur_al hcs ⊢
  rw [← split_ptsTo_hyp36 hypPtr dq hbs h36, hparse_none,
      Carbon.ptsToUninit_add (addr := sretPtr) (m := 16) (n := 1) (by decide),
      hx8, hx19, hsp_cur] at *
  have hd8 := hcs.d8_eq; have hd9 := hcs.d9_eq; have hd10 := hcs.d10_eq; have hd11 := hcs.d11_eq
  have hd12 := hcs.d12_eq; have hd13 := hcs.d13_eq; have hd14 := hcs.d14_eq; have hd15 := hcs.d15_eq
  have hx21 := hcs.x21_eq; have hx22 := hcs.x22_eq; have hx23 := hcs.x23_eq; have hx24 := hcs.x24_eq
  have hx25 := hcs.x25_eq; have hx26 := hcs.x26_eq; have hx27 := hcs.x27_eq; have hx28 := hcs.x28_eq
  sym_steps
  sep_rw [pack_parser_err sretPtr hypPtr (BitVec.zeroExtend 64 (BitVec.truncate 32 36#64))
    (BitVec.truncate 8 2#64) (by decide)]
  sym_stack_free
  sym_ret

private theorem try_parse_hyphenated36_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frameSrc rest : SepProp} [SepPersistent ctx]
    (rb rbCur : MachineRegs) (sretPtr hypPtr : BitVec 64) (dq : Dfrac) (hbs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom pl)
    (hcode_dec : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom pl)
    (hven94 : pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x94 = none)
    (hsp_al : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat)
    (hsret17 : sretPtr.toNat + 17 ≤ 2 ^ 64) (h36 : hbs.length = 36)
    (hhyp36 : hypPtr.toNat + 36 ≤ 2 ^ 64)
    (hmem : rest ⊢
      ptsToUninit (rb.sp - 96#64) 64 ∗
      ptsTo (rb.sp - 96#64 + 64#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo (rb.sp - 96#64 + 80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
      StackBelow (rb.sp - 96#64) 0 ∗
      ptsToUninit sretPtr 17 ∗
      ptsTo hypPtr dq hbs ∗
      frameSrc)
    (hx8 : rbCur.x8 = sretPtr) (hx19 : rbCur.x19 = hypPtr)
    (hx29 : rbCur.x29 = rb.sp - 96#64 + 64#64) (hsp_cur : rbCur.sp = rb.sp - 96#64)
    (hcs : Carbon.CalleeSavedPreserved
      { rb with x19 := rbCur.x19, x20 := rbCur.x20, x29 := rbCur.x29, sp := rbCur.sp } rbCur) :
    Reaches onExit
      (pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id + 0x2c#64)
      (ctx ∗ regsOwn rbCur ∗ rest)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        Carbon.sepExists fun rb' =>
          ⌜Carbon.CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 96 ∗
          (ptsTo hypPtr dq hbs ∗ frameSrc) ∗
          UuidParserResultOwn sretPtr (parseHyphenated36 hbs)) := by
  refine Reaches.mono_pre (Carbon.sepConj_mono Entails.rfl (Carbon.sepConj_mono Entails.rfl hmem)) ?_
  have hsp_cur_al : rbCur.sp.toNat % 16 = 0 := by
    rw [hsp_cur, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (96#64).toNat ≤ rb.sp.toNat from hsp_bound))]
    change (rb.sp.toNat - 96) % 16 = 0; omega
  have _ := hhyp36
  clear hmem
  cases rbCur
  dsimp only at hx8 hx19 hx29 hsp_cur hsp_cur_al hcs ⊢
  rw [hx8, hx19, hx29, hsp_cur] at *
  conv => arg 3; rw [split_ptsTo_hyp36 hypPtr dq hbs h36]
  sym_steps
  sym_branch hbr_d0
  · refine try_parse_err_1bc (frameSrc := frameSrc) rb _ sretPtr hypPtr dq hbs hcode hsp_al hsp_bound hsret17 h36
      (by unfold parseHyphenated36; rw [h36, byte_beq_false (c := 0x2d#8) hbr_d0]; rfl)
      ?_ ?_ ?_ ?_ ?_ <;> first | rfl | sep_perm | (cases hcs; constructor <;> assumption)
  · have hd0 := byte_eq_of_bne_false (c := 0x2d#8) hbr_d0
    sym_steps; sym_branch hbr_d1
    · refine try_parse_err_1bc (frameSrc := frameSrc) rb _ sretPtr hypPtr dq hbs hcode hsp_al hsp_bound hsret17 h36
        (by unfold parseHyphenated36; rw [h36, hd0, byte_beq_false (c := 0x2d#8) hbr_d1]; rfl)
        ?_ ?_ ?_ ?_ ?_ <;> first | rfl | sep_perm | (cases hcs; constructor <;> assumption)
    · have hd1 := byte_eq_of_bne_false (c := 0x2d#8) hbr_d1
      sym_steps; sym_branch hbr_d2
      · refine try_parse_err_1bc (frameSrc := frameSrc) rb _ sretPtr hypPtr dq hbs hcode hsp_al hsp_bound hsret17 h36
          (by unfold parseHyphenated36; rw [h36, hd0, hd1, byte_beq_false (c := 0x2d#8) hbr_d2]; rfl)
          ?_ ?_ ?_ ?_ ?_ <;> first | rfl | sep_perm | (cases hcs; constructor <;> assumption)
      · have hd2 := byte_eq_of_bne_false (c := 0x2d#8) hbr_d2
        sym_steps; sym_branch hbr_d3
        · refine try_parse_err_1bc (frameSrc := frameSrc) rb _ sretPtr hypPtr dq hbs hcode hsp_al hsp_bound hsret17 h36
            (by unfold parseHyphenated36; rw [h36, hd0, hd1, hd2, byte_beq_false (c := 0x2d#8) hbr_d3]; rfl)
            ?_ ?_ ?_ ?_ ?_ <;> first | rfl | sep_perm | (cases hcs; constructor <;> assumption)
        · have hd3 := byte_eq_of_bne_false (c := 0x2d#8) hbr_d3
          let hex32 :=
            hbs.take 8 ++ (hbs.drop 9).take 4 ++ (hbs.drop 14).take 4 ++
            (hbs.drop 19).take 4 ++ (hbs.drop 24).take 12
          have hparse_eq : parseHyphenated36 hbs = parseHex32 hex32 := by
            unfold parseHyphenated36; rw [h36, hd0, hd1, hd2, hd3]; rfl
          have ⟨_, htail12⟩ := split_hyphenated36 h36
          have lc0 : (hbs.take 8).length = 8 := by simp [h36]
          have lc1 : ((hbs.drop 9).take 4).length = 4 := by simp [h36]
          have lc2 : ((hbs.drop 14).take 4).length = 4 := by simp [h36]
          have lc3 : ((hbs.drop 19).take 4).length = 4 := by simp [h36]
          have lc4a : ((hbs.drop 24).take 8).length = 8 := by simp [h36]
          have lc4b : ((hbs.drop 32).take 4).length = 4 := by simp [h36]
          have hhex32_len : hex32.length = 32 := by
            simp [hex32, ← htail12, lc0, lc1, lc2, lc3, lc4a, lc4b]
          have hsp8_32 := stack_slot_bound hsp_bound (off := 8) (len := 32) (by decide) (by decide)
          have hsp44_17 := stack_slot_bound hsp_bound (off := 44) (len := 17) (by decide) (by decide)
          have h64_bnd := stack_slot_bound hsp_bound (off := 64) (len := 16) (by decide) (by decide)
          have h80_bnd := stack_slot_bound hsp_bound (off := 80) (len := 16) (by decide) (by decide)
          have hsplit_sp :
              ptsToUninit (rb.sp - 96#64) 64 =
                (ptsToUninit (rb.sp - 96#64) 8 ∗
                 ptsToUninit (rb.sp - 96#64 + 8#64) 8 ∗
                 ptsToUninit (rb.sp - 96#64 + 16#64) 8 ∗
                 ptsToUninit (rb.sp - 96#64 + 24#64) 4 ∗
                 ptsToUninit (rb.sp - 96#64 + 28#64) 8 ∗
                 ptsToUninit (rb.sp - 96#64 + 36#64) 4 ∗
                 ptsToUninit (rb.sp - 96#64 + 40#64) 4 ∗
                 ptsToUninit (rb.sp - 96#64 + 44#64) 17 ∗
                 ptsToUninit (rb.sp - 96#64 + 61#64) 3) := by
            rw [Carbon.ptsToUninit_add (addr := rb.sp - 96#64) (m := 8) (n := 56) (by decide),
                Carbon.ptsToUninit_add (addr := rb.sp - 96#64 + 8#64) (m := 8) (n := 48) (by decide),
                Carbon.ptsToUninit_add (addr := rb.sp - 96#64 + 8#64 + 8#64) (m := 8) (n := 40) (by decide),
                Carbon.ptsToUninit_add (addr := rb.sp - 96#64 + 8#64 + 8#64 + 8#64) (m := 4) (n := 36) (by decide),
                Carbon.ptsToUninit_add (addr := rb.sp - 96#64 + 8#64 + 8#64 + 8#64 + 4#64) (m := 8) (n := 28) (by decide),
                Carbon.ptsToUninit_add (addr := rb.sp - 96#64 + 8#64 + 8#64 + 8#64 + 4#64 + 8#64) (m := 4) (n := 24) (by decide),
                Carbon.ptsToUninit_add (addr := rb.sp - 96#64 + 8#64 + 8#64 + 8#64 + 4#64 + 8#64 + 4#64) (m := 4) (n := 20) (by decide),
                Carbon.ptsToUninit_add (addr := rb.sp - 96#64 + 8#64 + 8#64 + 8#64 + 4#64 + 8#64 + 4#64 + 4#64) (m := 17) (n := 3) (by decide)]
            simp only [BitVec.add_assoc]; rfl
          have e44 : rb.sp - 96#64 + 64#64 - 20#64 = rb.sp - 96#64 + 44#64 := by
            rw [BitVec.sub_eq_add_neg (rb.sp - 96#64 + 64#64) 20#64, BitVec.add_assoc]; rfl
          have e45_plus1 : (rb.sp - 96#64 + 44#64) + 1#64 = rb.sp - 96#64 + 45#64 := by
            rw [BitVec.add_assoc]; rfl
          rw [hsplit_sp]
          sym_steps
          try simp only [readSlice_exact lc0, readSlice_exact lc1, readSlice_exact lc2,
            readSlice_exact lc3, readSlice_exact lc4a, readSlice_exact lc4b]
          rw [roundtrip_u64 lc0, roundtrip_u32 lc1, roundtrip_u32 lc2, roundtrip_u32 lc3,
              roundtrip_u64 lc4a, roundtrip_u32 lc4b, e44]
          have hmerge_sp8 :
              (ptsTo (rb.sp - 96#64 + 8#64) .full (hbs.take 8) ∗
               ptsTo (rb.sp - 96#64 + 16#64) .full ((hbs.drop 9).take 4 ++ (hbs.drop 14).take 4) ∗
               ptsTo (rb.sp - 96#64 + 24#64) .full ((hbs.drop 19).take 4) ∗
               ptsTo (rb.sp - 96#64 + 28#64) .full ((hbs.drop 24).take 8) ∗
               ptsTo (rb.sp - 96#64 + 36#64) .full ((hbs.drop 32).take 4)) =
              ptsTo (rb.sp - 96#64 + 8#64) .full hex32 := by
            conv =>
              lhs
              rw [Carbon.ptsTo_append (addr := rb.sp - 96#64 + 16#64) (by simp [h36]), lc1]
            conv =>
              rhs
              dsimp only [hex32]
              rw [← htail12]
              simp only [List.append_assoc]
              rw [Carbon.ptsTo_append (by simp [h36]), lc0,
                  Carbon.ptsTo_append (by simp [h36]), lc1,
                  Carbon.ptsTo_append (by simp [h36]), lc2,
                  Carbon.ptsTo_append (by simp [h36]), lc3,
                  Carbon.ptsTo_append (by simp [h36]), lc4a]
            simp only [BitVec.add_assoc, Carbon.sepConj_assoc]; rfl
          sep_rw [Entails.of_eq hmerge_sp8]
          have hdec := uuid_decode_hex32_atom_ok (onExit := onExit)
            (rb.sp - 96#64 + 44#64) (rb.sp - 96#64 + 8#64) .full hex32 hcode_dec
          have hd8 := hcs.d8_eq; have hd9 := hcs.d9_eq; have hd10 := hcs.d10_eq; have hd11 := hcs.d11_eq
          have hd12 := hcs.d12_eq; have hd13 := hcs.d13_eq; have hd14 := hcs.d14_eq; have hd15 := hcs.d15_eq
          have hx21 := hcs.x21_eq; have hx22 := hcs.x22_eq; have hx23 := hcs.x23_eq; have hx24 := hcs.x24_eq
          have hx25 := hcs.x25_eq; have hx26 := hcs.x26_eq; have hx27 := hcs.x27_eq; have hx28 := hcs.x28_eq
          sym_call hdec
          sep_rw [Entails.of_eq (split_ptsTo_hyp36 hypPtr dq hbs h36).symm]
          rw [hparse_eq,
              Carbon.ptsToUninit_add (addr := sretPtr) (m := 16) (n := 1) (by decide)]
          cases hp : parseHex32 hex32 with
          | none =>
            dsimp only [UuidDecodeHex32ResultOwn]
            rw [e45_plus1]
            sym_steps
            sep_rw [pack_parser_err sretPtr hypPtr (BitVec.zeroExtend 64 (BitVec.truncate 32 36#64))
              (BitVec.truncate 8 2#64) (by decide)]
            sym_stack_free
            sym_ret
          | some uuid =>
            dsimp only [UuidDecodeHex32ResultOwn]
            sym_open_inv as ⟨huuid16⟩
            have h17_split :
                ptsTo (rb.sp - 96#64 + 44#64) .full (1#8 :: uuid) =
                  (ptsTo (rb.sp - 96#64 + 44#64) .full [1#8] ∗
                   ptsTo (rb.sp - 96#64 + 45#64) .full uuid) := by
              rw [show (1#8 :: uuid) = [1#8] ++ uuid from rfl,
                  Carbon.ptsTo_append (by simp [huuid16])]
              simp [e45_plus1]
            rw [h17_split]
            sym_steps
            try simp only [readSlice_exact huuid16]
            rw [roundtrip_u128 huuid16]
            sep_rw [pack_parser_ok sretPtr uuid huuid16]
            sym_stack_free
            sym_ret

/-! ## 4. `uuid::parser::try_parse` (`uuidParserTryParseSym`) -/

private theorem try_parse_err_1a4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx rest : SepProp} [SepPersistent ctx]
    (rb rbCur : MachineRegs) (sretPtr srcPtr lenW : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom pl)
    (hsp_al : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat)
    (hsret17 : sretPtr.toNat + 17 ≤ 2 ^ 64) (hparse_none : uuidTryParse bs = none)
    (hmem : rest ⊢
      ptsToUninit (rb.sp - 96#64) 64 ∗
      ptsTo (rb.sp - 96#64 + 64#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo (rb.sp - 96#64 + 80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
      StackBelow (rb.sp - 96#64) 0 ∗
      ptsToUninit sretPtr 17 ∗
      ptsTo srcPtr dq bs)
    (hx8 : rbCur.x8 = sretPtr) (hx19 : rbCur.x19 = srcPtr) (hx1 : rbCur.x1 = lenW)
    (hsp_cur : rbCur.sp = rb.sp - 96#64)
    (hcs : Carbon.CalleeSavedPreserved
      { rb with x19 := rbCur.x19, x20 := rbCur.x20, x29 := rbCur.x29, sp := rbCur.sp } rbCur) :
    Reaches onExit
      (pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id + 0x1a4#64)
      (ctx ∗ regsOwn rbCur ∗ rest)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        Carbon.sepExists fun rb' =>
          ⌜Carbon.CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 96 ∗
          ptsTo srcPtr dq bs ∗
          UuidParserResultOwn sretPtr (uuidTryParse bs)) := by
  refine Reaches.mono_pre (Carbon.sepConj_mono Entails.rfl (Carbon.sepConj_mono Entails.rfl hmem)) ?_
  have hsp_cur_al : rbCur.sp.toNat % 16 = 0 := by
    rw [hsp_cur, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (96#64).toNat ≤ rb.sp.toNat from hsp_bound))]
    change (rb.sp.toNat - 96) % 16 = 0; omega
  have _ := hsret17
  have h64_bnd := stack_slot_bound hsp_bound (off := 64) (len := 16) (by decide) (by decide)
  have h80_bnd := stack_slot_bound hsp_bound (off := 80) (len := 16) (by decide) (by decide)
  cases rbCur
  dsimp only at hx8 hx19 hx1 hsp_cur hsp_cur_al hcs ⊢
  rw [hparse_none, Carbon.ptsToUninit_add (addr := sretPtr) (m := 16) (n := 1) (by decide),
      hx8, hx19, hx1, hsp_cur] at *
  have hd8 := hcs.d8_eq; have hd9 := hcs.d9_eq; have hd10 := hcs.d10_eq; have hd11 := hcs.d11_eq
  have hd12 := hcs.d12_eq; have hd13 := hcs.d13_eq; have hd14 := hcs.d14_eq; have hd15 := hcs.d15_eq
  have hx21 := hcs.x21_eq; have hx22 := hcs.x22_eq; have hx23 := hcs.x23_eq; have hx24 := hcs.x24_eq
  have hx25 := hcs.x25_eq; have hx26 := hcs.x26_eq; have hx27 := hcs.x27_eq; have hx28 := hcs.x28_eq
  sym_steps
  sep_rw [pack_parser_err sretPtr srcPtr lenW 0#8 (by decide)]
  sym_stack_free
  sym_ret

private theorem list_beq_cons {x y : BitVec 8} {xs ys : List (BitVec 8)} :
    ((x :: xs) == (y :: ys)) = ((x == y) && (xs == ys)) := rfl

private theorem mono_parser_post {rb : MachineRegs} {P Q R : SepProp} (h : P ⊢ Q) :
    ∀ pc' : BitVec 64,
      (⌜pc' = rb.x30⌝ ∗
        Carbon.sepExists fun rb' =>
          ⌜Carbon.CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 96 ∗ P ∗ R) ⊢
      (⌜pc' = rb.x30⌝ ∗
        Carbon.sepExists fun rb' =>
          ⌜Carbon.CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 96 ∗ Q ∗ R) := fun _ =>
  Carbon.sepConj_mono Entails.rfl (Carbon.sepExists_mono fun _ =>
    Carbon.sepConj_mono Entails.rfl (Carbon.sepConj_mono Entails.rfl
      (Carbon.sepConj_mono Entails.rfl (Carbon.sepConj_mono h Entails.rfl))))

set_option maxHeartbeats 400000 in
theorem uuid_parser_try_parse_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom pl)
    (hcode_dec : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom pl)
    (hven94 : pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x94 = none)
    (hven154 : pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x154 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id)
      ctx
      (uuidParserTryParseSpec sretPtr srcPtr dq bs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp_al
  dsimp only [uuidParserTryParseSpec]
  refine reaches_pull_pure_4 fun ⟨hx8, hx0, hx1, hsret17, hsrc_bnd, hlen64⟩ => ?_
  subst hx8 hx0
  sym_stack_alloc 96
  sym_steps 5
  rw [hx1]
  have e80_top : rb.sp - 96#64 + 64#64 + 16#64 = rb.sp - 96#64 + 80#64 := by
    rw [BitVec.add_assoc]; rfl
  try rw [e80_top]
  by_cases h32 : bs.length = 32
  · rw [h32]
    have hsp8_17 := stack_slot_bound hsp_bound (off := 8) (len := 17) (by decide) (by decide)
    have hsplit_sp :
        ptsToUninit (rb.sp - 96#64) 64 =
          (ptsToUninit (rb.sp - 96#64) 8 ∗
           ptsToUninit (rb.sp - 96#64 + 8#64) 17 ∗
           ptsToUninit (rb.sp - 96#64 + 25#64) 39) := by
      rw [Carbon.ptsToUninit_add (addr := rb.sp - 96#64) (m := 8) (n := 56) (by decide),
          Carbon.ptsToUninit_add (addr := rb.sp - 96#64 + 8#64) (m := 17) (n := 39) (by decide)]
      simp only [BitVec.add_assoc]; rfl
    have e9 : (rb.sp - 96#64 + 8#64) + 1#64 = rb.sp - 96#64 + 9#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hsplit_sp]
    sym_steps
    have hdec := uuid_decode_hex32_atom_ok (onExit := onExit)
      (rb.sp - 96#64 + 8#64) rb.x0 dq bs hcode_dec
    sym_call hdec
    have hparse_eq : uuidTryParse bs = parseHex32 bs := by simp [uuidTryParse, h32]
    rw [hparse_eq, Carbon.ptsToUninit_add (addr := rb.x8) (m := 16) (n := 1) (by decide)]
    cases hp : parseHex32 bs with
    | none =>
      dsimp only [UuidDecodeHex32ResultOwn]
      rw [e9]; sym_steps
      sep_rw [pack_parser_err rb.x8 rb.x0 (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64))
        0#8 (by decide)]
      sym_stack_free; sym_ret
    | some uuid =>
      dsimp only [UuidDecodeHex32ResultOwn]
      sym_open_inv as ⟨huuid16⟩
      have h17_split :
          ptsTo (rb.sp - 96#64 + 8#64) .full (1#8 :: uuid) =
            (ptsTo (rb.sp - 96#64 + 8#64) .full [1#8] ∗
             ptsTo (rb.sp - 96#64 + 9#64) .full uuid) := by
        rw [show (1#8 :: uuid) = [1#8] ++ uuid from rfl,
            Carbon.ptsTo_append (by simp [huuid16])]
        simp [e9]
      rw [h17_split]; sym_steps
      try simp only [readSlice_exact huuid16]
      rw [roundtrip_u128 huuid16]
      sep_rw [pack_parser_ok rb.x8 uuid huuid16]
      sym_stack_free; sym_ret
  · by_cases h36 : bs.length = 36
    · rw [h36]; sym_steps 6
      have hparse_eq : uuidTryParse bs = parseHyphenated36 bs := by unfold uuidTryParse; rw [h36]; rfl
      rw [hparse_eq]; apply Reaches.mono_post
      case h =>
        refine try_parse_hyphenated36_tail (frameSrc := emp) rb _ rb.x8 rb.x0 dq bs
          hcode hcode_dec hven94 hsp_al hsp_bound hsret17 h36 (by simpa [h36] using hsrc_bnd)
          ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | (rw [Carbon.sepConj_emp]; sep_perm) | (constructor <;> rfl)
      case hpost => exact mono_parser_post (by rw [Carbon.sepConj_emp]; exact Entails.rfl)
    · by_cases h38 : bs.length = 38
      · rw [h38]
        have hsplit := split_braced38 h38
        have hl36 : ((bs.drop 1).take 36).length = 36 := by simp [h38]
        have hpts38 : ptsTo rb.x0 dq bs =
            (ptsTo rb.x0 dq [bs.getD 0 0#8] ∗ ptsTo (rb.x0 + 1#64) dq ((bs.drop 1).take 36) ∗
             ptsTo (rb.x0 + 37#64) dq [bs.getD 37 0#8]) := by
          conv => lhs; rw [hsplit]
          rw [List.append_assoc, Carbon.ptsTo_append (by simp [h38]),
              Carbon.ptsTo_append (by simp [h38]), hl36]
          simp only [List.length_singleton, BitVec.add_assoc]; rfl
        (conv => arg 3; rw [hpts38]); sym_steps; sym_branch hbr_b0
        · have hne0 := byte_beq_false (c := 0x7b#8) hbr_b0
          refine try_parse_err_1a4 rb _ rb.x8 rb.x0 38#64 dq bs hcode hsp_al hsp_bound hsret17
            (by unfold uuidTryParse; rw [hne0, h38]; rfl) ?_ ?_ ?_ ?_ ?_ ?_ <;>
            first | rfl | (rw [hpts38]; sep_perm) | (constructor <;> rfl)
        · have hb0 := byte_eq_of_bne_false (c := 0x7b#8) hbr_b0
          sym_steps; sym_branch hbr_b37
          · have hne37 := byte_beq_false (c := 0x7d#8) hbr_b37
            refine try_parse_err_1a4 rb _ rb.x8 rb.x0 38#64 dq bs hcode hsp_al hsp_bound hsret17
              (by unfold uuidTryParse; rw [hb0, hne37, h38]; rfl) ?_ ?_ ?_ ?_ ?_ ?_ <;>
              first | rfl | (rw [hpts38]; sep_perm) | (constructor <;> rfl)
          · have hb37 := byte_eq_of_bne_false (c := 0x7d#8) hbr_b37
            sym_steps 2
            have hparse_eq : uuidTryParse bs = parseHyphenated36 ((bs.drop 1).take 36) := by
              unfold uuidTryParse; rw [hb0, hb37, h38]; rfl
            rw [hparse_eq]
            have hhyp36 : (rb.x0 + 1#64).toNat + 36 ≤ 2 ^ 64 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]; omega
            apply Reaches.mono_post
            case h =>
              refine try_parse_hyphenated36_tail (frameSrc :=
                  ptsTo rb.x0 dq [bs.getD 0 0#8] ∗ ptsTo (rb.x0 + 37#64) dq [bs.getD 37 0#8])
                rb _ rb.x8 (rb.x0 + 1#64) dq ((bs.drop 1).take 36)
                hcode hcode_dec hven94 hsp_al hsp_bound hsret17 hl36 hhyp36
                ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | sep_perm | (constructor <;> rfl)
            case hpost => exact mono_parser_post (by rw [hpts38]; sep_perm)
      · by_cases h45 : bs.length = 45
        · rw [h45]
          have ⟨htake9, hsplit45⟩ := split_urn45 h45
          have hl36 : (bs.drop 9).length = 36 := by simp [h45]
          have hpts45 : ptsTo rb.x0 dq bs =
              (ptsTo rb.x0 dq [bs.getD 0 0#8] ∗ ptsTo (rb.x0 + 1#64) dq [bs.getD 1 0#8] ∗
               ptsTo (rb.x0 + 2#64) dq [bs.getD 2 0#8] ∗ ptsTo (rb.x0 + 3#64) dq [bs.getD 3 0#8] ∗
               ptsTo (rb.x0 + 4#64) dq [bs.getD 4 0#8] ∗ ptsTo (rb.x0 + 5#64) dq [bs.getD 5 0#8] ∗
               ptsTo (rb.x0 + 6#64) dq [bs.getD 6 0#8] ∗ ptsTo (rb.x0 + 7#64) dq [bs.getD 7 0#8] ∗
               ptsTo (rb.x0 + 8#64) dq [bs.getD 8 0#8] ∗ ptsTo (rb.x0 + 9#64) dq (bs.drop 9)) := by
            have h9 : bs =
                [bs.getD 0 0#8] ++ ([bs.getD 1 0#8] ++ ([bs.getD 2 0#8] ++
                ([bs.getD 3 0#8] ++ ([bs.getD 4 0#8] ++ ([bs.getD 5 0#8] ++
                ([bs.getD 6 0#8] ++ ([bs.getD 7 0#8] ++ ([bs.getD 8 0#8] ++ bs.drop 9)))))))) := by
              rw [hsplit45, htake9]; rfl
            conv => lhs; rw [h9]
            iterate 9 (rw [Carbon.ptsTo_append (by simp [hl36])]; simp only [List.length_singleton])
            simp only [BitVec.add_assoc]; rfl
          (conv => arg 3; rw [hpts45]); sym_steps
          have urn_err : (bs.take 9 == uuidUrnPrefix) = false → uuidTryParse bs = none := by
            intro hne; unfold uuidTryParse; rw [hne, h45]; rfl
          sym_branch hbr0
          · have hne : (bs.take 9 == uuidUrnPrefix) = false := by
              rw [htake9]; unfold uuidUrnPrefix
              simp only [list_beq_cons, byte_beq_false (c := 0x75#8) hbr0, Bool.false_and]
            refine try_parse_err_1a4 rb _ rb.x8 rb.x0 45#64 dq bs hcode hsp_al hsp_bound hsret17
              (urn_err hne) ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | (rw [hpts45]; sep_perm) | (constructor <;> rfl)
          · have hb0 := byte_eq_of_bne_false (c := 0x75#8) hbr0
            sym_steps; sym_branch hbr1
            · have hne : (bs.take 9 == uuidUrnPrefix) = false := by
                rw [htake9, hb0]; unfold uuidUrnPrefix
                simp only [list_beq_cons, byte_beq_false (c := 0x72#8) hbr1, beq_self_eq_true, Bool.true_and, Bool.false_and]
              refine try_parse_err_1a4 rb _ rb.x8 rb.x0 45#64 dq bs hcode hsp_al hsp_bound hsret17
                (urn_err hne) ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | (rw [hpts45]; sep_perm) | (constructor <;> rfl)
            · have hb1 := byte_eq_of_bne_false (c := 0x72#8) hbr1
              sym_steps; sym_branch hbr2
              · have hne : (bs.take 9 == uuidUrnPrefix) = false := by
                  rw [htake9, hb0, hb1]; unfold uuidUrnPrefix
                  simp only [list_beq_cons, byte_beq_false (c := 0x6e#8) hbr2, beq_self_eq_true, Bool.true_and, Bool.false_and]
                refine try_parse_err_1a4 rb _ rb.x8 rb.x0 45#64 dq bs hcode hsp_al hsp_bound hsret17
                  (urn_err hne) ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | (rw [hpts45]; sep_perm) | (constructor <;> rfl)
              · have hb2 := byte_eq_of_bne_false (c := 0x6e#8) hbr2
                sym_steps; sym_branch hbr3
                · have hne : (bs.take 9 == uuidUrnPrefix) = false := by
                    rw [htake9, hb0, hb1, hb2]; unfold uuidUrnPrefix
                    simp only [list_beq_cons, byte_beq_false (c := 0x3a#8) hbr3, beq_self_eq_true, Bool.true_and, Bool.false_and]
                  refine try_parse_err_1a4 rb _ rb.x8 rb.x0 45#64 dq bs hcode hsp_al hsp_bound hsret17
                    (urn_err hne) ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | (rw [hpts45]; sep_perm) | (constructor <;> rfl)
                · have hb3 := byte_eq_of_bne_false (c := 0x3a#8) hbr3
                  sym_steps; sym_branch hbr4
                  · have hne : (bs.take 9 == uuidUrnPrefix) = false := by
                      rw [htake9, hb0, hb1, hb2, hb3]; unfold uuidUrnPrefix
                      simp only [list_beq_cons, byte_beq_false (c := 0x75#8) hbr4, beq_self_eq_true, Bool.true_and, Bool.false_and]
                    refine try_parse_err_1a4 rb _ rb.x8 rb.x0 45#64 dq bs hcode hsp_al hsp_bound hsret17
                      (urn_err hne) ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | (rw [hpts45]; sep_perm) | (constructor <;> rfl)
                  · have hb4 := byte_eq_of_bne_false (c := 0x75#8) hbr4
                    sym_steps; sym_branch hbr5
                    · have hne : (bs.take 9 == uuidUrnPrefix) = false := by
                        rw [htake9, hb0, hb1, hb2, hb3, hb4]; unfold uuidUrnPrefix
                        simp only [list_beq_cons, byte_beq_false (c := 0x75#8) hbr5, beq_self_eq_true, Bool.true_and, Bool.false_and]
                      refine try_parse_err_1a4 rb _ rb.x8 rb.x0 45#64 dq bs hcode hsp_al hsp_bound hsret17
                        (urn_err hne) ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | (rw [hpts45]; sep_perm) | (constructor <;> rfl)
                    · have hb5 := byte_eq_of_bne_false (c := 0x75#8) hbr5
                      sym_steps; sym_branch hbr6
                      · have hne : (bs.take 9 == uuidUrnPrefix) = false := by
                          rw [htake9, hb0, hb1, hb2, hb3, hb4, hb5]; unfold uuidUrnPrefix
                          simp only [list_beq_cons, byte_beq_false (c := 0x69#8) hbr6, beq_self_eq_true, Bool.true_and, Bool.false_and]
                        refine try_parse_err_1a4 rb _ rb.x8 rb.x0 45#64 dq bs hcode hsp_al hsp_bound hsret17
                          (urn_err hne) ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | (rw [hpts45]; sep_perm) | (constructor <;> rfl)
                      · have hb6 := byte_eq_of_bne_false (c := 0x69#8) hbr6
                        sym_steps; sym_branch hbr7
                        · have hne : (bs.take 9 == uuidUrnPrefix) = false := by
                            rw [htake9, hb0, hb1, hb2, hb3, hb4, hb5, hb6]; unfold uuidUrnPrefix
                            simp only [list_beq_cons, byte_beq_false (c := 0x64#8) hbr7, beq_self_eq_true, Bool.true_and, Bool.false_and]
                          refine try_parse_err_1a4 rb _ rb.x8 rb.x0 45#64 dq bs hcode hsp_al hsp_bound hsret17
                            (urn_err hne) ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | (rw [hpts45]; sep_perm) | (constructor <;> rfl)
                        · have hb7 := byte_eq_of_bne_false (c := 0x64#8) hbr7
                          sym_steps; sym_branch hbr8
                          · have hne : (bs.take 9 == uuidUrnPrefix) = false := by
                              rw [htake9, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]; unfold uuidUrnPrefix
                              simp only [list_beq_cons, byte_beq_false (c := 0x3a#8) hbr8, beq_self_eq_true, Bool.true_and, Bool.false_and]
                            refine try_parse_err_1a4 rb _ rb.x8 rb.x0 45#64 dq bs hcode hsp_al hsp_bound hsret17
                              (urn_err hne) ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | (rw [hpts45]; sep_perm) | (constructor <;> rfl)
                          · have hb8 := byte_eq_of_bne_false (c := 0x3a#8) hbr8
                            sym_steps 2
                            have hpfx : bs.take 9 = uuidUrnPrefix := by
                              rw [htake9, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8]; rfl
                            have hparse_eq : uuidTryParse bs = parseHyphenated36 (bs.drop 9) := by
                              unfold uuidTryParse; rw [hpfx, h45]; rfl
                            rw [hparse_eq]
                            have hhyp36 : (rb.x0 + 9#64).toNat + 36 ≤ 2 ^ 64 := by
                              rw [BitVec.toNat_add, show (9#64 : BitVec 64).toNat = 9 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]; omega
                            apply Reaches.mono_post
                            case h =>
                              refine try_parse_hyphenated36_tail (frameSrc :=
                                  ptsTo rb.x0 dq [bs.getD 0 0#8] ∗ ptsTo (rb.x0 + 1#64) dq [bs.getD 1 0#8] ∗
                                  ptsTo (rb.x0 + 2#64) dq [bs.getD 2 0#8] ∗ ptsTo (rb.x0 + 3#64) dq [bs.getD 3 0#8] ∗
                                  ptsTo (rb.x0 + 4#64) dq [bs.getD 4 0#8] ∗ ptsTo (rb.x0 + 5#64) dq [bs.getD 5 0#8] ∗
                                  ptsTo (rb.x0 + 6#64) dq [bs.getD 6 0#8] ∗ ptsTo (rb.x0 + 7#64) dq [bs.getD 7 0#8] ∗
                                  ptsTo (rb.x0 + 8#64) dq [bs.getD 8 0#8])
                                rb _ rb.x8 (rb.x0 + 9#64) dq (bs.drop 9)
                                hcode hcode_dec hven94 hsp_al hsp_bound hsret17 hl36 hhyp36
                                ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | sep_perm | (constructor <;> rfl)
                            case hpost => exact mono_parser_post (by rw [hpts45]; sep_perm)
        · have hparse_none : uuidTryParse bs = none := by
            simp [uuidTryParse, h32, h36, h38, h45]
          have hne32 := bv_ofNat_ne hlen64 (m := 32) (by decide) h32
          have hne36 := bv_ofNat_ne hlen64 (m := 36) (by decide) h36
          have hne38 := bv_ofNat_ne hlen64 (m := 38) (by decide) h38
          have hne45 := bv_ofNat_ne hlen64 (m := 45) (by decide) h45
          sym_steps; sym_branch _hgt
          · sym_steps; sym_branch hbr38
            · exfalso; simp only [beq_iff_eq] at hbr38; exact hne38 hbr38
            · sym_steps; sym_branch hbr45
              · refine try_parse_err_1a4 rb _ rb.x8 rb.x0
                  (BitVec.ofNat 64 bs.length) dq bs hcode hsp_al hsp_bound hsret17 hparse_none
                  ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | sep_perm | (constructor <;> rfl)
              · exfalso; simp only [bne_eq_false_iff_eq] at hbr45; exact hne45 hbr45
          · sym_steps; sym_branch hbr32
            · exfalso; simp only [beq_iff_eq] at hbr32; exact hne32 hbr32
            · sym_steps; sym_branch hbr36
              · refine try_parse_err_1a4 rb _ rb.x8 rb.x0
                  (BitVec.ofNat 64 bs.length) dq bs hcode hsp_al hsp_bound hsret17 hparse_none
                  ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | sep_perm | (constructor <;> rfl)
              · exfalso; simp only [bne_eq_false_iff_eq] at hbr36; exact hne36 hbr36

theorem uuid_parser_try_parse_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hsym : pl.symAddr uuidParserTryParseSym =
      pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom pl)
    (hcode_dec : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom pl)
    (hven94 : pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x94 = none)
    (hven154 : pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x154 = none) :
    AbiCallOk onExit (pl.symAddr uuidParserTryParseSym) ctx
      (uuidParserTryParseSpec sretPtr srcPtr dq bs) := by
  rw [hsym]
  exact uuid_parser_try_parse_atom_ok sretPtr srcPtr dq bs hcode hcode_dec hven94 hven154

/-! ## 5. `Uuid::try_parse` (`uuidTryParseSym`) -/

theorem uuid_try_parse_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom pl)
    (hven18 : pl.veneerAt
      rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom.id 0x18 = none)
    (hparser : ∀ tmpPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr uuidParserTryParseSym) ctx
        (uuidParserTryParseSpec tmpPtr srcPtr dq bs)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom.id)
      ctx
      (uuidTryParseSpec outPtr srcPtr dq bs) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [uuidTryParseSpec]
  refine reaches_pull_pure_4 fun ⟨hx8, hx0, hx1, hout20, hsrc_bnd, hlen64⟩ => ?_
  subst hx8 hx0
  sym_stack_alloc 64
  have hsp8_17 := stack_slot_bound hsp_bound (off := 8) (len := 17) (by decide) (by decide)
  have hsplit_sp :
      ptsToUninit (rb.sp - 64#64) 32 =
        (ptsToUninit (rb.sp - 64#64) 8 ∗
         ptsToUninit (rb.sp - 64#64 + 8#64) 17 ∗
         ptsToUninit (rb.sp - 64#64 + 25#64) 7) := by
    rw [Carbon.ptsToUninit_add (addr := rb.sp - 64#64) (m := 8) (n := 24) (by decide),
        Carbon.ptsToUninit_add (addr := rb.sp - 64#64 + 8#64) (m := 17) (n := 7) (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have e24 : (rb.sp - 64#64 + 8#64) + 16#64 = rb.sp - 64#64 + 24#64 := by
    rw [BitVec.add_assoc]; rfl
  sym_steps
  rw [hsplit_sp, hx1]
  have hpcall := hparser (rb.sp - 64#64 + 8#64)
  sym_call hpcall
  rw [Carbon.ptsToUninit_add (addr := rb.x8) (m := 4) (n := 16) (by decide)]
  cases hres : uuidTryParse bs with
  | none =>
    dsimp only [UuidParserResultOwn, UuidTryParseResultOwn]
    sym_open_inv as ⟨errPayload, tag, herr16, htag_ne⟩
    have h17 :
        ptsTo (rb.sp - 64#64 + 8#64) .full (errPayload ++ [tag]) =
          (ptsTo (rb.sp - 64#64 + 8#64) .full errPayload ∗
           ptsTo (rb.sp - 64#64 + 24#64) .full [tag]) := by
      rw [Carbon.ptsTo_append (by simp [herr16]), herr16, e24]
    rw [h17]
    sym_steps
    sym_branch hbr_eq
    · exfalso
      simp only [beq_iff_eq] at hbr_eq
      exact htag_ne (byte_eq_of_zext32_eq (c := 0xff#8) hbr_eq)
    · sym_steps
      sym_stack_free
      sym_ret
  | some uuid =>
    dsimp only [UuidParserResultOwn, UuidTryParseResultOwn]
    sym_open_inv as ⟨huuid16⟩
    have h17 :
        ptsTo (rb.sp - 64#64 + 8#64) .full (uuid ++ [0xff#8]) =
          (ptsTo (rb.sp - 64#64 + 8#64) .full uuid ∗
           ptsTo (rb.sp - 64#64 + 24#64) .full [0xff#8]) := by
      rw [Carbon.ptsTo_append (by simp [huuid16]), huuid16, e24]
    rw [h17]
    sym_steps
    try simp only [readSlice_exact huuid16]
    rw [roundtrip_u128 huuid16]
    have hmerge20 :
        (ptsTo rb.x8 .full (leBytes32 0xffffffff#32) ∗ ptsTo (rb.x8 + 4#64) .full uuid) =
          ptsTo rb.x8 .full (leBytes32 0xffffffff#32 ++ uuid) :=
      (Carbon.ptsTo_append (by simp [huuid16])).symm
    have htrunc : BitVec.truncate 32 0xffffffffffffffff#64 = 0xffffffff#32 := rfl
    try rw [htrunc]
    sep_rw [Entails.of_eq hmerge20]
    sym_stack_free
    sym_ret

theorem uuid_try_parse_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hsym : pl.symAddr uuidTryParseSym =
      pl.atomAddr rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom.id)
    (hsym_parser : pl.symAddr uuidParserTryParseSym =
      pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom pl)
    (hcode_parser : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom pl)
    (hcode_dec : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom pl)
    (hven18 : pl.veneerAt
      rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom.id 0x18 = none)
    (hven94 : pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x94 = none)
    (hven154 : pl.veneerAt rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom.id 0x154 = none) :
    AbiCallOk onExit (pl.symAddr uuidTryParseSym) ctx
      (uuidTryParseSpec outPtr srcPtr dq bs) := by
  rw [hsym]
  exact uuid_try_parse_atom_ok outPtr srcPtr dq bs hcode hven18 fun tmpPtr =>
    uuid_parser_try_parse_sym_ok tmpPtr srcPtr dq bs
      hsym_parser hcode_parser hcode_dec hven94 hven154

end LibsignalBinary.Proofs.Wire.UuidParse
