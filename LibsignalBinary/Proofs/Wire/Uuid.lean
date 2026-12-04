/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.WireAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.UuidDefs
import ProofLib.SymExec.BlockChunk
import LibsignalBinary.Proofs.Wire.UuidAux

/-!
# `uuid` RFC 4122 Parsing & Formatting Verification (`LibsignalBinary.Proofs.Wire.Uuid`)

Proves `0-sorry` `AbiCallOk` (`Reaches`) contracts for the `uuid` subsystem in
`GeneratedLean.WireAtoms` (`LibsignalBinary`):
1. `uuid::parser::decode_hex32` (`_RNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32`)
2. `uuid::parser::try_parse` (`_RNvNtCs5kWHGNG4FWL_4uuid6parser9try_parse`)
3. `uuid::Uuid::try_parse` (`_RNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parse`)
4. `uuid::fmt::format_simple` (`_RNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simple`)
5. `<uuid::Uuid as core::fmt::Display>::fmt`
   (`_RNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmt`)
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.Uuid

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToUninit regsOwn StackBelow Reaches
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Wire (
  rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom
  rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom
  rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom
  cst16_off30Atom
)
open LibsignalBinary.Proofs.Wire.UuidDefs (
  reaches_pull_pure_4 split_bytes32_as_q2 split_bytes16_as_d2
  hexDecodeHalf hexInvalidOr_tbz_eq_all leBytes128_decodeHex32_eq
)
open LibsignalBinary.Proofs.Wire.UuidAux (
  formatSimpleHalfVec leBytes128_formatSimple_eq stack_slot_bound
  leBytes32_word32_4 leBytes64_word64_8 leBytes32_word32_8_0 leBytes32_word32_8_4
  trunc8_45_eq_2d trunc8_45_raw_eq_2d elim_list32 insertUuidHyphens uuid_display_fmt_tail_60
)

export LibsignalBinary.Proofs.Wire.UuidDefs (
  uuidParserTryParseSym uuidTryParseSym uuidDisplayFmtSym formatterWriteStrSym UuidCodeCtx
)
export LibsignalBinary.Proofs.Wire.UuidDefs (
  instSepPersistentUuidCodeCtx isAsciiHexByte decodeHexNibble encodeHexNibble decodeHex32Bytes
)
export LibsignalBinary.Proofs.Wire.UuidDefs (
  decodeHex32Bytes_length parseHex32 parseHyphenated36 uuidUrnPrefix uuidTryParse
)
export LibsignalBinary.Proofs.Wire.UuidDefs (
  uuidFormatSimple uuidFormatSimple_length uuidFormatHyphenatedLower uuidFormatHyphenatedLower_length
  UuidDecodeHex32ResultOwn
)
export LibsignalBinary.Proofs.Wire.UuidDefs (
  UuidParserResultOwn UuidTryParseResultOwn formatterWriteStrSpec
  formatterWriteStrSpec_frameX16 formatterWriteStrSpec_frameX30
)

/-! ## 1. `uuid::parser::decode_hex32` & `uuid::fmt::format_simple` -/

/-- AAPCS64 contract for `uuid::parser::decode_hex32(outPtr, srcPtr)`. -/
@[expose] def uuidDecodeHex32Spec (outPtr srcPtr : BitVec 64) (dq : Dfrac)
    (src : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧
      rb.x1 = srcPtr ∧
      outPtr.toNat + 17 ≤ 2 ^ 64 ∧
      srcPtr.toNat + 32 ≤ 2 ^ 64 ∧
      src.length = 32⌝ ∗
    ptsToUninit outPtr 17 ∗
    ptsTo srcPtr dq src
  post := fun _ _ =>
    ptsTo srcPtr dq src ∗
    UuidDecodeHex32ResultOwn outPtr (parseHex32 src)

/-- AAPCS64 contract for `uuid::fmt::format_simple(dstPtr, uuidPtr, upper)`. -/
@[expose] def uuidFormatSimpleSpec (dstPtr uuidPtr : BitVec 64) (dq : Dfrac)
    (uuid : List (BitVec 8)) (upperW : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dstPtr ∧
      rb.x1 = uuidPtr ∧
      rb.x2.truncate 32 = upperW ∧
      dstPtr.toNat + 32 ≤ 2 ^ 64 ∧
      uuidPtr.toNat + 16 ≤ 2 ^ 64 ∧
      uuid.length = 16⌝ ∗
    ptsToUninit dstPtr 32 ∗
    ptsTo uuidPtr dq uuid
  post := fun _ _ =>
    ptsTo uuidPtr dq uuid ∗
    ptsTo dstPtr .full (uuidFormatSimple (upperW != 0#32) uuid)

theorem uuidDecodeHex32Spec_frameX16 (outPtr srcPtr : BitVec 64) (dq : Dfrac)
    (src : List (BitVec 8)) :
    (uuidDecodeHex32Spec outPtr srcPtr dq src).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem uuidDecodeHex32Spec_frameX30 (outPtr srcPtr : BitVec 64) (dq : Dfrac)
    (src : List (BitVec 8)) :
    (uuidDecodeHex32Spec outPtr srcPtr dq src).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem uuidFormatSimpleSpec_frameX16 (dstPtr uuidPtr : BitVec 64) (dq : Dfrac)
    (uuid : List (BitVec 8)) (upperW : BitVec 32) :
    (uuidFormatSimpleSpec dstPtr uuidPtr dq uuid upperW).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem uuidFormatSimpleSpec_frameX30 (dstPtr uuidPtr : BitVec 64) (dq : Dfrac)
    (uuid : List (BitVec 8)) (upperW : BitVec 32) :
    (uuidFormatSimpleSpec dstPtr uuidPtr dq uuid upperW).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem merge_ptsTo_decode_ok {ctx : SepProp} {rbCur : MachineRegs} {addr : BitVec 64}
    {bs16 : List (BitVec 8)} {rest : SepProp} (h16 : bs16.length = 16) :
    (ctx ∗ regsOwn rbCur ∗ ptsTo (addr + 1#64) .full bs16 ∗ ptsTo addr .full [1#8] ∗ rest) ⊢
      (ctx ∗ regsOwn rbCur ∗ UuidDecodeHex32ResultOwn addr (some bs16) ∗ rest) := by
  dsimp only [UuidDecodeHex32ResultOwn]
  rw [show (1#8 :: bs16) = [1#8] ++ bs16 from rfl, Carbon.ptsTo_append (by simp [h16])]
  sep_frame

theorem uuid_decode_hex32_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr srcPtr : BitVec 64) (dq : Dfrac) (src : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom.id)
      ctx
      (uuidDecodeHex32Spec outPtr srcPtr dq src) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [uuidDecodeHex32Spec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hout17, hsrc32, hlen32⟩ => ?_
  subst hx0 hx1
  have hsrc_split : src = leBytes128 (word128OfBytesLE src 0) ++ leBytes128 (word128OfBytesLE src 16) :=
    split_bytes32_as_q2 hlen32
  have hout_split : ptsToUninit rb.x0 17 =
      (ptsToUninit rb.x0 1 ∗ ptsToUninit (rb.x0 + 1#64) 16) :=
    Carbon.ptsToUninit_add (addr := rb.x0) (m := 1) (n := 16) (by decide)
  rw [hsrc_split, hout_split]
  sym_steps
  sym_branch hbr_tbz
  · sym_steps
    have hall :
        (leBytes128 (word128OfBytesLE src 0) ++ leBytes128 (word128OfBytesLE src 16)).all
          isAsciiHexByte = true :=
      (hexInvalidOr_tbz_eq_all (word128OfBytesLE src 0) (word128OfBytesLE src 16)).symm.trans hbr_tbz
    have hparse :
        parseHex32 (leBytes128 (word128OfBytesLE src 0) ++ leBytes128 (word128OfBytesLE src 16)) =
          some (decodeHex32Bytes
            (leBytes128 (word128OfBytesLE src 0) ++ leBytes128 (word128OfBytesLE src 16))) := by
      unfold parseHex32; simp [hall]
    have hvec :
        leBytes128
          ((Arm64.mapSimdLanes true 8
              (Carbon.evalSimdPermuteVal true 0#2 1#3
                (hexDecodeHalf (word128OfBytesLE src 0))
                (hexDecodeHalf (word128OfBytesLE src 16)))
              (fun lane => lane <<< 4)) |||
            Carbon.evalSimdPermuteVal true 0#2 5#3
              (hexDecodeHalf (word128OfBytesLE src 0))
              (hexDecodeHalf (word128OfBytesLE src 16))) =
          decodeHex32Bytes
            (leBytes128 (word128OfBytesLE src 0) ++ leBytes128 (word128OfBytesLE src 16)) :=
      leBytes128_decodeHex32_eq (word128OfBytesLE src 0) (word128OfBytesLE src 16) hall
    change Reaches onExit rb.x30
      (ctx ∗ regsOwn _ ∗
        ptsTo (rb.x0 + 1#64) .full
          (leBytes128
            ((Arm64.mapSimdLanes true 8
                (Carbon.evalSimdPermuteVal true 0#2 1#3
                  (hexDecodeHalf (word128OfBytesLE src 0))
                  (hexDecodeHalf (word128OfBytesLE src 16)))
                (fun lane => lane <<< 4)) |||
              Carbon.evalSimdPermuteVal true 0#2 5#3
                (hexDecodeHalf (word128OfBytesLE src 0))
                (hexDecodeHalf (word128OfBytesLE src 16)))) ∗
        ptsTo rb.x0 .full [1#8] ∗
        ptsTo rb.x1 dq (leBytes128 (word128OfBytesLE src 0) ++ leBytes128 (word128OfBytesLE src 16)) ∗
        StackBelow rb.sp 0) _
    rw [hvec, hparse]
    refine Reaches.mono_pre (merge_ptsTo_decode_ok (decodeHex32Bytes_length _)) ?_
    sym_ret
  · sym_steps
    have hall_false :
        (leBytes128 (word128OfBytesLE src 0) ++ leBytes128 (word128OfBytesLE src 16)).all
          isAsciiHexByte = false :=
      (hexInvalidOr_tbz_eq_all (word128OfBytesLE src 0) (word128OfBytesLE src 16)).symm.trans hbr_tbz
    have hparse :
        parseHex32 (leBytes128 (word128OfBytesLE src 0) ++ leBytes128 (word128OfBytesLE src 16)) =
          none := by
      unfold parseHex32; simp [hall_false]
    rw [hparse]
    dsimp only [UuidDecodeHex32ResultOwn]
    sym_ret

theorem uuid_format_simple_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dstPtr uuidPtr : BitVec 64) (dq : Dfrac) (uuid : List (BitVec 8)) (upperW : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded cst16_off30Atom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom.id)
      ctx
      (uuidFormatSimpleSpec dstPtr uuidPtr dq uuid upperW) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [uuidFormatSimpleSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hx2, hdst32, huuid16, hlen16⟩ => ?_
  subst hx0 hx1 hx2
  have huuid_split : uuid = leBytes64 (word64OfBytesLE uuid 0) ++ leBytes64 (word64OfBytesLE uuid 8) :=
    split_bytes16_as_d2 hlen16
  rw [huuid_split]
  sym_steps
  have hw0 :
      word64OfBytesLE (leBytes64 (word64OfBytesLE uuid 0) ++ leBytes64 (word64OfBytesLE uuid 8)) 0 =
        word64OfBytesLE uuid 0 := by rw [← huuid_split]
  have hw8 :
      word64OfBytesLE (leBytes64 (word64OfBytesLE uuid 0) ++ leBytes64 (word64OfBytesLE uuid 8)) 8 =
        word64OfBytesLE uuid 8 := by rw [← huuid_split]
  have hfmt :=
    leBytes128_formatSimple_eq
      (leBytes64 (word64OfBytesLE uuid 0) ++ leBytes64 (word64OfBytesLE uuid 8)) rb.x2
  rw [hw0, hw8] at hfmt
  change Reaches onExit rb.x30
    (ctx ∗ regsOwn _ ∗
      ptsTo rb.x0 .full
        (leBytes128
          (formatSimpleHalfVec (BitVec.zeroExtend 128 (word64OfBytesLE uuid 0)) _) ++
          leBytes128
            (formatSimpleHalfVec (BitVec.zeroExtend 128 (word64OfBytesLE uuid 8)) _)) ∗
      ptsTo rb.x1 dq (leBytes64 (word64OfBytesLE uuid 0) ++ leBytes64 (word64OfBytesLE uuid 8)) ∗
      StackBelow rb.sp 0) _
  rw [hfmt]
  sym_ret

/-! ## 2. `<uuid::Uuid as core::fmt::Display>::fmt` -/

/-- AAPCS64 contract for `<uuid::Uuid as core::fmt::Display>::fmt(uuidPtr, fmtPtr)`. -/
@[expose] def uuidDisplayFmtSpec {σ : Type} (writeStackNeed : Nat)
    (fmtRecv : BitVec 64 → σ → Bool → SepProp)
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (uuidPtr fmtPtr : BitVec 64) (dq : Dfrac) (uuid : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := 96 + writeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = uuidPtr ∧
      rb.x1 = fmtPtr ∧
      uuidPtr.toNat + 16 ≤ 2 ^ 64 ∧
      uuid.length = 16⌝ ∗
    ptsTo uuidPtr dq uuid ∗
    fmtRecv fmtPtr s false
  post := fun _ rb' =>
    ptsTo uuidPtr dq uuid ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜onWrite s (uuidFormatHyphenatedLower uuid) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      fmtRecv fmtPtr s' failed

theorem uuidDisplayFmtSpec_frameX16 {σ : Type} (writeStackNeed : Nat)
    (fmtRecv : BitVec 64 → σ → Bool → SepProp)
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (uuidPtr fmtPtr : BitVec 64) (dq : Dfrac) (uuid : List (BitVec 8)) (s : σ) :
    (uuidDisplayFmtSpec writeStackNeed fmtRecv onWrite uuidPtr fmtPtr dq uuid s).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem uuidDisplayFmtSpec_frameX30 {σ : Type} (writeStackNeed : Nat)
    (fmtRecv : BitVec 64 → σ → Bool → SepProp)
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (uuidPtr fmtPtr : BitVec 64) (dq : Dfrac) (uuid : List (BitVec 8)) (s : σ) :
    (uuidDisplayFmtSpec writeStackNeed fmtRecv onWrite uuidPtr fmtPtr dq uuid s).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

local macro "norm_fmt_buf" : tactic => `(tactic| (
  conv =>
    arg 3
    dsimp only [Carbon.Pure.readSlice, Carbon.Pure.writeSlice,
      List.length, List.take, List.drop, List.nil_append, List.cons_append]
  repeat rw [Carbon.truncate32_zeroExtend64]
  repeat rw [leBytes32_word32_8_0]
  repeat rw [leBytes32_word32_8_4]
  repeat rw [leBytes32_word32_4]
  repeat rw [leBytes64_word64_8]
  repeat rw [trunc8_45_eq_2d]
  repeat rw [trunc8_45_raw_eq_2d]
  conv =>
    arg 3
    dsimp only [Carbon.Pure.readSlice, Carbon.Pure.writeSlice,
      List.length, List.take, List.drop, List.nil_append, List.cons_append]
))

theorem uuid_display_fmt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (writeStackNeed : Nat)
    (fmtRecv : BitVec 64 → σ → Bool → SepProp)
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (uuidPtr fmtPtr : BitVec 64) (dq : Dfrac) (uuid : List (BitVec 8)) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom pl)
    (hcode_fs : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded cst16_off30Atom pl)
    (hven_fs : pl.veneerAt
      rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id
      0x20 = none)
    (hven_ws : pl.veneerAt
      rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id
      0x74 = none)
    (hwrite_str : ∀ strPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr formatterWriteStrSym) ctx
        (formatterWriteStrSpec writeStackNeed fmtRecv onWrite
          fmtPtr strPtr .full (uuidFormatHyphenatedLower uuid) s)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id)
      ctx
      (uuidDisplayFmtSpec writeStackNeed fmtRecv onWrite uuidPtr fmtPtr dq uuid s) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [uuidDisplayFmtSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, huuid16, hlen16⟩ => ?_
  subst hx0 hx1
  sym_stack_alloc 96
  sym_steps
  have hsp_bound : 96 ≤ rb.sp.toNat := by assumption
  have hdst32 : (rb.sp - 96#64 + 8#64).toNat + 32 ≤ 2 ^ 64 :=
    stack_slot_bound hsp_bound (by decide) (by decide)
  have hdst36 : (rb.sp - 96#64 + 8#64).toNat + 36 ≤ 2 ^ 64 :=
    stack_slot_bound hsp_bound (by decide) (by decide)
  have hsplit64 :
      ptsToUninit (rb.sp - 96#64) 64 =
        (ptsToUninit (rb.sp - 96#64) 8 ∗
         ptsToUninit (rb.sp - 96#64 + 8#64) 32 ∗
         ptsToUninit (rb.sp - 96#64 + 40#64) 4 ∗
         ptsToUninit (rb.sp - 96#64 + 44#64) 12 ∗
         ptsToUninit (rb.sp - 96#64 + 56#64) 4 ∗
         ptsToUninit (rb.sp - 96#64 + 60#64) 4) := by
    rw [Carbon.ptsToUninit_add (addr := rb.sp - 96#64) (m := 8) (n := 56) (by decide),
        Carbon.ptsToUninit_add (addr := rb.sp - 96#64 + 8#64) (m := 32) (n := 24) (by decide),
        Carbon.ptsToUninit_add (addr := rb.sp - 96#64 + 8#64 + 32#64) (m := 4) (n := 20) (by decide),
        Carbon.ptsToUninit_add (addr := rb.sp - 96#64 + 8#64 + 32#64 + 4#64) (m := 12) (n := 8) (by decide),
        Carbon.ptsToUninit_add (addr := rb.sp - 96#64 + 8#64 + 32#64 + 4#64 + 12#64) (m := 4) (n := 4) (by decide)]
    simp only [Carbon.atomAddr_add_off_add]
  rw [hsplit64]
  have hfs :=
    uuid_format_simple_atom_ok (onExit := onExit) (rb.sp - 96#64 + 8#64) rb.x0 dq uuid 0#32 hcode_fs hro
  sym_call hfs
  have hhyp : uuidFormatHyphenatedLower uuid = insertUuidHyphens (uuidFormatSimple false uuid) := rfl
  rw [hhyp] at hwrite_str ⊢
  revert hwrite_str
  refine elim_list32 (uuidFormatSimple_length false uuid)
    fun b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 hwrite_str => ?_
  sym_steps; norm_fmt_buf
  try (sym_steps; norm_fmt_buf)
  try (sym_steps; norm_fmt_buf)
  try (sym_steps; norm_fmt_buf)
  try (sym_steps; norm_fmt_buf)
  exact uuid_display_fmt_tail_60 writeStackNeed fmtRecv onWrite dq uuid s rb _
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    hcode hven_ws _hsp hsp_bound hdst36 hwrite_str
    rfl rfl rfl rfl rfl rfl rfl
    (by
      have hcs := ‹Carbon.CalleeSavedPreserved _ _›
      exact {
        x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq })
    rfl

theorem uuid_display_fmt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (writeStackNeed : Nat)
    (fmtRecv : BitVec 64 → σ → Bool → SepProp)
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (uuidPtr fmtPtr : BitVec 64) (dq : Dfrac) (uuid : List (BitVec 8)) (s : σ)
    (hsym : pl.symAddr uuidDisplayFmtSym =
      pl.atomAddr
        rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom pl)
    (hcode_fs : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded cst16_off30Atom pl)
    (hven_fs : pl.veneerAt
      rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id
      0x20 = none)
    (hven_ws : pl.veneerAt
      rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id
      0x74 = none)
    (hwrite_str : ∀ strPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr formatterWriteStrSym) ctx
        (formatterWriteStrSpec writeStackNeed fmtRecv onWrite
          fmtPtr strPtr .full (uuidFormatHyphenatedLower uuid) s)) :
    AbiCallOk onExit (pl.symAddr uuidDisplayFmtSym) ctx
      (uuidDisplayFmtSpec writeStackNeed fmtRecv onWrite uuidPtr fmtPtr dq uuid s) := by
  rw [hsym]
  exact uuid_display_fmt_atom_ok writeStackNeed fmtRecv onWrite uuidPtr fmtPtr dq uuid s
    hcode hcode_fs hro hven_fs hven_ws hwrite_str

end LibsignalBinary.Proofs.Wire.Uuid
