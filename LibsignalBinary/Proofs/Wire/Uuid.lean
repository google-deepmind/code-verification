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
import ProofLib.VDec
import LibsignalBinary.Proofs.Wire.UuidAux
import GeneratedLean.VDec.WireUuidDisplayFmtDecomp

/-!
# `uuid` RFC 4122 Parsing & Formatting Verification (`LibsignalBinary.Proofs.Wire.Uuid`)

Proves `0-sorry` `AbiCallOk` (`Reaches`) contracts for `uuid::parser::decode_hex32`,
`uuid::fmt::format_simple`, and `<uuid::Uuid as core::fmt::Display>::fmt` in `GeneratedLean.WireAtoms`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.Uuid

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs ptsTo ptsToUninit regsOwn StackBelow Reaches)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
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
open LibsignalBinary.Proofs.Wire.UuidAux (formatSimpleHalfVec leBytes128_formatSimple_eq)
open VDec.Lift (
  abiCallSpec abiCallPost calleeEnvOfList calleeAbiEnvOn_2
  calleeEntryOkOn_abi_atOffsets calleeEntryOkOn_abi_atom_atOffsets
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_on
)
open GeneratedLean.VDec.WireUuidDisplayFmtDecomp (
  wireUuidDisplayFmtMachCFG wireUuidDisplayFmtHints wireUuidDisplayFmtIR wireUuidDisplayFmt_decompiled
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
    ⌜rb.x0 = outPtr ∧ rb.x1 = srcPtr ∧ outPtr.toNat + 17 ≤ 2 ^ 64 ∧
      srcPtr.toNat + 32 ≤ 2 ^ 64 ∧ src.length = 32⌝ ∗
    ptsToUninit outPtr 17 ∗ ptsTo srcPtr dq src
  post := fun _ _ => ptsTo srcPtr dq src ∗ UuidDecodeHex32ResultOwn outPtr (parseHex32 src)

/-- AAPCS64 contract for `uuid::fmt::format_simple(dstPtr, uuidPtr, upper)`. -/
@[expose] def uuidFormatSimpleSpec (dstPtr uuidPtr : BitVec 64) (dq : Dfrac)
    (uuid : List (BitVec 8)) (upperW : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dstPtr ∧ rb.x1 = uuidPtr ∧ rb.x2.truncate 32 = upperW ∧
      dstPtr.toNat + 32 ≤ 2 ^ 64 ∧ uuidPtr.toNat + 16 ≤ 2 ^ 64 ∧ uuid.length = 16⌝ ∗
    ptsToUninit dstPtr 32 ∗ ptsTo uuidPtr dq uuid
  post := fun _ _ => ptsTo uuidPtr dq uuid ∗ ptsTo dstPtr .full (uuidFormatSimple (upperW != 0#32) uuid)

private theorem merge_ptsTo_decode_ok {ctx : SepProp} {rbCur : MachineRegs} {addr : BitVec 64}
    {bs16 : List (BitVec 8)} {rest : SepProp} (h16 : bs16.length = 16) :
    (ctx ∗ regsOwn rbCur ∗ ptsTo (addr + 1#64) .full bs16 ∗ ptsTo addr .full [1#8] ∗ rest) ⊢
      (ctx ∗ regsOwn rbCur ∗ UuidDecodeHex32ResultOwn addr (some bs16) ∗ rest) := by
  dsimp only [UuidDecodeHex32ResultOwn]
  rw [show (1#8 :: bs16) = [1#8] ++ bs16 from rfl, AtomSep.ptsTo_append (by simp [h16])]; sep_frame

theorem uuid_decode_hex32_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr srcPtr : BitVec 64) (dq : Dfrac) (src : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom pl) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom.id) ctx
      (uuidDecodeHex32Spec outPtr srcPtr dq src) := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [uuidDecodeHex32Spec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hout17, hsrc32, hlen32⟩ => ?_; subst hx0 hx1
  rw [split_bytes32_as_q2 hlen32, AtomSep.ptsToUninit_add (addr := rb.x0) (m := 1) (n := 16) (by decide)]
  sym_steps; sym_branch hbr_tbz
  · sym_steps
    have hall := (hexInvalidOr_tbz_eq_all (word128OfBytesLE src 0) (word128OfBytesLE src 16)).symm.trans hbr_tbz
    have hparse : parseHex32 (leBytes128 (word128OfBytesLE src 0) ++ leBytes128 (word128OfBytesLE src 16)) =
        some (decodeHex32Bytes (leBytes128 (word128OfBytesLE src 0) ++ leBytes128 (word128OfBytesLE src 16))) := by
      unfold parseHex32; simp [hall]
    have hvec := leBytes128_decodeHex32_eq (word128OfBytesLE src 0) (word128OfBytesLE src 16) hall
    change Reaches onExit rb.x30 (ctx ∗ regsOwn _ ∗
      ptsTo (rb.x0 + 1#64) .full (leBytes128 ((Arm64.mapSimdLanes true 8
        (AtomSep.evalSimdPermuteVal true 0#2 1#3 (hexDecodeHalf (word128OfBytesLE src 0))
          (hexDecodeHalf (word128OfBytesLE src 16))) (fun lane => lane <<< 4)) |||
        AtomSep.evalSimdPermuteVal true 0#2 5#3 (hexDecodeHalf (word128OfBytesLE src 0))
          (hexDecodeHalf (word128OfBytesLE src 16)))) ∗
      ptsTo rb.x0 .full [1#8] ∗
      ptsTo rb.x1 dq (leBytes128 (word128OfBytesLE src 0) ++ leBytes128 (word128OfBytesLE src 16)) ∗
      StackBelow rb.sp 0) _
    rw [hvec, hparse]
    refine Reaches.mono_pre (merge_ptsTo_decode_ok (decodeHex32Bytes_length _)) ?_; sym_ret
  · sym_steps
    have hall_f := (hexInvalidOr_tbz_eq_all (word128OfBytesLE src 0) (word128OfBytesLE src 16)).symm.trans hbr_tbz
    rw [show parseHex32 (leBytes128 (word128OfBytesLE src 0) ++ leBytes128 (word128OfBytesLE src 16)) = none by
      unfold parseHex32; simp [hall_f]]
    dsimp only [UuidDecodeHex32ResultOwn]; sym_ret

theorem uuid_format_simple_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dstPtr uuidPtr : BitVec 64) (dq : Dfrac) (uuid : List (BitVec 8)) (upperW : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded cst16_off30Atom pl) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom.id) ctx
      (uuidFormatSimpleSpec dstPtr uuidPtr dq uuid upperW) := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [uuidFormatSimpleSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hx2, hdst32, huuid16, hlen16⟩ => ?_; subst hx0 hx1 hx2
  have huuid_split := split_bytes16_as_d2 hlen16; rw [huuid_split]; sym_steps
  have hfmt := leBytes128_formatSimple_eq (leBytes64 (word64OfBytesLE uuid 0) ++ leBytes64 (word64OfBytesLE uuid 8)) rb.x2
  rw [show word64OfBytesLE (leBytes64 (word64OfBytesLE uuid 0) ++ leBytes64 (word64OfBytesLE uuid 8)) 0 =
        word64OfBytesLE uuid 0 by rw [← huuid_split],
      show word64OfBytesLE (leBytes64 (word64OfBytesLE uuid 0) ++ leBytes64 (word64OfBytesLE uuid 8)) 8 =
        word64OfBytesLE uuid 8 by rw [← huuid_split]] at hfmt
  change Reaches onExit rb.x30 (ctx ∗ regsOwn _ ∗
    ptsTo rb.x0 .full (leBytes128 (formatSimpleHalfVec (BitVec.zeroExtend 128 (word64OfBytesLE uuid 0)) _) ++
      leBytes128 (formatSimpleHalfVec (BitVec.zeroExtend 128 (word64OfBytesLE uuid 8)) _)) ∗
    ptsTo rb.x1 dq (leBytes64 (word64OfBytesLE uuid 0) ++ leBytes64 (word64OfBytesLE uuid 8)) ∗
    StackBelow rb.sp 0) _
  rw [hfmt]; sym_ret

/-! ## 2. `<uuid::Uuid as core::fmt::Display>::fmt` -/

/-- AAPCS64 contract for `<uuid::Uuid as core::fmt::Display>::fmt(uuidPtr, fmtPtr)`. -/
@[expose] def uuidDisplayFmtSpec {σ : Type} (writeStackNeed : Nat)
    (fmtRecv : BitVec 64 → σ → Bool → SepProp) (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (uuidPtr fmtPtr : BitVec 64) (dq : Dfrac) (uuid : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := 96 + writeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = uuidPtr ∧ rb.x1 = fmtPtr ∧ uuidPtr.toNat + 16 ≤ 2 ^ 64 ∧ uuid.length = 16⌝ ∗
    ptsTo uuidPtr dq uuid ∗ fmtRecv fmtPtr s false
  post := fun _ rb' =>
    ptsTo uuidPtr dq uuid ∗ ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜onWrite s (uuidFormatHyphenatedLower uuid) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ fmtRecv fmtPtr s' failed

private theorem word32_halves_of_word64_pair {a b : List (BitVec 8)} (ha : a.length = 4) (hb : b.length = 4) :
    leBytes32 (BitVec.truncate 32 (word64OfBytesLE (a ++ b) 0)) = a ∧
    leBytes32 (BitVec.truncate 32 (word64OfBytesLE (a ++ b) 0 >>> 32)) = b := by
  have h8 : (a ++ b).length = 8 := by simp [ha, hb]
  have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := a ++ b) (off := 0) (by omega)
  simp only [List.drop_zero, ← h8, List.take_length] at hle
  constructor
  · have hlo : (leBytes64 (word64OfBytesLE (a ++ b) 0)).take 4 = leBytes32 (BitVec.truncate 32 (word64OfBytesLE (a ++ b) 0)) := by
      simp only [leBytes64, leBytes32, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]; refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_solve
    rw [← hlo, hle, List.take_append_of_le_length (by omega), ← ha, List.take_length]
  · have hhi : (leBytes64 (word64OfBytesLE (a ++ b) 0)).drop 4 = leBytes32 (BitVec.truncate 32 (word64OfBytesLE (a ++ b) 0 >>> 32)) := by
      simp only [leBytes64, leBytes32, List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true]; refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_solve
    rw [← hhi, hle, List.drop_append_of_le_length (by omega), ← ha, List.drop_length, List.nil_append]

private theorem irFnOkAllocaBounds_abi2 {fn : VDec.IR.IRFn} {callees : VDec.IR.CalleeEnv} {s : AbiSpec} {retCount : Nat}
    (h : ∀ ab a0 a1, VDec.IR.AllocaBaseBoundsOk fn.allocas ab →
      VDec.IR.IRReaches fn callees ab
        (fun rv => abiCallPost s [.i64 a0, .i64 a1] retCount rv ∗ VDec.IR.allocasUninit ab fn.allocas 0)
        fn.entry [.i64 a0, .i64 a1] (s.pre { x0 := a0, x1 := a1 } ∗ VDec.IR.allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1] retCount rv ∗ VDec.IR.allocasUninit ab [] 0
          | _ => abiCallPost s [.i64 a0, .i64 a1] retCount)) :
    VDec.IR.IRFnOkAllocaBounds fn callees (abiCallSpec 2 retCount s) := by
  intro ab args hbd
  cases hp : VDec.Lift.packArgsAux {} 0 2 args with
  | none => change VDec.IR.IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsAux {} 0 2 args) ⌜False⌝ _ ∗ _) _; rw [hp]; exact VDec.IR.IRReaches.pure_left False.elim
  | some _ =>
    rcases args with _ | ⟨v0, r1⟩; · simp [VDec.Lift.packArgsAux] at hp
    cases v0 <;> try simp [VDec.Lift.packArgsAux] at hp
    rcases r1 with _ | ⟨v1, r2⟩; · simp [VDec.Lift.packArgsAux] at hp
    cases v1 <;> try simp [VDec.Lift.packArgsAux] at hp
    rcases r2 with _ | _; · exact h ab _ _ hbd
    simp [VDec.Lift.packArgsAux] at hp

private theorem forget_display_buf56 (p : BitVec 64) (hyp : List (BitVec 8)) (h36 : hyp.length = 36) (w : BitVec 32) :
    (ptsTo p .full hyp ∗ ptsToUninit (p + 36#64) 12 ∗ AtomSep.ptsToU32 (p + 48#64) .full w ∗ ptsToUninit (p + 52#64) 4) ⊢
      |==> ptsToUninit p 56 := by
  have hu36 : ptsTo p .full hyp ⊢ |==> ptsToUninit p 36 := by rw [← h36]; exact AtomSep.ptsTo_uninit_of_full p hyp
  have hu4 : AtomSep.ptsToU32 (p + 48#64) .full w ⊢ |==> ptsToUninit (p + 48#64) 4 := by
    dsimp only [AtomSep.ptsToU32]; simpa using AtomSep.ptsTo_uninit_of_full (p + 48#64) (leBytes32 w)
  refine Entails.trans (AtomSep.sepConj_mono hu36 (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono hu4 Entails.rfl))) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.bupd_frame_r _ _))) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.bupd_frame_l _ _)) (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_))
  rw [AtomSep.ptsToUninit_add (addr := p) (m := 36) (n := 20) (by decide),
      AtomSep.ptsToUninit_add (addr := p + 36#64) (m := 12) (n := 8) (by decide),
      AtomSep.ptsToUninit_add (addr := p + 36#64 + 12#64) (m := 4) (n := 4) (by decide),
      show p + 36#64 + 12#64 = p + 48#64 by bv_solve, show p + 48#64 + 4#64 = p + 52#64 by bv_solve]; exact Entails.rfl

theorem uuid_display_fmt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (writeStackNeed : Nat) (fmtRecv : BitVec 64 → σ → Bool → SepProp)
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (uuidPtr fmtPtr : BitVec 64) (dq : Dfrac) (uuid : List (BitVec 8)) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom pl)
    (hcode_fs : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded cst16_off30Atom pl)
    (hven_fs : pl.veneerAt rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id 0x20 = none)
    (hven_ws : pl.veneerAt rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id 0x74 = none)
    (hwrite_str : ∀ strPtr : BitVec 64, AbiCallOk onExit (pl.symAddr formatterWriteStrSym) ctx
        (formatterWriteStrSpec writeStackNeed fmtRecv onWrite fmtPtr strPtr .full (uuidFormatHyphenatedLower uuid) s)) :
    AbiCallOk onExit (pl.atomAddr rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id) ctx
      (uuidDisplayFmtSpec writeStackNeed fmtRecv onWrite uuidPtr fmtPtr dq uuid s) := by
  let callees := calleeEnvOfList pl wireUuidDisplayFmtMachCFG.symSigs
    [fun sp => ∃ strPtr, sp = abiCallSpec 3 1 (formatterWriteStrSpec writeStackNeed fmtRecv onWrite fmtPtr strPtr .full (uuidFormatHyphenatedLower uuid) s),
     fun sp => ∃ dstPtr, sp = abiCallSpec 3 0 (uuidFormatSimpleSpec dstPtr uuidPtr dq uuid 0#32)]
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_on
    rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom
    wireUuidDisplayFmtMachCFG wireUuidDisplayFmtHints wireUuidDisplayFmtIR callees
    (uuidDisplayFmtSpec writeStackNeed fmtRecv onWrite uuidPtr fmtPtr dq uuid s)
    2 1 writeStackNeed hcode wireUuidDisplayFmt_decompiled (by decide) rfl (by decide) (by decide)
    (by dsimp [uuidDisplayFmtSpec, wireUuidDisplayFmtHints]) ⟨fun _ => rfl, fun _ _ => rfl⟩ ?_ ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  · refine calleeAbiEnvOn_2
      (calleeEntryOkOn_abi_atOffsets [0x74] (by rfl)
        (fun off h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hven_ws)
        (fun _ ⟨strPtr, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [formatterWriteStrSpec]; omega, hwrite_str strPtr⟩) (by decide))
      (calleeEntryOkOn_abi_atom_atOffsets [0x20] (by rfl)
        (fun off h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hven_fs)
        (fun _ ⟨dstPtr, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [uuidFormatSimpleSpec]; omega,
          uuid_format_simple_atom_ok dstPtr uuidPtr dq uuid 0#32 hcode_fs hro⟩) (by decide))
  · refine irFnOkAllocaBounds_abi2 fun ab x0 x1 hbd => ?_
    dsimp only [uuidDisplayFmtSpec, wireUuidDisplayFmtIR]
    have hab56 : (ab 0).toNat + 56 ≤ 2 ^ 64 := Nat.le_trans (hbd 0 56 rfl).2 (by unfold USER_VA_LIMIT; omega)
    rw [show VDec.IR.allocasUninit ab [56] 0 = ptsToUninit (ab 0) 56 from AtomSep.sepConj_emp _]
    ir_pure_left ⟨hx0, hx1, huuid16, hlen16⟩; subst x0 x1
    have hab_sp : ptsToUninit (ab 0) 56 = (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 4 ∗
        ptsToUninit (ab 0 + 36#64) 12 ∗ ptsToUninit (ab 0 + 48#64) 4 ∗ ptsToUninit (ab 0 + 52#64) 4) := by
      rw [AtomSep.ptsToUninit_add (addr := ab 0) (m := 32) (n := 24) (by decide),
          AtomSep.ptsToUninit_add (addr := ab 0 + 32#64) (m := 4) (n := 20) (by decide),
          AtomSep.ptsToUninit_add (addr := ab 0 + 32#64 + 4#64) (m := 12) (n := 8) (by decide),
          AtomSep.ptsToUninit_add (addr := ab 0 + 32#64 + 4#64 + 12#64) (m := 4) (n := 4) (by decide)]
      simp only [BitVec.add_assoc]; rfl
    ir_enter; ir_sep_rw [hab_sp]; ir_steps
    ir_call (uuidFormatSimpleSpec (ab 0) uuidPtr dq uuid 0#32)
    · let bs := uuidFormatSimple false uuid; have hbs32 : bs.length = 32 := uuidFormatSimple_length false uuid
      let c0 := bs.take 8; let c8 := (bs.drop 8).take 4; let c12 := (bs.drop 12).take 4
      let c16 := (bs.drop 16).take 4; let c20 := (bs.drop 20).take 8; let c28 := (bs.drop 28).take 4
      have hc0 : c0.length = 8 := by simp [c0, hbs32]
      have hc8 : c8.length = 4 := by simp [c8, hbs32]
      have hc12 : c12.length = 4 := by simp [c12, hbs32]
      have hc16 : c16.length = 4 := by simp [c16, hbs32]
      have hc20 : c20.length = 8 := by simp [c20, hbs32]
      have hc28 : c28.length = 4 := by simp [c28, hbs32]
      have hsplit32 : ptsTo (ab 0) .full bs = (ptsTo (ab 0) .full c0 ∗ ptsTo (ab 0 + 8#64) .full (c8 ++ c12) ∗
          ptsTo (ab 0 + 16#64) .full c16 ∗ ptsTo (ab 0 + 20#64) .full c20 ∗ ptsTo (ab 0 + 28#64) .full c28) := by
        have h1 : bs = c0 ++ ((c8 ++ c12) ++ (c16 ++ (c20 ++ c28))) := by
          have h := (List.take_of_length_le (l := bs) (i := 32) (by omega)).symm
          have hs : ∀ a b, bs.take (a + b) = bs.take a ++ (bs.drop a).take b := fun _ _ => List.take_add
          rw [show (32 : Nat) = 28 + 4 from rfl, hs, show (28 : Nat) = 20 + 8 from rfl, hs,
              show (20 : Nat) = 16 + 4 from rfl, hs, show (16 : Nat) = 12 + 4 from rfl, hs,
              show (12 : Nat) = 8 + 4 from rfl, hs] at h
          simpa only [c0, c8, c12, c16, c20, c28, List.append_assoc] using h
        rw [h1,
            AtomSep.ptsTo_append (bs1 := c0) (by simp [hc0, hc8, hc12, hc16, hc20, hc28]),
            AtomSep.ptsTo_append (bs1 := c8 ++ c12) (by simp [hc8, hc12, hc16, hc20, hc28]),
            AtomSep.ptsTo_append (bs1 := c16) (by simp [hc16, hc20, hc28]),
            AtomSep.ptsTo_append (bs1 := c20) (by simp [hc20, hc28])]
        simp only [List.length_append, hc0, hc8, hc12, hc16, hc20, BitVec.add_assoc]; rfl
      ir_sep_rw [hsplit32]; repeat ir_step_mem
      have hmerge36 : (ptsTo (ab 0) .full (leBytes64 (word64OfBytesLE c0 0)) ∗ ptsTo (ab 0 + 8#64) .full [0x2d#8] ∗
          ptsTo (ab 0 + 9#64) .full (leBytes32 (BitVec.truncate 32 (word64OfBytesLE (c8 ++ c12) 0))) ∗
          ptsTo (ab 0 + 13#64) .full [0x2d#8] ∗
          AtomSep.ptsToU32 (ab 0 + 14#64) .full (BitVec.truncate 32 (word64OfBytesLE (c8 ++ c12) 0 >>> 32)) ∗
          ptsTo (ab 0 + 18#64) .full [0x2d#8] ∗ AtomSep.ptsToU32 (ab 0 + 19#64) .full (word32OfBytesLE c16 0) ∗
          ptsTo (ab 0 + 23#64) .full [0x2d#8] ∗ AtomSep.ptsToU64 (ab 0 + 24#64) .full (word64OfBytesLE c20 0) ∗
          AtomSep.ptsToU32 (ab 0 + 32#64) .full (word32OfBytesLE c28 0)) = ptsTo (ab 0) .full (uuidFormatHyphenatedLower uuid) := by
        dsimp only [AtomSep.ptsToU64, AtomSep.ptsToU32, AtomSep.ptsToU8]
        obtain ⟨hwlo, hwhi⟩ := word32_halves_of_word64_pair hc8 hc12
        rw [show leBytes64 (word64OfBytesLE c0 0) = c0 by rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; simp [c0, List.take_take],
            show leBytes32 (word32OfBytesLE c16 0) = c16 by rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)]; simp [c16, List.take_take],
            show leBytes64 (word64OfBytesLE c20 0) = c20 by rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; simp [c20, List.take_take],
            show leBytes32 (word32OfBytesLE c28 0) = c28 by rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)]; simp [c28, List.take_take],
            hwlo, hwhi]
        have hdrop20 : bs.drop 20 = c20 ++ c28 := by
          have h := (List.take_of_length_le (l := bs.drop 20) (i := 12) (by simp [hbs32])).symm
          rw [show (12 : Nat) = 8 + 4 from rfl, List.take_add, List.drop_drop] at h; exact h
        rw [show uuidFormatHyphenatedLower uuid = c0 ++ ([0x2d#8] ++ (c8 ++ ([0x2d#8] ++ (c12 ++ ([0x2d#8] ++ (c16 ++ ([0x2d#8] ++ (c20 ++ c28)))))))) by
          dsimp only [uuidFormatHyphenatedLower, c0, c8, c12, c16]; rw [← hdrop20]; simp only [List.append_assoc]; rfl]
        iterate 9 (rw [AtomSep.ptsTo_append (by simp [hc0, hc8, hc12, hc16, hc20, hc28])])
        simp only [hc0, hc8, hc12, hc16, hc20, List.length_singleton, BitVec.add_assoc]; rfl
      ir_sep_rw [hmerge36]
      ir_call (formatterWriteStrSpec writeStackNeed fmtRecv onWrite fmtPtr (ab 0) .full (uuidFormatHyphenatedLower uuid) s) with rvW
      · ir_exists failed; ir_exists s'; ir_pure_left ⟨hw, hrv⟩
        ir_sep_apply (forget_display_buf56 (ab 0) (uuidFormatHyphenatedLower uuid) (uuidFormatHyphenatedLower_length uuid) (word32OfBytesLE c28 0))
        ir_steps; dsimp only [abiCallPost, uuidDisplayFmtSpec]
        refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_right _ (AtomSep.sepExists_intro _ failed)))
        refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_right _ (AtomSep.sepExists_intro _ s')))
        exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_right _ (AtomSep.pure_sepConj_intro_left ⟨hw, hrv⟩ Entails.rfl)))
      · exact ⟨ab 0, rfl⟩
      · exact ⟨rfl, rfl, by rw [uuidFormatHyphenatedLower_length]; rfl, by rw [uuidFormatHyphenatedLower_length]; omega⟩
    · exact ⟨ab 0, rfl⟩
    · exact ⟨rfl, rfl, rfl, by omega, huuid16, hlen16⟩

theorem uuid_display_fmt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (writeStackNeed : Nat) (fmtRecv : BitVec 64 → σ → Bool → SepProp)
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (uuidPtr fmtPtr : BitVec 64) (dq : Dfrac) (uuid : List (BitVec 8)) (s : σ)
    (hsym : pl.symAddr uuidDisplayFmtSym = pl.atomAddr rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom pl)
    (hcode_fs : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded cst16_off30Atom pl)
    (hven_fs : pl.veneerAt rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id 0x20 = none)
    (hven_ws : pl.veneerAt rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id 0x74 = none)
    (hwrite_str : ∀ strPtr : BitVec 64, AbiCallOk onExit (pl.symAddr formatterWriteStrSym) ctx
        (formatterWriteStrSpec writeStackNeed fmtRecv onWrite fmtPtr strPtr .full (uuidFormatHyphenatedLower uuid) s)) :
    AbiCallOk onExit (pl.symAddr uuidDisplayFmtSym) ctx
      (uuidDisplayFmtSpec writeStackNeed fmtRecv onWrite uuidPtr fmtPtr dq uuid s) := by
  rw [hsym]; exact uuid_display_fmt_atom_ok writeStackNeed fmtRecv onWrite uuidPtr fmtPtr dq uuid s hcode hcode_fs hro hven_fs hven_ws hwrite_str

end LibsignalBinary.Proofs.Wire.Uuid
