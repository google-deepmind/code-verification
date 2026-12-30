/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Base64SimdX86.Generated.Base64X86Atoms
public import CaseStudies.Base64SimdX86.Proofs.StreamContract
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
import CaseStudies.Base64SimdX86.Generated.Base64X86Ssse3DecodeCerts
import CaseStudies.Base64SimdX86.Proofs.DataTables
import CaseStudies.Base64SimdX86.Proofs.Base64StreamBridge
import CaseStudies.Base64SimdX86.Proofs.Base64SimdPure
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers

/-!
# SSSE3 Base64 Stream Decoder Proof (`CaseStudies.Base64SimdX86.Proofs.Ssse3Decode`)

- **Role:** Untrusted machine-code proof (`Role::Proof`, zero `sorry`, standard axioms only).
- **Target:** `base64_stream_decode_ssse3` (`base64_stream_decode_ssse3Atom` /
  `base64_stream_decode_ssse3LowerCert`) satisfies `streamDecodeFnSpec` over arbitrary
  `pl : LinkPlacement` whenever `c.ssse3 = true`.
- **Architecture:** Tier-1 zero-separation-logic `BufReaches` over `BufRawSem.ofArch x86V4Arch`
  with a 2-slot kept `Mem2RegPlan` for the 3-byte stack-spilled struct padding, proved bottom-up:
  1. Epilogues & Duff's-device bytewise tail (`B6`, `B73..B105`) matching `duffDecode`;
  2. 32-bit lookup-table loop & binary remainder (`B5`, `B27..B41`, `B46..B56`, `B58..B64`)
     via `dec32_step_slice`;
  3. 128-bit SSSE3 SIMD 8× loop & binary remainder (`B11..B26`, `B42..B45`, `B57..B63`,
     `B65..B72`) via `ssse3_dec_step_slice` and `decValidMask128_eq_zero_of_pmovmskb`;
  4. Entry dispatch (`B0`, `B2..B4`), `X86AtomEnvExtOk` wiring under `ctx ∗ X86.cpuOwn c`, and
     persistent `X86.cpuOwn c` peeling to export `base64_stream_decode_ssse3_fnSpecAt`.
-/

set_option autoImplicit false

namespace CaseStudies.Base64SimdX86.Proofs.Ssse3Decode

open AtomSep AtomSep.ObjLink
open CaseStudies.Base64SimdX86.Base64
open CaseStudies.Base64SimdX86.Proofs
open CaseStudies.Base64SimdX86.Proofs.DataTables
open CaseStudies.Base64SimdX86.Proofs.Base64StreamBridge
open CaseStudies.Base64SimdX86.Proofs.Base64SimdPure
open CaseStudies.Base64SimdX86.X86
open CaseStudies.Base64SimdX86.Generated.Base64X86Ssse3DecodeCerts
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open ProofLib.X86.Program
open _root_.X86.ObjLink
open scoped _root_.X86.SepNotation

/-! ## Section 1: Pure BitVec, Byte-Buffer, and SSSE3 Algebraic Helpers -/

private theorem updateBytes_length {bs patch : List (BitVec 8)} {off : Nat}
    (h : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  unfold updateBytes
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

private theorem updateBytes_take_prefix {bs outPfx patch : List (BitVec 8)} {m : Nat}
    (hTake : bs.take outPfx.length = outPfx)
    (hBound : outPfx.length + patch.length ≤ bs.length)
    (hm : m ≤ patch.length) :
    (updateBytes bs outPfx.length patch).take (outPfx.length + m) = outPfx ++ patch.take m := by
  unfold updateBytes
  have h1 : (bs.take outPfx.length).length = outPfx.length := by simp; omega
  rw [List.append_assoc, List.take_append, h1, List.take_of_length_le (by omega), hTake]
  rw [show outPfx.length + m - outPfx.length = m by omega]
  rw [List.take_append_of_le_length hm]

private theorem list_set_take_prefix {bs outPfx : List (BitVec 8)} {b : BitVec 8}
    (hTake : bs.take outPfx.length = outPfx)
    (hLt : outPfx.length < bs.length) :
    (bs.set outPfx.length b).take (outPfx.length + 1) = outPfx ++ [b] := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_set, List.length_append, List.length_singleton]
    omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_set]
    by_cases hi : i < outPfx.length
    · have hne : outPfx.length ≠ i := by omega
      simp only [hne, ↓reduceIte]
      rw [List.getElem_append_left hi]
      have := congrArg (fun l => l[i]?) hTake
      simp only [List.getElem?_take, hi, ↓reduceIte,
        List.getElem?_eq_getElem (by omega : i < bs.length),
        List.getElem?_eq_getElem hi, Option.some.injEq] at this
      exact this
    · have heq : i = outPfx.length := by
        simp only [List.length_append, List.length_singleton] at h2; omega
      subst heq
      simp

private theorem align16_and_mask_eq_zero {a : BitVec 64} (h : a.toNat % 16 = 0) :
    (a &&& 0xf#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h15 : (0xf#64).toNat = 15 := rfl
  rw [h15, Nat.and_two_pow_sub_one_eq_mod a.toNat 4]
  simpa using h

private theorem leBytes128_decLutRoll_lo64_zext :
    (AsmCore.word64OfBytesLE (AsmCore.leBytes128 decLutRoll) 0).zeroExtend 128 = decLutRoll := by
  decide +kernel

private theorem pmovmskbAux_hi_false (v : BitVec 128) :
    ∀ (k : Nat) (acc : BitVec 64), k ≤ 16 →
      (∀ i, 16 ≤ i → acc.getLsbD i = false) →
      ∀ i, 16 ≤ i → (_root_.X86.computePmovmskbAux v k acc).getLsbD i = false := by
  intro k
  induction k with
  | zero => intro acc _ hacc i hi; simpa [_root_.X86.computePmovmskbAux] using hacc i hi
  | succ k ih =>
      intro acc hk hacc
      unfold _root_.X86.computePmovmskbAux
      apply ih _ (by omega)
      intro i hi
      split
      · simp [hacc i hi]
        intro _ _
        omega
      · simp [hacc i hi]

private theorem pmovmskb_trunc32_zero_iff (v : BitVec 128) :
    ((_root_.X86.computePmovmskbAux v 16 0#64).truncate 32 = 0#32) ↔
      _root_.X86.computePmovmskbAux v 16 0#64 = 0#64 := by
  have hHi := pmovmskbAux_hi_false v 16 0#64 (by omega) (fun i _ => by simp)
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h16 : i < 16
    · have h1 := congrArg (fun x => x.getLsbD i) h
      simpa [BitVec.truncate, BitVec.getLsbD_setWidth, show i < 32 by omega] using h1
    · simpa using hHi i (by omega)
  · intro h; simp [h]

private theorem computePackedInt_pcmpeqb_comm (a b : BitVec 128) :
    _root_.X86.computePackedInt (.pcmpeq .b8) a b =
      _root_.X86.computePackedInt (.pcmpeq .b8) b a := by
  apply eq_of_xmmLane_eq (w := 8) (by omega) (by omega)
  intro i hi
  simp only [_root_.X86.computePackedInt, _root_.X86.SseElemSize.bits,
    _root_.X86.SseElemSize.lanes]
  rw [xmmLane_packLanes (by omega) (by omega) (by omega),
      xmmLane_packLanes (by omega) (by omega) (by omega)]
  by_cases h : _root_.X86.xmmLane a 8 i == _root_.X86.xmmLane b 8 i
  · have heq : _root_.X86.xmmLane a 8 i = _root_.X86.xmmLane b 8 i := beq_iff_eq.mp h
    simp [heq]
  · have hne : _root_.X86.xmmLane a 8 i ≠ _root_.X86.xmmLane b 8 i := by
      intro heq; exact h (beq_iff_eq.mpr heq)
    have h2 : (_root_.X86.xmmLane b 8 i == _root_.X86.xmmLane a 8 i) = false :=
      beq_false_of_ne (Ne.symm hne)
    simp [h, h2]

private theorem computePackedInt_paddb_comm (a b : BitVec 128) :
    _root_.X86.computePackedInt (.padd .b8) a b =
      _root_.X86.computePackedInt (.padd .b8) b a := by
  apply eq_of_xmmLane_eq (w := 8) (by omega) (by omega)
  intro i hi
  simp only [_root_.X86.computePackedInt, _root_.X86.SseElemSize.bits,
    _root_.X86.SseElemSize.lanes]
  rw [xmmLane_packLanes (by omega) (by omega) (by omega),
      xmmLane_packLanes (by omega) (by omega) (by omega)]
  exact BitVec.add_comm _ _

private theorem decValidMask128_elf_order (str : BitVec 128) :
    _root_.X86.computePackedIntExt .pshufb decLutLo (decMask0F &&& str) &&&
      _root_.X86.computePackedIntExt .pshufb decLutHi
        (_root_.X86.computeSseShift (.psrl .d32) str 4 &&& decMaskHiElf) =
      decValidMask128 decMaskHiElf decMask0F str := by
  unfold decValidMask128 decLoNibbles128 decHiNibbles128
  rw [BitVec.and_comm decMask0F str]

private theorem decValidMask128_elf_order_r (str : BitVec 128) :
    _root_.X86.computePackedIntExt .pshufb decLutLo (str &&& decMask0F) &&&
      _root_.X86.computePackedIntExt .pshufb decLutHi
        (_root_.X86.computeSseShift (.psrl .d32) str 4 &&& decMaskHiElf) =
      decValidMask128 decMaskHiElf decMask0F str := rfl

private theorem decKernel128_elf_order (str : BitVec 128) :
    _root_.X86.computePackedIntExt .pshufb
      (_root_.X86.computePackedIntExt .pmaddwd
        (_root_.X86.computePackedIntExt .pmaddubsw
          (_root_.X86.computePackedInt (.padd .b8)
            (_root_.X86.computePackedIntExt .pshufb decLutRoll
              (_root_.X86.computePackedInt (.padd .b8)
                (_root_.X86.computeSseShift (.psrl .d32) str 4 &&& decMaskHiElf)
                (_root_.X86.computePackedInt (.pcmpeq .b8) str decMask2F)))
            str)
          decMul1)
        decMul2)
      decShufMask =
    decReshuffle128 decShufMask (decTranslate128 decMaskHiElf str) := by
  unfold decReshuffle128 decTranslate128 decHiNibbles128
  rw [computePackedInt_paddb_comm (_root_.X86.computeSseShift (.psrl .d32) str 4 &&& decMaskHiElf)]
  rw [computePackedInt_paddb_comm _ str]

private theorem decKernel128_elf_order2 (str : BitVec 128) :
    _root_.X86.computePackedIntExt .pshufb
      (_root_.X86.computePackedIntExt .pmaddwd
        (_root_.X86.computePackedIntExt .pmaddubsw
          (_root_.X86.computePackedInt (.padd .b8)
            (_root_.X86.computePackedIntExt .pshufb decLutRoll
              (_root_.X86.computePackedInt (.padd .b8)
                (_root_.X86.computeSseShift (.psrl .d32) str 4 &&& decMaskHiElf)
                (_root_.X86.computePackedInt (.pcmpeq .b8) decMask2F str)))
            str)
          decMul1)
        decMul2)
      decShufMask =
    decReshuffle128 decShufMask (decTranslate128 decMaskHiElf str) := by
  rw [computePackedInt_pcmpeqb_comm decMask2F str]
  exact decKernel128_elf_order str

private theorem state_bytes_len (bytes flags : BitVec 32) (carry : BitVec 8)
    (p0 p1 p2 : BitVec 8) :
    (base64StateBytes bytes flags carry [p0, p1, p2]).length = 12 := by
  simp [base64StateBytes]

private theorem state_read_init (p0 p1 p2 : BitVec 8) :
    let bs := base64StateBytes 0#32 0#32 0#8 [p0, p1, p2]
    AsmCore.word32OfBytesLE bs 0 = 0#32 ∧
    AsmCore.word32OfBytesLE bs 4 = 0#32 ∧
    bs[8]'(by simp [bs, state_bytes_len]) = 0#8 ∧
    bs[11]'(by simp [bs, state_bytes_len]) = p2 ∧
    AsmCore.word16OfBytesLE bs 9 = AsmCore.word16OfBytesLE [p0, p1] 0 := by
  simp [base64StateBytes, AsmCore.leBytes32, AsmCore.word32OfBytesLE, AsmCore.word16OfBytesLE]

private theorem list_len12 {α : Type} : ∀ {l : List α}, l.length = 12 →
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11,
      l = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11], _ =>
      ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, rfl⟩

private theorem word16OfBytesLE_two_leBytes16 (p0 p1 : BitVec 8) :
    AsmCore.leBytes16 (AsmCore.word16OfBytesLE [p0, p1] 0) = [p0, p1] := by
  simp only [AsmCore.leBytes16, AsmCore.word16OfBytesLE, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, show i < 8 by omega,
      Nat.zero_add, decide_true, Bool.true_and, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, show i < 8 by omega,
      show ¬(8 + i < 8) by omega, show 8 + i - 8 = i by omega, decide_true, Bool.true_and,
      ↓reduceIte]

private theorem state_write_ok_b100 (bs0 : List (BitVec 8)) (hLen : bs0.length = 12)
    (bytes flags : BitVec 32) (carry p0 p1 p2 : BitVec 8) :
    let q : BitVec 64 := evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64
      (.insertBits .w64 32 32) [.int .w64 (bytes.zeroExtend 64), .int .w64 (flags.zeroExtend 64)]
        |>.as64
    let bs1 := updateBytes bs0 0 (AsmCore.leBytes64 q)
    let bs2 := bs1.set 8 carry
    let bs3 := bs2.set 11 p2
    let bs4 := updateBytes bs3 9 (AsmCore.leBytes16 (AsmCore.word16OfBytesLE [p0, p1] 0))
    bs4 = base64StateBytes bytes flags carry [p0, p1, p2] := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, rfl⟩ := list_len12 hLen
  dsimp only [updateBytes, evalCorePureOp, Val.asInt, Val.as64, argAt, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
  rw [word16OfBytesLE_two_leBytes16]
  simp only [base64StateBytes, AsmCore.leBytes64, AsmCore.leBytes32,
    List.length_cons, List.length_nil, List.take, List.drop, List.set,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  have hMask32 : ∀ j < 32, (4294967295#64).getLsbD j = true := by
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi
     simp only [bvInsertBits, W.bits, BitVec.zeroExtend, BitVec.getLsbD_extractLsb',
       BitVec.getLsbD_or, BitVec.getLsbD_and,
       BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
     simp [show i < 8 by omega, show i < 32 by omega, show i < 64 by omega,
           show 8 + i < 32 by omega, show 16 + i < 32 by omega, show 24 + i < 32 by omega,
           show 8 + i < 64 by omega, show 16 + i < 64 by omega, show 24 + i < 64 by omega,
           
           
           show 32 ≤ 32 + i by omega, show 32 ≤ 40 + i by omega,
           show 32 ≤ 48 + i by omega, show 32 ≤ 56 + i by omega,
           show 32 + i - 32 = i by omega, show 40 + i - 32 = 8 + i by omega,
           show 48 + i - 32 = 16 + i by omega, show 56 + i - 32 = 24 + i by omega,
           show 32 + i < 64 by omega, show 40 + i < 64 by omega,
           show 48 + i < 64 by omega, show 56 + i < 64 by omega,
           show ¬(32 + i < 32) by omega, show ¬(40 + i < 32) by omega,
           show ¬(48 + i < 32) by omega, show ¬(56 + i < 32) by omega,
           hMask32 i (by omega), hMask32 (8 + i) (by omega),
           hMask32 (16 + i) (by omega), hMask32 (24 + i) (by omega)])

private theorem state_write_ok_b103 (bs0 : List (BitVec 8)) (hLen : bs0.length = 12)
    (bytes flags : BitVec 32) (carry p0 p1 p2 : BitVec 8) :
    let bs1 := updateBytes bs0 0 (AsmCore.leBytes32 bytes)
    let bs2 := bs1.set 8 carry
    let bs3 := bs2.set 11 p2
    let bs4 := updateBytes bs3 9 (AsmCore.leBytes16 (AsmCore.word16OfBytesLE [p0, p1] 0))
    let bs5 := updateBytes bs4 4 (AsmCore.leBytes32 flags)
    bs5 = base64StateBytes bytes flags carry [p0, p1, p2] := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, rfl⟩ := list_len12 hLen
  dsimp only [updateBytes]
  rw [word16OfBytesLE_two_leBytes16]
  simp [base64StateBytes, AsmCore.leBytes32]

/-! ## Section 2: Tier-1 Plan, `BufRawSem`, Static Context, and Raw Steppers -/

private abbrev ssse3DecFn : V4Fn := base64_stream_decode_ssse3L2Fn

private def ssse3DecPlan : Mem2RegPlan where
  fields := []
  kept := [{ slot := 0, off := 124, len := 2 }, { slot := 0, off := 126, len := 1 }]
  entryAbs := []

private theorem ssse3DecPlan_valid : checkMem2Reg ssse3DecFn ssse3DecPlan = true := by
  decide +kernel

private abbrev ssse3DecPfn : PromotedFn := promoteFn ssse3DecFn ssse3DecPlan

private def ssse3BufRawSem : BufRawSem :=
  BufRawSem.ofArch x86V4Arch (mkCallCfg none)

private def ssse3SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 1  => pl.atomAddr cst16_offe0Atom.id
  | 2  => pl.atomAddr cst16_off0Atom.id
  | 3  => pl.atomAddr cst16_off10Atom.id
  | 4  => pl.atomAddr cst16_off90Atom.id
  | 5  => pl.atomAddr cst16_off40Atom.id
  | 6  => pl.atomAddr cst16_off60Atom.id
  | 7  => pl.atomAddr cst16_offf0Atom.id
  | 8  => pl.atomAddr cst16_off80Atom.id
  | 9  => pl.atomAddr cst16_offd0Atom.id
  | 10 => pl.atomAddr base64_table_dec_32bit_d1Atom.id
  | 11 => pl.atomAddr base64_table_dec_32bit_d0Atom.id
  | 12 => pl.atomAddr base64_table_dec_32bit_d2Atom.id
  | 13 => pl.atomAddr base64_table_dec_32bit_d3Atom.id
  | 14 => pl.atomAddr base64_table_dec_8bitAtom.id
  | _  => 0#64

private def ssse3EnvCtx (pl : LinkPlacement) : ProofLib.X86.V4.X86EnvCtx where
  symAddr := ssse3SymAddr pl
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

private def ssse3RoCells (pl : LinkPlacement) : BufMem :=
  [ .init (pl.atomAddr cst16_offe0Atom.id) .discarded (AsmCore.leBytes128 decMaskHiElf)
  , .init (pl.atomAddr cst16_off0Atom.id)  .discarded (AsmCore.leBytes128 decLutHi)
  , .init (pl.atomAddr cst16_off10Atom.id) .discarded (AsmCore.leBytes128 decMask0F)
  , .init (pl.atomAddr cst16_off90Atom.id) .discarded (AsmCore.leBytes128 decLutLo)
  , .init (pl.atomAddr cst16_off40Atom.id) .discarded (AsmCore.leBytes128 decMask2F)
  , .init (pl.atomAddr cst16_off60Atom.id) .discarded (AsmCore.leBytes128 decLutRoll)
  , .init (pl.atomAddr cst16_offf0Atom.id) .discarded (AsmCore.leBytes128 decMul1)
  , .init (pl.atomAddr cst16_off80Atom.id) .discarded (AsmCore.leBytes128 decMul2)
  , .init (pl.atomAddr cst16_offd0Atom.id) .discarded (AsmCore.leBytes128 decShufMask)
  , .init (pl.atomAddr base64_table_dec_32bit_d1Atom.id) .discarded base64_table_dec_32bit_d1Atom.bytes
  , .init (pl.atomAddr base64_table_dec_32bit_d0Atom.id) .discarded base64_table_dec_32bit_d0Atom.bytes
  , .init (pl.atomAddr base64_table_dec_32bit_d2Atom.id) .discarded base64_table_dec_32bit_d2Atom.bytes
  , .init (pl.atomAddr base64_table_dec_32bit_d3Atom.id) .discarded base64_table_dec_32bit_d3Atom.bytes
  , .init (pl.atomAddr base64_table_dec_8bitAtom.id)     .discarded base64_table_dec_8bitAtom.bytes ]

private structure Ssse3Ctx where
  pl         : LinkPlacement
  ab         : AllocaId → BitVec 64
  statePtr   : BitVec 64
  srcPtr     : BitVec 64
  outPtr     : BitVec 64
  outlenPtr  : BitVec 64
  srcBytes   : List (BitVec 8)
  outlenInit : BitVec 64
  p0         : BitVec 8
  p1         : BitVec 8
  p2         : BitVec 8
  hSrcLen    : srcBytes.length < 2 ^ 61
  hAlign1    : (pl.atomAddr cst16_offe0Atom.id &&& 0xf#64) = 0#64
  hAlign2    : (pl.atomAddr cst16_off0Atom.id  &&& 0xf#64) = 0#64
  hAlign3    : (pl.atomAddr cst16_off10Atom.id &&& 0xf#64) = 0#64
  hAlign4    : (pl.atomAddr cst16_off90Atom.id &&& 0xf#64) = 0#64
  hAlign5    : (pl.atomAddr cst16_off40Atom.id &&& 0xf#64) = 0#64
  hAlign7    : (pl.atomAddr cst16_offf0Atom.id &&& 0xf#64) = 0#64
  hAlign8    : (pl.atomAddr cst16_off80Atom.id &&& 0xf#64) = 0#64
  hAlign9    : (pl.atomAddr cst16_offd0Atom.id &&& 0xf#64) = 0#64

private abbrev Ssse3Ctx.rbp (C : Ssse3Ctx) : BitVec 64 := C.ab 0 + 168#64
private abbrev Ssse3Ctx.srclen64 (C : Ssse3Ctx) : BitVec 64 := BitVec.ofNat 64 C.srcBytes.length

private def Ssse3Ctx.mkMem (C : Ssse3Ctx) (stBs outBs : List (BitVec 8)) (ol : BitVec 64) : BufMem :=
  [ .init C.statePtr .full stBs
  , .init C.srcPtr .discarded C.srcBytes
  , .init C.outPtr .full outBs
  , .init C.outlenPtr .full (AsmCore.leBytes64 ol)
  , .init (C.ab 0 + 124#64) .full [C.p0, C.p1]
  , .init (C.ab 0 + 126#64) .full [C.p2] ] ++ ssse3RoCells C.pl

private def Ssse3Ctx.initMem (C : Ssse3Ctx) (outInit : List (BitVec 8)) : BufMem :=
  [ .init C.statePtr .full (base64StateBytes 0#32 0#32 0#8 [C.p0, C.p1, C.p2])
  , .init C.srcPtr .discarded C.srcBytes
  , .init C.outPtr .full outInit
  , .init C.outlenPtr .full (AsmCore.leBytes64 C.outlenInit)
  , .uninit (C.ab 0 + 124#64) 2
  , .uninit (C.ab 0 + 126#64) 1 ] ++ ssse3RoCells C.pl

private def Ssse3Ctx.DecodeStop (C : Ssse3Ctx) (out : StepOutcome) (m' : BufMem) : Prop :=
  ∃ (ret64 : BitVec 64) (bytesAfter flagsAfter : BitVec 32) (carryAfter : BitVec 8)
    (outAfter : List (BitVec 8)) (outlenAfter : BitVec 64) (nrs : RegEnv),
    out = .ret [.int .w64 ret64] nrs ∧
    m' = C.mkMem (base64StateBytes bytesAfter flagsAfter carryAfter [C.p0, C.p1, C.p2])
      outAfter outlenAfter ∧
    outAfter.length = decodedBufCap C.srcBytes.length ∧
    (∀ decoded, decode C.srcBytes = some decoded →
      ret64.truncate 32 = 1#32 ∧ bytesAfter = 0#32 ∧
      outAfter.take decoded.length = decoded ∧
      outlenAfter = BitVec.ofNat 64 decoded.length) ∧
    (decode C.srcBytes = none →
      ret64.truncate 32 = 0#32 ∨ bytesAfter ≠ 0#32)

private abbrev Ssse3Ctx.Reaches (C : Ssse3Ctx) (b : BlockId) (vs : List Val) (m : BufMem) : Prop :=
  BufReaches ssse3DecPfn (ssse3SymAddr C.pl) C.ab 0#64 C.DecodeStop b vs [] m ssse3BufRawSem

-- Unified deterministic raw-op stepper for the 11 SSSE3 / SSE2 `RawId`s used here.
private def evalRawVal : RawId → List Val → Option Val
  | 0,   [.v128 a, .v128 b]     => some (.v128 (a ^^^ b))
  | 11,  [.v128 a, .v128 b]     => some (.v128 (_root_.X86.computePackedIntExt .pshufb a b))
  | 12,  [.v128 a, .v128 b]     => some (.v128 (a &&& b))
  | 22,  [.int .w64 a]          => some (.v128 (a.zeroExtend 128))
  | 25,  [.v128 a, .v128 b]     => some (.v128 (_root_.X86.computePackedInt (.pcmpeq .b8) a b))
  | 28,  [.v128 a, .v128 b]     => some (.v128 (_root_.X86.computePackedInt (.pcmpgt .b8) a b))
  | 31,  [.v128 a]              => some (.int .w64 (_root_.X86.computePmovmskbAux a 16 0#64))
  | 32,  [.v128 a, .v128 b]     => some (.v128 (_root_.X86.computePackedInt (.padd .b8) a b))
  | 62,  [.v128 a, .int .w64 c] => some (.v128 (_root_.X86.computeSseShift (.psrl .d32) a c.toNat))
  | 114, [.v128 a, .v128 b]     => some (.v128 (_root_.X86.computePackedIntExt .pmaddubsw a b))
  | 115, [.v128 a, .v128 b]     => some (.v128 (_root_.X86.computePackedIntExt .pmaddwd a b))
  | _,   _                      => none

private theorem step_raw_val {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {id : RawId} {argVars : List VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {m : BufMem} {Q : α → BufMem → Prop} {ins : List Val} {out : Val}
    (hIns : envGetList env argVars = ins)
    (hEv : evalRawVal id ins = some out)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (out :: env) regs k) Q ssse3BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw id argVars) :: rest) env regs k) Q ssse3BufRawSem := by
  match id, ins with
  | 0,   [.v128 a, .v128 b]     => cases hEv; exact buf_step_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) rfl hIns (fun _ h => by simpa [ssse3BufRawSem, BufRawSem.ofArch, x86V4Arch, x86V4ArchWith, x86IslandSpec, x86RawRel, argAt] using h) hCont
  | 11,  [.v128 a, .v128 b]     => cases hEv; exact buf_step_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) rfl hIns (fun _ h => by simpa [ssse3BufRawSem, BufRawSem.ofArch, x86V4Arch, x86V4ArchWith, x86IslandSpec, x86RawRel, argAt] using h) hCont
  | 12,  [.v128 a, .v128 b]     => cases hEv; exact buf_step_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) rfl hIns (fun _ h => by simpa [ssse3BufRawSem, BufRawSem.ofArch, x86V4Arch, x86V4ArchWith, x86IslandSpec, x86RawRel, argAt] using h) hCont
  | 22,  [.int .w64 a]          => cases hEv; exact buf_step_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) rfl hIns (fun _ h => by simpa [ssse3BufRawSem, BufRawSem.ofArch, x86V4Arch, x86V4ArchWith, x86IslandSpec, x86RawRel, argAt] using h) hCont
  | 25,  [.v128 a, .v128 b]     => cases hEv; exact buf_step_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) rfl hIns (fun _ h => by simpa [ssse3BufRawSem, BufRawSem.ofArch, x86V4Arch, x86V4ArchWith, x86IslandSpec, x86RawRel, argAt] using h) hCont
  | 28,  [.v128 a, .v128 b]     => cases hEv; exact buf_step_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) rfl hIns (fun _ h => by simpa [ssse3BufRawSem, BufRawSem.ofArch, x86V4Arch, x86V4ArchWith, x86IslandSpec, x86RawRel, argAt] using h) hCont
  | 31,  [.v128 a]              => cases hEv; exact buf_step_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTys := [.int .w64]) rfl hIns (fun _ h => by simpa [ssse3BufRawSem, BufRawSem.ofArch, x86V4Arch, x86V4ArchWith, x86IslandSpec, x86RawRel, argAt] using h) hCont
  | 32,  [.v128 a, .v128 b]     => cases hEv; exact buf_step_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) rfl hIns (fun _ h => by simpa [ssse3BufRawSem, BufRawSem.ofArch, x86V4Arch, x86V4ArchWith, x86IslandSpec, x86RawRel, argAt] using h) hCont
  | 62,  [.v128 a, .int .w64 c] => cases hEv; exact buf_step_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) rfl hIns (fun _ h => by simpa [ssse3BufRawSem, BufRawSem.ofArch, x86V4Arch, x86V4ArchWith, x86IslandSpec, x86RawRel, argAt] using h) hCont
  | 114, [.v128 a, .v128 b]     => cases hEv; exact buf_step_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) rfl hIns (fun _ h => by simpa [ssse3BufRawSem, BufRawSem.ofArch, x86V4Arch, x86V4ArchWith, x86IslandSpec, x86RawRel, argAt] using h) hCont
  | 115, [.v128 a, .v128 b]     => cases hEv; exact buf_step_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) rfl hIns (fun _ h => by simpa [ssse3BufRawSem, BufRawSem.ofArch, x86V4Arch, x86V4ArchWith, x86IslandSpec, x86RawRel, argAt] using h) hCont

private theorem step_raw62_4 {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {argVars : List VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {m : BufMem} {Q : α → BufMem → Prop} {a : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .int .w64 4#64])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (_root_.X86.computeSseShift (.psrl .d32) a 4) :: env) regs k) Q ssse3BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 62 argVars) :: rest) env regs k) Q ssse3BufRawSem :=
  buf_step_isaRaw_det1 (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128])
    rfl hIns (fun _ h => by simpa [ssse3BufRawSem, BufRawSem.ofArch, x86V4Arch, x86V4ArchWith, x86IslandSpec, x86RawRel, argAt] using h) hCont

private theorem step_assert {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {condVar : VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {m : BufMem} {Q : α → BufMem → Prop}
    (hCond : (envGet env condVar).asBool = true)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest env regs k) Q ssse3BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.assert condVar) :: rest) env regs k) Q ssse3BufRawSem :=
  BufFuncMReaches.assert hCond hCont

-- Helper to step a single 16-byte constant load (assert 16-byte alignment + load .w128 from RoCells).
private theorem ro_read_w128 (base : BitVec 64) (v : BitVec 128) :
    (BufCell.init base .discarded (AsmCore.leBytes128 v)).read base .w128 = some (.v128 v) := by
  rw [BufCell.read_init_zero base .discarded (AsmCore.leBytes128 v) .w128
    (by simp) (by simp [MemW.bytes])]
  rw [List.take_of_length_le (by simp [MemW.bytes]), val_decodeLE_leBytes128]

private theorem ro_read_decLutRoll_w64 (base : BitVec 64) :
    (BufCell.init base .discarded (AsmCore.leBytes128 decLutRoll)).read base .w64 =
      some (.int .w64 (AsmCore.word64OfBytesLE (AsmCore.leBytes128 decLutRoll) 0)) := by
  have h := BufCell.read_init_w64 base .discarded (AsmCore.leBytes128 decLutRoll) 0
    (by simp) (by simp)
  simpa using h

local macro "buf_br_t" h:term : tactic =>
  `(tactic| (buf_branch; rotate_left; focus (rename_i _hf; exact absurd $h _hf)))

local macro "buf_br_f" h:term : tactic =>
  `(tactic| (buf_branch; focus (rename_i _ht; exact absurd _ht $h)))

-- Algebraic bitmask lemmas for Duff's-device flags and byte packing (instant kernel proofs).
private theorem bv_and_submask {w : Nat} {x m1 m2 : BitVec w}
    (h : (x &&& m1) = 0#w) (hsub : (m1 &&& m2) = m2) : (x &&& m2) = 0#w := by
  rw [← hsub, ← BitVec.and_assoc, h, BitVec.zero_and]

private theorem trunc32_and_eq {f : BitVec 64} {m : BitVec 32}
    (h : (f &&& m.zeroExtend 64) = 0#64) : (f.truncate 32 &&& m) = 0#32 := by
  have hEq : (f.truncate 32 &&& m) = (f &&& m.zeroExtend 64).truncate 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.zeroExtend, hi, show i < 64 by omega]
  rw [hEq, h]; rfl

private theorem flags_mask_0_800 {f : BitVec 64} (h : (f &&& 0xe00#64) = 0#64) :
    (f.truncate 32 &&& 0x800#32) = 0#32 :=
  trunc32_and_eq (m := 0x800#32) (bv_and_submask h rfl)

private theorem flags_mask_0_400 {f : BitVec 64} (h : (f &&& 0xe00#64) = 0#64) :
    (f.truncate 32 &&& 0x400#32) = 0#32 :=
  trunc32_and_eq (m := 0x400#32) (bv_and_submask h rfl)

private theorem flags_mask_0_200 {f : BitVec 64} (h : (f &&& 0xe00#64) = 0#64) :
    (f.truncate 32 &&& 0x200#32) = 0#32 :=
  trunc32_and_eq (m := 0x200#32) (bv_and_submask h rfl)

private theorem flags_or200_mask {f : BitVec 64} (h : (f &&& 0xe00#64) = 0#64) :
    ((f.truncate 32 ||| 0x200#32).zeroExtend 64 &&& 0xa00#64) = 0x200#64 := by
  have h1 : (f &&& 0xa00#64) = 0#64 := bv_and_submask h rfl
  have h2 : (f.truncate 32 &&& 0xa00#32) = 0#32 := trunc32_and_eq (m := 0xa00#32) h1
  have h3 : ((f.truncate 32 ||| 0x200#32) &&& 0xa00#32) = 0x200#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (·.getLsbD i) h2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
    have hm := (by decide : ∀ j < 32, ((0x200#32 : BitVec 32).getLsbD j && (0xa00#32 : BitVec 32).getLsbD j) =
        (0x200#32 : BitVec 32).getLsbD j) i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases hbit : (f.truncate 32).getLsbD i <;> simp [hbit] at hb ⊢
    · cases h5 : (0x200#32 : BitVec 32).getLsbD i <;> simp [h5] at hm ⊢; exact hm
    · rw [hb]; simp [hb] at hm; exact hm.symm
  have h4 : ∀ (x : BitVec 32), (x.zeroExtend 64 &&& 0xa00#64) = (x &&& 0xa00#32).zeroExtend 64 := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h32 : i < 32
    · have hm : ∀ j < 32, (0xa00#64 : BitVec 64).getLsbD j = (0xa00#32 : BitVec 32).getLsbD j := by decide
      simp [BitVec.zeroExtend, h32, hi]
    · simp [BitVec.zeroExtend]
  rw [h4, h3]; rfl

private theorem flags_pad_200_ne0 {f : BitVec 64} (h : (f &&& 0xa00#64) = 0x200#64) :
    (f.truncate 32 &&& 0x200#32) ≠ 0#32 := by
  intro hZ
  have h1 := congrArg (·.getLsbD 9) h
  have h2 := congrArg (·.getLsbD 9) hZ
  simp at h1 h2; rw [h1] at h2; cases h2

private theorem flags_pad_800_eq0 {f : BitVec 64} (h : (f &&& 0xa00#64) = 0x200#64) :
    (f.truncate 32 &&& 0x800#32) = 0#32 := by
  have h800 : (f &&& 0x800#64) = 0#64 := by
    have h1 := congrArg (· &&& 0x800#64) h
    rw [BitVec.and_assoc] at h1
    simpa [show (0xa00#64 &&& 0x800#64 : BitVec 64) = 0x800#64 from rfl,
           show (0x200#64 &&& 0x800#64 : BitVec 64) = 0#64 from rfl] using h1
  exact trunc32_and_eq (m := 0x800#32) h800

private theorem flags_or400_400_ne0 (f : BitVec 64) :
    ((f.truncate 32 ||| 0x400#32) &&& 0x400#32) ≠ 0#32 := by
  intro hZ; have := congrArg (·.getLsbD 10) hZ; simp at this

private theorem zext32_eq_iff (b k : BitVec 8) : b.zeroExtend 32 = k.zeroExtend 32 ↔ b = k := by
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := congrArg (·.getLsbD i) h
    simpa [BitVec.zeroExtend, hi, show i < 32 by omega] using this
  · intro h; rw [h]

private theorem trunc8_bvInsertBits08 (x : BitVec 64) (b : BitVec 8) :
    (((bvInsertBits 0 8 x (b.zeroExtend 64)).truncate 32).zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hMask : ∀ j < 8, (255#64 : BitVec 64).getLsbD j = true := by decide
  simp only [bvInsertBits, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    hi, show i < 32 by omega, show i < 64 by omega,
    Nat.sub_zero, decide_true, Bool.true_and, hMask i hi]
  simp

private theorem trunc8_trunc32_zext64 (b : BitVec 8) :
    ((b.zeroExtend 64).truncate 32).truncate 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.zeroExtend, BitVec.truncate, hi]

private theorem duff_out0_eq (x : BitVec 64) (q0 q1 : BitVec 8) :
    (((q1.zeroExtend 64).truncate 32).truncate 8 >>> 4) |||
    (((bvInsertBits 0 8 x ((q0 <<< 2).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 8 =
    (q0 <<< 2) ||| (q1 >>> 4) := by
  rw [trunc8_trunc32_zext64, trunc8_bvInsertBits08, BitVec.or_comm]

private theorem duff_out1_eq (x : BitVec 64) (q1 q2 : BitVec 8) :
    (((q2.zeroExtend 64).truncate 32).truncate 8 >>> 2) |||
    (((bvInsertBits 0 8 x ((q1 <<< 4).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 8 =
    (q1 <<< 4) ||| (q2 >>> 2) := by
  rw [trunc8_trunc32_zext64, trunc8_bvInsertBits08, BitVec.or_comm]

private theorem duff_carry2_eq (x : BitVec 64) (q2 : BitVec 8) :
    (((bvInsertBits 0 8 x ((q2 <<< 6).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 8 =
    q2 <<< 6 :=
  trunc8_bvInsertBits08 x (q2 <<< 6)

private theorem duff_out2_eq (q2 q3 : BitVec 8) :
    q3 ||| (q2 <<< 6) = (q2 <<< 6) ||| q3 :=
  BitVec.or_comm _ _

/-! ## Section 3: Epilogues (`B104→B105`, `B100`, `B103`) -/

private theorem reach_B104 (C : Ssse3Ctx)
    (ret64 : BitVec 64) (outPos : Nat) (bytesAfter flagsAfter : BitVec 32) (carryAfter : BitVec 8)
    (outBs : List (BitVec 8)) (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hSome : ∀ decoded, decode C.srcBytes = some decoded →
      ret64.truncate 32 = 1#32 ∧ bytesAfter = 0#32 ∧
      outBs.take decoded.length = decoded ∧ outPos = decoded.length)
    (hNone : decode C.srcBytes = none → ret64.truncate 32 = 0#32 ∨ bytesAfter ≠ 0#32) :
    C.Reaches 104
      [.int .w64 ret64, .int .w64 C.outPtr, .int .w64 C.outlenPtr,
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPos)]
      (C.mkMem (base64StateBytes bytesAfter flagsAfter carryAfter [C.p0, C.p1, C.p2])
        outBs C.outlenInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  buf_steps
  have hSub : C.outPtr + BitVec.ofNat 64 outPos - C.outPtr = BitVec.ofNat 64 outPos := by bv_omega
  buf_store 3
  · exact BufCell.write_init_zero C.outlenPtr (AsmCore.leBytes64 C.outlenInit) .w64
      (.int .w64 (C.outPtr + BitVec.ofNat 64 outPos - C.outPtr))
      (by simp []) (by simp [MemW.bytes])
  buf_steps
  refine ⟨ret64, bytesAfter, flagsAfter, carryAfter, outBs, BitVec.ofNat 64 outPos, [], rfl,
    ?_, hOutLen, ?_, hNone⟩
  · simp only [Ssse3Ctx.mkMem, updateBytes, Val.encodeLE, leBytes64_len, hSub]
    simp
  · intro decoded hd
    obtain ⟨h1, h2, h3, h4⟩ := hSome decoded hd
    exact ⟨h1, h2, h3, congrArg (BitVec.ofNat 64) h4⟩

private theorem reach_B100 (C : Ssse3Ctx)
    (flags64 bytes64 carry64 : BitVec 64) (outPos : Nat)
    (stBs outBs : List (BitVec 8))
    (hStLen : stBs.length = 12) (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hSome : ∀ decoded, decode C.srcBytes = some decoded →
      bytes64.truncate 32 = 0#32 ∧ outBs.take decoded.length = decoded ∧ outPos = decoded.length)
    (hNone : decode C.srcBytes = none → bytes64.truncate 32 ≠ 0#32) :
    C.Reaches 100
      [.int .w64 flags64, .int .w64 C.outPtr, .int .w64 bytes64, .int .w64 C.rbp,
       .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPos), .int .w64 carry64]
      (C.mkMem stBs outBs C.outlenInit) := by
  have hAb126 : C.rbp + 0xffffffffffffffd6#64 = C.ab 0 + 126#64 := by bv_omega
  have hAb124 : C.rbp + 0xffffffffffffffd4#64 = C.ab 0 + 124#64 := by bv_omega
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  buf_steps
  buf_store 0
  · exact BufCell.write_init_zero C.statePtr stBs .w64 _ (by omega) (by simp [MemW.bytes]; omega)
  buf_store 0
  · exact BufCell.write_init_w8 C.statePtr _ 8 (carry64.truncate 8)
      (by rw [updateBytes_length (by simp [Val.encodeLE]; omega)]; omega)
      (by rw [updateBytes_length (by simp [Val.encodeLE]; omega)]; omega)
  buf_load 5
  · rw [hAb126]
    have h := BufCell.read_init_w8 (C.ab 0 + 126#64) .full [C.p2] 0 (by simp) (by simp)
    rw [BitVec.add_zero] at h; exact h
  buf_steps
  buf_store 0
  · exact BufCell.write_init_w8 C.statePtr _ 11 C.p2
      (by rw [List.length_set, updateBytes_length (by simp [Val.encodeLE]; omega)]; omega)
      (by rw [List.length_set, updateBytes_length (by simp [Val.encodeLE]; omega)]; omega)
  buf_load 4
  · rw [hAb124]
    have h := BufCell.read_init_w16 (C.ab 0 + 124#64) .full [C.p0, C.p1] 0 (by simp) (by simp)
    rw [BitVec.add_zero] at h; exact h
  buf_steps
  buf_store 0
  · exact BufCell.write_init_at C.statePtr _ 9 .w16 _
      (by rw [List.length_set, List.length_set, updateBytes_length (by simp [Val.encodeLE]; omega)]; omega)
      (by rw [List.length_set, List.length_set, updateBytes_length (by simp [Val.encodeLE]; omega)]; simp [MemW.bytes]; omega)
  buf_pure
  have hStEq := state_write_ok_b100 stBs hStLen (bytes64.truncate 32) (flags64.truncate 32)
    (carry64.truncate 8) C.p0 C.p1 C.p2
  simp only [Val.encodeLE, Val.asInt, Val.as64, ↓reduceDIte]
  have hStEq' : updateBytes (((updateBytes stBs 0 (AsmCore.leBytes64 (bvInsertBits 32 32
      (bytes64.truncate 32 |>.zeroExtend 64) (flags64.truncate 32 |>.zeroExtend 64)))).set 8
      (carry64.truncate 8)).set 11 C.p2) 9
      (AsmCore.leBytes16 (AsmCore.word16OfBytesLE [C.p0, C.p1] 0)) =
      base64StateBytes (bytes64.truncate 32) (flags64.truncate 32) (carry64.truncate 8) [C.p0, C.p1, C.p2] := by
    simpa [evalCorePureOp, Val.asInt, Val.as64, argAt] using hStEq
  rw [hStEq']
  exact reach_B104 C 1#64 outPos (bytes64.truncate 32) (flags64.truncate 32) (carry64.truncate 8)
    outBs hOutLen
    (fun decoded hd => by
      obtain ⟨h1, h2, h3⟩ := hSome decoded hd
      exact ⟨rfl, h1, h2, h3⟩)
    (fun hn => Or.inr (hNone hn))

private theorem reach_B103 (C : Ssse3Ctx)
    (flags64 bytes64 carry64 : BitVec 64) (outPos : Nat)
    (stBs outBs : List (BitVec 8))
    (hStLen : stBs.length = 12) (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hNone : decode C.srcBytes = none) :
    C.Reaches 103
      [.int .w64 flags64, .int .w64 C.outPtr, .int .w64 bytes64, .int .w64 C.rbp,
       .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPos), .int .w64 carry64]
      (C.mkMem stBs outBs C.outlenInit) := by
  have hAb126 : C.rbp + 0xffffffffffffffd6#64 = C.ab 0 + 126#64 := by bv_omega
  have hAb124 : C.rbp + 0xffffffffffffffd4#64 = C.ab 0 + 124#64 := by bv_omega
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  buf_steps
  buf_store 0
  · exact BufCell.write_init_zero C.statePtr stBs .w32 _ (by omega) (by simp [MemW.bytes]; omega)
  buf_steps
  buf_store 0
  · exact BufCell.write_init_w8 C.statePtr _ 8 (carry64.truncate 8)
      (by rw [updateBytes_length (by simp [Val.encodeLE]; omega)]; omega)
      (by rw [updateBytes_length (by simp [Val.encodeLE]; omega)]; omega)
  buf_steps
  buf_load 5
  · rw [hAb126]
    have h := BufCell.read_init_w8 (C.ab 0 + 126#64) .full [C.p2] 0 (by simp) (by simp)
    rw [BitVec.add_zero] at h; exact h
  buf_steps
  buf_store 0
  · exact BufCell.write_init_w8 C.statePtr _ 11 C.p2
      (by rw [List.length_set, updateBytes_length (by simp [Val.encodeLE]; omega)]; omega)
      (by rw [List.length_set, updateBytes_length (by simp [Val.encodeLE]; omega)]; omega)
  buf_steps
  buf_load 4
  · rw [hAb124]
    have h := BufCell.read_init_w16 (C.ab 0 + 124#64) .full [C.p0, C.p1] 0 (by simp) (by simp)
    rw [BitVec.add_zero] at h; exact h
  buf_steps
  buf_store 0
  · exact BufCell.write_init_at C.statePtr _ 9 .w16 _
      (by rw [List.length_set, List.length_set, updateBytes_length (by simp [Val.encodeLE]; omega)]; omega)
      (by rw [List.length_set, List.length_set, updateBytes_length (by simp [Val.encodeLE]; omega)]; simp [MemW.bytes]; omega)
  buf_steps
  buf_store 0
  · exact BufCell.write_init_at C.statePtr _ 4 .w32 _
      (by rw [updateBytes_length (by rw [List.length_set, List.length_set, updateBytes_length (by simp [Val.encodeLE]; omega)]; simp [Val.encodeLE]; omega),
              List.length_set, List.length_set, updateBytes_length (by simp [Val.encodeLE]; omega)]; omega)
      (by rw [updateBytes_length (by rw [List.length_set, List.length_set, updateBytes_length (by simp [Val.encodeLE]; omega)]; simp [Val.encodeLE]; omega),
              List.length_set, List.length_set, updateBytes_length (by simp [Val.encodeLE]; omega)]; simp [MemW.bytes]; omega)
  buf_pure
  have hStEq := state_write_ok_b103 stBs hStLen (bytes64.truncate 32)
    (flags64.truncate 32 ||| 0x400#32) (carry64.truncate 8) C.p0 C.p1 C.p2
  simp only [Val.encodeLE, Val.asInt, ↓reduceDIte]
  rw [hStEq]
  exact reach_B104 C 0#64 outPos (bytes64.truncate 32) (flags64.truncate 32 ||| 0x400#32)
    (carry64.truncate 8) outBs hOutLen
    (fun _ hd => by rw [hNone] at hd; cases hd)
    (fun _ => Or.inl rfl)

/-! ## Section 3b: Duff's-Device Bytewise Tail (`B73..B99, B101, B102` and `B6`) -/

private theorem src_read_w8 {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {c : BitVec 8}
    {tl : List (BitVec 8)} (hLen : bs.length < 2 ^ 61) (hDrop : bs.drop off = c :: tl) :
    (BufCell.init base .discarded bs).read (base + BitVec.ofNat 64 off) .w8 = some (.int .w8 c) := by
  have hLt : off < bs.length := by have := congrArg List.length hDrop; simp at this; omega
  have hGet : bs[off] = c := by
    have h0 : (bs.drop off)[0]'(by rw [hDrop]; simp) = c := by simp [hDrop]
    simpa [List.getElem_drop] using h0
  simpa [hGet] using BufCell.read_init_w8 base .discarded bs off (by omega) hLt

private theorem dec8_read_w8 (pl : LinkPlacement) (c : BitVec 8) :
    (BufCell.init (pl.atomAddr base64_table_dec_8bitAtom.id) .discarded
      base64_table_dec_8bitAtom.bytes).read
      (c.zeroExtend 64 + pl.atomAddr base64_table_dec_8bitAtom.id) .w8 =
      some (.int .w8 (dec8BitTable c)) := by
  have hAddr : c.zeroExtend 64 + pl.atomAddr base64_table_dec_8bitAtom.id =
      pl.atomAddr base64_table_dec_8bitAtom.id + BitVec.ofNat 64 c.toNat := by bv_omega
  rw [hAddr]
  have h := BufCell.read_init_w8 (pl.atomAddr base64_table_dec_8bitAtom.id) .discarded
    base64_table_dec_8bitAtom.bytes c.toNat
    (by rw [base64_table_dec_8bitAtom_bytes_length]; omega)
    (by rw [base64_table_dec_8bitAtom_bytes_length]; exact c.isLt)
  simpa [base64_table_dec_8bit_byte] using h

private theorem drop_succ_of_cons {α : Type} {l : List α} {off : Nat} {a : α} {tl : List α}
    (h : l.drop off = a :: tl) : l.drop (off + 1) = tl := by
  have h1 : (l.drop off).drop 1 = tl := by rw [h]; rfl
  simpa [List.drop_drop] using h1

private theorem duffDecode_bad0 {c0 : BitVec 8} {tl : List (BitVec 8)}
    (h : 254 ≤ (dec8BitTable c0).toNat) : (duffDecode (c0 :: tl)).1 = false := by
  match tl with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ => simp [duffDecode, h]

private theorem duffDecode_bad1 {c0 c1 : BitVec 8} {tl : List (BitVec 8)}
    (h0 : ¬ 254 ≤ (dec8BitTable c0).toNat) (h1 : 254 ≤ (dec8BitTable c1).toNat) :
    (duffDecode (c0 :: c1 :: tl)).1 = false := by
  match tl with
  | [] | [_] | _ :: _ :: _ => simp [duffDecode, h0, h1]

private theorem duffDecode_bad2_255 {c0 c1 c2 : BitVec 8} {tl : List (BitVec 8)}
    (h0 : ¬ 254 ≤ (dec8BitTable c0).toNat) (h1 : ¬ 254 ≤ (dec8BitTable c1).toNat)
    (h2 : dec8BitTable c2 = 255#8) : (duffDecode (c0 :: c1 :: c2 :: tl)).1 = false := by
  match tl with
  | [] | _ :: _ => simp [duffDecode, h0, h1, h2]

private theorem duffDecode_len_ge1 {c0 c1 : BitVec 8} {tl : List (BitVec 8)}
    (h0 : ¬ 254 ≤ (dec8BitTable c0).toNat) (h1 : ¬ 254 ≤ (dec8BitTable c1).toNat) :
    1 ≤ (duffDecode (c0 :: c1 :: tl)).2.2.length := by
  match tl with
  | [] => simp [duffDecode, h0, h1]
  | [_] => simp only [duffDecode, h0, h1, ↓reduceIte]; repeat (first | split | simp)
  | _ :: _ :: _ => simp only [duffDecode, h0, h1, ↓reduceIte]; repeat (first | split | simp)

private theorem duffDecode_len_ge2 {c0 c1 c2 : BitVec 8} {tl : List (BitVec 8)}
    (h0 : ¬ 254 ≤ (dec8BitTable c0).toNat) (h1 : ¬ 254 ≤ (dec8BitTable c1).toNat)
    (h2ne254 : dec8BitTable c2 ≠ 254#8) (h2ne255 : dec8BitTable c2 ≠ 255#8) :
    2 ≤ (duffDecode (c0 :: c1 :: c2 :: tl)).2.2.length := by
  match tl with
  | [] => simp [duffDecode, h0, h1, h2ne254, h2ne255]
  | _ :: _ =>
    simp only [duffDecode, h0, h1, h2ne254, h2ne255, beq_iff_eq, ↓reduceIte]
    repeat (first | split | simp)

private theorem decode_none_of_duff_false {src outPfx : List (BitVec 8)} {off : Nat}
    (hSome : ∀ decoded, decode src = some decoded →
      ∃ outRest, decoded = outPfx ++ outRest ∧ duffDecode (src.drop off) = (true, 0#32, outRest))
    (hFalse : (duffDecode (src.drop off)).1 = false) : decode src = none := by
  cases hd : decode src with
  | none => rfl
  | some decoded =>
    obtain ⟨_, _, hEq⟩ := hSome decoded hd
    rw [hEq] at hFalse; cases hFalse

private theorem ptr_add_nat (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add a b).symm

private theorem rem_sub_one {r : Nat} (hr : 0 < r) (_hlt : r < 2 ^ 64) :
    BitVec.ofNat 64 r + 0xffffffffffffffff#64 = BitVec.ofNat 64 (r - 1) := by
  have h1 : BitVec.ofNat 64 r = BitVec.ofNat 64 (r - 1) + 1#64 := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [h1, BitVec.add_assoc, show (1#64 : BitVec 64) + 0xffffffffffffffff#64 = 0#64 from rfl,
      BitVec.add_zero]

private theorem ofNat64_ne_zero {r : Nat} (hr : 0 < r) (hlt : r < 2 ^ 64) :
    BitVec.ofNat 64 r ≠ 0#64 := by
  intro hEq; have := congrArg BitVec.toNat hEq
  simp [Nat.mod_eq_of_lt hlt] at this; omega

private theorem drop_len_ge {α : Type} {l : List α} {off k : Nat} {xs : List α}
    (h : l.drop off = xs) (hk0 : 0 < k) (hk : k ≤ xs.length) : off + k ≤ l.length := by
  have := congrArg List.length h; simp at this; omega

private theorem reach_B86 (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12)
    (off rem : Nat) (q2IsPad : Bool) (c2 : BitVec 8) (tl2 : List (BitVec 8))
    (outPfx outBs : List (BitVec 8)) (flags64 carry64 : BitVec 64)
    (hRem : rem = C.srcBytes.length - off) (hOff : off + 3 ≤ C.srcBytes.length)
    (hDrop2 : C.srcBytes.drop (off + 2) = c2 :: tl2)
    (hFlags : if q2IsPad then (flags64 &&& 0xa00#64) = 0x200#64 else (flags64 &&& 0xe00#64) = 0#64)
    (hCarry : q2IsPad = false → carry64.truncate 8 = dec8BitTable c2 <<< 6)
    (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hOutTake : outBs.take outPfx.length = outPfx)
    (hNil : tl2 = [] → decode C.srcBytes = none)
    (hPadEnd : ∀ c3, tl2 = [c3] → dec8BitTable c3 = 254#8 →
      ∀ decoded, decode C.srcBytes = some decoded → decoded = outPfx)
    (hPadEndNone : ∀ c3, tl2 = [c3] → dec8BitTable c3 = 254#8 → decode C.srcBytes ≠ none)
    (hPadMore : ∀ c3 r0 rs, tl2 = c3 :: r0 :: rs → dec8BitTable c3 = 254#8 → decode C.srcBytes = none)
    (hBad3 : ∀ c3 rest, tl2 = c3 :: rest →
      (q2IsPad = true ∧ dec8BitTable c3 ≠ 254#8 ∨ q2IsPad = false ∧ dec8BitTable c3 = 255#8) →
      decode C.srcBytes = none)
    (hStep : ∀ c3 rest, tl2 = c3 :: rest → q2IsPad = false →
      dec8BitTable c3 ≠ 254#8 → dec8BitTable c3 ≠ 255#8 →
      let out2 : BitVec 8 := (dec8BitTable c2 <<< 6) ||| dec8BitTable c3
      outPfx.length < outBs.length ∧
      ∀ carry', C.Reaches 73
        [.int .w64 flags64, .int .w64 C.outPtr, .int .w64 (BitVec.ofNat 64 (rem - 4)),
         .int .w64 C.rbp, .int .w64 (C.srcPtr + BitVec.ofNat 64 (off + 4)),
         .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
         .int .w64 (C.outPtr + BitVec.ofNat 64 (outPfx.length + 1)), .int .w64 carry']
        (C.mkMem stBs (outBs.set outPfx.length out2) C.outlenInit)) :
    C.Reaches 86
      [.int .w64 flags64, .int .w64 C.outPtr, .int .w64 (BitVec.ofNat 64 (rem - 3)),
       .int .w64 C.rbp, .int .w64 (C.srcPtr + BitVec.ofNat 64 (off + 3)),
       .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPfx.length), .int .w64 carry64]
      (C.mkMem stBs outBs C.outlenInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  have hRemLt : rem < 2 ^ 64 := by have := C.hSrcLen; omega
  cases tl2 with
  | nil =>
    have hRem3 : rem - 3 = 0 := by have := congrArg List.length hDrop2; simp at this; omega
    rw [hRem3]; buf_steps 2
    exact reach_B100 C flags64 3#64 carry64 outPfx.length stBs outBs hStLen hOutLen
      (fun _ hd => by rw [hNil rfl] at hd; cases hd) (fun _ => by decide)
  | cons c3 rest =>
    have hDrop3 : C.srcBytes.drop (off + 3) = c3 :: rest := drop_succ_of_cons hDrop2
    have hRemGe4 : 4 ≤ rem := by have := drop_len_ge hDrop2 (k := 2) (by omega) (by simp); omega
    buf_steps
    buf_br_f (by
      intro hEq; simp only [BitVec.and_self, beq_iff_eq] at hEq
      exact ofNat64_ne_zero (by omega) (by omega) hEq)
    buf_steps
    buf_load 1
    · exact src_read_w8 C.hSrcLen hDrop3
    buf_steps
    buf_load 19
    · exact dec8_read_w8 C.pl c3
    buf_steps
    have hOff4 : C.srcPtr + BitVec.ofNat 64 (off + 3) + 1#64 = C.srcPtr + BitVec.ofNat 64 (off + 4) :=
      ptr_add_nat C.srcPtr (off + 3) 1
    have hRem4 : BitVec.ofNat 64 (rem - 3) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (rem - 4) :=
      rem_sub_one (by omega) (by omega)
    buf_branch
    · -- q3 != 0xfe -> B90
      rename_i hNe3
      have hQ3Ne254 : dec8BitTable c3 ≠ 254#8 := by simpa using hNe3
      buf_steps
      cases q2IsPad with
      | true =>
        simp only [↓reduceIte] at hFlags
        buf_br_t (by simp [flags_pad_200_ne0 hFlags])
        exact reach_B103 C flags64 3#64 carry64 outPfx.length stBs outBs hStLen hOutLen
          (hBad3 c3 rest rfl (Or.inl ⟨rfl, hQ3Ne254⟩))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hFlags
        buf_br_f (by intro h; simp [flags_mask_0_200 hFlags] at h)
        buf_steps
        buf_branch
        · rename_i hEq355
          have hQ3 : dec8BitTable c3 = 255#8 := by simpa using hEq355
          exact reach_B103 C flags64 3#64 carry64 outPfx.length stBs outBs hStLen hOutLen
            (hBad3 c3 rest rfl (Or.inr ⟨rfl, hQ3⟩))
        · rename_i hNe355
          have hQ3Ne255 : dec8BitTable c3 ≠ 255#8 := by simpa using hNe355
          obtain ⟨hCap3, hCont⟩ := hStep c3 rest rfl rfl hQ3Ne254 hQ3Ne255
          buf_steps
          have hOut2Eq : dec8BitTable c3 ||| carry64.truncate 8 =
              (dec8BitTable c2 <<< 6) ||| dec8BitTable c3 := by
            rw [hCarry rfl]; exact duff_out2_eq (dec8BitTable c2) (dec8BitTable c3)
          buf_store 2
          · exact BufCell.write_init_w8 C.outPtr outBs outPfx.length _
              (by have := C.hSrcLen; rw [hOutLen]; simp [decodedBufCap]; omega) hCap3
          buf_pure; buf_enter; buf_pure; rw [hOut2Eq]
          have hOutPtr1 := ptr_add_nat C.outPtr outPfx.length 1
          cases rest with
          | nil =>
            have hRemEq4 : rem - 4 = 0 := by have := congrArg List.length hDrop3; simp at this; omega
            buf_br_t (by rw [hRem4, hRemEq4]; decide)
            rw [hRem4, hOff4, hOutPtr1]; exact hCont _
          | cons r0 rs =>
            have hRem4Gt : 0 < rem - 4 := by have := congrArg List.length hDrop3; simp at this; omega
            buf_br_f (by intro h; rw [hRem4] at h; simp at h; exact ofNat64_ne_zero hRem4Gt (by omega) h)
            buf_steps
            buf_br_t (by simp [flags_mask_0_400 hFlags])
            rw [hRem4, hOff4, hOutPtr1]; exact hCont _
    · -- q3 == 0xfe -> B88 -> B89 -> B93
      rename_i hEq3
      have hQ3 : dec8BitTable c3 = 254#8 := by simpa using hEq3
      have hNo800 : (flags64.truncate 32 &&& 0x800#32) = 0#32 := by
        cases q2IsPad
        · simp only [Bool.false_eq_true, ↓reduceIte] at hFlags; exact flags_mask_0_800 hFlags
        · simp only [↓reduceIte] at hFlags; exact flags_pad_800_eq0 hFlags
      buf_steps
      buf_br_f (by intro h; simp [hNo800] at h)
      buf_enter; buf_pure; buf_enter; buf_pure
      cases rest with
      | nil =>
        have hRemEq4 : rem - 4 = 0 := by have := congrArg List.length hDrop3; simp at this; omega
        buf_br_t (by rw [hRem4, hRemEq4]; decide)
        rw [hRem4, hRemEq4]; buf_steps 2
        exact reach_B100 C _ 0#64 carry64 outPfx.length stBs outBs hStLen hOutLen
          (fun decoded hd => by
            have hEq := hPadEnd c3 rfl hQ3 decoded hd; subst hEq
            exact ⟨rfl, hOutTake, rfl⟩)
          (fun hn => absurd hn (hPadEndNone c3 rfl hQ3))
      | cons r0 rs =>
        have hRem4Gt : 0 < rem - 4 := by have := congrArg List.length hDrop3; simp at this; omega
        buf_br_f (by intro h; rw [hRem4] at h; simp at h; exact ofNat64_ne_zero hRem4Gt (by omega) h)
        buf_steps
        buf_br_f (by intro h; simp [flags_or400_400_ne0 flags64] at h)
        buf_steps 1
        exact reach_B103 C _ 0#64 carry64 outPfx.length stBs outBs hStLen hOutLen
          (hPadMore c3 r0 rs rfl hQ3)

private theorem reach_B73 (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12) :
    ∀ (rem off : Nat) (outPfx outBs : List (BitVec 8)) (flags64 carry64 : BitVec 64),
      rem = C.srcBytes.length - off →
      off ≤ C.srcBytes.length →
      (off < C.srcBytes.length → (flags64 &&& 0xe00#64) = 0#64) →
      outBs.length = decodedBufCap C.srcBytes.length →
      outBs.take outPfx.length = outPfx →
      outPfx.length + (duffDecode (C.srcBytes.drop off)).2.2.length ≤ decodedBufCap C.srcBytes.length →
      (∀ decoded, decode C.srcBytes = some decoded →
        ∃ outRest, decoded = outPfx ++ outRest ∧
          duffDecode (C.srcBytes.drop off) = (true, 0#32, outRest)) →
      (decode C.srcBytes = none →
        (duffDecode (C.srcBytes.drop off)).1 = false ∨
        (duffDecode (C.srcBytes.drop off)).2.1 ≠ 0#32) →
      C.Reaches 73
        [.int .w64 flags64, .int .w64 C.outPtr, .int .w64 (BitVec.ofNat 64 rem),
         .int .w64 C.rbp, .int .w64 (C.srcPtr + BitVec.ofNat 64 off), .int .w64 C.statePtr,
         .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
         .int .w64 (C.outPtr + BitVec.ofNat 64 outPfx.length), .int .w64 carry64]
        (C.mkMem stBs outBs C.outlenInit) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro off outPfx outBs flags64 carry64 hRem hOff hFlags hOutLen hOutTake hCap hSome hNone
    dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
    have hRemLt : rem < 2 ^ 64 := by have := C.hSrcLen; omega
    cases hDrop : C.srcBytes.drop off with
    | nil =>
      have hRem0 : rem = 0 := by have := List.drop_eq_nil_iff.mp hDrop; omega
      subst hRem0; buf_steps 2
      exact reach_B100 C flags64 0#64 carry64 outPfx.length stBs outBs hStLen hOutLen
        (fun decoded hd => by
          obtain ⟨outRest, hDec, hDuff⟩ := hSome decoded hd
          rw [hDrop] at hDuff; simp [duffDecode] at hDuff
          subst hDuff; simp at hDec; subst hDec; exact ⟨rfl, hOutTake, rfl⟩)
        (fun hn => by have h := hNone hn; rw [hDrop] at h; simp [duffDecode] at h)
    | cons c0 tl0 =>
      have hOffLt : off < C.srcBytes.length := by have := drop_len_ge hDrop (k := 1) (by omega) (by simp); omega
      have hFl := hFlags hOffLt
      buf_steps
      buf_br_f (by
        intro h; simp only [BitVec.and_self, beq_iff_eq] at h
        exact ofNat64_ne_zero (by omega) hRemLt h)
      buf_steps
      buf_load 1; · exact src_read_w8 C.hSrcLen hDrop
      buf_steps
      buf_load 19; · exact dec8_read_w8 C.pl c0
      buf_steps
      buf_branch
      · rename_i hBad0
        have hGe0 : 254 ≤ (dec8BitTable c0).toNat := by simp [BitVec.ult_iff_toNat_lt] at hBad0; omega
        buf_steps 1
        exact reach_B103 C flags64 0#64 carry64 outPfx.length stBs outBs hStLen hOutLen
          (decode_none_of_duff_false hSome (by rw [hDrop]; exact duffDecode_bad0 hGe0))
      · rename_i hOk0
        have hLt0 : ¬ 254 ≤ (dec8BitTable c0).toNat := by simp [BitVec.ult_iff_toNat_lt] at hOk0; omega
        buf_steps
        have hOff1 := ptr_add_nat C.srcPtr off 1
        have hRem1 := rem_sub_one (r := rem) (by omega) hRemLt
        cases tl0 with
        | nil =>
          have hRemEq1 : rem - 1 = 0 := by have := congrArg List.length hDrop; simp at this; omega
          rw [hRem1, hRemEq1]; buf_steps 1
          exact reach_B100 C flags64 1#64 _ outPfx.length stBs outBs hStLen hOutLen
            (fun decoded hd => by obtain ⟨_, _, hDuff⟩ := hSome decoded hd; rw [hDrop] at hDuff; simp [duffDecode, hLt0] at hDuff)
            (fun _ => by decide)
        | cons c1 tl1 =>
          have hDrop1 := drop_succ_of_cons hDrop
          have hRemGe2 : 2 ≤ rem := by have := drop_len_ge hDrop (k := 2) (by omega) (by simp); omega
          buf_br_f (by
            intro h; rw [hRem1] at h; simp only [BitVec.and_self, beq_iff_eq] at h
            exact ofNat64_ne_zero (by omega) (by omega) h)
          buf_steps
          buf_load 1; · rw [hOff1]; exact src_read_w8 C.hSrcLen hDrop1
          buf_steps
          buf_load 19; · exact dec8_read_w8 C.pl c1
          buf_steps
          buf_branch
          · rename_i hBad1
            have hGe1 : 254 ≤ (dec8BitTable c1).toNat := by simp [BitVec.ult_iff_toNat_lt] at hBad1; omega
            buf_steps 1
            exact reach_B103 C flags64 1#64 _ outPfx.length stBs outBs hStLen hOutLen
              (decode_none_of_duff_false hSome (by rw [hDrop]; exact duffDecode_bad1 hLt0 hGe1))
          · rename_i hOk1
            have hLt1 : ¬ 254 ≤ (dec8BitTable c1).toNat := by simp [BitVec.ult_iff_toNat_lt] at hOk1; omega
            buf_steps
            have hCap1 : outPfx.length < outBs.length := by
              have hG := duffDecode_len_ge1 (tl := tl1) hLt0 hLt1; rw [hDrop] at hCap; omega
            let out0 : BitVec 8 := (dec8BitTable c0 <<< 2) ||| (dec8BitTable c1 >>> 4)
            buf_store 2
            · exact BufCell.write_init_w8 C.outPtr outBs outPfx.length _
                (by have := C.hSrcLen; rw [hOutLen]; simp [decodedBufCap]; omega) hCap1
            buf_steps; rw [duff_out0_eq _ (dec8BitTable c0) (dec8BitTable c1)]
            let outBs1 := outBs.set outPfx.length out0
            have hOutLen1 : outBs1.length = decodedBufCap C.srcBytes.length := by simp [outBs1, hOutLen]
            have hOutTake1 : outBs1.take (outPfx.length + 1) = outPfx ++ [out0] := list_set_take_prefix hOutTake hCap1
            have hOutPtr1 := ptr_add_nat C.outPtr outPfx.length 1
            have hOff2 := ptr_add_nat C.srcPtr off 2
            have hRem2 : BitVec.ofNat 64 rem + 0xffffffffffffffff#64 + 0xffffffffffffffff#64 = BitVec.ofNat 64 (rem - 2) := by
              rw [hRem1]; exact rem_sub_one (by omega) (by omega)
            cases tl1 with
            | nil =>
              have hRemEq2 : rem - 2 = 0 := by have := congrArg List.length hDrop; simp at this; omega
              rw [hRem2, hRemEq2]; buf_steps 1; rw [hOutPtr1]
              exact reach_B100 C flags64 2#64 _ (outPfx.length + 1) stBs outBs1 hStLen hOutLen1
                (fun decoded hd => by obtain ⟨_, _, hDuff⟩ := hSome decoded hd; rw [hDrop] at hDuff; simp [duffDecode, hLt0, hLt1] at hDuff)
                (fun _ => by decide)
            | cons c2 tl2 =>
              have hDrop2 := drop_succ_of_cons hDrop1
              have hRemGe3 : 3 ≤ rem := by have := drop_len_ge hDrop (k := 3) (by omega) (by simp); omega
              buf_br_f (by
                intro h; rw [hRem2] at h; simp only [BitVec.and_self, beq_iff_eq] at h
                exact ofNat64_ne_zero (by omega) (by omega) h)
              buf_steps
              buf_load 1; · rw [hOff2]; exact src_read_w8 C.hSrcLen hDrop2
              buf_steps
              buf_load 19; · exact dec8_read_w8 C.pl c2
              buf_steps
              have hOff3 := ptr_add_nat C.srcPtr off 3
              have hRem3 : BitVec.ofNat 64 rem + 0xffffffffffffffff#64 + 0xffffffffffffffff#64 + 0xffffffffffffffff#64 =
                  BitVec.ofNat 64 (rem - 3) := by rw [hRem2]; exact rem_sub_one (by omega) (by omega)
              buf_branch
              · -- q2 == 0xfe -> B83 -> B84 -> B85 -> B86
                rename_i hEq254
                have hQ2 : dec8BitTable c2 = 254#8 :=
                  (zext32_eq_iff (dec8BitTable c2) 254#8).mp (by simpa using hEq254)
                buf_steps
                buf_br_f (by intro h; simp [flags_mask_0_800 hFl] at h)
                buf_steps 2
                rw [hRem3, hOff3, hOutPtr1, show outPfx.length + 1 = (outPfx ++ [out0]).length by simp]
                exact reach_B86 C stBs hStLen off rem true c2 tl2 (outPfx ++ [out0]) outBs1 _ _
                  hRem (by omega) (by simpa [Nat.add_assoc] using hDrop2)
                  (by simp only [↓reduceIte]; exact flags_or200_mask hFl) (fun h => by cases h)
                  hOutLen1 (by simpa using hOutTake1)
                  (fun hNil => by
                    cases hd : decode C.srcBytes with
                    | none => rfl
                    | some d => obtain ⟨_, _, hDuff⟩ := hSome d hd; rw [hDrop, hNil] at hDuff; simp [duffDecode, hLt0, hLt1, hQ2] at hDuff)
                  (fun c3 hTl hQ3 d hd => by
                    obtain ⟨outRest, hDec, hDuff⟩ := hSome d hd
                    rw [hDrop, hTl] at hDuff; simp [duffDecode, hLt0, hLt1, hQ2, hQ3] at hDuff
                    subst hDuff; simpa [out0] using hDec)
                  (fun c3 hTl hQ3 hn => by
                    have h := hNone hn; rw [hDrop, hTl] at h; simp [duffDecode, hLt0, hLt1, hQ2, hQ3] at h)
                  (fun c3 r0 rs hTl hQ3 => decode_none_of_duff_false hSome (by
                    rw [hDrop, hTl]; simp [duffDecode, hLt0, hLt1, hQ2, hQ3]))
                  (fun c3 rest hTl hBad => by
                    rcases hBad with ⟨_, hNe⟩ | ⟨hF, _⟩
                    · exact decode_none_of_duff_false hSome (by rw [hDrop, hTl]; simp [duffDecode, hLt0, hLt1, hQ2, hNe])
                    · cases hF)
                  (fun _ _ _ hF => by cases hF)
              · -- q2 != 0xfe -> B81
                rename_i hNe254
                have hQ2Ne254 : dec8BitTable c2 ≠ 254#8 := fun h =>
                  hNe254 (by simp [h])
                buf_steps
                buf_branch
                · rename_i hEq255
                  have hQ2 : dec8BitTable c2 = 255#8 :=
                    (zext32_eq_iff (dec8BitTable c2) 255#8).mp (by simpa using hEq255)
                  rw [hOutPtr1]
                  exact reach_B103 C flags64 2#64 _ (outPfx.length + 1) stBs outBs1 hStLen hOutLen1
                    (decode_none_of_duff_false hSome (by rw [hDrop]; exact duffDecode_bad2_255 hLt0 hLt1 hQ2))
                · rename_i hNe255
                  have hQ2Ne255 : dec8BitTable c2 ≠ 255#8 := fun h =>
                    hNe255 (by simp [h])
                  buf_steps
                  have hCap2 : outPfx.length + 1 < outBs1.length := by
                    have hG := duffDecode_len_ge2 (tl := tl2) hLt0 hLt1 hQ2Ne254 hQ2Ne255
                    rw [hDrop] at hCap; rw [hOutLen1]; omega
                  let out1 : BitVec 8 := (dec8BitTable c1 <<< 4) ||| (dec8BitTable c2 >>> 2)
                  buf_store 2
                  · rw [hOutPtr1]
                    exact BufCell.write_init_w8 C.outPtr outBs1 (outPfx.length + 1) _
                      (by have := C.hSrcLen; rw [hOutLen1]; simp [decodedBufCap]; omega) hCap2
                  buf_pure; buf_steps 1; rw [duff_out1_eq _ (dec8BitTable c1) (dec8BitTable c2)]
                  let outBs2 := outBs1.set (outPfx.length + 1) out1
                  have hOutLen2 : outBs2.length = decodedBufCap C.srcBytes.length := by simp [outBs2, hOutLen1]
                  have hOutTake2 : outBs2.take (outPfx.length + 2) = outPfx ++ [out0, out1] := by
                    have hT := list_set_take_prefix (bs := outBs1) (outPfx := outPfx ++ [out0]) (b := out1)
                      (by simpa using hOutTake1) (by simpa using hCap2)
                    simpa [outBs2, List.append_assoc] using hT
                  have hOutPtr2 := ptr_add_nat C.outPtr outPfx.length 2
                  rw [hRem3, hOff3, hOutPtr2, show outPfx.length + 2 = (outPfx ++ [out0, out1]).length by simp]
                  exact reach_B86 C stBs hStLen off rem false c2 tl2 (outPfx ++ [out0, out1]) outBs2 flags64 _
                    hRem (by omega) (by simpa [Nat.add_assoc] using hDrop2) (by simp [hFl])
                    (fun _ => duff_carry2_eq _ (dec8BitTable c2))
                    hOutLen2 (by simpa using hOutTake2)
                    (fun hNil => by
                      cases hd : decode C.srcBytes with
                      | none => rfl
                      | some d => obtain ⟨_, _, hDuff⟩ := hSome d hd; rw [hDrop, hNil] at hDuff; simp [duffDecode, hLt0, hLt1, hQ2Ne254, hQ2Ne255] at hDuff)
                    (fun c3 hTl hQ3 d hd => by
                      obtain ⟨outRest, hDec, hDuff⟩ := hSome d hd
                      rw [hDrop, hTl] at hDuff; simp [duffDecode, hLt0, hLt1, hQ2Ne254, hQ2Ne255, hQ3] at hDuff
                      subst hDuff; simpa [out0, out1] using hDec)
                    (fun c3 hTl hQ3 hn => by
                      have h := hNone hn; rw [hDrop, hTl] at h; simp [duffDecode, hLt0, hLt1, hQ2Ne254, hQ2Ne255, hQ3] at h)
                    (fun c3 r0 rs hTl hQ3 => decode_none_of_duff_false hSome (by
                      rw [hDrop, hTl]; simp [duffDecode, hLt0, hLt1, hQ2Ne254, hQ2Ne255, hQ3]))
                    (fun c3 rest hTl hBad => by
                      rcases hBad with ⟨hF, _⟩ | ⟨_, hQ3⟩
                      · cases hF
                      · exact decode_none_of_duff_false hSome (by
                          rw [hDrop, hTl]; simp [duffDecode, hLt0, hLt1, hQ2Ne254, hQ2Ne255, hQ3]))
                    (fun c3 rest hTl _ hQ3Ne254 hQ3Ne255 => by
                      let out2 : BitVec 8 := (dec8BitTable c2 <<< 6) ||| dec8BitTable c3
                      have hDuffStep : duffDecode (c0 :: c1 :: c2 :: c3 :: rest) =
                          ((duffDecode rest).1, (duffDecode rest).2.1, out0 :: out1 :: out2 :: (duffDecode rest).2.2) := by
                        simp [duffDecode, hLt0, hLt1, hQ2Ne254, hQ2Ne255, hQ3Ne254, hQ3Ne255, out0, out1, out2]
                      have hCap3 : (outPfx ++ [out0, out1]).length < outBs2.length := by
                        rw [hDrop, hTl, hDuffStep] at hCap; simp at hCap ⊢; rw [hOutLen2]; omega
                      have hDrop4 : C.srcBytes.drop (off + 4) = rest := by
                        have h3 := drop_succ_of_cons hDrop2; rw [hTl] at h3; exact drop_succ_of_cons h3
                      refine ⟨hCap3, fun carry' => ?_⟩
                      have hLen3 : (outPfx ++ [out0, out1]).length + 1 = (outPfx ++ [out0, out1, out2]).length := by simp
                      rw [hLen3]
                      exact ih (rem - 4) (by omega) (off + 4) (outPfx ++ [out0, out1, out2])
                        (outBs2.set (outPfx ++ [out0, out1]).length out2) flags64 carry'
                        (by omega) (by have := drop_len_ge hDrop (k := 4) (by omega) (by simp [hTl]); omega)
                        (fun _ => hFl) (by simp [hOutLen2])
                        (by
                          have hT := list_set_take_prefix (bs := outBs2) (outPfx := outPfx ++ [out0, out1]) (b := out2)
                            (by simpa using hOutTake2) hCap3
                          simpa [List.append_assoc] using hT)
                        (by rw [hDrop4]; rw [hDrop, hTl, hDuffStep] at hCap; simp at hCap ⊢; omega)
                        (fun decoded hd => by
                          obtain ⟨outRest, hDec, hDuff⟩ := hSome decoded hd
                          rw [hDrop, hTl, hDuffStep] at hDuff
                          have h1 := congrArg Prod.fst hDuff
                          have h2 := congrArg (fun p => p.2.1) hDuff
                          have h3 := congrArg (fun p => p.2.2) hDuff
                          simp at h1 h2 h3
                          refine ⟨(duffDecode rest).2.2, by rw [hDec, ← h3, List.append_assoc]; rfl, ?_⟩
                          rw [hDrop4]; exact Prod.ext h1 (Prod.ext h2 rfl))
                        (fun hn => by
                          have h := hNone hn; rw [hDrop, hTl, hDuffStep] at h; rw [hDrop4]; exact h))

private theorem reach_B6 (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12)
    (off : Nat) (outPfx outBs : List (BitVec 8))
    (hOff : off ≤ C.srcBytes.length) (hPfx : decodeValidQuads (C.srcBytes.take off) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hOutTake : outBs.take outPfx.length = outPfx) :
    C.Reaches 6
      [.int .w64 0#64, .int .w64 C.outPtr, .int .w64 C.srclen64,
       .int .w64 (C.srcPtr + BitVec.ofNat 64 off), .int .w64 C.rbp, .int .w64 C.srcPtr,
       .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPfx.length), .int .w64 0#64]
      (C.mkMem stBs outBs C.outlenInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  buf_steps 1
  have hSub : C.srclen64 + C.srcPtr - (C.srcPtr + BitVec.ofNat 64 off) =
      BitVec.ofNat 64 (C.srcBytes.length - off) := by
    have hSrc := C.hSrcLen
    have : C.srclen64 + C.srcPtr - (C.srcPtr + BitVec.ofNat 64 off) =
        C.srclen64 - BitVec.ofNat 64 off := by bv_omega
    rw [this]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (show C.srcBytes.length < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show C.srcBytes.length - off < 2 ^ 64 by omega)]
    omega
  rw [hSub]
  obtain ⟨hCap, hSome, hNone⟩ := decode_pfx_duffDecode_tail hOff hPfx
  exact reach_B73 C stBs hStLen (C.srcBytes.length - off) off outPfx outBs 0#64 0#64
    rfl hOff (fun _ => by decide) hOutLen hOutTake hCap hSome hNone

/-! ## Section 4: 32-bit LUT Decode Loop & Binary Remainder (`B5`, `B27..B41`, `B46..B56`, `B58,60,62,64`) -/

private theorem src_read_w8_at (base : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (hLen : bs.length < 2 ^ 61) (hLt : off < bs.length) :
    (BufCell.init base .discarded bs).read (base + BitVec.ofNat 64 off) .w8 =
      some (.int .w8 (bs.getD off 0#8)) := by
  simpa [List.getD_eq_getElem?_getD, hLt] using
    BufCell.read_init_w8 base .discarded bs off (by omega) hLt

private theorem src_read_w8_off (base : BitVec 64) (bs : List (BitVec 8)) (off k : Nat)
    (hLen : bs.length < 2 ^ 61) (hLt : off + k < bs.length) :
    (BufCell.init base .discarded bs).read (base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) .w8 =
      some (.int .w8 (bs.getD (off + k) 0#8)) := by
  rw [ptr_add_nat]; exact src_read_w8_at base bs (off + k) hLen hLt

private theorem dec32_lut_read (base : BitVec 64) (bytes : List (BitVec 8)) (c : BitVec 8)
    (v : BitVec 32) (hLen : bytes.length = 1024)
    (hW : AsmCore.word32OfBytesLE bytes (4 * c.toNat) = v) :
    (BufCell.init base .discarded bytes).read ((c.zeroExtend 64 <<< 2) + base) .w32 =
      some (.int .w32 v) := by
  have hAddr : (c.zeroExtend 64 <<< 2) + base = base + BitVec.ofNat 64 (4 * c.toNat) := by
    rw [BitVec.add_comm]; congr 1
    apply BitVec.eq_of_toNat_eq
    have hc := c.isLt
    simp [BitVec.toNat_shiftLeft, BitVec.zeroExtend,
          Nat.mod_eq_of_lt (show c.toNat < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 4 * c.toNat < 2 ^ 64 by omega)]; omega
  rw [hAddr]
  have h := BufCell.read_init_w32 base .discarded bytes (4 * c.toNat)
    (by rw [hLen]; omega) (by rw [hLen]; have := c.isLt; omega)
  simpa [hW] using h

private theorem dec32_d0_read (pl : LinkPlacement) (c : BitVec 8) :
    (BufCell.init (pl.atomAddr base64_table_dec_32bit_d0Atom.id) .discarded
      base64_table_dec_32bit_d0Atom.bytes).read
      ((c.zeroExtend 64 <<< 2) + pl.atomAddr base64_table_dec_32bit_d0Atom.id) .w32 =
      some (.int .w32 (dec32BitD0 c)) :=
  dec32_lut_read _ _ c _ base64_table_dec_32bit_d0Atom_bytes_length (base64_table_dec_32bit_d0_word32 c)

private theorem dec32_d1_read (pl : LinkPlacement) (c : BitVec 8) :
    (BufCell.init (pl.atomAddr base64_table_dec_32bit_d1Atom.id) .discarded
      base64_table_dec_32bit_d1Atom.bytes).read
      ((c.zeroExtend 64 <<< 2) + pl.atomAddr base64_table_dec_32bit_d1Atom.id) .w32 =
      some (.int .w32 (dec32BitD1 c)) :=
  dec32_lut_read _ _ c _ base64_table_dec_32bit_d1Atom_bytes_length (base64_table_dec_32bit_d1_word32 c)

private theorem dec32_d2_read (pl : LinkPlacement) (c : BitVec 8) :
    (BufCell.init (pl.atomAddr base64_table_dec_32bit_d2Atom.id) .discarded
      base64_table_dec_32bit_d2Atom.bytes).read
      ((c.zeroExtend 64 <<< 2) + pl.atomAddr base64_table_dec_32bit_d2Atom.id) .w32 =
      some (.int .w32 (dec32BitD2 c)) :=
  dec32_lut_read _ _ c _ base64_table_dec_32bit_d2Atom_bytes_length (base64_table_dec_32bit_d2_word32 c)

private theorem dec32_d3_read (pl : LinkPlacement) (c : BitVec 8) :
    (BufCell.init (pl.atomAddr base64_table_dec_32bit_d3Atom.id) .discarded
      base64_table_dec_32bit_d3Atom.bytes).read
      ((c.zeroExtend 64 <<< 2) + pl.atomAddr base64_table_dec_32bit_d3Atom.id) .w32 =
      some (.int .w32 (dec32BitD3 c)) :=
  dec32_lut_read _ _ c _ base64_table_dec_32bit_d3Atom_bytes_length (base64_table_dec_32bit_d3_word32 c)

private theorem dec32_write_w32_zero (base : BitVec 64) (bs : List (BitVec 8)) (pos : Nat) (w : BitVec 32)
    (hLen : bs.length ≤ 2 ^ 64) (hBound : pos + 4 ≤ bs.length) :
    (BufCell.init base .full bs).write (base + BitVec.ofNat 64 pos) .w32 (.int .w32 w) =
      some [BufCell.init base .full (updateBytes bs pos (AsmCore.leBytes32 w))] := by
  simpa [Val.encodeLE, Val.asInt] using
    BufCell.write_init_at base bs pos .w32 (.int .w32 w) hLen (by simp [MemW.bytes]; omega)

private theorem dec32_write_w32_off (base : BitVec 64) (bs : List (BitVec 8)) (pos k : Nat) (w : BitVec 32)
    (hLen : bs.length ≤ 2 ^ 64) (hBound : pos + k + 4 ≤ bs.length) :
    (BufCell.init base .full bs).write (base + BitVec.ofNat 64 pos + BitVec.ofNat 64 k) .w32 (.int .w32 w) =
      some [BufCell.init base .full (updateBytes bs (pos + k) (AsmCore.leBytes32 w))] := by
  rw [ptr_add_nat]; exact dec32_write_w32_zero base bs (pos + k) w hLen hBound

private theorem bv32_slt_zero_eq_msb (w : BitVec 32) : w.slt 0#32 = w.msb := by
  simp only [BitVec.slt, BitVec.toInt_eq_msb_cond]
  cases w.msb <;> simp; omega

private theorem bv64_ushiftRight_ofNat {r k : Nat} (hr : r < 2 ^ 64) :
    (BitVec.ofNat 64 r >>> k) = BitVec.ofNat 64 (r / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hr,
        Nat.mod_eq_of_lt (show r / 2 ^ k < 2 ^ 64 by exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hr)]

private theorem bv64_trunc8_and_pow2_eq_zero_iff (r : Nat) {k : Nat} (hk : k < 8) :
    ((BitVec.ofNat 64 r).truncate 8 &&& (1#8 <<< k)) = 0#8 ↔ (r / 2 ^ k) % 2 = 0 := by
  have h1 : ∀ k' < 8, ∀ j < 8, ((1#8 : BitVec 8) <<< k').getLsbD j = decide (j = k') := by decide
  have hTest : ((BitVec.ofNat 64 r).truncate 8 &&& (1#8 <<< k)) = 0#8 ↔ r.testBit k = false := by
    constructor
    · intro h; have := congrArg (·.getLsbD k) h
      simp only [BitVec.getLsbD_and, BitVec.truncate, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_ofNat, h1 k hk k hk, hk, show k < 64 by omega, decide_true, Bool.true_and,
        Bool.and_true] at this
      simpa using this
    · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, h1 k hk i hi]
      by_cases hEq : i = k
      · rw [hEq]
        simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hk,
          show k < 64 by omega, decide_true, Bool.true_and, h, Bool.false_and]
      · simp [hEq]
  rw [hTest, Nat.testBit_eq_decide_div_mod_eq]; simp

private theorem mod_pow2_split (r m : Nat) (hm : 0 < m) :
    ((r / m) % 2 = 0 → r % (2 * m) = r % m) ∧
    ((r / m) % 2 ≠ 0 → m ≤ r % (2 * m) ∧ r % (2 * m) - m = r % m) := by
  have hDiv : r % (2 * m) = (r / m % 2) * m + r % m := by
    have h1 := Nat.div_add_mod r m
    have h2 := Nat.div_add_mod (r / m) 2
    have h3 : r = 2 * m * (r / m / 2) + ((r / m % 2) * m + r % m) := by
      calc r = m * (r / m) + r % m := h1.symm
        _ = m * (2 * (r / m / 2) + r / m % 2) + r % m := by rw [h2]
        _ = 2 * m * (r / m / 2) + ((r / m % 2) * m + r % m) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_comm m (r / m % 2), Nat.add_assoc]
    have hLt : (r / m % 2) * m + r % m < 2 * m := by
      have : r / m % 2 ≤ 1 := by omega
      have : r % m < m := Nat.mod_lt r hm
      have : (r / m % 2) * m ≤ 1 * m := Nat.mul_le_mul_right m ‹_›
      omega
    conv => lhs; rw [h3]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hLt]
  constructor
  · intro h0; rw [hDiv, h0]; simp
  · intro h1; have hEq : r / m % 2 = 1 := by omega
    rw [hDiv, hEq]; simp

private theorem dec32_advance {src outPfx outBs : List (BitVec 8)} {off : Nat}
    (hoff : off + 8 ≤ src.length) (hPfx : decodeValidQuads (src.take off) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap src.length) (hOutTake : outBs.take outPfx.length = outPfx)
    (hOk : (dec32Quad (src.getD off 0#8) (src.getD (off + 1) 0#8)
                      (src.getD (off + 2) 0#8) (src.getD (off + 3) 0#8)).msb = false) :
    let w := dec32Quad (src.getD off 0#8) (src.getD (off + 1) 0#8)
                       (src.getD (off + 2) 0#8) (src.getD (off + 3) 0#8)
    let outPfx' := outPfx ++ (AsmCore.leBytes32 w).take 3
    let outBs' := updateBytes outBs outPfx.length (AsmCore.leBytes32 w)
    outPfx.length + 4 ≤ outBs.length ∧
    outPfx'.length = outPfx.length + 3 ∧
    decodeValidQuads (src.take (off + 4)) = some outPfx' ∧
    outBs'.length = decodedBufCap src.length ∧
    outBs'.take outPfx'.length = outPfx' := by
  have hTakeLen : (src.take off).length = off := List.length_take_of_le (by omega)
  obtain ⟨h4, hLenPfx⟩ := decodeValidQuads_length hPfx
  rw [hTakeLen] at h4 hLenPfx
  have hW4 : outPfx.length + 4 ≤ outBs.length := by
    rw [hOutLen, hLenPfx]; exact (decode_write_bounds h4).1 hoff
  have hStep := (dec32_step_slice (by omega : off + 4 ≤ src.length) hPfx hOk).1
  refine ⟨hW4, by simp [], hStep, ?_, ?_⟩
  · rw [updateBytes_length (by simp []; omega), hOutLen]
  · simp only [List.length_append, List.length_take, leBytes32_len, Nat.min_eq_left (by omega : 3 ≤ 4)]
    exact updateBytes_take_prefix hOutTake (by simp []; omega) (by simp [])

private theorem dec32_advance_k {src outPfx outBs : List (BitVec 8)} {off k pos : Nat}
    (hoff : off + k + 8 ≤ src.length) (hPos : pos = outPfx.length)
    (hPfx : decodeValidQuads (src.take (off + k)) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap src.length) (hOutTake : outBs.take outPfx.length = outPfx)
    (hOk : (dec32Quad (src.getD (off + k) 0#8) (src.getD (off + (k + 1)) 0#8)
                      (src.getD (off + (k + 2)) 0#8) (src.getD (off + (k + 3)) 0#8)).msb = false) :
    let w := dec32Quad (src.getD (off + k) 0#8) (src.getD (off + (k + 1)) 0#8)
                       (src.getD (off + (k + 2)) 0#8) (src.getD (off + (k + 3)) 0#8)
    let outPfx' := outPfx ++ (AsmCore.leBytes32 w).take 3
    let outBs' := updateBytes outBs pos (AsmCore.leBytes32 w)
    pos + 4 ≤ outBs.length ∧
    outPfx'.length = pos + 3 ∧
    decodeValidQuads (src.take (off + (k + 4))) = some outPfx' ∧
    outBs'.length = decodedBufCap src.length ∧
    outBs'.take outPfx'.length = outPfx' := by
  subst hPos
  simpa only [Nat.add_assoc] using
    dec32_advance (off := off + k) hoff hPfx hOutLen hOutTake (by simpa only [Nat.add_assoc] using hOk)

-- Tactic macros for the 8 loads of a 32-bit LUT quad (zero metavariable search on 1024-byte tables).
local macro "step_dec32_quad0" C:ident off:ident : tactic =>
  `(tactic| (
    buf_steps; buf_load 1; focus exact src_read_w8_at ($C).srcPtr ($C).srcBytes $off ($C).hSrcLen (by omega)
    buf_steps; buf_load 1; focus exact src_read_w8_off ($C).srcPtr ($C).srcBytes $off 1 ($C).hSrcLen (by omega)
    buf_steps; buf_load 15; focus exact dec32_d1_read ($C).pl _
    buf_steps; buf_load 16; focus exact dec32_d0_read ($C).pl _
    buf_steps; buf_load 1; focus exact src_read_w8_off ($C).srcPtr ($C).srcBytes $off 2 ($C).hSrcLen (by omega)
    buf_steps; buf_load 17; focus exact dec32_d2_read ($C).pl _
    buf_steps; buf_load 1; focus exact src_read_w8_off ($C).srcPtr ($C).srcBytes $off 3 ($C).hSrcLen (by omega)
    buf_steps; buf_load 18; focus exact dec32_d3_read ($C).pl _
    buf_steps))

local macro "step_dec32_quad" C:ident off:ident k0:num k1:num k2:num k3:num : tactic =>
  `(tactic| (
    buf_steps; buf_load 1; focus exact src_read_w8_off ($C).srcPtr ($C).srcBytes $off $k0 ($C).hSrcLen (by omega)
    buf_steps; buf_load 1; focus exact src_read_w8_off ($C).srcPtr ($C).srcBytes $off $k1 ($C).hSrcLen (by omega)
    buf_steps; buf_load 15; focus exact dec32_d1_read ($C).pl _
    buf_steps; buf_load 16; focus exact dec32_d0_read ($C).pl _
    buf_steps; buf_load 1; focus exact src_read_w8_off ($C).srcPtr ($C).srcBytes $off $k2 ($C).hSrcLen (by omega)
    buf_steps; buf_load 17; focus exact dec32_d2_read ($C).pl _
    buf_steps; buf_load 1; focus exact src_read_w8_off ($C).srcPtr ($C).srcBytes $off $k3 ($C).hSrcLen (by omega)
    buf_steps; buf_load 18; focus exact dec32_d3_read ($C).pl _
    buf_steps))

private theorem dec32_bail_stub (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12)
    (b : BlockId) (off dk outPos dp : Nat) (outPfx outBs : List (BitVec 8))
    (hOff : off + dk ≤ C.srcBytes.length) (hPos : outPos + dp = outPfx.length)
    (hPfx : decodeValidQuads (C.srcBytes.take (off + dk)) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hOutTake : outBs.take outPfx.length = outPfx)
    (hb : b = 54 ∧ dk = 4 ∧ dp = 3 ∨ b = 55 ∧ dk = 8 ∧ dp = 6 ∨ b = 56 ∧ dk = 12 ∧ dp = 9 ∨
          b = 58 ∧ dk = 16 ∧ dp = 12 ∨ b = 60 ∧ dk = 20 ∧ dp = 15 ∨ b = 62 ∧ dk = 24 ∧ dp = 18 ∨
          b = 64 ∧ dk = 28 ∧ dp = 21) :
    C.Reaches b
      [.int .w64 0#64, .int .w64 C.outPtr, .int .w64 C.srclen64,
       .int .w64 (C.srcPtr + BitVec.ofNat 64 off), .int .w64 C.rbp, .int .w64 C.srcPtr,
       .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPos), .int .w64 0#64]
      (C.mkMem stBs outBs C.outlenInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (buf_steps 1; rw [ptr_add_nat, ptr_add_nat, hPos]
     exact reach_B6 C stBs hStLen _ outPfx outBs hOff hPfx hOutLen hOutTake)

private theorem reach_B51 (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12)
    (off r : Nat) (outPfx outBs : List (BitVec 8))
    (hOff : off + r % 8 + 4 ≤ C.srcBytes.length)
    (hPfx : decodeValidQuads (C.srcBytes.take off) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hOutTake : outBs.take outPfx.length = outPfx) :
    C.Reaches 51
      [.int .w64 0#64, .int .w64 C.outPtr, .int .w64 C.srclen64,
       .int .w64 (C.srcPtr + BitVec.ofNat 64 off), .int .w64 C.rbp, .int .w64 C.srcPtr,
       .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPfx.length), .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 r)]
      (C.mkMem stBs outBs C.outlenInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  buf_steps
  buf_branch
  · exact reach_B6 C stBs hStLen off outPfx outBs (by omega) hPfx hOutLen hOutTake
  · rename_i hBit2
    have hGe4 : 4 ≤ r % 8 := by
      have hNe : ((BitVec.ofNat 64 r).truncate 8 &&& (1#8 <<< 2)) ≠ 0#8 := by
        intro hZ; exact hBit2 (by simpa [show (1#8 <<< 2 : BitVec 8) = 4#8 from rfl] using hZ)
      have hDiv : (r / 4) % 2 ≠ 0 := by
        intro h0; exact hNe ((bv64_trunc8_and_pow2_eq_zero_iff r (k := 2) (by omega)).mpr h0)
      exact ((mod_pow2_split r 4 (by omega)).2 hDiv).1
    step_dec32_quad0 C off
    buf_branch
    · exact reach_B6 C stBs hStLen off outPfx outBs (by omega) hPfx hOutLen hOutTake
    · rename_i hOk
      have hMsb : (dec32Quad (C.srcBytes.getD off 0#8) (C.srcBytes.getD (off + 1) 0#8)
          (C.srcBytes.getD (off + 2) 0#8) (C.srcBytes.getD (off + 3) 0#8)).msb = false := by
        rw [← dec32Quad_d1_d0_eq, ← bv32_slt_zero_eq_msb]; exact Bool.eq_false_iff.mpr hOk
      obtain ⟨hW4, hLen', hPfx', hOutLen', hOutTake'⟩ :=
        dec32_advance (by omega : off + 8 ≤ C.srcBytes.length) hPfx hOutLen hOutTake hMsb
      buf_steps
      buf_store 2
      · rw [dec32Quad_d1_d0_eq]
        exact dec32_write_w32_zero C.outPtr outBs outPfx.length _
          (by have := C.hSrcLen; rw [hOutLen]; simp [decodedBufCap]; omega) hW4
      buf_steps 1
      exact dec32_bail_stub C stBs hStLen 54 off 4 outPfx.length 3 _ _
        (by omega) hLen'.symm hPfx' hOutLen' hOutTake' (Or.inl ⟨rfl, rfl, rfl⟩)

private theorem reach_B39 (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12)
    (off r : Nat) (outPfx outBs : List (BitVec 8))
    (hOff : off + r % 16 + 4 ≤ C.srcBytes.length) (hGe8 : 8 ≤ r % 16)
    (hPfx : decodeValidQuads (C.srcBytes.take off) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hOutTake : outBs.take outPfx.length = outPfx) :
    C.Reaches 39
      [.int .w64 0#64, .int .w64 C.outPtr, .int .w64 C.srclen64,
       .int .w64 (C.srcPtr + BitVec.ofNat 64 off), .int .w64 C.rbp, .int .w64 C.srcPtr,
       .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPfx.length), .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 r)]
      (C.mkMem stBs outBs C.outlenInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  step_dec32_quad0 C off
  buf_branch
  · exact reach_B6 C stBs hStLen off outPfx outBs (by omega) hPfx hOutLen hOutTake
  · rename_i hOk0
    have hMsb0 : (dec32Quad (C.srcBytes.getD off 0#8) (C.srcBytes.getD (off + 1) 0#8)
        (C.srcBytes.getD (off + 2) 0#8) (C.srcBytes.getD (off + 3) 0#8)).msb = false := by
      rw [← dec32Quad_d1_d0_eq, ← bv32_slt_zero_eq_msb]; exact Bool.eq_false_iff.mpr hOk0
    obtain ⟨hW0, hLen1, hPfx1, hOutLen1, hOutTake1⟩ :=
      dec32_advance (by omega : off + 8 ≤ C.srcBytes.length) hPfx hOutLen hOutTake hMsb0
    buf_steps
    buf_store 2
    · rw [dec32Quad_d1_d0_eq]
      exact dec32_write_w32_zero C.outPtr outBs outPfx.length _
        (by have := C.hSrcLen; rw [hOutLen]; simp [decodedBufCap]; omega) hW0
    step_dec32_quad C off 4 5 6 7
    buf_branch
    · exact dec32_bail_stub C stBs hStLen 54 off 4 outPfx.length 3 _ _
        (by omega) hLen1.symm hPfx1 hOutLen1 hOutTake1 (Or.inl ⟨rfl, rfl, rfl⟩)
    · rename_i hOk1
      have hMsb1 : (dec32Quad (C.srcBytes.getD (off + 4) 0#8) (C.srcBytes.getD (off + 5) 0#8)
          (C.srcBytes.getD (off + 6) 0#8) (C.srcBytes.getD (off + 7) 0#8)).msb = false := by
        rw [← dec32Quad_d1_d0_eq, ← bv32_slt_zero_eq_msb]; exact Bool.eq_false_iff.mpr hOk1
      obtain ⟨hW1, hLen2, hPfx2, hOutLen2, hOutTake2⟩ :=
        dec32_advance_k (k := 4) (pos := outPfx.length + 3) (by omega) hLen1.symm hPfx1 hOutLen1 hOutTake1 hMsb1
      buf_steps
      buf_store 2
      · rw [dec32Quad_d1_d0_eq]
        exact dec32_write_w32_off C.outPtr _ outPfx.length 3 _
          (by have := C.hSrcLen; rw [hOutLen1]; simp [decodedBufCap]; omega) hW1
      buf_steps 1
      rw [ptr_add_nat, ptr_add_nat, show outPfx.length + 6 = _ from hLen2.symm]
      have hMod8 : r % 16 - 8 = r % 8 := by omega
      exact reach_B51 C stBs hStLen (off + 8) r _ _ (by omega) hPfx2 hOutLen2 hOutTake2

private theorem reach_B38 (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12)
    (off r : Nat) (outPfx outBs : List (BitVec 8))
    (hOff : off + r % 16 + 4 ≤ C.srcBytes.length)
    (hPfx : decodeValidQuads (C.srcBytes.take off) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hOutTake : outBs.take outPfx.length = outPfx) :
    C.Reaches 38
      [.int .w64 0#64, .int .w64 C.outPtr, .int .w64 C.srclen64,
       .int .w64 (C.srcPtr + BitVec.ofNat 64 off), .int .w64 C.rbp, .int .w64 C.srcPtr,
       .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPfx.length), .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 r)]
      (C.mkMem stBs outBs C.outlenInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  buf_steps
  buf_branch
  · rename_i hZ8
    have hDiv : (r / 8) % 2 = 0 :=
      (bv64_trunc8_and_pow2_eq_zero_iff r (k := 3) (by omega)).mp
        (by simpa [show (1#8 <<< 3 : BitVec 8) = 8#8 from rfl] using hZ8)
    have hMod := (mod_pow2_split r 8 (by omega)).1 hDiv
    exact reach_B51 C stBs hStLen off r outPfx outBs (by omega) hPfx hOutLen hOutTake
  · rename_i hNe8
    have hDiv : (r / 8) % 2 ≠ 0 := by
      intro h0; exact hNe8 (by
        have h := (bv64_trunc8_and_pow2_eq_zero_iff r (k := 3) (by omega)).mpr h0
        simpa [show (1#8 <<< 3 : BitVec 8) = 8#8 from rfl] using h)
    have hGe8 := ((mod_pow2_split r 8 (by omega)).2 hDiv).1
    exact reach_B39 C stBs hStLen off r outPfx outBs hOff hGe8 hPfx hOutLen hOutTake

private theorem reach_B46 (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12)
    (off r : Nat) (outPfx outBs : List (BitVec 8))
    (hOff : off + r % 32 + 4 ≤ C.srcBytes.length) (hGe16 : 16 ≤ r % 32)
    (hPfx : decodeValidQuads (C.srcBytes.take off) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hOutTake : outBs.take outPfx.length = outPfx) :
    C.Reaches 46
      [.int .w64 0#64, .int .w64 C.outPtr, .int .w64 C.srclen64,
       .int .w64 (C.srcPtr + BitVec.ofNat 64 off), .int .w64 C.rbp, .int .w64 C.srcPtr,
       .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPfx.length), .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 r)]
      (C.mkMem stBs outBs C.outlenInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  -- Quad 0 (B46)
  step_dec32_quad0 C off; buf_branch
  · exact reach_B6 C stBs hStLen off outPfx outBs (by omega) hPfx hOutLen hOutTake
  · rename_i hOk0
    have hMsb0 : (dec32Quad (C.srcBytes.getD off 0#8) (C.srcBytes.getD (off + 1) 0#8)
        (C.srcBytes.getD (off + 2) 0#8) (C.srcBytes.getD (off + 3) 0#8)).msb = false := by
      rw [← dec32Quad_d1_d0_eq, ← bv32_slt_zero_eq_msb]; exact Bool.eq_false_iff.mpr hOk0
    obtain ⟨hW0, hLen1, hPfx1, hOutLen1, hOutTake1⟩ :=
      dec32_advance (by omega : off + 8 ≤ C.srcBytes.length) hPfx hOutLen hOutTake hMsb0
    buf_steps; buf_store 2
    · rw [dec32Quad_d1_d0_eq]
      exact dec32_write_w32_zero C.outPtr outBs outPfx.length _
        (by have := C.hSrcLen; rw [hOutLen]; simp [decodedBufCap]; omega) hW0
    -- Quad 1 (B47)
    step_dec32_quad C off 4 5 6 7; buf_branch
    · exact dec32_bail_stub C stBs hStLen 54 off 4 outPfx.length 3 _ _
        (by omega) hLen1.symm hPfx1 hOutLen1 hOutTake1 (Or.inl ⟨rfl, rfl, rfl⟩)
    · rename_i hOk1
      have hMsb1 : (dec32Quad (C.srcBytes.getD (off + 4) 0#8) (C.srcBytes.getD (off + 5) 0#8)
          (C.srcBytes.getD (off + 6) 0#8) (C.srcBytes.getD (off + 7) 0#8)).msb = false := by
        rw [← dec32Quad_d1_d0_eq, ← bv32_slt_zero_eq_msb]; exact Bool.eq_false_iff.mpr hOk1
      obtain ⟨hW1, hLen2, hPfx2, hOutLen2, hOutTake2⟩ :=
        dec32_advance_k (k := 4) (pos := outPfx.length + 3) (by omega) hLen1.symm hPfx1 hOutLen1 hOutTake1 hMsb1
      buf_steps; buf_store 2
      · rw [dec32Quad_d1_d0_eq]
        exact dec32_write_w32_off C.outPtr _ outPfx.length 3 _
          (by have := C.hSrcLen; rw [hOutLen1]; simp [decodedBufCap]; omega) hW1
      -- Quad 2 (B48)
      step_dec32_quad C off 8 9 10 11; buf_branch
      · exact dec32_bail_stub C stBs hStLen 55 off 8 outPfx.length 6 _ _
          (by omega) (by omega) hPfx2 hOutLen2 hOutTake2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · rename_i hOk2
        have hMsb2 : (dec32Quad (C.srcBytes.getD (off + 8) 0#8) (C.srcBytes.getD (off + 9) 0#8)
            (C.srcBytes.getD (off + 10) 0#8) (C.srcBytes.getD (off + 11) 0#8)).msb = false := by
          rw [← dec32Quad_d1_d0_eq, ← bv32_slt_zero_eq_msb]; exact Bool.eq_false_iff.mpr hOk2
        obtain ⟨hW2, hLen3, hPfx3, hOutLen3, hOutTake3⟩ :=
          dec32_advance_k (k := 8) (pos := outPfx.length + 6) (by omega) (by omega) hPfx2 hOutLen2 hOutTake2 hMsb2
        buf_steps; buf_store 2
        · rw [dec32Quad_d1_d0_eq]
          exact dec32_write_w32_off C.outPtr _ outPfx.length 6 _
            (by have := C.hSrcLen; rw [hOutLen2]; simp [decodedBufCap]; omega) hW2
        -- Quad 3 (B49)
        step_dec32_quad C off 12 13 14 15; buf_branch
        · exact dec32_bail_stub C stBs hStLen 56 off 12 outPfx.length 9 _ _
            (by omega) (by omega) hPfx3 hOutLen3 hOutTake3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        · rename_i hOk3
          have hMsb3 : (dec32Quad (C.srcBytes.getD (off + 12) 0#8) (C.srcBytes.getD (off + 13) 0#8)
              (C.srcBytes.getD (off + 14) 0#8) (C.srcBytes.getD (off + 15) 0#8)).msb = false := by
            rw [← dec32Quad_d1_d0_eq, ← bv32_slt_zero_eq_msb]; exact Bool.eq_false_iff.mpr hOk3
          obtain ⟨hW3, hLen4, hPfx4, hOutLen4, hOutTake4⟩ :=
            dec32_advance_k (k := 12) (pos := outPfx.length + 9) (by omega) (by omega) hPfx3 hOutLen3 hOutTake3 hMsb3
          buf_steps; buf_store 2
          · rw [dec32Quad_d1_d0_eq]
            exact dec32_write_w32_off C.outPtr _ outPfx.length 9 _
              (by have := C.hSrcLen; rw [hOutLen3]; simp [decodedBufCap]; omega) hW3
          buf_steps
          have hMod16 : r % 32 - 16 = r % 16 := by omega
          buf_branch
          · rename_i hNe8
            have hDiv : (r / 8) % 2 ≠ 0 := by
              intro h0
              have h := (bv64_trunc8_and_pow2_eq_zero_iff r (k := 3) (by omega)).mpr h0
              rw [show (1#8 <<< 3 : BitVec 8) = 8#8 from rfl] at h
              simp only [h, bne_self_eq_false, Bool.false_eq_true] at hNe8
            have hGe8 := ((mod_pow2_split r 8 (by omega)).2 hDiv).1
            rw [ptr_add_nat, ptr_add_nat, ← hLen4]
            exact reach_B39 C stBs hStLen (off + 16) r _ _ (by omega) hGe8 hPfx4 hOutLen4 hOutTake4
          · rename_i hZ8
            have hDiv : (r / 8) % 2 = 0 :=
              (bv64_trunc8_and_pow2_eq_zero_iff r (k := 3) (by omega)).mp
                (by simpa [show (1#8 <<< 3 : BitVec 8) = 8#8 from rfl] using hZ8)
            have hMod8 := (mod_pow2_split r 8 (by omega)).1 hDiv
            rw [ptr_add_nat, ptr_add_nat, ← hLen4]
            exact reach_B51 C stBs hStLen (off + 16) r _ _ (by omega) hPfx4 hOutLen4 hOutTake4

private theorem reach_B37 (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12)
    (off r : Nat) (outPfx outBs : List (BitVec 8))
    (hOff : off + r % 32 + 4 ≤ C.srcBytes.length)
    (hPfx : decodeValidQuads (C.srcBytes.take off) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hOutTake : outBs.take outPfx.length = outPfx) :
    C.Reaches 37
      [.int .w64 0#64, .int .w64 C.outPtr, .int .w64 C.srclen64,
       .int .w64 (C.srcPtr + BitVec.ofNat 64 off), .int .w64 C.rbp, .int .w64 C.srcPtr,
       .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPfx.length), .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 r)]
      (C.mkMem stBs outBs C.outlenInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  buf_steps
  buf_branch
  · rename_i hNe16
    have hDiv : (r / 16) % 2 ≠ 0 := by
      intro h0
      have h := (bv64_trunc8_and_pow2_eq_zero_iff r (k := 4) (by omega)).mpr h0
      rw [show (1#8 <<< 4 : BitVec 8) = 16#8 from rfl] at h
      simp only [h, bne_self_eq_false, Bool.false_eq_true] at hNe16
    have hGe16 := ((mod_pow2_split r 16 (by omega)).2 hDiv).1
    exact reach_B46 C stBs hStLen off r outPfx outBs hOff hGe16 hPfx hOutLen hOutTake
  · rename_i hZ16
    have hDiv : (r / 16) % 2 = 0 :=
      (bv64_trunc8_and_pow2_eq_zero_iff r (k := 4) (by omega)).mp
        (by simpa [show (1#8 <<< 4 : BitVec 8) = 16#8 from rfl] using hZ16)
    have hMod := (mod_pow2_split r 16 (by omega)).1 hDiv
    exact reach_B38 C stBs hStLen off r outPfx outBs (by omega) hPfx hOutLen hOutTake

private theorem reach_B28 (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12) (r : Nat) :
    ∀ (n off : Nat) (outPfx outBs : List (BitVec 8)),
      0 < n →
      off + 32 * n + r % 32 + 4 ≤ C.srcBytes.length →
      decodeValidQuads (C.srcBytes.take off) = some outPfx →
      outBs.length = decodedBufCap C.srcBytes.length →
      outBs.take outPfx.length = outPfx →
      C.Reaches 28
        [.int .w64 0#64, .int .w64 C.outPtr, .int .w64 C.srclen64,
         .int .w64 (C.srcPtr + BitVec.ofNat 64 off), .int .w64 C.rbp, .int .w64 C.srcPtr,
         .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
         .int .w64 (C.outPtr + BitVec.ofNat 64 outPfx.length), .int .w64 0#64,
         .int .w64 (BitVec.ofNat 64 r), .int .w64 (BitVec.ofNat 64 n)]
        (C.mkMem stBs outBs C.outlenInit) := by
  intro n
  induction n with
  | zero => intro _ _ _ hn; omega
  | succ k ih =>
    intro off outPfx outBs _ hOff hPfx hOutLen hOutTake
    dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
    -- 8 pipelined 32-bit LUT quads (B28..B35) + loop footer (B36)
    step_dec32_quad0 C off; buf_branch
    · exact reach_B6 C stBs hStLen off outPfx outBs (by omega) hPfx hOutLen hOutTake
    · rename_i hOk0
      have hMsb0 : (dec32Quad (C.srcBytes.getD off 0#8) (C.srcBytes.getD (off + 1) 0#8)
          (C.srcBytes.getD (off + 2) 0#8) (C.srcBytes.getD (off + 3) 0#8)).msb = false := by
        rw [← dec32Quad_d1_d0_eq, ← bv32_slt_zero_eq_msb]; exact Bool.eq_false_iff.mpr hOk0
      obtain ⟨hW0, hLen1, hPfx1, hOutLen1, hOutTake1⟩ :=
        dec32_advance (by omega : off + 8 ≤ C.srcBytes.length) hPfx hOutLen hOutTake hMsb0
      buf_steps; buf_store 2
      · rw [dec32Quad_d1_d0_eq]
        exact dec32_write_w32_zero C.outPtr outBs outPfx.length _
          (by have := C.hSrcLen; rw [hOutLen]; simp [decodedBufCap]; omega) hW0
      step_dec32_quad C off 4 5 6 7; buf_branch
      · exact dec32_bail_stub C stBs hStLen 54 off 4 outPfx.length 3 _ _
          (by omega) hLen1.symm hPfx1 hOutLen1 hOutTake1 (Or.inl ⟨rfl, rfl, rfl⟩)
      · rename_i hOk1
        have hMsb1 : (dec32Quad (C.srcBytes.getD (off + 4) 0#8) (C.srcBytes.getD (off + 5) 0#8)
            (C.srcBytes.getD (off + 6) 0#8) (C.srcBytes.getD (off + 7) 0#8)).msb = false := by
          rw [← dec32Quad_d1_d0_eq, ← bv32_slt_zero_eq_msb]; exact Bool.eq_false_iff.mpr hOk1
        obtain ⟨hW1, hLen2, hPfx2, hOutLen2, hOutTake2⟩ :=
          dec32_advance_k (k := 4) (pos := outPfx.length + 3) (by omega) hLen1.symm hPfx1 hOutLen1 hOutTake1 hMsb1
        buf_steps; buf_store 2
        · rw [dec32Quad_d1_d0_eq]
          exact dec32_write_w32_off C.outPtr _ outPfx.length 3 _
            (by have := C.hSrcLen; rw [hOutLen1]; simp [decodedBufCap]; omega) hW1
        step_dec32_quad C off 8 9 10 11; buf_branch
        · exact dec32_bail_stub C stBs hStLen 55 off 8 outPfx.length 6 _ _
            (by omega) (by omega) hPfx2 hOutLen2 hOutTake2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        · rename_i hOk2
          have hMsb2 : (dec32Quad (C.srcBytes.getD (off + 8) 0#8) (C.srcBytes.getD (off + 9) 0#8)
              (C.srcBytes.getD (off + 10) 0#8) (C.srcBytes.getD (off + 11) 0#8)).msb = false := by
            rw [← dec32Quad_d1_d0_eq, ← bv32_slt_zero_eq_msb]; exact Bool.eq_false_iff.mpr hOk2
          obtain ⟨hW2, hLen3, hPfx3, hOutLen3, hOutTake3⟩ :=
            dec32_advance_k (k := 8) (pos := outPfx.length + 6) (by omega) (by omega) hPfx2 hOutLen2 hOutTake2 hMsb2
          buf_steps; buf_store 2
          · rw [dec32Quad_d1_d0_eq]
            exact dec32_write_w32_off C.outPtr _ outPfx.length 6 _
              (by have := C.hSrcLen; rw [hOutLen2]; simp [decodedBufCap]; omega) hW2
          step_dec32_quad C off 12 13 14 15; buf_branch
          · exact dec32_bail_stub C stBs hStLen 56 off 12 outPfx.length 9 _ _
              (by omega) (by omega) hPfx3 hOutLen3 hOutTake3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
          · rename_i hOk3
            have hMsb3 : (dec32Quad (C.srcBytes.getD (off + 12) 0#8) (C.srcBytes.getD (off + 13) 0#8)
                (C.srcBytes.getD (off + 14) 0#8) (C.srcBytes.getD (off + 15) 0#8)).msb = false := by
              rw [← dec32Quad_d1_d0_eq, ← bv32_slt_zero_eq_msb]; exact Bool.eq_false_iff.mpr hOk3
            obtain ⟨hW3, hLen4, hPfx4, hOutLen4, hOutTake4⟩ :=
              dec32_advance_k (k := 12) (pos := outPfx.length + 9) (by omega) (by omega) hPfx3 hOutLen3 hOutTake3 hMsb3
            buf_steps; buf_store 2
            · rw [dec32Quad_d1_d0_eq]
              exact dec32_write_w32_off C.outPtr _ outPfx.length 9 _
                (by have := C.hSrcLen; rw [hOutLen3]; simp [decodedBufCap]; omega) hW3
            step_dec32_quad C off 16 17 18 19; buf_branch
            · exact dec32_bail_stub C stBs hStLen 58 off 16 outPfx.length 12 _ _
                (by omega) (by omega) hPfx4 hOutLen4 hOutTake4 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
            · rename_i hOk4
              have hMsb4 : (dec32Quad (C.srcBytes.getD (off + 16) 0#8) (C.srcBytes.getD (off + 17) 0#8)
                  (C.srcBytes.getD (off + 18) 0#8) (C.srcBytes.getD (off + 19) 0#8)).msb = false := by
                rw [← dec32Quad_d1_d0_eq, ← bv32_slt_zero_eq_msb]; exact Bool.eq_false_iff.mpr hOk4
              obtain ⟨hW4, hLen5, hPfx5, hOutLen5, hOutTake5⟩ :=
                dec32_advance_k (k := 16) (pos := outPfx.length + 12) (by omega) (by omega) hPfx4 hOutLen4 hOutTake4 hMsb4
              buf_steps; buf_store 2
              · rw [dec32Quad_d1_d0_eq]
                exact dec32_write_w32_off C.outPtr _ outPfx.length 12 _
                  (by have := C.hSrcLen; rw [hOutLen4]; simp [decodedBufCap]; omega) hW4
              step_dec32_quad C off 20 21 22 23; buf_branch
              · exact dec32_bail_stub C stBs hStLen 60 off 20 outPfx.length 15 _ _
                  (by omega) (by omega) hPfx5 hOutLen5 hOutTake5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
              · rename_i hOk5
                have hMsb5 : (dec32Quad (C.srcBytes.getD (off + 20) 0#8) (C.srcBytes.getD (off + 21) 0#8)
                    (C.srcBytes.getD (off + 22) 0#8) (C.srcBytes.getD (off + 23) 0#8)).msb = false := by
                  rw [← dec32Quad_d1_d0_eq, ← bv32_slt_zero_eq_msb]; exact Bool.eq_false_iff.mpr hOk5
                obtain ⟨hW5, hLen6, hPfx6, hOutLen6, hOutTake6⟩ :=
                  dec32_advance_k (k := 20) (pos := outPfx.length + 15) (by omega) (by omega) hPfx5 hOutLen5 hOutTake5 hMsb5
                buf_steps; buf_store 2
                · rw [dec32Quad_d1_d0_eq]
                  exact dec32_write_w32_off C.outPtr _ outPfx.length 15 _
                    (by have := C.hSrcLen; rw [hOutLen5]; simp [decodedBufCap]; omega) hW5
                step_dec32_quad C off 24 25 26 27; buf_branch
                · exact dec32_bail_stub C stBs hStLen 62 off 24 outPfx.length 18 _ _
                    (by omega) (by omega) hPfx6 hOutLen6 hOutTake6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
                · rename_i hOk6
                  have hMsb6 : (dec32Quad (C.srcBytes.getD (off + 24) 0#8) (C.srcBytes.getD (off + 25) 0#8)
                      (C.srcBytes.getD (off + 26) 0#8) (C.srcBytes.getD (off + 27) 0#8)).msb = false := by
                    rw [← dec32Quad_d1_d0_eq, ← bv32_slt_zero_eq_msb]; exact Bool.eq_false_iff.mpr hOk6
                  obtain ⟨hW6, hLen7, hPfx7, hOutLen7, hOutTake7⟩ :=
                    dec32_advance_k (k := 24) (pos := outPfx.length + 18) (by omega) (by omega) hPfx6 hOutLen6 hOutTake6 hMsb6
                  buf_steps; buf_store 2
                  · rw [dec32Quad_d1_d0_eq]
                    exact dec32_write_w32_off C.outPtr _ outPfx.length 18 _
                      (by have := C.hSrcLen; rw [hOutLen6]; simp [decodedBufCap]; omega) hW6
                  step_dec32_quad C off 28 29 30 31; buf_branch
                  · exact dec32_bail_stub C stBs hStLen 64 off 28 outPfx.length 21 _ _
                      (by omega) (by omega) hPfx7 hOutLen7 hOutTake7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))
                  · rename_i hOk7
                    have hMsb7 : (dec32Quad (C.srcBytes.getD (off + 28) 0#8) (C.srcBytes.getD (off + 29) 0#8)
                        (C.srcBytes.getD (off + 30) 0#8) (C.srcBytes.getD (off + 31) 0#8)).msb = false := by
                      rw [← dec32Quad_d1_d0_eq, ← bv32_slt_zero_eq_msb]; exact Bool.eq_false_iff.mpr hOk7
                    obtain ⟨hW7, hLen8, hPfx8, hOutLen8, hOutTake8⟩ :=
                      dec32_advance_k (k := 28) (pos := outPfx.length + 21) (by omega) (by omega) hPfx7 hOutLen7 hOutTake7 hMsb7
                    buf_steps; buf_store 2
                    · rw [dec32Quad_d1_d0_eq]
                      exact dec32_write_w32_off C.outPtr _ outPfx.length 21 _
                        (by have := C.hSrcLen; rw [hOutLen7]; simp [decodedBufCap]; omega) hW7
                    buf_pure
                    have hDec : BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k :=
                      rem_sub_one (by omega) (by have := C.hSrcLen; omega)
                    cases k with
                    | zero =>
                      buf_br_f (by intro h; rw [hDec] at h; simp at h)
                      rw [ptr_add_nat, ptr_add_nat, ← hLen8]
                      exact reach_B37 C stBs hStLen (off + 32) r _ _ (by omega) hPfx8 hOutLen8 hOutTake8
                    | succ k' =>
                      buf_br_t (by
                        rw [hDec]; simp [ofNat64_ne_zero (r := k' + 1) (by omega) (by have := C.hSrcLen; omega)])
                      rw [hDec, ptr_add_nat, ptr_add_nat, ← hLen8]
                      exact ih (off + 32) _ _ (by omega) (by omega) hPfx8 hOutLen8 hOutTake8

private theorem reach_B5 (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12)
    (off : Nat) (outPfx outBs : List (BitVec 8))
    (hOff : off ≤ C.srcBytes.length)
    (hPfx : decodeValidQuads (C.srcBytes.take off) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hOutTake : outBs.take outPfx.length = outPfx) :
    C.Reaches 5
      [.int .w64 0#64, .int .w64 C.outPtr, .int .w64 C.srclen64,
       .int .w64 (C.srcPtr + BitVec.ofNat 64 off), .int .w64 C.rbp, .int .w64 C.srcPtr,
       .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPfx.length), .int .w64 0#64]
      (C.mkMem stBs outBs C.outlenInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  buf_steps
  have hRem : C.srcPtr - (C.srcPtr + BitVec.ofNat 64 off) + C.srclen64 =
      BitVec.ofNat 64 (C.srcBytes.length - off) := by
    have hSrc := C.hSrcLen
    have : C.srcPtr - (C.srcPtr + BitVec.ofNat 64 off) + C.srclen64 =
        C.srclen64 - BitVec.ofNat 64 off := by bv_omega
    rw [this]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (show C.srcBytes.length < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show C.srcBytes.length - off < 2 ^ 64 by omega)]; omega
  rw [hRem]
  buf_branch
  · rename_i hGe8
    have hRemGe8 : 8 ≤ C.srcBytes.length - off := by
      have hSrc := C.hSrcLen
      simp only [BitVec.ule_iff_toNat_le, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show C.srcBytes.length - off < 2 ^ 64 by omega)] at hGe8
      simpa using hGe8
    buf_steps
    let r := C.srcBytes.length - off - 4
    have hSub4 : BitVec.ofNat 64 (C.srcBytes.length - off) + 0xfffffffffffffffc#64 =
        BitVec.ofNat 64 r := by
      have h1 : BitVec.ofNat 64 (C.srcBytes.length - off) = BitVec.ofNat 64 r + 4#64 := by
        rw [← BitVec.ofNat_add]; congr 1; omega
      rw [h1, BitVec.add_assoc, show (4#64 : BitVec 64) + 0xfffffffffffffffc#64 = 0#64 from rfl, BitVec.add_zero]
    have hShr : BitVec.ofNat 64 r >>> 5 = BitVec.ofNat 64 (r / 32) :=
      bv64_ushiftRight_ofNat (by have := C.hSrcLen; omega)
    rw [hSub4, hShr]
    cases hN : r / 32 with
    | zero =>
      buf_br_t (by decide)
      exact reach_B37 C stBs hStLen off r outPfx outBs (by omega) hPfx hOutLen hOutTake
    | succ k =>
      buf_br_f (by
        intro h; simp at h
        exact ofNat64_ne_zero (r := k + 1) (by omega) (by have := C.hSrcLen; omega) h)
      exact reach_B28 C stBs hStLen r (k + 1) off outPfx outBs (by omega) (by omega) hPfx hOutLen hOutTake
  · exact reach_B6 C stBs hStLen off outPfx outBs hOff hPfx hOutLen hOutTake

/-! ## Section 5: SSSE3 SIMD Decode Loop & Binary Remainder (`B11..B26`, `B42..B45`, `B57..B72`) -/

private theorem src_read_w128_at (base : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (hLen : bs.length < 2 ^ 61) (hBound : off + 16 ≤ bs.length) :
    (BufCell.init base .discarded bs).read (base + BitVec.ofNat 64 off) .w128 =
      some (.v128 (AsmCore.word128OfBytesLE ((bs.drop off).take 16) 0)) := by
  rw [BufCell.read_init_at base .discarded bs off .w128 (by omega) (by simp [MemW.bytes]; omega)]
  rfl

private theorem src_read_w128_off (base : BitVec 64) (bs : List (BitVec 8)) (off k : Nat)
    (hLen : bs.length < 2 ^ 61) (hBound : off + k + 16 ≤ bs.length) :
    (BufCell.init base .discarded bs).read (base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) .w128 =
      some (.v128 (AsmCore.word128OfBytesLE ((bs.drop (off + k)).take 16) 0)) := by
  rw [ptr_add_nat]; exact src_read_w128_at base bs (off + k) hLen hBound

private theorem out_write_w128_zero (base : BitVec 64) (bs : List (BitVec 8)) (pos : Nat) (v : BitVec 128)
    (hLen : bs.length ≤ 2 ^ 64) (hBound : pos + 16 ≤ bs.length) :
    (BufCell.init base .full bs).write (base + BitVec.ofNat 64 pos) .w128 (.v128 v) =
      some [BufCell.init base .full (updateBytes bs pos (AsmCore.leBytes128 v))] := by
  simpa [Val.encodeLE] using
    BufCell.write_init_at base bs pos .w128 (.v128 v) hLen (by simp [MemW.bytes]; omega)

private theorem out_write_w128_off (base : BitVec 64) (bs : List (BitVec 8)) (pos k : Nat) (v : BitVec 128)
    (hLen : bs.length ≤ 2 ^ 64) (hBound : pos + k + 16 ≤ bs.length) :
    (BufCell.init base .full bs).write (base + BitVec.ofNat 64 pos + BitVec.ofNat 64 k) .w128 (.v128 v) =
      some [BufCell.init base .full (updateBytes bs (pos + k) (AsmCore.leBytes128 v))] := by
  rw [ptr_add_nat]; exact out_write_w128_zero base bs (pos + k) v hLen hBound

private theorem ptr_sub_neg128 (p : BitVec 64) (off : Nat) :
    p + BitVec.ofNat 64 off - 0xffffffffffffff80#64 = p + BitVec.ofNat 64 (off + 128) := by
  have h : p + BitVec.ofNat 64 off - 0xffffffffffffff80#64 = p + (BitVec.ofNat 64 off + 128#64) := by bv_omega
  rw [h, ← BitVec.ofNat_add]

private theorem ssse3_advance_k {src outPfx outBs : List (BitVec 8)} {off k pos : Nat}
    (hoff : off + k + 24 ≤ src.length) (hPos : pos = outPfx.length)
    (hPfx : decodeValidQuads (src.take (off + k)) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap src.length) (hOutTake : outBs.take outPfx.length = outPfx)
    (hPmov : (_root_.X86.computePmovmskbAux (_root_.X86.computePackedInt (.pcmpgt .b8)
      (decValidMask128 decMaskHiElf decMask0F
        (AsmCore.word128OfBytesLE ((src.drop (off + k)).take 16) 0)) 0#128) 16 0#64).truncate 32 = 0#32) :
    let v := AsmCore.word128OfBytesLE ((src.drop (off + k)).take 16) 0
    let res := decReshuffle128 decShufMask (decTranslate128 decMaskHiElf v)
    let outPfx' := outPfx ++ (AsmCore.leBytes128 res).take 12
    let outBs' := updateBytes outBs pos (AsmCore.leBytes128 res)
    pos + 16 ≤ outBs.length ∧
    outPfx'.length = pos + 12 ∧
    decodeValidQuads (src.take (off + (k + 16))) = some outPfx' ∧
    outBs'.length = decodedBufCap src.length ∧
    outBs'.take outPfx'.length = outPfx' := by
  subst hPos
  have hTakeLen : (src.take (off + k)).length = off + k := List.length_take_of_le (by omega)
  obtain ⟨h4, hLenPfx⟩ := decodeValidQuads_length hPfx
  rw [hTakeLen] at h4 hLenPfx
  have hW16 : outPfx.length + 16 ≤ outBs.length := by
    rw [hOutLen, hLenPfx]; exact (decode_write_bounds h4).2.1 hoff
  have hSliceLen : ((src.drop (off + k)).take 16).length = 16 := by simp; omega
  have hV : xmmBytes (AsmCore.word128OfBytesLE ((src.drop (off + k)).take 16) 0) =
      (src.drop (off + k)).take 16 := xmmBytes_word128OfBytesLE hSliceLen
  have hValid : decValidMask128 decMaskHiElf decMask0F
      (AsmCore.word128OfBytesLE ((src.drop (off + k)).take 16) 0) = 0#128 :=
    decValidMask128_eq_zero_of_pmovmskb decMaskHiElf decMask0F _ (Or.inr rfl) (Or.inr rfl)
      ((pmovmskb_trunc32_zero_iff _).mp hPmov)
  have hStep := ssse3_dec_step_slice (off := off + k) hPfx hV (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) hValid
  have hStep' : decodeValidQuads (src.take (off + (k + 16))) =
      some (outPfx ++ (AsmCore.leBytes128 (decReshuffle128 decShufMask
        (decTranslate128 decMaskHiElf (AsmCore.word128OfBytesLE ((src.drop (off + k)).take 16) 0)))).take 12) := by
    rw [hStep.2.2]; simpa only [Nat.add_assoc] using hStep.2.1
  have hL128 : ∀ v : BitVec 128, (AsmCore.leBytes128 v).length = 16 := fun _ => rfl
  refine ⟨hW16, by simp [hL128], hStep', ?_, ?_⟩
  · rw [updateBytes_length (by rw [hL128]; omega), hOutLen]
  · simp only [List.length_append, List.length_take, hL128, Nat.min_eq_left (by omega : 12 ≤ 16)]
    exact updateBytes_take_prefix hOutTake (by rw [hL128]; omega) (by rw [hL128]; omega)

private theorem ssse3_advance_0 {src outPfx outBs : List (BitVec 8)} {off : Nat}
    (hoff : off + 24 ≤ src.length)
    (hPfx : decodeValidQuads (src.take off) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap src.length) (hOutTake : outBs.take outPfx.length = outPfx)
    (hPmov : (_root_.X86.computePmovmskbAux (_root_.X86.computePackedInt (.pcmpgt .b8)
      (decValidMask128 decMaskHiElf decMask0F
        (AsmCore.word128OfBytesLE ((src.drop off).take 16) 0)) 0#128) 16 0#64).truncate 32 = 0#32) :
    let v := AsmCore.word128OfBytesLE ((src.drop off).take 16) 0
    let res := decReshuffle128 decShufMask (decTranslate128 decMaskHiElf v)
    let outPfx' := outPfx ++ (AsmCore.leBytes128 res).take 12
    let outBs' := updateBytes outBs outPfx.length (AsmCore.leBytes128 res)
    outPfx.length + 16 ≤ outBs.length ∧
    outPfx'.length = outPfx.length + 12 ∧
    decodeValidQuads (src.take (off + 16)) = some outPfx' ∧
    outBs'.length = decodedBufCap src.length ∧
    outBs'.take outPfx'.length = outPfx' := by
  simpa only [Nat.add_zero, Nat.zero_add] using
    ssse3_advance_k (off := off) (k := 0) (pos := outPfx.length) hoff rfl hPfx hOutLen hOutTake hPmov

-- Automatic stepper for pure ops, SSSE3 `isaRaw` ops, `.rodata` alignment asserts + `.w128` loads, and `decLutRoll` `.w64` loads.
local macro "step_ssse3_body" C:ident : tactic =>
  `(tactic| repeat (first
    | buf_pure
    | apply step_raw62_4 rfl
    | apply step_raw_val rfl rfl
    | (apply step_assert (by
          dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.asBool, ssse3SymAddr]
          simp only [($C).hAlign1, ($C).hAlign2, ($C).hAlign3, ($C).hAlign4,
            ($C).hAlign5, ($C).hAlign7, ($C).hAlign8, ($C).hAlign9, beq_self_eq_true]
          done)
       try buf_pure
       first
       | (buf_load 6;  focus (dsimp only [ssse3SymAddr]; exact ro_read_w128 (($C).pl.atomAddr cst16_offe0Atom.id) decMaskHiElf))
       | (buf_load 7;  focus (dsimp only [ssse3SymAddr]; exact ro_read_w128 (($C).pl.atomAddr cst16_off0Atom.id)  decLutHi))
       | (buf_load 8;  focus (dsimp only [ssse3SymAddr]; exact ro_read_w128 (($C).pl.atomAddr cst16_off10Atom.id) decMask0F))
       | (buf_load 9;  focus (dsimp only [ssse3SymAddr]; exact ro_read_w128 (($C).pl.atomAddr cst16_off90Atom.id) decLutLo))
       | (buf_load 10; focus (dsimp only [ssse3SymAddr]; exact ro_read_w128 (($C).pl.atomAddr cst16_off40Atom.id) decMask2F))
       | (buf_load 12; focus (dsimp only [ssse3SymAddr]; exact ro_read_w128 (($C).pl.atomAddr cst16_offf0Atom.id) decMul1))
       | (buf_load 13; focus (dsimp only [ssse3SymAddr]; exact ro_read_w128 (($C).pl.atomAddr cst16_off80Atom.id) decMul2))
       | (buf_load 14; focus (dsimp only [ssse3SymAddr]; exact ro_read_w128 (($C).pl.atomAddr cst16_offd0Atom.id) decShufMask)))
    | (buf_load 11; focus (dsimp only [ssse3SymAddr]; exact ro_read_decLutRoll_w64 (($C).pl.atomAddr cst16_off60Atom.id)))))

private theorem ssse3_bail_stub (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12)
    (b : BlockId) (off dk outPos dp : Nat) (outPfx outBs : List (BitVec 8))
    (hOff : off + dk ≤ C.srcBytes.length) (hPos : outPos + dp = outPfx.length)
    (hPfx : decodeValidQuads (C.srcBytes.take (off + dk)) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hOutTake : outBs.take outPfx.length = outPfx)
    (hb : b = 70 ∧ dk = 16 ∧ dp = 12 ∨ b = 45 ∧ dk = 32 ∧ dp = 24 ∨ b = 66 ∧ dk = 48 ∧ dp = 36 ∨
          b = 57 ∧ dk = 64 ∧ dp = 48 ∨ b = 59 ∧ dk = 80 ∧ dp = 60 ∨ b = 61 ∧ dk = 96 ∧ dp = 72 ∨
          b = 63 ∧ dk = 112 ∧ dp = 84) :
    C.Reaches b
      [.int .w64 0#64, .int .w64 C.outPtr, .int .w64 C.srclen64,
       .int .w64 (C.srcPtr + BitVec.ofNat 64 off), .int .w64 C.rbp, .int .w64 C.srcPtr,
       .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPos), .int .w64 0#64]
      (C.mkMem stBs outBs C.outlenInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (buf_steps 1; rw [ptr_add_nat, ptr_add_nat, hPos]
     exact reach_B5 C stBs hStLen _ outPfx outBs hOff hPfx hOutLen hOutTake)

private theorem pmov_zero_of_not_ne {x : BitVec 32} (h : ¬ ((x &&& x != 0#32) = true)) : x = 0#32 := by
  simpa [BitVec.and_self] using h

private theorem pmov_zero_of_eq {x : BitVec 32} (h : (x &&& x == 0#32) = true) : x = 0#32 := by
  simpa [BitVec.and_self] using h

private theorem reach_B25 (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12)
    (off : Nat) (outPfx outBs : List (BitVec 8))
    (hOff : off + 24 ≤ C.srcBytes.length)
    (hPfx : decodeValidQuads (C.srcBytes.take off) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hOutTake : outBs.take outPfx.length = outPfx) :
    C.Reaches 25
      [.int .w64 0#64, .int .w64 C.outPtr, .int .w64 C.srclen64,
       .int .w64 (C.srcPtr + BitVec.ofNat 64 off), .int .w64 C.rbp, .int .w64 C.srcPtr,
       .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPfx.length), .int .w64 0#64]
      (C.mkMem stBs outBs C.outlenInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  buf_enter; step_ssse3_body C
  buf_load 1; · exact src_read_w128_at C.srcPtr C.srcBytes off C.hSrcLen (by omega)
  step_ssse3_body C
  buf_branch
  · exact reach_B5 C stBs hStLen off outPfx outBs (by omega) hPfx hOutLen hOutTake
  · rename_i hOk
    rw [BitVec.xor_self, decValidMask128_elf_order] at hOk
    obtain ⟨hW, hLen1, hPfx1, hOutLen1, hOutTake1⟩ :=
      ssse3_advance_0 (off := off) (by omega) hPfx hOutLen hOutTake (pmov_zero_of_not_ne hOk)
    buf_enter; step_ssse3_body C
    buf_store 2
    · rw [leBytes128_decLutRoll_lo64_zext, decKernel128_elf_order2]
      exact out_write_w128_zero C.outPtr outBs outPfx.length _
        (by have := C.hSrcLen; rw [hOutLen]; simp [decodedBufCap]; omega) hW
    buf_pure
    exact ssse3_bail_stub C stBs hStLen 70 off 16 outPfx.length 12 _ _
      (by omega) hLen1.symm hPfx1 hOutLen1 hOutTake1 (Or.inl ⟨rfl, rfl, rfl⟩)

private theorem reach_B24 (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12)
    (off r : Nat) (outPfx outBs : List (BitVec 8))
    (hOff : off + r % 32 + 8 ≤ C.srcBytes.length)
    (hPfx : decodeValidQuads (C.srcBytes.take off) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hOutTake : outBs.take outPfx.length = outPfx) :
    C.Reaches 24
      [.int .w64 0#64, .int .w64 C.outPtr, .int .w64 C.srclen64,
       .int .w64 (C.srcPtr + BitVec.ofNat 64 off), .int .w64 C.rbp, .int .w64 C.srcPtr,
       .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPfx.length), .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 r)]
      (C.mkMem stBs outBs C.outlenInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  buf_steps; buf_branch
  · exact reach_B5 C stBs hStLen off outPfx outBs (by omega) hPfx hOutLen hOutTake
  · rename_i hBit4
    have hDiv : (r / 16) % 2 ≠ 0 := by
      intro h0
      have h := (bv64_trunc8_and_pow2_eq_zero_iff r (k := 4) (by omega)).mpr h0
      exact hBit4 (by simpa [show (1#8 <<< 4 : BitVec 8) = 16#8 from rfl] using h)
    have hGe16 := ((mod_pow2_split r 16 (by omega)).2 hDiv).1
    exact reach_B25 C stBs hStLen off outPfx outBs (by omega) hPfx hOutLen hOutTake

private theorem reach_B68 (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12)
    (off r : Nat) (outPfx outBs : List (BitVec 8))
    (hOff : off + r % 64 + 8 ≤ C.srcBytes.length) (hGe32 : 32 ≤ r % 64)
    (hPfx : decodeValidQuads (C.srcBytes.take off) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hOutTake : outBs.take outPfx.length = outPfx) :
    C.Reaches 68
      [.int .w64 0#64, .int .w64 C.outPtr, .int .w64 C.srclen64,
       .int .w64 (C.srcPtr + BitVec.ofNat 64 off), .int .w64 C.rbp, .int .w64 C.srcPtr,
       .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPfx.length), .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 r)]
      (C.mkMem stBs outBs C.outlenInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  -- Chunk 0 (B68)
  buf_enter; step_ssse3_body C
  buf_load 1; · exact src_read_w128_at C.srcPtr C.srcBytes off C.hSrcLen (by omega)
  step_ssse3_body C; buf_branch
  · exact reach_B5 C stBs hStLen off outPfx outBs (by omega) hPfx hOutLen hOutTake
  · rename_i hOk0
    rw [BitVec.xor_self, decValidMask128_elf_order] at hOk0
    obtain ⟨hW0, hLen1, hPfx1, hOutLen1, hOutTake1⟩ :=
      ssse3_advance_0 (off := off) (by omega) hPfx hOutLen hOutTake (pmov_zero_of_not_ne hOk0)
    -- Store chunk 0 + validate chunk 1 (B69)
    buf_enter; step_ssse3_body C
    buf_store 2
    · rw [leBytes128_decLutRoll_lo64_zext, decKernel128_elf_order2]
      exact out_write_w128_zero C.outPtr outBs outPfx.length _
        (by have := C.hSrcLen; rw [hOutLen]; simp [decodedBufCap]; omega) hW0
    step_ssse3_body C
    buf_load 1; · exact src_read_w128_off C.srcPtr C.srcBytes off 16 C.hSrcLen (by omega)
    step_ssse3_body C; buf_branch
    · rename_i hOk1
      rw [BitVec.xor_self, decValidMask128_elf_order] at hOk1
      obtain ⟨hW1, hLen2, hPfx2, hOutLen2, hOutTake2⟩ :=
        ssse3_advance_k (off := off) (k := 16) (pos := outPfx.length + 12) (by omega) hLen1.symm hPfx1 hOutLen1 hOutTake1 (pmov_zero_of_eq hOk1)
      -- Store chunk 1 + advance + test bit 4 (B71)
      buf_enter; step_ssse3_body C
      buf_store 2
      · rw [leBytes128_decLutRoll_lo64_zext, decKernel128_elf_order2]
        exact out_write_w128_off C.outPtr _ outPfx.length 12 _
          (by have := C.hSrcLen; rw [hOutLen1]; simp [decodedBufCap]; omega) hW1
      step_ssse3_body C
      have hMod32 : r % 64 - 32 = r % 32 := by omega
      buf_branch
      · rw [ptr_add_nat, ptr_add_nat, ← hLen2]
        exact reach_B5 C stBs hStLen (off + 32) _ _ (by omega) hPfx2 hOutLen2 hOutTake2
      · rename_i hBit4
        have hDiv : (r / 16) % 2 ≠ 0 := by
          intro h0
          have h := (bv64_trunc8_and_pow2_eq_zero_iff r (k := 4) (by omega)).mpr h0
          exact hBit4 (by simpa [show (1#8 <<< 4 : BitVec 8) = 16#8 from rfl] using h)
        have hGe16 := ((mod_pow2_split r 16 (by omega)).2 hDiv).1
        buf_steps 1; rw [ptr_add_nat, ptr_add_nat, ← hLen2]
        exact reach_B25 C stBs hStLen (off + 32) _ _ (by omega) hPfx2 hOutLen2 hOutTake2
    · exact ssse3_bail_stub C stBs hStLen 70 off 16 outPfx.length 12 _ _
        (by omega) hLen1.symm hPfx1 hOutLen1 hOutTake1 (Or.inl ⟨rfl, rfl, rfl⟩)

private theorem reach_B23 (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12)
    (off r : Nat) (outPfx outBs : List (BitVec 8))
    (hOff : off + r % 64 + 8 ≤ C.srcBytes.length)
    (hPfx : decodeValidQuads (C.srcBytes.take off) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hOutTake : outBs.take outPfx.length = outPfx) :
    C.Reaches 23
      [.int .w64 0#64, .int .w64 C.outPtr, .int .w64 C.srclen64,
       .int .w64 (C.srcPtr + BitVec.ofNat 64 off), .int .w64 C.rbp, .int .w64 C.srcPtr,
       .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPfx.length), .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 r)]
      (C.mkMem stBs outBs C.outlenInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  buf_steps; buf_branch
  · rename_i hNe32
    have hDiv : (r / 32) % 2 ≠ 0 := by
      intro h0
      have h := (bv64_trunc8_and_pow2_eq_zero_iff r (k := 5) (by omega)).mpr h0
      rw [show (1#8 <<< 5 : BitVec 8) = 32#8 from rfl] at h
      simp only [h, bne_self_eq_false, Bool.false_eq_true] at hNe32
    have hGe32 := ((mod_pow2_split r 32 (by omega)).2 hDiv).1
    exact reach_B68 C stBs hStLen off r outPfx outBs hOff hGe32 hPfx hOutLen hOutTake
  · rename_i hZ32
    have hDiv : (r / 32) % 2 = 0 :=
      (bv64_trunc8_and_pow2_eq_zero_iff r (k := 5) (by omega)).mp
        (by simpa [show (1#8 <<< 5 : BitVec 8) = 32#8 from rfl] using hZ32)
    have hMod := (mod_pow2_split r 32 (by omega)).1 hDiv
    exact reach_B24 C stBs hStLen off r outPfx outBs (by omega) hPfx hOutLen hOutTake

private theorem reach_B42 (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12)
    (off r : Nat) (outPfx outBs : List (BitVec 8))
    (hOff : off + r % 128 + 8 ≤ C.srcBytes.length) (hGe64 : 64 ≤ r % 128)
    (hPfx : decodeValidQuads (C.srcBytes.take off) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hOutTake : outBs.take outPfx.length = outPfx) :
    C.Reaches 42
      [.int .w64 0#64, .int .w64 C.outPtr, .int .w64 C.srclen64,
       .int .w64 (C.srcPtr + BitVec.ofNat 64 off), .int .w64 C.rbp, .int .w64 C.srcPtr,
       .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPfx.length), .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 r)]
      (C.mkMem stBs outBs C.outlenInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  -- Chunk 0 (B42)
  buf_enter; step_ssse3_body C
  buf_load 1; · exact src_read_w128_at C.srcPtr C.srcBytes off C.hSrcLen (by omega)
  step_ssse3_body C; buf_branch
  · exact reach_B5 C stBs hStLen off outPfx outBs (by omega) hPfx hOutLen hOutTake
  · rename_i hOk0
    rw [BitVec.xor_self, decValidMask128_elf_order] at hOk0
    obtain ⟨hW0, hLen1, hPfx1, hOutLen1, hOutTake1⟩ :=
      ssse3_advance_0 (off := off) (by omega) hPfx hOutLen hOutTake (pmov_zero_of_not_ne hOk0)
    -- Store chunk 0 + validate chunk 1 (B43)
    buf_enter; step_ssse3_body C
    buf_store 2
    · rw [leBytes128_decLutRoll_lo64_zext, decKernel128_elf_order2]
      exact out_write_w128_zero C.outPtr outBs outPfx.length _
        (by have := C.hSrcLen; rw [hOutLen]; simp [decodedBufCap]; omega) hW0
    step_ssse3_body C
    buf_load 1; · exact src_read_w128_off C.srcPtr C.srcBytes off 16 C.hSrcLen (by omega)
    step_ssse3_body C; buf_branch
    · exact ssse3_bail_stub C stBs hStLen 70 off 16 outPfx.length 12 _ _
        (by omega) hLen1.symm hPfx1 hOutLen1 hOutTake1 (Or.inl ⟨rfl, rfl, rfl⟩)
    · rename_i hOk1
      rw [BitVec.xor_self, decValidMask128_elf_order] at hOk1
      obtain ⟨hW1, hLen2, hPfx2, hOutLen2, hOutTake2⟩ :=
        ssse3_advance_k (off := off) (k := 16) (pos := outPfx.length + 12) (by omega) hLen1.symm hPfx1 hOutLen1 hOutTake1 (pmov_zero_of_not_ne hOk1)
      -- Store chunk 1 + validate chunk 2 (B44: condBr ? B65 : B45)
      buf_enter; step_ssse3_body C
      buf_store 2
      · rw [leBytes128_decLutRoll_lo64_zext, decKernel128_elf_order2]
        exact out_write_w128_off C.outPtr _ outPfx.length 12 _
          (by have := C.hSrcLen; rw [hOutLen1]; simp [decodedBufCap]; omega) hW1
      step_ssse3_body C
      buf_load 1; · exact src_read_w128_off C.srcPtr C.srcBytes off 32 C.hSrcLen (by omega)
      step_ssse3_body C; buf_branch
      · rename_i hOk2
        rw [BitVec.xor_self, decValidMask128_elf_order] at hOk2
        obtain ⟨hW2, hLen3, hPfx3, hOutLen3, hOutTake3⟩ :=
          ssse3_advance_k (off := off) (k := 32) (pos := outPfx.length + 24) (by omega) (by omega) hPfx2 hOutLen2 hOutTake2 (pmov_zero_of_eq hOk2)
        -- Store chunk 2 + validate chunk 3 (B65: condBr ? B67 : B66)
        buf_enter; step_ssse3_body C
        buf_store 2
        · rw [leBytes128_decLutRoll_lo64_zext, decKernel128_elf_order2]
          exact out_write_w128_off C.outPtr _ outPfx.length 24 _
            (by have := C.hSrcLen; rw [hOutLen2]; simp [decodedBufCap]; omega) hW2
        step_ssse3_body C
        buf_load 1; · exact src_read_w128_off C.srcPtr C.srcBytes off 48 C.hSrcLen (by omega)
        step_ssse3_body C; buf_branch
        · rename_i hOk3
          rw [BitVec.xor_self, decValidMask128_elf_order] at hOk3
          obtain ⟨hW3, hLen4, hPfx4, hOutLen4, hOutTake4⟩ :=
            ssse3_advance_k (off := off) (k := 48) (pos := outPfx.length + 36) (by omega) (by omega) hPfx3 hOutLen3 hOutTake3 (pmov_zero_of_eq hOk3)
          -- Store chunk 3 + advance + test bit 5 (B67: condBr ? B24 : B68)
          buf_enter; step_ssse3_body C
          buf_store 2
          · rw [leBytes128_decLutRoll_lo64_zext, decKernel128_elf_order2]
            exact out_write_w128_off C.outPtr _ outPfx.length 36 _
              (by have := C.hSrcLen; rw [hOutLen3]; simp [decodedBufCap]; omega) hW3
          step_ssse3_body C
          have hMod64 : r % 128 - 64 = r % 64 := by omega
          buf_branch
          · rename_i hZ32
            have hDiv : (r / 32) % 2 = 0 :=
              (bv64_trunc8_and_pow2_eq_zero_iff r (k := 5) (by omega)).mp
                (by simpa [show (1#8 <<< 5 : BitVec 8) = 32#8 from rfl] using hZ32)
            have hMod32 := (mod_pow2_split r 32 (by omega)).1 hDiv
            rw [ptr_add_nat, ptr_add_nat, ← hLen4]
            exact reach_B24 C stBs hStLen (off + 64) r _ _ (by omega) hPfx4 hOutLen4 hOutTake4
          · rename_i hNe32
            have hDiv : (r / 32) % 2 ≠ 0 := by
              intro h0
              have h := (bv64_trunc8_and_pow2_eq_zero_iff r (k := 5) (by omega)).mpr h0
              exact hNe32 (by simpa [show (1#8 <<< 5 : BitVec 8) = 32#8 from rfl] using h)
            have hGe32 := ((mod_pow2_split r 32 (by omega)).2 hDiv).1
            rw [ptr_add_nat, ptr_add_nat, ← hLen4]
            exact reach_B68 C stBs hStLen (off + 64) r _ _ (by omega) hGe32 hPfx4 hOutLen4 hOutTake4
        · exact ssse3_bail_stub C stBs hStLen 66 off 48 outPfx.length 36 _ _
            (by omega) (by omega) hPfx3 hOutLen3 hOutTake3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
      · exact ssse3_bail_stub C stBs hStLen 45 off 32 outPfx.length 24 _ _
          (by omega) (by omega) hPfx2 hOutLen2 hOutTake2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

private theorem reach_B22 (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12)
    (off r : Nat) (outPfx outBs : List (BitVec 8))
    (hOff : off + r % 128 + 8 ≤ C.srcBytes.length)
    (hPfx : decodeValidQuads (C.srcBytes.take off) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap C.srcBytes.length)
    (hOutTake : outBs.take outPfx.length = outPfx) :
    C.Reaches 22
      [.int .w64 0#64, .int .w64 C.outPtr, .int .w64 C.srclen64,
       .int .w64 (C.srcPtr + BitVec.ofNat 64 off), .int .w64 C.rbp, .int .w64 C.srcPtr,
       .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
       .int .w64 (C.outPtr + BitVec.ofNat 64 outPfx.length), .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 r)]
      (C.mkMem stBs outBs C.outlenInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  buf_steps; buf_branch
  · rename_i hNe64
    have hDiv : (r / 64) % 2 ≠ 0 := by
      intro h0
      have h := (bv64_trunc8_and_pow2_eq_zero_iff r (k := 6) (by omega)).mpr h0
      rw [show (1#8 <<< 6 : BitVec 8) = 64#8 from rfl] at h
      simp only [h, bne_self_eq_false, Bool.false_eq_true] at hNe64
    have hGe64 := ((mod_pow2_split r 64 (by omega)).2 hDiv).1
    exact reach_B42 C stBs hStLen off r outPfx outBs hOff hGe64 hPfx hOutLen hOutTake
  · rename_i hZ64
    have hDiv : (r / 64) % 2 = 0 :=
      (bv64_trunc8_and_pow2_eq_zero_iff r (k := 6) (by omega)).mp
        (by simpa [show (1#8 <<< 6 : BitVec 8) = 64#8 from rfl] using hZ64)
    have hMod := (mod_pow2_split r 64 (by omega)).1 hDiv
    exact reach_B23 C stBs hStLen off r outPfx outBs (by omega) hPfx hOutLen hOutTake

private theorem reach_B13 (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12) (r : Nat) :
    ∀ (n off : Nat) (outPfx outBs : List (BitVec 8)),
      0 < n →
      off + 128 * n + r % 128 + 8 ≤ C.srcBytes.length →
      decodeValidQuads (C.srcBytes.take off) = some outPfx →
      outBs.length = decodedBufCap C.srcBytes.length →
      outBs.take outPfx.length = outPfx →
      C.Reaches 13
        [.int .w64 0#64, .int .w64 C.outPtr, .int .w64 C.srclen64,
         .int .w64 (C.srcPtr + BitVec.ofNat 64 off), .int .w64 C.rbp, .int .w64 C.srcPtr,
         .int .w64 C.statePtr, .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64),
         .int .w64 (C.outPtr + BitVec.ofNat 64 outPfx.length), .int .w64 0#64,
         .int .w64 (BitVec.ofNat 64 r), .int .w64 (BitVec.ofNat 64 n),
         .v128 decMaskHiElf, .v128 decLutHi, .v128 decMask0F, .v128 decLutLo,
         .v128 0#128, .v128 decMask2F, .v128 decLutRoll, .v128 decMul1,
         .v128 decMul2, .v128 decShufMask]
        (C.mkMem stBs outBs C.outlenInit) := by
  intro n
  induction n with
  | zero => intro _ _ _ hn; omega
  | succ k ih =>
    intro off outPfx outBs _ hOff hPfx hOutLen hOutTake
    dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
    -- Stage 0 (B13)
    buf_enter; step_ssse3_body C
    buf_load 1; · exact src_read_w128_at C.srcPtr C.srcBytes off C.hSrcLen (by omega)
    step_ssse3_body C; buf_branch
    · exact reach_B5 C stBs hStLen off outPfx outBs (by omega) hPfx hOutLen hOutTake
    · rename_i hOk0
      rw [decValidMask128_elf_order_r] at hOk0
      obtain ⟨hW0, hLen1, hPfx1, hOutLen1, hOutTake1⟩ :=
        ssse3_advance_0 (off := off) (by omega) hPfx hOutLen hOutTake (pmov_zero_of_not_ne hOk0)
      -- Stage 1 (B14)
      buf_enter; step_ssse3_body C
      buf_store 2
      · rw [decKernel128_elf_order]
        exact out_write_w128_zero C.outPtr outBs outPfx.length _
          (by have := C.hSrcLen; rw [hOutLen]; simp [decodedBufCap]; omega) hW0
      step_ssse3_body C
      buf_load 1; · exact src_read_w128_off C.srcPtr C.srcBytes off 16 C.hSrcLen (by omega)
      step_ssse3_body C; buf_branch
      · exact ssse3_bail_stub C stBs hStLen 70 off 16 outPfx.length 12 _ _
          (by omega) hLen1.symm hPfx1 hOutLen1 hOutTake1 (Or.inl ⟨rfl, rfl, rfl⟩)
      · rename_i hOk1
        rw [decValidMask128_elf_order_r] at hOk1
        obtain ⟨hW1, hLen2, hPfx2, hOutLen2, hOutTake2⟩ :=
          ssse3_advance_k (off := off) (k := 16) (pos := outPfx.length + 12) (by omega) hLen1.symm hPfx1 hOutLen1 hOutTake1 (pmov_zero_of_not_ne hOk1)
        -- Stage 2 (B15)
        buf_enter; step_ssse3_body C
        buf_store 2
        · rw [decKernel128_elf_order]
          exact out_write_w128_off C.outPtr _ outPfx.length 12 _
            (by have := C.hSrcLen; rw [hOutLen1]; simp [decodedBufCap]; omega) hW1
        step_ssse3_body C
        buf_load 1; · exact src_read_w128_off C.srcPtr C.srcBytes off 32 C.hSrcLen (by omega)
        step_ssse3_body C; buf_branch
        · exact ssse3_bail_stub C stBs hStLen 45 off 32 outPfx.length 24 _ _
            (by omega) (by omega) hPfx2 hOutLen2 hOutTake2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        · rename_i hOk2
          rw [decValidMask128_elf_order_r] at hOk2
          obtain ⟨hW2, hLen3, hPfx3, hOutLen3, hOutTake3⟩ :=
            ssse3_advance_k (off := off) (k := 32) (pos := outPfx.length + 24) (by omega) (by omega) hPfx2 hOutLen2 hOutTake2 (pmov_zero_of_not_ne hOk2)
          -- Stage 3 (B16)
          buf_enter; step_ssse3_body C
          buf_store 2
          · rw [decKernel128_elf_order]
            exact out_write_w128_off C.outPtr _ outPfx.length 24 _
              (by have := C.hSrcLen; rw [hOutLen2]; simp [decodedBufCap]; omega) hW2
          step_ssse3_body C
          buf_load 1; · exact src_read_w128_off C.srcPtr C.srcBytes off 48 C.hSrcLen (by omega)
          step_ssse3_body C; buf_branch
          · exact ssse3_bail_stub C stBs hStLen 66 off 48 outPfx.length 36 _ _
              (by omega) (by omega) hPfx3 hOutLen3 hOutTake3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
          · rename_i hOk3
            rw [decValidMask128_elf_order_r] at hOk3
            obtain ⟨hW3, hLen4, hPfx4, hOutLen4, hOutTake4⟩ :=
              ssse3_advance_k (off := off) (k := 48) (pos := outPfx.length + 36) (by omega) (by omega) hPfx3 hOutLen3 hOutTake3 (pmov_zero_of_not_ne hOk3)
            -- Stage 4 (B17)
            buf_enter; step_ssse3_body C
            buf_store 2
            · rw [decKernel128_elf_order]
              exact out_write_w128_off C.outPtr _ outPfx.length 36 _
                (by have := C.hSrcLen; rw [hOutLen3]; simp [decodedBufCap]; omega) hW3
            step_ssse3_body C
            buf_load 1; · exact src_read_w128_off C.srcPtr C.srcBytes off 64 C.hSrcLen (by omega)
            step_ssse3_body C; buf_branch
            · exact ssse3_bail_stub C stBs hStLen 57 off 64 outPfx.length 48 _ _
                (by omega) (by omega) hPfx4 hOutLen4 hOutTake4 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
            · rename_i hOk4
              rw [decValidMask128_elf_order_r] at hOk4
              obtain ⟨hW4, hLen5, hPfx5, hOutLen5, hOutTake5⟩ :=
                ssse3_advance_k (off := off) (k := 64) (pos := outPfx.length + 48) (by omega) (by omega) hPfx4 hOutLen4 hOutTake4 (pmov_zero_of_not_ne hOk4)
              -- Stage 5 (B18)
              buf_enter; step_ssse3_body C
              buf_store 2
              · rw [decKernel128_elf_order]
                exact out_write_w128_off C.outPtr _ outPfx.length 48 _
                  (by have := C.hSrcLen; rw [hOutLen4]; simp [decodedBufCap]; omega) hW4
              step_ssse3_body C
              buf_load 1; · exact src_read_w128_off C.srcPtr C.srcBytes off 80 C.hSrcLen (by omega)
              step_ssse3_body C; buf_branch
              · exact ssse3_bail_stub C stBs hStLen 59 off 80 outPfx.length 60 _ _
                  (by omega) (by omega) hPfx5 hOutLen5 hOutTake5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
              · rename_i hOk5
                rw [decValidMask128_elf_order_r] at hOk5
                obtain ⟨hW5, hLen6, hPfx6, hOutLen6, hOutTake6⟩ :=
                  ssse3_advance_k (off := off) (k := 80) (pos := outPfx.length + 60) (by omega) (by omega) hPfx5 hOutLen5 hOutTake5 (pmov_zero_of_not_ne hOk5)
                -- Stage 6 (B19)
                buf_enter; step_ssse3_body C
                buf_store 2
                · rw [decKernel128_elf_order]
                  exact out_write_w128_off C.outPtr _ outPfx.length 60 _
                    (by have := C.hSrcLen; rw [hOutLen5]; simp [decodedBufCap]; omega) hW5
                step_ssse3_body C
                buf_load 1; · exact src_read_w128_off C.srcPtr C.srcBytes off 96 C.hSrcLen (by omega)
                step_ssse3_body C; buf_branch
                · exact ssse3_bail_stub C stBs hStLen 61 off 96 outPfx.length 72 _ _
                    (by omega) (by omega) hPfx6 hOutLen6 hOutTake6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
                · rename_i hOk6
                  rw [decValidMask128_elf_order_r] at hOk6
                  obtain ⟨hW6, hLen7, hPfx7, hOutLen7, hOutTake7⟩ :=
                    ssse3_advance_k (off := off) (k := 96) (pos := outPfx.length + 72) (by omega) (by omega) hPfx6 hOutLen6 hOutTake6 (pmov_zero_of_not_ne hOk6)
                  -- Stage 7 (B20)
                  buf_enter; step_ssse3_body C
                  buf_store 2
                  · rw [decKernel128_elf_order]
                    exact out_write_w128_off C.outPtr _ outPfx.length 72 _
                      (by have := C.hSrcLen; rw [hOutLen6]; simp [decodedBufCap]; omega) hW6
                  step_ssse3_body C
                  buf_load 1; · exact src_read_w128_off C.srcPtr C.srcBytes off 112 C.hSrcLen (by omega)
                  step_ssse3_body C; buf_branch
                  · exact ssse3_bail_stub C stBs hStLen 63 off 112 outPfx.length 84 _ _
                      (by omega) (by omega) hPfx7 hOutLen7 hOutTake7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))
                  · rename_i hOk7
                    rw [decValidMask128_elf_order_r] at hOk7
                    obtain ⟨hW7, hLen8, hPfx8, hOutLen8, hOutTake8⟩ :=
                      ssse3_advance_k (off := off) (k := 112) (pos := outPfx.length + 84) (by omega) (by omega) hPfx7 hOutLen7 hOutTake7 (pmov_zero_of_not_ne hOk7)
                    -- Loop footer (B21)
                    buf_enter; step_ssse3_body C
                    buf_store 2
                    · rw [decKernel128_elf_order]
                      exact out_write_w128_off C.outPtr _ outPfx.length 84 _
                        (by have := C.hSrcLen; rw [hOutLen7]; simp [decodedBufCap]; omega) hW7
                    buf_pure
                    have hDec : BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k :=
                      rem_sub_one (by omega) (by have := C.hSrcLen; omega)
                    cases k with
                    | zero =>
                      buf_br_f (by intro h; rw [hDec] at h; simp at h)
                      rw [ptr_sub_neg128, ptr_add_nat, ← hLen8]
                      exact reach_B22 C stBs hStLen (off + 128) r _ _ (by omega) hPfx8 hOutLen8 hOutTake8
                    | succ k' =>
                      buf_br_t (by
                        rw [hDec]; simp [ofNat64_ne_zero (r := k' + 1) (by omega) (by have := C.hSrcLen; omega)])
                      rw [hDec, ptr_sub_neg128, ptr_add_nat, ← hLen8]
                      exact ih (off + 128) _ _ (by omega) (by omega) hPfx8 hOutLen8 hOutTake8

private theorem reach_B11 (C : Ssse3Ctx) (stBs : List (BitVec 8)) (hStLen : stBs.length = 12)
    (outInit : List (BitVec 8))
    (hGe24 : 24 ≤ C.srcBytes.length)
    (hOutLen : outInit.length = decodedBufCap C.srcBytes.length) :
    C.Reaches 11
      [.int .w64 0#64, .int .w64 C.outPtr, .int .w64 C.srclen64,
       .int .w64 C.rbp, .int .w64 C.srcPtr, .int .w64 C.statePtr,
       .int .w64 C.outlenPtr, .int .w64 (C.statePtr + 9#64), .int .w64 0#64]
      (C.mkMem stBs outInit C.outlenInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem]
  buf_steps
  let r := C.srcBytes.length - 8
  have hSub8 : C.srclen64 + 0xfffffffffffffff8#64 = BitVec.ofNat 64 r := by
    have h1 : C.srclen64 = BitVec.ofNat 64 r + 8#64 := by
      dsimp only [Ssse3Ctx.srclen64]; rw [← BitVec.ofNat_add]; congr 1; omega
    rw [h1, BitVec.add_assoc, show (8#64 : BitVec 64) + 0xfffffffffffffff8#64 = 0#64 from rfl, BitVec.add_zero]
  have hShr : BitVec.ofNat 64 r >>> 7 = BitVec.ofNat 64 (r / 128) :=
    bv64_ushiftRight_ofNat (by have := C.hSrcLen; omega)
  have hPfx0 : decodeValidQuads (C.srcBytes.take 0) = some [] := rfl
  have hTake0 : outInit.take ([] : List (BitVec 8)).length = [] := rfl
  rw [hSub8, hShr]
  cases hN : r / 128 with
  | zero =>
    buf_br_t (by decide)
    simpa only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem, List.length_nil,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      reach_B22 C stBs hStLen 0 r [] outInit (by omega) hPfx0 hOutLen hTake0
  | succ k =>
    buf_br_f (by
      intro h; simp at h
      exact ofNat64_ne_zero (r := k + 1) (by omega) (by have := C.hSrcLen; omega) h)
    buf_enter; step_ssse3_body C
    rw [leBytes128_decLutRoll_lo64_zext]
    simpa only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem, List.length_nil,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      reach_B13 C stBs hStLen r (k + 1) 0 [] outInit (by omega) (by omega) hPfx0 hOutLen hTake0

/-! ## Section 6: Entry Dispatch (`B0`), Lowering Certificate Wiring, and Public Export -/

private theorem init_state_read_w32_0 (ptr : BitVec 64) (p0 p1 p2 : BitVec 8) :
    BufCell.read (.init ptr .full (base64StateBytes 0#32 0#32 0#8 [p0, p1, p2])) ptr .w32 =
      some (.int .w32 0#32) := by
  simp only [BufCell.read, BitVec.sub_self, BitVec.toNat_ofNat, Nat.zero_mod, state_bytes_len,
    MemW.bytes, show 12 ≤ 2 ^ 64 ∧ 0 + 4 ≤ 12 by omega, and_self, ↓reduceIte, Val.decodeLE,
    List.drop_zero]
  have hDrop : ((base64StateBytes 0#32 0#32 0#8 [p0, p1, p2]).take 4) = AsmCore.leBytes32 0#32 := by
    simp [base64StateBytes, AsmCore.leBytes32]
  rw [hDrop]; rfl

private theorem init_state_read_w32_4 (ptr : BitVec 64) (p0 p1 p2 : BitVec 8) :
    BufCell.read (.init ptr .full (base64StateBytes 0#32 0#32 0#8 [p0, p1, p2])) (ptr + 4#64) .w32 =
      some (.int .w32 0#32) := by
  have hSub : ptr + 4#64 - ptr = 4#64 := by bv_omega
  simp only [BufCell.read, hSub, BitVec.toNat_ofNat, state_bytes_len, MemW.bytes,
    show 12 ≤ 2 ^ 64 ∧ 4 % 2 ^ 64 + 4 ≤ 12 by omega, and_self, ↓reduceIte, Val.decodeLE]
  have hSlice : (((base64StateBytes 0#32 0#32 0#8 [p0, p1, p2]).drop (4 % 2 ^ 64)).take 4) =
      AsmCore.leBytes32 0#32 := by
    simp [base64StateBytes, AsmCore.leBytes32]
  rw [hSlice]; rfl

private theorem init_state_read_w8_8 (ptr : BitVec 64) (p0 p1 p2 : BitVec 8) :
    BufCell.read (.init ptr .full (base64StateBytes 0#32 0#32 0#8 [p0, p1, p2])) (ptr + 8#64) .w8 =
      some (.int .w8 0#8) := by
  have hSub : ptr + 8#64 - ptr = 8#64 := by bv_omega
  simp only [BufCell.read, hSub, BitVec.toNat_ofNat, state_bytes_len, MemW.bytes,
    show 12 ≤ 2 ^ 64 ∧ 8 % 2 ^ 64 + 1 ≤ 12 by omega, and_self, ↓reduceIte, Val.decodeLE]
  have hSlice : (((base64StateBytes 0#32 0#32 0#8 [p0, p1, p2]).drop (8 % 2 ^ 64)).take 1) = [0#8] := by
    simp [base64StateBytes, AsmCore.leBytes32]
  rw [hSlice]; rfl

private theorem init_state_read_w8_11 (ptr : BitVec 64) (p0 p1 p2 : BitVec 8) :
    BufCell.read (.init ptr .full (base64StateBytes 0#32 0#32 0#8 [p0, p1, p2])) (ptr + 11#64) .w8 =
      some (.int .w8 p2) := by
  have hSub : ptr + 11#64 - ptr = 11#64 := by bv_omega
  simp only [BufCell.read, hSub, BitVec.toNat_ofNat, state_bytes_len, MemW.bytes,
    show 12 ≤ 2 ^ 64 ∧ 11 % 2 ^ 64 + 1 ≤ 12 by omega, and_self, ↓reduceIte, Val.decodeLE]
  have hSlice : (((base64StateBytes 0#32 0#32 0#8 [p0, p1, p2]).drop (11 % 2 ^ 64)).take 1) = [p2] := by
    simp [base64StateBytes, AsmCore.leBytes32]
  rw [hSlice]; rfl

private theorem init_state_read_w16_9 (ptr : BitVec 64) (p0 p1 p2 : BitVec 8) :
    BufCell.read (.init ptr .full (base64StateBytes 0#32 0#32 0#8 [p0, p1, p2])) (ptr + 9#64) .w16 =
      some (.int .w16 (AsmCore.word16OfBytesLE [p0, p1] 0)) := by
  have hSub : ptr + 9#64 - ptr = 9#64 := by bv_omega
  simp only [BufCell.read, hSub, BitVec.toNat_ofNat, state_bytes_len, MemW.bytes,
    show 12 ≤ 2 ^ 64 ∧ 9 % 2 ^ 64 + 2 ≤ 12 by omega, and_self, ↓reduceIte, Val.decodeLE]
  have hSlice : (((base64StateBytes 0#32 0#32 0#8 [p0, p1, p2]).drop (9 % 2 ^ 64)).take 2) = [p0, p1] := by
    simp [base64StateBytes, AsmCore.leBytes32]
  rw [hSlice]

private theorem uninit_write_w8_1 (a : BitVec 64) (p2 : BitVec 8) :
    BufCell.write (.uninit a 1) a .w8 (.int .w8 p2) =
      some [.init a .full [p2]] := by
  simp only [BufCell.write, BitVec.sub_self, BitVec.toNat_ofNat, Nat.zero_mod, MemW.bytes,
    show 1 ≤ 2 ^ 64 ∧ 0 + 1 ≤ 1 by omega, and_self, ↓reduceIte,
    Nat.sub_self, List.nil_append, List.append_nil, Val.encodeLE, Val.asInt, ↓reduceDIte]

private theorem uninit_write_w16_2 (a : BitVec 64) (p0 p1 : BitVec 8) :
    BufCell.write (.uninit a 2) a .w16 (.int .w16 (AsmCore.word16OfBytesLE [p0, p1] 0)) =
      some [.init a .full [p0, p1]] := by
  simp only [BufCell.write, BitVec.sub_self, BitVec.toNat_ofNat, Nat.zero_mod, MemW.bytes,
    show 2 ≤ 2 ^ 64 ∧ 0 + 2 ≤ 2 by omega, and_self, ↓reduceIte,
    Nat.sub_self, List.nil_append, List.append_nil, Val.encodeLE, Val.asInt, ↓reduceDIte,
    word16OfBytesLE_two_leBytes16]

private theorem reach_B0 (C : Ssse3Ctx) (outInit : List (BitVec 8)) (v5 : Val)
    (hOutLen : outInit.length = decodedBufCap C.srcBytes.length) :
    C.Reaches 0
      [.int .w64 C.statePtr, .int .w64 C.srcPtr, .int .w64 C.srclen64,
       .int .w64 C.outPtr, .int .w64 C.outlenPtr, v5]
      (C.initMem outInit) := by
  dsimp only [Ssse3Ctx.Reaches, Ssse3Ctx.initMem]
  buf_steps
  buf_load 0; · exact init_state_read_w32_0 C.statePtr C.p0 C.p1 C.p2
  buf_steps
  buf_load 0; · exact init_state_read_w32_4 C.statePtr C.p0 C.p1 C.p2
  buf_steps
  buf_load 0; · exact init_state_read_w8_8 C.statePtr C.p0 C.p1 C.p2
  buf_steps
  buf_load 0; · exact init_state_read_w8_11 C.statePtr C.p0 C.p1 C.p2
  buf_steps
  buf_store 5; · exact uninit_write_w8_1 (C.ab 0 + 126#64) C.p2
  buf_steps
  buf_load 0; · exact init_state_read_w16_9 C.statePtr C.p0 C.p1 C.p2
  buf_steps
  buf_store 4; · exact uninit_write_w16_2 (C.ab 0 + 124#64) C.p0 C.p1
  buf_steps
  dsimp only [evalPromotedOps, evalPromotedTerm, envGet, envGetList, Val.asNat,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    BitVec.toNat_ofNat, Nat.zero_mod, List.map]
  apply BufFuncMReaches.ret
  dsimp only [List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.cons_append, List.nil_append]
  buf_steps
  buf_branch
  · rename_i hGe24
    have hGe24Nat : 24 ≤ C.srcBytes.length := by
      have hSrc := C.hSrcLen
      simp only [Ssse3Ctx.srclen64, BitVec.ule_iff_toNat_le, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show C.srcBytes.length < 2 ^ 64 by omega)] at hGe24
      simpa using hGe24
    exact reach_B11 C (base64StateBytes 0#32 0#32 0#8 [C.p0, C.p1, C.p2])
      (state_bytes_len 0#32 0#32 0#8 C.p0 C.p1 C.p2) outInit hGe24Nat hOutLen
  · have hPfx0 : decodeValidQuads (C.srcBytes.take 0) = some [] := rfl
    have hTake0 : outInit.take ([] : List (BitVec 8)).length = [] := rfl
    simpa only [Ssse3Ctx.Reaches, Ssse3Ctx.mkMem, List.length_nil,
      List.cons_append, List.nil_append,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      reach_B5 C (base64StateBytes 0#32 0#32 0#8 [C.p0, C.p1, C.p2])
        (state_bytes_len 0#32 0#32 0#8 C.p0 C.p1 C.p2) 0 [] outInit
        (Nat.zero_le _) hPfx0 hOutLen hTake0

private theorem ssse3_jumpTable_entry (pl : LinkPlacement) (i : Nat)
    (hi : i < ([95, 156, 140, 148] : List Nat).length) :
    RODataAtomLoaded ssse3_base64_stream_decode_ssse3Atom pl ⊢
      _root_.X86.ptsTo
        (pl.atomAddr ssse3_base64_stream_decode_ssse3AtomId + BitVec.ofNat 64 (8 * i))
        .discarded
        (AsmCore.leBytes64
          (pl.atomAddr base64_stream_decode_ssse3AtomId +
            BitVec.ofNat 64 (([95, 156, 140, 148] : List Nat)[i]'hi))) := by
  have hJt := ssse3_decode_ssse3_jumpTable_ptsTo pl
  have hId : ssse3_base64_stream_decode_ssse3Atom.id = ssse3_base64_stream_decode_ssse3AtomId := rfl
  rw [hId] at hJt
  have hLen8 : ∀ x : BitVec 64, (AsmCore.leBytes64 x).length = 8 := fun _ => rfl
  rw [_root_.X86.ptsTo_append (by simp [hLen8]),
      _root_.X86.ptsTo_append (by simp [hLen8]),
      _root_.X86.ptsTo_append (by simp [hLen8])] at hJt
  simp only [List.length_append, hLen8] at hJt
  match i with
  | 0 =>
    have h0 : pl.atomAddr ssse3_base64_stream_decode_ssse3AtomId + BitVec.ofNat 64 (8 * 0) =
        pl.atomAddr ssse3_base64_stream_decode_ssse3AtomId := by
      rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
    rw [h0]
    exact _root_.X86.Entails.trans hJt
      (_root_.X86.Entails.trans (_root_.X86.sepConj_elim_left _ _)
        (_root_.X86.Entails.trans (_root_.X86.sepConj_elim_left _ _)
          (_root_.X86.sepConj_elim_left _ _)))
  | 1 =>
    exact _root_.X86.Entails.trans hJt
      (_root_.X86.Entails.trans (_root_.X86.sepConj_elim_left _ _)
        (_root_.X86.Entails.trans (_root_.X86.sepConj_elim_left _ _)
          (_root_.X86.sepConj_elim_right _ _)))
  | 2 =>
    exact _root_.X86.Entails.trans hJt
      (_root_.X86.Entails.trans (_root_.X86.sepConj_elim_left _ _)
        (_root_.X86.sepConj_elim_right _ _))
  | 3 =>
    exact _root_.X86.Entails.trans hJt (_root_.X86.sepConj_elim_right _ _)

private def expectedSsse3DataTarget : SymId → Option TargetRef
  | 1  => some (.atom cst16_offe0Atom.id 0)
  | 2  => some (.atom cst16_off0Atom.id 0)
  | 3  => some (.atom cst16_off10Atom.id 0)
  | 4  => some (.atom cst16_off90Atom.id 0)
  | 5  => some (.atom cst16_off40Atom.id 0)
  | 6  => some (.atom cst16_off60Atom.id 0)
  | 7  => some (.atom cst16_offf0Atom.id 0)
  | 8  => some (.atom cst16_off80Atom.id 0)
  | 9  => some (.atom cst16_offd0Atom.id 0)
  | 10 => some (.sym "base64_table_dec_32bit_d1" false)
  | 11 => some (.sym "base64_table_dec_32bit_d0" false)
  | 12 => some (.sym "base64_table_dec_32bit_d2" false)
  | 13 => some (.sym "base64_table_dec_32bit_d3" false)
  | 14 => some (.sym "base64_table_dec_8bit" false)
  | _  => none

private theorem ssse3DataRefs_all_ok :
    base64_stream_decode_ssse3Cert.dataRefs.all
      (fun d => !d.isGot && decide (d.effAddend = 0) &&
        decide (expectedSsse3DataTarget d.symId = some d.target)) = true := by
  decide +kernel

private theorem ssse3Decode_atomEnvOk
    {runCfg : _root_.X86.RunCfg} {pl : LinkPlacement} {ctx : _root_.X86.SepProp}
    {c : _root_.X86.CpuProfile}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hSsse3 : c.ssse3 = true)
    (hCode : ctx ⊢ CodeAtomLoaded base64_stream_decode_ssse3Atom pl)
    (hJumpTable : ctx ⊢ RODataAtomLoaded ssse3_base64_stream_decode_ssse3Atom pl)
    (hSymDec8 : pl.symAddr "base64_table_dec_8bit" = pl.atomAddr base64_table_dec_8bitAtom.id)
    (hSymD0 : pl.symAddr "base64_table_dec_32bit_d0" = pl.atomAddr base64_table_dec_32bit_d0Atom.id)
    (hSymD1 : pl.symAddr "base64_table_dec_32bit_d1" = pl.atomAddr base64_table_dec_32bit_d1Atom.id)
    (hSymD2 : pl.symAddr "base64_table_dec_32bit_d2" = pl.atomAddr base64_table_dec_32bit_d2Atom.id)
    (hSymD3 : pl.symAddr "base64_table_dec_32bit_d3" = pl.atomAddr base64_table_dec_32bit_d3Atom.id) :
    X86AtomEnvExtOk runCfg .erased none (ctx ∗ _root_.X86.cpuOwn c) pl
      (ssse3EnvCtx pl) (fun _ => 0) base64_stream_decode_ssse3Cert where
  codeLoaded := _root_.X86.Entails.trans (_root_.X86.sepConj_elim_left _ _) hCode
  noExtern := hNoExt
  calleeAddrs := by intro _ h; cases h
  calleeSound := by intro _ h; cases h
  calleeGotSlots := by intro _ h; cases h
  calleeStacks := by intro _ h; cases h
  dataRefAddrs := by
    intro d hd
    have hOk := List.all_eq_true.mp ssse3DataRefs_all_ok d hd
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hOk
    obtain ⟨⟨_, hEff⟩, hTgt⟩ := hOk
    rw [hEff]
    have hZero : BitVec.ofInt 64 0 = 0#64 := rfl
    rw [hZero, BitVec.add_zero]
    match hSid : d.symId with
    | 1  => rw [hSid] at hTgt; simp only [expectedSsse3DataTarget, Option.some.injEq] at hTgt; rw [← hTgt]; exact ⟨rfl, by simp [ssse3EnvCtx, ssse3SymAddr, LinkPlacement.targetBase]⟩
    | 2  => rw [hSid] at hTgt; simp only [expectedSsse3DataTarget, Option.some.injEq] at hTgt; rw [← hTgt]; exact ⟨rfl, by simp [ssse3EnvCtx, ssse3SymAddr, LinkPlacement.targetBase]⟩
    | 3  => rw [hSid] at hTgt; simp only [expectedSsse3DataTarget, Option.some.injEq] at hTgt; rw [← hTgt]; exact ⟨rfl, by simp [ssse3EnvCtx, ssse3SymAddr, LinkPlacement.targetBase]⟩
    | 4  => rw [hSid] at hTgt; simp only [expectedSsse3DataTarget, Option.some.injEq] at hTgt; rw [← hTgt]; exact ⟨rfl, by simp [ssse3EnvCtx, ssse3SymAddr, LinkPlacement.targetBase]⟩
    | 5  => rw [hSid] at hTgt; simp only [expectedSsse3DataTarget, Option.some.injEq] at hTgt; rw [← hTgt]; exact ⟨rfl, by simp [ssse3EnvCtx, ssse3SymAddr, LinkPlacement.targetBase]⟩
    | 6  => rw [hSid] at hTgt; simp only [expectedSsse3DataTarget, Option.some.injEq] at hTgt; rw [← hTgt]; exact ⟨rfl, by simp [ssse3EnvCtx, ssse3SymAddr, LinkPlacement.targetBase]⟩
    | 7  => rw [hSid] at hTgt; simp only [expectedSsse3DataTarget, Option.some.injEq] at hTgt; rw [← hTgt]; exact ⟨rfl, by simp [ssse3EnvCtx, ssse3SymAddr, LinkPlacement.targetBase]⟩
    | 8  => rw [hSid] at hTgt; simp only [expectedSsse3DataTarget, Option.some.injEq] at hTgt; rw [← hTgt]; exact ⟨rfl, by simp [ssse3EnvCtx, ssse3SymAddr, LinkPlacement.targetBase]⟩
    | 9  => rw [hSid] at hTgt; simp only [expectedSsse3DataTarget, Option.some.injEq] at hTgt; rw [← hTgt]; exact ⟨rfl, by simp [ssse3EnvCtx, ssse3SymAddr, LinkPlacement.targetBase]⟩
    | 10 => rw [hSid] at hTgt; simp only [expectedSsse3DataTarget, Option.some.injEq] at hTgt; rw [← hTgt]; exact ⟨rfl, by simp [ssse3EnvCtx, ssse3SymAddr, LinkPlacement.targetBase, hSymD1]⟩
    | 11 => rw [hSid] at hTgt; simp only [expectedSsse3DataTarget, Option.some.injEq] at hTgt; rw [← hTgt]; exact ⟨rfl, by simp [ssse3EnvCtx, ssse3SymAddr, LinkPlacement.targetBase, hSymD0]⟩
    | 12 => rw [hSid] at hTgt; simp only [expectedSsse3DataTarget, Option.some.injEq] at hTgt; rw [← hTgt]; exact ⟨rfl, by simp [ssse3EnvCtx, ssse3SymAddr, LinkPlacement.targetBase, hSymD2]⟩
    | 13 => rw [hSid] at hTgt; simp only [expectedSsse3DataTarget, Option.some.injEq] at hTgt; rw [← hTgt]; exact ⟨rfl, by simp [ssse3EnvCtx, ssse3SymAddr, LinkPlacement.targetBase, hSymD3]⟩
    | 14 => rw [hSid] at hTgt; simp only [expectedSsse3DataTarget, Option.some.injEq] at hTgt; rw [← hTgt]; exact ⟨rfl, by simp [ssse3EnvCtx, ssse3SymAddr, LinkPlacement.targetBase, hSymDec8]⟩
    | 0  => rw [hSid] at hTgt; simp [expectedSsse3DataTarget] at hTgt
    | n + 15 => rw [hSid] at hTgt; simp [expectedSsse3DataTarget] at hTgt
  dataRefGotSlots := by
    intro d hd hgot
    have hOk := List.all_eq_true.mp ssse3DataRefs_all_ok d hd
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOk
    rw [hgot] at hOk
    cases hOk.1.1
  callIndSound := by intro h; cases h
  switchTables := by
    intro sw hsw
    simp only [base64_stream_decode_ssse3Cert, List.mem_cons, List.not_mem_nil, or_false] at hsw
    subst hsw
    refine ⟨rfl, fun i hi => ?_⟩
    have hId : base64_stream_decode_ssse3Cert.atom.id = base64_stream_decode_ssse3AtomId := rfl
    rw [hId]
    simpa only [LinkPlacement.targetBase,
      show BitVec.ofInt 64 0 = 0#64 from rfl,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      _root_.X86.Entails.trans (_root_.X86.sepConj_elim_left _ _)
        (_root_.X86.Entails.trans hJumpTable (ssse3_jumpTable_entry pl i hi))
  cpuOk :=
    ProofLib.X86.Lowering.cpuOk_of_profile (c := c) (req := .ssse3) hSsse3
      (_root_.X86.sepConj_elim_right ctx (_root_.X86.cpuOwn c))

private theorem roData_align16 {ctx : _root_.X86.SepProp} {atom : ObjDataAtom} {pl : LinkPlacement}
    (hAlign : atom.align = 16)
    (hLoaded : ctx ⊢ RODataAtomLoaded atom pl) :
    ctx ⊢ ⌜(pl.atomAddr atom.id &&& 0xf#64) = 0#64⌝ := by
  refine _root_.X86.Entails.trans hLoaded
    (_root_.X86.Entails.trans (roDataAtomLoaded_bounds atom pl) ?_)
  refine _root_.X86.pure_elim fun h => ?_
  rw [hAlign] at h
  exact _root_.X86.pure_intro (align16_and_mask_eq_zero h.1)

private theorem pers_dup_extract_pure {ctx P : _root_.X86.SepProp} [_root_.X86.SepPersistent ctx]
    {φ : Prop} (h : ctx ⊢ ⌜φ⌝) :
    (ctx ∗ P) ⊢ (⌜φ⌝ ∗ (ctx ∗ P)) := by
  refine _root_.X86.Entails.trans
    (_root_.X86.sepConj_mono_left P (_root_.X86.Entails.of_eq (_root_.X86.pers_dup ctx))) ?_
  refine _root_.X86.Entails.trans
    (_root_.X86.sepConj_mono_left P (_root_.X86.sepConj_mono_left ctx h)) ?_
  exact by sep_perm

private theorem pers_dup_extract_res {ctx P R : _root_.X86.SepProp} [_root_.X86.SepPersistent ctx]
    (h : ctx ⊢ R) :
    (ctx ∗ P) ⊢ (R ∗ (ctx ∗ P)) := by
  refine _root_.X86.Entails.trans
    (_root_.X86.sepConj_mono_left P (_root_.X86.Entails.of_eq (_root_.X86.pers_dup ctx))) ?_
  refine _root_.X86.Entails.trans
    (_root_.X86.sepConj_mono_left P (_root_.X86.sepConj_mono_left ctx h)) ?_
  exact by sep_perm

private theorem ctx_extract_roCells
    {pl : LinkPlacement} {ctx : _root_.X86.SepProp} [_root_.X86.SepPersistent ctx]
    (hCst16E0 : ctx ⊢ RODataAtomLoaded cst16_offe0Atom pl)
    (hCst160 : ctx ⊢ RODataAtomLoaded cst16_off0Atom pl)
    (hCst1610 : ctx ⊢ RODataAtomLoaded cst16_off10Atom pl)
    (hCst1690 : ctx ⊢ RODataAtomLoaded cst16_off90Atom pl)
    (hCst1640 : ctx ⊢ RODataAtomLoaded cst16_off40Atom pl)
    (hCst1660 : ctx ⊢ RODataAtomLoaded cst16_off60Atom pl)
    (hCst16F0 : ctx ⊢ RODataAtomLoaded cst16_offf0Atom pl)
    (hCst1680 : ctx ⊢ RODataAtomLoaded cst16_off80Atom pl)
    (hCst16D0 : ctx ⊢ RODataAtomLoaded cst16_offd0Atom pl)
    (hDec8 : ctx ⊢ RODataAtomLoaded base64_table_dec_8bitAtom pl)
    (hD0 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d0Atom pl)
    (hD1 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d1Atom pl)
    (hD2 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d2Atom pl)
    (hD3 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d3Atom pl) :
    ctx ⊢ interpBufMem x86V4Arch.logic (ssse3RoCells pl) := by
  have step : ∀ {R rest : _root_.X86.SepProp},
      (ctx ⊢ R) → (ctx ⊢ rest) → (ctx ⊢ (R ∗ rest)) := fun h1 h2 =>
    _root_.X86.Entails.trans (_root_.X86.Entails.of_eq (_root_.X86.pers_dup ctx))
      (_root_.X86.sepConj_mono h1 h2)
  dsimp only [ssse3RoCells]
  simp only [interpBufMem_x86_init, interpBufMem_x86_nil]
  refine step (_root_.X86.Entails.trans hCst16E0 (cst16_offe0_ptsTo pl)) ?_
  refine step (_root_.X86.Entails.trans hCst160 (cst16_off0_ptsTo pl)) ?_
  refine step (_root_.X86.Entails.trans hCst1610 (cst16_off10_ptsTo pl)) ?_
  refine step (_root_.X86.Entails.trans hCst1690 (cst16_off90_ptsTo pl)) ?_
  refine step (_root_.X86.Entails.trans hCst1640 (cst16_off40_ptsTo pl)) ?_
  refine step (_root_.X86.Entails.trans hCst1660 (cst16_off60_ptsTo pl)) ?_
  refine step (_root_.X86.Entails.trans hCst16F0 (cst16_offf0_ptsTo pl)) ?_
  refine step (_root_.X86.Entails.trans hCst1680 (cst16_off80_ptsTo pl)) ?_
  refine step (_root_.X86.Entails.trans hCst16D0 (cst16_offd0_ptsTo pl)) ?_
  refine step (_root_.X86.Entails.trans hD1 (base64_table_dec_32bit_d1_ptsTo pl)) ?_
  refine step (_root_.X86.Entails.trans hD0 (base64_table_dec_32bit_d0_ptsTo pl)) ?_
  refine step (_root_.X86.Entails.trans hD2 (base64_table_dec_32bit_d2_ptsTo pl)) ?_
  refine step (_root_.X86.Entails.trans hD3 (base64_table_dec_32bit_d3_ptsTo pl)) ?_
  exact _root_.X86.Entails.trans (_root_.X86.Entails.trans hDec8 (base64_table_dec_8bit_ptsTo pl)) (by sep_perm)

private theorem interpBufMem_x86_append (m₁ m₂ : BufMem) :
    interpBufMem x86V4Arch.logic (m₁ ++ m₂) =
      (interpBufMem x86V4Arch.logic m₁ ∗ interpBufMem x86V4Arch.logic m₂) := by
  induction m₁ with
  | nil =>
    change interpBufMem x86V4Arch.logic m₂ = (_root_.X86.emp ∗ interpBufMem x86V4Arch.logic m₂)
    rw [_root_.X86.emp_sepConj]
  | cons c rest ih =>
    change (interpBufCell x86V4Arch.logic c ∗ interpBufMem x86V4Arch.logic (rest ++ m₂)) =
      ((interpBufCell x86V4Arch.logic c ∗ interpBufMem x86V4Arch.logic rest) ∗
        interpBufMem x86V4Arch.logic m₂)
    rw [ih, _root_.X86.sepConj_assoc]

private theorem planKeptRes_ssse3_eq (ab : AllocaId → BitVec 64) :
    planKeptRes x86V4Arch.logic ssse3DecFn.allocas ssse3DecPlan ab =
      ((_root_.X86.ptsToUninit (ab 0 + 124#64) 2 ∗
        (_root_.X86.ptsToUninit (ab 0 + 126#64) 1 ∗ _root_.X86.emp)) ∗ _root_.X86.emp) := by
  rfl

private theorem list_len3 {α : Type} : ∀ {l : List α}, l.length = 3 →
    ∃ p0 p1 p2, l = [p0, p1, p2]
  | [p0, p1, p2], _ => ⟨p0, p1, p2, rfl⟩

private theorem list_take5_len6 {α : Type} {xs : List α} {a0 a1 a2 a3 a4 : α}
    (hLen : xs.length = 6) (hTake : xs.take 5 = [a0, a1, a2, a3, a4]) :
    ∃ a5, xs = [a0, a1, a2, a3, a4, a5] := by
  match xs with
  | [x0, x1, x2, x3, x4, x5] =>
    simp only [List.take, List.cons.injEq, and_true] at hTake
    rcases hTake with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨x5, rfl⟩

/-- Machine-checked SSSE3 Base64 stream decoder soundness over arbitrary `pl : LinkPlacement`
    and any CPU profile satisfying `c.ssse3 = true`. -/
public theorem base64_stream_decode_ssse3_fnSpecAt
    {runCfg : _root_.X86.RunCfg} {pl : LinkPlacement} {ctx : _root_.X86.SepProp}
    [_root_.X86.SepPersistent ctx] {c : _root_.X86.CpuProfile}
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes outInit statePad : List (BitVec 8)) (outlenInit : BitVec 64)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hSsse3 : c.ssse3 = true)
    (hCode : ctx ⊢ CodeAtomLoaded base64_stream_decode_ssse3Atom pl)
    (hJumpTable : ctx ⊢ RODataAtomLoaded ssse3_base64_stream_decode_ssse3Atom pl)
    (hCst16E0 : ctx ⊢ RODataAtomLoaded cst16_offe0Atom pl)
    (hCst160 : ctx ⊢ RODataAtomLoaded cst16_off0Atom pl)
    (hCst1610 : ctx ⊢ RODataAtomLoaded cst16_off10Atom pl)
    (hCst1690 : ctx ⊢ RODataAtomLoaded cst16_off90Atom pl)
    (hCst1640 : ctx ⊢ RODataAtomLoaded cst16_off40Atom pl)
    (hCst1660 : ctx ⊢ RODataAtomLoaded cst16_off60Atom pl)
    (hCst16F0 : ctx ⊢ RODataAtomLoaded cst16_offf0Atom pl)
    (hCst1680 : ctx ⊢ RODataAtomLoaded cst16_off80Atom pl)
    (hCst16D0 : ctx ⊢ RODataAtomLoaded cst16_offd0Atom pl)
    (hDec8 : ctx ⊢ RODataAtomLoaded base64_table_dec_8bitAtom pl)
    (hD0 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d0Atom pl)
    (hD1 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d1Atom pl)
    (hD2 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d2Atom pl)
    (hD3 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d3Atom pl)
    (hSymDec8 : pl.symAddr "base64_table_dec_8bit" = pl.atomAddr base64_table_dec_8bitAtom.id)
    (hSymD0 : pl.symAddr "base64_table_dec_32bit_d0" = pl.atomAddr base64_table_dec_32bit_d0Atom.id)
    (hSymD1 : pl.symAddr "base64_table_dec_32bit_d1" = pl.atomAddr base64_table_dec_32bit_d1Atom.id)
    (hSymD2 : pl.symAddr "base64_table_dec_32bit_d2" = pl.atomAddr base64_table_dec_32bit_d2Atom.id)
    (hSymD3 : pl.symAddr "base64_table_dec_32bit_d3" = pl.atomAddr base64_table_dec_32bit_d3Atom.id) :
    FnSpecAt runCfg (pl.atomAddr base64_stream_decode_ssse3Atom.id) ctx
      (streamDecodeFnSpec c statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad outlenInit) := by
  let sBase := streamDecodeFnSpec c statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad outlenInit
  let sLen6 : FnSpec :=
    sBase.withPrePost (fun args => ⌜args.length = 6⌝ ∗ sBase.spec.pre args) sBase.spec.post
  have hEnv : X86AtomEnvExtOk runCfg .erased none (ctx ∗ _root_.X86.cpuOwn c) pl
      (ssse3EnvCtx pl) (fun _ => 0) base64_stream_decode_ssse3Cert :=
    ssse3Decode_atomEnvOk hNoExt hSsse3 hCode hJumpTable hSymDec8 hSymD0 hSymD1 hSymD2 hSymD3
  have hCert := base64_stream_decode_ssse3LowerCert hEnv
  have hRoCells : ctx ⊢ interpBufMem x86V4Arch.logic (ssse3RoCells pl) :=
    ctx_extract_roCells hCst16E0 hCst160 hCst1610 hCst1690 hCst1640 hCst1660 hCst16F0
      hCst1680 hCst16D0 hDec8 hD0 hD1 hD2 hD3
  have hFnSpecWithCpu :
      FnSpecAt runCfg (pl.atomAddr base64_stream_decode_ssse3Atom.id)
        (ctx ∗ _root_.X86.cpuOwn c) sLen6 := by
    refine FnSpec.of_wpFnTerm_ctx (fn := ssse3DecFn) (fnSpec := sLen6) hCert ?_
    intro ab args _hab
    rw [← boundedAllocas_eq_midAllocaRes]
    refine _root_.X86.Entails.trans (by sep_perm :
      ((ctx ∗ _root_.X86.cpuOwn c) ∗ sLen6.spec.pre args ∗
        boundedAllocas x86V4Arch.logic ssse3DecFn.allocas ab) ⊢
      (((ctx ∗ _root_.X86.cpuOwn c) ∗ sLen6.spec.pre args) ∗
        boundedAllocas x86V4Arch.logic ssse3DecFn.allocas ab)) ?_
    refine wpFnTerm_of_wpPromotedBlock
      (A := x86V4Arch) (envCtx := ssse3EnvCtx pl) (cfg := mkCallCfg none) (ab := ab)
      (onExit := fun o _ => runCfg.onExit o)
      ssse3DecFn ssse3DecPlan ssse3DecPlan_valid
      ((ctx ∗ _root_.X86.cpuOwn c) ∗ sLen6.spec.pre args)
      (sLen6.spec.post args) (sLen6.spec.post args) args ?_
    change (((ctx ∗ _root_.X86.cpuOwn c) ∗ sLen6.spec.pre args) ∗
      planKeptRes x86V4Arch.logic ssse3DecFn.allocas ssse3DecPlan ab) ⊢ _
    dsimp only [sLen6, sBase, FnSpec.withPrePost, streamDecodeFnSpec]
    -- Extract alignment pure facts from persistent `ctx`.
    have hA1 := roData_align16 (atom := cst16_offe0Atom) rfl hCst16E0
    have hA2 := roData_align16 (atom := cst16_off0Atom) rfl hCst160
    have hA3 := roData_align16 (atom := cst16_off10Atom) rfl hCst1610
    have hA4 := roData_align16 (atom := cst16_off90Atom) rfl hCst1690
    have hA5 := roData_align16 (atom := cst16_off40Atom) rfl hCst1640
    have hA7 := roData_align16 (atom := cst16_offf0Atom) rfl hCst16F0
    have hA8 := roData_align16 (atom := cst16_off80Atom) rfl hCst1680
    have hA9 := roData_align16 (atom := cst16_offd0Atom) rfl hCst16D0
    refine _root_.X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜args.length = 6⌝ ∗
        ⌜args.take 5 =
           [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
            .int .w64 outPtr, .int .w64 outlenPtr] ∧
         srcBytes.length < 2 ^ 61 ∧
         outInit.length = decodedBufCap srcBytes.length ∧
         statePad.length = 3⌝ ∗
        ctx ∗
        (_root_.X86.cpuOwn c ∗ _root_.X86.cpuOwn c ∗
          _root_.X86.ptsTo statePtr .full (base64StateBytes 0#32 0#32 0#8 statePad) ∗
          _root_.X86.ptsTo srcPtr .discarded srcBytes ∗
          _root_.X86.ptsTo outPtr .full outInit ∗
          _root_.X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenInit) ∗
          planKeptRes x86V4Arch.logic ssse3DecFn.allocas ssse3DecPlan ab))) ?_
    refine _root_.X86.pure_sepConj_elim_left fun hArgsLen => ?_
    refine _root_.X86.pure_sepConj_elim_left fun ⟨hArgsTake, hSrcLen, hOutLen, hPadLen⟩ => ?_
    obtain ⟨v5, rfl⟩ := list_take5_len6 hArgsLen hArgsTake
    obtain ⟨p0, p1, p2, rfl⟩ := list_len3 hPadLen
    -- Extract the 8 16-byte alignment facts from persistent `ctx`.
    refine _root_.X86.Entails.trans (pers_dup_extract_pure hA1) (_root_.X86.pure_sepConj_elim_left fun hAl1 => ?_)
    refine _root_.X86.Entails.trans (pers_dup_extract_pure hA2) (_root_.X86.pure_sepConj_elim_left fun hAl2 => ?_)
    refine _root_.X86.Entails.trans (pers_dup_extract_pure hA3) (_root_.X86.pure_sepConj_elim_left fun hAl3 => ?_)
    refine _root_.X86.Entails.trans (pers_dup_extract_pure hA4) (_root_.X86.pure_sepConj_elim_left fun hAl4 => ?_)
    refine _root_.X86.Entails.trans (pers_dup_extract_pure hA5) (_root_.X86.pure_sepConj_elim_left fun hAl5 => ?_)
    refine _root_.X86.Entails.trans (pers_dup_extract_pure hA7) (_root_.X86.pure_sepConj_elim_left fun hAl7 => ?_)
    refine _root_.X86.Entails.trans (pers_dup_extract_pure hA8) (_root_.X86.pure_sepConj_elim_left fun hAl8 => ?_)
    refine _root_.X86.Entails.trans (pers_dup_extract_pure hA9) (_root_.X86.pure_sepConj_elim_left fun hAl9 => ?_)
    -- Extract the 14 `.rodata` `ptsTo` cells from `ctx`, drop extra `ctx` and extra `cpuOwn c`.
    let C : Ssse3Ctx :=
      { pl, ab, statePtr, srcPtr, outPtr, outlenPtr, srcBytes, outlenInit,
        p0, p1, p2, hSrcLen,
        hAlign1 := hAl1, hAlign2 := hAl2, hAlign3 := hAl3, hAlign4 := hAl4,
        hAlign5 := hAl5, hAlign7 := hAl7, hAlign8 := hAl8, hAlign9 := hAl9 }
    refine _root_.X86.Entails.trans
      (_root_.X86.sepConj_mono_left _ hRoCells) ?_
    rw [planKeptRes_ssse3_eq ab]
    have hPrePack :
        (interpBufMem x86V4Arch.logic (ssse3RoCells pl) ∗
          _root_.X86.cpuOwn c ∗ _root_.X86.cpuOwn c ∗
          _root_.X86.ptsTo statePtr .full (base64StateBytes 0#32 0#32 0#8 [p0, p1, p2]) ∗
          _root_.X86.ptsTo srcPtr .discarded srcBytes ∗
          _root_.X86.ptsTo outPtr .full outInit ∗
          _root_.X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenInit) ∗
          ((_root_.X86.ptsToUninit (ab 0 + 124#64) 2 ∗
            (_root_.X86.ptsToUninit (ab 0 + 126#64) 1 ∗ _root_.X86.emp)) ∗ _root_.X86.emp)) ⊢
        (interpBufMem x86V4Arch.logic (C.initMem outInit) ∗ _root_.X86.cpuOwn c) := by
      dsimp only [Ssse3Ctx.initMem, C]
      rw [interpBufMem_x86_append]
      simp only [interpBufMem_x86_init, interpBufMem_x86_uninit, interpBufMem_x86_nil]
      refine _root_.X86.Entails.trans (by sep_perm :
        _ ⊢ ((_root_.X86.ptsTo statePtr .full (base64StateBytes 0#32 0#32 0#8 [p0, p1, p2]) ∗
              _root_.X86.ptsTo srcPtr .discarded srcBytes ∗
              _root_.X86.ptsTo outPtr .full outInit ∗
              _root_.X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenInit) ∗
              _root_.X86.ptsToUninit (ab 0 + 124#64) 2 ∗
              _root_.X86.ptsToUninit (ab 0 + 126#64) 1 ∗ _root_.X86.emp) ∗
            interpBufMem x86V4Arch.logic (ssse3RoCells pl) ∗ _root_.X86.cpuOwn c) ∗
            _root_.X86.cpuOwn c)
        (_root_.X86.Entails.trans (_root_.X86.sepConj_elim_left _ _) (by sep_perm))
    refine _root_.X86.Entails.trans hPrePack ?_
    have hReach0 := reach_B0 C outInit v5 hOutLen
    haveI : BufRawSound ssse3BufRawSem x86V4Arch (mkCallCfg none) :=
      instBufRawSoundOfArch x86V4Arch (mkCallCfg none)
    refine wpPromotedBlock_of_bufReaches
      (A := x86V4Arch) (envCtx := ssse3EnvCtx pl) (cfg := mkCallCfg none) (ab := ab)
      (onExit := fun o _ => runCfg.onExit o)
      (x86V4ArchWith_syscallFrame (x86EmitLeak .traced) .erased (mkCallCfg none) (fun o _ => runCfg.onExit o))
      ssse3DecFn ssse3DecPlan ssse3DecPlan_valid _ _ C.DecodeStop (_root_.X86.cpuOwn c)
      (raw := ssse3BufRawSem) hReach0 ?_ ?_
    · intro nb nvs nrs m' hStop
      rcases hStop with ⟨_, _, _, _, _, _, _, hOutEq, _⟩
      cases hOutEq
    · intro vals nrs m' hStop
      change (interpBufMem x86V4Arch.logic m' ∗ _root_.X86.cpuOwn c) ⊢
        |==> (planKeptRes x86V4Arch.logic ssse3DecFn.allocas ssse3DecPlan ab ∗ _)
      rcases hStop with ⟨ret64_0, bytesAfter, flagsAfter, carryAfter, outAfter, outlenAfter, nrs',
        hOutEq, hMemEq, hOutAfterLen, hSome, hNone⟩
      injection hOutEq with hValsEq _
      subst hValsEq
      rw [hMemEq]
      dsimp only [Ssse3Ctx.mkMem, C]
      rw [interpBufMem_x86_append]
      simp only [interpBufMem_x86_init, interpBufMem_x86_nil]
      rw [planKeptRes_ssse3_eq ab]
      have hRec1 : _root_.X86.ptsTo (ab 0 + 124#64) .full [p0, p1] ⊢
          |==> _root_.X86.ptsToUninit (ab 0 + 124#64) 2 :=
        _root_.X86.ptsTo_to_uninit (ab 0 + 124#64) [p0, p1]
      have hRec2 : _root_.X86.ptsTo (ab 0 + 126#64) .full [p2] ⊢
          |==> _root_.X86.ptsToUninit (ab 0 + 126#64) 1 :=
        _root_.X86.ptsTo_to_uninit (ab 0 + 126#64) [p2]
      have hPostCore :
          (_root_.X86.cpuOwn c ∗
            _root_.X86.ptsTo srcPtr .discarded srcBytes ∗
            _root_.X86.ptsTo statePtr .full (base64StateBytes bytesAfter flagsAfter carryAfter [p0, p1, p2]) ∗
            _root_.X86.ptsTo outPtr .full outAfter ∗
            _root_.X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenAfter)) ⊢
          (_root_.X86.cpuOwn c ∗
            _root_.X86.ptsTo srcPtr .discarded srcBytes ∗
            match decode srcBytes with
            | some decoded =>
              ∃ₛ ret64 : BitVec 64, ∃ₛ flagsAfter : BitVec 32, ∃ₛ carryAfter : BitVec 8,
              ∃ₛ padAfter : List (BitVec 8), ∃ₛ tail : List (BitVec 8),
                ⌜([Val.int .w64 ret64_0] = [.int .w64 ret64]) ∧ ret64.truncate 32 = 1#32 ∧
                 padAfter.length = 3 ∧ tail.length = outInit.length - decoded.length⌝ ∗
                _root_.X86.ptsTo statePtr .full (base64StateBytes 0#32 flagsAfter carryAfter padAfter) ∗
                _root_.X86.ptsTo outPtr .full (decoded ++ tail) ∗
                _root_.X86.ptsTo outlenPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 decoded.length))
            | none =>
              ∃ₛ ret64 : BitVec 64, ∃ₛ bytesAfter flagsAfter : BitVec 32, ∃ₛ carryAfter : BitVec 8,
              ∃ₛ padAfter outAfter : List (BitVec 8), ∃ₛ outlenAfter : BitVec 64,
                ⌜([Val.int .w64 ret64_0] = [.int .w64 ret64]) ∧
                 (ret64.truncate 32 = 0#32 ∨ bytesAfter ≠ 0#32) ∧
                 padAfter.length = 3 ∧ outAfter.length = outInit.length⌝ ∗
                _root_.X86.ptsTo statePtr .full (base64StateBytes bytesAfter flagsAfter carryAfter padAfter) ∗
                _root_.X86.ptsTo outPtr .full outAfter ∗
                _root_.X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenAfter)) := by
        refine _root_.X86.sepConj_mono_right _ (_root_.X86.sepConj_mono_right _ ?_)
        cases hDec : decode srcBytes with
        | some decoded =>
          obtain ⟨hRet1, hBytes0, hTake, hOl⟩ := hSome decoded hDec
          subst hBytes0; subst hOl
          have hSplit : decoded ++ outAfter.drop decoded.length = outAfter :=
            calc decoded ++ outAfter.drop decoded.length
                = outAfter.take decoded.length ++ outAfter.drop decoded.length := by rw [hTake]
              _ = outAfter := List.take_append_drop _ _
          refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ ret64_0)
          refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ flagsAfter)
          refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ carryAfter)
          refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ [p0, p1, p2])
          refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ (outAfter.drop decoded.length))
          refine _root_.X86.pure_sepConj_intro_left
            ⟨rfl, hRet1, rfl, by rw [List.length_drop, hOutAfterLen, hOutLen]⟩ ?_
          rw [hSplit]
          exact _root_.X86.Entails.rfl
        | none =>
          have hFail := hNone hDec
          refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ ret64_0)
          refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ bytesAfter)
          refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ flagsAfter)
          refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ carryAfter)
          refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ [p0, p1, p2])
          refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ outAfter)
          refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ outlenAfter)
          refine _root_.X86.pure_sepConj_intro_left
            ⟨rfl, hFail, rfl, by rw [hOutAfterLen, hOutLen]⟩ _root_.X86.Entails.rfl
      refine _root_.X86.Entails.trans (by sep_perm :
        _ ⊢ ((_root_.X86.ptsTo (ab 0 + 124#64) .full [p0, p1] ∗
              _root_.X86.ptsTo (ab 0 + 126#64) .full [p2]) ∗
             (_root_.X86.cpuOwn c ∗
              _root_.X86.ptsTo srcPtr .discarded srcBytes ∗
              _root_.X86.ptsTo statePtr .full (base64StateBytes bytesAfter flagsAfter carryAfter [p0, p1, p2]) ∗
              _root_.X86.ptsTo outPtr .full outAfter ∗
              _root_.X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenAfter))) ∗
            interpBufMem x86V4Arch.logic (ssse3RoCells pl)) ?_
      refine _root_.X86.Entails.trans (_root_.X86.sepConj_elim_left _ _) ?_
      refine _root_.X86.Entails.trans
        (_root_.X86.sepConj_mono
          (_root_.X86.Entails.trans (_root_.X86.sepConj_mono hRec1 hRec2) (_root_.X86.bupd_sepConj _ _))
          (_root_.X86.Entails.trans hPostCore (_root_.X86.bupd_intro _))) ?_
      refine _root_.X86.Entails.trans (_root_.X86.bupd_sepConj _ _) (_root_.X86.bupd_mono ?_)
      exact _root_.X86.sepConj_mono_left _ (by sep_perm)
  -- Peel persistent `X86.cpuOwn c` from `sBase`'s precondition and discharge `args.length = 6`.
  intro rb retAddr cap hsp hdf hcap
  have h6 : (readCallConvArgs base64Sysv6CC rb).length = 6 := rfl
  refine _root_.X86.Reaches.mono_pre ?_ (hFnSpecWithCpu rb retAddr cap hsp hdf hcap)
  dsimp only [sLen6, sBase, FnSpec.withPrePost, streamDecodeFnSpec]
  have hDupCpu : _root_.X86.cpuOwn c = (_root_.X86.cpuOwn c ∗ _root_.X86.cpuOwn c) :=
    _root_.X86.pers_dup (_root_.X86.cpuOwn c)
  refine _root_.X86.Entails.trans (by sep_perm :
    _ ⊢ (_root_.X86.cpuOwn c ∗
      (ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
        _root_.X86.regsOwn rb ∗ _root_.X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        _root_.X86.stackBytes (rb.readReg64 .rsp) cap ∗
        ⌜(readCallConvArgs base64Sysv6CC rb).take 5 =
           [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
            .int .w64 outPtr, .int .w64 outlenPtr] ∧
         srcBytes.length < 2 ^ 61 ∧
         outInit.length = decodedBufCap srcBytes.length ∧
         statePad.length = 3⌝ ∗
        _root_.X86.ptsTo statePtr .full (base64StateBytes 0#32 0#32 0#8 statePad) ∗
        _root_.X86.ptsTo srcPtr .discarded srcBytes ∗
        _root_.X86.ptsTo outPtr .full outInit ∗
        _root_.X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenInit)))) ?_
  refine _root_.X86.Entails.trans
    (_root_.X86.sepConj_mono_left _ (_root_.X86.Entails.of_eq hDupCpu)) ?_
  refine _root_.X86.Entails.trans (by sep_perm :
    _ ⊢ ((ctx ∗ _root_.X86.cpuOwn c) ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
      _root_.X86.regsOwn rb ∗ _root_.X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      _root_.X86.stackBytes (rb.readReg64 .rsp) cap ∗
      (⌜(readCallConvArgs base64Sysv6CC rb).take 5 =
         [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
          .int .w64 outPtr, .int .w64 outlenPtr] ∧
       srcBytes.length < 2 ^ 61 ∧
       outInit.length = decodedBufCap srcBytes.length ∧
       statePad.length = 3⌝ ∗
      _root_.X86.cpuOwn c ∗
      _root_.X86.ptsTo statePtr .full (base64StateBytes 0#32 0#32 0#8 statePad) ∗
      _root_.X86.ptsTo srcPtr .discarded srcBytes ∗
      _root_.X86.ptsTo outPtr .full outInit ∗
      _root_.X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenInit)))) ?_
  exact _root_.X86.sepConj_mono_right _ (_root_.X86.sepConj_mono_right _
    (_root_.X86.sepConj_mono_right _ (_root_.X86.sepConj_mono_right _
      (_root_.X86.sepConj_mono_right _ (_root_.X86.sepConj_mono_right _
        (_root_.X86.pure_sepConj_intro_left h6 _root_.X86.Entails.rfl))))))

end CaseStudies.Base64SimdX86.Proofs.Ssse3Decode
