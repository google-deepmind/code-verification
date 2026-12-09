/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsProst2

/-!
# `prost::encoding::varint::decode_varint_slice` Contract (`Protocol.CodecsProst3`)

Proves the fast-cascade stages (`+0x178`, `+0x0f0`, `+0x020`) and the top-level `0-sorry`
`AbiCallOk` contract `decode_varint_slice_atom_ok` (`P044`, `decodeVarintSliceSpec`) for
`decodeVarintSliceAtom` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (decodeVarint)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  decodeVarintSliceAtom decodeVarintSliceSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (
  Saved19 SliceFrame SlicePost slicePost_some
  sret24_split_8_16 sret_ok_pair sp64_split slice_err_at_240
  reaches_pull_pure_4 reaches_to_frame reaches_replace_from_2nd
  bytePayload bytePayload_lt byte_toNat_of_bit7_false byte_toNat_of_bit7_true
  signExtend64_bit63 signExtend32_ze64_bit31 trunc32_ze64
  wmask_ff_eq ubfm_lsl7_eq signExtend64_trunc8 wmask_7f_se32_eq signExtend64_of_bit7_false
  ze64_of_toNat32 bv64_add_shiftLeft
  decAux decAux_true decAux_false decAux_9_err decAux_9_ok
  ptsTo_peel_at ptsTo_split_last_at_m1
)

/-! ## 1. Fast-Cascade Pure Helpers & Stages 7–9 (`+0x178`), 4–6 (`+0x0f0`), 0–3 (`+0x020`) -/

private theorem pow7_eq : (2 : Nat) ^ 7 = 128 := rfl
private theorem pow14_eq : (2 : Nat) ^ 14 = 16384 := by
  rw [show (14 : Nat) = 7 + 7 from rfl, Nat.pow_add, pow7_eq]
private theorem pow21_eq : (2 : Nat) ^ 21 = 2097152 := by
  rw [show (21 : Nat) = 7 + 14 from rfl, Nat.pow_add, pow7_eq, pow14_eq]
private theorem pow7_1 : (2 : Nat) ^ (7 * 1) = 128 := pow7_eq
private theorem pow7_2 : (2 : Nat) ^ (7 * 2) = 16384 := by rw [show 7 * 2 = 14 from rfl, pow14_eq]
private theorem pow7_3 : (2 : Nat) ^ (7 * 3) = 2097152 := by rw [show 7 * 3 = 21 from rfl, pow21_eq]
private theorem pow7_4 : (2 : Nat) ^ (7 * 4) = 2 ^ 28 := by rw [show 7 * 4 = 28 from rfl]
private theorem pow7_5 : (2 : Nat) ^ (7 * 5) = 128 * 2 ^ 28 := by
  rw [show 7 * 5 = 7 + 28 from rfl, Nat.pow_add, pow7_eq]
private theorem pow7_6 : (2 : Nat) ^ (7 * 6) = 16384 * 2 ^ 28 := by
  rw [show 7 * 6 = 14 + 28 from rfl, Nat.pow_add, pow14_eq]
private theorem pow7_7 : (2 : Nat) ^ (7 * 7) = 2 ^ 21 * 2 ^ 28 := by
  rw [show 7 * 7 = 21 + 28 from rfl, Nat.pow_add]

private theorem fast32_s1 (bPrev bCur : BitVec 8) (hp : bPrev.getLsbD 7 = true) :
    (((bCur.zeroExtend 32) <<< 7) + bPrev.zeroExtend 32 - 0x80#32).toNat =
      bytePayload bPrev + bCur.toNat * 128 := by
  have hp_nat := (byte_toNat_of_bit7_true hp).1
  have hbp := bytePayload_lt bPrev; have hbc := bCur.isLt; have hpr := bPrev.isLt
  have hze_c : (bCur.zeroExtend 32).toNat = bCur.toNat := BitVec.toNat_setWidth_of_le (by omega)
  have hze_p : (bPrev.zeroExtend 32).toNat = bPrev.toNat := BitVec.toNat_setWidth_of_le (by omega)
  have hsum : (((bCur.zeroExtend 32) <<< 7) + bPrev.zeroExtend 32).toNat = bCur.toNat * 128 + bPrev.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hze_c, hze_p,
      Nat.mod_eq_of_lt (by omega : bCur.toNat * 2 ^ 7 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : bCur.toNat * 2 ^ 7 + bPrev.toNat < 2 ^ 32)]; rfl
  have hle : 0x80#32 ≤ ((bCur.zeroExtend 32) <<< 7) + bPrev.zeroExtend 32 := by
    rw [BitVec.le_def, hsum]; change 128 ≤ _; omega
  rw [BitVec.toNat_sub_of_le hle, hsum]; change _ - 128 = _; omega

private theorem fast32_s1_ubfm (b0 b1 : BitVec 8) (hb0 : b0.getLsbD 7 = true) :
    (BitVec.truncate 32 (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (b1.signExtend 32) &&& 1095216660735#64)) <<< 7)) else
      BitVec.zeroExtend 64 (BitVec.truncate 32 ((BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (b1.signExtend 32) &&& 1095216660735#64)) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 25 - 1)) <<< 7))) +
      BitVec.zeroExtend 32 (BitVec.truncate 8 (b0.signExtend 64)) - BitVec.truncate 32 128#64).toNat =
      bytePayload b0 + b1.toNat * 128 := by
  rw [ubfm_lsl7_eq, wmask_ff_eq, signExtend64_trunc8, show BitVec.truncate 32 128#64 = 0x80#32 from rfl]
  exact fast32_s1 b0 b1 hb0

private theorem fast32_s1_wmask (b4 b5 : BitVec 8) (hb4 : b4.getLsbD 7 = true) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (b4.signExtend 32) &&& 1095216660735#64) +
      BitVec.truncate 32 (BitVec.zeroExtend 64 (b5.signExtend 32) &&& 1095216660735#64) <<< 7 -
      BitVec.truncate 32 128#64).toNat = bytePayload b4 + b5.toNat * 128 := by
  rw [wmask_ff_eq, wmask_ff_eq, show BitVec.truncate 32 128#64 = 0x80#32 from rfl,
    BitVec.add_comm (b4.zeroExtend 32)]; exact fast32_s1 b4 b5 hb4

private theorem fast32_step {w : BitVec 32} {acc s : Nat} (bCur : BitVec 8)
    (hs : s = 14 ∨ s = 21) (hacc : acc < 2 ^ s) (hw : w.toNat = acc + 2 ^ s) :
    ¬ (w < BitVec.truncate 32 (BitVec.ofNat 64 (2 ^ s))) ∧
      (w +
        BitVec.truncate 32 (BitVec.zeroExtend 64 (bCur.signExtend 32) &&& 1095216660735#64) <<< s -
        BitVec.truncate 32 (BitVec.ofNat 64 (2 ^ s))).toNat = acc + bCur.toNat * 2 ^ s := by
  have hbc := bCur.isLt; have hze : (bCur.zeroExtend 32).toNat = bCur.toNat := BitVec.toNat_setWidth_of_le (by omega)
  rw [wmask_ff_eq]
  have h2s_lt : 2 ^ s < 2 ^ 32 := by rcases hs with rfl | rfl <;> omega
  have hsh_lt : bCur.toNat * 2 ^ s < 2 ^ 32 := by rcases hs with rfl | rfl <;> omega
  have htot_lt : acc + 2 ^ s + bCur.toNat * 2 ^ s < 2 ^ 32 := by rcases hs with rfl | rfl <;> omega
  have htr_const : BitVec.truncate 32 (BitVec.ofNat 64 (2 ^ s)) = BitVec.ofNat 32 (2 ^ s) := by
    rcases hs with rfl | rfl <;> rfl
  rw [htr_const]
  have hsum : (w + ((bCur.zeroExtend 32) <<< s)).toNat = acc + 2 ^ s + bCur.toNat * 2 ^ s := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hw, hze,
      Nat.mod_eq_of_lt hsh_lt, Nat.mod_eq_of_lt htot_lt]
  refine ⟨fun hlt => by
    have h := BitVec.lt_def.mp hlt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2s_lt] at h; omega, ?_⟩
  have hle : BitVec.ofNat 32 (2 ^ s) ≤ w + ((bCur.zeroExtend 32) <<< s) := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2s_lt, hsum]; omega
  rw [BitVec.toNat_sub_of_le hle, hsum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2s_lt]; omega

private theorem fast32_s4 {w : BitVec 32} {acc : Nat}
    (hacc : acc < 2 ^ 28) (hw : w.toNat = acc + 268435456) :
    (w >>> 28) ≠ 0#32 ∧ (w + 0xf0000000#32).toNat = acc := by
  refine ⟨fun hz => ?_, ?_⟩
  · have ht := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hw] at ht
    change (acc + 268435456) / 268435456 = 0 at ht; omega
  · rw [BitVec.toNat_add, hw, show (0xf0000000#32).toNat = 4026531840 from rfl,
      show acc + 268435456 + 4026531840 = acc + 2 ^ 32 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : acc < 2 ^ 32)]

private theorem fast_inv_step {b : BitVec 8} {rem : List (BitVec 8)} {bound : Nat}
    (hb : b.getLsbD 7 = true)
    (hfast : rem.length ≤ bound + 1 → ((b :: rem).getLast (by simp)).getLsbD 7 = false) :
    ∃ bNext remNext, rem = bNext :: remNext ∧
      (remNext.length ≤ bound → ((bNext :: remNext).getLast (by simp)).getLsbD 7 = false) := by
  cases rem with
  | nil => exact absurd (hfast (by simp)) (by simp [hb])
  | cons bNext remNext =>
    exact ⟨bNext, remNext, rfl, fun hle => by
      simpa [List.getLast_cons (by simp : bNext :: remNext ≠ [])] using hfast (by simp; omega)⟩

private theorem mem_recomb_peel {P B : SepProp} {dataPtr : BitVec 64} {dq : Dfrac} {off : Nat}
    {b : BitVec 8} {rest : List (BitVec 8)}
    (hp : ptsTo (dataPtr + BitVec.ofNat 64 off) dq (b :: rest) =
      (ptsTo (dataPtr + BitVec.ofNat 64 off) dq [b] ∗ ptsTo (dataPtr + BitVec.ofNat 64 (off + 1)) dq rest))
    (hmem : (P ∗ ptsTo (dataPtr + BitVec.ofNat 64 off) dq (b :: rest)) ⊢ B) :
    ((P ∗ ptsTo (dataPtr + BitVec.ofNat 64 off) dq [b]) ∗
      ptsTo (dataPtr + BitVec.ofNat 64 (off + 1)) dq rest) ⊢ B := by
  rw [sepConj_assoc, ← hp]; exact hmem

private theorem ubfm_lsr28_false {w : BitVec 32} (hne : w >>> 28 ≠ 0#32)
    (h : ((if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 w >>> 28))
    else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
      BitVec.zeroExtend 64 (w.sshiftRight 28)
    else BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 w >>> 28 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)))).truncate 32 == 0#32) = true) :
    False := by
  have hz := beq_iff_eq.mp h
  change (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 w >>> 28))).truncate 32 = 0#32 at hz
  rw [trunc32_ze64] at hz; apply hne; apply BitVec.eq_of_toNat_eq
  have ht := congrArg BitVec.toNat hz
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans w.isLt (by omega)),
    Nat.mod_eq_of_lt (by have := w.isLt; omega)] at ht
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact ht

private theorem slice_stage7_at_178 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {sretPtr dataPtr : BitVec 64} {dq : Dfrac} {bs rest6 : List (BitVec 8)}
    {b6 : BitVec 8} {acc4 sub6 pa sa : Nat} {w10 : BitVec 32} {preMem : SepProp} {rb rbCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 80 ≤ rb.sp.toNat) (hbs_lt : bs.length < 2 ^ 64)
    (hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa) (hlen6 : bs.length = 7 + rest6.length)
    (hb6 : b6.getLsbD 7 = true)
    (hfast6 : rest6.length ≤ 3 → ((b6 :: rest6).getLast (by simp)).getLsbD 7 = false)
    (hacc4 : acc4 < 2 ^ 28) (hsub6 : sub6 < 2 ^ 21) (hw10 : w10.toNat = sub6 + 2 ^ 21)
    (hdec7 : decodeVarint bs = decAux 7 (acc4 + sub6 * 2 ^ 28) rest6)
    (hcs : Saved19 rb rbCur) (hcode : ctx ⊢ CodeAtomLoaded decodeVarintSliceAtom pl)
    (hven24c : pl.veneerAt decodeVarintSliceAtom.id 0x24c = none)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hr : rbCur.x0 = sretPtr ∧ rbCur.x1 = dataPtr ∧
      rbCur.x8 = BitVec.ofNat 64 acc4 ∧ rbCur.x10 = w10.zeroExtend 64 ∧ rbCur.sp = rb.sp - 80#64)
    (hrecomb : (preMem ∗ ptsTo (dataPtr + BitVec.ofNat 64 7) dq rest6) ⊢ ptsTo dataPtr dq bs) :
    Reaches onExit (pl.atomAddr decodeVarintSliceAtom.id + 0x178#64)
      (ctx ∗ regsOwn rbCur ∗ SliceFrame m.Heap sretPtr pa sa m.mallocStackNeed rb
        (preMem ∗ ptsTo (dataPtr + BitVec.ofNat 64 7) dq rest6))
      (SlicePost m.Heap m.Block sretPtr dataPtr dq bs pa sa m.mallocStackNeed rb) := by
  obtain ⟨hx0, hx1, hx8, hx10, hspCur⟩ := hr
  have _hcs := hcs.toCalleeSaved
  rcases hcs with ⟨e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  cases rbCur
  dsimp only at hx0 hx1 hx8 hx10 hspCur _hcs e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 d8 d9 d10 d11 d12 d13 d14 d15
  rw [hx0, hx1, hx8, hx10, hspCur] at _hcs ⊢
  obtain ⟨b7, rest7, rfl, hfast7⟩ := fast_inv_step hb6 hfast6
  have hbp7 := bytePayload_lt b7
  have hs7 := fast32_step b7 (.inr rfl) hsub6 hw10
  rw [pow21_eq] at hs7
  dsimp only [SliceFrame]; sym_steps; sym_branch hlo7
  · exact absurd (of_decide_eq_true hlo7) hs7.1
  · have hp7 := ptsTo_peel_at dataPtr dq 7 b7 rest7 (by omega) (by simp at hlen6; omega)
    have hrec7 := mem_recomb_peel hp7 hrecomb; conv => arg 3; rw [hp7]
    sym_steps; sym_branch hbr7
    · have hb7 : b7.getLsbD 7 = true := by simpa [signExtend32_ze64_bit31] using hbr7
      obtain ⟨b8, rest8, rfl, hfast8⟩ := fast_inv_step hb7 hfast7
      have hdec8 : decodeVarint bs = decAux 8 (acc4 + (sub6 + bytePayload b7 * 2 ^ 21) * 2 ^ 28) (b8 :: rest8) := by
        rw [hdec7, decAux_true (by omega) (by omega) hb7, pow7_7]; congr 1; ring
      have hw7 := hs7.2.trans (by rw [(byte_toNat_of_bit7_true hb7).1, pow21_eq]; omega :
        sub6 + b7.toNat * 2097152 = (sub6 + bytePayload b7 * 2 ^ 21) + 268435456)
      have hbp8 := bytePayload_lt b8; have hs8 := fast32_s4 (by omega) hw7
      rw [show (0xf0000000#32 : BitVec 32) = BitVec.truncate 32 4026531840#64 from rfl] at hs8
      sym_steps; sym_branch hcbz8
      · exact (ubfm_lsr28_false hs8.1 hcbz8).elim
      · have hp8 := ptsTo_peel_at dataPtr dq 8 b8 rest8 (by omega) (by simp at hlen6; omega)
        have hrec8 := mem_recomb_peel hp8 hrec7; conv => arg 3; rw [hp8]
        sym_steps; sym_branch hbr8
        · have hb8 : b8.getLsbD 7 = true := by simpa [signExtend64_bit63] using hbr8
          obtain ⟨b9, rest9, rfl, _⟩ := fast_inv_step hb8 hfast8
          have hdec9 := hdec8.trans (decAux_true (by omega) (by omega) hb8)
          have hp9 := ptsTo_peel_at dataPtr dq 9 b9 rest9 (by omega) (by simp at hlen6; omega)
          have hrec9 := mem_recomb_peel hp9 hrec8; conv => arg 3; rw [hp9, sp64_split (rb.sp - 80#64)]
          sym_steps; sym_branch hhi9
          · have hge2 : 2 ≤ b9.toNat := by
              have h := of_decide_eq_true hhi9
              rw [BitVec.le_def, BitVec.toNat_setWidth_of_le (by omega)] at h
              change 2 ≤ b9.toNat at h; omega
            apply reaches_to_frame
            refine ⟨_, slice_err_at_240 m hsp hsp_bound hsret24 hbudget (hdec9.trans (decAux_9_err hge2))
              ⟨e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
              hcode hven24c hwire rfl hrec9, by sep_perm⟩
          · have hle1 : b9.toNat ≤ 1 := by
              by_contra hgt
              exact (of_decide_eq_false hhi9) (BitVec.le_def.mpr (by
                rw [BitVec.toNat_setWidth_of_le (by omega)]; change 2 ≤ b9.toNat; omega))
            let acc8 := acc4 + (sub6 + bytePayload b7 * 2 ^ 21) * 2 ^ 28
            have hd9 := decAux_9_ok (acc := acc8 + bytePayload b8 * 2 ^ 56) (b := b9) (rem := rest9) (by omega) hle1
            sym_steps; sym_branch hlo10
            · exfalso; have hlo10' := of_decide_eq_true hlo10
              rw [ze64_of_toNat32 hs8.2, bv64_add_shiftLeft (by omega),
                wmask_7f_se32_eq, bv64_add_shiftLeft (by omega), hd9.2] at hlo10'
              have hlt10 := BitVec.lt_def.mp hlo10'
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : acc8 + bytePayload b8 * 2 ^ 56 + b9.toNat * 2 ^ 63 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : acc8 < 2 ^ 64)] at hlt10; omega
            · rw [slicePost_some m.Heap m.Block sretPtr dataPtr dq bs rest9 _ 10 pa sa m.mallocStackNeed rb
                (by rw [hdec9]; exact hd9.1) (by simp at hlen6; omega),
                sret24_split_8_16 hsret24]
              sym_steps; sym_stack_free
              rw [ze64_of_toNat32 hs8.2, bv64_add_shiftLeft (by omega),
                wmask_7f_se32_eq, bv64_add_shiftLeft (by omega), hd9.2, sret_ok_pair]
              sep_rw [hrec9]; sym_ret
        · have hb8 : b8.getLsbD 7 = false := by simpa [signExtend64_bit63] using hbr8
          rw [slicePost_some m.Heap m.Block sretPtr dataPtr dq bs rest8 _ 9 pa sa m.mallocStackNeed rb
            (hdec8.trans (decAux_false (by omega) (by omega) hb8)) (by simp at hlen6; omega),
            sret24_split_8_16 hsret24]
          sym_steps; sym_stack_free
          rw [ze64_of_toNat32 hs8.2, bv64_add_shiftLeft (by omega),
            signExtend64_of_bit7_false hb8, bv64_add_shiftLeft (by omega), sret_ok_pair]
          sep_rw [hrec8]; sym_ret
    · have hb7 : b7.getLsbD 7 = false := by simpa [signExtend32_ze64_bit31] using hbr7
      have hw7 := hs7.2.trans (by rw [(byte_toNat_of_bit7_false hb7).1, pow21_eq] :
        sub6 + b7.toNat * 2097152 = sub6 + bytePayload b7 * 2 ^ 21)
      rw [slicePost_some m.Heap m.Block sretPtr dataPtr dq bs rest7 _ 8 pa sa m.mallocStackNeed rb
        (hdec7.trans (decAux_false (by omega) (by omega) hb7)) (by simp at hlen6; omega),
        sret24_split_8_16 hsret24]
      sym_steps; sym_stack_free
      rw [ze64_of_toNat32 hw7, bv64_add_shiftLeft (by omega),
        show acc4 + (sub6 + bytePayload b7 * 2 ^ 21) * 2 ^ 28 =
          acc4 + sub6 * 2 ^ 28 + bytePayload b7 * 2 ^ (7 * 7) by rw [pow7_7]; ring,
        sret_ok_pair]
      sep_rw [hrec7]; sym_ret

private theorem slice_stage4_at_0f0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {sretPtr dataPtr : BitVec 64} {dq : Dfrac} {bs rest4 : List (BitVec 8)}
    {b4 : BitVec 8} {acc4 pa sa : Nat} {preMem : SepProp} {rb rbCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 80 ≤ rb.sp.toNat) (hbs_lt : bs.length < 2 ^ 64)
    (hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa) (hlen4 : bs.length = 5 + rest4.length)
    (hfast4 : rest4.length ≤ 5 → ((b4 :: rest4).getLast (by simp)).getLsbD 7 = false)
    (hacc4 : acc4 < 2 ^ 28) (hdec4 : decodeVarint bs = decAux 4 acc4 (b4 :: rest4))
    (hcs : Saved19 rb rbCur) (hcode : ctx ⊢ CodeAtomLoaded decodeVarintSliceAtom pl)
    (hven24c : pl.veneerAt decodeVarintSliceAtom.id 0x24c = none)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hr : rbCur.x0 = sretPtr ∧ rbCur.x1 = dataPtr ∧ rbCur.x8 = BitVec.ofNat 64 acc4 ∧
      rbCur.x9 = (b4.signExtend 32).zeroExtend 64 ∧
      rbCur.x10 = (BitVec.truncate 32 (BitVec.zeroExtend 64 (b4.signExtend 32) &&& 1095216660735#64)).zeroExtend 64 ∧
      rbCur.sp = rb.sp - 80#64)
    (hrecomb : (preMem ∗ ptsTo (dataPtr + BitVec.ofNat 64 5) dq rest4) ⊢ ptsTo dataPtr dq bs) :
    Reaches onExit (pl.atomAddr decodeVarintSliceAtom.id + 0x0f0#64)
      (ctx ∗ regsOwn rbCur ∗ SliceFrame m.Heap sretPtr pa sa m.mallocStackNeed rb
        (preMem ∗ ptsTo (dataPtr + BitVec.ofNat 64 5) dq rest4))
      (SlicePost m.Heap m.Block sretPtr dataPtr dq bs pa sa m.mallocStackNeed rb) := by
  obtain ⟨hx0, hx1, hx8, hx9, hx10, hspCur⟩ := hr
  have _hcs := hcs.toCalleeSaved
  rcases hcs with ⟨e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  cases rbCur
  dsimp only at hx0 hx1 hx8 hx9 hx10 hspCur _hcs e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 d8 d9 d10 d11 d12 d13 d14 d15
  rw [hx0, hx1, hx8, hx9, hx10, hspCur] at _hcs ⊢
  have hbp4 := bytePayload_lt b4; dsimp only [SliceFrame]; sym_branch hbr4
  · have hb4 : b4.getLsbD 7 = true := by simpa [signExtend32_ze64_bit31] using hbr4
    obtain ⟨b5, rest5, rfl, hfast5⟩ := fast_inv_step hb4 hfast4
    have hbp5 := bytePayload_lt b5; have hdec5 := hdec4.trans (decAux_true (by omega) hacc4 hb4)
    have hp5 := ptsTo_peel_at dataPtr dq 5 b5 rest5 (by omega) (by simp at hlen4; omega)
    have hrec5 := mem_recomb_peel hp5 hrecomb; conv => arg 3; rw [hp5]
    sym_steps; sym_branch hbr5
    · have hb5 : b5.getLsbD 7 = true := by simpa [signExtend32_ze64_bit31] using hbr5
      obtain ⟨b6, rest6, rfl, hfast6⟩ := fast_inv_step hb5 hfast5
      have hbp6 := bytePayload_lt b6; have hdec6 := hdec5.trans (decAux_true (by omega) (by omega) hb5)
      have hw5 := (fast32_s1_wmask b4 b5 hb4).trans
        (by rw [(byte_toNat_of_bit7_true hb5).1]; ring :
          bytePayload b4 + b5.toNat * 128 = (bytePayload b4 + bytePayload b5 * 128) + 2 ^ 14)
      have hs6 := fast32_step b6 (.inl rfl) (by omega) hw5
      rw [pow14_eq] at hs6
      sym_steps; sym_branch hlo6
      · exact absurd (of_decide_eq_true hlo6) hs6.1
      · have hp6 := ptsTo_peel_at dataPtr dq 6 b6 rest6 (by omega) (by simp at hlen4; omega)
        have hrec6 := mem_recomb_peel hp6 hrec5; conv => arg 3; rw [hp6]
        sym_steps; sym_branch hbr6
        · have hb6 : b6.getLsbD 7 = true := by simpa [signExtend32_ze64_bit31] using hbr6
          have hw6 := hs6.2.trans (by rw [(byte_toNat_of_bit7_true hb6).1, pow21_eq]; omega :
            (bytePayload b4 + bytePayload b5 * 128) + b6.toNat * 16384 =
              (bytePayload b4 + bytePayload b5 * 128 + bytePayload b6 * 16384) + 2 ^ 21)
          apply reaches_to_frame
          refine ⟨_, slice_stage7_at_178 m (sub6 := bytePayload b4 + bytePayload b5 * 128 + bytePayload b6 * 16384)
            hsp hsp_bound hbs_lt hsret24 hbudget (by simp at hlen4; omega) hb6 hfast6 hacc4 (by omega) hw6
            (by rw [hdec6, decAux_true (by omega) (by omega) hb6, pow7_4, pow7_5, pow7_6]; congr 1; ring)
            ⟨e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
            hcode hven24c hwire ⟨rfl, rfl, rfl, rfl, rfl⟩ hrec6, by dsimp only [SliceFrame]; sep_perm⟩
        · have hb6 : b6.getLsbD 7 = false := by simpa [signExtend32_ze64_bit31] using hbr6
          have hw6 := hs6.2.trans (by rw [(byte_toNat_of_bit7_false hb6).1] :
            (bytePayload b4 + bytePayload b5 * 128) + b6.toNat * 16384 =
              bytePayload b4 + bytePayload b5 * 128 + bytePayload b6 * 16384)
          rw [slicePost_some m.Heap m.Block sretPtr dataPtr dq bs rest6 _ 7 pa sa m.mallocStackNeed rb
            (hdec6.trans (decAux_false (by omega) (by omega) hb6)) (by simp at hlen4; omega),
            sret24_split_8_16 hsret24]
          sym_steps; sym_stack_free
          rw [ze64_of_toNat32 hw6, bv64_add_shiftLeft (by omega),
            show acc4 + (bytePayload b4 + bytePayload b5 * 128 + bytePayload b6 * 16384) * 2 ^ 28 =
              acc4 + bytePayload b4 * 2 ^ (7 * 4) + bytePayload b5 * 2 ^ (7 * 5) +
                bytePayload b6 * 2 ^ (7 * 6) by rw [pow7_4, pow7_5, pow7_6]; ring,
            sret_ok_pair]
          sep_rw [hrec6]; sym_ret
    · have hb5 : b5.getLsbD 7 = false := by simpa [signExtend32_ze64_bit31] using hbr5
      have hw5 := (fast32_s1_wmask b4 b5 hb4).trans
        (by rw [(byte_toNat_of_bit7_false hb5).1] :
          bytePayload b4 + b5.toNat * 128 = bytePayload b4 + bytePayload b5 * 128)
      rw [slicePost_some m.Heap m.Block sretPtr dataPtr dq bs rest5 _ 6 pa sa m.mallocStackNeed rb
        (hdec5.trans (decAux_false (by omega) (by omega) hb5)) (by simp at hlen4; omega),
        sret24_split_8_16 hsret24]
      sym_steps; sym_stack_free
      rw [ze64_of_toNat32 hw5, bv64_add_shiftLeft (by omega),
        show acc4 + (bytePayload b4 + bytePayload b5 * 128) * 2 ^ 28 =
          acc4 + bytePayload b4 * 2 ^ (7 * 4) + bytePayload b5 * 2 ^ (7 * 5) by rw [pow7_4, pow7_5]; ring,
        sret_ok_pair]
      sep_rw [hrec5]; sym_ret
  · have hb4 : b4.getLsbD 7 = false := by simpa [signExtend32_ze64_bit31] using hbr4
    have hw4 : (BitVec.truncate 32 (BitVec.zeroExtend 64 (b4.signExtend 32) &&& 1095216660735#64)).toNat =
        bytePayload b4 := by rw [wmask_ff_eq]; exact (byte_toNat_of_bit7_false hb4).1
    rw [slicePost_some m.Heap m.Block sretPtr dataPtr dq bs rest4 _ 5 pa sa m.mallocStackNeed rb
      (hdec4.trans (decAux_false (by omega) hacc4 hb4)) (by omega),
      sret24_split_8_16 hsret24]
    sym_steps; sym_stack_free
    rw [ze64_of_toNat32 hw4, bv64_add_shiftLeft (by omega), ← pow7_4, sret_ok_pair]
    sep_rw [hrecomb]; sym_ret

private theorem slice_stage0_at_020 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {sretPtr dataPtr : BitVec 64} {dq : Dfrac} {b0 : BitVec 8} {rest0 : List (BitVec 8)}
    {pa sa : Nat} {rb rbCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 80 ≤ rb.sp.toNat) (hbs_lt : (b0 :: rest0).length < 2 ^ 64)
    (hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (hfast0 : rest0.length ≤ 9 → ((b0 :: rest0).getLast (by simp)).getLsbD 7 = false)
    (hcs : Saved19 rb rbCur) (hcode : ctx ⊢ CodeAtomLoaded decodeVarintSliceAtom pl)
    (hven24c : pl.veneerAt decodeVarintSliceAtom.id 0x24c = none)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hr : rbCur.x0 = sretPtr ∧ rbCur.x1 = dataPtr ∧ rbCur.sp = rb.sp - 80#64) :
    Reaches onExit (pl.atomAddr decodeVarintSliceAtom.id + 0x020#64)
      (ctx ∗ regsOwn rbCur ∗ SliceFrame m.Heap sretPtr pa sa m.mallocStackNeed rb
        (ptsTo dataPtr dq (b0 :: rest0)))
      (SlicePost m.Heap m.Block sretPtr dataPtr dq (b0 :: rest0) pa sa m.mallocStackNeed rb) := by
  obtain ⟨hx0, hx1, hspCur⟩ := hr
  have _hcs := hcs.toCalleeSaved
  rcases hcs with ⟨e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  cases rbCur
  dsimp only at hx0 hx1 hspCur _hcs e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 d8 d9 d10 d11 d12 d13 d14 d15
  rw [hx0, hx1, hspCur] at _hcs ⊢
  have hbp0 := bytePayload_lt b0
  have hp0_raw := ptsTo_peel_at dataPtr dq 0 b0 rest0 (by omega) (by simp at hbs_lt ⊢; omega)
  have hp0 : (ptsTo dataPtr dq [b0] ∗ ptsTo (dataPtr + BitVec.ofNat 64 1) dq rest0) =
      ptsTo dataPtr dq (b0 :: rest0) := by simpa [BitVec.add_zero] using hp0_raw.symm
  dsimp only [SliceFrame]; conv => arg 3; rw [← hp0]
  sym_steps; sym_branch hb0_br
  · have hb0 : b0.getLsbD 7 = true := by simpa [signExtend64_bit63] using hb0_br
    have hdec1 : decodeVarint (b0 :: rest0) = decAux 1 (bytePayload b0) rest0 := by
      have h0 : decodeVarint (b0 :: rest0) = decAux 0 0 (b0 :: rest0) := rfl
      rw [h0, decAux_true (by omega) (by omega) hb0]; simp
    obtain ⟨b1, rest1, rfl, hfast1⟩ := fast_inv_step hb0 hfast0
    have hbp1 := bytePayload_lt b1
    have hp1 := ptsTo_peel_at dataPtr dq 1 b1 rest1 (by omega) (by simp at hbs_lt ⊢; omega)
    have hrec1 := mem_recomb_peel hp1 (Entails.of_eq hp0); conv => arg 3; rw [hp1]
    sym_steps; sym_branch hbr1
    · have hb1 : b1.getLsbD 7 = true := by simpa [signExtend32_ze64_bit31] using hbr1
      obtain ⟨b2, rest2, rfl, hfast2⟩ := fast_inv_step hb1 hfast1
      have hbp2 := bytePayload_lt b2; have hdec2 := hdec1.trans (decAux_true (by omega) (by omega) hb1)
      have hw1 := (fast32_s1_ubfm b0 b1 hb0).trans
        (by rw [(byte_toNat_of_bit7_true hb1).1]; ring :
          bytePayload b0 + b1.toNat * 128 = (bytePayload b0 + bytePayload b1 * 128) + 2 ^ 14)
      have hs2 := fast32_step b2 (.inl rfl) (by omega) hw1
      rw [pow14_eq] at hs2
      sym_steps; sym_branch hlo2
      · exact absurd (of_decide_eq_true hlo2) hs2.1
      · have hp2 := ptsTo_peel_at dataPtr dq 2 b2 rest2 (by omega) (by simp at hbs_lt ⊢; omega)
        have hrec2 := mem_recomb_peel hp2 hrec1; conv => arg 3; rw [hp2]
        sym_steps; sym_branch hbr2
        · have hb2 : b2.getLsbD 7 = true := by simpa [signExtend32_ze64_bit31] using hbr2
          obtain ⟨b3, rest3, rfl, hfast3⟩ := fast_inv_step hb2 hfast2
          have hbp3 := bytePayload_lt b3; have hdec3 := hdec2.trans (decAux_true (by omega) (by omega) hb2)
          have hw2 := hs2.2.trans (by rw [(byte_toNat_of_bit7_true hb2).1, pow21_eq]; omega :
            (bytePayload b0 + bytePayload b1 * 128) + b2.toNat * 16384 =
              (bytePayload b0 + bytePayload b1 * 128 + bytePayload b2 * 16384) + 2 ^ 21)
          have hs3 := fast32_step b3 (.inr rfl) (by omega) hw2
          rw [pow21_eq] at hs3
          sym_steps; sym_branch hlo3
          · exact absurd (of_decide_eq_true hlo3) hs3.1
          · have hp3 := ptsTo_peel_at dataPtr dq 3 b3 rest3 (by omega) (by simp at hbs_lt ⊢; omega)
            have hrec3 := mem_recomb_peel hp3 hrec2; conv => arg 3; rw [hp3]
            sym_steps; sym_branch hbr3
            · have hb3 : b3.getLsbD 7 = true := by simpa [signExtend32_ze64_bit31] using hbr3
              obtain ⟨b4, rest4, rfl, hfast4⟩ := fast_inv_step hb3 hfast3
              have hbp4 := bytePayload_lt b4
              let acc4_val := bytePayload b0 + bytePayload b1 * 128 + bytePayload b2 * 16384 + bytePayload b3 * 2097152
              have hdec4 : decodeVarint (b0 :: b1 :: b2 :: b3 :: b4 :: rest4) = decAux 4 acc4_val (b4 :: rest4) := by
                rw [hdec3, decAux_true (by omega) (by omega) hb3, pow7_1, pow7_2, pow7_3]
              have hw3 := hs3.2.trans (by rw [(byte_toNat_of_bit7_true hb3).1]; dsimp only [acc4_val]; omega :
                (bytePayload b0 + bytePayload b1 * 128 + bytePayload b2 * 16384) + b3.toNat * 2097152 =
                  acc4_val + 268435456)
              have hs4 := fast32_s4 (by dsimp only [acc4_val]; omega) hw3
              rw [show (0xf0000000#32 : BitVec 32) = BitVec.truncate 32 4026531840#64 from rfl] at hs4
              sym_steps; sym_branch hcbz4
              · exact (ubfm_lsr28_false hs4.1 hcbz4).elim
              · have hp4 := ptsTo_peel_at dataPtr dq 4 b4 rest4 (by omega) (by simp at hbs_lt ⊢; omega)
                have hrec4 := mem_recomb_peel hp4 hrec3; conv => arg 3; rw [hp4]
                have hif : ∀ (T : Type) (a b : T),
                    (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then a else b) = a :=
                  fun _ _ _ => rfl
                have hs4_eq := hs4.2; rw [hif, trunc32_ze64] at hs4_eq
                sym_steps to 0x0f0; apply reaches_to_frame
                refine ⟨_, slice_stage4_at_0f0 m (acc4 := acc4_val) hsp hsp_bound hbs_lt hsret24 hbudget
                  (by simp; omega) hfast4 (by dsimp only [acc4_val]; omega) hdec4
                  ⟨e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
                  hcode hven24c hwire
                  ⟨rfl, rfl, by dsimp only; exact ze64_of_toNat32 hs4_eq, rfl, rfl, rfl⟩ hrec4,
                  by dsimp only [SliceFrame]; sep_perm⟩
            · have hb3 : b3.getLsbD 7 = false := by simpa [signExtend32_ze64_bit31] using hbr3
              have hw3 := hs3.2.trans (by rw [(byte_toNat_of_bit7_false hb3).1] :
                (bytePayload b0 + bytePayload b1 * 128 + bytePayload b2 * 16384) + b3.toNat * 2097152 =
                  bytePayload b0 + bytePayload b1 * 128 + bytePayload b2 * 16384 + bytePayload b3 * 2097152)
              rw [slicePost_some m.Heap m.Block sretPtr dataPtr dq (b0 :: b1 :: b2 :: b3 :: rest3) rest3 _ 4
                pa sa m.mallocStackNeed rb
                (by rw [hdec3, decAux_false (by omega) (by omega) hb3, pow7_1, pow7_2, pow7_3]) (by simp; omega),
                sret24_split_8_16 hsret24]
              sym_steps
              refine reaches_replace_from_2nd hrec3 (by sep_frame; exact Entails.rfl) ?_
              sym_stack_free
              rw [ze64_of_toNat32 hw3, sret_ok_pair]; sym_ret
        · have hb2 : b2.getLsbD 7 = false := by simpa [signExtend32_ze64_bit31] using hbr2
          have hw2 := hs2.2.trans (by rw [(byte_toNat_of_bit7_false hb2).1] :
            (bytePayload b0 + bytePayload b1 * 128) + b2.toNat * 16384 =
              bytePayload b0 + bytePayload b1 * 128 + bytePayload b2 * 16384)
          rw [slicePost_some m.Heap m.Block sretPtr dataPtr dq (b0 :: b1 :: b2 :: rest2) rest2 _ 3
            pa sa m.mallocStackNeed rb
            (by rw [hdec2, decAux_false (by omega) (by omega) hb2, pow7_1, pow7_2]) (by simp; omega),
            sret24_split_8_16 hsret24]
          sym_steps
          refine reaches_replace_from_2nd hrec2 (by sep_frame; exact Entails.rfl) ?_
          sym_stack_free
          rw [ze64_of_toNat32 hw2, sret_ok_pair]; sym_ret
    · have hb1 : b1.getLsbD 7 = false := by simpa [signExtend32_ze64_bit31] using hbr1
      have hw1 := (fast32_s1_ubfm b0 b1 hb0).trans
        (by rw [(byte_toNat_of_bit7_false hb1).1] :
          bytePayload b0 + b1.toNat * 128 = bytePayload b0 + bytePayload b1 * 128)
      rw [slicePost_some m.Heap m.Block sretPtr dataPtr dq (b0 :: b1 :: rest1) rest1 _ 2
        pa sa m.mallocStackNeed rb
        (by rw [hdec1, decAux_false (by omega) (by omega) hb1, pow7_1]) (by simp; omega),
        sret24_split_8_16 hsret24]
      sym_steps
      refine reaches_replace_from_2nd hrec1 (by sep_frame; exact Entails.rfl) ?_
      sym_stack_free
      rw [ze64_of_toNat32 hw1, sret_ok_pair]; sym_ret
  · have hb0 : b0.getLsbD 7 = false := by simpa [signExtend64_bit63] using hb0_br
    have hdec_ok : decodeVarint (b0 :: rest0) = some (BitVec.ofNat 64 (bytePayload b0), rest0) := by
      have h0 : decodeVarint (b0 :: rest0) = decAux 0 0 (b0 :: rest0) := rfl
      rw [h0, decAux_false (by omega) (by omega) hb0]; simp
    rw [slicePost_some m.Heap m.Block sretPtr dataPtr dq (b0 :: rest0) rest0 _ 1
      pa sa m.mallocStackNeed rb hdec_ok (by simp),
      sret24_split_8_16 hsret24]
    sym_steps; sym_stack_free
    rw [signExtend64_of_bit7_false hb0, sret_ok_pair]
    sep_rw [Entails.of_eq hp0]; sym_ret

/-- `0-sorry` `AbiCallOk` contract for `prost::encoding::varint::decode_varint_slice`
(`decodeVarintSliceAtom`, `P044`). -/
theorem decode_varint_slice_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr decodeVarintSliceAtom.id) ctx
      (decodeVarintSliceSpec m.Heap m.Block sretPtr dataPtr dq bs
        physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded decodeVarintSliceAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  have hven24c := hpl.no_veneers decodeVarintSliceAtom.id 0x24c
  apply AbiCallOk.of_exact_stack; intro rb hsp
  conv => arg 3; dsimp only [decodeVarintSliceSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, ⟨hne, hcond⟩, hbs_lt, hsret24, _hdata_bd, hp_le, hs_le⟩ => ?_
  subst hx0 hx1
  cases bs with
  | nil => exact absurd rfl hne
  | cons b0 rest0 =>
    have hset : rb = { rb with x2 := BitVec.ofNat 64 (b0 :: rest0).length } := by
      cases rb; dsimp at hx2; subst hx2; rfl
    conv => arg 3; arg 2; arg 1; rw [hset]
    sym_stack_alloc 80
    have hsp_bound : 80 ≤ rb.sp.toNat := ‹_›
    sym_steps; sym_branch hhs11
    · have hlen_ge11 : 11 ≤ (b0 :: rest0).length := by
        have h := BitVec.le_def.mp (of_decide_eq_true hhs11)
        simp only [BitVec.toNat_ofNat] at h
        simp at hbs_lt ⊢; omega
      apply reaches_to_frame
      refine ⟨_, slice_stage0_at_020 m (rb := rb) hsp hsp_bound hbs_lt hsret24 ⟨hp_le, hs_le⟩
        (fun hle => absurd hle (by simp at hlen_ge11; omega))
        (Saved19.refl rb) hcode hven24c hwire ⟨rfl, rfl, rfl⟩,
        by dsimp only [SliceFrame]; sep_perm⟩
    · have hlen_lt11 : (b0 :: rest0).length < 11 := by
        by_contra hge
        exact (of_decide_eq_false hhs11) (BitVec.le_def.mpr (by
          simp only [BitVec.toNat_ofNat]; simp at hbs_lt hge; omega))
      have hlast_f : ((b0 :: rest0).getLast hne).getLsbD 7 = false :=
        hcond.resolve_left (by omega)
      obtain ⟨pLast, hpLast, hsplit⟩ := ptsTo_split_last_at_m1 rb.x1 dq (b0 :: rest0) hne hbs_lt
      simp only [List.length_cons] at hpLast
      sym_steps to 0x018
      conv => arg 3; arg 2; arg 1; simp only [hpLast]
      conv => arg 3; rw [hsplit]
      sym_steps to 0x020
      apply reaches_to_frame
      refine ⟨_, slice_stage0_at_020 m (rb := rb) hsp hsp_bound hbs_lt hsret24 ⟨hp_le, hs_le⟩
        (fun _ => hlast_f)
        (Saved19.refl rb) hcode hven24c hwire ⟨rfl, rfl, rfl⟩,
        by dsimp only [SliceFrame]; rw [hsplit]; sep_perm⟩

end LibsignalBinary.Proofs.Protocol.CodecsProst3
