/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ConvFin -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.DslBitCodecProofs -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro -- proof-setup: allow-public-import
public meta import Lean -- shake: keep
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
import Computational.Proofs.WordRAM.Compile.AutoCodec.Ite
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
meta import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec

/-!
# Macro-free `encodeSessionRecord` building blocks (lane A1)

Untrusted. Pure wire/bit-stream characterizations and small-constant (`SmallP N` at `15 ≤ N`,
`w ≤ N`, zero wide bits) Word-RAM combinators for `AtomicPureOp.encodeSessionRecord`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits wordsFor unpackWords)
open CryptoVerification.LibsignalProtoCodec (WireType encodeVarintAux encodeVarint encodeKey)
open CryptoVerification.E2E (lenField bytesField uint32Field msgField int32FieldX optUint32FieldX)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll execs_queries execs_cons execs_nil)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one and_two_pow_sub_one_lt
  shift_one_lt shift_mask_full shift_mask_full_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal mask_shr memW memW_other
  sb_memW_lt sb_memW_field memW_inv wr_fits unpackWords_eq_iff_sb)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF
  u1 u2 u3 u4 u5 rdCode wrCode copyLoop Keep)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_length wordsFor_eq)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (fits_64 shl_32 DetTAt DetT
  DetTB detTAt_intro detTAt_done detTAt_mono detTAt_reidx detTAt_seq detTAt_noMem
  detTAt_noMem_end detTAt_step detTAt_step_end detTAt_step_detT detTAt_step_detT_end
  detTAt_step_detTB detTAt_step_detTB_end detTAt_ite_cases detTAt_ite_true1 detTAt_ite_false
  detTAt_ite_true_seq detTAt_ite_false_seq detTAt_ite_true_nil_seq detTAt_loop_done
  detTAt_loop_step detTAt_while symExecC csym_reg_keep detTAt_csym detTAt_csym_end
  detTAt_csym_ns detTAt_csym_ns_end detT_csym_mk detT_csym_ns_mk upd_add_ne upd_add_ne0 sTB
  sTBe sT sTe)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Micro (iteCode iteCode_length AvoidRegs
  execs_avoidRegs execs_regOnly loopParts)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Ite (smallP_iteCode)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow)
open Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4 (DetBT4)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (SymState SymRegs SymExpr SymMem)

local notation "RIs" => List (RAMInstr numRegs)

/-! ## 1. Pure LEB128, `sext32`, and `LibsignalProtoCodec` equivalences -/

section PureWire

/-- Arbitrary-`ℕ` LEB128 varint encoder. -/
def leb (n : Nat) : List (BitVec 8) :=
  if n < 128 then [BitVec.ofNat 8 n]
  else BitVec.ofNat 8 (n % 128 + 128) :: leb (n / 128)
termination_by n
decreasing_by omega

@[expose] def lebLen (n : Nat) : Nat := (leb n).length

theorem leb_lt128 {n : Nat} (h : n < 128) : leb n = [BitVec.ofNat 8 n] := by rw [leb]; simp [h]
theorem leb_ge128 {n : Nat} (h : 128 ≤ n) : leb n = BitVec.ofNat 8 (n % 128 + 128) :: leb (n / 128) := by
  rw [leb]; simp [show ¬ n < 128 by omega]
theorem lebLen_pos (n : Nat) : 1 ≤ lebLen n := by unfold lebLen; rw [leb]; split_ifs <;> simp
theorem lebLen_step {n : Nat} (h : 128 ≤ n) : lebLen n = lebLen (n / 128) + 1 := by
  unfold lebLen; rw [leb_ge128 h, List.length_cons]

private theorem lebLen_pow : ∀ (k n : Nat), 1 ≤ k → n < 128 ^ k → lebLen n ≤ k
  | 0, _, hk, _ => by omega
  | k + 1, n, _, hn => by
    unfold lebLen; rw [leb]; split_ifs with hlt
    · simp
    · rcases k with _ | k'
      · simp at hn; omega
      · have := lebLen_pow (k' + 1) (n / 128) (by omega) (by rw [Nat.pow_succ'] at hn; omega)
        unfold lebLen at this; simp; omega

theorem lebLen_u32 {n : Nat} (h : n < 2 ^ 32) : lebLen n ≤ 5 := lebLen_pow 5 n (by decide) (lt_trans h (by decide))
theorem lebLen_u64 {n : Nat} (h : n < 2 ^ 64) : lebLen n ≤ 10 := lebLen_pow 10 n (by decide) (lt_trans h (by decide))
theorem lebLen_mod64 (n : Nat) : lebLen (n % 2 ^ 64) ≤ 10 := lebLen_u64 (Nat.mod_lt _ (by decide))

private theorem nat_lt128_or128 : ∀ r : Fin 128, (r.val ||| 128) = r.val + 128 := by decide

private theorem bv64_cont_byte (v : BitVec 64) :
    (((v &&& 127) ||| 128).setWidth 8) = BitVec.ofNat 8 (v.toNat % 128 + 128) := by
  apply BitVec.eq_of_toNat_eq
  have hand : (v &&& 127).toNat = v.toNat % 128 := by
    rw [BitVec.toNat_and, show (127 : BitVec 64).toNat = 2 ^ 7 - 1 by decide, and_two_pow_sub_one]; rfl
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, hand, show (128 : BitVec 64).toNat = 128 by decide,
    nat_lt128_or128 ⟨v.toNat % 128, Nat.mod_lt _ (by decide)⟩, BitVec.toNat_ofNat]

private theorem encodeVarintAux_eq_leb :
    ∀ (k : Nat) (v : BitVec 64), 1 ≤ k → v.toNat < 128 ^ k → encodeVarintAux k v = leb v.toNat
  | 0, _, hk, _ => by omega
  | k + 1, v, _, hv => by
    simp only [encodeVarintAux]
    by_cases hlt : v.toNat < 128
    · simp only [show v.toNat < 0x80 from hlt, ↓reduceIte, leb_lt128 hlt]; congr 1
    · rcases k with _ | k'
      · simp at hv; omega
      · have hshr : (v >>> 7).toNat = v.toNat / 128 := by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        simp only [show ¬ v.toNat < 0x80 by omega, ↓reduceIte, leb_ge128 (by omega : 128 ≤ v.toNat),
          bv64_cont_byte v, encodeVarintAux_eq_leb (k' + 1) (v >>> 7) (by omega)
            (by rw [hshr]; rw [Nat.pow_succ'] at hv; omega), hshr]

theorem encodeVarint_eq_leb (v : BitVec 64) : encodeVarint v = leb v.toNat :=
  encodeVarintAux_eq_leb 10 v (by decide) (lt_trans v.isLt (by decide))

theorem encodeKey_small (tag : Nat) (wt : WireType) (h : tag * 8 + wt.toNat < 128) :
    encodeKey tag wt = [BitVec.ofNat 8 (tag * 8 + wt.toNat)] := by
  rw [encodeKey, encodeVarint_eq_leb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), leb_lt128 h]

/-- Unsigned 64-bit value of `(BitVec.ofNat 32 u).signExtend 64` for `u < 2 ^ 32`. -/
@[expose] def sext32 (u : Nat) : Nat := if u < 2 ^ 31 then u else u + (2 ^ 64 - 2 ^ 32)

theorem sext32_lt {u : Nat} (hu : u < 2 ^ 32) : sext32 u < 2 ^ 64 := by unfold sext32; split_ifs <;> omega

theorem sext32_eval {u : Nat} (hu : u < 2 ^ 32) : u + ((u >>> 31) * (2 ^ 32 - 1)) <<< 32 = sext32 u := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; unfold sext32; split_ifs with hlt
  · rw [Nat.div_eq_of_lt hlt]; simp
  · rw [show u / 2 ^ 31 = 1 by omega, Nat.one_mul, show (2 ^ 32 - 1) * 2 ^ 32 = 2 ^ 64 - 2 ^ 32 by decide]

theorem toNat_signExtend64 (v : BitVec 32) : (v.signExtend 64).toNat = sext32 v.toNat := by
  have hi : (v.signExtend 64).toInt = v.toInt := by
    rw [BitVec.toInt_signExtend, Nat.min_eq_right (by decide)]
    exact Int.bmod_eq_of_le (by have := v.le_toInt; omega) (by have := v.toInt_lt; omega)
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at hi
  have hv := v.isLt; have hs := (v.signExtend 64).isLt; unfold sext32; split_ifs at hi ⊢ <;> omega

@[expose] def u32Fld (tag : BitVec 8) (u : Nat) : List (BitVec 8) := if u = 0 then [] else tag :: leb u
@[expose] def u32FldLen (u : Nat) : Nat := if u = 0 then 0 else 1 + lebLen u
@[expose] def i32Fld (tag : BitVec 8) (u : Nat) : List (BitVec 8) := if u = 0 then [] else tag :: leb (sext32 u)
@[expose] def i32FldLen (u : Nat) : Nat := if u = 0 then 0 else 1 + lebLen (sext32 u)
@[expose] def lenFld (tag : BitVec 8) (bs : List (BitVec 8)) : List (BitVec 8) := tag :: leb (bs.length % 2 ^ 64) ++ bs
@[expose] def bytesFld (tag : BitVec 8) (bs : List (BitVec 8)) : List (BitVec 8) := if bs.isEmpty then [] else lenFld tag bs

@[simp] theorem u32Fld_length (tag : BitVec 8) (u : Nat) : (u32Fld tag u).length = u32FldLen u := by
  unfold u32Fld u32FldLen lebLen; split_ifs <;> simp [Nat.add_comm]
@[simp] theorem i32Fld_length (tag : BitVec 8) (u : Nat) : (i32Fld tag u).length = i32FldLen u := by
  unfold i32Fld i32FldLen lebLen; split_ifs <;> simp [Nat.add_comm]
@[simp] theorem lenFld_length (tag : BitVec 8) (bs : List (BitVec 8)) :
    (lenFld tag bs).length = 1 + lebLen (bs.length % 2 ^ 64) + bs.length := by
  simp [lenFld, lebLen, Nat.add_assoc, Nat.add_comm 1]

theorem uint32Field_eq (tag : Nat) (v : BitVec 32) (ht : tag * 8 < 128) :
    uint32Field tag v = u32Fld (BitVec.ofNat 8 (tag * 8)) v.toNat := by
  unfold uint32Field u32Fld; by_cases h0 : v = 0
  · subst h0; simp
  · have h0' : v.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
    simp only [h0, h0', ↓reduceIte, encodeKey_small tag .varint (by simpa [WireType.toNat] using ht),
      encodeVarint_eq_leb, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans v.isLt (by decide : 2 ^ 32 < 2 ^ 64)),
      WireType.toNat, Nat.add_zero, List.singleton_append]

theorem int32FieldX_eq (tag : Nat) (v : BitVec 32) (ht : tag * 8 < 128) :
    int32FieldX tag v = i32Fld (BitVec.ofNat 8 (tag * 8)) v.toNat := by
  unfold int32FieldX i32Fld; by_cases h0 : v = 0
  · subst h0; simp
  · have h0' : v.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
    simp only [h0, h0', ↓reduceIte, encodeKey_small tag .varint (by simpa [WireType.toNat] using ht),
      encodeVarint_eq_leb, toNat_signExtend64, WireType.toNat, Nat.add_zero, List.singleton_append]

theorem optUint32FieldX_eq (tag : Nat) (v? : Option (BitVec 32)) (ht : tag * 8 < 128) :
    optUint32FieldX tag v? = match v? with | none => [] | some v => BitVec.ofNat 8 (tag * 8) :: leb v.toNat := by
  cases v? with
  | none => rfl
  | some v =>
    simp only [optUint32FieldX, encodeKey_small tag .varint (by simpa [WireType.toNat] using ht),
      encodeVarint_eq_leb, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans v.isLt (by decide : 2 ^ 32 < 2 ^ 64)),
      WireType.toNat, Nat.add_zero, List.singleton_append]

theorem lenField_eq (tag : Nat) (bs : List (BitVec 8)) (ht : tag * 8 + 2 < 128) :
    lenField tag bs = lenFld (BitVec.ofNat 8 (tag * 8 + 2)) bs := by
  simp only [lenField, lenFld, encodeKey_small tag .lengthDelimited (by simpa [WireType.toNat] using ht),
    encodeVarint_eq_leb, BitVec.toNat_ofNat, WireType.toNat, List.singleton_append]

theorem bytesField_eq (tag : Nat) (bs : List (BitVec 8)) (ht : tag * 8 + 2 < 128) :
    bytesField tag bs = bytesFld (BitVec.ofNat 8 (tag * 8 + 2)) bs := by
  unfold bytesField bytesFld; cases bs <;> simp [lenField_eq tag _ ht]

theorem msgField_some_eq (tag : Nat) (bs : List (BitVec 8)) (ht : tag * 8 + 2 < 128) :
    msgField tag (some bs) = lenFld (BitVec.ofNat 8 (tag * 8 + 2)) bs :=
  lenField_eq tag bs ht

end PureWire

/-! ## 2. Scratch layout, `AppendSt17`, `RecOutSt`, and small-constant builders -/

section MachineStates

abbrev sRem  : Nat := 0
abbrev sCur  : Nat := 2
abbrev sTmp0 : Nat := 14
abbrev sTmp1 : Nat := 15

@[expose] def recCapBytes : Nat := 768000

/-- Packed output bit-stream state at `hp + 17` (header at `hp + 16`, scratch at `hp + 0 .. 15`). -/
@[expose] def AppendSt17 (w fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧
  c.data.regs xD = hp + 17 ∧ c.data.regs xP = bs.length ∧
  (∀ x, x < hp → c.data.mem x = m0 x) ∧
  (∀ i (hi : i < bs.length), sb w c.data.mem (hp + 17) i = bs[i]) ∧
  c.data.mem (hp + 17 + bs.length / w) < 2 ^ (bs.length % w)

/-- Unified clamped `SessionRecord` byte-emitter invariant:
`AppendSt17` holds `isB :: fl (xs.take 768000)` and `mem[hp + 0] = 768000 - xs.length`. -/
@[expose] def RecOutSt (w fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool)
    (xs : List (BitVec 8)) (c : RAMCfg numRegs) : Prop :=
  AppendSt17 w fp hp m0 q0 (isB :: fl (xs.take recCapBytes)) c ∧
  c.data.mem (hp + sRem) = recCapBytes - xs.length

theorem recOutSt_goto {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {isB : Bool}
    {xs : List (BitVec 8)} {c : RAMCfg numRegs} (pc' : Nat)
    (h : RecOutSt w fp hp m0 q0 isB xs c) : RecOutSt w fp hp m0 q0 isB xs (goto c pc') := h

abbrev st17Regs : List (Fin numRegs) := [regFp, regHp, xW, xMask, xB, xD, xP]
abbrev keepRegs : List (Fin numRegs) := [regHp, regFp, xW, xMask, xD, xP, xA, xS, xE, xB, xF]

theorem mem_keepRegs {i : Fin numRegs} (hi : i.val < 11) : i ∈ keepRegs := by
  rcases i with ⟨k, hk⟩; simp only at hi; interval_cases k <;> simp [keepRegs, regHp, regFp, xW, xMask, xD, xP, xA, xS, xE, xB, xF]

theorem csym_regs_keep {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hr : c1.data.regs = SymRegs.eval regs c.data) {rs : List (Fin numRegs)}
    (h : rs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    ∀ r ∈ rs, c1.data.regs r = c.data.regs r := fun r hmem =>
  csym_reg_keep hr r (Bool.eq_false_iff.mpr fun ht => by
    have := List.all_eq_true.mp h r hmem; simp [ht] at this)

theorem csym_keep {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hr : c1.data.regs = SymRegs.eval regs c.data)
    (h : keepRegs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) : Keep c c1 :=
  fun i hi => csym_regs_keep hr h i (mem_keepRegs hi)

theorem csym_keep11_ne {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hr : c1.data.regs = SymRegs.eval regs c.data) (ex : Fin numRegs)
    (h : (keepRegs.filter (· != ex)).all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    ∀ i : Fin numRegs, i.val < 11 → i ≠ ex → c1.data.regs i = c.data.regs i :=
  fun i hi hne => csym_regs_keep hr h i (List.mem_filter.mpr ⟨mem_keepRegs hi, by simp [hne]⟩)

theorem csym_keep11_excl {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hr : c1.data.regs = SymRegs.eval regs c.data) (excl : List (Fin numRegs))
    (h : (keepRegs.filter (· ∉ excl)).all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    ∀ i : Fin numRegs, i.val < 11 → i ∉ excl → c1.data.regs i = c.data.regs i :=
  fun i hi hne => csym_regs_keep hr h i (List.mem_filter.mpr ⟨mem_keepRegs hi, decide_eq_true hne⟩)

theorem appendSt17_tr_mem {w fp hp q0 : Nat} {m0 : Nat → Nat} {bs : List Bool} {c c' : RAMCfg numRegs}
    (hA : AppendSt17 w fp hp m0 q0 bs c) (hq : c'.queries = c.queries)
    (hlo : ∀ x < hp, c'.data.mem x = c.data.mem x) (hhi : ∀ x, hp + 17 ≤ x → c'.data.mem x = c.data.mem x)
    (hR : ∀ r ∈ st17Regs, c'.data.regs r = c.data.regs r) : AppendSt17 w fp hp m0 q0 bs c' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hA
  exact ⟨hq.trans h0, (hR regFp (by decide)).trans h1, (hR regHp (by decide)).trans h2,
    (hR xW (by decide)).trans h3, (hR xMask (by decide)).trans h4, (hR xB (by decide)).trans h5,
    (hR xD (by decide)).trans h6, (hR xP (by decide)).trans h7, fun x hx => (hlo x hx).trans (h8 x hx),
    fun i hi => by unfold sb; rw [hhi _ (Nat.le_add_right _ _)]; exact h9 i hi,
    by rw [hhi _ (Nat.le_add_right _ _)]; exact h10⟩

theorem appendSt17_tr {w fp hp q0 : Nat} {m0 : Nat → Nat} {bs : List Bool} {c c' : RAMCfg numRegs}
    (hA : AppendSt17 w fp hp m0 q0 bs c) (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem)
    (hR : ∀ r ∈ st17Regs, c'.data.regs r = c.data.regs r) : AppendSt17 w fp hp m0 q0 bs c' :=
  appendSt17_tr_mem hA hq (fun x _ => congrFun hm x) (fun x _ => congrFun hm x) hR

theorem appendSt17_csym {w fp hp q0 : Nat} {m0 : Nat → Nat} {bs : List Bool}
    {regs : SymRegs numRegs} {c c' : RAMCfg numRegs} (hA : AppendSt17 w fp hp m0 q0 bs c)
    (hq : c'.queries = c.queries) (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hm : c'.data.mem = c.data.mem)
    (hav : st17Regs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    AppendSt17 w fp hp m0 q0 bs c' :=
  appendSt17_tr hA hq hm (csym_regs_keep hr hav)

theorem recOutSt_tr {w fp hp q0 : Nat} {m0 : Nat → Nat} {isB : Bool} {xs : List (BitVec 8)}
    {c c' : RAMCfg numRegs} (hR : RecOutSt w fp hp m0 q0 isB xs c) (hq : c'.queries = c.queries)
    (hm : c'.data.mem = c.data.mem) (hReg : ∀ r ∈ st17Regs, c'.data.regs r = c.data.regs r) :
    RecOutSt w fp hp m0 q0 isB xs c' :=
  ⟨appendSt17_tr hR.1 hq hm hReg, (congrFun hm (hp + sRem)).trans hR.2⟩

theorem recOutSt_csym {w fp hp q0 : Nat} {m0 : Nat → Nat} {isB : Bool} {xs : List (BitVec 8)}
    {regs : SymRegs numRegs} {c c' : RAMCfg numRegs} (hR : RecOutSt w fp hp m0 q0 isB xs c)
    (hq : c'.queries = c.queries) (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hm : c'.data.mem = c.data.mem)
    (hav : st17Regs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    RecOutSt w fp hp m0 q0 isB xs c' :=
  recOutSt_tr hR hq hm (csym_regs_keep hr hav)

theorem recOutSt_of_upd_scr {w fp hp s v q0 : Nat} {m0 : Nat → Nat} {isB : Bool}
    {xs : List (BitVec 8)} {c c' : RAMCfg numRegs} (hR : RecOutSt w fp hp m0 q0 isB xs c)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = Function.update c.data.mem (hp + s) v)
    (hReg : ∀ r ∈ st17Regs, c'.data.regs r = c.data.regs r)
    (hs1 : 1 ≤ s := by decide) (hs16 : s < 16 := by decide) : RecOutSt w fp hp m0 q0 isB xs c' :=
  ⟨appendSt17_tr_mem hR.1 hq (fun _ hx => by rw [hm, Function.update_of_ne (by omega)])
    (fun _ hx => by rw [hm, Function.update_of_ne (by omega)]) hReg,
   by rw [hm, Function.update_of_ne (by unfold sRem; omega)]; exact hR.2⟩

theorem recOutSt_csym_upd1 {w fp hp s v q0 : Nat} {m0 : Nat → Nat} {isB : Bool}
    {xs : List (BitVec 8)} {regs : SymRegs numRegs} {c c' : RAMCfg numRegs}
    (hR : RecOutSt w fp hp m0 q0 isB xs c) (hq : c'.queries = c.queries)
    (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hm : c'.data.mem = Function.update c.data.mem (hp + s) v)
    (hav : st17Regs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl)
    (hs1 : 1 ≤ s := by decide) (hs16 : s < 16 := by decide) : RecOutSt w fp hp m0 q0 isB xs c' :=
  recOutSt_of_upd_scr hR hq hm (csym_regs_keep hr hav) hs1 hs16

theorem appendSt17_regOnly {code : List (RAMInstr numRegs)} {w fp hp : Nat} {m0 : Nat → Nat}
    {q0 : Nat} {bs : List Bool} {c : RAMCfg numRegs}
    (hA : AppendSt17 w fp hp m0 q0 bs c)
    (hR : AutoCodec.Micro.RegOnlyAvoid st17Regs code = true) :
    AppendSt17 w fp hp m0 q0 bs (execs code c) :=
  let ⟨hm, hr⟩ := execs_regOnly st17Regs code c hR
  appendSt17_tr hA (execs_queries code c) hm hr

theorem recOutSt_regOnly {code : List (RAMInstr numRegs)} {w fp hp : Nat} {m0 : Nat → Nat}
    {q0 : Nat} {isB : Bool} {xs : List (BitVec 8)} {c : RAMCfg numRegs}
    (hR : RecOutSt w fp hp m0 q0 isB xs c)
    (hC : AutoCodec.Micro.RegOnlyAvoid st17Regs code = true) :
    RecOutSt w fp hp m0 q0 isB xs (execs code c) :=
  ⟨appendSt17_regOnly hR.1 hC, by rw [(execs_regOnly st17Regs code c hC).1]; exact hR.2⟩

theorem recOutSt_of_scr_keep {code : List (RAMInstr numRegs)} {w fp hp : Nat} {m0 : Nat → Nat}
    {q0 : Nat} {isB : Bool} {xs : List (BitVec 8)} {c : RAMCfg numRegs}
    (hR : RecOutSt w fp hp m0 q0 isB xs c) (hAv : AvoidRegs st17Regs code = true)
    (hk : ∀ z, ¬(hp + 1 ≤ z ∧ z < hp + 16) → (execs code c).data.mem z = c.data.mem z) :
    RecOutSt w fp hp m0 q0 isB xs (execs code c) :=
  ⟨appendSt17_tr_mem hR.1 (execs_queries code c) (fun x hx => hk x (by omega))
    (fun x hx => hk x (by omega)) (execs_avoidRegs st17Regs code c hAv),
   (hk _ (by unfold sRem; omega)).trans hR.2⟩

/-- Scratch preservation on `[hp + 1, hp + 16)`. -/
@[expose] def KeepScr1 (hp : Nat) (c c' : RAMCfg numRegs) : Prop :=
  ∀ k, 1 ≤ k → k < 16 → c'.data.mem (hp + k) = c.data.mem (hp + k)

/-- Scratch preservation on all `[hp + 0, hp + 16)`. -/
@[expose] def KeepScrAll (hp : Nat) (c c' : RAMCfg numRegs) : Prop :=
  ∀ k, k < 16 → c'.data.mem (hp + k) = c.data.mem (hp + k)

theorem recOut_bits_le (isB : Bool) (xs : List (BitVec 8)) :
    (isB :: fl (xs.take recCapBytes)).length ≤ 6912001 := by
  simp only [List.length_cons, fl_length, List.length_take, recCapBytes]; omega

@[expose] def ldScr (s : Nat) (d : Fin numRegs) : List (RAMInstr numRegs) := [.const u5 s, .bin .add u5 regHp u5, .load d u5]
@[expose] def stScr (s : Nat) (src : Fin numRegs) : List (RAMInstr numRegs) := [.const u5 s, .bin .add u5 regHp u5, .store u5 src]
@[expose] def constByte (d : Fin numRegs) (b : BitVec 8) : List (RAMInstr numRegs) :=
  [.const d (b.toNat / 16), .const u5 4, .bin .shiftLeft d d u5, .const u5 (b.toNat % 16), .bin .add d d u5]
@[expose] def const32 (d : Fin numRegs) : List (RAMInstr numRegs) := [.const d 4, .bin .add d d d, .bin .add d d d, .bin .add d d d]
@[expose] def const256 (d : Fin numRegs) : List (RAMInstr numRegs) := [.const d 2, .bin .mul d d d, .bin .mul d d d, .bin .mul d d d]
@[expose] def const768000 (d : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const d 15, .const u5 4, .bin .shiftLeft d d u5, .const u5 10, .bin .add d d u5,
   .const u5 3, .bin .mul d d u5, .const u5 10, .bin .shiftLeft d d u5]
@[expose] def maskMod64XACode : List (RAMInstr numRegs) :=
  [.const u4 1, .const u3 8, .const u5 8, .bin .mul u3 u3 u5, .bin .sub u3 u3 u4,
   .bin .shiftLeft u5 u4 u3, .bin .sub u3 u5 u4, .bin .add u3 u5 u3, .bin .and xA xA u3]
@[expose] def append17SetupCode (w : Nat) : List (RAMInstr numRegs) :=
  [.const u1 9, .const u5 8, .bin .add u1 u1 u5, .bin .add xD regHp u1, .const xP 0, .store xD xP,
   .const u1 1, .const xW w, .bin .sub xMask xW u1, .bin .shiftLeft u2 u1 xMask,
   .bin .sub xMask u2 u1, .bin .add xMask u2 xMask, .const xB 9, .bin .shiftLeft xB u1 xB, .bin .sub xB xB u1]
@[expose] def append17FinCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 8, .const u5 8, .bin .add u1 u1 u5, .bin .add u2 regHp u1, .store u2 xP,
   .const u1 1, .bin .sub u3 xP u1, .bin .div u3 u3 xW, .const u4 dst, .bin .add u4 regFp u4, .store u4 u2,
   .const u1 9, .const u5 9, .bin .add u1 u1 u5, .bin .add regHp regHp u1, .bin .add regHp regHp u3]
@[expose] def emitField17Code (k : Nat) : List (RAMInstr numRegs) := wrCode ++ ([.const u5 k, .bin .add xP xP u5] : RIs)
@[expose] def emitFalse17Code : List (RAMInstr numRegs) := ([.const u3 0] : RIs) ++ emitField17Code 1
@[expose] def emitTrue17Code  : List (RAMInstr numRegs) := ([.const u3 1] : RIs) ++ emitField17Code 1
@[expose] def emitField32Code : List (RAMInstr numRegs) := wrCode ++ (const32 u5 ++ ([.bin .add xP xP u5] : RIs))

@[simp] theorem ldScr_length (s : Nat) (d : Fin numRegs) : (ldScr s d).length = 3 := rfl
@[simp] theorem stScr_length (s : Nat) (src : Fin numRegs) : (stScr s src).length = 3 := rfl
@[simp] theorem constByte_length (d : Fin numRegs) (b : BitVec 8) : (constByte d b).length = 5 := rfl
@[simp] theorem const32_length (d : Fin numRegs) : (const32 d).length = 4 := rfl
@[simp] theorem const256_length (d : Fin numRegs) : (const256 d).length = 4 := rfl
@[simp] theorem const768000_length (d : Fin numRegs) : (const768000 d).length = 9 := rfl
@[simp] theorem maskMod64XACode_length : maskMod64XACode.length = 9 := rfl
@[simp] theorem append17SetupCode_length (w : Nat) : (append17SetupCode w).length = 15 := rfl
@[simp] theorem append17FinCode_length (dst : Nat) : (append17FinCode dst).length = 16 := rfl
@[simp] theorem emitField17Code_length (k : Nat) : (emitField17Code k).length = 16 := rfl
@[simp] theorem emitFalse17Code_length : emitFalse17Code.length = 17 := rfl
@[simp] theorem emitTrue17Code_length : emitTrue17Code.length = 17 := rfl
@[simp] theorem emitField32Code_length : emitField32Code.length = 19 := rfl

end MachineStates

/-! ## 2b. Thin ESR `DetTAt` / `symExecC` combinators (reusing `SpqrAssemble`) -/

section EsrHelpers

/-- Existential touched `DetB` abbreviation shared across `EncodeSessionRecord*`. -/
abbrev DetE {ι : Type} (spec : OracleSpec ι) [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (w : Nat) (M : RAMMacros)
    (p : RAMProgram numRegs) (B0 o l : Nat) (P : RAMCfg numRegs → Prop)
    (Q : RAMCfg numRegs → RAMCfg numRegs → Prop) (t : Nat) : Prop :=
  DetTB (spec := spec) w M p o l P Q t (fun _ => B0)

theorem u32FldLen_le_6 {u : Nat} (hu : u < 2 ^ 32) : u32FldLen u ≤ 6 := by
  unfold u32FldLen; split_ifs <;> [exact Nat.zero_le _; (have := lebLen_u32 hu; omega)]

theorem i32FldLen_le_11 {u : Nat} (hu : u < 2 ^ 32) : i32FldLen u ≤ 11 := by
  unfold i32FldLen; split_ifs <;> [exact Nat.zero_le _; (have := lebLen_u64 (sext32_lt hu); omega)]

theorem esr_for_det {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    {oL lb tB : Nat} (B0 : Nat) {cnd : RAMCond numRegs}
    (hbr : p[oL]? = some (.branch cnd (oL + lb + 2))) (hjmp : p[oL + 1 + lb]? = some (.jump oL))
    (Inv : Nat → RAMCfg numRegs → Prop) (hgoto : ∀ k c pc, Inv k c → Inv k (goto c pc))
    (h0 : ∀ c, Inv 0 c → condHolds c cnd = true) (hs : ∀ k c, Inv (k + 1) c → condHolds c cnd = false)
    (hStep : ∀ k c, Inv (k + 1) c → DetTAt (spec := spec) w M p (oL + 1) lb (goto c (oL + 1)) (Inv k) tB B0) :
    ∀ k c, Inv k c → DetTAt (spec := spec) w M p oL (lb + 2) c (Inv 0) ((tB + 2) * k + 1) B0 := by
  intro k; induction k with
  | zero => intro c hI; exact detTAt_loop_done hbr (h0 c hI) (hgoto 0 c _ hI) rfl (by omega)
  | succ k ih =>
    intro c hI
    exact detTAt_loop_step (tB := tB) hbr hjmp (hs k c hI)
      (detTAt_mono (hStep k c hI) (fun c1 h1 => detTAt_mono (ih (goto c1 oL) (hgoto k c1 oL h1))
        (fun _ h => h) rfl (by rw [Nat.mul_add, Nat.mul_one]; omega) le_rfl) rfl le_rfl le_rfl)
      rfl (by rw [Nat.mul_add, Nat.mul_one]; omega)

theorem rst_goto' {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {isB : Bool}
    {xs : List (BitVec 8)} {c : RAMCfg numRegs} {pc : Nat} (h : RecOutSt w fp hp m0 q0 isB xs c) :
    RecOutSt w fp hp m0 q0 isB xs (goto c pc) := h

theorem ast_goto' {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {c : RAMCfg numRegs} {pc : Nat} (h : AppendSt17 w fp hp m0 q0 bs c) :
    AppendSt17 w fp hp m0 q0 bs (goto c pc) := h

theorem rst_eq_xs {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {isB : Bool}
    {xs1 xs2 : List (BitVec 8)} {c : RAMCfg numRegs}
    (h : RecOutSt w fp hp m0 q0 isB xs1 c) (heq : xs1 = xs2) :
    RecOutSt w fp hp m0 q0 isB xs2 c := heq ▸ h

theorem ast_eq_out {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat}
    {bs1 bs2 : List Bool} {c : RAMCfg numRegs}
    (h : AppendSt17 w fp hp m0 q0 bs1 c) (heq : bs1 = bs2) :
    AppendSt17 w fp hp m0 q0 bs2 c := heq ▸ h

theorem goto_mem {c : RAMCfg numRegs} {pc a v : Nat} (h : c.data.mem a = v) :
    (goto c pc).data.mem a = v := h

theorem goto_regs {c : RAMCfg numRegs} {pc v : Nat} {r : Fin numRegs} (h : c.data.regs r = v) :
    (goto c pc).data.regs r = v := h

syntax "esr_dstep_leaf" : tactic
macro_rules
  | `(tactic| esr_dstep_leaf) =>
    `(tactic| (
      try repeat (with_reducible (first | apply rst_goto' | apply ast_goto' | apply goto_mem | apply goto_regs))
      first
        | with_reducible assumption | with_reducible rfl | exact True.intro
        | (with_reducible apply rst_eq_xs; with_reducible assumption; rfl)
        | (with_reducible apply ast_eq_out; with_reducible assumption; rfl)
        | (intro _ _ _; omega) | skip))

syntax "esr_dstep_pre" : tactic
macro_rules
  | `(tactic| esr_dstep_pre) =>
    `(tactic| (
      try repeat' (first | with_reducible assumption | with_reducible rfl | exact True.intro | with_reducible refine And.intro ?_ ?_)
      all_goals esr_dstep_leaf))

syntax "esr_dstep_arith" : tactic
macro_rules
  | `(tactic| esr_dstep_arith) =>
    `(tactic| first | with_reducible rfl | omega | (simp; try omega))

private meta def mkEsrDstep (comb : Lean.Ident) (f : Lean.Ident) (args : Array Lean.Term)
    (c : Lean.Ident) (pat : Lean.TSyntax `rcasesPat) : Lean.MacroM (Lean.TSyntax `tactic) := do
  let b0 := Lean.mkIdent `B0; let sp := Lean.mkIdent `spec; let mm := Lean.mkIdent `M
  match pat with
  | `(rcasesPat| $h:ident) =>
    `(tactic| (
      refine $comb ($f (spec := $sp) (M := $mm) (B0 := $b0) $args*) ?dPre (fun $c $h => ?dCont) ?dO ?dL ?dT
      case dO => esr_dstep_arith
      case dL => esr_dstep_arith
      case dT => esr_dstep_arith
      case' dCont => skip
      case' dPre => esr_dstep_pre))
  | _ =>
    `(tactic| (
      refine $comb ($f (spec := $sp) (M := $mm) (B0 := $b0) $args*) ?dPre (fun $c _hStep => ?dCont) ?dO ?dL ?dT
      case dO => esr_dstep_arith
      case dL => esr_dstep_arith
      case dT => esr_dstep_arith
      case' dCont => rcases _hStep with $pat:rcasesPat
      case' dPre => esr_dstep_pre))

syntax "esr_dstep " ident term:max* " | " ident " => " rcasesPat : tactic
syntax "esr_dstep " ident term:max* " => " rcasesPat : tactic
syntax "esr_dstep_end " ident term:max* " | " ident " => " rcasesPat : tactic
syntax "esr_dstep_end " ident term:max* " => " rcasesPat : tactic
syntax "esr_dstep0 " ident term:max* " | " ident " => " rcasesPat : tactic
syntax "esr_dstep0 " ident term:max* " => " rcasesPat : tactic
syntax "esr_dstep0_end " ident term:max* " | " ident " => " rcasesPat : tactic
syntax "esr_dstep0_end " ident term:max* " => " rcasesPat : tactic
macro_rules
  | `(tactic| esr_dstep $f $args* | $c => $p) => mkEsrDstep (Lean.mkIdent ``sTB) f args c p
  | `(tactic| esr_dstep $f $args* => $p) => mkEsrDstep (Lean.mkIdent ``sTB) f args (Lean.mkIdent `_cStep) p
  | `(tactic| esr_dstep_end $f $args* | $c => $p) => mkEsrDstep (Lean.mkIdent ``sTBe) f args c p
  | `(tactic| esr_dstep_end $f $args* => $p) => mkEsrDstep (Lean.mkIdent ``sTBe) f args (Lean.mkIdent `_cStep) p
  | `(tactic| esr_dstep0 $f $args* | $c => $p) => mkEsrDstep (Lean.mkIdent ``sT) f args c p
  | `(tactic| esr_dstep0 $f $args* => $p) => mkEsrDstep (Lean.mkIdent ``sT) f args (Lean.mkIdent `_cStep) p
  | `(tactic| esr_dstep0_end $f $args* | $c => $p) => mkEsrDstep (Lean.mkIdent ``sTe) f args c p
  | `(tactic| esr_dstep0_end $f $args* => $p) => mkEsrDstep (Lean.mkIdent ``sTe) f args (Lean.mkIdent `_cStep) p

end EsrHelpers

/-! ## 3. Straight-line `DetB` & `DetTAt` lemmas for stream setup/finish, field write, and `rdKCode` -/

section BaseBlocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

theorem append17Setup_detT (o B0 : Nat) (hb : BlockAt p o (append17SetupCode w)) (fp hp : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (hw : 64 ≤ w) (hfh : Fits w (hp + 17)) (hB : hp + 17 < B0) :
    DetB (spec := spec) w M p o 15
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0)
      (execs (append17SetupCode w))
      (fun c c' => (AppendSt17 w fp hp m0 q0 [] c' ∧
        ∀ k, k < 16 → c'.data.mem (hp + k) = m0 (hp + k)) ∧ TouchedBelow B0 c c') 15 := by
  have hw1 : 1 ≤ w := by omega
  have hsh := shift_one_lt (w := w) (r := w - 1) (by omega)
  have hfw : Fits w w := Nat.lt_two_pow_self
  exact detT_csym_mk hb (by dsimp only [append17SetupCode]; csym_run)
    (fun _ ⟨_, _, hhp, _⟩ => by
      csym_safe [hhp]
      all_goals first | exact shift_mask_full_lt hw1 | exact fits_mono hsh (Nat.sub_le _ _) | exact hsh)
    (fun _ ⟨_, _, hhp, _⟩ => by csym_touch [hhp])
    fun c ⟨hq, hfp, hhp, hm0⟩ c' hq' hr hm => by
      have hm' : c'.data.mem = Function.update m0 (hp + 17) 0 := by rw [hm]; csym_eval [hhp, hm0]
      exact ⟨⟨hq'.trans hq, (csym_reg_keep hr regFp).trans hfp, (csym_reg_keep hr regHp).trans hhp,
        by csym_reg hr [], by csym_reg hr []; exact shift_mask_full hw1, by csym_reg hr []; rfl,
        by csym_reg hr [hhp], by csym_reg hr []; rfl,
        fun x hx => by rw [hm', Function.update_of_ne (by omega)],
        fun _ hi => by simp at hi, by rw [hm']; simp⟩,
        fun k hk => by rw [hm', Function.update_of_ne (by omega)]⟩

theorem append17Fin_detT (o dst B0 : Nat) (hb : BlockAt p o (append17FinCode dst))
    (fp hp hb_base : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool) (hw : 64 ≤ w)
    (hL : 1 ≤ bs.length) (hfL : Fits w bs.length) (hfd : Fits w (fp + dst)) (hbh : hb_base ≤ hp)
    (hfp_lt : fp + dst < hp) (hfh : Fits w (hp + 18 + (bs.length - 1) / w)) (hB : hp + 17 ≤ B0) :
    DetB (spec := spec) w M p o 16 (AppendSt17 w fp hp m0 q0 bs) (execs (append17FinCode dst))
      (fun c c' => (c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = hp + 17 + wordsFor w bs.length ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        0 < hp + 16 ∧ Fits w bs.length ∧
        BlobAt w c'.data.mem hb_base (c'.data.regs regHp) (hp + 16) bs ∧
        c'.data.mem (fp + dst) = hp + 16) ∧ TouchedBelow B0 c c') 16 := by
  have hw0 : 0 < w := by omega
  have hwf : wordsFor w bs.length = (bs.length - 1) / w + 1 := wordsFor_eq hw0 hL
  have hf_div : Fits w ((bs.length - 1) / w) := fits_mono hfL (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
  exact detT_csym_mk hb (by dsimp only [append17FinCode]; csym_run)
    (fun _ ⟨_, hfp, hhp, hW, _, _, _, hP, _, _, _⟩ => by
      csym_safe [hfp, hhp, hW, hP]
      all_goals exact fits_mono hfh (by generalize (bs.length - 1) / w = q; omega))
    (fun _ ⟨_, hfp, hhp, _, _, _, _, _, _, _, _⟩ => by csym_touch [hfp, hhp])
    fun c ⟨hq, hfp, hhp, hW, _, _, _, hP, hlo, hbits, _⟩ c' hq' hr hm => by
      have hhp' : c'.data.regs regHp = hp + 17 + wordsFor w bs.length := by
        csym_reg hr [hhp, hW, hP]; rw [hwf]; omega
      have hm' : c'.data.mem =
          Function.update (Function.update c.data.mem (hp + 16) bs.length) (fp + dst) (hp + 16) := by
        rw [hm]; csym_eval [hfp, hhp, hP]
      refine ⟨hq'.trans hq, (csym_reg_keep hr regFp).trans hfp, hhp',
        fun a ha hne => by rw [hm', Function.update_of_ne hne, Function.update_of_ne (by omega)]; exact hlo a ha,
        by omega, hfL, ⟨by rw [hm', Function.update_of_ne (by omega), Function.update_self], by omega,
          by rw [hhp'], ?_⟩, by rw [hm', Function.update_self]⟩
      rw [unpackWords_eq_iff_sb hw0]; intro i hi; unfold sb
      rw [hm', Function.update_of_ne (by generalize i / w = q; omega),
        Function.update_of_ne (by generalize i / w = q; omega)]
      exact hbits i hi

/-- Generalized `wrCode` spec for any `1 ≤ k ≤ 32` (`64 ≤ w`), preserving `Keep` and all addresses below `d`. -/
theorem wrK_detT (o B0 : Nat) (hb : BlockAt p o wrCode) (d P g k : Nat) (hw : 64 ≤ w)
    (hk : k ≤ 32) (hg : g < 2 ^ k) (hfd : Fits w (d + P / w + 1)) (hfP : Fits w P)
    (hB : d + P / w + 1 < B0) :
    DetB (spec := spec) w M p o 14
      (fun c => c.data.regs xW = w ∧ c.data.regs xD = d ∧ c.data.regs xP = P ∧
        c.data.regs u3 = g ∧ c.data.mem (d + P / w) < 2 ^ (P % w))
      (execs wrCode)
      (fun c c' => (c'.queries = c.queries ∧ c'.data.mem = memW w c.data.mem d P g ∧ Keep c c') ∧
        TouchedBelow B0 c c') 14 := by
  have hw0 : 0 < w := by omega
  have hR : P % w < w := Nat.mod_lt _ hw0
  have hg' : g < 2 ^ w := lt_of_lt_of_le hg (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdiv : Fits w (P / w) := fits_mono hfP (Nat.div_le_self _ _)
  have hfw : Fits w w := Nat.lt_two_pow_self
  exact detT_csym_mk hb (by dsimp only [wrCode]; csym_run)
    (fun c ⟨hW, hD, hP, hu3, hm0⟩ => by
      have hwf := wr_fits hw0 (P % w) g w (c.data.mem (d + P / w)) hR le_rfl hg' hm0
      csym_safe [hW, hD, hP, hu3]
      all_goals first
        | exact hwf.1 | exact lt_of_le_of_lt hwf.2.1 hg' | exact hwf.2.2.1
        | exact hwf.2.2.2.1 | exact hwf.2.2.2.2)
    (fun _ ⟨hW, hD, hP, _, _⟩ => by csym_touch [hW, hD, hP])
    fun c ⟨hW, hD, hP, hu3, _⟩ c' hq' hr hm =>
      ⟨hq', by rw [hm]; unfold memW Templates.BitStream.wrLo Templates.BitStream.wrHi; csym_eval [hW, hD, hP, hu3],
        csym_keep hr⟩

private theorem emitFieldK_detT (o k lenS B0 : Nat) (step : List (RAMInstr numRegs))
    (hb : BlockAt p o (wrCode ++ step)) (fp hp g : Nat) (m0 : Nat → Nat) (q0 : Nat)
    (bs chunk : List Bool) (hw : 64 ≤ w) (hk1 : 1 ≤ k) (hk32 : k ≤ 32) (hg : g < 2 ^ k)
    (hchunk_len : chunk.length = k)
    (hchunk_bits : ∀ t (ht : t < k), g.testBit t = chunk[t]'(by omega))
    (hfP : Fits w (bs.length + k)) (hfd : Fits w (hp + 17 + bs.length / w + 1))
    (hB : hp + 17 + bs.length / w + 1 < B0)
    (hS : DetB (spec := spec) w M p (o + 14) lenS (fun c => c.data.regs xP = bs.length) (execs step)
      (fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xP = bs.length + k ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i) ∧
        TouchedBelow B0 c c') lenS) :
    DetE spec w M p B0 o (14 + lenS)
      (fun c => AppendSt17 w fp hp m0 q0 bs c ∧ c.data.regs u3 = g)
      (fun c c' => AppendSt17 w fp hp m0 q0 (bs ++ chunk) c' ∧
        (∀ x, x < hp + 17 → c'.data.mem x = c.data.mem x) ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i)) (14 + lenS) := by
  have hw0 : 0 < w := by omega
  refine detTAt_intro fun c ⟨⟨hq0, hFp, hHp, hW0, hM0, hB0, hD0, hP0, hlow, hbits, hinv⟩, hu3⟩ => ?_
  refine sT (wrK_detT (spec := spec) (M := M) o B0 hb.left (hp + 17) bs.length g k hw
    hk32 hg hfd (fits_mono hfP (by omega)) hB) ⟨hW0, hD0, hP0, hu3, hinv⟩
    (fun c1 ⟨hq1, hm1, hK1⟩ => ?_) rfl (by omega) (by omega)
  refine sTe hS (by rw [hK1 xP (by decide)]; exact hP0) (fun c' ⟨hq2, hm2, hP2, hK2⟩ => ?_) rfl (by omega) (by omega)
  have hmem : c'.data.mem = memW w c.data.mem (hp + 17) bs.length g := hm2.trans hm1
  have hregs : ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i :=
    fun i hi hne => (hK2 i hi hne).trans (hK1 i hi)
  have hbelow : ∀ x, x < hp + 17 → c'.data.mem x = c.data.mem x := fun x hx => by
    rw [hmem, memW_other _ _ _ _ _ (by generalize bs.length / w = q; omega) (by generalize bs.length / w = q; omega)]
  refine ⟨⟨by rw [hq2, hq1, hq0],
    by rw [hregs regFp (by decide) (by decide), hFp], by rw [hregs regHp (by decide) (by decide), hHp],
    by rw [hregs xW (by decide) (by decide), hW0], by rw [hregs xMask (by decide) (by decide), hM0],
    by rw [hregs xB (by decide) (by decide), hB0], by rw [hregs xD (by decide) (by decide), hD0],
    by rw [hP2, List.length_append, hchunk_len],
    fun x hx => by rw [hbelow x (by omega)]; exact hlow x hx,
    fun i hi => by
      rw [List.length_append, hchunk_len] at hi
      by_cases hilt : i < bs.length
      · rw [hmem, sb_memW_lt hw0 _ _ _ _ _ hilt, hbits i hilt, List.getElem_append_left hilt]
      · obtain ⟨t, rfl⟩ : ∃ t, i = bs.length + t := ⟨i - bs.length, by omega⟩
        rw [hmem, sb_memW_field hw0 _ _ _ _ _ (by omega) hinv, hchunk_bits t (by omega),
          List.getElem_append_right (by omega)]; simp,
    by rw [hmem, List.length_append, hchunk_len]; exact memW_inv hw0 _ _ _ _ _ (by omega) hg hinv⟩,
    hbelow, hregs⟩

theorem emitField17_detT (o k B0 : Nat) (hb : BlockAt p o (emitField17Code k))
    (fp hp g : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs chunk : List Bool)
    (hw : 64 ≤ w) (hk1 : 1 ≤ k) (hk9 : k ≤ 9) (hg : g < 2 ^ k)
    (hchunk_len : chunk.length = k)
    (hchunk_bits : ∀ t (ht : t < k), g.testBit t = chunk[t]'(by omega))
    (hfP : Fits w (bs.length + k)) (hfd : Fits w (hp + 17 + bs.length / w + 1))
    (hB : hp + 17 + bs.length / w + 1 < B0) :
    ∃ f, DetB (spec := spec) w M p o 16
      (fun c => AppendSt17 w fp hp m0 q0 bs c ∧ c.data.regs u3 = g) f
      (fun c c' => (AppendSt17 w fp hp m0 q0 (bs ++ chunk) c' ∧
        (∀ x, x < hp + 17 → c'.data.mem x = c.data.mem x) ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i)) ∧
        TouchedBelow B0 c c') 16 :=
  emitFieldK_detT o k 2 B0 [.const u5 k, .bin .add xP xP u5] hb fp hp g m0 q0 bs chunk hw hk1
    (by omega) hg hchunk_len hchunk_bits hfP hfd hB
    (detT_csym_ns_mk hb.right (by csym_run) (fun _ hc => by csym_safe [hc]) (fun _ _ => by csym_touch [])
      (fun _ hc _ hq' hr hm => ⟨hq', hm, by csym_reg hr [hc], csym_keep11_ne hr xP⟩))

theorem emitBool17_detT (o B0 : Nat) (b : Bool)
    (hb : BlockAt p o (if b then emitTrue17Code else emitFalse17Code))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool)
    (hw : 64 ≤ w) (hfP : Fits w (bs.length + 1)) (hfd : Fits w (hp + 17 + bs.length / w + 1))
    (hB : hp + 17 + bs.length / w + 1 < B0) :
    ∃ g, DetB (spec := spec) w M p o 17 (AppendSt17 w fp hp m0 q0 bs) g
      (fun c c' => (AppendSt17 w fp hp m0 q0 (bs ++ [b]) c' ∧
        (∀ x, x < hp + 17 → c'.data.mem x = c.data.mem x) ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i)) ∧
        TouchedBelow B0 c c') 17 := by
  have hb' : BlockAt p o ([.const u3 b.toNat] ++ emitField17Code 1) := by
    cases b <;> simpa [emitTrue17Code, emitFalse17Code] using hb
  refine detTAt_intro fun c hA => ?_
  have hbFit : Fits w b.toNat := fits_64 hw (by cases b <;> decide)
  csym_step_ns 1 hb'.left [hbFit] => c0 hq0 hr0 hm0
  exact sTBe (emitField17_detT (spec := spec) (M := M) (o + 1) 1 B0 hb'.right fp hp
    b.toNat m0 q0 bs [b] hw le_rfl (by decide) (by cases b <;> decide) rfl
    (fun t ht => by match t, ht with | 0, _ => cases b <;> rfl | _ + 1, h => omega) hfP hfd hB)
    ⟨appendSt17_csym hA hq0 hr0 hm0, by csym_reg hr0 []⟩
    (fun _ ⟨hA', hm1, hK1⟩ => ⟨hA', fun x hx => (hm1 x hx).trans (congrFun hm0 x),
      fun i hi hne => (hK1 i hi hne).trans ((csym_keep hr0) i hi)⟩) rfl rfl le_rfl

theorem emitField32_detT (o B0 : Nat) (hb : BlockAt p o emitField32Code)
    (fp hp g : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs chunk : List Bool)
    (hw : 64 ≤ w) (hg : g < 2 ^ 32) (hchunk_len : chunk.length = 32)
    (hchunk_bits : ∀ t (ht : t < 32), g.testBit t = chunk[t]'(by omega))
    (hfP : Fits w (bs.length + 32)) (hfd : Fits w (hp + 17 + bs.length / w + 1))
    (hB : hp + 17 + bs.length / w + 1 < B0) :
    ∃ f, DetB (spec := spec) w M p o 19
      (fun c => AppendSt17 w fp hp m0 q0 bs c ∧ c.data.regs u3 = g) f
      (fun c c' => (AppendSt17 w fp hp m0 q0 (bs ++ chunk) c' ∧
        (∀ x, x < hp + 17 → c'.data.mem x = c.data.mem x) ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i)) ∧
        TouchedBelow B0 c c') 19 :=
  emitFieldK_detT o 32 5 B0 (const32 u5 ++ [.bin .add xP xP u5]) hb fp hp g m0 q0 bs chunk hw
    (by decide) le_rfl hg hchunk_len hchunk_bits hfP hfd hB
    (detT_csym_ns_mk (by simpa only [show wrCode.length = 14 from rfl] using hb.right :
        BlockAt p (o + 14) (const32 u5 ++ [.bin .add xP xP u5]))
      (by dsimp only [const32]; csym_run) (fun _ hc => by csym_safe [hc]) (fun _ _ => by csym_touch [])
      (fun _ hc _ hq' hr hm => ⟨hq', hm, by csym_reg hr [hc], csym_keep11_ne hr xP⟩))

/-- Generalized `k = k1 * k2` bit-field reader (`1 ≤ k ≤ 32`, `k1, k2 ≤ 15`, 27 instructions). -/
@[expose] def rdKCode (k1 k2 : Nat) : List (RAMInstr numRegs) :=
  [.bin .div u1 xS xW, .bin .mod u2 xS xW, .bin .add u1 xA u1, .load u3 u1,
   .bin .and u3 u3 xMask, .bin .shiftRight u3 u3 u2, .const u4 1, .bin .add u1 u1 u4,
   .load u1 u1, .const u4 k1, .const u5 k2, .bin .mul u4 u4 u5, .bin .add u5 u4 u2,
   .bin .sub u5 u5 xW, .const u4 1, .bin .shiftLeft u5 u4 u5, .bin .sub u5 u5 u4,
   .bin .and u1 u1 u5, .bin .sub u5 xW u2, .bin .shiftLeft u1 u1 u5, .bin .or u3 u3 u1,
   .const u5 k1, .const u1 k2, .bin .mul u5 u5 u1, .bin .shiftLeft u5 u4 u5,
   .bin .sub u5 u5 u4, .bin .and u3 u3 u5]

@[simp] theorem rdKCode_length (k1 k2 : Nat) : (rdKCode k1 k2).length = 27 := rfl

private theorem shl_mask_ltK {w r k x : Nat} (hr : r < w) (hk : k ≤ w) :
    (x &&& ((1 <<< (k + r - w)) - 1)) <<< (w - r) < 2 ^ w := by
  rw [show 1 <<< (k + r - w) = 2 ^ (k + r - w) by rw [Nat.shiftLeft_eq, Nat.one_mul],
    and_two_pow_sub_one, Nat.shiftLeft_eq]
  have hlt := Nat.mod_lt x (Nat.two_pow_pos (k + r - w))
  by_cases h : k + r ≤ w
  · rw [show k + r - w = 0 by omega, Nat.pow_zero, Nat.mod_one, Nat.zero_mul]; exact Nat.two_pow_pos w
  · calc x % 2 ^ (k + r - w) * 2 ^ (w - r) < 2 ^ (k + r - w) * 2 ^ (w - r) :=
          Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
      _ = 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hk

private theorem rdK_eq {w k : Nat} (hk : k ≤ w) (x0 x1 r : Nat) :
    (((x0 &&& (2 ^ w - 1)) >>> r) ||| ((x1 &&& ((1 <<< (k + r - w)) - 1)) <<< (w - r))) &&&
      ((1 <<< k) - 1) = rdVal w x0 x1 r k := by
  unfold rdVal
  rw [mask_shr hk, show 1 <<< (k + r - w) = 2 ^ (k + r - w) by rw [Nat.shiftLeft_eq, Nat.one_mul],
    show 1 <<< k = 2 ^ k by rw [Nat.shiftLeft_eq, Nat.one_mul]]

theorem rdK_detT (o k1 k2 B0 : Nat) (hb : BlockAt p o (rdKCode k1 k2)) (a S : Nat)
    (hw : 64 ≤ w) (hk1 : k1 ≤ 15) (hk2 : k2 ≤ 15) (hk : k1 * k2 ≤ 32)
    (hfa : Fits w (a + S / w + 1)) (hfS : Fits w S) (hB : a + S / w + 1 < B0) :
    DetB (spec := spec) w M p o 27
      (fun c => c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xA = a ∧ c.data.regs xS = S)
      (execs (rdKCode k1 k2))
      (fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1)) (S % w) (k1 * k2)) ∧
        TouchedBelow B0 c c') 27 := by
  have hr : S % w < w := Nat.mod_lt _ (by omega)
  have hfw : Fits w w := Nat.lt_two_pow_self
  have hkr : Fits w (k1 * k2 + S % w) := by
    have h := Nat.lt_two_pow_self (n := w - 1)
    have : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    unfold Fits; omega
  have h16 : Fits w (1 <<< (k1 * k2 + S % w - w)) := shift_one_lt (by omega)
  have h17 : Fits w (1 <<< (k1 * k2 + S % w - w) - 1) := fits_mono h16 (Nat.sub_le _ _)
  have h25 : Fits w (1 <<< (k1 * k2)) := shift_one_lt (by omega)
  have hSdiv : Fits w (S / w) := fits_mono hfS (Nat.div_le_self _ _)
  have hkw : k1 * k2 ≤ w := by omega
  have hshl : ∀ x, (x &&& (1 <<< (k1 * k2 + S % w - w) - 1)) <<< (w - S % w) < 2 ^ w := fun x => shl_mask_ltK hr hkw
  exact detT_csym_ns_mk hb (by dsimp only [rdKCode]; csym_run)
    (fun _ ⟨hW, hM, hA, hS⟩ => by
      csym_safe [hW, hM, hA, hS]
      all_goals first
        | exact fits_mono h25 (Nat.sub_le _ _) | exact and_two_pow_sub_one_lt le_rfl
        | exact lt_of_le_of_lt (Nat.shiftRight_le _ _) (and_two_pow_sub_one_lt le_rfl)
        | exact lt_of_le_of_lt Nat.and_le_right h17 | exact hshl _
        | exact Nat.or_lt_two_pow (lt_of_le_of_lt (Nat.shiftRight_le _ _) (and_two_pow_sub_one_lt le_rfl)) (hshl _)
        | exact lt_of_le_of_lt Nat.and_le_left
            (Nat.or_lt_two_pow (lt_of_le_of_lt (Nat.shiftRight_le _ _) (and_two_pow_sub_one_lt le_rfl)) (hshl _)))
    (fun _ ⟨hW, _, hA, hS⟩ => by csym_touch [hW, hA, hS])
    fun c ⟨hW, hM, hA, hS⟩ c' hq' hr' hm' =>
      ⟨hq', hm', csym_keep hr', by csym_reg hr' [hW, hM, hA, hS]; exact rdK_eq hkw _ _ _⟩

end BaseBlocks

/-! ## 4. LEB128 length helpers (`lebLenCode`, `u32FldLenCode`, `i32FldLenCode`) -/

section Scanners

@[expose] def lebLenBody : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .add u3 u3 u4, .const u2 7, .bin .shiftRight xA xA u2]
@[expose] def lebLenLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq xA u1) (oL + 4 + 2) :: (lebLenBody ++ ([.jump oL] : RIs))
@[expose] def lebLenCode (o : Nat) : List (RAMInstr numRegs) :=
  ([.const u3 1, .const u1 0, .const u2 7, .bin .shiftRight xA xA u2] : RIs) ++ lebLenLoop (o + 4)
@[expose] def u32FldLenCode (o : Nat) : List (RAMInstr numRegs) :=
  ([.const u1 0] : RIs) ++ iteCode (.eq xA u1) (lebLenCode (o + 2) ++ ([.const u4 1, .bin .add u3 u3 u4] : RIs)) [.const u3 0] (o + 1)
@[expose] def sext32XACode : List (RAMInstr numRegs) :=
  [.const u4 4, .const u5 8, .bin .mul u4 u4 u5, .const u1 1, .bin .sub u3 u4 u1,
   .bin .shiftRight u2 xA u3, .bin .shiftLeft u5 u1 u4, .bin .sub u5 u5 u1,
   .bin .mul u2 u2 u5, .bin .shiftLeft u2 u2 u4, .bin .add xA xA u2]
@[expose] def i32FldLenCode (o : Nat) : List (RAMInstr numRegs) :=
  ([.const u1 0] : RIs) ++
    iteCode (.eq xA u1) (sext32XACode ++ lebLenCode (o + 13) ++ ([.const u4 1, .bin .add u3 u3 u4] : RIs)) [.const u3 0] (o + 1)

@[simp] theorem lebLenBody_length : lebLenBody.length = 4 := rfl
@[simp] theorem lebLenLoop_length (oL : Nat) : (lebLenLoop oL).length = 6 := rfl
@[simp] theorem lebLenCode_length (o : Nat) : (lebLenCode o).length = 10 := rfl
@[simp] theorem u32FldLenCode_length (o : Nat) : (u32FldLenCode o).length = 16 := rfl
@[simp] theorem sext32XACode_length : sext32XACode.length = 11 := rfl
@[simp] theorem i32FldLenCode_length (o : Nat) : (i32FldLenCode o).length = 27 := rfl

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem leb_div_lt (m : Nat) : m / 128 ^ (lebLen m - 1) < 128 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm128 : m < 128
    · rw [show lebLen m = 1 by unfold lebLen; rw [leb_lt128 hm128]; rfl]; simpa
    · rw [lebLen_step (by omega), show lebLen (m / 128) + 1 - 1 = (lebLen (m / 128) - 1) + 1 by
        have := lebLen_pos (m / 128); omega, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih (m / 128) (Nat.div_lt_self (by omega) (by decide))

theorem lebLen_detT (o B0 : Nat) (hb : BlockAt p o (lebLenCode o))
    (n : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat)
    (hw : 64 ≤ w) (hn : n < 2 ^ 64) :
    ∃ g, DetB (spec := spec) w M p o 10
      (fun c => c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xA = n ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i)) g
      (fun c c' => (c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs u3 = lebLen n ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i)) ∧
        TouchedBelow B0 c c') 65 := by
  set L := lebLen n - 1
  have hL_le : L ≤ 9 := by have := lebLen_u64 hn; omega
  have hdiv_pow : ∀ j, j < L → 1 ≤ (n / 128) / 128 ^ j := fun j hj => by
    by_contra h0
    have hz : n / (128 * 128 ^ j) = 0 := by rw [← Nat.div_div_eq_div_mul, Nat.eq_zero_of_not_pos h0]
    have := lebLen_pow (j + 1) n (by omega) (by
      have hd := Nat.div_add_mod n (128 * 128 ^ j)
      have hm := Nat.mod_lt n (show 0 < 128 * 128 ^ j by positivity)
      rw [hz, Nat.mul_zero, Nat.zero_add] at hd; rw [Nat.pow_succ']; omega)
    omega
  have hdiv_end : (n / 128) / 128 ^ L = 0 := by
    rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt (leb_div_lt n)
  let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
    k ≤ L ∧ c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs u1 = 0 ∧ c.data.regs u3 = 1 + (L - k) ∧
    c.data.regs xA = (n / 128) / 128 ^ (L - k) ∧ ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i
  obtain ⟨hbr, hbB, hj⟩ := loopParts 4 hb.right
  refine detTAt_intro fun c0 ⟨hq0, hm0, hxA0, hrs0⟩ => ?_
  have hshr0 : n >>> 7 = n / 128 := Nat.shiftRight_eq_div_pow n 7
  csym_step_ns 4 hb.left [hxA0, hshr0] => c1 hq1 hr1 hm1
  have hI0 : Inv L c1 := ⟨le_rfl, hq1.trans hq0, hm1.trans hm0, by csym_reg hr1 [], by csym_reg hr1 []; omega,
    by csym_reg hr1 [hxA0, hshr0]; simp,
    fun i hi hne => ((csym_keep11_ne hr1 xA) i hi hne).trans (hrs0 i hi hne)⟩
  refine detTAt_while (.eq xA u1) Inv (fun k => k) (fun k => 6 * k + 1) hbr hj (fun _ _ _ h => h) L hI0
    (fun k hk => ⟨by omega, fun c _ ⟨_, _, _, hu1, _, hxA', _⟩ => by
      subst hk; simp only [Nat.sub_zero, hdiv_end] at hxA'; simp [condHolds, hxA', hu1]⟩)
    (fun k hk => ⟨fun c _ ⟨hkle, _, _, hu1, _, hxA', _⟩ => by
        have := hdiv_pow (L - k) (by omega)
        simp [condHolds, hxA', hu1, show (n / 128) / 128 ^ (L - k) ≠ 0 by omega],
      k - 1, 4, by omega, by omega, fun c ⟨hkle, hq, hm, hu1, hu3, hxA', hrs⟩ => by
        have hxA_lt : (n / 128) / 128 ^ (L - k) < 2 ^ 64 :=
          lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt (Nat.div_le_self _ _) hn)
        have hshr : ((n / 128) / 128 ^ (L - k)) >>> 7 = (n / 128) / 128 ^ (L - (k - 1)) := by
          rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 7 = 128 by norm_num, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
          congr 2; omega
        csym_end_ns hbB [lebLenBody] [hu3, hxA', hshr] => c' hq' hr' hm'
        exact ⟨by omega, hq'.trans hq, hm'.trans hm, (csym_reg_keep hr' u1).trans hu1,
          by csym_reg hr' [hu3]; omega, by csym_reg hr' [hxA', hshr],
          fun i hi hne => ((csym_keep11_ne hr' xA) i hi hne).trans (hrs i hi hne)⟩⟩)
    (fun _ _ hk_end ⟨_, hq1, hm1, _, hu3, _, hrs1⟩ => by
      subst hk_end; exact detTAt_done ⟨hq1, hm1, by have := lebLen_pos n; rw [hu3]; omega, hrs1⟩)
    (by omega) (by omega)

theorem sext32XA_detT (o B0 : Nat) (hb : BlockAt p o sext32XACode)
    (u : Nat) (hw : 64 ≤ w) (hu : u < 2 ^ 32) :
    DetB (spec := spec) w M p o 11 (fun c => c.data.regs xA = u) (execs sext32XACode)
      (fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xA = sext32 u ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) ∧
        TouchedBelow B0 c c') 11 := by
  have hsh : u >>> 31 ≤ 1 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hm1 : (u >>> 31) * (1 <<< 32 - 1) < 2 ^ 64 := by rw [shl_32]; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hsh) (by decide)
  have hm2 : ((u >>> 31) * (1 <<< 32 - 1)) <<< 32 < 2 ^ 64 := by
    rw [shl_32, Nat.shiftLeft_eq]; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsh)) (by decide)
  have hsum : u + ((u >>> 31) * (1 <<< 32 - 1)) <<< 32 < 2 ^ 64 := by rw [shl_32, sext32_eval hu]; exact sext32_lt hu
  exact detT_csym_ns_mk hb (by dsimp only [sext32XACode]; csym_run)
    (fun _ hc => by csym_safe [hc]) (fun _ _ => by csym_touch [])
    fun _ hc _ hq' hr hm => ⟨hq', hm, by csym_reg hr [hc, Nat.reduceMul, Nat.reduceSub, shl_32, sext32_eval hu],
      csym_keep11_ne hr xA⟩

private theorem fldLenIte_detT (o L tB B0 : Nat) (armE : List (RAMInstr numRegs))
    (hb : BlockAt p o ([.const u1 0] ++ iteCode (.eq xA u1) armE [.const u3 0] (o + 1)))
    (u out : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat) (hw : 64 ≤ w)
    (hL : armE.length + 4 = L) (hz : u = 0 → out = 0)
    (hNZ : u ≠ 0 → BlockAt p (o + 2) armE →
      DetE spec w M p B0 (o + 2) armE.length
        (fun c => c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xA = u ∧
          (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i))
        (fun _ c' => c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs u3 = out ∧
          (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i)) (tB - 3))
    (ht : 4 ≤ tB) :
    DetE spec w M p B0 o L
      (fun c => c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xA = u ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i))
      (fun _ c' => c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs u3 = out ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i)) tB := by
  refine detTAt_intro fun c0 ⟨hq, hm, hxA, hrs⟩ => ?_
  csym_step_ns 1 hb.left [] => c1 hq1 hr1 hm1
  have hxA1 : c1.data.regs xA = u := (csym_reg_keep hr1 xA).trans hxA
  have hrs1 := fun i hi hne => ((csym_keep hr1) i hi).trans (hrs i hi hne)
  have hbI : BlockAt p (o + 1) (iteCode (.eq xA u1) armE [.const u3 0] (o + 1)) := hb.right
  refine detTAt_ite_cases (u = 0) hbI (by simp [condHolds, hxA1, show c1.data.regs u1 = 0 by csym_reg hr1 []])
    (fun hu0 hbT => by
      dsimp only [List.length_singleton]
      csym_end_ns hbT [] => c2 hq2 hr2 hm2
      exact ⟨hq2.trans (hq1.trans hq), hm2.trans (hm1.trans hm), by rw [hz hu0]; csym_reg hr2 [],
        fun i hi hne => ((csym_keep hr2) i hi).trans (hrs1 i hi hne)⟩)
    (fun hu0 hbE => sTBe (hNZ hu0 (by simpa only [Nat.add_assoc] using hbE))
      ⟨hq1.trans hq, hm1.trans hm, hxA1, hrs1⟩ (fun _ h => h) (by omega) rfl (by omega))
    rfl (by simp; omega) (by omega)

private theorem incU3_endT {o o1 n L B0 T : Nat} (hb : BlockAt p o1 [.const u4 1, .bin .add u3 u3 u4])
    {m0 : Nat → Nat} {rs : Fin numRegs → Nat} {q0 : Nat} {c : RAMCfg numRegs}
    (hw : 64 ≤ w) (hn : n < 20) (hc : c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs u3 = n ∧
      ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i)
    (ho : o1 = o := by simp; try omega) (hL : 2 = L := by simp; try omega) (hT : 2 ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c
      (fun c' => c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs u3 = 1 + n ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i) T B0 := by
  subst ho; subst hL; obtain ⟨hq, hm, hu3, hrs⟩ := hc
  csym_end_ns hb [hu3] => c' hq' hr' hm'
  exact ⟨hq'.trans hq, hm'.trans hm, by csym_reg hr' [hu3]; omega,
    fun i hi hne => ((csym_keep hr') i hi).trans (hrs i hi hne)⟩

theorem u32FldLen_detT (o B0 : Nat) (hb : BlockAt p o (u32FldLenCode o))
    (u : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat)
    (hw : 64 ≤ w) (hu : u < 2 ^ 32) :
    ∃ g, DetB (spec := spec) w M p o 16
      (fun c => c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xA = u ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i)) g
      (fun c c' => (c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs u3 = u32FldLen u ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i)) ∧
        TouchedBelow B0 c c') 75 :=
  fldLenIte_detT o 16 75 B0 _ hb u (u32FldLen u) m0 rs q0 hw rfl (fun h => by simp [u32FldLen, h])
    (fun hu0 hbE => detTAt_intro fun c0 hc0 =>
      sTB (lebLen_detT (spec := spec) (M := M) (o + 2) B0 hbE.left u m0 rs q0 hw
        (lt_trans hu (by decide))) hc0
        (fun _ hc1 => by
          simpa only [u32FldLen, hu0, ↓reduceIte] using
            incU3_endT (spec := spec) (M := M) (B0 := B0) hbE.right hw (by have := lebLen_u32 hu; omega) hc1)
        rfl (by simp) (by omega)) (by decide)

theorem i32FldLen_detT (o B0 : Nat) (hb : BlockAt p o (i32FldLenCode o))
    (u : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat)
    (hw : 64 ≤ w) (hu : u < 2 ^ 32) :
    ∃ g, DetB (spec := spec) w M p o 27
      (fun c => c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xA = u ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i)) g
      (fun c c' => (c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs u3 = i32FldLen u ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i)) ∧
        TouchedBelow B0 c c') 90 :=
  fldLenIte_detT o 27 90 B0 _ hb u (i32FldLen u) m0 rs q0 hw rfl (fun h => by simp [i32FldLen, h])
    (fun hu0 hbE => detTAt_intro fun c0 ⟨hq, hm, hxA, hrs⟩ =>
      sT (sext32XA_detT (spec := spec) (M := M) (o + 2) B0 hbE.left.left u hw hu) hxA
        (fun _ ⟨hq1, hm1, hxA1, hK1⟩ =>
          sTB (lebLen_detT (spec := spec) (M := M) (o + 13) B0 hbE.left.right (sext32 u) m0 rs q0 hw (sext32_lt hu))
            ⟨hq1.trans hq, hm1.trans hm, hxA1, fun i hi hne => (hK1 i hi hne).trans (hrs i hi hne)⟩
            (fun _ hc2 => by
              simpa only [i32FldLen, hu0, ↓reduceIte] using
                incU3_endT (spec := spec) (M := M) (B0 := B0) hbE.right hw (by have := lebLen_u64 (sext32_lt hu); omega) hc2)
            rfl (by simp) (by omega))
        rfl (by simp) (by omega)) (by decide)

end Scanners

/-! ## 5. Clamped `RecOutSt` emitters (`emitCByteReg`, `emitCLit`, `emitCVar`, `emitCU32Fld`,
`emitCI32Fld`, `emitCRaw32`, `emitCFramedBytes`, `emitCPad`) -/

section ClampedEmitters

@[expose] def emitCByteWriteArm : List (RAMInstr numRegs) :=
  ([.const u4 1, .bin .sub u1 u1 u4, .store regHp u1, .bin .add u3 xE xE, .bin .add u3 u3 u4] : RIs) ++ emitField17Code 9
@[expose] def emitCByteReg (o : Nat) : List (RAMInstr numRegs) :=
  ([.load u1 regHp, .const u4 0] : RIs) ++ iteCode (.eq u1 u4) emitCByteWriteArm [] (o + 2)
@[expose] def emitCLit (b : BitVec 8) (o : Nat) : List (RAMInstr numRegs) := constByte xE b ++ emitCByteReg (o + 5)
@[expose] def emitCLit2 (b1 b2 : BitVec 8) (o : Nat) : List (RAMInstr numRegs) := emitCLit b1 o ++ emitCLit b2 (o + 30)
@[expose] def emitCLit3 (b1 b2 b3 : BitVec 8) (o : Nat) : List (RAMInstr numRegs) := emitCLit b1 o ++ emitCLit2 b2 b3 (o + 30)
@[expose] def emitCLit4 (b1 b2 b3 b4 : BitVec 8) (o : Nat) : List (RAMInstr numRegs) := emitCLit2 b1 b2 o ++ emitCLit2 b3 b4 (o + 60)
@[expose] def emitCVarStep : List (RAMInstr numRegs) :=
  [.const u1 8, .const u2 8, .bin .mul u1 u1 u2, .bin .add u1 u1 u1, .bin .mod xE xA u1, .bin .div xA xA u1,
   .const u5 1, .bin .sub u2 u5 xA, .bin .sub u2 u5 u2, .bin .mul u2 u2 u1, .bin .add xE xE u2, .copy xF xA]
@[expose] def emitCVarBody (oB : Nat) : List (RAMInstr numRegs) := emitCVarStep ++ emitCByteReg (oB + 12) ++ ([.const u4 0] : RIs)
@[expose] def emitCVarLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq xF u4) (oL + 38 + 2) :: (emitCVarBody (oL + 1) ++ ([.jump oL] : RIs))
@[expose] def emitCVar (o : Nat) : List (RAMInstr numRegs) := ([.const xF 1, .const u4 0] : RIs) ++ emitCVarLoop (o + 2)
@[expose] def emitCU32Fld (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  ([.const u1 0] : RIs) ++ iteCode (.eq xA u1) (([.copy xF xA] : RIs) ++ emitCLit tag (o + 3) ++ ([.copy xA xF] : RIs) ++ emitCVar (o + 34)) [] (o + 1)
@[expose] def emitCI32Fld (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  ([.const u1 0] : RIs) ++ iteCode (.eq xA u1) (sext32XACode ++ ([.copy xF xA] : RIs) ++ emitCLit tag (o + 14) ++ ([.copy xA xF] : RIs) ++ emitCVar (o + 45)) [] (o + 1)
@[expose] def emitCRaw32Body (oB : Nat) : List (RAMInstr numRegs) :=
  rdKCode 8 1 ++ ([.copy xE u3] : RIs) ++ emitCByteReg (oB + 28) ++
    ([.const u4 8, .bin .add xS xS u4, .const u4 1, .bin .sub xF xF u4, .const u4 0] : RIs)
@[expose] def emitCRaw32Loop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq xF u4) (oL + 58 + 2) :: (emitCRaw32Body (oL + 1) ++ ([.jump oL] : RIs))
@[expose] def emitCRaw32 (o : Nat) : List (RAMInstr numRegs) := const32 xF ++ ([.const u4 0] : RIs) ++ emitCRaw32Loop (o + 5)
@[expose] def emitCFramedPrep : List (RAMInstr numRegs) :=
  [.load u1 regHp, .bin .sub u2 u1 xF, .bin .sub u3 u1 u2, .bin .sub u1 u1 u3, .store regHp u1,
   .const u4 9, .bin .mul u3 u3 u4, .bin .add xE xS u3]
@[expose] def emitCFramedBytes (o : Nat) : List (RAMInstr numRegs) := emitCFramedPrep ++ copyLoop (o + 8)
@[expose] def emitCPadBody (oB : Nat) : List (RAMInstr numRegs) :=
  ([.load u2 xA, .const u4 1, .bin .sub u2 u2 u4] : RIs) ++
    iteCode (.lt xS u2) [.const xE 0]
      (([.bin .add xA xA u4] : RIs) ++ rdCode ++ ([.bin .sub xA xA u4, .const u4 1, .bin .shiftRight xE u3 u4, .const u4 9, .bin .add xS xS u4] : RIs))
      (oB + 3) ++
    emitCByteReg (oB + 31) ++ ([.const u4 1, .bin .sub xF xF u4, .const u4 0] : RIs)
@[expose] def emitCPadLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq xF u4) (oL + 59 + 2) :: (emitCPadBody (oL + 1) ++ ([.jump oL] : RIs))
@[expose] def emitCPad (k1 k2 o : Nat) : List (RAMInstr numRegs) :=
  ([.copy xA u1, .const xS 0, .const xF k1, .const u5 k2, .bin .mul xF xF u5, .const u4 0] : RIs) ++ emitCPadLoop (o + 6)

@[simp] theorem emitCByteWriteArm_length : emitCByteWriteArm.length = 21 := rfl
@[simp] theorem emitCByteReg_length (o : Nat) : (emitCByteReg o).length = 25 := rfl
@[simp] theorem emitCLit_length (b : BitVec 8) (o : Nat) : (emitCLit b o).length = 30 := rfl
@[simp] theorem emitCVarStep_length : emitCVarStep.length = 12 := rfl
@[simp] theorem emitCVar_length (o : Nat) : (emitCVar o).length = 42 := rfl
@[simp] theorem emitCRaw32_length (o : Nat) : (emitCRaw32 o).length = 65 := rfl
@[simp] theorem emitCFramedPrep_length : emitCFramedPrep.length = 8 := rfl
@[simp] theorem emitCFramedBytes_length (o : Nat) : (emitCFramedBytes o).length = 46 := rfl
@[simp] theorem emitCPad_length (k1 k2 o : Nat) : (emitCPad k1 k2 o).length = 67 := rfl

end ClampedEmitters

/-! ## 6. Stage-(c) raw bit-stream copiers (`copyRaw256Code`, `copyNatCode`) and `SmallP` -/

section StageCCopiers

@[expose] def copyRaw256Body : List (RAMInstr numRegs) :=
  rdKCode 4 8 ++ (emitField32Code ++ (const32 u5 ++ ([.bin .add xS xS u5, .const u4 1, .bin .sub xF xF u4, .const u4 0] : RIs)))
@[expose] def copyRaw256Loop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq xF u4) (oL + 54 + 2) :: (copyRaw256Body ++ ([.jump oL] : RIs))
@[expose] def copyRaw256Code (o : Nat) : List (RAMInstr numRegs) := ([.const xF 8, .const u4 0] : RIs) ++ copyRaw256Loop (o + 2)
@[expose] def natMask16 : Nat := 0x55555555
@[expose] def loadNatMask16 : List (RAMInstr numRegs) :=
  [.const xF 5, .const u5 4, .bin .shiftLeft u1 xF u5, .bin .add xF xF u1,
   .const u5 8, .bin .shiftLeft u1 xF u5, .bin .add xF xF u1,
   .bin .add u5 u5 u5, .bin .shiftLeft u1 xF u5, .bin .add xF xF u1]
@[expose] def copyNatPre : List (RAMInstr numRegs) := loadNatMask16 ++ (rdKCode 4 8 ++ ([.bin .and u2 u3 xF] : RIs))
@[expose] def copyNatFastBody : List (RAMInstr numRegs) :=
  emitField32Code ++ (const32 u5 ++ (([.bin .add xS xS u5] : RIs) ++ (rdKCode 4 8 ++ ([.bin .and u2 u3 xF] : RIs))))
@[expose] def copyNatFastLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.lt u2 xF) (oL + 52 + 2) :: (copyNatFastBody ++ ([.jump oL] : RIs))
@[expose] def copyNatTailProbe : List (RAMInstr numRegs) := rdKCode 2 1 ++ ([.const u4 0] : RIs)
@[expose] def copyNatTailBody : List (RAMInstr numRegs) := emitField17Code 2 ++ (([.const u4 2, .bin .add xS xS u4] : RIs) ++ copyNatTailProbe)
@[expose] def copyNatTailLoop (oT : Nat) : List (RAMInstr numRegs) := .branch (.eq u3 u4) (oT + 46 + 2) :: (copyNatTailBody ++ ([.jump oT] : RIs))
@[expose] def copyNatCode (o : Nat) : List (RAMInstr numRegs) :=
  copyNatPre ++ (copyNatFastLoop (o + 38) ++ (copyNatTailProbe ++
    (copyNatTailLoop (o + 120) ++ (([.const u3 0] : RIs) ++ (emitField17Code 2 ++ ([.const u4 2, .bin .add xS xS u4] : RIs))))))

@[simp] theorem copyRaw256Code_length (o : Nat) : (copyRaw256Code o).length = 58 := rfl
@[simp] theorem copyNatPre_length : copyNatPre.length = 38 := rfl
@[simp] theorem copyNatFastLoop_length (oL : Nat) : (copyNatFastLoop oL).length = 54 := rfl
@[simp] theorem copyNatTailProbe_length : copyNatTailProbe.length = 28 := rfl
@[simp] theorem copyNatTailLoop_length (oT : Nat) : (copyNatTailLoop oT).length = 48 := rfl
@[simp] theorem copyNatCode_length (o : Nat) : (copyNatCode o).length = 187 := by
  simp only [copyNatCode, List.length_append, List.length_cons, List.length_nil, copyNatPre_length,
    copyNatFastLoop_length, copyNatTailProbe_length, copyNatTailLoop_length, emitField17Code_length]

/-! ### `SmallP N` lemmas (zero wide bits at `15 ≤ N`, `w ≤ N`) -/

section SmallPLemmas

theorem sp_ite {N : Nat} {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o : Nat}
    (he : SmallP N e) (ht : SmallP N t) (ho : o + (e.length + 2 + t.length) ≤ N) :
    SmallP N (iteCode cnd e t o) := smallP_iteCode cnd e t o he ht ho
theorem sp_wrCode {N : Nat} (hN : 15 ≤ N) : SmallP N wrCode := by ram_smallp [wrCode]
theorem sp_rdCode {N : Nat} (hN : 15 ≤ N) : SmallP N rdCode := by ram_smallp [rdCode]
theorem sp_lebLen {N o : Nat} (hN : 15 ≤ N) (ho : o + 10 ≤ N) : SmallP N (lebLenCode o) := by
  ram_smallp [lebLenCode, lebLenLoop, lebLenBody]
theorem sp_app {N : Nat} {a b : List (RAMInstr numRegs)} (ha : SmallP N a) (hb : SmallP N b) :
    SmallP N (a ++ b) := smallP_append.mpr ⟨ha, hb⟩
theorem sp_loop {N o t : Nat} {cnd : RAMCond numRegs} {body : List (RAMInstr numRegs)}
    (hB : SmallP N body) (ho : o ≤ N) (ht : t ≤ N) : SmallP N (.branch cnd t :: (body ++ [.jump o])) :=
  ⟨by simp only [CodeSizeCompile.SmallF]; exact ht,
   smallP_append.mpr ⟨hB, by simp only [SmallP, CodeSizeCompile.SmallF, and_true]; exact ho⟩⟩
theorem sp_constByte {N : Nat} (hN : 15 ≤ N) (r : Fin numRegs) (b : BitVec 8) : SmallP N (constByte r b) := by
  unfold constByte; simp only [SmallP, CodeSizeCompile.SmallF, and_true, true_and]; have := b.isLt; omega
theorem sp_rdK {N k1 k2 : Nat} (hN : 15 ≤ N) (h1 : k1 ≤ 15) (h2 : k2 ≤ 15) : SmallP N (rdKCode k1 k2) := by
  ram_smallp [rdKCode]
theorem sp_u32FldLen {N o : Nat} (hN : 15 ≤ N) (ho : o + 16 ≤ N) : SmallP N (u32FldLenCode o) := by
  ram_smallp [u32FldLenCode, iteCode, lebLenCode, lebLenLoop, lebLenBody]
theorem sp_sext32XA {N : Nat} (hN : 15 ≤ N) : SmallP N sext32XACode := by ram_smallp [sext32XACode]
theorem sp_i32FldLen {N o : Nat} (hN : 15 ≤ N) (ho : o + 27 ≤ N) : SmallP N (i32FldLenCode o) := by
  ram_smallp [i32FldLenCode, iteCode, sext32XACode, lebLenCode, lebLenLoop, lebLenBody]
theorem sp_emitField17 {N k : Nat} (hN : 15 ≤ N) (hk : k ≤ 15) : SmallP N (emitField17Code k) := by
  ram_smallp [emitField17Code, wrCode]
theorem sp_emitCByteReg {N o : Nat} (hN : 15 ≤ N) (ho : o + 25 ≤ N) : SmallP N (emitCByteReg o) := by
  ram_smallp [emitCByteReg, iteCode, emitCByteWriteArm, emitField17Code, wrCode]
theorem sp_emitCRaw32 {N o : Nat} (hN : 15 ≤ N) (ho : o + 65 ≤ N) : SmallP N (emitCRaw32 o) := by
  ram_smallp [emitCRaw32, emitCRaw32Loop, emitCRaw32Body, const32, rdKCode, emitCByteReg, iteCode, emitCByteWriteArm, emitField17Code, wrCode]
theorem sp_emitCFramedBytes {N o : Nat} (hN : 15 ≤ N) (ho : o + 46 ≤ N) : SmallP N (emitCFramedBytes o) := by
  ram_smallp [emitCFramedBytes, emitCFramedPrep, copyLoop, Templates.BitCopy.bodyCode, rdCode, wrCode, Templates.BitCopy.stepCode]
theorem sp_emitCPad {N k1 k2 o : Nat} (hN : 15 ≤ N) (h1 : k1 ≤ N) (h2 : k2 ≤ N) (ho : o + 67 ≤ N) : SmallP N (emitCPad k1 k2 o) := by
  ram_smallp [emitCPad, emitCPadLoop, emitCPadBody, iteCode, rdCode, emitCByteReg, emitCByteWriteArm, emitField17Code, wrCode]
theorem sp_copyRaw256 {N o : Nat} (hN : 15 ≤ N) (ho : o + 58 ≤ N) : SmallP N (copyRaw256Code o) := by
  ram_smallp [copyRaw256Code, copyRaw256Loop, copyRaw256Body, rdKCode, emitField32Code, wrCode, const32]
theorem sp_copyNat {N o : Nat} (hN : 15 ≤ N) (ho : o + 187 ≤ N) : SmallP N (copyNatCode o) := by
  unfold copyNatCode copyNatPre copyNatFastLoop copyNatFastBody copyNatTailLoop copyNatTailBody
  have hP : SmallP N copyNatTailProbe := by ram_smallp [copyNatTailProbe, rdKCode]
  have hF32 : SmallP N emitField32Code := by ram_smallp [emitField32Code, wrCode, const32]
  exact sp_app (sp_app (by ram_smallp [loadNatMask16]) (sp_app (sp_rdK hN (by decide) (by decide)) (by ram_smallp)))
    (sp_app (sp_loop (sp_app hF32 (sp_app (by ram_smallp [const32])
        (sp_app (by ram_smallp) (sp_app (sp_rdK hN (by decide) (by decide)) (by ram_smallp))))) (by omega) (by omega))
      (sp_app hP (sp_app (sp_loop (sp_app (sp_emitField17 hN (by decide)) (sp_app (by ram_smallp) hP)) (by omega) (by omega))
        (sp_app (by ram_smallp) (sp_app (sp_emitField17 hN (by decide)) (by ram_smallp))))))

end SmallPLemmas

end StageCCopiers
end Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord
