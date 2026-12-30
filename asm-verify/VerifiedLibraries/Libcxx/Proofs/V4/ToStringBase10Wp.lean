/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.Libcxx.Generated.Base10U32Decomp
public import VerifiedLibraries.Libcxx.Proofs.Pure.DecimalFormat

import ProofLib.Core.BV.Solve
import ProofLib.Arm64.Sep.Tactics

/-!
# ProofLib V5 Tier-1 (`BufReaches`) Body WP Proof for `std::__1::__itoa::__base_10_u32`

Proves the complete V5 Tier-1 (`BufReaches` + `arm64WpPromotedBlock`) body theorem
`base10U32_promoted_wp` for `base10U32_l1` (`std_1_itoa_base_10_u32Atom`, 237 insns, leaf,
`stackNeed = 0`, 10 loop-free digit-count branches over the 200-byte `.rodata` lookup table
`std_1_itoa_digits_base_10Atom`), using `Mem2RegPlan.empty` and a pure `BufMem` state with zero
separation logic inside the 10 digit-formatting blocks.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Generated.Base10U32Decomp

/-! ## 1. Rodata Digit Table Correspondence -/

public section

/-- The carved `.rodata` atom `std_1_itoa_digits_base_10Atom` equals `Pure.digitsBase10Table`. -/
theorem digits_base_10_bytes_eq :
    std_1_itoa_digits_base_10Atom.bytes = digitsBase10Table := by
  decide

/-- Length of `std_1_itoa_digits_base_10Atom.bytes` equals its declared `size` (`200`). -/
theorem digits_base_10_bytes_len :
    std_1_itoa_digits_base_10Atom.bytes.length = std_1_itoa_digits_base_10Atom.size := by
  rw [digits_base_10_bytes_eq]
  exact digitsBase10Table_length

/-- 2-byte slice at offset `2 * i` (`i < 100`) in `std_1_itoa_digits_base_10Atom.bytes`. -/
theorem digits_base_10_slice (i : Nat) (hi : i < 100) :
    (std_1_itoa_digits_base_10Atom.bytes.drop (2 * i)).take 2 = twoDigitBytes i := by
  rw [digits_base_10_bytes_eq]
  exact digitsBase10Table_slice i hi

/-- Little-endian 16-bit word at offset `2 * d` (`d < 100`) in `std_1_itoa_digits_base_10Atom.bytes`. -/
theorem digits_base_10_word16 (d : Nat) (hd : d < 100) :
    AsmCore.word16OfBytesLE std_1_itoa_digits_base_10Atom.bytes (2 * d) = twoDigitU16 d := by
  have h : ∀ j : Fin 100,
      AsmCore.word16OfBytesLE digitsBase10Table (2 * j.val) = twoDigitU16 j.val := by
    decide +kernel
  rw [digits_base_10_bytes_eq]
  exact h ⟨d, hd⟩

end -- public section

/-! ## 2. Pure `BufReaches` Stepping & Final-Buffer Joining Helpers -/

private theorem digits_base_10_len_200 :
    std_1_itoa_digits_base_10Atom.bytes.length = 200 := by
  rw [digits_base_10_bytes_eq]
  exact digitsBase10Table_length

private theorem bv8_trunc64_zext32 (x : BitVec 32) : (x.zeroExtend 64).truncate 8 = x.truncate 8 := by bv_omega

private def base10Stop (dst : BitVec 64) (val : BitVec 32) : StepOutcome → BufMem → Prop :=
  fun out m' =>
    (∃ nrs, out = .ret [.int .w64 (dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)] nrs) ∧
    (interpBufMem arm64V4Arch.logic m' ⊢
      ptsTo dst .full (decimalBytesNat val.toNat) ∗
      ptsToUninit (dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
        (10 - (decimalBytesNat val.toNat).length))

private abbrev base10Pfn : PromotedFn := promoteFn base10U32_l1 Mem2RegPlan.empty

private abbrev digitsCell (tblAddr : BitVec 64) : BufCell :=
  .init tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes

private def chunkCells (base : BitVec 64) : List (List (BitVec 8)) → BufMem
  | [] => []
  | c :: cs => .init base .full c :: chunkCells (base + BitVec.ofNat 64 c.length) cs

private theorem chunkCells_length (base : BitVec 64) (cs : List (List (BitVec 8))) :
    (chunkCells base cs).length = cs.length := by
  induction cs generalizing base with
  | nil => rfl
  | cons c cs ih => simp [chunkCells, ih]

private theorem chunkCells_append_singleton (base : BitVec 64) (cs : List (List (BitVec 8)))
    (seg : List (BitVec 8)) :
    chunkCells base (cs ++ [seg]) =
      chunkCells base cs ++ [.init (base + BitVec.ofNat 64 cs.flatten.length) .full seg] := by
  induction cs generalizing base with
  | nil => simp [chunkCells]
  | cons c cs ih =>
    simp only [List.cons_append, chunkCells, List.flatten_cons, List.length_append]
    rw [ih (base + BitVec.ofNat 64 c.length)]
    have hadd : base + BitVec.ofNat 64 c.length + BitVec.ofNat 64 cs.flatten.length =
        base + BitVec.ofNat 64 (c.length + cs.flatten.length) := by
      bv_omega
    rw [hadd]

private theorem replaceAt_tail_cell (head : BufCell) (pre : BufMem) (c : BufCell) (rep : BufMem) :
    BufMem.replaceAt (head :: pre ++ [c]) (pre.length + 1) rep = head :: pre ++ rep := by
  unfold BufMem.replaceAt
  have h1 : (head :: pre ++ [c]).take (pre.length + 1) = head :: pre := by
    change head :: (pre ++ [c]).take pre.length = head :: pre
    rw [List.take_left]
  have h2 : (head :: pre ++ [c]).drop (pre.length + 1 + 1) = [] := by
    apply List.drop_eq_nil_of_le
    simp
  rw [h1, h2, List.append_nil, List.cons_append]

private theorem getElem?_tail_cell (head : BufCell) (pre : BufMem) (c : BufCell) :
    (head :: pre ++ [c])[pre.length + 1]? = some c := by
  change (pre ++ [c])[pre.length]? = some c
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private abbrev base10Mem (tblAddr dst : BitVec 64) (cs : List (List (BitVec 8))) : BufMem :=
  digitsCell tblAddr :: chunkCells dst cs ++
    [.uninit (dst + BitVec.ofNat 64 cs.flatten.length) (10 - cs.flatten.length)]

private theorem base10Mem_nil (tblAddr dst : BitVec 64) :
    base10Mem tblAddr dst [] = [digitsCell tblAddr, .uninit dst 10] := by
  simp [base10Mem, chunkCells]

private theorem buf_load_digits
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM StepOutcome} {Q : StepOutcome → BufMem → Prop}
    {tblAddr : BitVec 64} {tail : BufMem} {addrVar : VarId} {d : Nat}
    (hd : d < 100)
    (hAddr : (envGet env addrVar).as64 = tblAddr + BitVec.ofNat 64 (2 * d))
    (hCont : BufFuncMReaches (digitsCell tblAddr :: tail)
      (evalPromotedOps symAddr ab tls rest (.int .w16 (twoDigitU16 d) :: env) regs k) Q) :
    BufFuncMReaches (digitsCell tblAddr :: tail)
      (evalPromotedOps symAddr ab tls (.orig (.load .w16 addrVar) :: rest) env regs k) Q := by
  have hRead : (digitsCell tblAddr).read (tblAddr + BitVec.ofNat 64 (2 * d)) .w16 =
      some (.int .w16 (twoDigitU16 d)) := by
    dsimp only [digitsCell]
    rw [BufCell.read_init_w16 tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes (2 * d)
      (by rw [digits_base_10_len_200]; omega) (by rw [digits_base_10_len_200]; omega),
      digits_base_10_word16 d hd]
  exact buf_step_load_at 0 hAddr rfl hRead hCont

private theorem buf_store_u8
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM StepOutcome} {Q : StepOutcome → BufMem → Prop}
    {tblAddr dst : BitVec 64} {cs : List (List (BitVec 8))} {addrVar valVar : VarId} {b : BitVec 8}
    (hLt : cs.flatten.length + 1 < 10)
    (hAddr : (envGet env addrVar).as64 = dst + BitVec.ofNat 64 cs.flatten.length)
    (hVal : envGet env valVar = .int .w8 b)
    (hCont : BufFuncMReaches (base10Mem tblAddr dst (cs ++ [[b]]))
      (evalPromotedOps symAddr ab tls rest env regs k) Q) :
    BufFuncMReaches (base10Mem tblAddr dst cs)
      (evalPromotedOps symAddr ab tls (.orig (.store .w8 addrVar valVar) :: rest) env regs k) Q := by
  have hAt : (base10Mem tblAddr dst cs)[(chunkCells dst cs).length + 1]? =
      some (.uninit (dst + BitVec.ofNat 64 cs.flatten.length) (10 - cs.flatten.length)) :=
    getElem?_tail_cell _ _ _
  have hWr : (BufCell.uninit (dst + BitVec.ofNat 64 cs.flatten.length) (10 - cs.flatten.length)).write
      (dst + BitVec.ofNat 64 cs.flatten.length) .w8 (.int .w8 b) =
      some [.init (dst + BitVec.ofNat 64 cs.flatten.length) .full [b],
            .uninit (dst + BitVec.ofNat 64 cs.flatten.length + 1#64) (10 - cs.flatten.length - 1)] :=
    BufCell.write_uninit_zero_gt _ _ .w8 (.int .w8 b) (by omega) (by dsimp [MemW.bytes]; omega)
  have hRep : BufMem.replaceAt (base10Mem tblAddr dst cs) ((chunkCells dst cs).length + 1)
      [.init (dst + BitVec.ofNat 64 cs.flatten.length) .full [b],
       .uninit (dst + BitVec.ofNat 64 cs.flatten.length + 1#64) (10 - cs.flatten.length - 1)] =
      base10Mem tblAddr dst (cs ++ [[b]]) := by
    rw [replaceAt_tail_cell]
    unfold base10Mem
    rw [chunkCells_append_singleton]
    have hadd : dst + BitVec.ofNat 64 cs.flatten.length + 1#64 =
        dst + BitVec.ofNat 64 (cs ++ [[b]]).flatten.length := by
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, List.length_singleton]
      bv_omega
    have hsub : 10 - cs.flatten.length - 1 = 10 - (cs ++ [[b]]).flatten.length := by
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, List.length_singleton]
      omega
    simp only [hadd, hsub, List.append_assoc, List.cons_append, List.nil_append]
  exact buf_step_store_at_eq ((chunkCells dst cs).length + 1) hAddr hVal hAt hWr hRep hCont

private theorem buf_store_u16_gt
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM StepOutcome} {Q : StepOutcome → BufMem → Prop}
    {tblAddr dst : BitVec 64} {cs : List (List (BitVec 8))} {addrVar valVar : VarId} {d : Nat}
    (hLt : cs.flatten.length + 2 < 10) (hd : d < 100)
    (hAddr : (envGet env addrVar).as64 = dst + BitVec.ofNat 64 cs.flatten.length)
    (hVal : envGet env valVar = .int .w16 (twoDigitU16 d))
    (hCont : BufFuncMReaches (base10Mem tblAddr dst (cs ++ [twoDigitBytes d]))
      (evalPromotedOps symAddr ab tls rest env regs k) Q) :
    BufFuncMReaches (base10Mem tblAddr dst cs)
      (evalPromotedOps symAddr ab tls (.orig (.store .w16 addrVar valVar) :: rest) env regs k) Q := by
  have hAt : (base10Mem tblAddr dst cs)[(chunkCells dst cs).length + 1]? =
      some (.uninit (dst + BitVec.ofNat 64 cs.flatten.length) (10 - cs.flatten.length)) :=
    getElem?_tail_cell _ _ _
  have hWr : (BufCell.uninit (dst + BitVec.ofNat 64 cs.flatten.length) (10 - cs.flatten.length)).write
      (dst + BitVec.ofNat 64 cs.flatten.length) .w16 (.int .w16 (twoDigitU16 d)) =
      some [.init (dst + BitVec.ofNat 64 cs.flatten.length) .full (twoDigitBytes d),
            .uninit (dst + BitVec.ofNat 64 cs.flatten.length + 2#64) (10 - cs.flatten.length - 2)] := by
    have h := BufCell.write_uninit_zero_gt (dst + BitVec.ofNat 64 cs.flatten.length)
      (10 - cs.flatten.length) .w16 (.int .w16 (twoDigitU16 d)) (by omega) (by dsimp [MemW.bytes]; omega)
    simpa [Val.encodeLE, Val.asInt, leBytes16_twoDigitU16 d hd] using h
  have hRep : BufMem.replaceAt (base10Mem tblAddr dst cs) ((chunkCells dst cs).length + 1)
      [.init (dst + BitVec.ofNat 64 cs.flatten.length) .full (twoDigitBytes d),
       .uninit (dst + BitVec.ofNat 64 cs.flatten.length + 2#64) (10 - cs.flatten.length - 2)] =
      base10Mem tblAddr dst (cs ++ [twoDigitBytes d]) := by
    rw [replaceAt_tail_cell]
    unfold base10Mem
    rw [chunkCells_append_singleton]
    have hadd : dst + BitVec.ofNat 64 cs.flatten.length + 2#64 =
        dst + BitVec.ofNat 64 (cs ++ [twoDigitBytes d]).flatten.length := by
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, twoDigitBytes_length]
      bv_omega
    have hsub : 10 - cs.flatten.length - 2 = 10 - (cs ++ [twoDigitBytes d]).flatten.length := by
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, twoDigitBytes_length]
      omega
    simp only [hadd, hsub, List.append_assoc, List.cons_append, List.nil_append]
  exact buf_step_store_at_eq ((chunkCells dst cs).length + 1) hAddr hVal hAt hWr hRep hCont

private theorem buf_store_u16_eq
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM StepOutcome} {Q : StepOutcome → BufMem → Prop}
    {tblAddr dst : BitVec 64} {cs : List (List (BitVec 8))} {addrVar valVar : VarId} {d : Nat}
    (hLen8 : cs.flatten.length = 8) (hd : d < 100)
    (hAddr : (envGet env addrVar).as64 = dst + BitVec.ofNat 64 cs.flatten.length)
    (hVal : envGet env valVar = .int .w16 (twoDigitU16 d))
    (hCont : BufFuncMReaches (digitsCell tblAddr :: chunkCells dst (cs ++ [twoDigitBytes d]))
      (evalPromotedOps symAddr ab tls rest env regs k) Q) :
    BufFuncMReaches (base10Mem tblAddr dst cs)
      (evalPromotedOps symAddr ab tls (.orig (.store .w16 addrVar valVar) :: rest) env regs k) Q := by
  have hAt : (base10Mem tblAddr dst cs)[(chunkCells dst cs).length + 1]? =
      some (.uninit (dst + BitVec.ofNat 64 cs.flatten.length) 2) := by
    have h := getElem?_tail_cell (digitsCell tblAddr) (chunkCells dst cs)
      (.uninit (dst + BitVec.ofNat 64 cs.flatten.length) (10 - cs.flatten.length))
    unfold base10Mem
    rw [hLen8] at h ⊢
    exact h
  have hWr : (BufCell.uninit (dst + BitVec.ofNat 64 cs.flatten.length) 2).write
      (dst + BitVec.ofNat 64 cs.flatten.length) .w16 (.int .w16 (twoDigitU16 d)) =
      some [.init (dst + BitVec.ofNat 64 cs.flatten.length) .full (twoDigitBytes d)] := by
    have h := BufCell.write_uninit_zero_eq (dst + BitVec.ofNat 64 cs.flatten.length)
      .w16 (.int .w16 (twoDigitU16 d))
    simpa [Val.encodeLE, Val.asInt, leBytes16_twoDigitU16 d hd] using h
  have hRep : BufMem.replaceAt (base10Mem tblAddr dst cs) ((chunkCells dst cs).length + 1)
      [.init (dst + BitVec.ofNat 64 cs.flatten.length) .full (twoDigitBytes d)] =
      digitsCell tblAddr :: chunkCells dst (cs ++ [twoDigitBytes d]) := by
    unfold base10Mem
    rw [replaceAt_tail_cell, chunkCells_append_singleton, List.cons_append]
  exact buf_step_store_at_eq ((chunkCells dst cs).length + 1) hAddr hVal hAt hWr hRep hCont

private theorem interpBufMem_chunkCells (base : BitVec 64) (cs : List (List (BitVec 8)))
    (hlen : cs.flatten.length ≤ 2 ^ 64) (tail : BufMem) :
    interpBufMem arm64V4Arch.logic (chunkCells base cs ++ tail) ⊢
      (ptsTo base .full cs.flatten ∗ interpBufMem arm64V4Arch.logic tail) := by
  induction cs generalizing base with
  | nil =>
    change interpBufMem arm64V4Arch.logic tail ⊢ ptsTo base .full [] ∗ interpBufMem arm64V4Arch.logic tail
    rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl
  | cons c cs ih =>
    simp only [chunkCells, List.cons_append, List.flatten_cons, List.length_append] at hlen ⊢
    change (ptsTo base .full c ∗ interpBufMem arm64V4Arch.logic (chunkCells (base + BitVec.ofNat 64 c.length) cs ++ tail)) ⊢ _
    refine Entails.trans (sepConj_mono_right _ (ih (base + BitVec.ofNat 64 c.length) (by omega))) ?_
    rw [← sepConj_assoc, ← ptsTo_append (by omega)]
    exact Entails.rfl

private theorem base10_finish_lt10 {dst tblAddr retVal : BitVec 64} {val : BitVec 32}
    {nrs : RegEnv} {cs : List (List (BitVec 8))}
    (hEq : cs.flatten = decimalBytesNat val.toNat)
    (hlt : cs.flatten.length < 10)
    (hRet : retVal = dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length) :
    base10Stop dst val (.ret [.int .w64 retVal] nrs) (base10Mem tblAddr dst cs) := by
  refine ⟨⟨nrs, by rw [hRet]⟩, ?_⟩
  change (ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗
    interpBufMem arm64V4Arch.logic (chunkCells dst cs ++ [.uninit (dst + BitVec.ofNat 64 cs.flatten.length) (10 - cs.flatten.length)])) ⊢ _
  refine Entails.trans (sepConj_elim_right _ _) ?_
  refine Entails.trans (interpBufMem_chunkCells dst cs (by omega) _) ?_
  change (ptsTo dst .full cs.flatten ∗ (ptsToUninit (dst + BitVec.ofNat 64 cs.flatten.length) (10 - cs.flatten.length) ∗ emp)) ⊢ _
  rw [sepConj_emp, hEq]
  exact Entails.rfl

private theorem base10_finish_eq10 {dst tblAddr retVal : BitVec 64} {val : BitVec 32}
    {nrs : RegEnv} {cs : List (List (BitVec 8))}
    (hEq : cs.flatten = decimalBytesNat val.toNat)
    (hLen : cs.flatten.length = 10)
    (hRet : retVal = dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length) :
    base10Stop dst val (.ret [.int .w64 retVal] nrs)
      (digitsCell tblAddr :: chunkCells dst cs) := by
  refine ⟨⟨nrs, by rw [hRet]⟩, ?_⟩
  change (ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗
    interpBufMem arm64V4Arch.logic (chunkCells dst cs)) ⊢ _
  refine Entails.trans (sepConj_elim_right _ _) ?_
  have h := interpBufMem_chunkCells dst cs (by omega) []
  rw [List.append_nil] at h
  refine Entails.trans h ?_
  change (ptsTo dst .full cs.flatten ∗ emp) ⊢ _
  rw [← hEq, hLen, Nat.sub_self, ptsToUninit_zero]
  exact Entails.rfl

/-! ## 3. Digit-Count Leaf Blocks (`1..10` Digits) -/

private theorem base10U32_blk4
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {dst tblAddr x1 : BitVec 64} {val : BitVec 32}
    (hval : x1.truncate 32 = val) (hlt : val.toNat < 10) :
    BufReaches base10Pfn symAddr ab 0#64 (base10Stop dst val)
      4 [.int .w64 dst, .int .w64 x1] (initRegs Mem2RegPlan.empty)
      (base10Mem tblAddr dst []) := by
  have hdec := decimalBytesNat_lt_10 hlt
  have hvo : val = BitVec.ofNat 32 val.toNat := by simp
  buf_enter; buf_pure
  refine buf_store_u8 (b := BitVec.ofNat 8 (0x30 + val.toNat)) (by decide)
    (by simp [envGet])
    (by simp only [envGet, List.getD_cons_zero, hval, bv8_trunc64_zext32]
        congr 1
        conv => lhs; rw [hvo]
        exact bv32_orr_0x30_trunc8 hlt) ?_
  buf_pure
  exact base10_finish_lt10 (by simp [hdec]) (by simp) (by simp [hdec])

private theorem base10U32_blk17
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {dst tblAddr x1 : BitVec 64} {val : BitVec 32}
    (hsym0 : symAddr 0 = tblAddr)
    (hval : x1.truncate 32 = val) (hge : 10 ≤ val.toNat) (hlt : val.toNat < 100) :
    BufReaches base10Pfn symAddr ab 0#64 (base10Stop dst val)
      17 [.int .w64 dst, .int .w64 x1] (initRegs Mem2RegPlan.empty)
      (base10Mem tblAddr dst []) := by
  have hdec := decimalBytesNat_2 hge hlt
  have hvo : val = BitVec.ofNat 32 val.toNat := by simp
  buf_enter; buf_pure
  refine buf_load_digits hlt
    (by simp only [envGet, List.getD_cons_zero, Val.as64, hsym0, hval]
        rw [show BitVec.zeroExtend 64 val = BitVec.ofNat 64 val.toNat by
              conv => lhs; rw [hvo]
              exact bv64_zext32_ofNat (by omega),
            bv64_shl1_ofNat hlt]) ?_
  buf_pure
  refine buf_store_u16_gt (d := val.toNat) (by decide) hlt
    (by simp [envGet]) (by simp [envGet]) ?_
  buf_pure
  exact base10_finish_lt10 (by simp [hdec]) (by simp [twoDigitBytes]) (by simp [hdec, twoDigitBytes])

private theorem base10U32_blk13
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {dst tblAddr : BitVec 64} {val : BitVec 32}
    (hsym0 : symAddr 0 = tblAddr)
    (hge : 100 ≤ val.toNat) (hlt : val.toNat < 1000) :
    BufReaches base10Pfn symAddr ab 0#64 (base10Stop dst val)
      13 [.int .w64 dst, .int .w64 (BitVec.ofNat 64 (val.toNat / 100)),
          .int .w64 (BitVec.ofNat 64 (val.toNat % 100))] (initRegs Mem2RegPlan.empty)
      (base10Mem tblAddr dst []) := by
  have hdec := decimalBytesNat_3 hge hlt
  have hq : val.toNat / 100 < 10 := by omega
  have hr : val.toNat % 100 < 100 := by omega
  buf_enter; buf_pure
  refine buf_store_u8 (b := BitVec.ofNat 8 (0x30 + val.toNat / 100)) (by decide)
    (by simp [envGet])
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, bv32_trunc64_ofNat, bv8_trunc64_zext32]
        congr 1; exact bv32_orr_0x30_trunc8 hq) ?_
  buf_pure
  refine buf_load_digits hr
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv64_and_ffff_ofNat, bv64_shl1_ofNat]) ?_
  buf_pure
  refine buf_store_u16_gt (d := val.toNat % 100) (by simp) hr
    (by simp [envGet]) (by simp [envGet]) ?_
  buf_pure
  exact base10_finish_lt10 (by simp [hdec]) (by simp [twoDigitBytes]) (by simp [hdec, twoDigitBytes])

private theorem base10U32_blk18
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {dst tblAddr : BitVec 64} {val : BitVec 32}
    (hsym0 : symAddr 0 = tblAddr)
    (hge : 1000 ≤ val.toNat) (hlt : val.toNat < 10000) :
    BufReaches base10Pfn symAddr ab 0#64 (base10Stop dst val)
      18 [.int .w64 dst, .int .w64 (BitVec.ofNat 64 (val.toNat / 100)),
          .int .w64 (BitVec.ofNat 64 (val.toNat % 100))] (initRegs Mem2RegPlan.empty)
      (base10Mem tblAddr dst []) := by
  have hdec := decimalBytesNat_4 hge hlt
  have hq : val.toNat / 100 < 100 := by omega
  have hr : val.toNat % 100 < 100 := by omega
  buf_enter; buf_pure
  refine buf_load_digits hq
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat, bv64_shl1_ofNat]) ?_
  buf_pure
  refine buf_store_u16_gt (d := val.toNat / 100) (by decide) hq
    (by simp [envGet]) (by simp [envGet]) ?_
  buf_pure
  refine buf_load_digits hr
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv64_and_ffff_ofNat, bv64_shl1_ofNat]) ?_
  buf_pure
  refine buf_store_u16_gt (d := val.toNat % 100) (by simp [twoDigitBytes]) hr
    (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  buf_pure
  exact base10_finish_lt10 (by simp [hdec]) (by simp [twoDigitBytes]) (by simp [hdec, twoDigitBytes])

private theorem base10U32_blk9
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {dst tblAddr x1 : BitVec 64} {val : BitVec 32}
    (hsym0 : symAddr 0 = tblAddr)
    (hval : x1.truncate 32 = val) (hge : 10000 ≤ val.toNat) (hlt : val.toNat < 100000) :
    BufReaches base10Pfn symAddr ab 0#64 (base10Stop dst val)
      9 [.int .w64 dst, .int .w64 x1, .int .w64 (BitVec.ofNat 64 (val.toNat / 10000))]
      (initRegs Mem2RegPlan.empty)
      (base10Mem tblAddr dst []) := by
  have hdec := decimalBytesNat_5 hge hlt
  let r := val.toNat % 10000
  have hr_lt : r < 10000 := by omega
  have hd0 : val.toNat / 10000 < 10 := by omega
  have hd1 : r / 100 < 100 := by omega
  have hd2 : r % 100 < 100 := by omega
  have hrem : val - BitVec.ofNat 32 (val.toNat / 10000) * 10000#32 = BitVec.ofNat 32 r := by
    have hvo : val = BitVec.ofNat 32 val.toNat := by simp
    conv => lhs; arg 1; rw [hvo]
    exact bv32_msub (by omega) val.isLt (by decide)
  buf_enter; buf_pure
  refine buf_store_u8 (b := BitVec.ofNat 8 (0x30 + val.toNat / 10000)) (by decide)
    (by simp [envGet])
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, bv32_trunc64_ofNat, bv8_trunc64_zext32]
        congr 1; exact bv32_orr_0x30_trunc8 hd0) ?_
  buf_pure
  refine buf_load_digits hd1
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, hval, bv32_trunc64_ofNat, 
          hrem, bv_div100_u14 hr_lt, bv64_zext32_ofNat, bv64_shl1_ofNat]) ?_
  buf_pure
  refine buf_store_u16_gt (d := r / 100) (by simp) hd1
    (by simp [envGet]) (by simp [envGet]) ?_
  buf_pure
  refine buf_load_digits hd2
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, hval, bv32_trunc64_ofNat, 
          hrem, bv_div100_u14 hr_lt, bv32_msub_100,
          bv64_zext32_ofNat, bv64_and_ffff_ofNat, bv64_shl1_ofNat]) ?_
  buf_pure
  refine buf_store_u16_gt (d := r % 100) (by simp [twoDigitBytes]) hd2
    (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  buf_pure
  exact base10_finish_lt10 (by simp [hdec, r]) (by simp [twoDigitBytes]) (by simp [hdec, twoDigitBytes])

private theorem base10U32_blk15
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {dst tblAddr x1 : BitVec 64} {val : BitVec 32}
    (hsym0 : symAddr 0 = tblAddr)
    (hval : x1.truncate 32 = val) (hge : 100000 ≤ val.toNat) (hlt : val.toNat < 1000000) :
    BufReaches base10Pfn symAddr ab 0#64 (base10Stop dst val)
      15 [.int .w64 dst, .int .w64 x1, .int .w64 (BitVec.ofNat 64 (val.toNat / 10000))]
      (initRegs Mem2RegPlan.empty)
      (base10Mem tblAddr dst []) := by
  have hdec := decimalBytesNat_6 hge hlt
  let r := val.toNat % 10000
  have hr_lt : r < 10000 := by omega
  have hd0 : val.toNat / 10000 < 100 := by omega
  have hd1 : r / 100 < 100 := by omega
  have hd2 : r % 100 < 100 := by omega
  have hrem : val - BitVec.ofNat 32 (val.toNat / 10000) * 10000#32 = BitVec.ofNat 32 r := by
    have hvo : val = BitVec.ofNat 32 val.toNat := by simp
    conv => lhs; arg 1; rw [hvo]
    exact bv32_msub (by omega) val.isLt (by decide)
  buf_enter; buf_pure
  refine buf_load_digits hd0
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat, bv64_shl1_ofNat]) ?_
  buf_pure
  refine buf_store_u16_gt (d := val.toNat / 10000) (by decide) hd0
    (by simp [envGet]) (by simp [envGet]) ?_
  buf_pure
  refine buf_load_digits hd1
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, hval, bv32_trunc64_ofNat, 
          hrem, bv_div100_ubfx hr_lt, bv64_zext32_ofNat, bv64_shl1_ofNat]) ?_
  buf_pure
  refine buf_store_u16_gt (d := r / 100) (by simp [twoDigitBytes]) hd1
    (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  buf_pure
  refine buf_load_digits hd2
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, hval, bv32_trunc64_ofNat, 
          hrem, bv_div100_ubfx hr_lt, bv32_msub_100,
          bv64_zext32_ofNat, bv64_and_ffff_ofNat, bv64_shl1_ofNat]) ?_
  buf_pure
  refine buf_store_u16_gt (d := r % 100) (by simp [twoDigitBytes]) hd2
    (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  buf_pure
  exact base10_finish_lt10 (by simp [hdec, r]) (by simp [twoDigitBytes]) (by simp [hdec, twoDigitBytes])

private theorem base10U32_blk7
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {dst tblAddr : BitVec 64} {val : BitVec 32}
    (hsym0 : symAddr 0 = tblAddr)
    (hge : 1000000 ≤ val.toNat) (hlt : val.toNat < 10000000) :
    BufReaches base10Pfn symAddr ab 0#64 (base10Stop dst val)
      7 [.int .w64 dst, .int .w64 (BitVec.ofNat 64 (val.toNat % 1000000)),
         .int .w64 (BitVec.ofNat 64 (val.toNat / 1000000))] (initRegs Mem2RegPlan.empty)
      (base10Mem tblAddr dst []) := by
  have hdec := decimalBytesNat_7 hge hlt
  let r1 := val.toNat % 1000000
  let r2 := r1 % 10000
  have hr1_lt : r1 < 1000000 := by omega
  have hr2_lt : r2 < 10000 := by omega
  have hd0 : val.toNat / 1000000 < 10 := by omega
  have hd1 : r1 / 10000 < 100 := by omega
  have hd2 : r2 / 100 < 100 := by omega
  have hd3 : r2 % 100 < 100 := by omega
  buf_enter; buf_pure
  refine buf_store_u8 (b := BitVec.ofNat 8 (0x30 + val.toNat / 1000000)) (by decide)
    (by simp [envGet])
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, bv32_trunc64_ofNat, bv8_trunc64_zext32]
        congr 1; exact bv32_add_0x30_trunc8 hd0) ?_
  buf_pure
  refine buf_load_digits hd1
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div10k_v2_64,
          bv64_shl1_ofNat, r1]) ?_
  buf_pure
  refine buf_store_u16_gt (d := r1 / 10000) (by simp) hd1
    (by simp [envGet]) (by simp [envGet]) ?_
  buf_pure
  refine buf_load_digits hd2
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat,
          bv_div10k_v2_64, bv32_msub_10000, bv_div100_ubfx, bv64_shl1_ofNat, r1, r2]) ?_
  buf_pure
  refine buf_store_u16_gt (d := r2 / 100) (by simp [twoDigitBytes]) hd2
    (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  buf_pure
  refine buf_load_digits hd3
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat,
          bv_div10k_v2_64, bv32_msub_10000, bv_div100_ubfx, bv32_msub_100,
          bv64_and_ffff_ofNat, bv64_shl1_ofNat, r1, r2]) ?_
  buf_pure
  refine buf_store_u16_gt (d := r2 % 100) (by simp [twoDigitBytes]) hd3
    (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  buf_pure
  exact base10_finish_lt10 (by simp [hdec, r1, r2]) (by simp [twoDigitBytes]) (by simp [hdec, twoDigitBytes])

private theorem base10U32_blk14
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {dst tblAddr : BitVec 64} {val : BitVec 32}
    (hsym0 : symAddr 0 = tblAddr)
    (hge : 10000000 ≤ val.toNat) (hlt : val.toNat < 100000000) :
    BufReaches base10Pfn symAddr ab 0#64 (base10Stop dst val)
      14 [.int .w64 dst, .int .w64 (BitVec.ofNat 64 (val.toNat % 1000000)),
          .int .w64 (BitVec.ofNat 64 (val.toNat / 1000000))] (initRegs Mem2RegPlan.empty)
      (base10Mem tblAddr dst []) := by
  have hdec := decimalBytesNat_8 hge hlt
  let r1 := val.toNat % 1000000
  let r2 := r1 % 10000
  have hr1_lt : r1 < 1000000 := by omega
  have hr2_lt : r2 < 10000 := by omega
  have hd0 : val.toNat / 1000000 < 100 := by omega
  have hd1 : r1 / 10000 < 100 := by omega
  have hd2 : r2 / 100 < 100 := by omega
  have hd3 : r2 % 100 < 100 := by omega
  buf_enter; buf_pure
  refine buf_load_digits hd0
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat, bv64_shl1_ofNat]) ?_
  buf_pure
  refine buf_store_u16_gt (d := val.toNat / 1000000) (by decide) hd0
    (by simp [envGet]) (by simp [envGet]) ?_
  buf_pure
  refine buf_load_digits hd1
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat,
          bv_div10k_v1_64, bv64_shl1_ofNat, r1]) ?_
  buf_pure
  refine buf_store_u16_gt (d := r1 / 10000) (by simp [twoDigitBytes]) hd1
    (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  buf_pure
  refine buf_load_digits hd2
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat,
          bv_div10k_v1_64, bv32_msub_10000, bv_div100_ubfx, bv64_shl1_ofNat, r1, r2]) ?_
  buf_pure
  refine buf_store_u16_gt (d := r2 / 100) (by simp [twoDigitBytes]) hd2
    (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  buf_pure
  refine buf_load_digits hd3
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat,
          bv_div10k_v1_64, bv32_msub_10000, bv_div100_ubfx, bv32_msub_100,
          bv64_and_ffff_ofNat, bv64_shl1_ofNat, r1, r2]) ?_
  buf_pure
  refine buf_store_u16_gt (d := r2 % 100) (by simp [twoDigitBytes]) hd3
    (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  buf_pure
  exact base10_finish_lt10 (by simp [hdec, r1, r2]) (by simp [twoDigitBytes]) (by simp [hdec, twoDigitBytes])

private theorem base10U32_blk11
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {dst tblAddr : BitVec 64} {val : BitVec 32}
    (hsym0 : symAddr 0 = tblAddr)
    (hge : 100000000 ≤ val.toNat) (hlt : val.toNat < 1000000000) :
    BufReaches base10Pfn symAddr ab 0#64 (base10Stop dst val)
      11 [.int .w64 dst, .int .w64 1000000#64,
          .int .w64 (BitVec.ofNat 64 (val.toNat % 100000000)),
          .int .w64 (BitVec.ofNat 64 (val.toNat / 100000000))] (initRegs Mem2RegPlan.empty)
      (base10Mem tblAddr dst []) := by
  have hdec := decimalBytesNat_9 hge hlt
  let r1 := val.toNat % 100000000
  let r2 := r1 % 1000000
  let r3 := r2 % 10000
  have hr1_lt : r1 < 100000000 := by omega
  have hr2_lt : r2 < 1000000 := by omega
  have hr3_lt : r3 < 10000 := by omega
  have hd0 : val.toNat / 100000000 < 10 := by omega
  have hd1 : r1 / 1000000 < 100 := by omega
  have hd2 : r2 / 10000 < 100 := by omega
  have hd3 : r3 / 100 < 100 := by omega
  have hd4 : r3 % 100 < 100 := by omega
  buf_enter; buf_pure
  refine buf_store_u8 (b := BitVec.ofNat 8 (0x30 + val.toNat / 100000000)) (by decide)
    (by simp [envGet])
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, bv32_trunc64_ofNat, bv8_trunc64_zext32]
        congr 1; exact bv32_orr_0x30_trunc8 hd0) ?_
  buf_pure
  refine buf_load_digits hd1
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat,
          bv_div1m_v2_64, bv64_shl1_ofNat, r1]) ?_
  buf_pure
  refine buf_store_u16_gt (d := r1 / 1000000) (by simp) hd1
    (by simp [envGet]) (by simp [envGet]) ?_
  buf_pure
  refine buf_load_digits hd2
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div1m_v2_64,
          
          bv32_msub_1000000, bv_div10k_v1_64, bv64_shl1_ofNat, r1, r2]) ?_
  buf_pure
  refine buf_store_u16_gt (d := r2 / 10000) (by simp [twoDigitBytes]) hd2
    (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  buf_pure
  refine buf_load_digits hd3
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div1m_v2_64,
          
          bv32_msub_1000000, bv_div10k_v1_64, bv32_msub_10000,
          bv_div100_ubfx, bv64_shl1_ofNat, r1, r2, r3]) ?_
  buf_pure
  refine buf_store_u16_gt (d := r3 / 100) (by simp [twoDigitBytes]) hd3
    (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  buf_pure
  refine buf_load_digits hd4
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div1m_v2_64,
          
          bv32_msub_1000000, bv_div10k_v1_64, bv32_msub_10000,
          bv_div100_ubfx, bv32_msub_100,
          bv64_and_ffff_ofNat, bv64_shl1_ofNat, r1, r2, r3]) ?_
  buf_pure
  refine buf_store_u16_gt (d := r3 % 100) (by simp [twoDigitBytes]) hd4
    (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  buf_pure
  exact base10_finish_lt10 (by simp [hdec, r1, r2, r3]) (by simp [twoDigitBytes]) (by simp [hdec, twoDigitBytes])

private theorem base10U32_blk16
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {dst tblAddr : BitVec 64} {val : BitVec 32}
    (hsym0 : symAddr 0 = tblAddr)
    (hge : 1000000000 ≤ val.toNat) :
    BufReaches base10Pfn symAddr ab 0#64 (base10Stop dst val)
      16 [.int .w64 dst, .int .w64 1000000#64,
          .int .w64 (BitVec.ofNat 64 (val.toNat % 100000000)),
          .int .w64 (BitVec.ofNat 64 (val.toNat / 100000000))] (initRegs Mem2RegPlan.empty)
      (base10Mem tblAddr dst []) := by
  have hval_lt : val.toNat < 2 ^ 32 := val.isLt
  have hdec := decimalBytesNat_10 hge (by omega)
  let r1 := val.toNat % 100000000
  let r2 := r1 % 1000000
  let r3 := r2 % 10000
  have hr1_lt : r1 < 100000000 := by omega
  have hr2_lt : r2 < 1000000 := by omega
  have hr3_lt : r3 < 10000 := by omega
  have hd0 : val.toNat / 100000000 < 100 := by omega
  have hd1 : r1 / 1000000 < 100 := by omega
  have hd2 : r2 / 10000 < 100 := by omega
  have hd3 : r3 / 100 < 100 := by omega
  have hd4 : r3 % 100 < 100 := by omega
  buf_enter; buf_pure
  refine buf_load_digits hd0
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat, bv64_shl1_ofNat]) ?_
  buf_pure
  refine buf_store_u16_gt (d := val.toNat / 100000000) (by decide) hd0
    (by simp [envGet]) (by simp [envGet]) ?_
  buf_pure
  refine buf_load_digits hd1
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat,
          bv_div1m_v1_64, bv64_shl1_ofNat, r1]) ?_
  buf_pure
  refine buf_store_u16_gt (d := r1 / 1000000) (by simp [twoDigitBytes]) hd1
    (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  buf_pure
  refine buf_load_digits hd2
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div1m_v1_64,
          
          bv32_msub_1000000, bv_div10k_v1_64, bv64_shl1_ofNat, r1, r2]) ?_
  buf_pure
  refine buf_store_u16_gt (d := r2 / 10000) (by simp [twoDigitBytes]) hd2
    (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  buf_pure
  refine buf_load_digits hd3
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div1m_v1_64,
          
          bv32_msub_1000000, bv_div10k_v1_64, bv32_msub_10000,
          bv_div100_ubfx, bv64_shl1_ofNat, r1, r2, r3]) ?_
  buf_pure
  refine buf_store_u16_gt (d := r3 / 100) (by simp [twoDigitBytes]) hd3
    (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  buf_pure
  refine buf_load_digits hd4
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div1m_v1_64,
          
          bv32_msub_1000000, bv_div10k_v1_64, bv32_msub_10000,
          bv_div100_ubfx, bv32_msub_100,
          bv64_and_ffff_ofNat, bv64_shl1_ofNat, r1, r2, r3]) ?_
  buf_pure
  refine buf_store_u16_eq (d := r3 % 100) (by simp [twoDigitBytes]) hd4
    (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  buf_pure
  exact base10_finish_eq10
    (by rw [hdec]; unfold tenDigitBytes; simp [r1, r2, r3])
    (by simp [twoDigitBytes])
    (by rw [hdec]; simp [tenDigitBytes, twoDigitBytes])

/-! ## 4. Public V5 Tier-1 Body WP Theorem -/

private theorem base10U32_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {dst tblAddr x1 : BitVec 64} {val : BitVec 32}
    (hsym0 : symAddr 0 = tblAddr) (hval : x1.truncate 32 = val) :
    BufReaches base10Pfn symAddr ab 0#64 (base10Stop dst val)
      base10U32_l1.entry [.int .w64 dst, .int .w64 x1] (initRegs Mem2RegPlan.empty)
      (base10Mem tblAddr dst []) := by
  have hval_lt : val.toNat < 2 ^ 32 := val.isLt
  have hval_ofNat : val = BitVec.ofNat 32 val.toNat := by simp
  buf_enter; buf_pure
  simp only [hval]
  buf_branch
  · next h1m =>
    have h1m_le : 1000000 ≤ val.toNat := by
      simp only [BitVec.ule, decide_eq_true_eq] at h1m; bv_omega
    buf_enter; buf_pure
    simp only [hval]
    buf_branch
    · next h100m =>
      have h100m_le : 100000000 ≤ val.toNat := by
        simp only [BitVec.ule, decide_eq_true_eq] at h100m; bv_omega
      buf_enter; buf_pure
      simp only [hval]
      have hrem : val - BitVec.ofNat 32 (val.toNat / 100000000) * 100000000#32 =
          BitVec.ofNat 32 (val.toNat % 100000000) := by
        conv => lhs; arg 1; rw [hval_ofNat]
        exact bv32_msub (d := 100000000) (by omega) hval_lt (by decide)
      buf_branch
      · next h1g =>
        have h1g_le : 1000000000 ≤ val.toNat := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
            decide_eq_true_eq] at h1g; bv_omega
        simp (discharger := omega) only [bv_div100m_u32 val,
          bv32_trunc64_ofNat, hrem, bv64_zext32_ofNat]
        exact base10U32_blk16 hsym0 h1g_le
      · next h1g =>
        have h1g_lt : val.toNat < 1000000000 := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
            decide_eq_true_eq, not_and, Classical.not_not] at h1g
          bv_omega
        simp (discharger := omega) only [bv_div100m_u32 val,
          bv32_trunc64_ofNat, hrem, bv64_zext32_ofNat]
        exact base10U32_blk11 hsym0 h100m_le h1g_lt
    · next h100m =>
      have h100m_lt : val.toNat < 100000000 := by
        simp only [BitVec.ule, decide_eq_true_eq] at h100m; bv_omega
      buf_enter; buf_pure
      simp only [hval]
      have hdiv1m : (val.zeroExtend 64 * 0x431bde83#64) >>> 50 =
          BitVec.ofNat 64 (val.toNat / 1000000) := by
        have h := bv_div1m_v1 (n := val.toNat) h100m_lt
        rwa [← hval_ofNat] at h
      have hrem1m : val - BitVec.ofNat 32 (val.toNat / 1000000) * 1000000#32 =
          BitVec.ofNat 32 (val.toNat % 1000000) := by
        conv => lhs; arg 1; rw [hval_ofNat]
        exact bv32_msub (d := 1000000) (by omega) hval_lt (by decide)
      buf_branch
      · next h10m =>
        have h10m_le : 10000000 ≤ val.toNat := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
            decide_eq_true_eq] at h10m; bv_omega
        simp (discharger := omega) only [hdiv1m,
          bv32_trunc64_ofNat, hrem1m, bv64_zext32_ofNat]
        exact base10U32_blk14 hsym0 h10m_le h100m_lt
      · next h10m =>
        have h10m_lt : val.toNat < 10000000 := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
            decide_eq_true_eq, not_and, Classical.not_not] at h10m
          bv_omega
        simp (discharger := omega) only [hdiv1m,
          bv32_trunc64_ofNat, hrem1m, bv64_zext32_ofNat]
        exact base10U32_blk7 hsym0 h1m_le h10m_lt
  · next h1m =>
    have h1m_lt : val.toNat < 1000000 := by
      simp only [BitVec.ule, decide_eq_true_eq] at h1m; bv_omega
    buf_enter; buf_pure
    simp only [hval]
    buf_branch
    · next h10k =>
      have h10k_le : 10000 ≤ val.toNat := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
          decide_eq_true_eq] at h10k; bv_omega
      buf_enter; buf_pure
      simp only [hval]
      have hdiv10k : (val.zeroExtend 64 * 0xd1b71759#64) >>> 45 =
          BitVec.ofNat 64 (val.toNat / 10000) := by
        have h := bv_div10k_v1 (n := val.toNat) h1m_lt
        rwa [← hval_ofNat] at h
      buf_branch
      · next h100k =>
        have h100k_le : 100000 ≤ val.toNat := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
            decide_eq_true_eq] at h100k
          have hne : (val >>> 5).toNat ≠ 3124 := fun h => h100k.2 (by bv_omega)
          have hle : 3124 ≤ (val >>> 5).toNat := by simpa using h100k.1
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hne hle; omega
        simp only [hdiv10k]
        exact base10U32_blk15 hsym0 hval h100k_le h1m_lt
      · next h100k =>
        have h100k_lt : val.toNat < 100000 := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
            decide_eq_true_eq, not_and, Classical.not_not] at h100k
          by_cases hle : (3124#32 : BitVec 32).toNat ≤ (val >>> 5).toNat
          · have heq : (val >>> 5).toNat = 3124 := by
              have h := h100k hle; bv_omega
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at heq; omega
          · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hle; simp at hle; omega
        simp only [hdiv10k]
        exact base10U32_blk9 hsym0 hval h10k_le h100k_lt
    · next h10k =>
      have h10k_lt : val.toNat < 10000 := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
          decide_eq_true_eq, not_and, Classical.not_not] at h10k
        bv_omega
      buf_enter; buf_pure
      simp only [hval]
      buf_branch
      · next h100 =>
        have h100_le : 100 ≤ val.toNat := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
            decide_eq_true_eq] at h100; bv_omega
        buf_enter; buf_pure
        simp only [hval]
        have hdiv100 : (((val >>> 2) &&& 0x3fff#32) * 0x147b#32) >>> 17 =
            BitVec.ofNat 32 (val.toNat / 100) := by
          have h := bv_div100_ubfx (n := val.toNat) h10k_lt
          rwa [← hval_ofNat] at h
        have hrem100 : val - BitVec.ofNat 32 (val.toNat / 100) * 100#32 =
            BitVec.ofNat 32 (val.toNat % 100) := by
          conv => lhs; arg 1; rw [hval_ofNat]
          exact bv32_msub (d := 100) (by omega) hval_lt (by decide)
        buf_branch
        · next h1k =>
          have h1k_le : 1000 ≤ val.toNat := by
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
              decide_eq_true_eq] at h1k; bv_omega
          simp (discharger := omega) only [hdiv100, hrem100, bv64_zext32_ofNat]
          exact base10U32_blk18 hsym0 h1k_le h10k_lt
        · next h1k =>
          have h1k_lt : val.toNat < 1000 := by
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
              decide_eq_true_eq, not_and, Classical.not_not] at h1k
            bv_omega
          simp (discharger := omega) only [hdiv100, hrem100, bv64_zext32_ofNat]
          exact base10U32_blk13 hsym0 h100_le h1k_lt
      · next h100 =>
        have h100_lt : val.toNat < 100 := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
            decide_eq_true_eq, not_and, Classical.not_not] at h100
          bv_omega
        buf_enter; buf_pure
        simp only [hval]
        buf_branch
        · next h10 =>
          have h10_le : 10 ≤ val.toNat := by
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
              decide_eq_true_eq] at h10; bv_omega
          exact base10U32_blk17 hsym0 hval h10_le h100_lt
        · next h10 =>
          have h10_lt : val.toNat < 10 := by
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
              decide_eq_true_eq, not_and, Classical.not_not] at h10
            bv_omega
          exact base10U32_blk4 hval h10_lt

public section

/-- Complete ProofLib V5 Tier-1 (`arm64WpPromotedBlock`) body WP theorem for `base10U32_l1`
    (`std::__1::__itoa::__base_10_u32`), covering all 10 loop-free digit-count branches. -/
theorem base10U32_promoted_wp
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {dst tblAddr x1 : BitVec 64} {val : BitVec 32} {post tailPost : List Val → SepProp}
    (hsym0 : envCtx.symAddr 0 = tblAddr) (hval : x1.truncate 32 = val)
    (hPost : (ptsTo dst .full (decimalBytesNat val.toNat) ∗
      ptsToUninit (dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
        (10 - (decimalBytesNat val.toNat).length)) ⊢
      post [.int .w64 (dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)]) :
    (ptsToUninit dst 10 ∗ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes) ⊢
      arm64WpPromotedBlock envCtx { tlsBase := 0#64 } ab onExit base10U32_l1 Mem2RegPlan.empty
        post tailPost
        base10U32_l1.entry [.int .w64 dst, .int .w64 x1] (initRegs Mem2RegPlan.empty) := by
  have hPre :
      (ptsToUninit dst 10 ∗ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes) ⊢
      (interpBufMem arm64V4Arch.logic (base10Mem tblAddr dst []) ∗ emp) := by
    rw [base10Mem_nil]
    change _ ⊢ ((ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗ (ptsToUninit dst 10 ∗ emp)) ∗ emp)
    sep_perm
  refine Entails.trans hPre ?_
  refine arm64WpPromotedBlock_of_bufReaches (checkMem2Reg_empty base10U32_l1)
    (base10U32_bufReaches hsym0 hval)
    (fun _ _ _ _ h => by rcases h with ⟨⟨_, hEq⟩, _⟩; cases hEq)
    (fun vals _ m' h => ?_)
  rcases h with ⟨⟨_, hRet⟩, hMem⟩
  injection hRet with hVals
  subst hVals
  refine Entails.trans (sepConj_elim_left _ _) ?_
  refine Entails.trans hMem ?_
  refine Entails.trans hPost ?_
  refine Entails.trans ?_ (bupd_intro _)
  change _ ⊢ (emp ∗ _)
  rw [emp_sepConj]
  exact Entails.rfl

end -- public section

end VerifiedLibraries.Libcxx
