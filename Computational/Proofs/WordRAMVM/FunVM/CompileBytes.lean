/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.CompileOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Syntax -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.ISA -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.Stmt -- proof-setup: allow-public-import
public import Computational.Specifications.MainSecurity.OracleWordRAM
import Computational.Proofs.WordRAMVM.FunVM.Repr
import VCVio.OracleComp.Support

/-!
# Single-Pass `FunTriple` Compilation for Variable-Length, Bytes, and Random Operations (`WordRAMVM.FunVM.CompileBytes`)

Extends `FunVM.CompileOps` to all remaining atomic `FStmt` primitives:
* Variable-length container primitives: `mkTuple`, `setField` (via `VMBulkOp.memcpy`).
* All 10 byte-array primitives: `constZeroBytes`, `constBytesLit`, `bytesLen`, `bytesEq` (via
  `VMBulkOp.memEq`), `bytesLt` (via `VMBulkOp.memLt`), `bytesConcat` (via 2× `VMBulkOp.memcpy`),
  `bytesSlice` (via 1× `VMBulkOp.memcpy`), `bytesXor`, `bytesAt`, `bytesOfByte`.
* Uniform random byte sampling: `randBytes` (coupled byte-for-byte with `sampleBytes`).
* Unified `isPureAtom` / `compilePureAtom` / `funTriple_pureAtom` dispatcher covering all 27 pure
  atomic `FStmt` constructors with `24 ≤ stepMult` and exact `(bulk, q, heap)` bounds matching
  `evalPureAtom`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.CompileBytes

open MainSecurity (Fits RAMBinOp BitCodec)
open WordRAMVM.ISA (VMBulkOp VMInstr VMProg VMState VMResult fetchInstr instrFitsW memCopyRange
  memCopyRange_in memCopyRange_out memEqRange memEqRange_eq_true memLtRange memLtRange_eq_true
  vmBulkState vmStep vmRun vmRun_succ)
open WordRAMVM.Stmt (Stmt stmtCodeLen compileStmt CodeAt CodeAt_seq_left CodeAt_seq_right
  CodeAt_iteEq_branch CodeAt_iteEq_else CodeAt_iteEq_jmp CodeAt_iteEq_then
  CodeAt_iteLt_branch CodeAt_iteLt_else CodeAt_iteLt_jmp CodeAt_iteLt_then
  CodeAt_whileLt_branch CodeAt_whileLt_exitJmp CodeAt_whileLt_body CodeAt_whileLt_backJmp)
open FunVM.Syntax (FVal FVar FCost FEnv FStmt bytesLexLt bytesLtBool sampleBytes evalPureAtom)
open FunVM.Repr (ReprFVal FrameRel)
open FunVM.CompileOps (costLe seqList instrToStmt straightStmt isStraightInstr
  compileStmt_straightStmt stmtCodeLen_straightStmt StmtFitsW fits_of_le fits_of_lt_pow32
  stmtFitsW_seq_iff stmtFitsW_straightStmt stmtFitsW_iteEq stmtFitsW_iteLt stmtFitsW_whileLt
  RegionPreserved reg_le_max reg_ne_reg reg_ne_hp hp_ne_reg update_frame_pres update_above_pres
  memCopy_above_pres memCopy_frame_eq LocalStepSafe RunSafeOn FunStateOk FunPost JointReach FunTriple
  DetReach detStep1 detSafe1 detBulk1 detHeap1 detRun detRunSafe detRunBulk detRunHeap
  detStep1_fp detRun_fp detRun_append detRunSafe_append detRunBulk_append detRunHeap_append
  funTriple_of_det funTriple_straight PureAtomPre emitBox2Code emitBox3Code emitAllocHdrCode
  emitBox2Code_str_fits emitAllocHdrCode_str_fits detRun_emitBox2 detRun_emitAllocHdr
  funTriple_box2_of_pre funTriple_box3_of_pre isCoreScalarAtom compileCoreScalarOp
  stmtCodeLen_compileCoreScalarOp funTriple_coreScalarOp)
open OracleComp OracleSpec

/-! ## 1. Compact Step-Effect & Byte-Comparison Bridges -/

private theorem uint8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; simp only [UInt8.toNat] at h; congr 1; exact BitVec.eq_of_toNat_eq h

private theorem uint8_ofNat_toNat_of_lt {n : Nat} (hn : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt hn]

private theorem uint8_xor_toNat (a b : UInt8) : (a ^^^ b).toNat = RAMBinOp.eval .xor a.toNat b.toNat := by
  simp [RAMBinOp.eval, UInt8.toNat_xor]

private theorem memEqRange_bytes_eq {mem : Nat → Nat} {pa pb : Nat} {ba bb : List UInt8}
    (hlen : ba.length = bb.length)
    (ha : ∀ i (hi : i < ba.length), mem (pa + i) = ba[i].toNat)
    (hb : ∀ i (hi : i < bb.length), mem (pb + i) = bb[i].toNat) :
    memEqRange mem pa pb ba.length = decide (ba = bb) := by
  apply Bool.eq_iff_iff.mpr; rw [memEqRange_eq_true, decide_eq_true_eq]; constructor
  · intro h; refine List.ext_getElem hlen fun i hia hib => ?_
    have hi := h i hia; rw [ha i hia, hb i hib] at hi; exact uint8_eq_of_toNat_eq hi
  · intro h; subst h; intro i hi; rw [ha i hi, hb i hi]

private theorem bytesLexLt_eq_true : ∀ (ba bb : List UInt8), ba.length = bb.length →
    (bytesLexLt ba bb = true ↔
      ∃ k, ∃ (hka : k < ba.length) (hkb : k < bb.length),
        (∀ j (hja : j < k), ba[j]'(Nat.lt_trans hja hka) = bb[j]'(Nat.lt_trans hja hkb)) ∧
        ba[k].toNat < bb[k].toNat)
  | [], [], _ => by simp [bytesLexLt]
  | a :: as, b :: bs, hlen => by
      have hlen' : as.length = bs.length := Nat.succ.inj hlen
      simp only [bytesLexLt]; split_ifs with hlt heq
      · exact ⟨fun _ => ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, fun _ hj => False.elim (Nat.not_lt_zero _ hj), hlt⟩, fun _ => rfl⟩
      · subst heq; rw [bytesLexLt_eq_true as bs hlen']; constructor
        · rintro ⟨k, hka, hkb, hpre, hklt⟩
          refine ⟨k + 1, Nat.succ_lt_succ hka, Nat.succ_lt_succ hkb, fun j hj => ?_, hklt⟩
          cases j with | zero => rfl | succ j => exact hpre j (Nat.lt_of_succ_lt_succ hj)
        · rintro ⟨k, hka, hkb, hpre, hklt⟩
          cases k with | zero => exact False.elim (Nat.lt_irrefl _ hklt) | succ k =>
            exact ⟨k, Nat.lt_of_succ_lt_succ hka, Nat.lt_of_succ_lt_succ hkb, fun j hj => hpre (j + 1) (Nat.succ_lt_succ hj), hklt⟩
      · refine ⟨fun h => (by cases h), ?_⟩
        rintro ⟨k, _, _, hpre, hklt⟩
        cases k with | zero => exact False.elim (hlt hklt) | succ k => exact False.elim (heq (hpre 0 (Nat.zero_lt_succ k)))
  | [], _ :: _, hlen | _ :: _, [], hlen => by cases hlen

private theorem memLtRange_bytes_eq {mem : Nat → Nat} {pa pb : Nat} {ba bb : List UInt8}
    (hlen : ba.length = bb.length)
    (ha : ∀ i (hi : i < ba.length), mem (pa + i) = ba[i].toNat)
    (hb : ∀ i (hi : i < bb.length), mem (pb + i) = bb[i].toNat) :
    memLtRange mem pa pb ba.length = bytesLexLt ba bb := by
  apply Bool.eq_iff_iff.mpr; rw [memLtRange_eq_true, bytesLexLt_eq_true ba bb hlen]; constructor
  · rintro ⟨k, hka, hpre, hklt⟩
    have hkb : k < bb.length := hlen ▸ hka
    refine ⟨k, hka, hkb, fun j hj => uint8_eq_of_toNat_eq (by have h := hpre j hj; rwa [ha j (Nat.lt_trans hj hka), hb j (Nat.lt_trans hj hkb)] at h),
      by rwa [ha k hka, hb k hkb] at hklt⟩
  · rintro ⟨k, hka, hkb, hpre, hklt⟩
    exact ⟨k, hka, fun j hj => by rw [ha j (Nat.lt_trans hj hka), hb j (Nat.lt_trans hj hkb), hpre j hj], by rw [ha k hka, hb k hkb]; exact hklt⟩

private theorem list_getElem_drop_take {α : Type} (xs : List α) {o l i : Nat}
    (hol : o + l ≤ xs.length) (hi : i < l) :
    ((xs.drop o).take l)[i]'(by simp [List.length_take, List.length_drop]; omega) = xs[o + i]'(by omega) := by
  simp [List.getElem_take, List.getElem_drop]

private theorem ne_add_of_lt {i n k : Nat} (hi : i < n) : i ≠ n + k :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_add_right n k))
private theorem add_ne_add_of_ne {n a b : Nat} (h : a ≠ b) : n + a ≠ n + b :=
  fun heq => h (Nat.add_left_cancel heq)
private theorem ne_add_pos {n k : Nat} (hk : 0 < k) : n ≠ n + k :=
  Nat.ne_of_lt (Nat.lt_add_of_pos_right hk)
private theorem add_pos_ne {n k : Nat} (hk : 0 < k) : n + k ≠ n :=
  (ne_add_pos hk).symm
private theorem lt_add_of_lt {i n k : Nat} (hi : i < n) : i < n + k :=
  Nat.lt_of_lt_of_le hi (Nat.le_add_right n k)
private theorem add_lt_add_const {n a b : Nat} (h : a < b) : n + a < n + b :=
  Nat.add_lt_add_left h n
private theorem le_add_of_le {a b k : Nat} (h : a ≤ b) : a ≤ b + k :=
  Nat.le_trans h (Nat.le_add_right b k)
private theorem lt_of_add_add_le {p l hp i : Nat} (h : p + 2 + l ≤ hp) (hi : i < l) : p + 2 + i < hp :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (p + 2)) h
private theorem le_of_le_add_add {lo p i : Nat} (h : lo ≤ p) : lo ≤ p + 2 + i :=
  Nat.le_trans h (Nat.le_trans (Nat.le_add_right p 2) (Nat.le_add_right (p + 2) i))
private theorem add_lt_pow32 {n k : Nat} (h : n + 8 < 2 ^ 32) (hk : k < 8) : n + k < 2 ^ 32 :=
  Nat.lt_trans (Nat.add_lt_add_left hk n) h
private theorem lt_pow32_of_lt {i n : Nat} (h : n + 8 < 2 ^ 32) (hi : i < n) : i < 2 ^ 32 :=
  Nat.lt_trans (lt_add_of_lt hi) h
private theorem lt_pow32_base {n : Nat} (h : n + 8 < 2 ^ 32) : n < 2 ^ 32 :=
  Nat.lt_trans (Nat.lt_add_of_pos_right (by decide)) h
private theorem load1_le_max {p hp maxAddr : Nat} (h1 : p + 2 ≤ hp) (h2 : hp ≤ maxAddr) : p + 1 ≤ maxAddr :=
  Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) p) (Nat.le_trans h1 h2)
private theorem load1_bytes_le_max {p l hp maxAddr : Nat} (h1 : p + 2 + l ≤ hp) (h2 : hp ≤ maxAddr) : p + 1 ≤ maxAddr :=
  Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) p) (Nat.le_trans (Nat.le_add_right _ l) (Nat.le_trans h1 h2))
private theorem le_mul_one_of_le {a b : Nat} (h : a ≤ b) : a ≤ b * 1 := by
  simpa only [Nat.mul_one] using h
private theorem add_le_of_add_add_le {a b c d : Nat} (h : a + b + c ≤ d) : a + b ≤ d :=
  Nat.le_trans (Nat.le_add_right _ c) h
private theorem sub_4_eq_add_2_sub_6 (m k : Nat) : m - 4 - k = m + 2 - (6 + k) := by omega
private theorem sub_4_eq_succ_add_1_sub_6 {fuel f1 k : Nat} (hF : fuel - 1 = f1 + 1) :
    f1 - 4 - k = fuel - (6 + k) := by omega
private theorem le_fuel_of_sub_4_le {fuel f1 k : Nat} (hF : fuel - 1 = f1 + 1) (h1 : 4 ≤ f1) (h2 : k ≤ f1 - 4) :
    6 + k ≤ fuel := by omega
private theorem rand_fuel_ge4 {rem m2 : Nat} (h : 6 * (rem + 1) + 3 ≤ m2 + 2) : 4 ≤ m2 := by omega
private theorem rand_fuel_rem {rem m2 : Nat} (h : 6 * (rem + 1) + 3 ≤ m2 + 2) : 6 * rem + 3 ≤ m2 - 4 := by omega
private theorem rand_pre_fuel {n s fuel : Nat} (h1 : 14 * (n + 1) ≤ s) (h2 : s ≤ fuel + 0) :
    11 ≤ fuel ∧ 6 * n + 3 ≤ fuel - 11 := by omega
private theorem rand_fin_steps {st0 s n mult : Nat} (hLo : st0 ≤ s) (hD : s - st0 = 11 + 6 * n)
    (hM : 14 * (n + 1) ≤ mult * (n + 1)) : s + 3 - st0 ≤ mult * (n + 1) := by omega

/-- Effect of any single register-writing step (`const`/`mov`/`bin`/`load`/`bulk memEq|memLt`). -/
private theorem step_reg_write {st st' : VMState} {r v nLocals lo hp : Nat}
    (hD : st.fp + nLocals + 8 ≤ lo) (hr : r < nLocals + 8)
    (hfp : st'.fp = st.fp) (hmem : st'.mem = Function.update st.mem (st.fp + r) v) :
    st'.reg r = v ∧ (∀ i, i ≠ r → st'.reg i = st.reg i) ∧
    (∀ a, lo ≤ a → st'.mem a = st.mem a) ∧ RegionPreserved st.fp lo hp st.mem st'.mem :=
  ⟨by rw [VMState.reg, hfp, hmem, Function.update_self],
   fun i hne => by rw [VMState.reg, hfp, hmem, Function.update_of_ne (reg_ne_reg hne)]; rfl,
   fun a ha => by rw [hmem, Function.update_of_ne (by omega)],
   by rw [hmem]; exact RegionPreserved.update_frame hD hr⟩

/-- Effect of a single heap-memory store at `addr ≥ hp0 ≥ lo`. -/
private theorem step_mem_write {st st' : VMState} {addr v nLocals lo hp0 : Nat}
    (hD : st.fp + nLocals + 8 ≤ lo) (hL : lo ≤ hp0) (ha : hp0 ≤ addr)
    (hfp : st'.fp = st.fp) (hmem : st'.mem = Function.update st.mem addr v) :
    st'.mem addr = v ∧ (∀ a, a ≠ addr → st'.mem a = st.mem a) ∧
    (∀ r < nLocals + 8, st'.reg r = st.reg r) ∧ RegionPreserved st.fp lo hp0 st.mem st'.mem :=
  ⟨by rw [hmem, Function.update_self],
   fun a hne => by rw [hmem, Function.update_of_ne hne],
   fun r hr => by rw [VMState.reg, hfp, hmem, Function.update_of_ne (reg_ne_hp hD hL hr ha)]; rfl,
   by rw [hmem]; exact RegionPreserved.update_above_hp (by omega) hL ha⟩

/-- Effect of a `VMBulkOp.memcpy` into `[dst, dst + len)` with `dst ≥ hp0 ≥ lo`. -/
private theorem step_memcpy {st st' : VMState} {dst src len nLocals lo hp0 : Nat}
    (hD : st.fp + nLocals + 8 ≤ lo) (hL : lo ≤ hp0) (hdst : hp0 ≤ dst)
    (hfp : st'.fp = st.fp) (hmem : st'.mem = memCopyRange st.mem st.mem dst src len) :
    (∀ i < len, st'.mem (dst + i) = st.mem (src + i)) ∧
    (∀ a, a < dst ∨ dst + len ≤ a → st'.mem a = st.mem a) ∧
    (∀ r < nLocals + 8, st'.reg r = st.reg r) ∧ RegionPreserved st.fp lo hp0 st.mem st'.mem :=
  ⟨fun i hi => by rw [hmem, memCopyRange_in _ _ _ _ _ _ hi],
   fun a hout => by rw [hmem, memCopyRange_out _ _ _ _ _ _ hout],
   fun r hr => by rw [VMState.reg, hfp, hmem, memCopy_frame_eq hD hL hdst hr]; rfl,
   by rw [hmem]; exact RegionPreserved.memCopy_above_hp (by omega) hL hdst⟩

/-- Finish any allocating op with `.mov d ptrReg` once `ReprFVal` holds at `st0.hp`. -/
private theorem step_finish_mov {w nLocals lo hp1 maxAddr d ptrReg : Nat}
    {st0 st : VMState} {env : FEnv} {v : FVal}
    (hd : d < nLocals) (hPtr : ptrReg < nLocals + 8)
    (hD : st0.fp + nLocals + 8 ≤ lo) (hLo : lo ≤ st0.hp) (hHpLe : st0.hp ≤ hp1) (hHpM : hp1 ≤ maxAddr)
    (hFrame : FrameRel w st0.mem st0.fp lo st0.hp nLocals env)
    (hFp : st.fp = st0.fp) (hHp : st.hp = hp1) (hPtrEq : st.reg ptrReg = st0.hp)
    (hLoc : ∀ i < nLocals, st.reg i = st0.reg i)
    (hPres : RegionPreserved st0.fp lo st0.hp st0.mem st.mem)
    (hRepr : ReprFVal w st.mem lo hp1 st0.hp v) :
    let st' := detStep1 st (.mov d ptrReg)
    detSafe1 w maxAddr st (.mov d ptrReg) ∧ st'.hp = hp1 ∧
    RegionPreserved st0.fp lo st0.hp st0.mem st'.mem ∧
    FrameRel w st'.mem st0.fp lo hp1 nLocals (Function.update env d v) := by
  have hR : ∀ r < nLocals + 8, st0.fp + r ≤ maxAddr := fun r hr => reg_le_max hD (Nat.le_trans hLo hHpLe) hHpM hr
  have hDlt : d < nLocals + 8 := Nat.lt_trans hd (by omega)
  have hM : (detStep1 st (.mov d ptrReg)).mem = Function.update st.mem (st0.fp + d) st0.hp := by
    dsimp [detStep1, VMState.setReg]; rw [hFp, hPtrEq]
  have hPres' : RegionPreserved st0.fp lo st0.hp st0.mem (detStep1 st (.mov d ptrReg)).mem :=
    hPres.trans (Nat.le_refl _) (by rw [hM]; exact RegionPreserved.update_frame hD hDlt)
  exact ⟨⟨by rw [hFp]; exact hR d hDlt, by rw [hFp]; exact hR ptrReg hPtr⟩, hHp, hPres',
    hFrame.update_with_heap hHpLe hPres'.2
      (fun i hi hne => by rw [hM, Function.update_of_ne (reg_ne_reg hne)]; have h := hLoc i hi; rw [VMState.reg, VMState.reg, hFp] at h; exact h)
      (by rw [hM, Function.update_self]) (by rw [hM]; exact FrameRel.frame_disjoint hD hDlt hRepr)⟩

private theorem detRun_pair_safe {w maxAddr : Nat} {i1 i2 : VMInstr} {st : VMState}
    (h1 : detSafe1 w maxAddr st i1) (h2 : detSafe1 w maxAddr (detStep1 st i1) i2) :
    detRunSafe w maxAddr [i1, i2] st := ⟨h1, h2, trivial⟩

/-- Opaque-state wrapper around `detRun_emitAllocHdr`: isolates `detRun (emitAllocHdrCode ...)`
behind an existential `VMState` variable so subsequent `detStep1` proofs never unfold the 6-step
allocator during `isDefEq`, and normalizes `fp`/`hp`/`len` to the caller's `st0`. -/
private theorem detRun_emitAllocHdr_wrap {w nLocals tag lenReg ptrReg lo maxAddr len : Nat}
    {st0 st : VMState} (hLen : lenReg < nLocals + 6) (hPtrHi : ptrReg < nLocals + 6)
    (hNe : ptrReg ≠ lenReg) (hTag : Fits w tag)
    (hD : st0.fp + nLocals + 8 ≤ lo) (hLo : lo ≤ st0.hp)
    (hFp : st.fp = st0.fp) (hHp : st.hp = st0.hp) (hLenEq : st.reg lenReg = len)
    (hHpN : st0.hp + (2 + len) ≤ maxAddr) (hFitMax : Fits w maxAddr) :
    ∃ st' : VMState, st' = detRun (emitAllocHdrCode nLocals tag lenReg ptrReg) st ∧
      detRunSafe w maxAddr (emitAllocHdrCode nLocals tag lenReg ptrReg) st ∧
      detRunBulk (emitAllocHdrCode nLocals tag lenReg ptrReg) st = 0 ∧
      detRunHeap (emitAllocHdrCode nLocals tag lenReg ptrReg) st = 2 + len ∧
      st'.fp = st0.fp ∧ st'.hp = st0.hp + (2 + len) ∧ st'.steps = st.steps + 6 ∧
      st'.reg ptrReg = st0.hp ∧
      (∀ r < nLocals + 6, r ≠ ptrReg → st'.reg r = st.reg r) ∧
      st'.mem st0.hp = tag ∧ st'.mem (st0.hp + 1) = len ∧
      RegionPreserved st0.fp lo st0.hp st.mem st'.mem := by
  obtain ⟨hSf, hBk, hHpB, hHp', hPtr, hReg, hTagM, hLenM, hPres⟩ :=
    detRun_emitAllocHdr (tag := tag) (lenReg := lenReg) (ptrReg := ptrReg) (lo := lo) (st := st)
      hLen hPtrHi hNe hTag (hFp ▸ hD) (hHp ▸ hLo) (by rw [hHp, hLenEq]; exact hHpN) hFitMax
  rw [hLenEq] at hHpB hHp' hLenM
  rw [hHp] at hHp' hPtr hTagM hLenM hPres
  rw [hFp] at hPres
  exact ⟨detRun (emitAllocHdrCode nLocals tag lenReg ptrReg) st, rfl, hSf, hBk, hHpB,
    (detRun_fp _ _).trans hFp, hHp', rfl, hPtr, hReg, hTagM, hLenM, hPres⟩

section WithOracle
variable {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

/-! ## 2. Variable-Length Core Operations (`mkTuple`, `setField`) -/

@[expose] def mkTupleStores (curReg oneReg : Nat) : List FVar → List VMInstr
  | [] => []
  | a :: rest => .store curReg 2 a :: .bin .add curReg curReg oneReg :: mkTupleStores curReg oneReg rest

private theorem mkTupleStores_length (curReg oneReg : Nat) (args : List FVar) :
    (mkTupleStores curReg oneReg args).length = 2 * args.length := by
  induction args with | nil => rfl | cons _ _ ih => simp [mkTupleStores, ih]; omega

private theorem mkTupleStores_str_fits {w nLocals curReg oneReg : Nat} (hw : 64 ≤ w)
    (hLoc : nLocals + 8 < 2 ^ 32) (hCur : curReg < nLocals + 8) (hOne : oneReg < nLocals + 8)
    {args : List FVar} (hArgs : ∀ a ∈ args, (a : Nat) < nLocals) :
    ∀ ins ∈ mkTupleStores curReg oneReg args, isStraightInstr ins ∧ instrFitsW w ins := by
  induction args with
  | nil => intro _ hm; cases hm
  | cons a rest ih =>
      intro ins hm; simp only [mkTupleStores, List.mem_cons] at hm
      have ha : a < nLocals := hArgs a List.mem_cons_self
      rcases hm with rfl | rfl | hm
      · exact ⟨trivial, fits_of_lt_pow32 hw (by omega), fits_of_lt_pow32 hw (by omega),
          fits_of_lt_pow32 hw (Nat.lt_trans ha (Nat.lt_trans (Nat.lt_add_of_pos_right (by decide)) hLoc))⟩
      · exact ⟨trivial, fits_of_lt_pow32 hw (by omega), fits_of_lt_pow32 hw (by omega), by omega⟩
      · exact ih (fun x hx => hArgs x (List.mem_cons_of_mem _ hx)) ins hm

private theorem detRun_mkTupleStores {w nLocals lo hp0 maxAddr : Nat}
    (args : List FVar) (hArgs : ∀ a ∈ args, (a : Nat) < nLocals) :
    ∀ (st : VMState) (ptr idx : Nat),
      st.fp + nLocals + 8 ≤ lo → lo ≤ hp0 → hp0 ≤ ptr → ptr + 2 + idx + args.length ≤ st.hp →
      st.hp ≤ maxAddr → Fits w maxAddr →
      st.reg (nLocals + 2) = ptr + idx → st.reg (nLocals + 3) = 1 →
      let code := mkTupleStores (nLocals + 2) (nLocals + 3) args
      let st' := detRun code st
      detRunSafe w maxAddr code st ∧ detRunBulk code st = 0 ∧ detRunHeap code st = 0 ∧
      st'.hp = st.hp ∧ (∀ r < nLocals + 2, st'.reg r = st.reg r) ∧
      RegionPreserved st.fp lo hp0 st.mem st'.mem ∧
      (∀ a, lo ≤ a → a < ptr + 2 + idx → st'.mem a = st.mem a) ∧
      (∀ k (hk : k < args.length), st'.mem (ptr + 2 + idx + k) = st.reg args[k]) := by
  induction args with
  | nil =>
      intro st _ _ _ _ _ _ _ _ _ _
      exact ⟨trivial, rfl, rfl, rfl, fun _ _ => rfl, RegionPreserved.refl _ _ _ _, fun _ _ _ => rfl, fun k hk => False.elim (Nat.not_lt_zero _ hk)⟩
  | cons a rest ih =>
      intro st ptr idx hD hLo hPtr hBound hHpM hFitMax hCur hOne
      have ha : a < nLocals := hArgs a List.mem_cons_self
      have hRest : ∀ x ∈ rest, (x : Nat) < nLocals := fun x hx => hArgs x (List.mem_cons_of_mem _ hx)
      have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hD (Nat.le_trans hLo (by omega)) hHpM hr
      let st1 := detStep1 st (.store (nLocals + 2) 2 a)
      let st2 := detStep1 st1 (.bin .add (nLocals + 2) (nLocals + 2) (nLocals + 3))
      obtain ⟨h1Wr, h1Ne, h1Reg, h1Pres⟩ := step_mem_write (st := st) (st' := st1) (addr := ptr + 2 + idx) (v := st.reg a) (hp0 := hp0)
        hD hLo (by omega) rfl (by dsimp [st1, detStep1, VMState.writeMem]; rw [hCur, show ptr + idx + 2 = ptr + 2 + idx by omega])
      obtain ⟨h2Cur, h2Ne, h2Heap, h2Pres⟩ := step_reg_write (st := st1) (st' := st2) (r := nLocals + 2) (v := ptr + (idx + 1)) (hp := hp0)
        hD (add_lt_add_const (by decide)) rfl (by dsimp [st2, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h1Reg _ (add_lt_add_const (by decide)), h1Reg _ (add_lt_add_const (by decide)), hCur, hOne]; rfl)
      have h2One : st2.reg (nLocals + 3) = 1 := (h2Ne (nLocals + 3) (add_ne_add_of_ne (by decide))).trans ((h1Reg _ (add_lt_add_const (by decide))).trans hOne)
      have h2Reg : ∀ r < nLocals + 2, st2.reg r = st.reg r := fun r hr => (h2Ne r (Nat.ne_of_lt hr)).trans (h1Reg r (Nat.lt_trans hr (add_lt_add_const (by decide))))
      obtain ⟨hSf, hBk, hHp, hHpEq, hRegR, hPresR, hLowR, hElemR⟩ :=
        ih hRest st2 ptr (idx + 1) hD hLo hPtr (by change _ ≤ st.hp; simp only [List.length_cons] at hBound; omega) hHpM hFitMax h2Cur h2One
      have hSf1 : detSafe1 w maxAddr st (.store (nLocals + 2) 2 a) :=
        ⟨hR _ (add_lt_add_const (by decide)), hR _ (lt_add_of_lt ha), by rw [hCur]; simp only [List.length_cons] at hBound; omega⟩
      have hSf2 : detSafe1 w maxAddr st1 (.bin .add (nLocals + 2) (nLocals + 2) (nLocals + 3)) :=
        ⟨hR _ (by omega), hR _ (by omega), hR _ (by omega), fits_of_le (by rw [RAMBinOp.eval, h1Reg _ (by omega), h1Reg _ (by omega), hCur, hOne]; simp at hBound; omega) hFitMax⟩
      refine ⟨⟨hSf1, hSf2, hSf⟩, by simpa [mkTupleStores, detRunBulk, detBulk1] using hBk,
        by simpa [mkTupleStores, detRunHeap, detHeap1] using hHp, hHpEq,
        fun r hr => (hRegR r hr).trans (h2Reg r hr),
        (h1Pres.trans (Nat.le_refl _) h2Pres).trans (Nat.le_refl _) hPresR,
        fun x hx1 hx2 => (hLowR x hx1 (by omega)).trans ((h2Heap x hx1).trans (h1Ne x (by omega))),
        fun k hk => ?_⟩
      cases k with
      | zero =>
          change (detRun (mkTupleStores (nLocals + 2) (nLocals + 3) rest) st2).mem (ptr + 2 + idx) = st.reg a
          rw [hLowR _ (by omega) (by omega), h2Heap _ (by omega), h1Wr]
      | succ k =>
          change (detRun (mkTupleStores (nLocals + 2) (nLocals + 3) rest) st2).mem (ptr + 2 + idx + (k + 1)) = _
          rw [show ptr + 2 + idx + (k + 1) = ptr + 2 + (idx + 1) + k by omega, hElemR k (Nat.lt_of_succ_lt_succ hk)]
          exact h2Reg _ (Nat.lt_trans (hRest _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hk))) (by omega))

@[expose] def compileMkTuple (nLocals d : Nat) (args : List FVar) : Stmt :=
  straightStmt ([.const nLocals args.length] ++ emitAllocHdrCode nLocals 4 nLocals (nLocals + 1) ++
    [.mov (nLocals + 2) (nLocals + 1), .const (nLocals + 3) 1] ++
    mkTupleStores (nLocals + 2) (nLocals + 3) args ++ [.mov d (nLocals + 1)])

theorem stmtCodeLen_compileMkTuple (nLocals d : Nat) (args : List FVar) :
    stmtCodeLen (compileMkTuple nLocals d args) = 10 + 2 * args.length := by
  have hM : ∀ x ∈ mkTupleStores (nLocals + 2) (nLocals + 3) args, isStraightInstr x := by
    induction args with | nil => intro _ h; cases h | cons _ _ ih => intro x h; simp [mkTupleStores] at h; rcases h with rfl | rfl | h <;> first | trivial | exact ih x h
  rw [compileMkTuple, stmtCodeLen_straightStmt]
  · simp [emitAllocHdrCode, mkTupleStores_length]; omega
  · intro ins hm; simp only [emitAllocHdrCode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ((((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)) | hm) | rfl) <;> first | trivial | exact hM ins hm

theorem funTriple_mkTuple {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult d : Nat}
    {prog : VMProg} {args : List FVar} (hw : 64 ≤ w) (hMult : 10 ≤ stepMult) (hLoc : nLocals + 8 < 2 ^ 32)
    (hd : d < nLocals) (hArgs : ∀ a ∈ args, (a : Nat) < nLocals) (hFitLen : Fits w args.length) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (compileMkTuple nLocals d args) (fun env => pure (evalPureAtom (.mkTuple d args) env)) (PureAtomPre w nLocals (.mkTuple d args)) := by
  have hF32 : ∀ r, r < nLocals + 8 → Fits w r := fun r hr => fits_of_lt_pow32 hw (Nat.lt_trans hr hLoc)
  have hAH := emitAllocHdrCode_str_fits (w := w) (nLocals := nLocals) (tag := 4) (lenReg := nLocals) (ptrReg := nLocals + 1) hw (Nat.lt_add_of_pos_right (by decide)) (add_lt_add_const (by decide)) hLoc (fits_of_lt_pow32 hw (by decide))
  have hMS := mkTupleStores_str_fits (w := w) (nLocals := nLocals) (curReg := nLocals + 2) (oneReg := nLocals + 3) hw hLoc (add_lt_add_const (by decide)) (add_lt_add_const (by decide)) hArgs
  have hSF : ∀ ins ∈ ([.const nLocals args.length] ++ emitAllocHdrCode nLocals 4 nLocals (nLocals + 1) ++
      [.mov (nLocals + 2) (nLocals + 1), .const (nLocals + 3) 1] ++
      mkTupleStores (nLocals + 2) (nLocals + 3) args ++ [.mov d (nLocals + 1)]), isStraightInstr ins ∧ instrFitsW w ins := by
    intro ins hm; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ((((rfl | h) | (rfl | rfl)) | h) | rfl)
    · exact ⟨trivial, hF32 nLocals (Nat.lt_add_of_pos_right (by decide)), hFitLen⟩
    · exact hAH ins h
    · exact ⟨trivial, hF32 (nLocals + 2) (add_lt_add_const (by decide)), hF32 (nLocals + 1) (add_lt_add_const (by decide))⟩
    · exact ⟨trivial, hF32 (nLocals + 3) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩
    · exact hMS ins h
    · exact ⟨trivial, hF32 d (lt_add_of_lt hd), hF32 (nLocals + 1) (add_lt_add_const (by decide))⟩
  refine funTriple_straight (fun i hi => (hSF i hi).1) (fun i hi => (hSF i hi).2) fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ hHp => ?_
  simp only [evalPureAtom, Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
  have hD := hOk.hDisj; have hLo := hOk.hLoHp; have hHpM := hOk.hHpMax
  have hHpN : st.hp + (2 + args.length) ≤ maxAddr := Nat.le_trans (Nat.add_le_add_left hCle.2.2.2 st.hp) hHp
  have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hD hLo hHpM hr
  let c0 : List VMInstr := [.const nLocals args.length]
  let c1 := emitAllocHdrCode nLocals 4 nLocals (nLocals + 1)
  let c2 : List VMInstr := [.mov (nLocals + 2) (nLocals + 1), .const (nLocals + 3) 1]
  let c3 := mkTupleStores (nLocals + 2) (nLocals + 3) args
  let c4 : List VMInstr := [.mov d (nLocals + 1)]
  let st1 := detRun c0 st
  obtain ⟨h1s0, h1Ne, _, h1Pres⟩ := step_reg_write (st := st) (st' := st1) (r := nLocals) (v := args.length) (hp := st.hp) hD (Nat.lt_add_of_pos_right (by decide)) rfl rfl
  obtain ⟨st2, hst2, hSf1, hBk1, hHp1B, h2Fp, h2Hp, _, h2s1, h2Reg, h2Tag, h2Len, h2Pres⟩ :=
    detRun_emitAllocHdr_wrap (tag := 4) (lenReg := nLocals) (ptrReg := nLocals + 1) (lo := lo) (st0 := st) (st := st1)
      (Nat.lt_add_of_pos_right (by decide)) (add_lt_add_const (by decide)) (add_pos_ne (by decide)) (fits_of_lt_pow32 hw (by decide)) hD hLo rfl rfl h1s0 hHpN hOk.hFitMax
  have h2D : st2.fp + nLocals + 8 ≤ lo := h2Fp ▸ hD
  have hR2 : ∀ r < nLocals + 8, st2.fp + r ≤ maxAddr := fun r hr => h2Fp ▸ hR r hr
  let st2a := detStep1 st2 (.mov (nLocals + 2) (nLocals + 1))
  let st3 := detStep1 st2a (.const (nLocals + 3) 1); let st4 := detRun c3 st3; let st5 := detStep1 st4 (.mov d (nLocals + 1))
  obtain ⟨h2as2, h2aNe, h2aHeap, h2aPres⟩ := step_reg_write (st := st2) (st' := st2a) (r := nLocals + 2) (v := st.hp) (hp := st.hp) h2D (add_lt_add_const (by decide)) rfl (by dsimp [st2a, detStep1, VMState.setReg]; rw [h2s1])
  obtain ⟨h3s3, h3Ne, h3Heap, h3Pres⟩ := step_reg_write (st := st2a) (st' := st3) (r := nLocals + 3) (v := 1) (hp := st.hp) h2D (add_lt_add_const (by decide)) rfl rfl
  have h3s2 : st3.reg (nLocals + 2) = st.hp := (h3Ne _ (add_ne_add_of_ne (by decide))).trans h2as2
  have h3Reg : ∀ r < nLocals + 2, st3.reg r = st2.reg r := fun r hr => (h3Ne r (Nat.ne_of_lt (Nat.lt_trans hr (add_lt_add_const (by decide))))).trans (h2aNe r (Nat.ne_of_lt hr))
  obtain ⟨hSf3, hBk3, hHp3, h4Hp, h4Reg, h4Pres, h4Low, h4Elems⟩ :=
    detRun_mkTupleStores args hArgs st3 st.hp 0 h2D hLo (Nat.le_refl _) (by change st.hp + 2 + 0 + args.length ≤ st2.hp; rw [h2Hp, Nat.add_zero, Nat.add_assoc]) (by change st2.hp ≤ maxAddr; rw [h2Hp]; exact hHpN) hOk.hFitMax h3s2 h3s3
  have h4Fp : st4.fp = st.fp := (detRun_fp _ _).trans h2Fp
  have hPres04 : RegionPreserved st.fp lo st.hp st.mem st4.mem :=
    ((h1Pres.trans (Nat.le_refl _) h2Pres).trans (Nat.le_refl _) (by rw [← h2Fp]; exact h2aPres.trans (Nat.le_refl _) h3Pres)).trans (Nat.le_refl _) (by rw [← h2Fp]; exact h4Pres)
  have h4Loc : ∀ i < nLocals, st4.reg i = st.reg i := fun i hi =>
    (h4Reg i (lt_add_of_lt hi)).trans ((h3Reg i (lt_add_of_lt hi)).trans ((h2Reg i (lt_add_of_lt hi) (ne_add_of_lt hi)).trans (h1Ne i (Nat.ne_of_lt hi))))
  have hRepr4 : ReprFVal w st4.mem lo (st.hp + (2 + args.length)) st.hp (.tuple (args.map env)) :=
    .tuple hLo (by simp only [List.length_map]; exact Nat.le_of_eq (Nat.add_assoc ..)) (by rw [h4Low _ hLo (Nat.lt_add_of_pos_right (by decide)), h3Heap _ hLo, h2aHeap _ hLo, h2Tag])
      (by rw [h4Low _ (le_add_of_le hLo) (add_lt_add_const (by decide)), h3Heap _ (le_add_of_le hLo), h2aHeap _ (le_add_of_le hLo), h2Len, List.length_map])
      (by simp; exact hFitLen) (fun i hi => by
        simp only [List.length_map] at hi
        have hai0 : args[i] < nLocals := hArgs _ (List.getElem_mem hi)
        rw [show st.hp + 2 + i = st.hp + 2 + 0 + i by rw [Nat.add_zero], h4Elems i hi,
          h3Reg _ (lt_add_of_lt hai0), h2Reg _ (lt_add_of_lt hai0) (ne_add_of_lt hai0), h1Ne _ (Nat.ne_of_lt hai0), List.getElem_map]
        exact (hOk.hFrame args[i] hai0).agree hPres04.2 (Nat.le_add_right _ _))
  obtain ⟨hSf4, h5Hp, hPres05, hFrame5⟩ := step_finish_mov hd (add_lt_add_const (by decide)) hD hLo (Nat.le_add_right _ _) hHpN hOk.hFrame h4Fp (h4Hp.trans h2Hp)
    ((h4Reg (nLocals + 1) (add_lt_add_const (by decide))).trans ((h3Reg (nLocals + 1) (add_lt_add_const (by decide))).trans h2s1)) h4Loc hPres04 hRepr4
  have hRunEq : detRun (c0 ++ c1 ++ c2 ++ c3 ++ c4) st = st5 := by
    simp only [detRun_append]; rw [← hst2]; rfl
  exact ⟨Function.update env d (.tuple (args.map env)), { steps := args.length + 1, heap := 2 + args.length },
    by simp [evalPureAtom], hCle,
    by have hMul := Nat.mul_le_mul_right (args.length + 1) hMult; simp [emitAllocHdrCode, mkTupleStores_length]; omega,
    by simp only [detRunSafe_append, detRun_append]; rw [← hst2]
       exact ⟨⟨⟨⟨⟨⟨hFitLen, hR _ (Nat.lt_add_of_pos_right (by decide))⟩, trivial⟩, hSf1⟩,
         detRun_pair_safe ⟨hR2 _ (add_lt_add_const (by decide)), hR2 _ (add_lt_add_const (by decide))⟩ ⟨fits_of_lt_pow32 hw (by decide), hR2 _ (add_lt_add_const (by decide))⟩⟩, hSf3⟩, ⟨hSf4, trivial⟩⟩,
    by simp only [detRunBulk_append, detRun_append]; rw [← hst2, hBk1, show detRun [.mov (nLocals + 2) (nLocals + 1), .const (nLocals + 3) 1] st2 = st3 from rfl, hBk3]; rfl,
    by simp only [detRunHeap_append, detRun_append]; rw [← hst2, hHp1B, show detRun [.mov (nLocals + 2) (nLocals + 1), .const (nLocals + 3) 1] st2 = st3 from rfl, hHp3]; dsimp only [c0, c2, c4, detRunHeap, detHeap1]; simp only [Nat.add_zero, Nat.zero_add]; exact Nat.le_refl _,
    by rw [hRunEq, h5Hp]; exact hHpN, by rw [hRunEq]; exact hPres05, by rw [hRunEq, h5Hp]; exact hFrame5⟩

@[expose] def compileSetField (nLocals d src idx val : Nat) : Stmt :=
  straightStmt ([.load nLocals src 1] ++ emitAllocHdrCode nLocals 4 nLocals (nLocals + 1) ++
    [.const (nLocals + 2) 2, .bin .add (nLocals + 3) (nLocals + 1) (nLocals + 2),
     .bin .add (nLocals + 4) src (nLocals + 2), .bulk .memcpy (nLocals + 3) (nLocals + 4) nLocals,
     .const (nLocals + 5) idx, .bin .add (nLocals + 3) (nLocals + 3) (nLocals + 5),
     .store (nLocals + 3) 0 val, .mov d (nLocals + 1)])

theorem stmtCodeLen_compileSetField (nLocals d src idx val : Nat) :
    stmtCodeLen (compileSetField nLocals d src idx val) = 15 := by
  simp [compileSetField, emitAllocHdrCode, straightStmt, seqList, instrToStmt, stmtCodeLen]

theorem funTriple_setField {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult d src idx val : Nat}
    {prog : VMProg} (hw : 64 ≤ w) (hMult : 15 ≤ stepMult) (hLoc : nLocals + 8 < 2 ^ 32)
    (hd : d < nLocals) (hs : src < nLocals) (hv : val < nLocals) (hFitI : Fits w idx) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (compileSetField nLocals d src idx val) (fun env => pure (evalPureAtom (.setField d src idx val) env))
      (PureAtomPre w nLocals (.setField d src idx val)) := by
  have hF32 : ∀ r, r < nLocals + 8 → Fits w r := fun r hr => fits_of_lt_pow32 hw (Nat.lt_trans hr hLoc)
  have hAH := emitAllocHdrCode_str_fits (w := w) (nLocals := nLocals) (tag := 4) (lenReg := nLocals) (ptrReg := nLocals + 1) hw (Nat.lt_add_of_pos_right (by decide)) (add_lt_add_const (by decide)) hLoc (fits_of_lt_pow32 hw (by decide))
  have hSF : ∀ ins ∈ ([.load nLocals src 1] ++ emitAllocHdrCode nLocals 4 nLocals (nLocals + 1) ++
      [.const (nLocals + 2) 2, .bin .add (nLocals + 3) (nLocals + 1) (nLocals + 2),
       .bin .add (nLocals + 4) src (nLocals + 2), .bulk .memcpy (nLocals + 3) (nLocals + 4) nLocals,
       .const (nLocals + 5) idx, .bin .add (nLocals + 3) (nLocals + 3) (nLocals + 5),
       .store (nLocals + 3) 0 val, .mov d (nLocals + 1)]), isStraightInstr ins ∧ instrFitsW w ins := by
    intro ins hm; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ((rfl | h) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨trivial, hF32 nLocals (Nat.lt_add_of_pos_right (by decide)), hF32 src (lt_add_of_lt hs), fits_of_lt_pow32 hw (by decide)⟩
    · exact hAH ins h
    · exact ⟨trivial, hF32 (nLocals + 2) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 3) (add_lt_add_const (by decide)), hF32 (nLocals + 1) (add_lt_add_const (by decide)), add_lt_pow32 hLoc (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 4) (add_lt_add_const (by decide)), hF32 src (lt_add_of_lt hs), add_lt_pow32 hLoc (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 3) (add_lt_add_const (by decide)), hF32 (nLocals + 4) (add_lt_add_const (by decide)), lt_pow32_base hLoc⟩
    · exact ⟨trivial, hF32 (nLocals + 5) (add_lt_add_const (by decide)), hFitI⟩
    · exact ⟨trivial, hF32 (nLocals + 3) (add_lt_add_const (by decide)), hF32 (nLocals + 3) (add_lt_add_const (by decide)), add_lt_pow32 hLoc (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 3) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide), hF32 val (lt_add_of_lt hv)⟩
    · exact ⟨trivial, hF32 d (lt_add_of_lt hd), hF32 (nLocals + 1) (add_lt_add_const (by decide))⟩
  refine funTriple_straight (fun i hi => (hSF i hi).1) (fun i hi => (hSF i hi).2) fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ hHp => ?_
  dsimp only [evalPureAtom] at hEv; cases hS : env src with
  | tuple vs =>
      rw [hS] at hEv; dsimp only at hEv; split_ifs at hEv with hlt
      · simp only [Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
        obtain ⟨hTlo, hThi, _, hTlen, hFitL, hElems⟩ := ReprFVal.tuple_iff.mp (hS ▸ hOk.hFrame src hs)
        have hD := hOk.hDisj; have hLo := hOk.hLoHp; have hHpM := hOk.hHpMax
        have hHpN : st.hp + (2 + vs.length) ≤ maxAddr := Nat.le_trans (Nat.add_le_add_left hCle.2.2.2 st.hp) hHp
        have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hD hLo hHpM hr
        let pSrc := st.reg src
        change lo ≤ pSrc at hTlo; change pSrc + 2 + vs.length ≤ st.hp at hThi
        let st1 := detStep1 st (.load nLocals src 1)
        obtain ⟨h1s0, h1Ne, _, h1Pres⟩ := step_reg_write (st := st) (st' := st1) (r := nLocals) (v := vs.length) (hp := st.hp) hD (Nat.lt_add_of_pos_right (by decide)) rfl (by dsimp [st1, detStep1, VMState.setReg, VMState.reg]; rw [hTlen])
        obtain ⟨st2, hst2, hSf1, hBk1, hHp1B, h2Fp, h2Hp, _, h2s1, h2Reg, h2Tag, h2Len, h2Pres⟩ :=
          detRun_emitAllocHdr_wrap (tag := 4) (lenReg := nLocals) (ptrReg := nLocals + 1) (lo := lo) (st0 := st) (st := st1)
            (Nat.lt_add_of_pos_right (by decide)) (add_lt_add_const (by decide)) (add_pos_ne (by decide)) (fits_of_lt_pow32 hw (by decide)) hD hLo rfl rfl h1s0 hHpN hOk.hFitMax
        have h2D : st2.fp + nLocals + 8 ≤ lo := h2Fp ▸ hD
        have hR2 : ∀ r < nLocals + 8, st2.fp + r ≤ maxAddr := fun r hr => h2Fp ▸ hR r hr
        let st3 := detStep1 st2 (.const (nLocals + 2) 2)
        let st4 := detStep1 st3 (.bin .add (nLocals + 3) (nLocals + 1) (nLocals + 2))
        let st5 := detStep1 st4 (.bin .add (nLocals + 4) src (nLocals + 2))
        have h2s0 : st2.reg nLocals = vs.length := (h2Reg nLocals (Nat.lt_add_of_pos_right (by decide)) (ne_add_pos (by decide))).trans h1s0
        have h2Loc : ∀ i < nLocals, st2.reg i = st.reg i := fun i hi => (h2Reg i (lt_add_of_lt hi) (ne_add_of_lt hi)).trans (h1Ne i (Nat.ne_of_lt hi))
        obtain ⟨h3s2, h3Ne, h3Heap, h3Pres⟩ := step_reg_write (st := st2) (st' := st3) (r := nLocals + 2) (v := 2) (hp := st.hp) h2D (add_lt_add_const (by decide)) rfl rfl
        obtain ⟨h4s3, h4Ne, h4Heap, h4Pres⟩ := step_reg_write (st := st3) (st' := st4) (r := nLocals + 3) (v := st.hp + 2) (hp := st.hp) h2D (add_lt_add_const (by decide)) rfl
          (by dsimp [st4, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h3Ne _ (add_ne_add_of_ne (by decide)), h2s1, h3s2])
        obtain ⟨h5s4, h5Ne, h5Heap, h5Pres⟩ := step_reg_write (st := st4) (st' := st5) (r := nLocals + 4) (v := pSrc + 2) (hp := st.hp) h2D (add_lt_add_const (by decide)) rfl
          (by dsimp [st5, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h4Ne _ (ne_add_of_lt hs), h3Ne _ (ne_add_of_lt hs), h2Loc src hs, h4Ne _ (add_ne_add_of_ne (by decide)), h3s2])
        have h5s3 : st5.reg (nLocals + 3) = st.hp + 2 := (h5Ne _ (add_ne_add_of_ne (by decide))).trans h4s3
        have h5s0 : st5.reg nLocals = vs.length := (h5Ne _ (ne_add_pos (by decide))).trans ((h4Ne _ (ne_add_pos (by decide))).trans ((h3Ne _ (ne_add_pos (by decide))).trans h2s0))
        obtain ⟨st6, hst6⟩ : ∃ x, x = detStep1 st5 (.bulk .memcpy (nLocals + 3) (nLocals + 4) nLocals) := ⟨_, rfl⟩
        have h6Fp : st6.fp = st2.fp := by rw [hst6]; rfl
        have h6Hp : st6.hp = st.hp + (2 + vs.length) := by rw [hst6]; exact h2Hp
        have h6D : st6.fp + nLocals + 8 ≤ lo := h6Fp ▸ h2D
        have hR6 : ∀ r < nLocals + 8, st6.fp + r ≤ maxAddr := fun r hr => h6Fp ▸ hR2 r hr
        let st7 := detStep1 st6 (.const (nLocals + 5) idx)
        let st8 := detStep1 st7 (.bin .add (nLocals + 3) (nLocals + 3) (nLocals + 5))
        let st9 := detStep1 st8 (.store (nLocals + 3) 0 val)
        let st10 := detStep1 st9 (.mov d (nLocals + 1))
        obtain ⟨h6In, h6Out, h6Reg, h6Pres⟩ := step_memcpy (st := st5) (st' := st6) (dst := st.hp + 2) (src := pSrc + 2) (len := vs.length) (hp0 := st.hp)
          h2D hLo (Nat.le_add_right _ 2) h6Fp (by rw [hst6]; dsimp [detStep1, vmBulkState]; rw [h5s3, h5s4, h5s0])
        obtain ⟨h7s5, h7Ne, h7Heap, h7Pres⟩ := step_reg_write (st := st6) (st' := st7) (r := nLocals + 5) (v := idx) (hp := st.hp) h6D (add_lt_add_const (by decide)) rfl rfl
        obtain ⟨h8s3, h8Ne, h8Heap, h8Pres⟩ := step_reg_write (st := st7) (st' := st8) (r := nLocals + 3) (v := st.hp + 2 + idx) (hp := st.hp) h6D (add_lt_add_const (by decide)) rfl
          (by dsimp [st8, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h7Ne _ (add_ne_add_of_ne (by decide)), h6Reg _ (add_lt_add_const (by decide)), h5s3, h7s5])
        have h8val : st8.reg val = st.reg val := (h8Ne _ (ne_add_of_lt hv)).trans ((h7Ne _ (ne_add_of_lt hv)).trans ((h6Reg _ (lt_add_of_lt hv)).trans ((h5Ne _ (ne_add_of_lt hv)).trans ((h4Ne _ (ne_add_of_lt hv)).trans ((h3Ne _ (ne_add_of_lt hv)).trans (h2Loc val hv))))))
        obtain ⟨h9Wr, h9Ne, h9Reg, h9Pres⟩ := step_mem_write (st := st8) (st' := st9) (addr := st.hp + 2 + idx) (v := st.reg val) (hp0 := st.hp)
          h6D hLo (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ idx)) rfl (by dsimp [st9, detStep1, VMState.writeMem]; rw [h8s3, Nat.add_zero, h8val])
        have h6Fp0 : st6.fp = st.fp := h6Fp.trans h2Fp
        have hPres09 : RegionPreserved st.fp lo st.hp st.mem st9.mem :=
          (((((((h1Pres.trans (Nat.le_refl _) h2Pres).trans (Nat.le_refl _) (by rw [← h2Fp]; exact h3Pres)).trans (Nat.le_refl _) (by rw [← h2Fp]; exact h4Pres)).trans (Nat.le_refl _) (by rw [← h2Fp]; exact h5Pres)).trans (Nat.le_refl _) (by rw [← h2Fp]; exact h6Pres)).trans (Nat.le_refl _) (by rw [← h6Fp0]; exact h7Pres)).trans (Nat.le_refl _) (by rw [← h6Fp0]; exact h8Pres)).trans (Nat.le_refl _) (by rw [← h6Fp0]; exact h9Pres)
        have h9Loc : ∀ i < nLocals, st9.reg i = st.reg i := fun i hi =>
          (h9Reg i (lt_add_of_lt hi)).trans ((h8Ne i (ne_add_of_lt hi)).trans ((h7Ne i (ne_add_of_lt hi)).trans ((h6Reg i (lt_add_of_lt hi)).trans ((h5Ne i (ne_add_of_lt hi)).trans ((h4Ne i (ne_add_of_lt hi)).trans ((h3Ne i (ne_add_of_lt hi)).trans (h2Loc i hi)))))))
        have h9s1 : st9.reg (nLocals + 1) = st.hp :=
          (h9Reg _ (add_lt_add_const (by decide))).trans ((h8Ne _ (add_ne_add_of_ne (by decide))).trans ((h7Ne _ (add_ne_add_of_ne (by decide))).trans ((h6Reg _ (add_lt_add_const (by decide))).trans ((h5Ne _ (add_ne_add_of_ne (by decide))).trans ((h4Ne _ (add_ne_add_of_ne (by decide))).trans ((h3Ne _ (add_ne_add_of_ne (by decide))).trans h2s1))))))
        have hRepr9 : ReprFVal w st9.mem lo (st.hp + (2 + vs.length)) st.hp (.tuple (vs.set idx (env val))) := by
          refine .tuple hLo (by simp only [List.length_set]; exact Nat.le_of_eq (Nat.add_assoc ..))
            (by rw [h9Ne _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (Nat.le_add_right _ idx))), h8Heap _ hLo, h7Heap _ hLo, h6Out _ (Or.inl (Nat.lt_add_of_pos_right (by decide))), h5Heap _ hLo, h4Heap _ hLo, h3Heap _ hLo, h2Tag])
            (by rw [h9Ne _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le (add_lt_add_const (by decide)) (Nat.le_add_right _ idx))), h8Heap _ (le_add_of_le hLo), h7Heap _ (le_add_of_le hLo), h6Out _ (Or.inl (add_lt_add_const (by decide))), h5Heap _ (le_add_of_le hLo), h4Heap _ (le_add_of_le hLo), h3Heap _ (le_add_of_le hLo), h2Len, List.length_set])
            (by simp only [List.length_set]; exact hFitL) (fun i hi => ?_)
          simp only [List.length_set] at hi
          by_cases hEq : i = idx
          · subst hEq; rw [List.getElem_set_self, h9Wr]; exact (hOk.hFrame val hv).agree hPres09.2 (Nat.le_add_right _ _)
          · rw [List.getElem_set_ne (Ne.symm hEq), h9Ne _ (add_ne_add_of_ne hEq), h8Heap _ (le_of_le_add_add hLo), h7Heap _ (le_of_le_add_add hLo), h6In i hi,
              h5Heap _ (le_of_le_add_add hTlo), h4Heap _ (le_of_le_add_add hTlo), h3Heap _ (le_of_le_add_add hTlo),
              h2Pres.2 _ (le_of_le_add_add hTlo) (lt_of_add_add_le hThi hi),
              h1Pres.2 _ (le_of_le_add_add hTlo) (lt_of_add_add_le hThi hi)]
            exact (hElems i hi).agree hPres09.2 (Nat.le_add_right _ _)
        obtain ⟨hSf10, h10Hp, hPres010, hFrame10⟩ := step_finish_mov (st := st9) hd (add_lt_add_const (by decide)) hD hLo (Nat.le_add_right _ _) hHpN hOk.hFrame h6Fp0 h6Hp h9s1 h9Loc hPres09 hRepr9
        have hRunEq : detRun ([.load nLocals src 1] ++ emitAllocHdrCode nLocals 4 nLocals (nLocals + 1) ++
            [.const (nLocals + 2) 2, .bin .add (nLocals + 3) (nLocals + 1) (nLocals + 2),
             .bin .add (nLocals + 4) src (nLocals + 2), .bulk .memcpy (nLocals + 3) (nLocals + 4) nLocals,
             .const (nLocals + 5) idx, .bin .add (nLocals + 3) (nLocals + 3) (nLocals + 5),
             .store (nLocals + 3) 0 val, .mov d (nLocals + 1)]) st = st10 := by
          simp only [detRun_append]; rw [show detRun [.load nLocals src 1] st = st1 from rfl, ← hst2]
          change detRun [.const (nLocals + 5) idx, .bin .add (nLocals + 3) (nLocals + 3) (nLocals + 5), .store (nLocals + 3) 0 val, .mov d (nLocals + 1)] (detStep1 st5 (.bulk .memcpy (nLocals + 3) (nLocals + 4) nLocals)) = st10
          rw [← hst6]; rfl
        refine ⟨Function.update env d (.tuple (vs.set idx (env val))), { steps := 1, bulk := vs.length, heap := 2 + vs.length },
          by simp [evalPureAtom, hS, hlt], hCle, by simp only [emitAllocHdrCode, List.length_append, List.length_cons, List.length_nil]; exact le_mul_one_of_le hMult, ?_, ?_, ?_,
          by rw [hRunEq, h10Hp]; exact hHpN, by rw [hRunEq]; exact hPres010, by rw [hRunEq, h10Hp]; exact hFrame10⟩
        · simp only [detRunSafe_append, detRun_append]; rw [show detRun [.load nLocals src 1] st = st1 from rfl, ← hst2]
          refine ⟨⟨⟨⟨hR _ (Nat.lt_add_of_pos_right (by decide)), hR _ (lt_add_of_lt hs), Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) (Nat.le_add_right _ _)) (Nat.le_trans hThi hHpM)⟩, trivial⟩, hSf1⟩, ?_⟩
          refine ⟨⟨fits_of_lt_pow32 hw (by decide), hR2 _ (add_lt_add_const (by decide))⟩,
            ⟨hR2 _ (add_lt_add_const (by decide)), hR2 _ (add_lt_add_const (by decide)), hR2 _ (add_lt_add_const (by decide)),
              fits_of_le (by rw [RAMBinOp.eval, h3Ne _ (add_ne_add_of_ne (by decide)), h2s1, h3s2]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right 2 _) _) hHpN) hOk.hFitMax⟩,
            ⟨hR2 _ (add_lt_add_const (by decide)), hR2 _ (lt_add_of_lt hs), hR2 _ (add_lt_add_const (by decide)),
              fits_of_le (by rw [RAMBinOp.eval, h4Ne _ (ne_add_of_lt hs), h3Ne _ (ne_add_of_lt hs), h2Loc src hs, h4Ne _ (add_ne_add_of_ne (by decide)), h3s2]; exact Nat.le_trans (Nat.le_add_right _ vs.length) (Nat.le_trans hThi hHpM)) hOk.hFitMax⟩,
            ⟨Or.inl rfl, hR2 _ (add_lt_add_const (by decide)), hR2 _ (add_lt_add_const (by decide)), hR2 _ (Nat.lt_add_of_pos_right (by decide)),
              by rw [h5s3, h5s0]; exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc ..)) hHpN, by rw [h5s4, h5s0]; exact Nat.le_trans hThi hHpM⟩, ?_⟩
          change detRunSafe w maxAddr [.const (nLocals + 5) idx, .bin .add (nLocals + 3) (nLocals + 3) (nLocals + 5), .store (nLocals + 3) 0 val, .mov d (nLocals + 1)] (detStep1 st5 (.bulk .memcpy (nLocals + 3) (nLocals + 4) nLocals))
          rw [← hst6]
          exact ⟨⟨hFitI, hR6 _ (add_lt_add_const (by decide))⟩,
            ⟨hR6 _ (add_lt_add_const (by decide)), hR6 _ (add_lt_add_const (by decide)), hR6 _ (add_lt_add_const (by decide)),
              fits_of_le (by rw [RAMBinOp.eval, h7Ne _ (add_ne_add_of_ne (by decide)), h6Reg _ (add_lt_add_const (by decide)), h5s3, h7s5]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hlt) _) (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc ..)) hHpN)) hOk.hFitMax⟩,
            ⟨hR6 _ (add_lt_add_const (by decide)), hR6 _ (lt_add_of_lt hv), by rw [h8s3, Nat.add_zero]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hlt) _) (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc ..)) hHpN)⟩, hSf10, trivial⟩
        · simp only [detRunBulk_append, detRun_append]; rw [show detRun [.load nLocals src 1] st = st1 from rfl, ← hst2, hBk1]; dsimp only [detRunBulk, detBulk1]; change 0 + 0 + (0 + (0 + (0 + (st5.reg nLocals + (0 + (0 + (0 + (0 + 0)))))))) ≤ vs.length; rw [h5s0]; simp only [Nat.add_zero, Nat.zero_add]; exact Nat.le_refl _
        · simp only [detRunHeap_append, detRun_append]; rw [show detRun [.load nLocals src 1] st = st1 from rfl, ← hst2, hHp1B]; dsimp only [detRunHeap, detHeap1]; simp only [Nat.add_zero, Nat.zero_add]; exact Nat.le_refl _
  | _ => rw [hS] at hEv; cases hEv

/-! ## 3. All 10 Bytes Operations -/

@[expose] def compileConstZeroBytes (nLocals d lv : Nat) : Stmt :=
  let pre := straightStmt ([.load nLocals lv 1] ++ emitAllocHdrCode nLocals 3 nLocals (nLocals + 1) ++
    [.const (nLocals + 2) 0, .const (nLocals + 3) 1, .const (nLocals + 4) 0, .mov (nLocals + 5) (nLocals + 1)])
  let body := straightStmt [.store (nLocals + 5) 2 (nLocals + 4),
    .bin .add (nLocals + 2) (nLocals + 2) (nLocals + 3), .bin .add (nLocals + 5) (nLocals + 5) (nLocals + 3)]
  .seq pre (.seq (.whileLt (nLocals + 2) nLocals body) (.mov d (nLocals + 1)))

theorem stmtCodeLen_compileConstZeroBytes (nLocals d lv : Nat) :
    stmtCodeLen (compileConstZeroBytes nLocals d lv) = 18 := by
  simp [compileConstZeroBytes, emitAllocHdrCode, straightStmt, seqList, instrToStmt, stmtCodeLen]

theorem funTriple_constZeroBytes {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult d lv : Nat}
    {prog : VMProg} (hw : 64 ≤ w) (hMult : 14 ≤ stepMult) (hLoc : nLocals + 8 < 2 ^ 32)
    (hd : d < nLocals) (hlv : lv < nLocals) (hPCFit : Fits w (basePC + 18)) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (compileConstZeroBytes nLocals d lv) (fun env => pure (evalPureAtom (.constZeroBytes d lv) env))
      (PureAtomPre w nLocals (.constZeroBytes d lv)) := by
  have hF32 : ∀ r, r < nLocals + 8 → Fits w r := fun r hr => fits_of_lt_pow32 hw (Nat.lt_trans hr hLoc)
  have hAH := emitAllocHdrCode_str_fits (w := w) (nLocals := nLocals) (tag := 3) (lenReg := nLocals) (ptrReg := nLocals + 1) hw (Nat.lt_add_of_pos_right (by decide)) (add_lt_add_const (by decide)) hLoc (fits_of_lt_pow32 hw (by decide))
  let preCode := [.load nLocals lv 1] ++ emitAllocHdrCode nLocals 3 nLocals (nLocals + 1) ++
    [.const (nLocals + 2) 0, .const (nLocals + 3) 1, .const (nLocals + 4) 0, .mov (nLocals + 5) (nLocals + 1)]
  let bodyCode : List VMInstr := [.store (nLocals + 5) 2 (nLocals + 4),
    .bin .add (nLocals + 2) (nLocals + 2) (nLocals + 3), .bin .add (nLocals + 5) (nLocals + 5) (nLocals + 3)]
  have hPreSF : ∀ ins ∈ preCode, isStraightInstr ins ∧ instrFitsW w ins := by
    intro ins hm; simp only [preCode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ((rfl | h) | rfl | rfl | rfl | rfl)
    · exact ⟨trivial, hF32 nLocals (Nat.lt_add_of_pos_right (by decide)), hF32 lv (lt_add_of_lt hlv), fits_of_lt_pow32 hw (by decide)⟩
    · exact hAH ins h
    · exact ⟨trivial, hF32 (nLocals + 2) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 3) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 4) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 5) (add_lt_add_const (by decide)), hF32 (nLocals + 1) (add_lt_add_const (by decide))⟩
  have hBodySF : ∀ ins ∈ bodyCode, isStraightInstr ins ∧ instrFitsW w ins := by
    intro ins hm; simp only [bodyCode, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨trivial, hF32 (nLocals + 5) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide), hF32 (nLocals + 4) (add_lt_add_const (by decide))⟩
    · exact ⟨trivial, hF32 (nLocals + 2) (add_lt_add_const (by decide)), hF32 (nLocals + 2) (add_lt_add_const (by decide)), add_lt_pow32 hLoc (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 5) (add_lt_add_const (by decide)), hF32 (nLocals + 5) (add_lt_add_const (by decide)), add_lt_pow32 hLoc (by decide)⟩
  have hFits : StmtFitsW w basePC (compileConstZeroBytes nLocals d lv) := by
    rw [compileConstZeroBytes, stmtFitsW_seq_iff, stmtFitsW_seq_iff]
    exact ⟨stmtFitsW_straightStmt (fun i hi => (hPreSF i hi).1) (fun i hi => (hPreSF i hi).2),
      stmtFitsW_whileLt (hF32 (nLocals + 2) (add_lt_add_const (by decide))) (hF32 nLocals (Nat.lt_add_of_pos_right (by decide)))
        (by simp [emitAllocHdrCode, straightStmt, seqList, instrToStmt, stmtCodeLen, Nat.add_assoc]; exact fits_of_le (Nat.add_le_add_left (by decide) basePC) hPCFit)
        (stmtFitsW_straightStmt (fun i hi => (hBodySF i hi).1) (fun i hi => (hBodySF i hi).2)),
      fun i hi => by simp [compileStmt] at hi; subst hi; exact ⟨hF32 d (lt_add_of_lt hd), hF32 (nLocals + 1) (add_lt_add_const (by decide))⟩⟩
  refine funTriple_of_det hFits fun hCode st env budget hOk ⟨_, _, hEv, hCle, _⟩ hHp => ?_
  dsimp only [evalPureAtom] at hEv; cases hL : env lv with
  | nat n =>
      rw [hL] at hEv; simp only [Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
      obtain ⟨_, hLhi, _, hLval, hFitN⟩ := ReprFVal.nat_iff.mp (hL ▸ hOk.hFrame lv hlv)
      have hD := hOk.hDisj; have hLo := hOk.hLoHp; have hHpM := hOk.hHpMax
      have hHpN : st.hp + (2 + n) ≤ maxAddr := Nat.le_trans (Nat.add_le_add_left hCle.2.2.2 st.hp) hHp
      have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hD hLo hHpM hr
      have hCPre : CodeAt prog fnId basePC preCode := by have := CodeAt_seq_left hCode; rwa [compileStmt_straightStmt basePC preCode (fun i hi => (hPreSF i hi).1)] at this
      have h11 : basePC + stmtCodeLen (straightStmt preCode) = basePC + 11 := by
        simp [preCode, emitAllocHdrCode, straightStmt, seqList, instrToStmt, stmtCodeLen]
      have hCLoop : CodeAt prog fnId (basePC + 11) (compileStmt (basePC + 11) (.whileLt (nLocals + 2) nLocals (straightStmt bodyCode))) := by
        have h := CodeAt_seq_left (CodeAt_seq_right hCode)
        change CodeAt prog fnId (basePC + stmtCodeLen (straightStmt preCode)) (compileStmt (basePC + stmtCodeLen (straightStmt preCode)) (.whileLt (nLocals + 2) nLocals (straightStmt bodyCode))) at h
        rwa [h11] at h
      have hCPost : fetchInstr prog fnId (basePC + 17) = some (.mov d (nLocals + 1)) := by
        have := CodeAt_seq_right (CodeAt_seq_right hCode)
        have h17 : basePC + stmtCodeLen (straightStmt preCode) + stmtCodeLen (.whileLt (nLocals + 2) nLocals (straightStmt bodyCode)) = basePC + 17 := by
          simp [preCode, bodyCode, emitAllocHdrCode, straightStmt, seqList, instrToStmt, stmtCodeLen]
        rw [h17] at this; exact this.singleton
      let stA := detStep1 st (.load nLocals lv 1)
      obtain ⟨hAs0, hANe, _, hAPres⟩ := step_reg_write (st := st) (st' := stA) (r := nLocals) (v := n) (hp := st.hp) hD (Nat.lt_add_of_pos_right (by decide)) rfl (by dsimp [stA, detStep1, VMState.setReg, VMState.reg]; rw [hLval])
      obtain ⟨stB, hstB, hSfB, hBkB, hHpBB, hBFp, hBHp, _, hBs1, hBReg, hBTag, hBLen, hBPres⟩ :=
        detRun_emitAllocHdr_wrap (tag := 3) (lenReg := nLocals) (ptrReg := nLocals + 1) (lo := lo) (st0 := st) (st := stA)
          (Nat.lt_add_of_pos_right (by decide)) (add_lt_add_const (by decide)) (add_pos_ne (by decide)) (fits_of_lt_pow32 hw (by decide)) hD hLo rfl rfl hAs0 hHpN hOk.hFitMax
      have hBD : stB.fp + nLocals + 8 ≤ lo := hBFp ▸ hD
      have hRB : ∀ r < nLocals + 8, stB.fp + r ≤ maxAddr := fun r hr => hBFp ▸ hR r hr
      let stC1 := detStep1 stB (.const (nLocals + 2) 0); let stC2 := detStep1 stC1 (.const (nLocals + 3) 1)
      let stC3 := detStep1 stC2 (.const (nLocals + 4) 0); let st1 := detStep1 stC3 (.mov (nLocals + 5) (nLocals + 1))
      obtain ⟨hC1s2, hC1Ne, hC1H, hC1P⟩ := step_reg_write (st := stB) (st' := stC1) (r := nLocals + 2) (v := 0) (hp := st.hp) hBD (add_lt_add_const (by decide)) rfl rfl
      obtain ⟨hC2s3, hC2Ne, hC2H, hC2P⟩ := step_reg_write (st := stC1) (st' := stC2) (r := nLocals + 3) (v := 1) (hp := st.hp) hBD (add_lt_add_const (by decide)) rfl rfl
      obtain ⟨hC3s4, hC3Ne, hC3H, hC3P⟩ := step_reg_write (st := stC2) (st' := stC3) (r := nLocals + 4) (v := 0) (hp := st.hp) hBD (add_lt_add_const (by decide)) rfl rfl
      obtain ⟨h1s5, h1Ne, h1H, h1P⟩ := step_reg_write (st := stC3) (st' := st1) (r := nLocals + 5) (v := st.hp) (hp := st.hp) hBD (add_lt_add_const (by decide)) rfl
        (by dsimp [st1, detStep1, VMState.setReg]; rw [hC3Ne _ (add_ne_add_of_ne (by decide)), hC2Ne _ (add_ne_add_of_ne (by decide)), hC1Ne _ (add_ne_add_of_ne (by decide)), hBs1])
      have hSfPre : detRunSafe w maxAddr preCode st := by
        simp only [preCode, detRunSafe_append, detRun_append]; rw [show detRun [.load nLocals lv 1] st = stA from rfl, ← hstB]
        exact ⟨⟨⟨⟨hR _ (Nat.lt_add_of_pos_right (by decide)), hR _ (lt_add_of_lt hlv), Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) (Nat.le_trans hLhi hHpM)⟩, trivial⟩, hSfB⟩,
          ⟨fits_of_lt_pow32 hw (by decide), hRB _ (add_lt_add_const (by decide))⟩, ⟨fits_of_lt_pow32 hw (by decide), hRB _ (add_lt_add_const (by decide))⟩,
          ⟨fits_of_lt_pow32 hw (by decide), hRB _ (add_lt_add_const (by decide))⟩, ⟨hRB _ (add_lt_add_const (by decide)), hRB _ (add_lt_add_const (by decide))⟩, trivial⟩
      obtain ⟨hFn1, hPC1, r01⟩ := DetReach.of_detRun (W := W) (maxAnsWords := maxAnsWords) preCode st hOk.hFn (by rw [hOk.hPC]; exact hCPre) hSfPre hOk.hCS
      have hRunPre : detRun preCode st = st1 := by simp only [preCode, detRun_append]; rw [show detRun [.load nLocals lv 1] st = stA from rfl, ← hstB]; rfl
      rw [hRunPre] at hFn1 hPC1 r01
      let Inv : Nat → VMState → Prop := fun rem s =>
        s.curFn = fnId ∧ s.pc = basePC + 11 ∧ s.fp = st.fp ∧ s.hp = st.hp + (2 + n) ∧ s.callStack.length ≤ maxCallDepth ∧
        s.reg nLocals = n ∧ s.reg (nLocals + 1) = st.hp ∧ s.reg (nLocals + 2) = n - rem ∧ s.reg (nLocals + 3) = 1 ∧
        s.reg (nLocals + 4) = 0 ∧ s.reg (nLocals + 5) = st.hp + (n - rem) ∧ rem ≤ n ∧
        s.mem st.hp = 3 ∧ s.mem (st.hp + 1) = n ∧ (∀ i < nLocals, s.reg i = st.reg i) ∧
        RegionPreserved st.fp lo st.hp st.mem s.mem ∧ (∀ j < n - rem, s.mem (st.hp + 2 + j) = 0)
      have hCBody : CodeAt prog fnId (basePC + 13) bodyCode := by
        have := CodeAt_whileLt_body hCLoop; rwa [compileStmt_straightStmt _ bodyCode (fun i hi => (hBodySF i hi).1)] at this
      obtain ⟨stEnd, hEnd, rLoop⟩ := DetReach.whileLt (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords)
        (bodySteps := 3) (Inv := Inv) hCLoop
        (fun s hI => ⟨hI.1, hI.2.1, hI.2.2.1 ▸ hR 0 (Nat.zero_lt_succ _),
          hI.2.2.1 ▸ hR _ (add_lt_add_const (by decide)), hI.2.2.1 ▸ hR _ (Nat.lt_add_of_pos_right (by decide)), hI.2.2.2.2.1,
          by rw [hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.1, Nat.sub_zero]; exact Nat.lt_irrefl _⟩)
        (fun rem s hI => by
          obtain ⟨hsFn, hsPC, hsFp, hsHp, hsCS, hs0, hs1, hs2, hs3, hs4, hs5, hRemLe, hsTag, hsLen, hsLoc, hsPres, hsZeros⟩ := hI
          let k := n - (rem + 1)
          have hkLt : k < n := by omega
          have hkSucc : k + 1 = n - rem := by omega
          let sStart := { s with pc := basePC + 13, steps := s.steps + 1 }
          let sA := detStep1 sStart (.store (nLocals + 5) 2 (nLocals + 4))
          let sB := detStep1 sA (.bin .add (nLocals + 2) (nLocals + 2) (nLocals + 3))
          let sNext := detStep1 sB (.bin .add (nLocals + 5) (nLocals + 5) (nLocals + 3))
          have hsD : s.fp + nLocals + 8 ≤ lo := hsFp ▸ hD
          have hRs : ∀ r < nLocals + 8, s.fp + r ≤ maxAddr := fun r hr => hsFp ▸ hR r hr
          obtain ⟨hAWr, hANe, hAReg, hAP⟩ := step_mem_write (st := s) (st' := sA) (addr := st.hp + 2 + k) (v := 0) (hp0 := st.hp) hsD hLo (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ k)) rfl
            (by dsimp only [sA, detStep1, VMState.writeMem]; change Function.update s.mem (s.reg (nLocals + 5) + 2) (s.reg (nLocals + 4)) = _; rw [hs5, hs4, Nat.add_right_comm])
          obtain ⟨hBs2, hBNe, hBH, hBP⟩ := step_reg_write (st := sA) (st' := sB) (r := nLocals + 2) (v := n - rem) (hp := st.hp) hsD (add_lt_add_const (by decide)) rfl
            (by dsimp [sB, detStep1, VMState.setReg, RAMBinOp.eval]; rw [hAReg _ (add_lt_add_const (by decide)), hAReg _ (add_lt_add_const (by decide)), hs2, hs3, hkSucc])
          obtain ⟨hNs5, hNNe, hNH, hNP⟩ := step_reg_write (st := sB) (st' := sNext) (r := nLocals + 5) (v := st.hp + (n - rem)) (hp := st.hp) hsD (add_lt_add_const (by decide)) rfl
            (by dsimp [sNext, detStep1, VMState.setReg, RAMBinOp.eval]; rw [hBNe _ (add_ne_add_of_ne (by decide)), hAReg _ (add_lt_add_const (by decide)), hs5, hBNe _ (add_ne_add_of_ne (by decide)), hAReg _ (add_lt_add_const (by decide)), hs3, Nat.add_assoc, hkSucc])
          have hSfBody : detRunSafe w maxAddr bodyCode sStart :=
            ⟨⟨hRs _ (add_lt_add_const (by decide)), hRs _ (add_lt_add_const (by decide)), by change s.reg (nLocals + 5) + 2 ≤ maxAddr; rw [hs5, Nat.add_right_comm]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hkLt) _) (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc ..)) hHpN)⟩,
             ⟨hRs _ (add_lt_add_const (by decide)), hRs _ (add_lt_add_const (by decide)), hRs _ (add_lt_add_const (by decide)),
               fits_of_le (by rw [RAMBinOp.eval, hAReg _ (add_lt_add_const (by decide)), hAReg _ (add_lt_add_const (by decide)), hs2, hs3, hkSucc]; exact Nat.le_trans (Nat.sub_le n rem) (Nat.le_trans (Nat.le_add_left n 2) (Nat.le_trans (Nat.le_add_left _ st.hp) hHpN))) hOk.hFitMax⟩,
             ⟨hRs _ (add_lt_add_const (by decide)), hRs _ (add_lt_add_const (by decide)), hRs _ (add_lt_add_const (by decide)),
               fits_of_le (by rw [RAMBinOp.eval, hBNe _ (add_ne_add_of_ne (by decide)), hAReg _ (add_lt_add_const (by decide)), hs5, hBNe _ (add_ne_add_of_ne (by decide)), hAReg _ (add_lt_add_const (by decide)), hs3, Nat.add_assoc, hkSucc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.sub_le n rem) (Nat.le_add_left n 2)) _) hHpN) hOk.hFitMax⟩, trivial⟩
          obtain ⟨hFnB, hPCB, rB⟩ := DetReach.of_detRun (W := W) (maxAnsWords := maxAnsWords) bodyCode sStart hsFn hCBody hSfBody hsCS
          have hRunB : detRun bodyCode sStart = sNext := rfl
          rw [hRunB] at hFnB hPCB rB
          exact ⟨hsFn, hsPC, hRs 0 (Nat.zero_lt_succ _), hRs _ (add_lt_add_const (by decide)), hRs _ (Nat.lt_add_of_pos_right (by decide)), hsCS, by rw [hs2, hs0]; exact hkLt,
            sNext, hFnB, by simpa [bodyCode, straightStmt, seqList, instrToStmt, stmtCodeLen] using hPCB, rfl, by rw [rB.hcs]; exact hsCS,
            rB.mono (by simp [bodyCode]) (by simp [bodyCode, detRunBulk, detBulk1]) (by simp [bodyCode, detRunHeap, detHeap1]),
            ⟨hFnB, rfl, hsFp, hsHp, by rw [rB.hcs]; exact hsCS,
              (hNNe _ (ne_add_pos (by decide))).trans ((hBNe _ (ne_add_pos (by decide))).trans ((hAReg _ (Nat.lt_add_of_pos_right (by decide))).trans hs0)),
              (hNNe _ (add_ne_add_of_ne (by decide))).trans ((hBNe _ (add_ne_add_of_ne (by decide))).trans ((hAReg _ (add_lt_add_const (by decide))).trans hs1)),
              (hNNe _ (add_ne_add_of_ne (by decide))).trans hBs2,
              (hNNe _ (add_ne_add_of_ne (by decide))).trans ((hBNe _ (add_ne_add_of_ne (by decide))).trans ((hAReg _ (add_lt_add_const (by decide))).trans hs3)),
              (hNNe _ (add_ne_add_of_ne (by decide))).trans ((hBNe _ (add_ne_add_of_ne (by decide))).trans ((hAReg _ (add_lt_add_const (by decide))).trans hs4)),
              hNs5, Nat.le_of_succ_le hRemLe,
              by rw [hNH _ hLo, hBH _ hLo, hANe _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (Nat.le_add_right _ k))), hsTag],
              by rw [hNH _ (le_add_of_le hLo), hBH _ (le_add_of_le hLo), hANe _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le (add_lt_add_const (by decide)) (Nat.le_add_right _ k))), hsLen],
              fun i hi => (hNNe i (ne_add_of_lt hi)).trans ((hBNe i (ne_add_of_lt hi)).trans ((hAReg i (lt_add_of_lt hi)).trans (hsLoc i hi))),
              ((hsPres.trans (Nat.le_refl _) (by rw [← hsFp]; exact hAP)).trans (Nat.le_refl _) (by rw [← hsFp]; exact hBP)).trans (Nat.le_refl _) (by rw [← hsFp]; exact hNP),
              fun j hj => by
                rw [hNH _ (le_of_le_add_add hLo), hBH _ (le_of_le_add_add hLo)]
                by_cases hEq : j = k
                · subst hEq; exact hAWr
                · rw [hANe _ (add_ne_add_of_ne hEq)]; rw [← hkSucc] at hj; exact hsZeros j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hEq)⟩⟩)
        n st1 ⟨hFn1, by simp [preCode, emitAllocHdrCode, hOk.hPC] at hPC1; exact hPC1, hBFp, hBHp, by rw [r01.hcs]; exact hOk.hCS,
          (h1Ne _ (ne_add_pos (by decide))).trans ((hC3Ne _ (ne_add_pos (by decide))).trans ((hC2Ne _ (ne_add_pos (by decide))).trans ((hC1Ne _ (ne_add_pos (by decide))).trans ((hBReg _ (Nat.lt_add_of_pos_right (by decide)) (ne_add_pos (by decide))).trans hAs0)))),
          (h1Ne _ (add_ne_add_of_ne (by decide))).trans ((hC3Ne _ (add_ne_add_of_ne (by decide))).trans ((hC2Ne _ (add_ne_add_of_ne (by decide))).trans ((hC1Ne _ (add_ne_add_of_ne (by decide))).trans hBs1))),
          by rw [h1Ne _ (add_ne_add_of_ne (by decide)), hC3Ne _ (add_ne_add_of_ne (by decide)), hC2Ne _ (add_ne_add_of_ne (by decide)), hC1s2, Nat.sub_self],
          (h1Ne _ (add_ne_add_of_ne (by decide))).trans ((hC3Ne _ (add_ne_add_of_ne (by decide))).trans hC2s3),
          (h1Ne _ (add_ne_add_of_ne (by decide))).trans hC3s4,
          by rw [h1s5, Nat.sub_self, Nat.add_zero], Nat.le_refl _,
          by rw [h1H _ hLo, hC3H _ hLo, hC2H _ hLo, hC1H _ hLo, hBTag],
          by rw [h1H _ (le_add_of_le hLo), hC3H _ (le_add_of_le hLo), hC2H _ (le_add_of_le hLo), hC1H _ (le_add_of_le hLo), hBLen],
          fun i hi => (h1Ne i (ne_add_of_lt hi)).trans ((hC3Ne i (ne_add_of_lt hi)).trans ((hC2Ne i (ne_add_of_lt hi)).trans ((hC1Ne i (ne_add_of_lt hi)).trans ((hBReg i (lt_add_of_lt hi) (ne_add_of_lt hi)).trans (hANe i (Nat.ne_of_lt hi)))))),
          (((((hAPres.trans (Nat.le_refl _) hBPres).trans (Nat.le_refl _) (by rw [← hBFp]; exact hC1P)).trans (Nat.le_refl _) (by rw [← hBFp]; exact hC2P)).trans (Nat.le_refl _) (by rw [← hBFp]; exact hC3P)).trans (Nat.le_refl _) (by rw [← hBFp]; exact h1P)),
          fun j hj => False.elim (Nat.not_lt_zero _ (Nat.sub_self n ▸ hj))⟩
      obtain ⟨hEFn, _, hEFp, hEHp, hECS, _, hEs1, _, _, _, _, _, hETag, hELen, hELoc, hEPres, hEZeros⟩ := hEnd
      let stEx := { stEnd with pc := basePC + 17, steps := stEnd.steps + 2 }
      have hExPC : basePC + 11 + stmtCodeLen (.whileLt (nLocals + 2) nLocals (straightStmt bodyCode)) = basePC + 17 := by
        simp [bodyCode, straightStmt, seqList, instrToStmt, stmtCodeLen]
      rw [hExPC] at rLoop
      have hReprEnd : ReprFVal w stEnd.mem lo (st.hp + (2 + n)) st.hp (.bytes (List.replicate n 0)) :=
        .bytes hLo (by simp only [List.length_replicate]; exact Nat.le_of_eq (Nat.add_assoc ..)) hETag (by rw [List.length_replicate]; exact hELen)
          (by rw [List.length_replicate]; exact hFitN) (fun i hi => by simp only [List.length_replicate] at hi; rw [List.getElem_replicate]; exact hEZeros i (by rw [Nat.sub_zero]; exact hi))
      obtain ⟨hSfPost, hFinHp, hFinPres, hFinFrame⟩ := step_finish_mov (st := stEx) hd (add_lt_add_const (by decide)) hD hLo (Nat.le_add_right _ _) hHpN hOk.hFrame
        hEFp hEHp hEs1 hELoc hEPres hReprEnd
      have rPost := DetReach.step_one (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := stEx) (ins := .mov d (nLocals + 1))
        (by dsimp [stEx]; rw [hEFn]; exact hCPost) hSfPost hECS
      exact ⟨detStep1 stEx (.mov d (nLocals + 1)), Function.update env d (.bytes (List.replicate n 0)), { steps := n + 1, heap := 2 + n },
        by simp [evalPureAtom, hL], hCle, hEFn, by simp [stmtCodeLen_compileConstZeroBytes, stEx, detStep1],
        by rw [hFinHp]; exact hHpN, hFinPres, by rw [show (detStep1 stEx (.mov d (nLocals + 1))).fp = st.fp from hEFp, hFinHp]; exact hFinFrame,
        ((r01.trans rLoop).trans rPost).mono (by have hMul := Nat.mul_le_mul_right (n + 1) hMult; dsimp [preCode, emitAllocHdrCode]; omega)
          (by change detRunBulk ([.load nLocals lv 1] ++ emitAllocHdrCode nLocals 3 nLocals (nLocals + 1) ++ [.const (nLocals + 2) 0, .const (nLocals + 3) 1, .const (nLocals + 4) 0, .mov (nLocals + 5) (nLocals + 1)]) st + 0 + 0 ≤ 0; simp only [detRunBulk_append, detRun_append]; rw [show detRun [.load nLocals lv 1] st = stA from rfl, ← hstB, hBkB]; rfl)
          (by change detRunHeap preCode st + 0 + 0 ≤ 2 + n; simp only [preCode, detRunHeap_append, detRun_append]; rw [show detRun [.load nLocals lv 1] st = stA from rfl, ← hstB, hHpBB]; dsimp only [detRunHeap, detHeap1]; simp only [Nat.add_zero, Nat.zero_add]; exact Nat.le_refl _)⟩
  | _ => rw [hL] at hEv; cases hEv

@[expose] def bytesLitStores (curReg oneReg tmpReg : Nat) : List UInt8 → List VMInstr
  | [] => []
  | b :: rest => .const tmpReg b.toNat :: .store curReg 2 tmpReg :: .bin .add curReg curReg oneReg :: bytesLitStores curReg oneReg tmpReg rest

private theorem bytesLitStores_length (curReg oneReg tmpReg : Nat) (bs : List UInt8) :
    (bytesLitStores curReg oneReg tmpReg bs).length = 3 * bs.length := by
  induction bs with | nil => rfl | cons _ _ ih => simp [bytesLitStores, ih]; omega

private theorem bytesLitStores_str_fits {w nLocals curReg oneReg tmpReg : Nat} (hw : 64 ≤ w)
    (hLoc : nLocals + 8 < 2 ^ 32) (hCur : curReg < nLocals + 8) (hOne : oneReg < nLocals + 8) (hTmp : tmpReg < nLocals + 8)
    (bs : List UInt8) : ∀ ins ∈ bytesLitStores curReg oneReg tmpReg bs, isStraightInstr ins ∧ instrFitsW w ins := by
  induction bs with
  | nil => intro _ hm; cases hm
  | cons b rest ih =>
      intro ins hm; simp only [bytesLitStores, List.mem_cons] at hm; have hb : b.toNat < 256 := b.toNat_lt
      rcases hm with rfl | rfl | rfl | hm
      · exact ⟨trivial, fits_of_lt_pow32 hw (Nat.lt_trans hTmp hLoc), fits_of_lt_pow32 hw (Nat.lt_trans hb (by decide))⟩
      · exact ⟨trivial, fits_of_lt_pow32 hw (Nat.lt_trans hCur hLoc), fits_of_lt_pow32 hw (by decide), fits_of_lt_pow32 hw (Nat.lt_trans hTmp hLoc)⟩
      · exact ⟨trivial, fits_of_lt_pow32 hw (Nat.lt_trans hCur hLoc), fits_of_lt_pow32 hw (Nat.lt_trans hCur hLoc), Nat.lt_trans hOne hLoc⟩
      · exact ih ins hm

private theorem detRun_bytesLitStores {w nLocals lo hp0 maxAddr : Nat} (hw : 64 ≤ w) (bs : List UInt8) :
    ∀ (st : VMState) (ptr idx : Nat),
      st.fp + nLocals + 8 ≤ lo → lo ≤ hp0 → hp0 ≤ ptr → ptr + 2 + idx + bs.length ≤ st.hp →
      st.hp ≤ maxAddr → Fits w maxAddr →
      st.reg (nLocals + 2) = ptr + idx → st.reg (nLocals + 3) = 1 →
      let code := bytesLitStores (nLocals + 2) (nLocals + 3) (nLocals + 4) bs
      let st' := detRun code st
      detRunSafe w maxAddr code st ∧ detRunBulk code st = 0 ∧ detRunHeap code st = 0 ∧
      st'.hp = st.hp ∧ (∀ r < nLocals + 2, st'.reg r = st.reg r) ∧
      RegionPreserved st.fp lo hp0 st.mem st'.mem ∧
      (∀ a, lo ≤ a → a < ptr + 2 + idx → st'.mem a = st.mem a) ∧
      (∀ k (hk : k < bs.length), st'.mem (ptr + 2 + idx + k) = bs[k].toNat) := by
  induction bs with
  | nil =>
      intro st _ _ _ _ _ _ _ _ _ _
      exact ⟨trivial, rfl, rfl, rfl, fun _ _ => rfl, RegionPreserved.refl _ _ _ _, fun _ _ _ => rfl, fun k hk => False.elim (Nat.not_lt_zero _ hk)⟩
  | cons b rest ih =>
      intro st ptr idx hD hLo hPtr hBound hHpM hFitMax hCur hOne
      have hHpLo : lo ≤ st.hp := Nat.le_trans hLo (Nat.le_trans hPtr (Nat.le_trans (Nat.le_add_right ptr 2) (Nat.le_trans (Nat.le_add_right _ idx) (Nat.le_trans (Nat.le_add_right _ _) hBound))))
      have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hD hHpLo hHpM hr
      have hb : b.toNat < 256 := b.toNat_lt
      let st1 := detStep1 st (.const (nLocals + 4) b.toNat)
      let st2 := detStep1 st1 (.store (nLocals + 2) 2 (nLocals + 4))
      let st3 := detStep1 st2 (.bin .add (nLocals + 2) (nLocals + 2) (nLocals + 3))
      obtain ⟨h1s4, h1Ne, h1H, h1P⟩ := step_reg_write (st := st) (st' := st1) (r := nLocals + 4) (v := b.toNat) (hp := hp0) hD (add_lt_add_const (by decide)) rfl rfl
      obtain ⟨h2Wr, h2Ne, h2Reg, h2P⟩ := step_mem_write (st := st1) (st' := st2) (addr := ptr + 2 + idx) (v := b.toNat) (hp0 := hp0) hD hLo (le_of_le_add_add hPtr) rfl
        (by dsimp [st2, detStep1, VMState.writeMem]; rw [h1Ne _ (add_ne_add_of_ne (by decide)), hCur, h1s4, Nat.add_right_comm])
      obtain ⟨h3Cur, h3Ne, h3H, h3P⟩ := step_reg_write (st := st2) (st' := st3) (r := nLocals + 2) (v := ptr + (idx + 1)) (hp := hp0) hD (add_lt_add_const (by decide)) rfl
        (by dsimp [st3, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h2Reg _ (add_lt_add_const (by decide)), h1Ne _ (add_ne_add_of_ne (by decide)), hCur, h2Reg _ (add_lt_add_const (by decide)), h1Ne _ (add_ne_add_of_ne (by decide)), hOne]; rfl)
      have h3One : st3.reg (nLocals + 3) = 1 := (h3Ne _ (add_ne_add_of_ne (by decide))).trans ((h2Reg _ (add_lt_add_const (by decide))).trans ((h1Ne _ (add_ne_add_of_ne (by decide))).trans hOne))
      have hB1 : ptr + 2 + (idx + 1) + rest.length ≤ st.hp := by simp only [List.length_cons] at hBound; omega
      obtain ⟨hSf, hBk, hHp, hHpEq, hRegR, hPresR, hLowR, hElemR⟩ := ih st3 ptr (idx + 1) hD hLo hPtr hB1 hHpM hFitMax h3Cur h3One
      refine ⟨⟨⟨fits_of_lt_pow32 hw (Nat.lt_trans hb (by decide)), hR _ (add_lt_add_const (by decide))⟩,
        ⟨hR _ (add_lt_add_const (by decide)), hR _ (add_lt_add_const (by decide)), by rw [h1Ne _ (add_ne_add_of_ne (by decide)), hCur, Nat.add_right_comm]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hBound hHpM)⟩,
        ⟨hR _ (add_lt_add_const (by decide)), hR _ (add_lt_add_const (by decide)), hR _ (add_lt_add_const (by decide)), fits_of_le (by rw [RAMBinOp.eval, h2Reg _ (add_lt_add_const (by decide)), h1Ne _ (add_ne_add_of_ne (by decide)), hCur, h2Reg _ (add_lt_add_const (by decide)), h1Ne _ (add_ne_add_of_ne (by decide)), hOne]; exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right ptr 2) idx |> fun h => Nat.add_le_add_right h 1) (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ idx 1)) (Nat.le_trans (Nat.le_add_right _ rest.length) (Nat.le_trans hB1 hHpM)))) hFitMax⟩, hSf⟩,
        by simpa [bytesLitStores, detRunBulk, detBulk1] using hBk,
        by simpa [bytesLitStores, detRunHeap, detHeap1] using hHp, hHpEq,
        fun r hr => (hRegR r hr).trans ((h3Ne r (Nat.ne_of_lt hr)).trans ((h2Reg r (Nat.lt_trans hr (add_lt_add_const (by decide)))).trans (h1Ne r (Nat.ne_of_lt (Nat.lt_trans hr (add_lt_add_const (by decide))))))),
        ((h1P.trans (Nat.le_refl _) h2P).trans (Nat.le_refl _) h3P).trans (Nat.le_refl _) hPresR,
        fun x hx1 hx2 => (hLowR x hx1 (Nat.lt_trans hx2 (Nat.lt_succ_self _))).trans ((h3H x hx1).trans ((h2Ne x (Nat.ne_of_lt hx2)).trans (h1H x hx1))),
        fun k hk => ?_⟩
      cases k with
      | zero =>
          change (detRun (bytesLitStores (nLocals + 2) (nLocals + 3) (nLocals + 4) rest) st3).mem (ptr + 2 + idx) = b.toNat
          rw [hLowR _ (le_of_le_add_add (Nat.le_trans hLo hPtr)) (Nat.lt_succ_self _), h3H _ (le_of_le_add_add (Nat.le_trans hLo hPtr)), h2Wr]
      | succ k =>
          change (detRun (bytesLitStores (nLocals + 2) (nLocals + 3) (nLocals + 4) rest) st3).mem (ptr + 2 + idx + (k + 1)) = _
          rw [show ptr + 2 + idx + (k + 1) = ptr + 2 + (idx + 1) + k by rw [← Nat.add_assoc (ptr + 2) idx 1, Nat.add_assoc (ptr + 2 + idx) 1 k, Nat.add_comm 1 k]]; exact hElemR k (Nat.lt_of_succ_lt_succ hk)

@[expose] def compileConstBytesLit (nLocals d : Nat) (bs : List UInt8) : Stmt :=
  straightStmt ([.const nLocals bs.length] ++ emitAllocHdrCode nLocals 3 nLocals (nLocals + 1) ++
    [.mov (nLocals + 2) (nLocals + 1), .const (nLocals + 3) 1] ++
    bytesLitStores (nLocals + 2) (nLocals + 3) (nLocals + 4) bs ++ [.mov d (nLocals + 1)])

theorem stmtCodeLen_compileConstBytesLit (nLocals d : Nat) (bs : List UInt8) :
    stmtCodeLen (compileConstBytesLit nLocals d bs) = 10 + 3 * bs.length := by
  have hM : ∀ x ∈ bytesLitStores (nLocals + 2) (nLocals + 3) (nLocals + 4) bs, isStraightInstr x := by
    induction bs with | nil => intro _ h; cases h | cons _ _ ih => intro x h; simp [bytesLitStores] at h; rcases h with rfl | rfl | rfl | h <;> first | trivial | exact ih x h
  rw [compileConstBytesLit, stmtCodeLen_straightStmt]
  · simp [emitAllocHdrCode, bytesLitStores_length]; omega
  · intro ins hm; simp only [emitAllocHdrCode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ((((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)) | hm) | rfl) <;> first | trivial | exact hM ins hm

theorem funTriple_constBytesLit {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult d : Nat}
    {prog : VMProg} {bs : List UInt8} (hw : 64 ≤ w) (hMult : 10 ≤ stepMult) (hLoc : nLocals + 8 < 2 ^ 32)
    (hd : d < nLocals) (hFitLen : Fits w bs.length) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (compileConstBytesLit nLocals d bs) (fun env => pure (evalPureAtom (.constBytesLit d bs) env))
      (PureAtomPre w nLocals (.constBytesLit d bs)) := by
  have hF32 : ∀ r, r < nLocals + 8 → Fits w r := fun r hr => fits_of_lt_pow32 hw (Nat.lt_trans hr hLoc)
  have hAH := emitAllocHdrCode_str_fits (w := w) (nLocals := nLocals) (tag := 3) (lenReg := nLocals) (ptrReg := nLocals + 1) hw (Nat.lt_add_of_pos_right (by decide)) (add_lt_add_const (by decide)) hLoc (fits_of_lt_pow32 hw (by decide))
  have hBS := bytesLitStores_str_fits (w := w) (nLocals := nLocals) (curReg := nLocals + 2) (oneReg := nLocals + 3) (tmpReg := nLocals + 4) hw hLoc (add_lt_add_const (by decide)) (add_lt_add_const (by decide)) (add_lt_add_const (by decide)) bs
  have hSF : ∀ ins ∈ ([.const nLocals bs.length] ++ emitAllocHdrCode nLocals 3 nLocals (nLocals + 1) ++
      [.mov (nLocals + 2) (nLocals + 1), .const (nLocals + 3) 1] ++
      bytesLitStores (nLocals + 2) (nLocals + 3) (nLocals + 4) bs ++ [.mov d (nLocals + 1)]), isStraightInstr ins ∧ instrFitsW w ins := by
    intro ins hm; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ((((rfl | h) | (rfl | rfl)) | h) | rfl)
    · exact ⟨trivial, hF32 nLocals (Nat.lt_add_of_pos_right (by decide)), hFitLen⟩
    · exact hAH ins h
    · exact ⟨trivial, hF32 (nLocals + 2) (add_lt_add_const (by decide)), hF32 (nLocals + 1) (add_lt_add_const (by decide))⟩
    · exact ⟨trivial, hF32 (nLocals + 3) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩
    · exact hBS ins h
    · exact ⟨trivial, hF32 d (lt_add_of_lt hd), hF32 (nLocals + 1) (add_lt_add_const (by decide))⟩
  refine funTriple_straight (fun i hi => (hSF i hi).1) (fun i hi => (hSF i hi).2) fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ hHp => ?_
  simp only [evalPureAtom, Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
  have hD := hOk.hDisj; have hLo := hOk.hLoHp; have hHpM := hOk.hHpMax
  have hHpN : st.hp + (2 + bs.length) ≤ maxAddr := Nat.le_trans (Nat.add_le_add_left hCle.2.2.2 st.hp) hHp
  have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hD hLo hHpM hr
  let st1 := detStep1 st (.const nLocals bs.length)
  obtain ⟨h1s0, h1Ne, _, h1Pres⟩ := step_reg_write (st := st) (st' := st1) (r := nLocals) (v := bs.length) (hp := st.hp) hD (Nat.lt_add_of_pos_right (by decide)) rfl rfl
  obtain ⟨st2, hst2, hSf1, hBk1, hHp1B, h2Fp, h2Hp, _, h2s1, h2Reg, h2Tag, h2Len, h2Pres⟩ :=
    detRun_emitAllocHdr_wrap (tag := 3) (lenReg := nLocals) (ptrReg := nLocals + 1) (lo := lo) (st0 := st) (st := st1)
      (Nat.lt_add_of_pos_right (by decide)) (add_lt_add_const (by decide)) (add_pos_ne (by decide)) (fits_of_lt_pow32 hw (by decide)) hD hLo rfl rfl h1s0 hHpN hOk.hFitMax
  have h2D : st2.fp + nLocals + 8 ≤ lo := h2Fp ▸ hD
  have hR2 : ∀ r < nLocals + 8, st2.fp + r ≤ maxAddr := fun r hr => h2Fp ▸ hR r hr
  let st2a := detStep1 st2 (.mov (nLocals + 2) (nLocals + 1))
  let st3 := detStep1 st2a (.const (nLocals + 3) 1)
  let st4 := detRun (bytesLitStores (nLocals + 2) (nLocals + 3) (nLocals + 4) bs) st3
  let st5 := detStep1 st4 (.mov d (nLocals + 1))
  obtain ⟨h2as2, h2aNe, h2aH, h2aP⟩ := step_reg_write (st := st2) (st' := st2a) (r := nLocals + 2) (v := st.hp) (hp := st.hp) h2D (add_lt_add_const (by decide)) rfl (by dsimp [st2a, detStep1, VMState.setReg]; rw [h2s1])
  obtain ⟨h3s3, h3Ne, h3H, h3P⟩ := step_reg_write (st := st2a) (st' := st3) (r := nLocals + 3) (v := 1) (hp := st.hp) h2D (add_lt_add_const (by decide)) rfl rfl
  obtain ⟨hSf3, hBk3, hHp3, h4Hp, h4Reg, h4Pres, h4Low, h4Elems⟩ :=
    detRun_bytesLitStores hw bs st3 st.hp 0 h2D hLo (Nat.le_refl _) (by change st.hp + 2 + 0 + bs.length ≤ st2.hp; rw [h2Hp, Nat.add_zero, Nat.add_assoc]) (by change st2.hp ≤ maxAddr; rw [h2Hp]; exact hHpN) hOk.hFitMax ((h3Ne _ (add_ne_add_of_ne (by decide))).trans h2as2) h3s3
  have h4Fp : st4.fp = st.fp := (detRun_fp _ _).trans h2Fp
  have hPres04 : RegionPreserved st.fp lo st.hp st.mem st4.mem :=
    ((h1Pres.trans (Nat.le_refl _) h2Pres).trans (Nat.le_refl _) (by rw [← h2Fp]; exact h2aP.trans (Nat.le_refl _) h3P)).trans (Nat.le_refl _) (by rw [← h2Fp]; exact h4Pres)
  have hRepr4 : ReprFVal w st4.mem lo (st.hp + (2 + bs.length)) st.hp (.bytes bs) :=
    .bytes hLo (Nat.le_of_eq (Nat.add_assoc ..)) (by rw [h4Low _ hLo (Nat.lt_add_of_pos_right (by decide)), h3H _ hLo, h2aH _ hLo, h2Tag])
      (by rw [h4Low _ (le_add_of_le hLo) (add_lt_add_const (by decide)), h3H _ (le_add_of_le hLo), h2aH _ (le_add_of_le hLo), h2Len]) hFitLen
      (fun i hi => by rw [show st.hp + 2 + i = st.hp + 2 + 0 + i by rw [Nat.add_zero], h4Elems i hi])
  obtain ⟨hSf4, h5Hp, hPres05, hFrame5⟩ := step_finish_mov hd (add_lt_add_const (by decide)) hD hLo (Nat.le_add_right _ _) hHpN hOk.hFrame h4Fp (h4Hp.trans h2Hp)
    ((h4Reg (nLocals + 1) (add_lt_add_const (by decide))).trans ((h3Ne _ (add_ne_add_of_ne (by decide))).trans ((h2aNe _ (add_ne_add_of_ne (by decide))).trans h2s1)))
    (fun i hi => (h4Reg i (lt_add_of_lt hi)).trans ((h3Ne i (ne_add_of_lt hi)).trans ((h2aNe i (ne_add_of_lt hi)).trans ((h2Reg i (lt_add_of_lt hi) (ne_add_of_lt hi)).trans (h1Ne i (Nat.ne_of_lt hi))))))
    hPres04 hRepr4
  have hRunEq : detRun ([.const nLocals bs.length] ++ emitAllocHdrCode nLocals 3 nLocals (nLocals + 1) ++
      [.mov (nLocals + 2) (nLocals + 1), .const (nLocals + 3) 1] ++
      bytesLitStores (nLocals + 2) (nLocals + 3) (nLocals + 4) bs ++ [.mov d (nLocals + 1)]) st = st5 := by
    simp only [detRun_append]; rw [show detRun [.const nLocals bs.length] st = st1 from rfl, ← hst2]; rfl
  exact ⟨Function.update env d (.bytes bs), { steps := bs.length + 1, heap := 2 + bs.length },
    by simp [evalPureAtom], hCle,
    by have hMul := Nat.mul_le_mul_right (bs.length + 1) hMult; simp [emitAllocHdrCode, bytesLitStores_length]; omega,
    by simp only [detRunSafe_append, detRun_append]; rw [show detRun [.const nLocals bs.length] st = st1 from rfl, ← hst2]
       exact ⟨⟨⟨⟨⟨⟨hFitLen, hR _ (Nat.lt_add_of_pos_right (by decide))⟩, trivial⟩, hSf1⟩,
         detRun_pair_safe ⟨hR2 _ (add_lt_add_const (by decide)), hR2 _ (add_lt_add_const (by decide))⟩ ⟨fits_of_lt_pow32 hw (by decide), hR2 _ (add_lt_add_const (by decide))⟩⟩, hSf3⟩, ⟨hSf4, trivial⟩⟩,
    by simp only [detRunBulk_append, detRun_append]; rw [show detRun [.const nLocals bs.length] st = st1 from rfl, ← hst2, hBk1, show detRun [.mov (nLocals + 2) (nLocals + 1), .const (nLocals + 3) 1] st2 = st3 from rfl, hBk3]; rfl,
    by simp only [detRunHeap_append, detRun_append]; rw [show detRun [.const nLocals bs.length] st = st1 from rfl, ← hst2, hHp1B, show detRun [.mov (nLocals + 2) (nLocals + 1), .const (nLocals + 3) 1] st2 = st3 from rfl, hHp3]; dsimp only [detRunHeap, detHeap1]; simp only [Nat.add_zero, Nat.zero_add]; exact Nat.le_refl _,
    by rw [hRunEq, h5Hp]; exact hHpN, by rw [hRunEq]; exact hPres05, by rw [hRunEq, h5Hp]; exact hFrame5⟩

@[expose] def compileBytesLen (nLocals d src : Nat) : Stmt :=
  straightStmt ([.load nLocals src 1] ++ emitBox2Code nLocals d 2 nLocals)

theorem stmtCodeLen_compileBytesLen (nLocals d src : Nat) :
    stmtCodeLen (compileBytesLen nLocals d src) = 7 := by
  simp [compileBytesLen, emitBox2Code, straightStmt, seqList, instrToStmt, stmtCodeLen]

theorem funTriple_bytesLen {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult d src : Nat}
    {prog : VMProg} (hw : 64 ≤ w) (hMult : 7 ≤ stepMult) (hLoc : nLocals + 8 < 2 ^ 32)
    (hd : d < nLocals) (hs : src < nLocals) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (compileBytesLen nLocals d src) (fun env => pure (evalPureAtom (.bytesLen d src) env))
      (PureAtomPre w nLocals (.bytesLen d src)) := by
  refine funTriple_box2_of_pre hw (by simp; omega) hd (by omega) hLoc (fits_of_lt_pow32 hw (by omega))
    (by intro i hi; simp at hi; subst hi; exact ⟨trivial, fits_of_lt_pow32 hw (by omega), fits_of_lt_pow32 hw (by omega), fits_of_lt_pow32 hw (by omega)⟩)
    fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ _ => ?_
  dsimp only [evalPureAtom] at hEv; cases hS : env src with
  | bytes bs =>
      rw [hS] at hEv; simp only [Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
      obtain ⟨_, hBhi, _, hBlen, hFitL, _⟩ := ReprFVal.bytes_iff.mp (hS ▸ hOk.hFrame src hs)
      have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hOk.hDisj hOk.hLoHp hOk.hHpMax hr
      exact ⟨.nat bs.length, _, by simp [evalPureAtom, hS], hCle, by dsimp; omega, by dsimp; omega,
        ⟨⟨hR _ (by omega), hR _ (by omega), by dsimp only [VMState.reg]; omega⟩, trivial⟩, rfl, rfl, rfl,
        RegionPreserved.update_frame hOk.hDisj (by omega),
        fun i hi => by dsimp only [detRun, detStep1, VMState.reg, VMState.setReg]; rw [Function.update_of_ne (reg_ne_reg (Nat.ne_of_lt hi))],
        fun _ _ hlo hhi htag hval => .nat hlo hhi htag (by rw [hval]; simp [detRun, detStep1, VMState.reg, VMState.setReg, hBlen]) hFitL⟩
  | _ => rw [hS] at hEv; cases hEv

/-- Shared 4-instruction bulk bytes comparison body (`memEq` or `memLt`) placing `0/1` into `s2`. -/
@[expose] def bytesBulkCmpCode (nLocals a b : Nat) (op : VMBulkOp) : List VMInstr :=
  [.const (nLocals + 4) 2, .bin .add (nLocals + 2) a (nLocals + 4),
   .bin .add (nLocals + 3) b (nLocals + 4), .bulk op (nLocals + 2) (nLocals + 3) nLocals]

private theorem bytesBulkCmpCode_str_fits {w nLocals a b : Nat} {op : VMBulkOp}
    (hw : 64 ≤ w) (hLoc : nLocals + 8 < 2 ^ 32) (ha : a < nLocals) (hb : b < nLocals) :
    ∀ ins ∈ bytesBulkCmpCode nLocals a b op, isStraightInstr ins ∧ instrFitsW w ins := by
  intro ins hm; simp only [bytesBulkCmpCode, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨trivial, fits_of_lt_pow32 hw (add_lt_pow32 hLoc (by decide)), fits_of_lt_pow32 hw (by decide)⟩
  · exact ⟨trivial, fits_of_lt_pow32 hw (add_lt_pow32 hLoc (by decide)), fits_of_lt_pow32 hw (lt_pow32_of_lt hLoc ha), add_lt_pow32 hLoc (by decide)⟩
  · exact ⟨trivial, fits_of_lt_pow32 hw (add_lt_pow32 hLoc (by decide)), fits_of_lt_pow32 hw (lt_pow32_of_lt hLoc hb), add_lt_pow32 hLoc (by decide)⟩
  · exact ⟨trivial, fits_of_lt_pow32 hw (add_lt_pow32 hLoc (by decide)), fits_of_lt_pow32 hw (add_lt_pow32 hLoc (by decide)), lt_pow32_base hLoc⟩

private theorem detRun_bytesBulkCmp {w nLocals lo maxAddr a b : Nat} {op : VMBulkOp} {st : VMState}
    {ba bb : List UInt8} (hw : 64 ≤ w) (hOp : op = .memEq ∨ op = .memLt)
    (ha : a < nLocals) (hb : b < nLocals) (hD : st.fp + nLocals + 8 ≤ lo) (hLo : lo ≤ st.hp)
    (hHpM : st.hp ≤ maxAddr) (hFitMax : Fits w maxAddr)
    (hRa : ReprFVal w st.mem lo st.hp (st.reg a) (.bytes ba))
    (hRb : ReprFVal w st.mem lo st.hp (st.reg b) (.bytes bb))
    (hLenEq : ba.length = bb.length) (hs0 : st.reg nLocals = ba.length) :
    let code := bytesBulkCmpCode nLocals a b op; let st' := detRun code st
    detRunSafe w maxAddr code st ∧ detRunBulk code st = ba.length ∧ detRunHeap code st = 0 ∧
    st'.hp = st.hp ∧ (∀ i < nLocals, st'.reg i = st.reg i) ∧ RegionPreserved st.fp lo st.hp st.mem st'.mem ∧
    st'.reg (nLocals + 2) = (if (match op with | .memEq => decide (ba = bb) | .memLt => bytesLexLt ba bb | _ => false) then 1 else 0) := by
  obtain ⟨hAlo, hAhi, _, _, _, hAdata⟩ := ReprFVal.bytes_iff.mp hRa
  obtain ⟨hBlo, hBhi, _, _, _, hBdata⟩ := ReprFVal.bytes_iff.mp hRb
  have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hD hLo hHpM hr
  let st1 := detStep1 st (.const (nLocals + 4) 2)
  let st2 := detStep1 st1 (.bin .add (nLocals + 2) a (nLocals + 4))
  let st3 := detStep1 st2 (.bin .add (nLocals + 3) b (nLocals + 4))
  let st4 := detStep1 st3 (.bulk op (nLocals + 2) (nLocals + 3) nLocals)
  obtain ⟨h1s4, h1Ne, h1H, h1P⟩ := step_reg_write (st := st) (st' := st1) (r := nLocals + 4) (v := 2) (hp := st.hp) hD (add_lt_add_const (by decide)) rfl rfl
  obtain ⟨h2s2, h2Ne, h2H, h2P⟩ := step_reg_write (st := st1) (st' := st2) (r := nLocals + 2) (v := st.reg a + 2) (hp := st.hp) hD (add_lt_add_const (by decide)) rfl
    (by dsimp [st2, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h1Ne _ (ne_add_of_lt ha), h1s4])
  obtain ⟨h3s3, h3Ne, h3H, h3P⟩ := step_reg_write (st := st2) (st' := st3) (r := nLocals + 3) (v := st.reg b + 2) (hp := st.hp) hD (add_lt_add_const (by decide)) rfl
    (by dsimp [st3, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h2Ne _ (ne_add_of_lt hb), h1Ne _ (ne_add_of_lt hb), h2Ne _ (add_ne_add_of_ne (by decide)), h1s4])
  have h3s2 : st3.reg (nLocals + 2) = st.reg a + 2 := (h3Ne _ (add_ne_add_of_ne (by decide))).trans h2s2
  have h3s0 : st3.reg nLocals = ba.length := (h3Ne _ (ne_add_pos (by decide))).trans ((h2Ne _ (ne_add_pos (by decide))).trans ((h1Ne _ (ne_add_pos (by decide))).trans hs0))
  have h3A : ∀ i (hi : i < ba.length), st3.mem (st.reg a + 2 + i) = ba[i].toNat := fun i hi => by
    rw [h3H _ (le_of_le_add_add hAlo), h2H _ (le_of_le_add_add hAlo), h1H _ (le_of_le_add_add hAlo)]; exact hAdata i hi
  have h3B : ∀ i (hi : i < bb.length), st3.mem (st.reg b + 2 + i) = bb[i].toNat := fun i hi => by
    rw [h3H _ (le_of_le_add_add hBlo), h2H _ (le_of_le_add_add hBlo), h1H _ (le_of_le_add_add hBlo)]; exact hBdata i hi
  let resB := match op with | .memEq => decide (ba = bb) | .memLt => bytesLexLt ba bb | _ => false
  have h4Mem : st4.mem = Function.update st3.mem (st3.fp + (nLocals + 2)) (if resB then 1 else 0) := by
    rcases hOp with rfl | rfl
    · dsimp [st4, resB, detStep1, vmBulkState, VMState.setReg]; rw [h3s2, h3s3, h3s0, memEqRange_bytes_eq hLenEq h3A h3B]
    · dsimp [st4, resB, detStep1, vmBulkState, VMState.setReg]; rw [h3s2, h3s3, h3s0, memLtRange_bytes_eq hLenEq h3A h3B]
  have h4Fp : st4.fp = st.fp := by rcases hOp with rfl | rfl <;> rfl
  obtain ⟨h4s2, h4Ne, _, h4P⟩ := step_reg_write (st := st3) (st' := st4) (r := nLocals + 2) (v := if resB then 1 else 0) (hp := st.hp) hD (add_lt_add_const (by decide)) h4Fp h4Mem
  exact ⟨⟨⟨fits_of_lt_pow32 hw (by decide), hR _ (add_lt_add_const (by decide))⟩,
      ⟨hR _ (add_lt_add_const (by decide)), hR _ (lt_add_of_lt ha), hR _ (add_lt_add_const (by decide)), fits_of_le (by rw [RAMBinOp.eval, h1Ne _ (ne_add_of_lt ha), h1s4]; exact Nat.le_trans (Nat.le_add_right _ ba.length) (Nat.le_trans hAhi hHpM)) hFitMax⟩,
      ⟨hR _ (add_lt_add_const (by decide)), hR _ (lt_add_of_lt hb), hR _ (add_lt_add_const (by decide)), fits_of_le (by rw [RAMBinOp.eval, h2Ne _ (ne_add_of_lt hb), h1Ne _ (ne_add_of_lt hb), h2Ne _ (add_ne_add_of_ne (by decide)), h1s4]; exact Nat.le_trans (Nat.le_add_right _ bb.length) (Nat.le_trans hBhi hHpM)) hFitMax⟩,
      ⟨hOp.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)),
        hR _ (add_lt_add_const (by decide)), hR _ (add_lt_add_const (by decide)), hR _ (Nat.lt_add_of_pos_right (by decide)),
        by rw [h3s2, h3s0]; exact Nat.le_trans hAhi hHpM, by rw [h3s3, h3s0, hLenEq]; exact Nat.le_trans hBhi hHpM⟩, trivial⟩,
    by dsimp only [bytesBulkCmpCode, detRunBulk, detBulk1]; change 0 + (0 + (0 + (st3.reg nLocals + 0))) = ba.length; rw [h3s0]; simp only [Nat.add_zero, Nat.zero_add],
    by rcases hOp with rfl | rfl <;> rfl, by rcases hOp with rfl | rfl <;> rfl,
    fun i hi => (h4Ne i (ne_add_of_lt hi)).trans ((h3Ne i (ne_add_of_lt hi)).trans ((h2Ne i (ne_add_of_lt hi)).trans (h1Ne i (ne_add_of_lt hi)))),
    ((h1P.trans (Nat.le_refl _) h2P).trans (Nat.le_refl _) h3P).trans (Nat.le_refl _) h4P, h4s2⟩

@[expose] def compileBytesEq (nLocals d a b : Nat) : Stmt :=
  .seq (straightStmt [.load nLocals a 1, .load (nLocals + 1) b 1])
    (.seq (.iteEq nLocals (nLocals + 1) (straightStmt (bytesBulkCmpCode nLocals a b .memEq)) (.const (nLocals + 2) 0))
      (straightStmt (emitBox2Code nLocals d 1 (nLocals + 2))))

theorem stmtCodeLen_compileBytesEq (nLocals d a b : Nat) :
    stmtCodeLen (compileBytesEq nLocals d a b) = 15 := by
  simp [compileBytesEq, bytesBulkCmpCode, emitBox2Code, straightStmt, seqList, instrToStmt, stmtCodeLen]

theorem funTriple_bytesEq {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult d a b : Nat}
    {prog : VMProg} (hw : 64 ≤ w) (hMult : 15 ≤ stepMult) (hLoc : nLocals + 8 < 2 ^ 32)
    (hd : d < nLocals) (ha : a < nLocals) (hb : b < nLocals) (hPCFit : Fits w (basePC + 15)) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (compileBytesEq nLocals d a b) (fun env => pure (evalPureAtom (.bytesEq d a b) env))
      (PureAtomPre w nLocals (.bytesEq d a b)) := by
  have hF32 : ∀ r, r < nLocals + 8 → Fits w r := fun r hr => fits_of_lt_pow32 hw (Nat.lt_trans hr hLoc)
  have hPreSF : ∀ ins ∈ ([.load nLocals a 1, .load (nLocals + 1) b 1] : List VMInstr), isStraightInstr ins ∧ instrFitsW w ins := fun i hi => by
    simp at hi; rcases hi with rfl | rfl
    · exact ⟨trivial, hF32 nLocals (Nat.lt_add_of_pos_right (by decide)), hF32 a (lt_add_of_lt ha), fits_of_lt_pow32 hw (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 1) (add_lt_add_const (by decide)), hF32 b (lt_add_of_lt hb), fits_of_lt_pow32 hw (by decide)⟩
  have hCmpSF := bytesBulkCmpCode_str_fits (w := w) (nLocals := nLocals) (a := a) (b := b) (op := .memEq) hw hLoc ha hb
  have hBoxSF := emitBox2Code_str_fits (w := w) (nLocals := nLocals) (dst := d) (tag := 1) (valReg := nLocals + 2) hw hd (add_lt_add_const (by decide)) hLoc (fits_of_lt_pow32 hw (by decide))
  have hFits : StmtFitsW w basePC (compileBytesEq nLocals d a b) := by
    rw [compileBytesEq, stmtFitsW_seq_iff, stmtFitsW_seq_iff]
    exact ⟨stmtFitsW_straightStmt (fun i hi => (hPreSF i hi).1) (fun i hi => (hPreSF i hi).2),
      stmtFitsW_iteEq (hF32 nLocals (Nat.lt_add_of_pos_right (by decide))) (hF32 (nLocals + 1) (add_lt_add_const (by decide)))
        (by simp [bytesBulkCmpCode, straightStmt, seqList, instrToStmt, stmtCodeLen, Nat.add_assoc]; exact fits_of_le (Nat.add_le_add_left (by decide) basePC) hPCFit)
        (fun i hi => by simp [compileStmt] at hi; subst hi; exact ⟨hF32 (nLocals + 2) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩)
        (stmtFitsW_straightStmt (fun i hi => (hCmpSF i hi).1) (fun i hi => (hCmpSF i hi).2)),
      stmtFitsW_straightStmt (fun i hi => (hBoxSF i hi).1) (fun i hi => (hBoxSF i hi).2)⟩
  refine funTriple_of_det hFits fun hCode st env budget hOk ⟨_, _, hEv, hCle, _⟩ hHp => ?_
  dsimp only [evalPureAtom] at hEv; cases hA : env a with
  | bytes ba => cases hB : env b with
    | bytes bb =>
        rw [hA, hB] at hEv; simp only [Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
        obtain ⟨hAlo, hAhi, _, hAlen, _, _⟩ := ReprFVal.bytes_iff.mp (hA ▸ hOk.hFrame a ha)
        obtain ⟨hBlo, hBhi, _, hBlen, _, _⟩ := ReprFVal.bytes_iff.mp (hB ▸ hOk.hFrame b hb)
        have hD := hOk.hDisj; have hLo := hOk.hLoHp; have hHpM := hOk.hHpMax
        have hHp2 : st.hp + 2 ≤ maxAddr := Nat.le_trans (Nat.add_le_add_left hCle.2.2.2 st.hp) hHp
        have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hD hLo hHpM hr
        let pre : List VMInstr := [.load nLocals a 1, .load (nLocals + 1) b 1]
        have hCPre : CodeAt prog fnId basePC pre := by have := CodeAt_seq_left hCode; rwa [compileStmt_straightStmt basePC pre (fun i hi => (hPreSF i hi).1)] at this
        have hCBr : CodeAt prog fnId (basePC + 2) (compileStmt (basePC + 2) (.iteEq nLocals (nLocals + 1) (straightStmt (bytesBulkCmpCode nLocals a b .memEq)) (.const (nLocals + 2) 0))) := by
          simpa [pre, straightStmt, seqList, instrToStmt, stmtCodeLen] using CodeAt_seq_left (CodeAt_seq_right hCode)
        have hCBox : CodeAt prog fnId (basePC + 9) (emitBox2Code nLocals d 1 (nLocals + 2)) := by
          have := CodeAt_seq_right (CodeAt_seq_right hCode); rw [compileStmt_straightStmt _ _ (fun i hi => (hBoxSF i hi).1)] at this
          simpa [pre, bytesBulkCmpCode, straightStmt, seqList, instrToStmt, stmtCodeLen] using this
        let st1a := detStep1 st (.load nLocals a 1); let st1 := detStep1 st1a (.load (nLocals + 1) b 1)
        obtain ⟨h1as0, h1aNe, h1aH, h1aP⟩ := step_reg_write (st := st) (st' := st1a) (r := nLocals) (v := ba.length) (hp := st.hp) hD (Nat.lt_add_of_pos_right (by decide)) rfl (by dsimp [st1a, detStep1, VMState.setReg, VMState.reg]; rw [hAlen])
        obtain ⟨h1s1, h1Ne, _, h1bP⟩ := step_reg_write (st := st1a) (st' := st1) (r := nLocals + 1) (v := bb.length) (hp := st.hp) hD (add_lt_add_const (by decide)) rfl
          (by dsimp [st1, detStep1, VMState.setReg]; rw [h1aNe _ (Nat.ne_of_lt hb)]; dsimp only [VMState.reg]; rw [h1aH _ (le_add_of_le hBlo)]; exact congrArg (Function.update st1a.mem (st1a.fp + (nLocals + 1))) hBlen)
        have h1s0 : st1.reg nLocals = ba.length := (h1Ne _ (ne_add_pos (by decide))).trans h1as0
        have h1Loc : ∀ i < nLocals, st1.reg i = st.reg i := fun i hi => (h1Ne i (ne_add_of_lt hi)).trans (h1aNe i (Nat.ne_of_lt hi))
        have h1Pres := h1aP.trans (Nat.le_refl _) h1bP
        have hSfPre : detRunSafe w maxAddr pre st := detRun_pair_safe ⟨hR _ (Nat.lt_add_of_pos_right (by decide)), hR _ (lt_add_of_lt ha), load1_bytes_le_max hAhi hHpM⟩
          ⟨hR _ (add_lt_add_const (by decide)), hR _ (lt_add_of_lt hb), by rw [h1aNe _ (Nat.ne_of_lt hb)]; exact load1_bytes_le_max hBhi hHpM⟩
        obtain ⟨hFn1, hPC1, r01⟩ := DetReach.of_detRun (W := W) pre st hOk.hFn (by rw [hOk.hPC]; exact hCPre) hSfPre hOk.hCS
        change st1.curFn = fnId at hFn1; change st1.pc = st.pc + pre.length at hPC1
        change DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st st1 pre.length (detRunBulk pre st) (detRunHeap pre st) at r01
        have h1CS : st1.callStack.length ≤ maxCallDepth := by rw [r01.hcs]; exact hOk.hCS
        have rBr := DetReach.step_brEq (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := st1)
          (by rw [hFn1, hPC1, hOk.hPC]; exact CodeAt_iteEq_branch hCBr) h1CS (hR _ (Nat.lt_add_of_pos_right (by decide))) (hR _ (add_lt_add_const (by decide)))
        have hMid : ∃ st2 : VMState, st2.curFn = fnId ∧ st2.pc = basePC + 9 ∧ st2.fp = st.fp ∧ st2.hp = st.hp ∧ st2.callStack.length ≤ maxCallDepth ∧
            st2.reg (nLocals + 2) = (if decide (ba = bb) then 1 else 0) ∧ (∀ i < nLocals, st2.reg i = st.reg i) ∧
            RegionPreserved st.fp lo st.hp st.mem st2.mem ∧ DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st1 st2 5 (min ba.length bb.length) 0 := by
          by_cases hLenEq : ba.length = bb.length
          · simp only [h1s0, h1s1, hLenEq, ↓reduceIte, stmtCodeLen] at rBr
            let st1' := { st1 with pc := basePC + 5, steps := st1.steps + 1 }
            obtain ⟨hSfC, hBkC, hHpC, hHp2, hLoc2, hPres12, hs2⟩ :=
              detRun_bytesBulkCmp (op := .memEq) (st := st1') hw (Or.inl rfl) ha hb hD hLo hHpM hOk.hFitMax
                (by change ReprFVal w st1.mem lo st1.hp (st1.reg a) (.bytes ba); rw [h1Loc a ha]; exact (hA ▸ hOk.hFrame a ha).agree h1Pres.2 (Nat.le_refl _))
                (by change ReprFVal w st1.mem lo st1.hp (st1.reg b) (.bytes bb); rw [h1Loc b hb]; exact (hB ▸ hOk.hFrame b hb).agree h1Pres.2 (Nat.le_refl _))
                hLenEq h1s0
            have hCThen : CodeAt prog fnId (basePC + 5) (bytesBulkCmpCode nLocals a b .memEq) := by
              have := CodeAt_iteEq_then hCBr; rw [compileStmt_straightStmt _ _ (fun i hi => (hCmpSF i hi).1)] at this; simpa [stmtCodeLen] using this
            obtain ⟨hFn2, hPC2, r2⟩ := DetReach.of_detRun (W := W) (bytesBulkCmpCode nLocals a b .memEq) st1' hFn1 hCThen hSfC h1CS
            exact ⟨detRun (bytesBulkCmpCode nLocals a b .memEq) st1', hFn2, by rw [hPC2]; rfl, detRun_fp _ _, hHp2,
              by rw [r2.hcs]; exact h1CS, hs2, fun i hi => (hLoc2 i hi).trans (h1Loc i hi), h1Pres.trans (Nat.le_refl _) hPres12,
              (rBr.trans r2).mono (by simp [bytesBulkCmpCode]) (by rw [hBkC, hLenEq]; simp) (by rw [hHpC])⟩
          · simp only [h1s0, h1s1, hLenEq, ↓reduceIte, hPC1, hOk.hPC] at rBr
            let st1' := { st1 with pc := basePC + 3, steps := st1.steps + 1 }
            have rC := DetReach.step_one (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := st1') (ins := .const (nLocals + 2) 0)
              (by dsimp [st1']; rw [hFn1]; exact (CodeAt_iteEq_else hCBr).singleton) ⟨fits_of_lt_pow32 hw (by decide), hR _ (add_lt_add_const (by decide))⟩ h1CS
            let st1'' := detStep1 st1' (.const (nLocals + 2) 0)
            have rJ := DetReach.step_jmp (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := st1'')
              (by dsimp [st1'', st1', detStep1, VMState.setReg]; rw [hFn1]; simpa [stmtCodeLen, Nat.add_assoc] using CodeAt_iteEq_jmp hCBr) (hR 0 (Nat.zero_lt_succ _)) h1CS
            have hNe : ba ≠ bb := fun h => hLenEq (congrArg List.length h)
            exact ⟨{ st1'' with pc := basePC + 9, steps := st1''.steps + 1 }, hFn1, rfl, rfl, rfl, h1CS,
              by simp [st1'', st1', detStep1, VMState.reg, VMState.setReg, hNe],
              fun i hi => by dsimp [st1'', st1', detStep1, VMState.reg, VMState.setReg]; rw [Function.update_of_ne (reg_ne_reg (ne_add_of_lt hi))]; exact h1Loc i hi,
              h1Pres.trans (Nat.le_refl _) (RegionPreserved.update_frame hD (add_lt_add_const (by decide))),
              by simpa [bytesBulkCmpCode, straightStmt, seqList, instrToStmt, stmtCodeLen] using ((rBr.trans rC).trans rJ).mono (s2 := 5) (b2 := min ba.length bb.length) (h2 := 0) (by decide) (Nat.zero_le _) (Nat.le_refl 0)⟩
        obtain ⟨st2, hFn2, hPC2, hFP2, hHp2', hCS2, h2s2, h2Loc, hPres02, r12⟩ := hMid
        obtain ⟨hSfB, hBkB, hHpB, hHp3, hTag3, hVal3, hDst3, hOther3, hPres23⟩ :=
          detRun_emitBox2 (tag := 1) (valReg := nLocals + 2) (lo := lo) (st := st2) hd (add_lt_add_const (by decide)) (fits_of_lt_pow32 hw (by decide)) (by rw [hFP2]; exact hD) (by rw [hHp2']; exact hLo) (by rw [hHp2']; exact hHp2) hOk.hFitMax
        obtain ⟨hFn3, hPC3, r23⟩ := DetReach.of_detRun (W := W) (emitBox2Code nLocals d 1 (nLocals + 2)) st2 hFn2 (by rw [hPC2]; exact hCBox) hSfB hCS2
        have hPres03 := hPres02.trans (Nat.le_refl _) (by rw [← hFP2, ← hHp2']; exact hPres23)
        refine ⟨detRun (emitBox2Code nLocals d 1 (nLocals + 2)) st2, Function.update env d (.bool (decide (ba = bb))), { steps := 1, bulk := min ba.length bb.length, heap := 2 },
          by simp [evalPureAtom, hA, hB], hCle, hFn3, by rw [hPC3, hPC2, stmtCodeLen_compileBytesEq]; rfl, by rw [hHp3, hHp2']; exact hHp2, hPres03, ?_,
          ((r01.trans r12).trans r23).mono (by simp only [pre, emitBox2Code, List.length_cons, List.length_nil]; exact Nat.le_trans (by decide) (le_mul_one_of_le hMult)) (by rw [hBkB]; simp [pre, detRunBulk, detBulk1]) (by rw [hHpB]; simp [pre, detRunHeap, detHeap1])⟩
        rw [(detRun_fp _ _).trans hFP2, hHp3, hHp2']
        exact hOk.hFrame.update_with_heap (Nat.le_add_right st.hp 2) hPres03.2
          (fun i hi hne => by have := (hOther3 i hi hne).trans (h2Loc i hi); rw [VMState.reg, (detRun_fp _ _).trans hFP2] at this; exact this)
          (by rw [← hHp2']; have := hDst3; rw [VMState.reg, (detRun_fp _ _).trans hFP2] at this; exact this)
          (.bool hLo (Nat.le_refl _) (by rw [← hHp2']; exact hTag3) (by rw [← hHp2', hVal3, h2s2]))
    | _ => rw [hA, hB] at hEv; cases hEv
  | _ => rw [hA] at hEv; cases hEv

@[expose] def compileBytesLt (nLocals d a b : Nat) : Stmt :=
  .seq (straightStmt [.load nLocals a 1, .load (nLocals + 1) b 1])
    (.seq (.iteLt nLocals (nLocals + 1) (.const (nLocals + 2) 1)
        (.iteEq nLocals (nLocals + 1) (straightStmt (bytesBulkCmpCode nLocals a b .memLt)) (.const (nLocals + 2) 0)))
      (straightStmt (emitBox2Code nLocals d 1 (nLocals + 2))))

theorem stmtCodeLen_compileBytesLt (nLocals d a b : Nat) :
    stmtCodeLen (compileBytesLt nLocals d a b) = 18 := by
  simp [compileBytesLt, bytesBulkCmpCode, emitBox2Code, straightStmt, seqList, instrToStmt, stmtCodeLen]

theorem funTriple_bytesLt {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult d a b : Nat}
    {prog : VMProg} (hw : 64 ≤ w) (hMult : 18 ≤ stepMult) (hLoc : nLocals + 8 < 2 ^ 32)
    (hd : d < nLocals) (ha : a < nLocals) (hb : b < nLocals) (hPCFit : Fits w (basePC + 18)) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (compileBytesLt nLocals d a b) (fun env => pure (evalPureAtom (.bytesLt d a b) env))
      (PureAtomPre w nLocals (.bytesLt d a b)) := by
  have hF32 : ∀ r, r < nLocals + 8 → Fits w r := fun r hr => fits_of_lt_pow32 hw (Nat.lt_trans hr hLoc)
  have hPreSF : ∀ ins ∈ ([.load nLocals a 1, .load (nLocals + 1) b 1] : List VMInstr), isStraightInstr ins ∧ instrFitsW w ins := fun i hi => by
    simp at hi; rcases hi with rfl | rfl
    · exact ⟨trivial, hF32 nLocals (Nat.lt_add_of_pos_right (by decide)), hF32 a (lt_add_of_lt ha), fits_of_lt_pow32 hw (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 1) (add_lt_add_const (by decide)), hF32 b (lt_add_of_lt hb), fits_of_lt_pow32 hw (by decide)⟩
  have hCmpSF := bytesBulkCmpCode_str_fits (w := w) (nLocals := nLocals) (a := a) (b := b) (op := .memLt) hw hLoc ha hb
  have hBoxSF := emitBox2Code_str_fits (w := w) (nLocals := nLocals) (dst := d) (tag := 1) (valReg := nLocals + 2) hw hd (add_lt_add_const (by decide)) hLoc (fits_of_lt_pow32 hw (by decide))
  have hFits : StmtFitsW w basePC (compileBytesLt nLocals d a b) := by
    rw [compileBytesLt, stmtFitsW_seq_iff, stmtFitsW_seq_iff]
    exact ⟨stmtFitsW_straightStmt (fun i hi => (hPreSF i hi).1) (fun i hi => (hPreSF i hi).2),
      stmtFitsW_iteLt (hF32 nLocals (Nat.lt_add_of_pos_right (by decide))) (hF32 (nLocals + 1) (add_lt_add_const (by decide)))
        (by simp [bytesBulkCmpCode, straightStmt, seqList, instrToStmt, stmtCodeLen, Nat.add_assoc]; exact fits_of_le (Nat.add_le_add_left (by decide) basePC) hPCFit)
        (stmtFitsW_iteEq (hF32 nLocals (Nat.lt_add_of_pos_right (by decide))) (hF32 (nLocals + 1) (add_lt_add_const (by decide)))
          (by simp [bytesBulkCmpCode, straightStmt, seqList, instrToStmt, stmtCodeLen, Nat.add_assoc]; exact fits_of_le (Nat.add_le_add_left (by decide) basePC) hPCFit)
          (fun i hi => by simp [compileStmt] at hi; subst hi; exact ⟨hF32 (nLocals + 2) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩)
          (stmtFitsW_straightStmt (fun i hi => (hCmpSF i hi).1) (fun i hi => (hCmpSF i hi).2)))
        (fun i hi => by simp [compileStmt] at hi; subst hi; exact ⟨hF32 (nLocals + 2) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩),
      stmtFitsW_straightStmt (fun i hi => (hBoxSF i hi).1) (fun i hi => (hBoxSF i hi).2)⟩
  refine funTriple_of_det hFits fun hCode st env budget hOk ⟨_, _, hEv, hCle, _⟩ hHp => ?_
  dsimp only [evalPureAtom] at hEv; cases hA : env a with
  | bytes ba => cases hB : env b with
    | bytes bb =>
        rw [hA, hB] at hEv; simp only [Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
        obtain ⟨hAlo, hAhi, _, hAlen, _, _⟩ := ReprFVal.bytes_iff.mp (hA ▸ hOk.hFrame a ha)
        obtain ⟨hBlo, hBhi, _, hBlen, _, _⟩ := ReprFVal.bytes_iff.mp (hB ▸ hOk.hFrame b hb)
        have hD := hOk.hDisj; have hLo := hOk.hLoHp; have hHpM := hOk.hHpMax
        have hHp2 : st.hp + 2 ≤ maxAddr := Nat.le_trans (Nat.add_le_add_left hCle.2.2.2 st.hp) hHp
        have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hD hLo hHpM hr
        let pre : List VMInstr := [.load nLocals a 1, .load (nLocals + 1) b 1]
        let inner := Stmt.iteEq nLocals (nLocals + 1) (straightStmt (bytesBulkCmpCode nLocals a b .memLt)) (.const (nLocals + 2) 0)
        have hCPre : CodeAt prog fnId basePC pre := by have := CodeAt_seq_left hCode; rwa [compileStmt_straightStmt basePC pre (fun i hi => (hPreSF i hi).1)] at this
        have hCBr : CodeAt prog fnId (basePC + 2) (compileStmt (basePC + 2) (.iteLt nLocals (nLocals + 1) (.const (nLocals + 2) 1) inner)) := by
          simpa [pre, inner, straightStmt, seqList, instrToStmt, stmtCodeLen] using CodeAt_seq_left (CodeAt_seq_right hCode)
        have hCIn := CodeAt_iteLt_else hCBr
        have hCBox : CodeAt prog fnId (basePC + 12) (emitBox2Code nLocals d 1 (nLocals + 2)) := by
          have := CodeAt_seq_right (CodeAt_seq_right hCode); rw [compileStmt_straightStmt _ _ (fun i hi => (hBoxSF i hi).1)] at this
          simpa [pre, inner, bytesBulkCmpCode, straightStmt, seqList, instrToStmt, stmtCodeLen] using this
        let st1a := detStep1 st (.load nLocals a 1); let st1 := detStep1 st1a (.load (nLocals + 1) b 1)
        obtain ⟨h1as0, h1aNe, h1aH, h1aP⟩ := step_reg_write (st := st) (st' := st1a) (r := nLocals) (v := ba.length) (hp := st.hp) hD (Nat.lt_add_of_pos_right (by decide)) rfl (by dsimp [st1a, detStep1, VMState.setReg, VMState.reg]; rw [hAlen])
        obtain ⟨h1s1, h1Ne, _, h1bP⟩ := step_reg_write (st := st1a) (st' := st1) (r := nLocals + 1) (v := bb.length) (hp := st.hp) hD (add_lt_add_const (by decide)) rfl
          (by dsimp [st1, detStep1, VMState.setReg]; rw [h1aNe _ (Nat.ne_of_lt hb)]; dsimp only [VMState.reg]; rw [h1aH _ (le_add_of_le hBlo)]; exact congrArg (Function.update st1a.mem (st1a.fp + (nLocals + 1))) hBlen)
        have h1s0 : st1.reg nLocals = ba.length := (h1Ne _ (ne_add_pos (by decide))).trans h1as0
        have h1Loc : ∀ i < nLocals, st1.reg i = st.reg i := fun i hi => (h1Ne i (ne_add_of_lt hi)).trans (h1aNe i (Nat.ne_of_lt hi))
        have h1Pres := h1aP.trans (Nat.le_refl _) h1bP
        have hSfPre : detRunSafe w maxAddr pre st := detRun_pair_safe ⟨hR _ (Nat.lt_add_of_pos_right (by decide)), hR _ (lt_add_of_lt ha), load1_bytes_le_max hAhi hHpM⟩
          ⟨hR _ (add_lt_add_const (by decide)), hR _ (lt_add_of_lt hb), by rw [h1aNe _ (Nat.ne_of_lt hb)]; exact load1_bytes_le_max hBhi hHpM⟩
        obtain ⟨hFn1, hPC1, r01⟩ := DetReach.of_detRun (W := W) pre st hOk.hFn (by rw [hOk.hPC]; exact hCPre) hSfPre hOk.hCS
        change st1.curFn = fnId at hFn1; change st1.pc = st.pc + pre.length at hPC1
        change DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st st1 pre.length (detRunBulk pre st) (detRunHeap pre st) at r01
        have h1CS : st1.callStack.length ≤ maxCallDepth := by rw [r01.hcs]; exact hOk.hCS
        have rBr := DetReach.step_brLt (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := st1)
          (by rw [hFn1, hPC1, hOk.hPC]; exact CodeAt_iteLt_branch hCBr) h1CS (hR _ (Nat.lt_add_of_pos_right (by decide))) (hR _ (add_lt_add_const (by decide)))
        have hMid : ∃ st2 : VMState, st2.curFn = fnId ∧ st2.pc = basePC + 12 ∧ st2.fp = st.fp ∧ st2.hp = st.hp ∧ st2.callStack.length ≤ maxCallDepth ∧
            st2.reg (nLocals + 2) = (if bytesLtBool ba bb then 1 else 0) ∧ (∀ i < nLocals, st2.reg i = st.reg i) ∧
            RegionPreserved st.fp lo st.hp st.mem st2.mem ∧ DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st1 st2 7 (min ba.length bb.length) 0 := by
          by_cases hLt : ba.length < bb.length
          · simp only [h1s0, h1s1, hLt, ↓reduceIte, inner, bytesBulkCmpCode, straightStmt, stmtCodeLen] at rBr
            let st1' := { st1 with pc := basePC + 11, steps := st1.steps + 1 }
            have rC := DetReach.step_one (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := st1') (ins := .const (nLocals + 2) 1)
              (by dsimp [st1']; rw [hFn1]; simpa [inner, bytesBulkCmpCode, straightStmt, seqList, instrToStmt, stmtCodeLen] using (CodeAt_iteLt_then hCBr).singleton)
              ⟨fits_of_lt_pow32 hw (by decide), hR _ (add_lt_add_const (by decide))⟩ h1CS
            exact ⟨detStep1 st1' (.const (nLocals + 2) 1), hFn1, rfl, rfl, rfl, h1CS,
              by simp [st1', detStep1, VMState.reg, VMState.setReg, bytesLtBool, hLt],
              fun i hi => by dsimp [st1', detStep1, VMState.reg, VMState.setReg]; rw [Function.update_of_ne (reg_ne_reg (ne_add_of_lt hi))]; exact h1Loc i hi,
              h1Pres.trans (Nat.le_refl _) (RegionPreserved.update_frame hD (add_lt_add_const (by decide))),
              (rBr.trans rC).mono (s2 := 7) (b2 := min ba.length bb.length) (h2 := 0) (by decide) (Nat.zero_le _) (Nat.le_refl 0)⟩
          · simp only [h1s0, h1s1, hLt, ↓reduceIte, hPC1, hOk.hPC] at rBr
            let st1' := { st1 with pc := basePC + 3, steps := st1.steps + 1 }
            have h1's0 : st1'.reg nLocals = ba.length := h1s0
            have h1's1 : st1'.reg (nLocals + 1) = bb.length := h1s1
            have rEq := DetReach.step_brEq (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := st1')
              (by dsimp [st1']; rw [hFn1]; exact CodeAt_iteEq_branch hCIn) h1CS (hR _ (Nat.lt_add_of_pos_right (by decide))) (hR _ (add_lt_add_const (by decide)))
            by_cases hEq : ba.length = bb.length
            · simp only [h1's0, h1's1, hEq, ↓reduceIte, stmtCodeLen] at rEq
              let st1'' := { st1' with pc := basePC + 6, steps := st1'.steps + 1 }
              obtain ⟨hSfC, hBkC, hHpC, hHp2, hLoc2, hPres12, hs2⟩ :=
                detRun_bytesBulkCmp (op := .memLt) (st := st1'') hw (Or.inr rfl) ha hb hD hLo hHpM hOk.hFitMax
                  (by change ReprFVal w st1.mem lo st1.hp (st1.reg a) (.bytes ba); rw [h1Loc a ha]; exact (hA ▸ hOk.hFrame a ha).agree h1Pres.2 (Nat.le_refl _))
                  (by change ReprFVal w st1.mem lo st1.hp (st1.reg b) (.bytes bb); rw [h1Loc b hb]; exact (hB ▸ hOk.hFrame b hb).agree h1Pres.2 (Nat.le_refl _))
                  hEq h1s0
              have hCThen : CodeAt prog fnId (basePC + 6) (bytesBulkCmpCode nLocals a b .memLt) := by
                have := CodeAt_iteEq_then hCIn; rw [compileStmt_straightStmt _ _ (fun i hi => (hCmpSF i hi).1)] at this; simpa [stmtCodeLen] using this
              obtain ⟨hFn2, hPC2, r2⟩ := DetReach.of_detRun (W := W) (maxAnsWords := maxAnsWords) (bytesBulkCmpCode nLocals a b .memLt) st1'' hFn1 hCThen hSfC h1CS
              let st2a := detRun (bytesBulkCmpCode nLocals a b .memLt) st1''
              have rJOut := DetReach.step_jmp (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := st2a)
                (by rw [hFn2, show st2a.pc = basePC + 10 from by rw [show st2a.pc = st1''.pc + (bytesBulkCmpCode nLocals a b .memLt).length from hPC2]; rfl]
                    simpa [inner, bytesBulkCmpCode, straightStmt, seqList, instrToStmt, stmtCodeLen, Nat.add_assoc] using CodeAt_iteLt_jmp hCBr)
                (by rw [show st2a.fp = st.fp from detRun_fp _ _]; exact hR 0 (Nat.zero_lt_succ _)) (by rw [r2.hcs]; exact h1CS)
              exact ⟨{ st2a with pc := basePC + 12, steps := st2a.steps + 1 }, hFn2, rfl, detRun_fp _ _, hHp2,
                by change st2a.callStack.length ≤ maxCallDepth; rw [r2.hcs]; exact h1CS, by simp [bytesLtBool, hEq]; exact hs2,
                fun i hi => (hLoc2 i hi).trans (h1Loc i hi), h1Pres.trans (Nat.le_refl _) hPres12,
                by simpa [inner, bytesBulkCmpCode, straightStmt, seqList, instrToStmt, stmtCodeLen, Nat.add_assoc] using (((rBr.trans rEq).trans r2).trans rJOut).mono (s2 := 7) (b2 := min ba.length bb.length) (h2 := 0) (by simp [bytesBulkCmpCode]) (by rw [hBkC, hEq]; simp) (by rw [hHpC])⟩
            · simp only [h1's0, h1's1, hEq, ↓reduceIte] at rEq
              let st1'' := { st1' with pc := basePC + 4, steps := st1'.steps + 1 }
              have rC := DetReach.step_one (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := st1'') (ins := .const (nLocals + 2) 0)
                (by dsimp [st1'', st1']; rw [hFn1]; exact (CodeAt_iteEq_else hCIn).singleton) ⟨fits_of_lt_pow32 hw (by decide), hR _ (add_lt_add_const (by decide))⟩ h1CS
              let st1c := detStep1 st1'' (.const (nLocals + 2) 0)
              have rJ1 := DetReach.step_jmp (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := st1c)
                (by dsimp [st1c, st1'', st1', detStep1, VMState.setReg]; rw [hFn1]; simpa [stmtCodeLen, Nat.add_assoc] using CodeAt_iteEq_jmp hCIn) (hR 0 (Nat.zero_lt_succ _)) h1CS
              let st1d := { st1c with pc := basePC + 10, steps := st1c.steps + 1 }
              have rJ2 := DetReach.step_jmp (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := st1d)
                (by dsimp [st1d, st1c, st1'', st1', detStep1, VMState.setReg]; rw [hFn1]; simpa [inner, bytesBulkCmpCode, straightStmt, seqList, instrToStmt, stmtCodeLen, Nat.add_assoc] using CodeAt_iteLt_jmp hCBr) (hR 0 (Nat.zero_lt_succ _)) h1CS
              have rJ1' : DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st1c st1d 1 0 0 := by
                simpa [st1d, bytesBulkCmpCode, straightStmt, seqList, instrToStmt, stmtCodeLen] using rJ1
              exact ⟨{ st1d with pc := basePC + 12, steps := st1d.steps + 1 }, hFn1, rfl, rfl, rfl, h1CS,
                by simp [st1d, st1c, st1'', st1', detStep1, VMState.reg, VMState.setReg, bytesLtBool, hLt, hEq],
                fun i hi => by dsimp [st1d, st1c, st1'', st1', detStep1, VMState.reg, VMState.setReg]; rw [Function.update_of_ne (reg_ne_reg (ne_add_of_lt hi))]; exact h1Loc i hi,
                h1Pres.trans (Nat.le_refl _) (RegionPreserved.update_frame hD (add_lt_add_const (by decide))),
                by simpa [inner, bytesBulkCmpCode, straightStmt, seqList, instrToStmt, stmtCodeLen] using ((((rBr.trans rEq).trans rC).trans rJ1').trans rJ2).mono (s2 := 7) (b2 := min ba.length bb.length) (h2 := 0) (by decide) (Nat.zero_le _) (Nat.le_refl 0)⟩
        obtain ⟨st2, hFn2, hPC2, hFP2, hHp2', hCS2, h2s2, h2Loc, hPres02, r12⟩ := hMid
        obtain ⟨hSfB, hBkB, hHpB, hHp3, hTag3, hVal3, hDst3, hOther3, hPres23⟩ :=
          detRun_emitBox2 (tag := 1) (valReg := nLocals + 2) (lo := lo) (st := st2) hd (add_lt_add_const (by decide)) (fits_of_lt_pow32 hw (by decide)) (by rw [hFP2]; exact hD) (by rw [hHp2']; exact hLo) (by rw [hHp2']; exact hHp2) hOk.hFitMax
        obtain ⟨hFn3, hPC3, r23⟩ := DetReach.of_detRun (W := W) (emitBox2Code nLocals d 1 (nLocals + 2)) st2 hFn2 (by rw [hPC2]; exact hCBox) hSfB hCS2
        have hPres03 := hPres02.trans (Nat.le_refl _) (by rw [← hFP2, ← hHp2']; exact hPres23)
        refine ⟨detRun (emitBox2Code nLocals d 1 (nLocals + 2)) st2, Function.update env d (.bool (bytesLtBool ba bb)), { steps := 1, bulk := min ba.length bb.length, heap := 2 },
          by simp [evalPureAtom, hA, hB], hCle, hFn3, by rw [hPC3, hPC2, stmtCodeLen_compileBytesLt]; rfl, by rw [hHp3, hHp2']; exact hHp2, hPres03, ?_,
          ((r01.trans r12).trans r23).mono (by simp only [pre, emitBox2Code, List.length_cons, List.length_nil]; exact Nat.le_trans (by decide) (le_mul_one_of_le hMult)) (by rw [hBkB]; simp [pre, detRunBulk, detBulk1]) (by rw [hHpB]; simp [pre, detRunHeap, detHeap1])⟩
        rw [(detRun_fp _ _).trans hFP2, hHp3, hHp2']
        exact hOk.hFrame.update_with_heap (Nat.le_add_right st.hp 2) hPres03.2
          (fun i hi hne => by have := (hOther3 i hi hne).trans (h2Loc i hi); rw [VMState.reg, (detRun_fp _ _).trans hFP2] at this; exact this)
          (by rw [← hHp2']; have := hDst3; rw [VMState.reg, (detRun_fp _ _).trans hFP2] at this; exact this)
          (.bool hLo (Nat.le_refl _) (by rw [← hHp2']; exact hTag3) (by rw [← hHp2', hVal3, h2s2]))
    | _ => rw [hA, hB] at hEv; cases hEv
  | _ => rw [hA] at hEv; cases hEv

@[expose] def compileBytesConcat (nLocals d a b : Nat) : Stmt :=
  straightStmt ([.load nLocals a 1, .load (nLocals + 1) b 1, .bin .add (nLocals + 2) nLocals (nLocals + 1)] ++
    emitAllocHdrCode nLocals 3 (nLocals + 2) (nLocals + 3) ++
    [.const (nLocals + 4) 2, .bin .add (nLocals + 5) (nLocals + 3) (nLocals + 4),
     .bin .add (nLocals + 6) a (nLocals + 4), .bulk .memcpy (nLocals + 5) (nLocals + 6) nLocals,
     .bin .add (nLocals + 5) (nLocals + 5) nLocals, .bin .add (nLocals + 6) b (nLocals + 4),
     .bulk .memcpy (nLocals + 5) (nLocals + 6) (nLocals + 1), .mov d (nLocals + 3)])

theorem stmtCodeLen_compileBytesConcat (nLocals d a b : Nat) :
    stmtCodeLen (compileBytesConcat nLocals d a b) = 17 := by
  simp [compileBytesConcat, emitAllocHdrCode, straightStmt, seqList, instrToStmt, stmtCodeLen]

theorem funTriple_bytesConcat {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult d a b : Nat}
    {prog : VMProg} (hw : 64 ≤ w) (hMult : 17 ≤ stepMult) (hLoc : nLocals + 8 < 2 ^ 32)
    (hd : d < nLocals) (ha : a < nLocals) (hb : b < nLocals) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (compileBytesConcat nLocals d a b) (fun env => pure (evalPureAtom (.bytesConcat d a b) env))
      (PureAtomPre w nLocals (.bytesConcat d a b)) := by
  have hF32 : ∀ r, r < nLocals + 8 → Fits w r := fun r hr => fits_of_lt_pow32 hw (Nat.lt_trans hr hLoc)
  have hAH := emitAllocHdrCode_str_fits (w := w) (nLocals := nLocals) (tag := 3) (lenReg := nLocals + 2) (ptrReg := nLocals + 3) hw (add_lt_add_const (by decide)) (add_lt_add_const (by decide)) hLoc (fits_of_lt_pow32 hw (by decide))
  have hSF : ∀ ins ∈ ([.load nLocals a 1, .load (nLocals + 1) b 1, .bin .add (nLocals + 2) nLocals (nLocals + 1)] ++
      emitAllocHdrCode nLocals 3 (nLocals + 2) (nLocals + 3) ++
      [.const (nLocals + 4) 2, .bin .add (nLocals + 5) (nLocals + 3) (nLocals + 4),
       .bin .add (nLocals + 6) a (nLocals + 4), .bulk .memcpy (nLocals + 5) (nLocals + 6) nLocals,
       .bin .add (nLocals + 5) (nLocals + 5) nLocals, .bin .add (nLocals + 6) b (nLocals + 4),
       .bulk .memcpy (nLocals + 5) (nLocals + 6) (nLocals + 1), .mov d (nLocals + 3)]), isStraightInstr ins ∧ instrFitsW w ins := by
    intro ins hm; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with (((rfl | rfl | rfl) | h) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨trivial, hF32 nLocals (Nat.lt_add_of_pos_right (by decide)), hF32 a (lt_add_of_lt ha), fits_of_lt_pow32 hw (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 1) (add_lt_add_const (by decide)), hF32 b (lt_add_of_lt hb), fits_of_lt_pow32 hw (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 2) (add_lt_add_const (by decide)), hF32 nLocals (Nat.lt_add_of_pos_right (by decide)), add_lt_pow32 hLoc (by decide)⟩
    · exact hAH ins h
    · exact ⟨trivial, hF32 (nLocals + 4) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 5) (add_lt_add_const (by decide)), hF32 (nLocals + 3) (add_lt_add_const (by decide)), add_lt_pow32 hLoc (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 6) (add_lt_add_const (by decide)), hF32 a (lt_add_of_lt ha), add_lt_pow32 hLoc (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 5) (add_lt_add_const (by decide)), hF32 (nLocals + 6) (add_lt_add_const (by decide)), lt_pow32_base hLoc⟩
    · exact ⟨trivial, hF32 (nLocals + 5) (add_lt_add_const (by decide)), hF32 (nLocals + 5) (add_lt_add_const (by decide)), lt_pow32_base hLoc⟩
    · exact ⟨trivial, hF32 (nLocals + 6) (add_lt_add_const (by decide)), hF32 b (lt_add_of_lt hb), add_lt_pow32 hLoc (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 5) (add_lt_add_const (by decide)), hF32 (nLocals + 6) (add_lt_add_const (by decide)), add_lt_pow32 hLoc (by decide)⟩
    · exact ⟨trivial, hF32 d (lt_add_of_lt hd), hF32 (nLocals + 3) (add_lt_add_const (by decide))⟩
  refine funTriple_straight (fun i hi => (hSF i hi).1) (fun i hi => (hSF i hi).2) fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ hHp => ?_
  dsimp only [evalPureAtom] at hEv; cases hA : env a with
  | bytes ba => cases hB : env b with
    | bytes bb =>
        rw [hA, hB] at hEv; simp only [Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
        obtain ⟨hAlo, hAhi, _, hAlen, _, hAdata⟩ := ReprFVal.bytes_iff.mp (hA ▸ hOk.hFrame a ha)
        obtain ⟨hBlo, hBhi, _, hBlen, _, hBdata⟩ := ReprFVal.bytes_iff.mp (hB ▸ hOk.hFrame b hb)
        have hD := hOk.hDisj; have hLo := hOk.hLoHp; have hHpM := hOk.hHpMax
        have hHpN : st.hp + (2 + ba.length + bb.length) ≤ maxAddr := Nat.le_trans (Nat.add_le_add_left hCle.2.2.2 st.hp) hHp
        have hHpN' : st.hp + (2 + (ba.length + bb.length)) ≤ maxAddr := by rw [← Nat.add_assoc 2]; exact hHpN
        have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hD hLo hHpM hr
        let pa := st.reg a; let pb := st.reg b
        change lo ≤ pa at hAlo; change pa + 2 + ba.length ≤ st.hp at hAhi
        change lo ≤ pb at hBlo; change pb + 2 + bb.length ≤ st.hp at hBhi
        have hHpFlat : st.hp + 2 + ba.length + bb.length ≤ maxAddr := by
          rw [Nat.add_assoc st.hp 2, Nat.add_assoc st.hp]; exact hHpN
        let s1 := detStep1 st (.load nLocals a 1); let s2 := detStep1 s1 (.load (nLocals + 1) b 1)
        let s3 := detStep1 s2 (.bin .add (nLocals + 2) nLocals (nLocals + 1))
        obtain ⟨h1s0, h1Ne, h1H, h1P⟩ := step_reg_write (st := st) (st' := s1) (r := nLocals) (v := ba.length) (hp := st.hp) hD (Nat.lt_add_of_pos_right (by decide)) rfl (by dsimp [s1, detStep1, VMState.setReg, VMState.reg]; rw [hAlen])
        obtain ⟨h2s1, h2Ne, h2H, h2P⟩ := step_reg_write (st := s1) (st' := s2) (r := nLocals + 1) (v := bb.length) (hp := st.hp) hD (add_lt_add_const (by decide)) rfl
          (by dsimp [s2, detStep1, VMState.setReg]; rw [h1Ne _ (Nat.ne_of_lt hb), h1H _ (le_add_of_le hBlo)]; exact congrArg (Function.update s1.mem (s1.fp + (nLocals + 1))) hBlen)
        obtain ⟨h3s2, h3Ne, h3H, h3P⟩ := step_reg_write (st := s2) (st' := s3) (r := nLocals + 2) (v := ba.length + bb.length) (hp := st.hp) hD (add_lt_add_const (by decide)) rfl
          (by dsimp [s3, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h2Ne _ (ne_add_pos (by decide)), h1s0, h2s1])
        obtain ⟨s4, hs4, hSf4, hBk4, hHp4B, h4Fp, h4Hp, _, h4s3, h4Reg, h4Tag, h4Len, h4P⟩ :=
          detRun_emitAllocHdr_wrap (tag := 3) (lenReg := nLocals + 2) (ptrReg := nLocals + 3) (lo := lo) (st0 := st) (st := s3)
            (add_lt_add_const (by decide)) (add_lt_add_const (by decide)) (add_ne_add_of_ne (by decide)) (fits_of_lt_pow32 hw (by decide)) hD hLo rfl rfl h3s2 hHpN' hOk.hFitMax
        have h4D : s4.fp + nLocals + 8 ≤ lo := h4Fp ▸ hD
        have hR4 : ∀ r < nLocals + 8, s4.fp + r ≤ maxAddr := fun r hr => h4Fp ▸ hR r hr
        let s5 := detStep1 s4 (.const (nLocals + 4) 2); let s6 := detStep1 s5 (.bin .add (nLocals + 5) (nLocals + 3) (nLocals + 4))
        let s7 := detStep1 s6 (.bin .add (nLocals + 6) a (nLocals + 4))
        have h4s0 : s4.reg nLocals = ba.length := (h4Reg _ (Nat.lt_add_of_pos_right (by decide)) (ne_add_pos (by decide))).trans ((h3Ne _ (ne_add_pos (by decide))).trans ((h2Ne _ (ne_add_pos (by decide))).trans h1s0))
        have h4s1 : s4.reg (nLocals + 1) = bb.length := (h4Reg _ (add_lt_add_const (by decide)) (add_ne_add_of_ne (by decide))).trans ((h3Ne _ (add_ne_add_of_ne (by decide))).trans h2s1)
        have h4Loc : ∀ i < nLocals, s4.reg i = st.reg i := fun i hi => (h4Reg i (lt_add_of_lt hi) (ne_add_of_lt hi)).trans ((h3Ne i (ne_add_of_lt hi)).trans ((h2Ne i (ne_add_of_lt hi)).trans (h1Ne i (Nat.ne_of_lt hi))))
        obtain ⟨h5s4, h5Ne, h5H, h5P⟩ := step_reg_write (st := s4) (st' := s5) (r := nLocals + 4) (v := 2) (hp := st.hp) h4D (add_lt_add_const (by decide)) rfl rfl
        obtain ⟨h6s5, h6Ne, h6H, h6P⟩ := step_reg_write (st := s5) (st' := s6) (r := nLocals + 5) (v := st.hp + 2) (hp := st.hp) h4D (add_lt_add_const (by decide)) rfl
          (by dsimp [s6, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h5Ne _ (add_ne_add_of_ne (by decide)), h4s3, h5s4])
        obtain ⟨h7s6, h7Ne, h7H, h7P⟩ := step_reg_write (st := s6) (st' := s7) (r := nLocals + 6) (v := pa + 2) (hp := st.hp) h4D (add_lt_add_const (by decide)) rfl
          (by dsimp [s7, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h6Ne _ (ne_add_of_lt ha), h5Ne _ (ne_add_of_lt ha), h4Loc a ha, h6Ne _ (add_ne_add_of_ne (by decide)), h5s4])
        have h7s5 : s7.reg (nLocals + 5) = st.hp + 2 := (h7Ne _ (add_ne_add_of_ne (by decide))).trans h6s5
        have h7s0 : s7.reg nLocals = ba.length := (h7Ne _ (ne_add_pos (by decide))).trans ((h6Ne _ (ne_add_pos (by decide))).trans ((h5Ne _ (ne_add_pos (by decide))).trans h4s0))
        obtain ⟨s8, hs8⟩ : ∃ x, x = detStep1 s7 (.bulk .memcpy (nLocals + 5) (nLocals + 6) nLocals) := ⟨_, rfl⟩
        have h8Fp : s8.fp = s4.fp := by rw [hs8]; rfl
        have h8Fp0 : s8.fp = st.fp := h8Fp.trans h4Fp
        have h8Hp : s8.hp = st.hp + (2 + (ba.length + bb.length)) := by rw [hs8]; exact h4Hp
        have h8D : s8.fp + nLocals + 8 ≤ lo := h8Fp ▸ h4D
        have hR8 : ∀ r < nLocals + 8, s8.fp + r ≤ maxAddr := fun r hr => h8Fp ▸ hR4 r hr
        let s9 := detStep1 s8 (.bin .add (nLocals + 5) (nLocals + 5) nLocals); let s10 := detStep1 s9 (.bin .add (nLocals + 6) b (nLocals + 4))
        let s11 := detStep1 s10 (.bulk .memcpy (nLocals + 5) (nLocals + 6) (nLocals + 1)); let s12 := detStep1 s11 (.mov d (nLocals + 3))
        obtain ⟨h8In, h8Out, h8Reg, h8P⟩ := step_memcpy (st := s7) (st' := s8) (dst := st.hp + 2) (src := pa + 2) (len := ba.length) (hp0 := st.hp)
          h4D hLo (Nat.le_add_right _ 2) h8Fp (by rw [hs8]; dsimp [detStep1, vmBulkState]; rw [h7s5, h7s6, h7s0])
        obtain ⟨h9s5, h9Ne, h9H, h9P⟩ := step_reg_write (st := s8) (st' := s9) (r := nLocals + 5) (v := st.hp + 2 + ba.length) (hp := st.hp) h8D (add_lt_add_const (by decide)) rfl
          (by dsimp [s9, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h8Reg _ (add_lt_add_const (by decide)), h7s5, h8Reg _ (Nat.lt_add_of_pos_right (by decide)), h7s0])
        obtain ⟨h10s6, h10Ne, h10H, h10P⟩ := step_reg_write (st := s9) (st' := s10) (r := nLocals + 6) (v := pb + 2) (hp := st.hp) h8D (add_lt_add_const (by decide)) rfl
          (by dsimp [s10, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h9Ne _ (ne_add_of_lt hb), h8Reg _ (lt_add_of_lt hb), h7Ne _ (ne_add_of_lt hb), h6Ne _ (ne_add_of_lt hb), h5Ne _ (ne_add_of_lt hb), h4Loc b hb, h9Ne _ (add_ne_add_of_ne (by decide)), h8Reg _ (add_lt_add_const (by decide)), h7Ne _ (add_ne_add_of_ne (by decide)), h6Ne _ (add_ne_add_of_ne (by decide)), h5s4])
        have h10s5 : s10.reg (nLocals + 5) = st.hp + 2 + ba.length := (h10Ne _ (add_ne_add_of_ne (by decide))).trans h9s5
        have h10s1 : s10.reg (nLocals + 1) = bb.length := (h10Ne _ (add_ne_add_of_ne (by decide))).trans ((h9Ne _ (add_ne_add_of_ne (by decide))).trans ((h8Reg _ (add_lt_add_const (by decide))).trans ((h7Ne _ (add_ne_add_of_ne (by decide))).trans ((h6Ne _ (add_ne_add_of_ne (by decide))).trans ((h5Ne _ (add_ne_add_of_ne (by decide))).trans h4s1)))))
        obtain ⟨h11In, h11Out, h11Reg, h11P⟩ := step_memcpy (st := s10) (st' := s11) (dst := st.hp + 2 + ba.length) (src := pb + 2) (len := bb.length) (hp0 := st.hp)
          h8D hLo (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _)) rfl (by dsimp [s11, detStep1, vmBulkState]; rw [h10s5, h10s6, h10s1])
        have hPres03 := (h1P.trans (Nat.le_refl _) h2P).trans (Nat.le_refl _) h3P
        have hPres08 : RegionPreserved st.fp lo st.hp st.mem s8.mem :=
          ((((hPres03.trans (Nat.le_refl _) h4P).trans (Nat.le_refl _) (by rw [← h4Fp]; exact h5P)).trans (Nat.le_refl _) (by rw [← h4Fp]; exact h6P)).trans (Nat.le_refl _) (by rw [← h4Fp]; exact h7P)).trans (Nat.le_refl _) (by rw [← h4Fp]; exact h8P)
        have hPres011 : RegionPreserved st.fp lo st.hp st.mem s11.mem :=
          ((hPres08.trans (Nat.le_refl _) (by rw [← h8Fp0]; exact h9P)).trans (Nat.le_refl _) (by rw [← h8Fp0]; exact h10P)).trans (Nat.le_refl _) (by rw [← h8Fp0]; exact h11P)
        have h11s3 : s11.reg (nLocals + 3) = st.hp :=
          (h11Reg _ (add_lt_add_const (by decide))).trans ((h10Ne _ (add_ne_add_of_ne (by decide))).trans ((h9Ne _ (add_ne_add_of_ne (by decide))).trans ((h8Reg _ (add_lt_add_const (by decide))).trans ((h7Ne _ (add_ne_add_of_ne (by decide))).trans ((h6Ne _ (add_ne_add_of_ne (by decide))).trans ((h5Ne _ (add_ne_add_of_ne (by decide))).trans h4s3))))))
        have h11Loc : ∀ i < nLocals, s11.reg i = st.reg i := fun i hi =>
          (h11Reg i (lt_add_of_lt hi)).trans ((h10Ne i (ne_add_of_lt hi)).trans ((h9Ne i (ne_add_of_lt hi)).trans ((h8Reg i (lt_add_of_lt hi)).trans ((h7Ne i (ne_add_of_lt hi)).trans ((h6Ne i (ne_add_of_lt hi)).trans ((h5Ne i (ne_add_of_lt hi)).trans (h4Loc i hi)))))))
        have hRepr11 : ReprFVal w s11.mem lo (st.hp + (2 + (ba.length + bb.length))) st.hp (.bytes (ba ++ bb)) := by
          refine .bytes hLo (by rw [List.length_append]; exact Nat.le_of_eq (Nat.add_assoc ..))
            (by rw [h11Out _ (Or.inl (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (Nat.le_add_right _ _))), h10H _ hLo, h9H _ hLo, h8Out _ (Or.inl (Nat.lt_add_of_pos_right (by decide))), h7H _ hLo, h6H _ hLo, h5H _ hLo, h4Tag])
            (by rw [h11Out _ (Or.inl (Nat.lt_of_lt_of_le (add_lt_add_const (by decide)) (Nat.le_add_right _ _))), h10H _ (le_add_of_le hLo), h9H _ (le_add_of_le hLo), h8Out _ (Or.inl (add_lt_add_const (by decide))), h7H _ (le_add_of_le hLo), h6H _ (le_add_of_le hLo), h5H _ (le_add_of_le hLo), h4Len, List.length_append])
            (by rw [List.length_append]; exact fits_of_le (Nat.le_trans (Nat.le_add_left _ 2) (Nat.le_trans (Nat.le_add_left _ st.hp) hHpN')) hOk.hFitMax) (fun i hi => ?_)
          simp only [List.length_append] at hi
          by_cases hlt : i < ba.length
          · rw [List.getElem_append_left hlt, h11Out _ (Or.inl (Nat.add_lt_add_left hlt _)), h10H _ (le_of_le_add_add hLo), h9H _ (le_of_le_add_add hLo), h8In i hlt,
              h7H _ (le_of_le_add_add hAlo), h6H _ (le_of_le_add_add hAlo), h5H _ (le_of_le_add_add hAlo),
              h4P.2 _ (le_of_le_add_add hAlo) (lt_of_add_add_le hAhi hlt),
              hPres03.2 _ (le_of_le_add_add hAlo) (lt_of_add_add_le hAhi hlt)]; exact hAdata i hlt
          · have hge : ba.length ≤ i := Nat.le_of_not_lt hlt
            have hSub : i - ba.length < bb.length := Nat.sub_lt_left_of_lt_add hge hi
            rw [List.getElem_append_right hge, show st.hp + 2 + i = st.hp + 2 + ba.length + (i - ba.length) by rw [Nat.add_assoc (st.hp + 2), Nat.add_sub_cancel' hge],
              h11In _ hSub, h10H _ (le_of_le_add_add hBlo), h9H _ (le_of_le_add_add hBlo),
              hPres08.2 _ (le_of_le_add_add hBlo) (lt_of_add_add_le hBhi hSub)]; exact hBdata _ hSub
        obtain ⟨hSf12, h12Hp, hPres012, hFrame12⟩ := step_finish_mov (st := s11) hd (add_lt_add_const (by decide)) hD hLo (Nat.le_add_right _ _) hHpN' hOk.hFrame h8Fp0 h8Hp h11s3 h11Loc hPres011 hRepr11
        have hRunEq : detRun ([.load nLocals a 1, .load (nLocals + 1) b 1, .bin .add (nLocals + 2) nLocals (nLocals + 1)] ++
            emitAllocHdrCode nLocals 3 (nLocals + 2) (nLocals + 3) ++
            [.const (nLocals + 4) 2, .bin .add (nLocals + 5) (nLocals + 3) (nLocals + 4),
             .bin .add (nLocals + 6) a (nLocals + 4), .bulk .memcpy (nLocals + 5) (nLocals + 6) nLocals,
             .bin .add (nLocals + 5) (nLocals + 5) nLocals, .bin .add (nLocals + 6) b (nLocals + 4),
             .bulk .memcpy (nLocals + 5) (nLocals + 6) (nLocals + 1), .mov d (nLocals + 3)]) st = s12 := by
          simp only [detRun_append]; rw [show detRun [.load nLocals a 1, .load (nLocals + 1) b 1, .bin .add (nLocals + 2) nLocals (nLocals + 1)] st = s3 from rfl, ← hs4]
          change detRun [.bin .add (nLocals + 5) (nLocals + 5) nLocals, .bin .add (nLocals + 6) b (nLocals + 4), .bulk .memcpy (nLocals + 5) (nLocals + 6) (nLocals + 1), .mov d (nLocals + 3)] (detStep1 s7 (.bulk .memcpy (nLocals + 5) (nLocals + 6) nLocals)) = s12
          rw [← hs8]; rfl
        refine ⟨Function.update env d (.bytes (ba ++ bb)), { steps := 1, bulk := ba.length + bb.length, heap := 2 + ba.length + bb.length },
          by simp [evalPureAtom, hA, hB], hCle, by simp only [emitAllocHdrCode, List.length_append, List.length_cons, List.length_nil]; exact le_mul_one_of_le hMult, ?_, ?_, ?_,
          by rw [hRunEq, h12Hp]; exact hHpN', by rw [hRunEq]; exact hPres012, by rw [hRunEq, h12Hp]; exact hFrame12⟩
        · simp only [detRunSafe_append, detRun_append]; rw [show detRun [.load nLocals a 1, .load (nLocals + 1) b 1, .bin .add (nLocals + 2) nLocals (nLocals + 1)] st = s3 from rfl, ← hs4]
          refine ⟨⟨⟨⟨hR _ (Nat.lt_add_of_pos_right (by decide)), hR _ (lt_add_of_lt ha), Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) (Nat.le_add_right _ _)) (Nat.le_trans hAhi hHpM)⟩,
              ⟨hR _ (add_lt_add_const (by decide)), hR _ (lt_add_of_lt hb), by rw [h1Ne _ (Nat.ne_of_lt hb)]; exact Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) (Nat.le_add_right _ _)) (Nat.le_trans hBhi hHpM)⟩,
              ⟨hR _ (add_lt_add_const (by decide)), hR _ (Nat.lt_add_of_pos_right (by decide)), hR _ (add_lt_add_const (by decide)), fits_of_le (by rw [RAMBinOp.eval, h2Ne _ (ne_add_pos (by decide)), h1s0, h2s1]; exact Nat.le_trans (Nat.le_add_left _ 2) (Nat.le_trans (Nat.le_add_left _ st.hp) hHpN')) hOk.hFitMax⟩, trivial⟩, hSf4⟩,
            ⟨fits_of_lt_pow32 hw (by decide), hR4 _ (add_lt_add_const (by decide))⟩,
            ⟨hR4 _ (add_lt_add_const (by decide)), hR4 _ (add_lt_add_const (by decide)), hR4 _ (add_lt_add_const (by decide)), fits_of_le (by rw [RAMBinOp.eval, h5Ne _ (add_ne_add_of_ne (by decide)), h4s3, h5s4]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right 2 _) _) hHpN') hOk.hFitMax⟩,
            ⟨hR4 _ (add_lt_add_const (by decide)), hR4 _ (lt_add_of_lt ha), hR4 _ (add_lt_add_const (by decide)), fits_of_le (by rw [RAMBinOp.eval, h6Ne _ (ne_add_of_lt ha), h5Ne _ (ne_add_of_lt ha), h4Loc a ha, h6Ne _ (add_ne_add_of_ne (by decide)), h5s4]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hAhi hHpM)) hOk.hFitMax⟩,
            ⟨Or.inl rfl, hR4 _ (add_lt_add_const (by decide)), hR4 _ (add_lt_add_const (by decide)), hR4 _ (Nat.lt_add_of_pos_right (by decide)), by rw [h7s5, h7s0]; exact Nat.le_trans (Nat.le_add_right _ bb.length) hHpFlat, by rw [h7s6, h7s0]; exact Nat.le_trans hAhi hHpM⟩, ?_⟩
          change detRunSafe w maxAddr [.bin .add (nLocals + 5) (nLocals + 5) nLocals, .bin .add (nLocals + 6) b (nLocals + 4), .bulk .memcpy (nLocals + 5) (nLocals + 6) (nLocals + 1), .mov d (nLocals + 3)] (detStep1 s7 (.bulk .memcpy (nLocals + 5) (nLocals + 6) nLocals))
          rw [← hs8]
          exact ⟨⟨hR8 _ (add_lt_add_const (by decide)), hR8 _ (add_lt_add_const (by decide)), hR8 _ (Nat.lt_add_of_pos_right (by decide)), fits_of_le (by rw [RAMBinOp.eval, h8Reg _ (add_lt_add_const (by decide)), h7s5, h8Reg _ (Nat.lt_add_of_pos_right (by decide)), h7s0]; exact Nat.le_trans (Nat.le_add_right _ bb.length) hHpFlat) hOk.hFitMax⟩,
            ⟨hR8 _ (add_lt_add_const (by decide)), hR8 _ (lt_add_of_lt hb), hR8 _ (add_lt_add_const (by decide)), fits_of_le (by rw [RAMBinOp.eval, h9Ne _ (ne_add_of_lt hb), h8Reg _ (lt_add_of_lt hb), h7Ne _ (ne_add_of_lt hb), h6Ne _ (ne_add_of_lt hb), h5Ne _ (ne_add_of_lt hb), h4Loc b hb, h9Ne _ (add_ne_add_of_ne (by decide)), h8Reg _ (add_lt_add_const (by decide)), h7Ne _ (add_ne_add_of_ne (by decide)), h6Ne _ (add_ne_add_of_ne (by decide)), h5s4]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hBhi hHpM)) hOk.hFitMax⟩,
            ⟨Or.inl rfl, hR8 _ (add_lt_add_const (by decide)), hR8 _ (add_lt_add_const (by decide)), hR8 _ (add_lt_add_const (by decide)), by rw [h10s5, h10s1]; exact hHpFlat, by rw [h10s6, h10s1]; exact Nat.le_trans hBhi hHpM⟩,
            hSf12, trivial⟩
        · simp only [detRunBulk_append, detRun_append]; rw [show detRun [.load nLocals a 1, .load (nLocals + 1) b 1, .bin .add (nLocals + 2) nLocals (nLocals + 1)] st = s3 from rfl, ← hs4, hBk4]; dsimp [detRunBulk, detBulk1]
          change 0 + (0 + (0 + 0)) + 0 + (0 + (0 + (0 + (s7.reg nLocals + (0 + (0 + ((detStep1 (detStep1 (detStep1 s7 (.bulk .memcpy (nLocals + 5) (nLocals + 6) nLocals)) (.bin .add (nLocals + 5) (nLocals + 5) nLocals)) (.bin .add (nLocals + 6) b (nLocals + 4))).reg (nLocals + 1) + (0 + 0)))))))) ≤ ba.length + bb.length
          rw [← hs8, h7s0, show (detStep1 (detStep1 s8 (.bin .add (nLocals + 5) (nLocals + 5) nLocals)) (.bin .add (nLocals + 6) b (nLocals + 4))).reg (nLocals + 1) = bb.length from h10s1]; simp only [Nat.add_zero, Nat.zero_add]; exact Nat.le_refl _
        · simp only [detRunHeap_append, detRun_append]; rw [show detRun [.load nLocals a 1, .load (nLocals + 1) b 1, .bin .add (nLocals + 2) nLocals (nLocals + 1)] st = s3 from rfl, ← hs4, hHp4B]; dsimp only [detRunHeap, detHeap1]; simp only [Nat.add_zero, Nat.zero_add, Nat.add_assoc]; exact Nat.le_refl _
    | _ => rw [hA, hB] at hEv; cases hEv
  | _ => rw [hA] at hEv; cases hEv

@[expose] def compileBytesSlice (nLocals d src off len : Nat) : Stmt :=
  straightStmt ([.load nLocals off 1, .load (nLocals + 1) len 1] ++
    emitAllocHdrCode nLocals 3 (nLocals + 1) (nLocals + 2) ++
    [.const (nLocals + 3) 2, .bin .add (nLocals + 4) (nLocals + 2) (nLocals + 3),
     .bin .add (nLocals + 5) src (nLocals + 3), .bin .add (nLocals + 5) (nLocals + 5) nLocals,
     .bulk .memcpy (nLocals + 4) (nLocals + 5) (nLocals + 1), .mov d (nLocals + 2)])

theorem stmtCodeLen_compileBytesSlice (nLocals d src off len : Nat) :
    stmtCodeLen (compileBytesSlice nLocals d src off len) = 14 := by
  simp [compileBytesSlice, emitAllocHdrCode, straightStmt, seqList, instrToStmt, stmtCodeLen]

theorem funTriple_bytesSlice {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult d src off len : Nat}
    {prog : VMProg} (hw : 64 ≤ w) (hMult : 14 ≤ stepMult) (hLoc : nLocals + 8 < 2 ^ 32)
    (hd : d < nLocals) (hs : src < nLocals) (ho : off < nLocals) (hl : len < nLocals) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (compileBytesSlice nLocals d src off len) (fun env => pure (evalPureAtom (.bytesSlice d src off len) env))
      (PureAtomPre w nLocals (.bytesSlice d src off len)) := by
  have hF32 : ∀ r, r < nLocals + 8 → Fits w r := fun r hr => fits_of_lt_pow32 hw (Nat.lt_trans hr hLoc)
  have hAH := emitAllocHdrCode_str_fits (w := w) (nLocals := nLocals) (tag := 3) (lenReg := nLocals + 1) (ptrReg := nLocals + 2) hw (add_lt_add_const (by decide)) (add_lt_add_const (by decide)) hLoc (fits_of_lt_pow32 hw (by decide))
  have hSF : ∀ ins ∈ ([.load nLocals off 1, .load (nLocals + 1) len 1] ++
      emitAllocHdrCode nLocals 3 (nLocals + 1) (nLocals + 2) ++
      [.const (nLocals + 3) 2, .bin .add (nLocals + 4) (nLocals + 2) (nLocals + 3),
       .bin .add (nLocals + 5) src (nLocals + 3), .bin .add (nLocals + 5) (nLocals + 5) nLocals,
       .bulk .memcpy (nLocals + 4) (nLocals + 5) (nLocals + 1), .mov d (nLocals + 2)]), isStraightInstr ins ∧ instrFitsW w ins := by
    intro ins hm; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with (((rfl | rfl) | h) | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨trivial, hF32 nLocals (Nat.lt_add_of_pos_right (by decide)), hF32 off (lt_add_of_lt ho), fits_of_lt_pow32 hw (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 1) (add_lt_add_const (by decide)), hF32 len (lt_add_of_lt hl), fits_of_lt_pow32 hw (by decide)⟩
    · exact hAH ins h
    · exact ⟨trivial, hF32 (nLocals + 3) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 4) (add_lt_add_const (by decide)), hF32 (nLocals + 2) (add_lt_add_const (by decide)), add_lt_pow32 hLoc (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 5) (add_lt_add_const (by decide)), hF32 src (lt_add_of_lt hs), add_lt_pow32 hLoc (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 5) (add_lt_add_const (by decide)), hF32 (nLocals + 5) (add_lt_add_const (by decide)), lt_pow32_base hLoc⟩
    · exact ⟨trivial, hF32 (nLocals + 4) (add_lt_add_const (by decide)), hF32 (nLocals + 5) (add_lt_add_const (by decide)), add_lt_pow32 hLoc (by decide)⟩
    · exact ⟨trivial, hF32 d (lt_add_of_lt hd), hF32 (nLocals + 2) (add_lt_add_const (by decide))⟩
  refine funTriple_straight (fun i hi => (hSF i hi).1) (fun i hi => (hSF i hi).2) fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ hHp => ?_
  dsimp only [evalPureAtom] at hEv; cases hS : env src with
  | bytes bs => cases hO : env off with
    | nat o => cases hL : env len with
      | nat l =>
          rw [hS, hO, hL] at hEv; dsimp only at hEv; split_ifs at hEv with hol
          · simp only [Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
            obtain ⟨hSlo, hShi, _, _, _, hSdata⟩ := ReprFVal.bytes_iff.mp (hS ▸ hOk.hFrame src hs)
            obtain ⟨_, hOhi, _, hOval, _⟩ := ReprFVal.nat_iff.mp (hO ▸ hOk.hFrame off ho)
            obtain ⟨hLlo, hLhi, _, hLval, hFitL⟩ := ReprFVal.nat_iff.mp (hL ▸ hOk.hFrame len hl)
            have hD := hOk.hDisj; have hLo := hOk.hLoHp; have hHpM := hOk.hHpMax
            have hHpN : st.hp + (2 + l) ≤ maxAddr := Nat.le_trans (Nat.add_le_add_left hCle.2.2.2 st.hp) hHp
            have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hD hLo hHpM hr
            let pSrc := st.reg src
            change lo ≤ pSrc at hSlo; change pSrc + 2 + bs.length ≤ st.hp at hShi
            let s1 := detStep1 st (.load nLocals off 1); let s2 := detStep1 s1 (.load (nLocals + 1) len 1)
            obtain ⟨h1s0, h1Ne, h1H, h1P⟩ := step_reg_write (st := st) (st' := s1) (r := nLocals) (v := o) (hp := st.hp) hD (Nat.lt_add_of_pos_right (by decide)) rfl (by dsimp [s1, detStep1, VMState.setReg, VMState.reg]; rw [hOval])
            obtain ⟨h2s1, h2Ne, _, h2P⟩ := step_reg_write (st := s1) (st' := s2) (r := nLocals + 1) (v := l) (hp := st.hp) hD (add_lt_add_const (by decide)) rfl
              (by dsimp [s2, detStep1, VMState.setReg]; rw [h1Ne _ (Nat.ne_of_lt hl)]; dsimp only [VMState.reg]; rw [h1H _ (le_add_of_le hLlo)]; exact congrArg (Function.update s1.mem (s1.fp + (nLocals + 1))) hLval)
            obtain ⟨s3, hs3, hSf3, hBk3, hHp3B, h3Fp, h3Hp, _, h3s2, h3Reg, h3Tag, h3Len, h3P⟩ :=
              detRun_emitAllocHdr_wrap (tag := 3) (lenReg := nLocals + 1) (ptrReg := nLocals + 2) (lo := lo) (st0 := st) (st := s2)
                (add_lt_add_const (by decide)) (add_lt_add_const (by decide)) (add_ne_add_of_ne (by decide)) (fits_of_lt_pow32 hw (by decide)) hD hLo rfl rfl h2s1 hHpN hOk.hFitMax
            have h3D : s3.fp + nLocals + 8 ≤ lo := h3Fp ▸ hD
            have hR3 : ∀ r < nLocals + 8, s3.fp + r ≤ maxAddr := fun r hr => h3Fp ▸ hR r hr
            let s4 := detStep1 s3 (.const (nLocals + 3) 2); let s5 := detStep1 s4 (.bin .add (nLocals + 4) (nLocals + 2) (nLocals + 3))
            let s6 := detStep1 s5 (.bin .add (nLocals + 5) src (nLocals + 3)); let s7 := detStep1 s6 (.bin .add (nLocals + 5) (nLocals + 5) nLocals)
            let s8 := detStep1 s7 (.bulk .memcpy (nLocals + 4) (nLocals + 5) (nLocals + 1)); let s9 := detStep1 s8 (.mov d (nLocals + 2))
            have h3s0 : s3.reg nLocals = o := (h3Reg _ (Nat.lt_add_of_pos_right (by decide)) (ne_add_pos (by decide))).trans ((h2Ne _ (ne_add_pos (by decide))).trans h1s0)
            have h3s1 : s3.reg (nLocals + 1) = l := (h3Reg _ (add_lt_add_const (by decide)) (add_ne_add_of_ne (by decide))).trans h2s1
            have h3Loc : ∀ i < nLocals, s3.reg i = st.reg i := fun i hi => (h3Reg i (lt_add_of_lt hi) (ne_add_of_lt hi)).trans ((h2Ne i (ne_add_of_lt hi)).trans (h1Ne i (Nat.ne_of_lt hi)))
            obtain ⟨h4s3, h4Ne, h4H, h4P⟩ := step_reg_write (st := s3) (st' := s4) (r := nLocals + 3) (v := 2) (hp := st.hp) h3D (add_lt_add_const (by decide)) rfl rfl
            obtain ⟨h5s4, h5Ne, h5H, h5P⟩ := step_reg_write (st := s4) (st' := s5) (r := nLocals + 4) (v := st.hp + 2) (hp := st.hp) h3D (add_lt_add_const (by decide)) rfl
              (by dsimp [s5, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h4Ne _ (add_ne_add_of_ne (by decide)), h3s2, h4s3])
            obtain ⟨h6s5, h6Ne, h6H, h6P⟩ := step_reg_write (st := s5) (st' := s6) (r := nLocals + 5) (v := pSrc + 2) (hp := st.hp) h3D (add_lt_add_const (by decide)) rfl
              (by dsimp [s6, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h5Ne _ (ne_add_of_lt hs), h4Ne _ (ne_add_of_lt hs), h3Loc src hs, h5Ne _ (add_ne_add_of_ne (by decide)), h4s3])
            obtain ⟨h7s5, h7Ne, h7H, h7P⟩ := step_reg_write (st := s6) (st' := s7) (r := nLocals + 5) (v := pSrc + 2 + o) (hp := st.hp) h3D (add_lt_add_const (by decide)) rfl
              (by dsimp [s7, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h6s5, h6Ne _ (ne_add_pos (by decide)), h5Ne _ (ne_add_pos (by decide)), h4Ne _ (ne_add_pos (by decide)), h3s0])
            have h7s4 : s7.reg (nLocals + 4) = st.hp + 2 := (h7Ne _ (add_ne_add_of_ne (by decide))).trans ((h6Ne _ (add_ne_add_of_ne (by decide))).trans h5s4)
            have h7s1 : s7.reg (nLocals + 1) = l := (h7Ne _ (add_ne_add_of_ne (by decide))).trans ((h6Ne _ (add_ne_add_of_ne (by decide))).trans ((h5Ne _ (add_ne_add_of_ne (by decide))).trans ((h4Ne _ (add_ne_add_of_ne (by decide))).trans h3s1)))
            obtain ⟨h8In, h8Out, h8Reg, h8P⟩ := step_memcpy (st := s7) (st' := s8) (dst := st.hp + 2) (src := pSrc + 2 + o) (len := l) (hp0 := st.hp)
              h3D hLo (Nat.le_add_right _ 2) rfl (by dsimp [s8, detStep1, vmBulkState]; rw [h7s4, h7s5, h7s1])
            have hPres02 := h1P.trans (Nat.le_refl _) h2P
            have hPres08 : RegionPreserved st.fp lo st.hp st.mem s8.mem :=
              (((((hPres02.trans (Nat.le_refl _) h3P).trans (Nat.le_refl _) (by rw [← h3Fp]; exact h4P)).trans (Nat.le_refl _) (by rw [← h3Fp]; exact h5P)).trans (Nat.le_refl _) (by rw [← h3Fp]; exact h6P)).trans (Nat.le_refl _) (by rw [← h3Fp]; exact h7P)).trans (Nat.le_refl _) (by rw [← h3Fp]; exact h8P)
            have hSlLen : ((bs.drop o).take l).length = l := by simp [List.length_take, List.length_drop]; omega
            have hRepr8 : ReprFVal w s8.mem lo (st.hp + (2 + l)) st.hp (.bytes ((bs.drop o).take l)) :=
              .bytes hLo (by rw [hSlLen]; exact Nat.le_of_eq (Nat.add_assoc ..)) (by rw [h8Out _ (Or.inl (Nat.lt_add_of_pos_right (by decide))), h7H _ hLo, h6H _ hLo, h5H _ hLo, h4H _ hLo, h3Tag])
                (by rw [h8Out _ (Or.inl (add_lt_add_const (by decide))), h7H _ (le_add_of_le hLo), h6H _ (le_add_of_le hLo), h5H _ (le_add_of_le hLo), h4H _ (le_add_of_le hLo), h3Len, hSlLen])
                (by rw [hSlLen]; exact hFitL) (fun i hi => by
                  rw [hSlLen] at hi
                  have hOI : o + i < bs.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi o) hol
                  have hLoA : lo ≤ pSrc + 2 + o + i := Nat.le_trans (le_of_le_add_add hSlo) (Nat.le_add_right _ _)
                  have hLtA : pSrc + 2 + o + i < st.hp := by rw [Nat.add_assoc (pSrc + 2)]; exact lt_of_add_add_le hShi hOI
                  rw [h8In i hi, list_getElem_drop_take bs hol hi, h7H _ hLoA, h6H _ hLoA, h5H _ hLoA, h4H _ hLoA,
                    h3P.2 _ hLoA hLtA, hPres02.2 _ hLoA hLtA, Nat.add_assoc (pSrc + 2) o i]
                  exact hSdata (o + i) hOI)
            obtain ⟨hSf9, h9Hp, hPres09, hFrame9⟩ := step_finish_mov (st := s8) hd (add_lt_add_const (by decide)) hD hLo (Nat.le_add_right _ _) hHpN hOk.hFrame h3Fp h3Hp
              ((h8Reg _ (add_lt_add_const (by decide))).trans ((h7Ne _ (add_ne_add_of_ne (by decide))).trans ((h6Ne _ (add_ne_add_of_ne (by decide))).trans ((h5Ne _ (add_ne_add_of_ne (by decide))).trans ((h4Ne _ (add_ne_add_of_ne (by decide))).trans h3s2)))))
              (fun i hi => (h8Reg i (lt_add_of_lt hi)).trans ((h7Ne i (ne_add_of_lt hi)).trans ((h6Ne i (ne_add_of_lt hi)).trans ((h5Ne i (ne_add_of_lt hi)).trans ((h4Ne i (ne_add_of_lt hi)).trans (h3Loc i hi))))))
              hPres08 hRepr8
            have hRunEq : detRun ([.load nLocals off 1, .load (nLocals + 1) len 1] ++ emitAllocHdrCode nLocals 3 (nLocals + 1) (nLocals + 2) ++
                [.const (nLocals + 3) 2, .bin .add (nLocals + 4) (nLocals + 2) (nLocals + 3),
                 .bin .add (nLocals + 5) src (nLocals + 3), .bin .add (nLocals + 5) (nLocals + 5) nLocals,
                 .bulk .memcpy (nLocals + 4) (nLocals + 5) (nLocals + 1), .mov d (nLocals + 2)]) st = s9 := by
              simp only [detRun_append]; rw [show detRun [.load nLocals off 1, .load (nLocals + 1) len 1] st = s2 from rfl, ← hs3]; rfl
            refine ⟨Function.update env d (.bytes ((bs.drop o).take l)), { steps := 1, bulk := l, heap := 2 + l },
              by simp [evalPureAtom, hS, hO, hL, hol], hCle, by simp only [emitAllocHdrCode, List.length_append, List.length_cons, List.length_nil]; exact le_mul_one_of_le hMult, ?_, ?_, ?_,
              by rw [hRunEq, h9Hp]; exact hHpN, by rw [hRunEq]; exact hPres09, by rw [hRunEq, h9Hp]; exact hFrame9⟩
            · simp only [detRunSafe_append, detRun_append]; rw [show detRun [.load nLocals off 1, .load (nLocals + 1) len 1] st = s2 from rfl, ← hs3]
              refine ⟨⟨detRun_pair_safe ⟨hR _ (Nat.lt_add_of_pos_right (by decide)), hR _ (lt_add_of_lt ho), load1_le_max hOhi hHpM⟩
                  ⟨hR _ (add_lt_add_const (by decide)), hR _ (lt_add_of_lt hl), by rw [h1Ne _ (Nat.ne_of_lt hl)]; exact load1_le_max hLhi hHpM⟩, hSf3⟩,
                ⟨fits_of_lt_pow32 hw (by decide), hR3 _ (add_lt_add_const (by decide))⟩,
                ⟨hR3 _ (add_lt_add_const (by decide)), hR3 _ (add_lt_add_const (by decide)), hR3 _ (add_lt_add_const (by decide)), fits_of_le (by rw [RAMBinOp.eval, h4Ne _ (add_ne_add_of_ne (by decide)), h3s2, h4s3]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right 2 l) st.hp) hHpN) hOk.hFitMax⟩,
                ⟨hR3 _ (add_lt_add_const (by decide)), hR3 _ (lt_add_of_lt hs), hR3 _ (add_lt_add_const (by decide)), fits_of_le (by rw [RAMBinOp.eval, h5Ne _ (ne_add_of_lt hs), h4Ne _ (ne_add_of_lt hs), h3Loc src hs, h5Ne _ (add_ne_add_of_ne (by decide)), h4s3]; exact Nat.le_trans (Nat.le_add_right _ bs.length) (Nat.le_trans hShi hHpM)) hOk.hFitMax⟩,
                ⟨hR3 _ (add_lt_add_const (by decide)), hR3 _ (add_lt_add_const (by decide)), hR3 _ (Nat.lt_add_of_pos_right (by decide)), fits_of_le (by rw [RAMBinOp.eval, h6s5, h6Ne _ (ne_add_pos (by decide)), h5Ne _ (ne_add_pos (by decide)), h4Ne _ (ne_add_pos (by decide)), h3s0]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right o l) hol) _) (Nat.le_trans hShi hHpM)) hOk.hFitMax⟩,
                ⟨Or.inl rfl, hR3 _ (add_lt_add_const (by decide)), hR3 _ (add_lt_add_const (by decide)), hR3 _ (add_lt_add_const (by decide)), by rw [h7s4, h7s1]; exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc ..)) hHpN, by rw [h7s5, h7s1, Nat.add_assoc (pSrc + 2)]; exact Nat.le_trans (Nat.add_le_add_left hol _) (Nat.le_trans hShi hHpM)⟩,
                hSf9, trivial⟩
            · simp only [detRunBulk_append, detRun_append]; rw [show detRun [.load nLocals off 1, .load (nLocals + 1) len 1] st = s2 from rfl, ← hs3, hBk3]; dsimp only [detRunBulk, detBulk1]
              change 0 + (0 + 0) + 0 + (0 + (0 + (0 + (0 + (s7.reg (nLocals + 1) + (0 + 0)))))) ≤ l; rw [h7s1]; simp only [Nat.add_zero, Nat.zero_add]; exact Nat.le_refl _
            · simp only [detRunHeap_append, detRun_append]; rw [show detRun [.load nLocals off 1, .load (nLocals + 1) len 1] st = s2 from rfl, ← hs3, hHp3B]; dsimp only [detRunHeap, detHeap1]; simp only [Nat.add_zero, Nat.zero_add]; exact Nat.le_refl _
      | _ => rw [hS, hO, hL] at hEv; cases hEv
    | _ => rw [hS, hO] at hEv; cases hEv
  | _ => rw [hS] at hEv; cases hEv

@[expose] def compileBytesXor (nLocals d a b : Nat) : Stmt :=
  let pre := straightStmt ([.load nLocals a 1] ++ emitAllocHdrCode nLocals 3 nLocals (nLocals + 1) ++
    [.const (nLocals + 2) 0, .mov (nLocals + 3) a, .mov (nLocals + 4) b, .mov (nLocals + 5) (nLocals + 1)])
  let body := straightStmt [.load (nLocals + 6) (nLocals + 3) 2, .load (nLocals + 7) (nLocals + 4) 2,
    .bin .xor (nLocals + 6) (nLocals + 6) (nLocals + 7), .store (nLocals + 5) 2 (nLocals + 6),
    .const (nLocals + 7) 1, .bin .add (nLocals + 2) (nLocals + 2) (nLocals + 7),
    .bin .add (nLocals + 3) (nLocals + 3) (nLocals + 7), .bin .add (nLocals + 4) (nLocals + 4) (nLocals + 7),
    .bin .add (nLocals + 5) (nLocals + 5) (nLocals + 7)]
  .seq pre (.seq (.whileLt (nLocals + 2) nLocals body) (.mov d (nLocals + 1)))

theorem stmtCodeLen_compileBytesXor (nLocals d a b : Nat) :
    stmtCodeLen (compileBytesXor nLocals d a b) = 24 := by
  simp [compileBytesXor, emitAllocHdrCode, straightStmt, seqList, instrToStmt, stmtCodeLen]

private theorem detRun_bytesXor_body {w nLocals lo maxAddr pa pb hp0 n k : Nat}
    {va vb : UInt8} {s0 : VMState}
    (hw : 64 ≤ w) (hD : s0.fp + nLocals + 8 ≤ lo) (hLo : lo ≤ hp0)
    (hHpM : hp0 ≤ maxAddr) (hHpN : hp0 + (2 + n) ≤ maxAddr) (hFitMax : Fits w maxAddr)
    (hAhi : pa + 2 + n ≤ hp0) (hBhi : pb + 2 + n ≤ hp0) (hBlo : lo ≤ pb) (hkLt : k < n)
    (hs2 : s0.reg (nLocals + 2) = k) (hs3 : s0.reg (nLocals + 3) = pa + k)
    (hs4 : s0.reg (nLocals + 4) = pb + k) (hs5 : s0.reg (nLocals + 5) = hp0 + k)
    (hBA : s0.mem (pa + 2 + k) = va.toNat) (hBB : s0.mem (pb + 2 + k) = vb.toNat) :
    let bodyCode : List VMInstr := [.load (nLocals + 6) (nLocals + 3) 2, .load (nLocals + 7) (nLocals + 4) 2,
      .bin .xor (nLocals + 6) (nLocals + 6) (nLocals + 7), .store (nLocals + 5) 2 (nLocals + 6),
      .const (nLocals + 7) 1, .bin .add (nLocals + 2) (nLocals + 2) (nLocals + 7),
      .bin .add (nLocals + 3) (nLocals + 3) (nLocals + 7), .bin .add (nLocals + 4) (nLocals + 4) (nLocals + 7),
      .bin .add (nLocals + 5) (nLocals + 5) (nLocals + 7)]
    let s9 := detRun bodyCode s0
    detRunSafe w maxAddr bodyCode s0 ∧ s9.fp = s0.fp ∧ s9.hp = s0.hp ∧
    (∀ r < nLocals + 2, s9.reg r = s0.reg r) ∧
    s9.reg (nLocals + 2) = k + 1 ∧ s9.reg (nLocals + 3) = pa + (k + 1) ∧
    s9.reg (nLocals + 4) = pb + (k + 1) ∧ s9.reg (nLocals + 5) = hp0 + (k + 1) ∧
    s9.mem (hp0 + 2 + k) = (va ^^^ vb).toNat ∧
    (∀ x, lo ≤ x → x ≠ hp0 + 2 + k → s9.mem x = s0.mem x) ∧
    RegionPreserved s0.fp lo hp0 s0.mem s9.mem ∧
    detRunBulk bodyCode s0 = 0 ∧ detRunHeap bodyCode s0 = 0 := by
  let b1 : List VMInstr := [.load (nLocals + 6) (nLocals + 3) 2, .load (nLocals + 7) (nLocals + 4) 2,
    .bin .xor (nLocals + 6) (nLocals + 6) (nLocals + 7), .store (nLocals + 5) 2 (nLocals + 6)]
  let b2 : List VMInstr := [.const (nLocals + 7) 1, .bin .add (nLocals + 2) (nLocals + 2) (nLocals + 7),
    .bin .add (nLocals + 3) (nLocals + 3) (nLocals + 7)]
  let b3 : List VMInstr := [.bin .add (nLocals + 4) (nLocals + 4) (nLocals + 7),
    .bin .add (nLocals + 5) (nLocals + 5) (nLocals + 7)]
  have hRs : ∀ r < nLocals + 8, s0.fp + r ≤ maxAddr := fun r hr => reg_le_max hD hLo hHpM hr
  have hXVal : RAMBinOp.eval .xor va.toNat vb.toNat = (va ^^^ vb).toNat := (uint8_xor_toNat _ _).symm
  let s1 := detStep1 s0 (.load (nLocals + 6) (nLocals + 3) 2)
  let s2 := detStep1 s1 (.load (nLocals + 7) (nLocals + 4) 2)
  let s3 := detStep1 s2 (.bin .xor (nLocals + 6) (nLocals + 6) (nLocals + 7))
  obtain ⟨s4, hs4Eq⟩ : ∃ x, x = detRun b1 s0 := ⟨_, rfl⟩
  have h4Fp : s4.fp = s0.fp := by rw [hs4Eq]; rfl
  have h4Hp : s4.hp = s0.hp := by rw [hs4Eq]; rfl
  have h4D : s4.fp + nLocals + 8 ≤ lo := h4Fp ▸ hD
  have hRs4 : ∀ r < nLocals + 8, s4.fp + r ≤ maxAddr := fun r hr => h4Fp ▸ hRs r hr
  obtain ⟨h1s6, h1Ne, h1H, h1P⟩ := step_reg_write (st := s0) (st' := s1) (r := nLocals + 6) (v := va.toNat) (hp := hp0) hD (add_lt_add_const (by decide)) rfl
    (by dsimp only [s1, detStep1, VMState.setReg]; rw [hs3, show pa + k + 2 = pa + 2 + k by rw [Nat.add_right_comm], hBA])
  obtain ⟨h2s7, h2Ne, h2H, h2P⟩ := step_reg_write (st := s1) (st' := s2) (r := nLocals + 7) (v := vb.toNat) (hp := hp0) hD (add_lt_add_const (by decide)) rfl
    (by dsimp only [s2, detStep1, VMState.setReg]; rw [h1Ne _ (add_ne_add_of_ne (by decide)), hs4, show pb + k + 2 = pb + 2 + k by rw [Nat.add_right_comm], h1H _ (le_of_le_add_add hBlo), hBB])
  obtain ⟨h3s6, h3Ne, h3H, h3P⟩ := step_reg_write (st := s2) (st' := s3) (r := nLocals + 6) (v := (va ^^^ vb).toNat) (hp := hp0) hD (add_lt_add_const (by decide)) rfl
    (by dsimp only [s3, detStep1, VMState.setReg]; rw [h2Ne _ (add_ne_add_of_ne (by decide)), h1s6, h2s7, hXVal])
  have hs4' : s4 = detStep1 s3 (.store (nLocals + 5) 2 (nLocals + 6)) := hs4Eq
  obtain ⟨h4Wr, h4Ne, h4Reg, h4P⟩ := step_mem_write (st := s3) (st' := s4) (addr := hp0 + 2 + k) (v := (va ^^^ vb).toNat) (hp0 := hp0) hD hLo (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ k)) h4Fp
    (by rw [hs4']; dsimp only [detStep1, VMState.writeMem]; rw [h3Ne _ (add_ne_add_of_ne (by decide)), h2Ne _ (add_ne_add_of_ne (by decide)), h1Ne _ (add_ne_add_of_ne (by decide)), hs5, h3s6, show hp0 + k + 2 = hp0 + 2 + k by rw [Nat.add_right_comm]])
  have h4R : ∀ r < nLocals + 6, s4.reg r = s0.reg r := fun r hr =>
    (h4Reg r (Nat.lt_trans hr (add_lt_add_const (by decide)))).trans ((h3Ne r (Nat.ne_of_lt hr)).trans ((h2Ne r (Nat.ne_of_lt (Nat.lt_trans hr (add_lt_add_const (by decide))))).trans (h1Ne r (Nat.ne_of_lt hr))))
  have hSf1 : detRunSafe w maxAddr b1 s0 :=
    ⟨⟨hRs _ (add_lt_add_const (by decide)), hRs _ (add_lt_add_const (by decide)), by rw [hs3, Nat.add_right_comm]; exact Nat.le_of_lt (Nat.lt_of_lt_of_le (lt_of_add_add_le hAhi hkLt) hHpM)⟩,
     ⟨hRs _ (add_lt_add_const (by decide)), hRs _ (add_lt_add_const (by decide)), by rw [h1Ne _ (add_ne_add_of_ne (by decide)), hs4, Nat.add_right_comm]; exact Nat.le_of_lt (Nat.lt_of_lt_of_le (lt_of_add_add_le hBhi hkLt) hHpM)⟩,
     ⟨hRs _ (add_lt_add_const (by decide)), hRs _ (add_lt_add_const (by decide)), hRs _ (add_lt_add_const (by decide)), by rw [h2Ne _ (add_ne_add_of_ne (by decide)), h1s6, h2s7, hXVal]; exact fits_of_lt_pow32 hw (Nat.lt_trans (UInt8.toNat_lt _) (by decide))⟩,
     ⟨hRs _ (add_lt_add_const (by decide)), hRs _ (add_lt_add_const (by decide)), by rw [h3Ne _ (add_ne_add_of_ne (by decide)), h2Ne _ (add_ne_add_of_ne (by decide)), h1Ne _ (add_ne_add_of_ne (by decide)), hs5, Nat.add_right_comm]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hkLt) _) (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc ..)) hHpN)⟩, trivial⟩
  let s5 := detStep1 s4 (.const (nLocals + 7) 1)
  let s6 := detStep1 s5 (.bin .add (nLocals + 2) (nLocals + 2) (nLocals + 7))
  obtain ⟨s7, hs7Eq⟩ : ∃ x, x = detRun b2 s4 := ⟨_, rfl⟩
  have h7Fp4 : s7.fp = s4.fp := by rw [hs7Eq]; rfl
  have h7Fp : s7.fp = s0.fp := h7Fp4.trans h4Fp
  have h7Hp : s7.hp = s0.hp := by rw [hs7Eq]; exact h4Hp
  have h7D : s7.fp + nLocals + 8 ≤ lo := h7Fp4 ▸ h4D
  have hRs7 : ∀ r < nLocals + 8, s7.fp + r ≤ maxAddr := fun r hr => h7Fp4 ▸ hRs4 r hr
  obtain ⟨h5s7, h5Ne, h5H, h5P⟩ := step_reg_write (st := s4) (st' := s5) (r := nLocals + 7) (v := 1) (hp := hp0) h4D (add_lt_add_const (by decide)) rfl rfl
  obtain ⟨h6s2, h6Ne, h6H, h6P⟩ := step_reg_write (st := s5) (st' := s6) (r := nLocals + 2) (v := k + 1) (hp := hp0) h4D (add_lt_add_const (by decide)) rfl
    (by dsimp only [s6, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h5Ne _ (add_ne_add_of_ne (by decide)), h4R _ (add_lt_add_const (by decide)), hs2, h5s7])
  have hs7' : s7 = detStep1 s6 (.bin .add (nLocals + 3) (nLocals + 3) (nLocals + 7)) := hs7Eq
  obtain ⟨h7s3, h7Ne, h7H, h7P⟩ := step_reg_write (st := s6) (st' := s7) (r := nLocals + 3) (v := pa + (k + 1)) (hp := hp0) h4D (add_lt_add_const (by decide)) h7Fp4
    (by rw [hs7']; dsimp only [detStep1, VMState.setReg, RAMBinOp.eval]; rw [h6Ne _ (add_ne_add_of_ne (by decide)), h5Ne _ (add_ne_add_of_ne (by decide)), h4R _ (add_lt_add_const (by decide)), hs3, h6Ne _ (add_ne_add_of_ne (by decide)), h5s7, Nat.add_assoc])
  have hSf2 : detRunSafe w maxAddr b2 s4 :=
    ⟨⟨fits_of_lt_pow32 hw (by decide), hRs4 _ (add_lt_add_const (by decide))⟩,
     ⟨hRs4 _ (add_lt_add_const (by decide)), hRs4 _ (add_lt_add_const (by decide)), hRs4 _ (add_lt_add_const (by decide)),
      fits_of_le (by rw [RAMBinOp.eval, h5Ne _ (add_ne_add_of_ne (by decide)), h4R _ (add_lt_add_const (by decide)), hs2, h5s7]; exact Nat.le_trans hkLt (Nat.le_trans (Nat.le_add_left n 2) (Nat.le_trans (Nat.le_add_left _ hp0) hHpN))) hFitMax⟩,
     ⟨hRs4 _ (add_lt_add_const (by decide)), hRs4 _ (add_lt_add_const (by decide)), hRs4 _ (add_lt_add_const (by decide)),
      fits_of_le (by rw [RAMBinOp.eval, h6Ne _ (add_ne_add_of_ne (by decide)), h5Ne _ (add_ne_add_of_ne (by decide)), h4R _ (add_lt_add_const (by decide)), hs3, h6Ne _ (add_ne_add_of_ne (by decide)), h5s7, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hkLt pa) (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right pa 2) n) (Nat.le_trans hAhi hHpM))) hFitMax⟩, trivial⟩
  have h7s7 : s7.reg (nLocals + 7) = 1 := (h7Ne _ (add_ne_add_of_ne (by decide))).trans ((h6Ne _ (add_ne_add_of_ne (by decide))).trans h5s7)
  have h7s4 : s7.reg (nLocals + 4) = pb + k := (h7Ne _ (add_ne_add_of_ne (by decide))).trans ((h6Ne _ (add_ne_add_of_ne (by decide))).trans ((h5Ne _ (add_ne_add_of_ne (by decide))).trans ((h4R _ (add_lt_add_const (by decide))).trans hs4)))
  have h7s5 : s7.reg (nLocals + 5) = hp0 + k := (h7Ne _ (add_ne_add_of_ne (by decide))).trans ((h6Ne _ (add_ne_add_of_ne (by decide))).trans ((h5Ne _ (add_ne_add_of_ne (by decide))).trans ((h4R _ (add_lt_add_const (by decide))).trans hs5)))
  let s8 := detStep1 s7 (.bin .add (nLocals + 4) (nLocals + 4) (nLocals + 7))
  let s9 := detStep1 s8 (.bin .add (nLocals + 5) (nLocals + 5) (nLocals + 7))
  obtain ⟨h8s4, h8Ne, h8H, h8P⟩ := step_reg_write (st := s7) (st' := s8) (r := nLocals + 4) (v := pb + (k + 1)) (hp := hp0) h7D (add_lt_add_const (by decide)) rfl
    (by dsimp only [s8, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h7s4, h7s7, Nat.add_assoc])
  obtain ⟨h9s5, h9Ne, h9H, h9P⟩ := step_reg_write (st := s8) (st' := s9) (r := nLocals + 5) (v := hp0 + (k + 1)) (hp := hp0) h7D (add_lt_add_const (by decide)) rfl
    (by dsimp only [s9, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h8Ne _ (add_ne_add_of_ne (by decide)), h7s5, h8Ne _ (add_ne_add_of_ne (by decide)), h7s7, Nat.add_assoc])
  have hSf3 : detRunSafe w maxAddr b3 s7 :=
    ⟨⟨hRs7 _ (add_lt_add_const (by decide)), hRs7 _ (add_lt_add_const (by decide)), hRs7 _ (add_lt_add_const (by decide)),
      fits_of_le (by rw [RAMBinOp.eval, h7s4, h7s7, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hkLt pb) (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right pb 2) n) (Nat.le_trans hBhi hHpM))) hFitMax⟩,
     ⟨hRs7 _ (add_lt_add_const (by decide)), hRs7 _ (add_lt_add_const (by decide)), hRs7 _ (add_lt_add_const (by decide)),
      fits_of_le (by rw [RAMBinOp.eval, h8Ne _ (add_ne_add_of_ne (by decide)), h7s5, h8Ne _ (add_ne_add_of_ne (by decide)), h7s7, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hkLt (Nat.le_add_left n 2)) hp0) hHpN) hFitMax⟩, trivial⟩
  have hBodyEq : [.load (nLocals + 6) (nLocals + 3) 2, .load (nLocals + 7) (nLocals + 4) 2,
      .bin .xor (nLocals + 6) (nLocals + 6) (nLocals + 7), .store (nLocals + 5) 2 (nLocals + 6),
      .const (nLocals + 7) 1, .bin .add (nLocals + 2) (nLocals + 2) (nLocals + 7),
      .bin .add (nLocals + 3) (nLocals + 3) (nLocals + 7), .bin .add (nLocals + 4) (nLocals + 4) (nLocals + 7),
      .bin .add (nLocals + 5) (nLocals + 5) (nLocals + 7)] = (b1 ++ b2) ++ b3 := rfl
  have hRunAll : detRun ((b1 ++ b2) ++ b3) s0 = s9 := by
    rw [detRun_append, detRun_append, ← hs4Eq, ← hs7Eq]; rfl
  have hSfAll : detRunSafe w maxAddr ((b1 ++ b2) ++ b3) s0 := by
    rw [detRunSafe_append, detRunSafe_append, detRun_append, ← hs4Eq, ← hs7Eq]; exact ⟨⟨hSf1, hSf2⟩, hSf3⟩
  have h9Lo : ∀ x, lo ≤ x → s9.mem x = s4.mem x := fun x hx =>
    (h9H x hx).trans ((h8H x hx).trans ((h7H x hx).trans ((h6H x hx).trans (h5H x hx))))
  dsimp only; rw [hBodyEq, hRunAll]
  refine ⟨hSfAll, h7Fp, h7Hp,
    fun r hr => (h9Ne r (Nat.ne_of_lt (Nat.lt_trans hr (add_lt_add_const (by decide))))).trans ((h8Ne r (Nat.ne_of_lt (Nat.lt_trans hr (add_lt_add_const (by decide))))).trans ((h7Ne r (Nat.ne_of_lt (Nat.lt_trans hr (add_lt_add_const (by decide))))).trans ((h6Ne r (Nat.ne_of_lt hr)).trans ((h5Ne r (Nat.ne_of_lt (Nat.lt_trans hr (add_lt_add_const (by decide))))).trans (h4R r (Nat.lt_trans hr (add_lt_add_const (by decide)))))))),
    (h9Ne _ (add_ne_add_of_ne (by decide))).trans ((h8Ne _ (add_ne_add_of_ne (by decide))).trans ((h7Ne _ (add_ne_add_of_ne (by decide))).trans h6s2)),
    (h9Ne _ (add_ne_add_of_ne (by decide))).trans ((h8Ne _ (add_ne_add_of_ne (by decide))).trans h7s3),
    (h9Ne _ (add_ne_add_of_ne (by decide))).trans h8s4, h9s5,
    (h9Lo _ (le_of_le_add_add hLo)).trans h4Wr,
    fun x hx hne => (h9Lo x hx).trans ((h4Ne x hne).trans ((h3H x hx).trans ((h2H x hx).trans (h1H x hx)))),
    (((((((h1P.trans (Nat.le_refl _) h2P).trans (Nat.le_refl _) h3P).trans (Nat.le_refl _) h4P).trans (Nat.le_refl _) (by rw [← h4Fp]; exact h5P)).trans (Nat.le_refl _) (by rw [← h4Fp]; exact h6P)).trans (Nat.le_refl _) (by rw [← h4Fp]; exact h7P)).trans (Nat.le_refl _) (by rw [← h7Fp]; exact h8P)).trans (Nat.le_refl _) (by rw [← h7Fp]; exact h9P),
    by rw [detRunBulk_append, detRunBulk_append, detRun_append, ← hs4Eq, ← hs7Eq]; rfl,
    by rw [detRunHeap_append, detRunHeap_append, detRun_append, ← hs4Eq, ← hs7Eq]; rfl⟩

private theorem bytesXor_steps_le {n mult : Nat} (h : 14 ≤ mult) :
    11 + ((9 + 2) * n + 2) + 1 ≤ mult * (n + 1) := by
  have := Nat.mul_le_mul_right (n + 1) h; omega

theorem funTriple_bytesXor {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult d a b : Nat}
    {prog : VMProg} (hw : 64 ≤ w) (hMult : 14 ≤ stepMult) (hLoc : nLocals + 8 < 2 ^ 32)
    (hd : d < nLocals) (ha : a < nLocals) (hb : b < nLocals) (hPCFit : Fits w (basePC + 24)) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (compileBytesXor nLocals d a b) (fun env => pure (evalPureAtom (.bytesXor d a b) env))
      (PureAtomPre w nLocals (.bytesXor d a b)) := by
  have hF32 : ∀ r, r < nLocals + 8 → Fits w r := fun r hr => fits_of_lt_pow32 hw (Nat.lt_trans hr hLoc)
  have hAH := emitAllocHdrCode_str_fits (w := w) (nLocals := nLocals) (tag := 3) (lenReg := nLocals) (ptrReg := nLocals + 1) hw (Nat.lt_add_of_pos_right (by decide)) (add_lt_add_const (by decide)) hLoc (fits_of_lt_pow32 hw (by decide))
  let preCode := [.load nLocals a 1] ++ emitAllocHdrCode nLocals 3 nLocals (nLocals + 1) ++
    [.const (nLocals + 2) 0, .mov (nLocals + 3) a, .mov (nLocals + 4) b, .mov (nLocals + 5) (nLocals + 1)]
  let bodyCode : List VMInstr := [.load (nLocals + 6) (nLocals + 3) 2, .load (nLocals + 7) (nLocals + 4) 2,
    .bin .xor (nLocals + 6) (nLocals + 6) (nLocals + 7), .store (nLocals + 5) 2 (nLocals + 6),
    .const (nLocals + 7) 1, .bin .add (nLocals + 2) (nLocals + 2) (nLocals + 7),
    .bin .add (nLocals + 3) (nLocals + 3) (nLocals + 7), .bin .add (nLocals + 4) (nLocals + 4) (nLocals + 7),
    .bin .add (nLocals + 5) (nLocals + 5) (nLocals + 7)]
  have hPreSF : ∀ ins ∈ preCode, isStraightInstr ins ∧ instrFitsW w ins := by
    intro ins hm; simp only [preCode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ((rfl | h) | rfl | rfl | rfl | rfl)
    · exact ⟨trivial, hF32 nLocals (Nat.lt_add_of_pos_right (by decide)), hF32 a (lt_add_of_lt ha), fits_of_lt_pow32 hw (by decide)⟩
    · exact hAH ins h
    · exact ⟨trivial, hF32 (nLocals + 2) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 3) (add_lt_add_const (by decide)), hF32 a (lt_add_of_lt ha)⟩
    · exact ⟨trivial, hF32 (nLocals + 4) (add_lt_add_const (by decide)), hF32 b (lt_add_of_lt hb)⟩
    · exact ⟨trivial, hF32 (nLocals + 5) (add_lt_add_const (by decide)), hF32 (nLocals + 1) (add_lt_add_const (by decide))⟩
  have hBodySF : ∀ ins ∈ bodyCode, isStraightInstr ins ∧ instrFitsW w ins := by
    intro ins hm; simp only [bodyCode, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨trivial, hF32 (nLocals + 6) (add_lt_add_const (by decide)), hF32 (nLocals + 3) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 7) (add_lt_add_const (by decide)), hF32 (nLocals + 4) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 6) (add_lt_add_const (by decide)), hF32 (nLocals + 6) (add_lt_add_const (by decide)), Nat.lt_trans (add_lt_add_const (by decide)) hLoc⟩
    · exact ⟨trivial, hF32 (nLocals + 5) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide), hF32 (nLocals + 6) (add_lt_add_const (by decide))⟩
    · exact ⟨trivial, hF32 (nLocals + 7) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 2) (add_lt_add_const (by decide)), hF32 (nLocals + 2) (add_lt_add_const (by decide)), Nat.lt_trans (add_lt_add_const (by decide)) hLoc⟩
    · exact ⟨trivial, hF32 (nLocals + 3) (add_lt_add_const (by decide)), hF32 (nLocals + 3) (add_lt_add_const (by decide)), Nat.lt_trans (add_lt_add_const (by decide)) hLoc⟩
    · exact ⟨trivial, hF32 (nLocals + 4) (add_lt_add_const (by decide)), hF32 (nLocals + 4) (add_lt_add_const (by decide)), Nat.lt_trans (add_lt_add_const (by decide)) hLoc⟩
    · exact ⟨trivial, hF32 (nLocals + 5) (add_lt_add_const (by decide)), hF32 (nLocals + 5) (add_lt_add_const (by decide)), Nat.lt_trans (add_lt_add_const (by decide)) hLoc⟩
  have hFits : StmtFitsW w basePC (compileBytesXor nLocals d a b) := by
    rw [compileBytesXor, stmtFitsW_seq_iff, stmtFitsW_seq_iff]
    exact ⟨stmtFitsW_straightStmt (fun i hi => (hPreSF i hi).1) (fun i hi => (hPreSF i hi).2),
      stmtFitsW_whileLt (hF32 (nLocals + 2) (add_lt_add_const (by decide))) (hF32 nLocals (Nat.lt_add_of_pos_right (by decide)))
        (by simp [emitAllocHdrCode, straightStmt, seqList, instrToStmt, stmtCodeLen]; exact fits_of_le (by omega) hPCFit)
        (stmtFitsW_straightStmt (fun i hi => (hBodySF i hi).1) (fun i hi => (hBodySF i hi).2)),
      fun i hi => by simp [compileStmt] at hi; subst hi; exact ⟨hF32 d (lt_add_of_lt hd), hF32 (nLocals + 1) (add_lt_add_const (by decide))⟩⟩
  refine funTriple_of_det hFits fun hCode st env budget hOk ⟨_, _, hEv, hCle, _⟩ hHp => ?_
  dsimp only [evalPureAtom] at hEv; cases hA : env a with
  | bytes ba => cases hB : env b with
    | bytes bb =>
        rw [hA, hB] at hEv; dsimp only at hEv; split_ifs at hEv with hLenEq
        · simp only [Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
          obtain ⟨hAlo, hAhi, _, hAlen, hFitL, hAdata⟩ := ReprFVal.bytes_iff.mp (hA ▸ hOk.hFrame a ha)
          obtain ⟨hBlo, hBhi, _, _, _, hBdata⟩ := ReprFVal.bytes_iff.mp (hB ▸ hOk.hFrame b hb)
          have hD := hOk.hDisj; have hLo := hOk.hLoHp; have hHpM := hOk.hHpMax
          have hHpN : st.hp + (2 + ba.length) ≤ maxAddr := by have := hCle.2.2.2; dsimp at this; omega
          have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hD hLo hHpM hr
          let pa := st.reg a; let pb := st.reg b; let n := ba.length
          change lo ≤ pa at hAlo; change pa + 2 + n ≤ st.hp at hAhi
          change lo ≤ pb at hBlo; change pb + 2 + bb.length ≤ st.hp at hBhi
          have hCPre : CodeAt prog fnId basePC preCode := by have := CodeAt_seq_left hCode; rwa [compileStmt_straightStmt basePC preCode (fun i hi => (hPreSF i hi).1)] at this
          have h11 : basePC + stmtCodeLen (straightStmt preCode) = basePC + 11 := by
            simp [preCode, emitAllocHdrCode, straightStmt, seqList, instrToStmt, stmtCodeLen]
          have hCLoop : CodeAt prog fnId (basePC + 11) (compileStmt (basePC + 11) (.whileLt (nLocals + 2) nLocals (straightStmt bodyCode))) := by
            have h := CodeAt_seq_left (CodeAt_seq_right hCode)
            change CodeAt prog fnId (basePC + stmtCodeLen (straightStmt preCode)) (compileStmt (basePC + stmtCodeLen (straightStmt preCode)) (.whileLt (nLocals + 2) nLocals (straightStmt bodyCode))) at h
            rwa [h11] at h
          have hCPost : fetchInstr prog fnId (basePC + 23) = some (.mov d (nLocals + 1)) := by
            have := CodeAt_seq_right (CodeAt_seq_right hCode)
            have h23 : basePC + stmtCodeLen (straightStmt preCode) + stmtCodeLen (.whileLt (nLocals + 2) nLocals (straightStmt bodyCode)) = basePC + 23 := by
              simp [preCode, bodyCode, emitAllocHdrCode, straightStmt, seqList, instrToStmt, stmtCodeLen]
            rw [h23] at this; exact this.singleton
          let stA := detStep1 st (.load nLocals a 1)
          obtain ⟨hAs0, hANe, _, hAPres⟩ := step_reg_write (st := st) (st' := stA) (r := nLocals) (v := n) (hp := st.hp) hD (Nat.lt_add_of_pos_right (by decide)) rfl (by dsimp [stA, detStep1, VMState.setReg, VMState.reg]; rw [hAlen])
          obtain ⟨stB, hstB, hSfB, hBkB, hHpBB, hBFp, hBHp, _, hBs1, hBReg, hBTag, hBLen, hBPres⟩ :=
            detRun_emitAllocHdr_wrap (tag := 3) (lenReg := nLocals) (ptrReg := nLocals + 1) (lo := lo) (st0 := st) (st := stA)
              (Nat.lt_add_of_pos_right (by decide)) (add_lt_add_const (by decide)) (add_pos_ne (by decide)) (fits_of_lt_pow32 hw (by decide)) hD hLo rfl rfl hAs0 hHpN hOk.hFitMax
          have hBD : stB.fp + nLocals + 8 ≤ lo := hBFp ▸ hD
          have hRB : ∀ r < nLocals + 8, stB.fp + r ≤ maxAddr := fun r hr => hBFp ▸ hR r hr
          let stC1 := detStep1 stB (.const (nLocals + 2) 0); let stC2 := detStep1 stC1 (.mov (nLocals + 3) a)
          let stC3 := detStep1 stC2 (.mov (nLocals + 4) b); let st1 := detStep1 stC3 (.mov (nLocals + 5) (nLocals + 1))
          obtain ⟨hC1s2, hC1Ne, hC1H, hC1P⟩ := step_reg_write (st := stB) (st' := stC1) (r := nLocals + 2) (v := 0) (hp := st.hp) hBD (add_lt_add_const (by decide)) rfl rfl
          obtain ⟨hC2s3, hC2Ne, hC2H, hC2P⟩ := step_reg_write (st := stC1) (st' := stC2) (r := nLocals + 3) (v := pa) (hp := st.hp) hBD (add_lt_add_const (by decide)) rfl
            (by dsimp [stC2, detStep1, VMState.setReg]; rw [hC1Ne _ (ne_add_of_lt ha), hBReg a (lt_add_of_lt ha) (ne_add_of_lt ha), hANe a (Nat.ne_of_lt ha)])
          obtain ⟨hC3s4, hC3Ne, hC3H, hC3P⟩ := step_reg_write (st := stC2) (st' := stC3) (r := nLocals + 4) (v := pb) (hp := st.hp) hBD (add_lt_add_const (by decide)) rfl
            (by dsimp [stC3, detStep1, VMState.setReg]; rw [hC2Ne _ (ne_add_of_lt hb), hC1Ne _ (ne_add_of_lt hb), hBReg b (lt_add_of_lt hb) (ne_add_of_lt hb), hANe b (Nat.ne_of_lt hb)])
          obtain ⟨h1s5, h1Ne, h1H, h1P⟩ := step_reg_write (st := stC3) (st' := st1) (r := nLocals + 5) (v := st.hp) (hp := st.hp) hBD (add_lt_add_const (by decide)) rfl
            (by dsimp [st1, detStep1, VMState.setReg]; rw [hC3Ne _ (add_ne_add_of_ne (by decide)), hC2Ne _ (add_ne_add_of_ne (by decide)), hC1Ne _ (add_ne_add_of_ne (by decide)), hBs1])
          have hSfPre : detRunSafe w maxAddr preCode st := by
            simp only [preCode, detRunSafe_append, detRun_append]; rw [show detRun [.load nLocals a 1] st = stA from rfl, ← hstB]
            exact ⟨⟨⟨⟨hR _ (Nat.lt_add_of_pos_right (by decide)), hR _ (lt_add_of_lt ha), Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) (Nat.le_add_right _ _)) (Nat.le_trans hAhi hHpM)⟩, trivial⟩, hSfB⟩,
              ⟨fits_of_lt_pow32 hw (by decide), hRB _ (add_lt_add_const (by decide))⟩, ⟨hRB _ (add_lt_add_const (by decide)), hRB _ (lt_add_of_lt ha)⟩,
              ⟨hRB _ (add_lt_add_const (by decide)), hRB _ (lt_add_of_lt hb)⟩, ⟨hRB _ (add_lt_add_const (by decide)), hRB _ (add_lt_add_const (by decide))⟩, trivial⟩
          obtain ⟨hFn1, hPC1, r01⟩ := DetReach.of_detRun (W := W) (maxAnsWords := maxAnsWords) preCode st hOk.hFn (by rw [hOk.hPC]; exact hCPre) hSfPre hOk.hCS
          have hRunPre : detRun preCode st = st1 := by simp only [preCode, detRun_append]; rw [show detRun [.load nLocals a 1] st = stA from rfl, ← hstB]; rfl
          rw [hRunPre] at hFn1 hPC1 r01
          let Inv : Nat → VMState → Prop := fun rem s =>
            s.curFn = fnId ∧ s.pc = basePC + 11 ∧ s.fp = st.fp ∧ s.hp = st.hp + (2 + n) ∧ s.callStack.length ≤ maxCallDepth ∧
            s.reg nLocals = n ∧ s.reg (nLocals + 1) = st.hp ∧ s.reg (nLocals + 2) = n - rem ∧
            s.reg (nLocals + 3) = pa + (n - rem) ∧ s.reg (nLocals + 4) = pb + (n - rem) ∧ s.reg (nLocals + 5) = st.hp + (n - rem) ∧
            rem ≤ n ∧ s.mem st.hp = 3 ∧ s.mem (st.hp + 1) = n ∧ (∀ i < nLocals, s.reg i = st.reg i) ∧
            RegionPreserved st.fp lo st.hp st.mem s.mem ∧ (∀ j (hj : j < n - rem), s.mem (st.hp + 2 + j) = (ba[j]'(by omega) ^^^ bb[j]'(by omega)).toNat)
          have hCBody : CodeAt prog fnId (basePC + 13) bodyCode := by
            have := CodeAt_whileLt_body hCLoop; rwa [compileStmt_straightStmt _ bodyCode (fun i hi => (hBodySF i hi).1)] at this
          obtain ⟨stEnd, hEnd, rLoop⟩ := DetReach.whileLt (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords)
            (bodySteps := 9) (Inv := Inv) hCLoop
            (fun s hI => ⟨hI.1, hI.2.1, hI.2.2.1 ▸ hR 0 (Nat.zero_lt_succ _),
              hI.2.2.1 ▸ hR _ (add_lt_add_const (by decide)), hI.2.2.1 ▸ hR _ (Nat.lt_add_of_pos_right (by decide)), hI.2.2.2.2.1,
              by rw [hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.1, Nat.sub_zero]; exact Nat.lt_irrefl _⟩)
            (fun rem s hI => by
              obtain ⟨hsFn, hsPC, hsFp, hsHp, hsCS, hs0, hs1, hs2, hs3, hs4, hs5, hRemLe, hsTag, hsLen, hsLoc, hsPres, hsXor⟩ := hI
              let k := n - (rem + 1)
              have hkLt : k < n := by omega
              have hkSucc : k + 1 = n - rem := by omega
              have hkLtB : k < bb.length := hLenEq ▸ hkLt
              have hBA : s.mem (pa + 2 + k) = (ba[k]'hkLt).toNat := by rw [hsPres.2 _ (le_of_le_add_add hAlo) (lt_of_add_add_le hAhi hkLt)]; exact hAdata k hkLt
              have hBB : s.mem (pb + 2 + k) = (bb[k]'hkLtB).toNat := by rw [hsPres.2 _ (le_of_le_add_add hBlo) (lt_of_add_add_le hBhi hkLtB)]; exact hBdata k hkLtB
              have hsD : s.fp + nLocals + 8 ≤ lo := hsFp ▸ hD
              have hRs : ∀ r < nLocals + 8, s.fp + r ≤ maxAddr := fun r hr => hsFp ▸ hR r hr
              let s0 := { s with pc := basePC + 13, steps := s.steps + 1 }
              obtain ⟨hSfBody, h9Fp, h9Hp, h9R, h9s2, h9s3, h9s4, h9s5, h9Wr, h9Other, h9Pres, h9Bk, h9HpR⟩ :=
                detRun_bytesXor_body (w := w) (nLocals := nLocals) (lo := lo) (maxAddr := maxAddr) (pa := pa) (pb := pb) (hp0 := st.hp) (n := n) (k := k)
                  (va := ba[k]'hkLt) (vb := bb[k]'hkLtB) (s0 := s0)
                  hw hsD hLo hHpM hHpN hOk.hFitMax hAhi (by change pb + 2 + ba.length ≤ st.hp; rw [hLenEq]; exact hBhi) hBlo hkLt hs2 hs3 hs4 hs5 hBA hBB
              obtain ⟨hFnB, hPCB, rB⟩ := DetReach.of_detRun (W := W) (maxAnsWords := maxAnsWords) bodyCode s0 hsFn hCBody hSfBody hsCS
              obtain ⟨s9, hs9Eq⟩ : ∃ x, x = detRun bodyCode s0 := ⟨_, rfl⟩
              rw [← hs9Eq] at hFnB hPCB rB h9Fp h9Hp h9R h9s2 h9s3 h9s4 h9s5 h9Wr h9Other h9Pres
              have h9Fp0 : s9.fp = st.fp := h9Fp.trans hsFp
              exact ⟨hsFn, hsPC, hRs 0 (Nat.zero_lt_succ _), hRs _ (add_lt_add_const (by decide)), hRs _ (Nat.lt_add_of_pos_right (by decide)), hsCS, by rw [hs2, hs0]; exact hkLt,
                s9, hFnB, by simpa [bodyCode, straightStmt, seqList, instrToStmt, stmtCodeLen] using hPCB, h9Fp, by rw [rB.hcs]; exact hsCS,
                rB.mono (by simp [bodyCode]) (by rw [h9Bk]) (by rw [h9HpR]),
                ⟨hFnB, rfl, h9Fp0, h9Hp.trans hsHp, by rw [rB.hcs]; exact hsCS,
                  (h9R nLocals (Nat.lt_add_of_pos_right (by decide))).trans hs0, (h9R (nLocals + 1) (add_lt_add_const (by decide))).trans hs1,
                  h9s2.trans hkSucc, h9s3.trans (congrArg (pa + ·) hkSucc), h9s4.trans (congrArg (pb + ·) hkSucc),
                  h9s5.trans (congrArg (st.hp + ·) hkSucc), Nat.le_of_succ_le hRemLe,
                  (h9Other _ hLo (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (Nat.le_add_right _ k)))).trans hsTag,
                  (h9Other _ (le_add_of_le hLo) (Nat.ne_of_lt (Nat.lt_of_lt_of_le (add_lt_add_const (by decide)) (Nat.le_add_right _ k)))).trans hsLen,
                  fun i hi => (h9R i (lt_add_of_lt hi)).trans (hsLoc i hi),
                  hsPres.trans (Nat.le_refl _) (by rw [← hsFp]; exact h9Pres),
                  fun j hj => by
                    by_cases hEq : j = k
                    · subst hEq; exact h9Wr
                    · rw [h9Other _ (le_of_le_add_add hLo) (add_ne_add_of_ne hEq)]; rw [← hkSucc] at hj; exact hsXor j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hEq)⟩⟩)
            n st1 ⟨hFn1, by simp [preCode, emitAllocHdrCode, hOk.hPC] at hPC1; exact hPC1, hBFp, hBHp, by rw [r01.hcs]; exact hOk.hCS,
              (h1Ne _ (ne_add_pos (by decide))).trans ((hC3Ne _ (ne_add_pos (by decide))).trans ((hC2Ne _ (ne_add_pos (by decide))).trans ((hC1Ne _ (ne_add_pos (by decide))).trans ((hBReg _ (Nat.lt_add_of_pos_right (by decide)) (ne_add_pos (by decide))).trans hAs0)))),
              (h1Ne _ (add_ne_add_of_ne (by decide))).trans ((hC3Ne _ (add_ne_add_of_ne (by decide))).trans ((hC2Ne _ (add_ne_add_of_ne (by decide))).trans ((hC1Ne _ (add_ne_add_of_ne (by decide))).trans hBs1))),
              by rw [h1Ne _ (add_ne_add_of_ne (by decide)), hC3Ne _ (add_ne_add_of_ne (by decide)), hC2Ne _ (add_ne_add_of_ne (by decide)), hC1s2, Nat.sub_self],
              by rw [h1Ne _ (add_ne_add_of_ne (by decide)), hC3Ne _ (add_ne_add_of_ne (by decide)), hC2s3, Nat.sub_self, Nat.add_zero],
              by rw [h1Ne _ (add_ne_add_of_ne (by decide)), hC3s4, Nat.sub_self, Nat.add_zero], by rw [h1s5, Nat.sub_self, Nat.add_zero], Nat.le_refl _,
              by rw [h1H _ hLo, hC3H _ hLo, hC2H _ hLo, hC1H _ hLo, hBTag],
              by rw [h1H _ (le_add_of_le hLo), hC3H _ (le_add_of_le hLo), hC2H _ (le_add_of_le hLo), hC1H _ (le_add_of_le hLo), hBLen],
              fun i hi => (h1Ne i (ne_add_of_lt hi)).trans ((hC3Ne i (ne_add_of_lt hi)).trans ((hC2Ne i (ne_add_of_lt hi)).trans ((hC1Ne i (ne_add_of_lt hi)).trans ((hBReg i (lt_add_of_lt hi) (ne_add_of_lt hi)).trans (hANe i (Nat.ne_of_lt hi)))))),
              (((((hAPres.trans (Nat.le_refl _) hBPres).trans (Nat.le_refl _) (by rw [← hBFp]; exact hC1P)).trans (Nat.le_refl _) (by rw [← hBFp]; exact hC2P)).trans (Nat.le_refl _) (by rw [← hBFp]; exact hC3P)).trans (Nat.le_refl _) (by rw [← hBFp]; exact h1P)),
              fun j hj => False.elim (Nat.not_lt_zero _ (Nat.sub_self n ▸ hj))⟩
          obtain ⟨hEFn, _, hEFp, hEHp, hECS, _, hEs1, _, _, _, _, _, hETag, hELen, hELoc, hEPres, hEXor⟩ := hEnd
          let stEx := { stEnd with pc := basePC + 23, steps := stEnd.steps + 2 }
          have hExPC : basePC + 11 + stmtCodeLen (.whileLt (nLocals + 2) nLocals (straightStmt bodyCode)) = basePC + 23 := by
            simp [bodyCode, straightStmt, seqList, instrToStmt, stmtCodeLen]
          rw [hExPC] at rLoop
          have hZipLen : (List.zipWith (· ^^^ ·) ba bb).length = n := by simp [List.length_zipWith, hLenEq, n]
          have hReprEnd : ReprFVal w stEnd.mem lo (st.hp + (2 + n)) st.hp (.bytes (List.zipWith (· ^^^ ·) ba bb)) :=
            .bytes hLo (by rw [hZipLen]; exact Nat.le_of_eq (Nat.add_assoc ..)) hETag (by rw [hZipLen]; exact hELen)
              (by rw [hZipLen]; exact hFitL) (fun i hi => by rw [hZipLen] at hi; rw [List.getElem_zipWith]; exact hEXor i (by rw [Nat.sub_zero]; exact hi))
          obtain ⟨hSfPost, hFinHp, hFinPres, hFinFrame⟩ := step_finish_mov (st := stEx) hd (add_lt_add_const (by decide)) hD hLo (Nat.le_add_right _ _) hHpN hOk.hFrame
            hEFp hEHp hEs1 hELoc hEPres hReprEnd
          have rPost := DetReach.step_one (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := stEx) (ins := .mov d (nLocals + 1))
            (by dsimp [stEx]; rw [hEFn]; exact hCPost) hSfPost hECS
          have hPreLen : preCode.length = 11 := by simp [preCode, emitAllocHdrCode]
          exact ⟨detStep1 stEx (.mov d (nLocals + 1)), Function.update env d (.bytes (List.zipWith (· ^^^ ·) ba bb)), { steps := n + 1, heap := 2 + n },
            by simp [evalPureAtom, hA, hB, hLenEq, n], hCle, hEFn, by simp [stmtCodeLen_compileBytesXor, stEx, detStep1],
            by rw [hFinHp]; exact hHpN, hFinPres, by rw [show (detStep1 stEx (.mov d (nLocals + 1))).fp = st.fp from hEFp, hFinHp]; exact hFinFrame,
            ((r01.trans rLoop).trans rPost).mono (by rw [hPreLen]; exact bytesXor_steps_le hMult)
              (by change detRunBulk preCode st + 0 + 0 ≤ 0; simp only [preCode, detRunBulk_append, detRun_append]; rw [show detRun [.load nLocals a 1] st = stA from rfl, ← hstB, hBkB]; rfl)
              (by change detRunHeap preCode st + 0 + 0 ≤ 2 + n; simp only [preCode, detRunHeap_append, detRun_append]; rw [show detRun [.load nLocals a 1] st = stA from rfl, ← hstB, hHpBB]; dsimp only [detRunHeap, detHeap1]; simp only [Nat.add_zero, Nat.zero_add]; exact Nat.le_refl _)⟩
    | _ => rw [hA, hB] at hEv; cases hEv
  | _ => rw [hA] at hEv; cases hEv

@[expose] def compileBytesAt (nLocals d src idx : Nat) : Stmt :=
  straightStmt ([.load nLocals idx 1, .bin .add (nLocals + 1) src nLocals, .load (nLocals + 2) (nLocals + 1) 2] ++
    emitBox2Code nLocals d 2 (nLocals + 2))

theorem stmtCodeLen_compileBytesAt (nLocals d src idx : Nat) :
    stmtCodeLen (compileBytesAt nLocals d src idx) = 9 := by
  simp [compileBytesAt, emitBox2Code, straightStmt, seqList, instrToStmt, stmtCodeLen]

theorem funTriple_bytesAt {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult d src idx : Nat}
    {prog : VMProg} (hw : 64 ≤ w) (hMult : 9 ≤ stepMult) (hLoc : nLocals + 8 < 2 ^ 32)
    (hd : d < nLocals) (hs : src < nLocals) (hi : idx < nLocals) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (compileBytesAt nLocals d src idx) (fun env => pure (evalPureAtom (.bytesAt d src idx) env))
      (PureAtomPre w nLocals (.bytesAt d src idx)) := by
  have hF32 : ∀ r, r < nLocals + 8 → Fits w r := fun r hr => fits_of_lt_pow32 hw (Nat.lt_trans hr hLoc)
  refine funTriple_box2_of_pre hw (by simp only [List.length_cons, List.length_nil]; exact hMult) hd (add_lt_add_const (by decide)) hLoc (fits_of_lt_pow32 hw (by decide))
    (by intro ins hm; simp at hm; rcases hm with rfl | rfl | rfl
        · exact ⟨trivial, hF32 nLocals (Nat.lt_add_of_pos_right (by decide)), hF32 idx (lt_add_of_lt hi), fits_of_lt_pow32 hw (by decide)⟩
        · exact ⟨trivial, hF32 (nLocals + 1) (add_lt_add_const (by decide)), hF32 src (lt_add_of_lt hs), lt_pow32_base hLoc⟩
        · exact ⟨trivial, hF32 (nLocals + 2) (add_lt_add_const (by decide)), hF32 (nLocals + 1) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩)
    fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ _ => ?_
  dsimp only [evalPureAtom] at hEv; cases hS : env src with
  | bytes bs => cases hI : env idx with
    | nat i =>
        rw [hS, hI] at hEv; dsimp only at hEv; cases hAt : bs[i]? with
        | none => rw [hAt] at hEv; cases hEv
        | some b =>
            rw [hAt] at hEv; simp only [Option.map_some, Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
            have hlt : i < bs.length := by by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hAt; cases hAt
            have hbEq : bs[i] = b := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt]; exact hAt)
            obtain ⟨hSlo, hShi, _, _, _, hSdata⟩ := ReprFVal.bytes_iff.mp (hS ▸ hOk.hFrame src hs)
            obtain ⟨_, hIhi, _, hIval, _⟩ := ReprFVal.nat_iff.mp (hI ▸ hOk.hFrame idx hi)
            have hD := hOk.hDisj; have hLo := hOk.hLoHp; have hHpM := hOk.hHpMax
            have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hD hLo hHpM hr
            let s1 := detStep1 st (.load nLocals idx 1); let s2 := detStep1 s1 (.bin .add (nLocals + 1) src nLocals)
            let s3 := detStep1 s2 (.load (nLocals + 2) (nLocals + 1) 2)
            obtain ⟨h1s0, h1Ne, h1H, h1P⟩ := step_reg_write (st := st) (st' := s1) (r := nLocals) (v := i) (hp := st.hp) hD (Nat.lt_add_of_pos_right (by decide)) rfl (by dsimp [s1, detStep1, VMState.setReg, VMState.reg]; rw [hIval])
            obtain ⟨h2s1, h2Ne, h2H, h2P⟩ := step_reg_write (st := s1) (st' := s2) (r := nLocals + 1) (v := st.reg src + i) (hp := st.hp) hD (add_lt_add_const (by decide)) rfl
              (by dsimp [s2, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h1Ne _ (Nat.ne_of_lt hs), h1s0])
            obtain ⟨h3s2, h3Ne, _, h3P⟩ := step_reg_write (st := s2) (st' := s3) (r := nLocals + 2) (v := b.toNat) (hp := st.hp) hD (add_lt_add_const (by decide)) rfl
              (by dsimp [s3, detStep1, VMState.setReg]; rw [h2s1, Nat.add_right_comm]; dsimp only [VMState.reg]; rw [h2H _ (le_of_le_add_add hSlo), h1H _ (le_of_le_add_add hSlo)]; exact congrArg (Function.update s2.mem (s2.fp + (nLocals + 2))) (hbEq ▸ hSdata i hlt))
            exact ⟨.nat b.toNat, _, by simp [evalPureAtom, hS, hI, hAt], hCle, Nat.le_refl _, Nat.le_refl _,
              ⟨⟨hR _ (Nat.lt_add_of_pos_right (by decide)), hR _ (lt_add_of_lt hi), load1_le_max hIhi hHpM⟩,
               ⟨hR _ (add_lt_add_const (by decide)), hR _ (lt_add_of_lt hs), hR _ (Nat.lt_add_of_pos_right (by decide)), fits_of_le (by rw [RAMBinOp.eval, h1Ne _ (Nat.ne_of_lt hs), h1s0]; exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ 2) i) (Nat.le_of_lt (Nat.lt_of_lt_of_le (lt_of_add_add_le hShi hlt) hHpM))) hOk.hFitMax⟩,
               ⟨hR _ (add_lt_add_const (by decide)), hR _ (add_lt_add_const (by decide)), by rw [h2s1, Nat.add_right_comm]; exact Nat.le_of_lt (Nat.lt_of_lt_of_le (lt_of_add_add_le hShi hlt) hHpM)⟩, trivial⟩,
              rfl, rfl, rfl, (h1P.trans (Nat.le_refl _) h2P).trans (Nat.le_refl _) h3P,
              fun r hr => (h3Ne r (ne_add_of_lt hr)).trans ((h2Ne r (ne_add_of_lt hr)).trans (h1Ne r (Nat.ne_of_lt hr))),
              fun _ _ hlo hhi htag hval => .nat hlo hhi htag (by rw [hval]; exact h3s2) (fits_of_lt_pow32 hw (Nat.lt_trans b.toNat_lt (by decide)))⟩
    | _ => rw [hS, hI] at hEv; cases hEv
  | _ => rw [hS] at hEv; cases hEv

@[expose] def compileBytesOfByte (nLocals d bv : Nat) : Stmt :=
  straightStmt ([.const nLocals 1, .load (nLocals + 1) bv 1] ++ emitBox3Code nLocals d 3 nLocals (nLocals + 1))

theorem stmtCodeLen_compileBytesOfByte (nLocals d bv : Nat) :
    stmtCodeLen (compileBytesOfByte nLocals d bv) = 9 := by
  simp [compileBytesOfByte, emitBox3Code, straightStmt, seqList, instrToStmt, stmtCodeLen]

theorem funTriple_bytesOfByte {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult d bv : Nat}
    {prog : VMProg} (hw : 64 ≤ w) (hMult : 9 ≤ stepMult) (hLoc : nLocals + 8 < 2 ^ 32)
    (hd : d < nLocals) (hbv : bv < nLocals) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (compileBytesOfByte nLocals d bv) (fun env => pure (evalPureAtom (.bytesOfByte d bv) env))
      (PureAtomPre w nLocals (.bytesOfByte d bv)) := by
  have hF32 : ∀ r, r < nLocals + 8 → Fits w r := fun r hr => fits_of_lt_pow32 hw (Nat.lt_trans hr hLoc)
  refine funTriple_box3_of_pre hw (by simp only [List.length_cons, List.length_nil]; exact hMult) hd (Nat.lt_add_of_pos_right (by decide)) (add_lt_add_const (by decide)) hLoc (fits_of_lt_pow32 hw (by decide))
    (by intro ins hm; simp at hm; rcases hm with rfl | rfl
        · exact ⟨trivial, hF32 nLocals (Nat.lt_add_of_pos_right (by decide)), fits_of_lt_pow32 hw (by decide)⟩
        · exact ⟨trivial, hF32 (nLocals + 1) (add_lt_add_const (by decide)), hF32 bv (lt_add_of_lt hbv), fits_of_lt_pow32 hw (by decide)⟩)
    fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ _ => ?_
  dsimp only [evalPureAtom] at hEv; cases hB : env bv with
  | nat b =>
      rw [hB] at hEv; dsimp only at hEv; split_ifs at hEv with hb256
      · simp only [Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
        obtain ⟨hBlo, hBhi, _, hBval, _⟩ := ReprFVal.nat_iff.mp (hB ▸ hOk.hFrame bv hbv)
        have hD := hOk.hDisj; have hLo := hOk.hLoHp; have hHpM := hOk.hHpMax
        have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hD hLo hHpM hr
        let s1 := detStep1 st (.const nLocals 1); let s2 := detStep1 s1 (.load (nLocals + 1) bv 1)
        obtain ⟨h1s0, h1Ne, h1H, h1P⟩ := step_reg_write (st := st) (st' := s1) (r := nLocals) (v := 1) (hp := st.hp) hD (Nat.lt_add_of_pos_right (by decide)) rfl rfl
        obtain ⟨h2s1, h2Ne, _, h2P⟩ := step_reg_write (st := s1) (st' := s2) (r := nLocals + 1) (v := b) (hp := st.hp) hD (add_lt_add_const (by decide)) rfl
          (by dsimp [s2, detStep1, VMState.setReg]; rw [h1Ne _ (Nat.ne_of_lt hbv)]; dsimp only [VMState.reg]; rw [h1H _ (le_add_of_le hBlo)]; exact congrArg (Function.update s1.mem (s1.fp + (nLocals + 1))) hBval)
        exact ⟨.bytes [UInt8.ofNat b], _, by simp [evalPureAtom, hB, hb256], hCle, Nat.le_refl _, Nat.le_refl _,
          detRun_pair_safe ⟨fits_of_lt_pow32 hw (by decide), hR _ (Nat.lt_add_of_pos_right (by decide))⟩ ⟨hR _ (add_lt_add_const (by decide)), hR _ (lt_add_of_lt hbv), by rw [h1Ne _ (Nat.ne_of_lt hbv)]; exact load1_le_max hBhi hHpM⟩,
          rfl, rfl, rfl, h1P.trans (Nat.le_refl _) h2P, fun r hr => (h2Ne r (ne_add_of_lt hr)).trans (h1Ne r (Nat.ne_of_lt hr)),
          fun _ _ _ hlo hhi htag hv1 hv2 => .bytes hlo hhi htag (by rw [hv1]; change s2.reg nLocals = 1; rw [h2Ne _ (ne_add_pos (by decide)), h1s0]) (fits_of_lt_pow32 hw (show [UInt8.ofNat b].length < 2 ^ 32 by simp))
            (fun i hi => by have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0; simp only [Nat.add_zero, List.getElem_cons_zero]; rw [hv2]; change s2.reg (nLocals + 1) = _; rw [h2s1, uint8_ofNat_toNat_of_lt hb256])⟩
  | _ => rw [hB] at hEv; cases hEv

/-! ## 4. Random Byte Sampling (`randBytes`) -/

private theorem vmStep_rand_eq {w : Nat} {prog : VMProg} {d bReg bound : Nat} {st : VMState}
    (hF : fetchInstr prog st.curFn st.pc = some (.rand d bReg)) (hB : st.reg bReg = bound) :
    vmStep (W := W) w prog st =
      (query (spec := unifSpec + W) (.inl bound) : OracleComp (unifSpec + W) (Fin (bound + 1))) >>= fun v =>
        pure (some (.running { st.setReg d v.val with pc := st.pc + 1, steps := st.steps + 1 })) := by
  subst hB; simp only [vmStep, hF]

@[expose] def compileRandBytes (nLocals d nBytes : Nat) : Stmt :=
  let pre := straightStmt ([.const nLocals nBytes] ++ emitAllocHdrCode nLocals 3 nLocals (nLocals + 1) ++
    [.const (nLocals + 2) 0, .const (nLocals + 3) 1, .const (nLocals + 4) 255, .mov (nLocals + 5) (nLocals + 1)])
  let body := Stmt.seq (.rand (nLocals + 6) (nLocals + 4))
    (straightStmt [.store (nLocals + 5) 2 (nLocals + 6),
      .bin .add (nLocals + 2) (nLocals + 2) (nLocals + 3), .bin .add (nLocals + 5) (nLocals + 5) (nLocals + 3)])
  .seq pre (.seq (.whileLt (nLocals + 2) nLocals body) (.mov d (nLocals + 1)))

theorem stmtCodeLen_compileRandBytes (nLocals d nBytes : Nat) :
    stmtCodeLen (compileRandBytes nLocals d nBytes) = 19 := by
  simp [compileRandBytes, emitAllocHdrCode, straightStmt, seqList, instrToStmt, stmtCodeLen]

@[expose] def RandBytesPre (nBytes : Nat) (_env : FEnv) (budget : FCost) : Prop :=
  costLe { steps := nBytes + 1, heap := 2 + nBytes } budget

theorem funTriple_randBytes {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult d nBytes : Nat}
    {prog : VMProg} (hw : 64 ≤ w) (hMult : 14 ≤ stepMult) (hLoc : nLocals + 8 < 2 ^ 32)
    (hd : d < nLocals) (hFitN : Fits w nBytes) (hPCFit : Fits w (basePC + 19)) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (compileRandBytes nLocals d nBytes)
      (fun env => (sampleBytes (W := W) nBytes) >>= fun bs =>
        pure (some (Function.update env d (.bytes bs), { steps := nBytes + 1, heap := 2 + nBytes })))
      (RandBytesPre nBytes) := by
  have hF32 : ∀ r, r < nLocals + 8 → Fits w r := fun r hr => fits_of_lt_pow32 hw (Nat.lt_trans hr hLoc)
  have hAH := emitAllocHdrCode_str_fits (w := w) (nLocals := nLocals) (tag := 3) (lenReg := nLocals) (ptrReg := nLocals + 1) hw (Nat.lt_add_of_pos_right (by decide)) (add_lt_add_const (by decide)) hLoc (fits_of_lt_pow32 hw (by decide))
  let preCode := [.const nLocals nBytes] ++ emitAllocHdrCode nLocals 3 nLocals (nLocals + 1) ++
    [.const (nLocals + 2) 0, .const (nLocals + 3) 1, .const (nLocals + 4) 255, .mov (nLocals + 5) (nLocals + 1)]
  let tailCode : List VMInstr := [.store (nLocals + 5) 2 (nLocals + 6),
    .bin .add (nLocals + 2) (nLocals + 2) (nLocals + 3), .bin .add (nLocals + 5) (nLocals + 5) (nLocals + 3)]
  have hPreSF : ∀ ins ∈ preCode, isStraightInstr ins ∧ instrFitsW w ins := by
    intro ins hm; simp only [preCode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ((rfl | h) | rfl | rfl | rfl | rfl)
    · exact ⟨trivial, hF32 nLocals (Nat.lt_add_of_pos_right (by decide)), hFitN⟩
    · exact hAH ins h
    · exact ⟨trivial, hF32 (nLocals + 2) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 3) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 4) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide)⟩
    · exact ⟨trivial, hF32 (nLocals + 5) (add_lt_add_const (by decide)), hF32 (nLocals + 1) (add_lt_add_const (by decide))⟩
  have hTailSF : ∀ ins ∈ tailCode, isStraightInstr ins ∧ instrFitsW w ins := by
    intro ins hm; simp only [tailCode, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨trivial, hF32 (nLocals + 5) (add_lt_add_const (by decide)), fits_of_lt_pow32 hw (by decide), hF32 (nLocals + 6) (add_lt_add_const (by decide))⟩
    · exact ⟨trivial, hF32 (nLocals + 2) (add_lt_add_const (by decide)), hF32 (nLocals + 2) (add_lt_add_const (by decide)), Nat.lt_trans (add_lt_add_const (by decide)) hLoc⟩
    · exact ⟨trivial, hF32 (nLocals + 5) (add_lt_add_const (by decide)), hF32 (nLocals + 5) (add_lt_add_const (by decide)), Nat.lt_trans (add_lt_add_const (by decide)) hLoc⟩
  have hFits : StmtFitsW w basePC (compileRandBytes nLocals d nBytes) := by
    rw [compileRandBytes, stmtFitsW_seq_iff, stmtFitsW_seq_iff]
    exact ⟨stmtFitsW_straightStmt (fun i hi => (hPreSF i hi).1) (fun i hi => (hPreSF i hi).2),
      stmtFitsW_whileLt (hF32 (nLocals + 2) (add_lt_add_const (by decide))) (hF32 nLocals (Nat.lt_add_of_pos_right (by decide)))
        (by simp [emitAllocHdrCode, straightStmt, seqList, instrToStmt, stmtCodeLen]; exact fits_of_le (by omega) hPCFit)
        (stmtFitsW_seq_iff.mpr ⟨fun i hi => by simp [compileStmt] at hi; subst hi; exact ⟨hF32 (nLocals + 6) (add_lt_add_const (by decide)), hF32 (nLocals + 4) (add_lt_add_const (by decide))⟩,
          stmtFitsW_straightStmt (fun i hi => (hTailSF i hi).1) (fun i hi => (hTailSF i hi).2)⟩),
      fun i hi => by simp [compileStmt] at hi; subst hi; exact ⟨hF32 d (lt_add_of_lt hd), hF32 (nLocals + 1) (add_lt_add_const (by decide))⟩⟩
  refine ⟨hFits, fun hCode st env budget hOk hCle hHp => ?_⟩
  have hD := hOk.hDisj; have hLo := hOk.hLoHp; have hHpM := hOk.hHpMax
  have hHpN : st.hp + (2 + nBytes) ≤ maxAddr := by have := hCle.2.2.2; dsimp at this; omega
  have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hD hLo hHpM hr
  have hCPre : CodeAt prog fnId basePC preCode := by have := CodeAt_seq_left hCode; rwa [compileStmt_straightStmt basePC preCode (fun i hi => (hPreSF i hi).1)] at this
  have h11 : basePC + stmtCodeLen (straightStmt preCode) = basePC + 11 := by
    simp [preCode, emitAllocHdrCode, straightStmt, seqList, instrToStmt, stmtCodeLen]
  have hCLoop : CodeAt prog fnId (basePC + 11) (compileStmt (basePC + 11) (.whileLt (nLocals + 2) nLocals (.seq (.rand (nLocals + 6) (nLocals + 4)) (straightStmt tailCode)))) := by
    have h := CodeAt_seq_left (CodeAt_seq_right hCode)
    change CodeAt prog fnId (basePC + stmtCodeLen (straightStmt preCode)) (compileStmt (basePC + stmtCodeLen (straightStmt preCode)) (.whileLt (nLocals + 2) nLocals (.seq (.rand (nLocals + 6) (nLocals + 4)) (straightStmt tailCode)))) at h
    rwa [h11] at h
  have hCPost : fetchInstr prog fnId (basePC + 18) = some (.mov d (nLocals + 1)) := by
    have := CodeAt_seq_right (CodeAt_seq_right hCode)
    have h18 : basePC + stmtCodeLen (straightStmt preCode) + stmtCodeLen (.whileLt (nLocals + 2) nLocals (.seq (.rand (nLocals + 6) (nLocals + 4)) (straightStmt tailCode))) = basePC + 18 := by
      simp [preCode, tailCode, emitAllocHdrCode, straightStmt, seqList, instrToStmt, stmtCodeLen]
    rw [h18] at this; exact this.singleton
  have hFBr := CodeAt_whileLt_branch hCLoop; have hFEx := CodeAt_whileLt_exitJmp hCLoop
  have hFBk : fetchInstr prog fnId (basePC + 17) = some (.jmp (basePC + 11)) := by simpa [tailCode, straightStmt, seqList, instrToStmt, stmtCodeLen] using CodeAt_whileLt_backJmp hCLoop
  have hFRand : fetchInstr prog fnId (basePC + 13) = some (.rand (nLocals + 6) (nLocals + 4)) := (CodeAt_seq_left (CodeAt_whileLt_body hCLoop)).singleton
  have hCTail : CodeAt prog fnId (basePC + 14) tailCode := by
    have := CodeAt_seq_right (CodeAt_whileLt_body hCLoop); rw [compileStmt_straightStmt _ tailCode (fun i hi => (hTailSF i hi).1)] at this; simpa [stmtCodeLen] using this
  let stA := detStep1 st (.const nLocals nBytes)
  obtain ⟨hAs0, hANe, _, hAPres⟩ := step_reg_write (st := st) (st' := stA) (r := nLocals) (v := nBytes) (hp := st.hp) hD (Nat.lt_add_of_pos_right (by decide)) rfl rfl
  obtain ⟨stB, hstB, hSfB, hBkB, hHpBB, hBFp, hBHp, hBSteps, hBs1, hBReg, hBTag, hBLen, hBPres⟩ :=
    detRun_emitAllocHdr_wrap (tag := 3) (lenReg := nLocals) (ptrReg := nLocals + 1) (lo := lo) (st0 := st) (st := stA)
      (Nat.lt_add_of_pos_right (by decide)) (add_lt_add_const (by decide)) (add_pos_ne (by decide)) (fits_of_lt_pow32 hw (by decide)) hD hLo rfl rfl hAs0 hHpN hOk.hFitMax
  have hBD : stB.fp + nLocals + 8 ≤ lo := hBFp ▸ hD
  have hRB : ∀ r < nLocals + 8, stB.fp + r ≤ maxAddr := fun r hr => hBFp ▸ hR r hr
  let stC1 := detStep1 stB (.const (nLocals + 2) 0); let stC2 := detStep1 stC1 (.const (nLocals + 3) 1)
  let stC3 := detStep1 stC2 (.const (nLocals + 4) 255); let st1 := detStep1 stC3 (.mov (nLocals + 5) (nLocals + 1))
  obtain ⟨hC1s2, hC1Ne, hC1H, hC1P⟩ := step_reg_write (st := stB) (st' := stC1) (r := nLocals + 2) (v := 0) (hp := st.hp) hBD (add_lt_add_const (by decide)) rfl rfl
  obtain ⟨hC2s3, hC2Ne, hC2H, hC2P⟩ := step_reg_write (st := stC1) (st' := stC2) (r := nLocals + 3) (v := 1) (hp := st.hp) hBD (add_lt_add_const (by decide)) rfl rfl
  obtain ⟨hC3s4, hC3Ne, hC3H, hC3P⟩ := step_reg_write (st := stC2) (st' := stC3) (r := nLocals + 4) (v := 255) (hp := st.hp) hBD (add_lt_add_const (by decide)) rfl rfl
  obtain ⟨h1s5, h1Ne, h1H, h1P⟩ := step_reg_write (st := stC3) (st' := st1) (r := nLocals + 5) (v := st.hp) (hp := st.hp) hBD (add_lt_add_const (by decide)) rfl
    (by dsimp [st1, detStep1, VMState.setReg]; rw [hC3Ne _ (add_ne_add_of_ne (by decide)), hC2Ne _ (add_ne_add_of_ne (by decide)), hC1Ne _ (add_ne_add_of_ne (by decide)), hBs1])
  have hSfPre : detRunSafe w maxAddr preCode st := by
    simp only [preCode, detRunSafe_append, detRun_append]; rw [show detRun [.const nLocals nBytes] st = stA from rfl, ← hstB]
    exact ⟨⟨⟨⟨hFitN, hR _ (Nat.lt_add_of_pos_right (by decide))⟩, trivial⟩, hSfB⟩,
      ⟨fits_of_lt_pow32 hw (by decide), hRB _ (add_lt_add_const (by decide))⟩, ⟨fits_of_lt_pow32 hw (by decide), hRB _ (add_lt_add_const (by decide))⟩,
      ⟨fits_of_lt_pow32 hw (by decide), hRB _ (add_lt_add_const (by decide))⟩, ⟨hRB _ (add_lt_add_const (by decide)), hRB _ (add_lt_add_const (by decide))⟩, trivial⟩
  obtain ⟨hFn1, hPC1, r01⟩ := DetReach.of_detRun (W := W) (maxAnsWords := maxAnsWords) preCode st hOk.hFn (by rw [hOk.hPC]; exact hCPre) hSfPre hOk.hCS
  have hRunPre : detRun preCode st = st1 := by simp only [preCode, detRun_append]; rw [show detRun [.const nLocals nBytes] st = stA from rfl, ← hstB]; rfl
  rw [hRunPre] at hFn1 hPC1 r01
  let Inv : Nat → List UInt8 → VMState → Prop := fun rem pfx s =>
    s.curFn = fnId ∧ s.pc = basePC + 11 ∧ s.fp = st.fp ∧ s.hp = st.hp + (2 + nBytes) ∧
    s.callStack = st.callStack ∧ s.bank0 = st.bank0 ∧ s.bulkWords = st.bulkWords ∧ s.queries = st.queries ∧
    st.steps ≤ s.steps ∧ s.steps - st.steps = 11 + 6 * pfx.length ∧ pfx.length + rem = nBytes ∧
    s.reg nLocals = nBytes ∧ s.reg (nLocals + 1) = st.hp ∧ s.reg (nLocals + 2) = pfx.length ∧
    s.reg (nLocals + 3) = 1 ∧ s.reg (nLocals + 4) = 255 ∧ s.reg (nLocals + 5) = st.hp + pfx.length ∧
    s.mem st.hp = 3 ∧ s.mem (st.hp + 1) = nBytes ∧ (∀ i < nLocals, s.reg i = st.reg i) ∧
    RegionPreserved st.fp lo st.hp st.mem s.mem ∧ (∀ j (hj : j < pfx.length), s.mem (st.hp + 2 + j) = pfx[j].toNat)
  have hLoop : ∀ rem pfx (s : VMState), Inv rem pfx s →
      ∃ j : OracleComp (unifSpec + W) (Option (VMState × FEnv × FCost)),
        Option.map Prod.snd <$> j =
          ((sampleBytes (W := W) rem) >>= fun bs => pure (some (Function.update env d (.bytes (pfx ++ bs)), { steps := nBytes + 1, heap := 2 + nBytes }))) ∧
        none ∉ support j ∧
        (∀ st' env' c', some (st', env', c') ∈ support j →
          st'.steps = s.steps + (6 * rem + 3) ∧
          costLe c' budget ∧ FunPost w fnId (basePC + 19) nLocals lo maxAddr stepMult 0 st st' env' c') ∧
        (∀ fuel, 6 * rem + 3 ≤ fuel →
          vmRun (W := W) w prog fuel s =
            j >>= fun | none => pure none | some (st', _, _) => vmRun (W := W) w prog (fuel - (st'.steps - s.steps)) st') ∧
        (∀ (EndOk : VMResult → Prop) (fuel : Nat),
          (∀ st' env' c', some (st', env', c') ∈ support j → st'.steps - s.steps ≤ fuel →
            RunSafeOn (W := W) w prog (LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords)
              EndOk (fuel - (st'.steps - s.steps)) st') →
          RunSafeOn (W := W) w prog (LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords) EndOk fuel s) := by
    intro rem; induction rem with
    | zero =>
        intro pfx s hI
        obtain ⟨hsFn, hsPC, hsFp, hsHp, hsCS, hsb0, hsBk, hsQ, hStLo, hStDiff, hLen, hs0, hs1, hs2, hs3, hs4, hs5, hsTag, hsLen, hsLoc, hsPres, hsData⟩ := hI
        have hPfxLen : pfx.length = nBytes := by simpa only [Nat.add_zero] using hLen
        have hRs : ∀ r < nLocals + 8, s.fp + r ≤ maxAddr := fun r hr => hsFp ▸ hR r hr
        have r0 := DetReach.step_brLt (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := s)
          (by rw [hsFn, hsPC]; exact hFBr) (by rw [hsCS]; exact hOk.hCS) (hRs _ (add_lt_add_const (by decide))) (hRs _ (Nat.lt_add_of_pos_right (by decide)))
        simp only [hs2, hs0, hPfxLen, Nat.lt_irrefl, ↓reduceIte, hsPC] at r0
        let sEx0 := { s with pc := basePC + 12, steps := s.steps + 1 }
        have r1 := DetReach.step_jmp (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := sEx0)
          (by dsimp [sEx0]; rw [hsFn]; exact hFEx) (hRs 0 (Nat.zero_lt_succ _)) (by change s.callStack.length ≤ maxCallDepth; rw [hsCS]; exact hOk.hCS)
        have hExPC : basePC + 11 + stmtCodeLen (.seq (.rand (nLocals + 6) (nLocals + 4)) (straightStmt tailCode)) + 3 = basePC + 18 := by
          simp [tailCode, straightStmt, seqList, instrToStmt, stmtCodeLen]
        rw [hExPC] at r1
        let sEx := { sEx0 with pc := basePC + 18, steps := sEx0.steps + 1 }
        have hReprS : ReprFVal w s.mem lo (st.hp + (2 + nBytes)) st.hp (.bytes (pfx ++ [])) := by
          rw [List.append_nil]; exact .bytes hLo (by rw [hPfxLen]; exact Nat.le_of_eq (Nat.add_assoc ..)) hsTag (by rw [hPfxLen]; exact hsLen) (by rw [hPfxLen]; exact hFitN) hsData
        obtain ⟨hSfPost, hFinHp, hFinPres, hFinFrame⟩ := step_finish_mov (st := sEx) hd (add_lt_add_const (by decide)) hD hLo (Nat.le_add_right _ _) hHpN hOk.hFrame hsFp hsHp hs1 hsLoc hsPres hReprS
        have r2 := DetReach.step_one (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := sEx) (ins := .mov d (nLocals + 1))
          (by dsimp [sEx, sEx0]; rw [hsFn]; exact hCPost) hSfPost (by change s.callStack.length ≤ maxCallDepth; rw [hsCS]; exact hOk.hCS)
        let sFin := detStep1 sEx (.mov d (nLocals + 1))
        have rAll := (r0.trans r1).trans r2
        refine ⟨pure (some (sFin, Function.update env d (.bytes (pfx ++ [])), { steps := nBytes + 1, heap := 2 + nBytes })),
          by simp [sampleBytes], (fun hm => by have h := eq_of_mem_support_pure _ hm; cases h), fun st' env' c' hm => ?_,
          fun fuel hFuel => by simp only [pure_bind]; exact rAll.exec fuel hFuel,
          fun EndOk fuel hCont => rAll.safe EndOk fuel fun hLe => hCont sFin _ _ ((mem_support_pure_iff _ _).mpr rfl) hLe⟩
        rcases Prod.mk.inj (Option.some.inj (eq_of_mem_support_pure _ hm)) with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        have hBkF : sFin.bulkWords = s.bulkWords := rfl; have hQF : sFin.queries = s.queries := rfl
        have hMulB : 14 * (nBytes + 1) ≤ stepMult * (nBytes + 1) := Nat.mul_le_mul_right _ hMult
        exact ⟨rfl, hCle, ⟨hsFn, rfl, hsFp, hsCS, hsb0, Nat.le_trans hStLo (Nat.le_add_right _ 3),
          rand_fin_steps hStLo (hPfxLen ▸ hStDiff) hMulB,
          by rw [hBkF, hsBk], by rw [hBkF, hsBk, Nat.sub_self],
          by rw [hQF, hsQ], by rw [hQF, hsQ, Nat.sub_self],
          by change st.hp ≤ (detStep1 sEx (.mov d (nLocals + 1))).hp; rw [hFinHp]; exact Nat.le_add_right _ _,
          by change (detStep1 sEx (.mov d (nLocals + 1))).hp - st.hp ≤ 2 + nBytes; rw [hFinHp, Nat.add_sub_cancel_left],
          by rw [hFinHp]; exact hHpN, hFinPres, by rw [show sFin.fp = st.fp from hsFp, hFinHp]; exact hFinFrame⟩⟩
    | succ rem ih =>
        intro pfx s hI
        obtain ⟨hsFn, hsPC, hsFp, hsHp, hsCS, hsb0, hsBk, hsQ, hStLo, hStDiff, hLen, hs0, hs1, hs2, hs3, hs4, hs5, hsTag, hsLen, hsLoc, hsPres, hsData⟩ := hI
        have hPfxLt : pfx.length < nBytes := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos rem)) (Nat.le_of_eq hLen)
        have hRs : ∀ r < nLocals + 8, s.fp + r ≤ maxAddr := fun r hr => hsFp ▸ hR r hr
        have r0 := DetReach.step_brLt (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := s)
          (by rw [hsFn, hsPC]; exact hFBr) (by rw [hsCS]; exact hOk.hCS) (hRs _ (add_lt_add_const (by decide))) (hRs _ (Nat.lt_add_of_pos_right (by decide)))
        simp only [hs2, hs0, hPfxLt, ↓reduceIte] at r0
        let sR := { s with pc := basePC + 13, steps := s.steps + 1 }
        have hStepR : vmStep (W := W) w prog sR =
            (query (spec := unifSpec + W) (.inl 255) : OracleComp (unifSpec + W) (Fin 256)) >>= fun v =>
              pure (some (.running { sR.setReg (nLocals + 6) v.val with pc := basePC + 14, steps := sR.steps + 1 })) :=
          vmStep_rand_eq (by dsimp [sR]; rw [hsFn]; exact hFRand) hs4
        have hSafeR : LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords sR (.rand (nLocals + 6) (nLocals + 4)) :=
          ⟨hRs 0 (Nat.zero_lt_succ _), by change s.callStack.length ≤ maxCallDepth; rw [hsCS]; exact hOk.hCS,
           hRs _ (add_lt_add_const (by decide)), hRs _ (add_lt_add_const (by decide)),
           by change Fits w (s.reg (nLocals + 4)); rw [hs4]; exact fits_of_lt_pow32 hw (by decide)⟩
        have hNextStep : ∀ v : Fin 256,
            let sA := { sR.setReg (nLocals + 6) v.val with pc := basePC + 14, steps := sR.steps + 1 }
            let sB := detRun tailCode sA
            let sNext := { sB with pc := basePC + 11, steps := sB.steps + 1 }
            DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords sA sNext 4 0 0 ∧ Inv rem (pfx ++ [UInt8.ofNat v.val]) sNext := by
          intro v
          let sA := { sR.setReg (nLocals + 6) v.val with pc := basePC + 14, steps := sR.steps + 1 }
          let sT1 := detStep1 sA (.store (nLocals + 5) 2 (nLocals + 6))
          let sT2 := detStep1 sT1 (.bin .add (nLocals + 2) (nLocals + 2) (nLocals + 3))
          let sB := detStep1 sT2 (.bin .add (nLocals + 5) (nLocals + 5) (nLocals + 3))
          have hsD : s.fp + nLocals + 8 ≤ lo := hsFp ▸ hD
          obtain ⟨hAs6, hANe, hAH, hAP⟩ := step_reg_write (st := s) (st' := sA) (r := nLocals + 6) (v := v.val) (hp := st.hp) hsD (add_lt_add_const (by decide)) rfl rfl
          obtain ⟨h1Wr, h1Ne, h1Reg, h1P⟩ := step_mem_write (st := sA) (st' := sT1) (addr := st.hp + 2 + pfx.length) (v := v.val) (hp0 := st.hp) hsD hLo (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _)) rfl
            (by dsimp [sT1, detStep1, VMState.writeMem]; rw [hANe _ (add_ne_add_of_ne (by decide)), hs5, hAs6, show st.hp + pfx.length + 2 = st.hp + 2 + pfx.length by rw [Nat.add_right_comm]])
          obtain ⟨h2s2, h2Ne, h2H, h2P⟩ := step_reg_write (st := sT1) (st' := sT2) (r := nLocals + 2) (v := pfx.length + 1) (hp := st.hp) hsD (add_lt_add_const (by decide)) rfl
            (by dsimp [sT2, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h1Reg _ (add_lt_add_const (by decide)), hANe _ (add_ne_add_of_ne (by decide)), hs2, h1Reg _ (add_lt_add_const (by decide)), hANe _ (add_ne_add_of_ne (by decide)), hs3])
          obtain ⟨hBs5, hBNe, hBH, hBP⟩ := step_reg_write (st := sT2) (st' := sB) (r := nLocals + 5) (v := st.hp + (pfx.length + 1)) (hp := st.hp) hsD (add_lt_add_const (by decide)) rfl
            (by dsimp [sB, detStep1, VMState.setReg, RAMBinOp.eval]; rw [h2Ne _ (add_ne_add_of_ne (by decide)), h1Reg _ (add_lt_add_const (by decide)), hANe _ (add_ne_add_of_ne (by decide)), hs5, h2Ne _ (add_ne_add_of_ne (by decide)), h1Reg _ (add_lt_add_const (by decide)), hANe _ (add_ne_add_of_ne (by decide)), hs3]; rfl)
          have hSfT : detRunSafe w maxAddr tailCode sA :=
            ⟨⟨hRs _ (add_lt_add_const (by decide)), hRs _ (add_lt_add_const (by decide)), by rw [hANe _ (add_ne_add_of_ne (by decide)), hs5, Nat.add_right_comm]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hPfxLt) _) (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc ..)) hHpN)⟩,
             ⟨hRs _ (add_lt_add_const (by decide)), hRs _ (add_lt_add_const (by decide)), hRs _ (add_lt_add_const (by decide)),
               fits_of_le (by rw [RAMBinOp.eval, h1Reg _ (add_lt_add_const (by decide)), hANe _ (add_ne_add_of_ne (by decide)), hs2, h1Reg _ (add_lt_add_const (by decide)), hANe _ (add_ne_add_of_ne (by decide)), hs3]; exact Nat.le_trans hPfxLt (Nat.le_trans (Nat.le_add_left nBytes 2) (Nat.le_trans (Nat.le_add_left _ st.hp) hHpN))) hOk.hFitMax⟩,
             ⟨hRs _ (add_lt_add_const (by decide)), hRs _ (add_lt_add_const (by decide)), hRs _ (add_lt_add_const (by decide)),
               fits_of_le (by rw [RAMBinOp.eval, h2Ne _ (add_ne_add_of_ne (by decide)), h1Reg _ (add_lt_add_const (by decide)), hANe _ (add_ne_add_of_ne (by decide)), hs5, h2Ne _ (add_ne_add_of_ne (by decide)), h1Reg _ (add_lt_add_const (by decide)), hANe _ (add_ne_add_of_ne (by decide)), hs3, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hPfxLt (Nat.le_add_left nBytes 2)) _) hHpN) hOk.hFitMax⟩, trivial⟩
          obtain ⟨hFnB, hPCB, rT⟩ := DetReach.of_detRun (W := W) (maxAnsWords := maxAnsWords) tailCode sA hsFn hCTail hSfT (by change s.callStack.length ≤ maxCallDepth; rw [hsCS]; exact hOk.hCS)
          have hRunT : detRun tailCode sA = sB := rfl
          rw [hRunT] at hFnB hPCB rT
          have rBk := DetReach.step_jmp (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := sB)
            (by rw [hFnB, show sB.pc = basePC + 17 by rw [hPCB]; rfl]; exact hFBk)
            (hRs 0 (Nat.zero_lt_succ _)) (by rw [rT.hcs]; change s.callStack.length ≤ maxCallDepth; rw [hsCS]; exact hOk.hCS)
          have hBR : ∀ r < nLocals + 2, sB.reg r = s.reg r := fun r hr =>
            (hBNe r (Nat.ne_of_lt (Nat.lt_trans hr (add_lt_add_const (by decide))))).trans ((h2Ne r (Nat.ne_of_lt hr)).trans ((h1Reg r (Nat.lt_trans hr (add_lt_add_const (by decide)))).trans (hANe r (Nat.ne_of_lt (Nat.lt_trans hr (add_lt_add_const (by decide)))))))
          refine ⟨(rT.trans rBk).mono (by simp [tailCode]) (by simp [tailCode, detRunBulk, detBulk1]) (by simp [tailCode, detRunHeap, detHeap1]), ?_⟩
          change Inv rem (pfx ++ [UInt8.ofNat v.val]) { sB with pc := basePC + 11, steps := sB.steps + 1 }
          exact ⟨hFnB, rfl, hsFp, hsHp, by change sB.callStack = st.callStack; rw [rT.hcs]; exact hsCS, hsb0, hsBk, hsQ, Nat.le_trans hStLo (Nat.le_add_right _ 6),
             by simp only [List.length_append, List.length_singleton]; change s.steps + 6 - st.steps = _; rw [Nat.add_comm s.steps 6, Nat.add_sub_assoc hStLo, hStDiff, Nat.add_comm 6, Nat.add_assoc, Nat.mul_succ],
             by simp only [List.length_append, List.length_singleton]; rw [Nat.add_assoc, Nat.add_comm 1 rem]; exact hLen,
             (hBR nLocals (Nat.lt_add_of_pos_right (by decide))).trans hs0, (hBR (nLocals + 1) (add_lt_add_const (by decide))).trans hs1,
             by change sB.reg (nLocals + 2) = _; rw [hBNe _ (add_ne_add_of_ne (by decide)), h2s2, List.length_append, List.length_singleton],
             (hBNe _ (add_ne_add_of_ne (by decide))).trans ((h2Ne _ (add_ne_add_of_ne (by decide))).trans ((h1Reg _ (add_lt_add_const (by decide))).trans ((hANe _ (add_ne_add_of_ne (by decide))).trans hs3))),
             (hBNe _ (add_ne_add_of_ne (by decide))).trans ((h2Ne _ (add_ne_add_of_ne (by decide))).trans ((h1Reg _ (add_lt_add_const (by decide))).trans ((hANe _ (add_ne_add_of_ne (by decide))).trans hs4))),
             by change sB.reg (nLocals + 5) = _; rw [hBs5, List.length_append, List.length_singleton],
             by rw [hBH _ hLo, h2H _ hLo, h1Ne _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (Nat.le_add_right _ _))), hAH _ hLo, hsTag],
             by rw [hBH _ (le_add_of_le hLo), h2H _ (le_add_of_le hLo), h1Ne _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le (add_lt_add_const (by decide)) (Nat.le_add_right _ _))), hAH _ (le_add_of_le hLo), hsLen],
             fun i hi => (hBR i (lt_add_of_lt hi)).trans (hsLoc i hi),
             (((hsPres.trans (Nat.le_refl _) (by rw [← hsFp]; exact hAP)).trans (Nat.le_refl _) (by rw [← hsFp]; exact h1P)).trans (Nat.le_refl _) (by rw [← hsFp]; exact h2P)).trans (Nat.le_refl _) (by rw [← hsFp]; exact hBP),
             fun j hj => by
               simp only [List.length_append, List.length_singleton] at hj
               rw [hBH _ (le_of_le_add_add hLo), h2H _ (le_of_le_add_add hLo)]
               by_cases hlt : j < pfx.length
               · rw [List.getElem_append_left hlt, h1Ne _ (add_ne_add_of_ne (Nat.ne_of_lt hlt)), hAH _ (le_of_le_add_add hLo)]; exact hsData j hlt
               · have hEq : j = pfx.length := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hlt)
                 subst hEq
                 have hIdx : (pfx ++ [UInt8.ofNat v.val])[pfx.length]'(by simp) = UInt8.ofNat v.val := by simp
                 rw [hIdx, h1Wr, uint8_ofNat_toNat_of_lt v.isLt]⟩
        have hSub : ∀ v : Fin 256, ∃ jv, _ := fun v => ih (pfx ++ [UInt8.ofNat v.val]) _ (hNextStep v).2
        choose jv hProjv hNov hPostv hExecv hSafev using hSub
        let jAll : OracleComp (unifSpec + W) (Option (VMState × FEnv × FCost)) :=
          (query (spec := unifSpec + W) (.inl 255) : OracleComp (unifSpec + W) (Fin 256)) >>= jv
        refine ⟨jAll, ?_, fun hm => by obtain ⟨v, _, hv⟩ := mem_support_bind_peel _ _ hm; exact hNov v hv,
          fun st' env' c' hm => by
            obtain ⟨v, _, hv⟩ := mem_support_bind_peel _ _ hm
            obtain ⟨hStv, hCv, hPv⟩ := hPostv v st' env' c' hv
            exact ⟨by change st'.steps = s.steps + 6 + (6 * rem + 3) at hStv; rw [hStv, Nat.mul_succ, Nat.add_assoc, ← Nat.add_assoc 6, Nat.add_comm 6], hCv, hPv⟩, ?_, ?_⟩
        · simp only [jAll, sampleBytes, map_bind, bind_assoc]; congr 1; funext v
          rw [hProjv v]; simp only [pure_bind, List.append_assoc, List.singleton_append]
        · intro fuel hFuel
          have hGe2 : 2 ≤ fuel := Nat.le_trans (Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_add_left 3 _)) hFuel
          obtain ⟨m2, rfl⟩ : ∃ m2, fuel = m2 + 2 := ⟨fuel - 2, (Nat.sub_add_cancel hGe2).symm⟩
          have hBrStep : vmStep (W := W) w prog s = pure (some (.running sR)) := by
            simp only [vmStep, hsFn, hsPC, hFBr, hs2, hs0, hPfxLt, ↓reduceIte, sR]
          rw [show m2 + 2 = (m2 + 1) + 1 from rfl, vmRun_succ, hBrStep, pure_bind]; dsimp only
          rw [vmRun_succ, hStepR, bind_assoc]
          simp only [jAll, bind_assoc]
          congr 1; funext v; simp only [pure_bind]
          rw [(hNextStep v).1.exec m2 (rand_fuel_ge4 hFuel)]
          have hStepA : (detRun tailCode { sR.setReg (nLocals + 6) v.val with pc := basePC + 14, steps := sR.steps + 1 }).steps + 1 - (sR.steps + 1) = 4 := by
            change s.steps + 6 - (s.steps + 2) = 4; rw [show s.steps + 6 = (s.steps + 2) + 4 from (Nat.add_assoc s.steps 2 4).symm, Nat.add_sub_cancel_left]
          rw [hStepA, hExecv v (m2 - 4) (rand_fuel_rem hFuel)]
          refine bind_congr_of_forall_mem_support (jv v) fun r hr => ?_
          cases r with
          | none => rfl
          | some p =>
              rcases p with ⟨st', env', c'⟩
              obtain ⟨hSt', _, _⟩ := hPostv v st' env' c' hr
              have hSt'1 : st'.steps = s.steps + 6 + (6 * rem + 3) := hSt'
              change vmRun (W := W) w prog (m2 - 4 - (st'.steps - (s.steps + 6))) st' = vmRun (W := W) w prog (m2 + 2 - (st'.steps - s.steps)) st'
              rw [show m2 - 4 - (st'.steps - (s.steps + 6)) = m2 + 2 - (st'.steps - s.steps) by
                rw [hSt'1, Nat.add_sub_cancel_left, Nat.add_assoc, Nat.add_sub_cancel_left]; exact sub_4_eq_add_2_sub_6 m2 (6 * rem + 3)]
        · intro EndOk fuel hCont
          refine r0.safe EndOk fuel fun hLe0 => ?_
          have hStepR1 : sR.steps - s.steps = 1 := Nat.add_sub_cancel_left s.steps 1
          rw [hStepR1] at hLe0 ⊢
          cases hF : fuel - 1 with
          | zero => trivial
          | succ f1 =>
              exact ⟨.rand (nLocals + 6) (nLocals + 4), by dsimp [sR]; rw [hsFn]; exact hFRand, hSafeR, fun r? hr? => by
                rw [hStepR] at hr?; obtain ⟨v, _, hv⟩ := mem_support_bind_peel _ _ hr?
                rw [eq_of_mem_support_pure _ hv]; dsimp only
                refine (hNextStep v).1.safe EndOk f1 fun hLe1 => ?_
                have hStepA : (detRun tailCode { sR.setReg (nLocals + 6) v.val with pc := basePC + 14, steps := sR.steps + 1 }).steps + 1 - (sR.steps + 1) = 4 := by
                  change s.steps + 6 - (s.steps + 2) = 4; rw [show s.steps + 6 = (s.steps + 2) + 4 from (Nat.add_assoc s.steps 2 4).symm, Nat.add_sub_cancel_left]
                rw [hStepA] at hLe1 ⊢
                exact hSafev v EndOk (f1 - 4) fun st' env' c' hm hLe2 => by
                  obtain ⟨hSt', _, _⟩ := hPostv v st' env' c' hm
                  have hSt'1 : st'.steps = s.steps + 6 + (6 * rem + 3) := hSt'
                  have hLeAll : st'.steps - s.steps ≤ fuel := by
                    rw [hSt'1, Nat.add_assoc, Nat.add_sub_cancel_left]
                    have hLe2' : 6 * rem + 3 ≤ f1 - 4 := by change st'.steps - (s.steps + 6) ≤ f1 - 4 at hLe2; rwa [hSt'1, Nat.add_sub_cancel_left] at hLe2
                    exact le_fuel_of_sub_4_le hF hLe1 hLe2'
                  have hEqF : f1 - 4 - (st'.steps - (s.steps + 6)) = fuel - (st'.steps - s.steps) := by
                    rw [hSt'1, Nat.add_sub_cancel_left, Nat.add_assoc, Nat.add_sub_cancel_left]
                    exact sub_4_eq_succ_add_1_sub_6 hF
                  have hc := hCont st' env' c' ((mem_support_bind_iff _ _ _).mpr ⟨v, mem_support_query _ v, hm⟩) hLeAll
                  change RunSafeOn (W := W) w prog (LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords) EndOk (f1 - 4 - (st'.steps - (s.steps + 6))) st'
                  rwa [hEqF]⟩
  have hSt1 : st1.steps = st.steps + 11 := by change stB.steps + 4 = st.steps + 11; rw [hBSteps]; rfl
  have h11Diff : st1.steps - st.steps = 11 := by rw [hSt1, Nat.add_sub_cancel_left]
  have hInv1 : Inv nBytes [] st1 :=
    ⟨hFn1, by simp [preCode, emitAllocHdrCode, hOk.hPC] at hPC1; exact hPC1, hBFp, hBHp, r01.hcs, r01.hb0,
     by have hBk0 : detRunBulk preCode st = 0 := by simp only [preCode, detRunBulk_append, detRun_append]; rw [show detRun [.const nLocals nBytes] st = stA from rfl, ← hstB, hBkB]; rfl
        have hHi := r01.hBkHi; rw [hBk0] at hHi
        exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hHi)) r01.hBkLo,
     r01.hQ, r01.hStLo, by rw [h11Diff]; rfl, Nat.zero_add nBytes,
     (h1Ne _ (ne_add_pos (by decide))).trans ((hC3Ne _ (ne_add_pos (by decide))).trans ((hC2Ne _ (ne_add_pos (by decide))).trans ((hC1Ne _ (ne_add_pos (by decide))).trans ((hBReg _ (Nat.lt_add_of_pos_right (by decide)) (ne_add_pos (by decide))).trans hAs0)))),
     (h1Ne _ (add_ne_add_of_ne (by decide))).trans ((hC3Ne _ (add_ne_add_of_ne (by decide))).trans ((hC2Ne _ (add_ne_add_of_ne (by decide))).trans ((hC1Ne _ (add_ne_add_of_ne (by decide))).trans hBs1))),
     (h1Ne _ (add_ne_add_of_ne (by decide))).trans ((hC3Ne _ (add_ne_add_of_ne (by decide))).trans ((hC2Ne _ (add_ne_add_of_ne (by decide))).trans hC1s2)),
     (h1Ne _ (add_ne_add_of_ne (by decide))).trans ((hC3Ne _ (add_ne_add_of_ne (by decide))).trans hC2s3),
     (h1Ne _ (add_ne_add_of_ne (by decide))).trans hC3s4, by rw [h1s5]; rfl,
     by rw [h1H _ hLo, hC3H _ hLo, hC2H _ hLo, hC1H _ hLo, hBTag],
     by rw [h1H _ (le_add_of_le hLo), hC3H _ (le_add_of_le hLo), hC2H _ (le_add_of_le hLo), hC1H _ (le_add_of_le hLo), hBLen],
     fun i hi => (h1Ne i (ne_add_of_lt hi)).trans ((hC3Ne i (ne_add_of_lt hi)).trans ((hC2Ne i (ne_add_of_lt hi)).trans ((hC1Ne i (ne_add_of_lt hi)).trans ((hBReg i (lt_add_of_lt hi) (ne_add_of_lt hi)).trans (hANe i (Nat.ne_of_lt hi)))))),
     (((((hAPres.trans (Nat.le_refl _) hBPres).trans (Nat.le_refl _) (by rw [← hBFp]; exact hC1P)).trans (Nat.le_refl _) (by rw [← hBFp]; exact hC2P)).trans (Nat.le_refl _) (by rw [← hBFp]; exact hC3P)).trans (Nat.le_refl _) (by rw [← hBFp]; exact h1P)),
     fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
  obtain ⟨j, hProj, hNo, hPost, hExec, hSafe⟩ := hLoop nBytes [] st1 hInv1
  refine ⟨⟨j, by simpa only [List.nil_append] using hProj, hNo,
    fun st' env' c' hm => by obtain ⟨_, hC, hP⟩ := hPost st' env' c' hm; exact ⟨hC, by simpa [stmtCodeLen_compileRandBytes] using hP⟩,
    fun fuel hFuel => by
      have hMul : 14 * (nBytes + 1) ≤ stepMult * budget.steps :=
        Nat.le_trans (Nat.mul_le_mul_right _ hMult) (Nat.mul_le_mul_left stepMult hCle.1)
      have hPreLen : preCode.length = 11 := by simp [preCode, emitAllocHdrCode]
      obtain ⟨hGe11, hRemFuel⟩ := rand_pre_fuel hMul hFuel
      rw [r01.exec fuel (by rw [hPreLen]; exact hGe11), h11Diff, hExec (fuel - 11) hRemFuel]
      refine bind_congr_of_forall_mem_support j fun r hr => ?_
      cases r with
      | none => rfl
      | some p =>
          rcases p with ⟨st', env', c'⟩
          obtain ⟨hSt', _, _⟩ := hPost st' env' c' hr
          dsimp only
          rw [show fuel - 11 - (st'.steps - st1.steps) = fuel - (st'.steps - st.steps) by
            rw [hSt', Nat.add_sub_cancel_left, hSt1, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_sub]],
    fun EndOk fuel hCont => r01.safe EndOk fuel fun hLe0 => by
      rw [h11Diff] at hLe0 ⊢
      exact hSafe EndOk (fuel - 11) fun st' env' c' hm hLe1 => by
        obtain ⟨hSt', _, _⟩ := hPost st' env' c' hm
        have hLeAll : st'.steps - st.steps ≤ fuel := by
          rw [hSt', hSt1, Nat.add_assoc, Nat.add_sub_cancel_left]
          rw [hSt', Nat.add_sub_cancel_left] at hLe1
          have := Nat.add_le_add_left hLe1 11
          rwa [Nat.add_sub_of_le hLe0] at this
        have hEqF : fuel - 11 - (st'.steps - st1.steps) = fuel - (st'.steps - st.steps) := by
          rw [hSt', Nat.add_sub_cancel_left, hSt1, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_sub]
        rw [hEqF]; exact hCont st' env' c' hm hLeAll⟩⟩

/-! ## 5. Unified Pure Atomic Statement Dispatcher (All 27 Pure Atomic `FStmt`s) -/

@[expose] def isPureAtom (w nLocals : Nat) : FStmt → Prop
  | .mkTuple (d : Nat) args => d < nLocals ∧ (∀ a ∈ args, (a : Nat) < nLocals) ∧ Fits w args.length
  | .setField (d : Nat) (s : Nat) idx (v : Nat) => d < nLocals ∧ s < nLocals ∧ v < nLocals ∧ Fits w idx
  | .constZeroBytes (d : Nat) (lv : Nat) | .bytesLen (d : Nat) (lv : Nat) | .bytesOfByte (d : Nat) (lv : Nat) =>
      d < nLocals ∧ lv < nLocals
  | .constBytesLit (d : Nat) bs => d < nLocals ∧ Fits w bs.length
  | .bytesEq (d : Nat) (a : Nat) (b : Nat) | .bytesLt (d : Nat) (a : Nat) (b : Nat)
  | .bytesConcat (d : Nat) (a : Nat) (b : Nat) | .bytesXor (d : Nat) (a : Nat) (b : Nat)
  | .bytesAt (d : Nat) (a : Nat) (b : Nat) => d < nLocals ∧ a < nLocals ∧ b < nLocals
  | .bytesSlice (d : Nat) (s : Nat) (o : Nat) (l : Nat) => d < nLocals ∧ s < nLocals ∧ o < nLocals ∧ l < nLocals
  | s => isCoreScalarAtom w nLocals s

@[expose] def compilePureAtom (nLocals : Nat) : FStmt → Stmt
  | .mkTuple d args => compileMkTuple nLocals d args
  | .setField d s idx v => compileSetField nLocals d s idx v
  | .constZeroBytes d lv => compileConstZeroBytes nLocals d lv
  | .constBytesLit d bs => compileConstBytesLit nLocals d bs
  | .bytesLen d s => compileBytesLen nLocals d s
  | .bytesEq d a b => compileBytesEq nLocals d a b
  | .bytesLt d a b => compileBytesLt nLocals d a b
  | .bytesConcat d a b => compileBytesConcat nLocals d a b
  | .bytesSlice d s o l => compileBytesSlice nLocals d s o l
  | .bytesXor d a b => compileBytesXor nLocals d a b
  | .bytesAt d s idx => compileBytesAt nLocals d s idx
  | .bytesOfByte d bv => compileBytesOfByte nLocals d bv
  | s => compileCoreScalarOp nLocals s

theorem stmtCodeLen_compilePureAtom (nLocals : Nat) (s : FStmt) :
    stmtCodeLen (compilePureAtom nLocals s) ≤
      match s with
      | .mkTuple _ args => 10 + 2 * args.length
      | .constBytesLit _ bs => 10 + 3 * bs.length
      | _ => 24 := by
  cases s with
  | mkTuple d args => rw [compilePureAtom, stmtCodeLen_compileMkTuple]
  | setField d s idx v => rw [compilePureAtom, stmtCodeLen_compileSetField]; dsimp only; decide
  | constZeroBytes d lv => rw [compilePureAtom, stmtCodeLen_compileConstZeroBytes]; dsimp only; decide
  | constBytesLit d bs => rw [compilePureAtom, stmtCodeLen_compileConstBytesLit]
  | bytesLen d s => rw [compilePureAtom, stmtCodeLen_compileBytesLen]; dsimp only; decide
  | bytesEq d a b => rw [compilePureAtom, stmtCodeLen_compileBytesEq]; dsimp only; decide
  | bytesLt d a b => rw [compilePureAtom, stmtCodeLen_compileBytesLt]; dsimp only; decide
  | bytesConcat d a b => rw [compilePureAtom, stmtCodeLen_compileBytesConcat]; dsimp only; decide
  | bytesSlice d s o l => rw [compilePureAtom, stmtCodeLen_compileBytesSlice]; dsimp only; decide
  | bytesXor d a b => rw [compilePureAtom, stmtCodeLen_compileBytesXor]
  | bytesAt d s idx => rw [compilePureAtom, stmtCodeLen_compileBytesAt]; dsimp only; decide
  | bytesOfByte d bv => rw [compilePureAtom, stmtCodeLen_compileBytesOfByte]; dsimp only; decide
  | _ => dsimp only [compilePureAtom]; exact Nat.le_trans (stmtCodeLen_compileCoreScalarOp nLocals _) (by decide)

theorem funTriple_pureAtom {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult : Nat}
    {prog : VMProg} {s : FStmt} (hw : 64 ≤ w) (hMult : 24 ≤ stepMult) (hLoc : nLocals + 8 < 2 ^ 32)
    (hAtom : isPureAtom w nLocals s) (hPCFit : Fits w (basePC + stmtCodeLen (compilePureAtom nLocals s))) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (compilePureAtom nLocals s) (fun env => pure (evalPureAtom s env)) (PureAtomPre w nLocals s) := by
  have hM7  : 7  ≤ stepMult := Nat.le_trans (by decide) hMult
  have hM9  : 9  ≤ stepMult := Nat.le_trans (by decide) hMult
  have hM10 : 10 ≤ stepMult := Nat.le_trans (by decide) hMult
  have hM12 : 12 ≤ stepMult := Nat.le_trans (by decide) hMult
  have hM14 : 14 ≤ stepMult := Nat.le_trans (by decide) hMult
  have hM15 : 15 ≤ stepMult := Nat.le_trans (by decide) hMult
  have hM17 : 17 ≤ stepMult := Nat.le_trans (by decide) hMult
  have hM18 : 18 ≤ stepMult := Nat.le_trans (by decide) hMult
  cases s with
  | mkTuple d args => obtain ⟨hd, hArgs, hFit⟩ := hAtom; exact funTriple_mkTuple hw hM10 hLoc hd hArgs hFit
  | setField d s idx v => obtain ⟨hd, hs, hv, hFit⟩ := hAtom; exact funTriple_setField hw hM15 hLoc hd hs hv hFit
  | constZeroBytes d lv => obtain ⟨hd, hlv⟩ := hAtom; rw [compilePureAtom, stmtCodeLen_compileConstZeroBytes] at hPCFit; exact funTriple_constZeroBytes hw hM14 hLoc hd hlv hPCFit
  | constBytesLit d bs => obtain ⟨hd, hFit⟩ := hAtom; exact funTriple_constBytesLit hw hM10 hLoc hd hFit
  | bytesLen d s => obtain ⟨hd, hs⟩ := hAtom; exact funTriple_bytesLen hw hM7 hLoc hd hs
  | bytesEq d a b => obtain ⟨hd, ha, hb⟩ := hAtom; rw [compilePureAtom, stmtCodeLen_compileBytesEq] at hPCFit; exact funTriple_bytesEq hw hM15 hLoc hd ha hb hPCFit
  | bytesLt d a b => obtain ⟨hd, ha, hb⟩ := hAtom; rw [compilePureAtom, stmtCodeLen_compileBytesLt] at hPCFit; exact funTriple_bytesLt hw hM18 hLoc hd ha hb hPCFit
  | bytesConcat d a b => obtain ⟨hd, ha, hb⟩ := hAtom; exact funTriple_bytesConcat hw hM17 hLoc hd ha hb
  | bytesSlice d s o l => obtain ⟨hd, hs, ho, hl⟩ := hAtom; exact funTriple_bytesSlice hw hM14 hLoc hd hs ho hl
  | bytesXor d a b => obtain ⟨hd, ha, hb⟩ := hAtom; rw [compilePureAtom, stmtCodeLen_compileBytesXor] at hPCFit; exact funTriple_bytesXor hw hM14 hLoc hd ha hb hPCFit
  | bytesAt d s idx => obtain ⟨hd, hs, hi⟩ := hAtom; exact funTriple_bytesAt hw hM9 hLoc hd hs hi
  | bytesOfByte d bv => obtain ⟨hd, hbv⟩ := hAtom; exact funTriple_bytesOfByte hw hM9 hLoc hd hbv
  | _ => dsimp only [isPureAtom, compilePureAtom] at hAtom hPCFit ⊢; exact funTriple_coreScalarOp hw hM12 hLoc hAtom hPCFit

end WithOracle

end Computational.Proofs.WordRAMVM.FunVM.CompileBytes
