/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.Varint -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.AppendLoop -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BytesOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV -- proof-setup: allow-public-import

/-!
# Macro-free `spqrAssembleMsg` finisher (`spqrFin`, lane L1c), RAM level

Untrusted. `spqrFin w dst o` (111 instructions, `64 ≤ w`) maps the nested pair
`(pEp, (pIdx, pSfx))` at `v = mem[fp + dst + 1]` (`ep : BitVec 64`, `idx : BitVec 32`,
`sfx : List (BitVec 8)`) to a fresh byte-list blob encoding
`1#8 :: bs₁ ++ bs₂ ++ sfx.take 64`, where `bs₁`, `bs₂` are the LEB128 varint byte lists of
`ep.toNat` and `idx.toNat`:

* `spqrPro dst w` (41): loads and masks `ep.toNat` (`64` bits) and `idx.toNat` (`32` bits), clamps
  `Lsfx - 1` to `576 = 9 · 64`, writes framed byte `1#8` (`3`) at `hp + 1` (`xP = 9`), and sets
  `xMask = 2^w - 1`, `xB = 511`;
* `spqrLoop` (61): a single counted loop (`N₁ + N₂ + min |sfx| 64` iterations) sharing
  `BitCopy.wrCode` across three phases (`xF = idx.toNat + 2` for `ep`, `xF = 1` for `idx`,
  `xF = 0` with `BitCopy.rdCode` for `sfx.take 64`);
* `spqrClose dst` (9): writes `mem[hp] := xP + 1`, stores `hp` at `fp + dst`, bumps `regHp`.

Worst-case time `spqrExtra = 4000` (`≤ 8262 = 1377 · 6`, `spqr_det`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data goto_queries condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll safeAll_append
  execs_append execs_cons execs_nil execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac
  det_ite_true det_ite_false)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT loopT_zero loopT_succ det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one
  and_two_pow_sub_one_lt shift_one_lt shift_mask_full shift_mask_full_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb memW
  memW_other sb_memW_lt sb_memW_field memW_inv unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 rdCode wrCode rd_det wr_det rdCode_length wrCode_length Keep fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_cons fl_append fl_length
  fl_take wordsFor_eq)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ldArg ProPre TailPost)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last
  sb_blob_fl blob_facts gD_app_l gD_app_r)
open Computational.Proofs.WordRAM.Compile.Templates.AppendLoop (gD_take)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte vB div_pow_succ vbyte_succ
  vbyte_lt frame_lt frame_testBit_zero frame_testBit_succ)

/-! ## 1. Code -/

/-- Relocatable `if cnd then t else e` block (`e.length + 2 + t.length` instructions). -/
@[expose] def iteCode (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat) :
    List (RAMInstr numRegs) :=
  .branch cnd (o + e.length + 2) :: (e ++ (.jump (o + (e.length + 2 + t.length)) :: t))

@[simp] theorem iteCode_length (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat) :
    (iteCode cnd e t o).length = e.length + 2 + t.length := by
  simp [iteCode]; omega

/-- Prologue part 1 (22 instructions): load/mask `ep` (`xA := n₁`) and `idx` (`xF := n₂ + 2`),
advance `u1` to `v2 + 1`. -/
@[expose] def spqrPro1 (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++
  [.const u5 1,
   .load u2 u1, .bin .add u2 u2 u5, .load xA u2,
   .bin .add u1 u1 u5, .load u1 u1,
   .load u2 u1, .bin .add u2 u2 u5, .load u2 u2,
   .const u3 32, .bin .shiftLeft u3 u5 u3, .bin .sub u4 u3 u5,
   .bin .and xF u2 u4, .bin .add u3 u3 u5, .bin .mul u3 u4 u3, .bin .and xA xA u3,
   .bin .add xF xF u5, .bin .add xF xF u5,
   .bin .add u1 u1 u5]

/-- Prologue part 2 (19 instructions): load/clamp `sfx` to `64` bytes, emit `1#8`, set masks. -/
@[expose] def spqrPro2 (w : Nat) : List (RAMInstr numRegs) :=
  [.load u1 u1,
   .load u2 u1, .bin .sub xE u2 u5, .const u2 576, .bin .sub u2 xE u2, .bin .sub xE xE u2,
   .bin .add xS u1 u5,
   .bin .add xD regHp u5, .const u2 3, .store xD u2, .const xP 9,
   .const xW w, .bin .sub xMask xW u5, .bin .shiftLeft u2 u5 xMask,
   .bin .sub xMask u2 u5, .bin .add xMask u2 xMask,
   .const xB 511,
   .copy u1 u5, .const u4 0]

/-- Prologue (41 instructions): load/mask `ep` and `idx`, clamp `sfx` to `64` bytes, emit `1#8`. -/
@[expose] def spqrPro (dst w : Nat) : List (RAMInstr numRegs) :=
  spqrPro1 dst ++ spqrPro2 w

/-- Phase-2 (`sfx`) read arm (21 instructions). -/
@[expose] def sfxArm : List (RAMInstr numRegs) :=
  rdCode ++ [.const u5 9, .bin .add xS xS u5]

/-- Varint byte split: `u3 := xA % 128`, `xA := xA / 128` (4 instructions). -/
@[expose] def varPre : List (RAMInstr numRegs) :=
  [.const u1 128, .const u5 1, .bin .mod u3 xA u1, .bin .div xA xA u1]

/-- Phase-0 → Phase-1 transition (3 instructions): `xA := xF - 2`, `xF := 1`. -/
@[expose] def p0End : List (RAMInstr numRegs) :=
  [.const u4 2, .bin .sub xA xF u4, .copy xF u5]

/-- Phase-1 → Phase-2 transition (3 instructions): `xA := xS`, `xS := 0`, `xF := 0`. -/
@[expose] def p1End : List (RAMInstr numRegs) :=
  [.copy xA xS, .const xS 0, .const xF 0]

/-- Last-byte transition `ite` (8 instructions). -/
@[expose] def lastIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq xF u5) p0End p1End o

/-- Continuation vs last-byte `ite` (11 instructions). -/
@[expose] def varMid (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq xA u4) [.bin .add u3 u3 u1] (lastIte (o + 3)) o

/-- Frame bit `u3 := 2 * u3 + 1` (2 instructions). -/
@[expose] def varPost : List (RAMInstr numRegs) :=
  [.bin .add u3 u3 u3, .bin .add u3 u3 u5]

/-- Varint arm (17 instructions). -/
@[expose] def varArm (o : Nat) : List (RAMInstr numRegs) :=
  varPre ++ varMid (o + 4) ++ varPost

/-- Phase dispatch `ite` (40 instructions). -/
@[expose] def dispIte (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.lt u4 xF) sfxArm (varArm (o + 23)) o

/-- Cursor/exit-flag update after `wrCode` (5 instructions). -/
@[expose] def wrStep : List (RAMInstr numRegs) :=
  [.const u5 9, .bin .add xP xP u5, .bin .sub u1 xE xS, .bin .add u1 u1 xF, .const u4 0]

/-- Shared write tail (19 instructions). -/
@[expose] def wrTail : List (RAMInstr numRegs) := wrCode ++ wrStep

/-- Unified loop body (59 instructions). -/
@[expose] def spqrBody (oB : Nat) : List (RAMInstr numRegs) :=
  dispIte oB ++ wrTail

/-- Unified loop (61 instructions): exit when `u1 = u4` (`= 0`). -/
@[expose] def spqrLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u1 u4) (oL + 59 + 2) :: (spqrBody (oL + 1) ++ [.jump oL])

/-- Result header, slot store, and heap bump (9 instructions). -/
@[expose] def spqrClose (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u2 1, .bin .add u3 xP u2, .store regHp u3, .bin .div u1 xP xW,
   .const u3 dst, .bin .add u3 regFp u3, .store u3 regHp,
   .bin .add regHp xD u1, .bin .add regHp regHp u2]

/-- Complete `spqrAssembleMsg` finisher (111 instructions). -/
@[expose] def spqrFin (w dst o : Nat) : List (RAMInstr numRegs) :=
  spqrPro dst w ++ spqrLoop (o + 41) ++ spqrClose dst

/-- Worst-case step bound (`41 + (47 · 84 + 1) + 9 = 3999 ≤ 4000`). -/
@[expose] def spqrExtra : Nat := 4000

@[simp] theorem spqrPro_length (dst w : Nat) : (spqrPro dst w).length = 41 := rfl
@[simp] theorem sfxArm_length : sfxArm.length = 21 := rfl
@[simp] theorem varPre_length : varPre.length = 4 := rfl
@[simp] theorem p0End_length : p0End.length = 3 := rfl
@[simp] theorem p1End_length : p1End.length = 3 := rfl
@[simp] theorem lastIte_length (o : Nat) : (lastIte o).length = 8 := rfl
@[simp] theorem varMid_length (o : Nat) : (varMid o).length = 11 := rfl
@[simp] theorem varPost_length : varPost.length = 2 := rfl
@[simp] theorem varArm_length (o : Nat) : (varArm o).length = 17 := rfl
@[simp] theorem dispIte_length (o : Nat) : (dispIte o).length = 40 := rfl
@[simp] theorem wrStep_length : wrStep.length = 5 := rfl
@[simp] theorem wrTail_length : wrTail.length = 19 := rfl
@[simp] theorem spqrBody_length (oB : Nat) : (spqrBody oB).length = 59 := rfl
@[simp] theorem spqrLoop_length (oL : Nat) : (spqrLoop oL).length = 61 := rfl
@[simp] theorem spqrClose_length (dst : Nat) : (spqrClose dst).length = 9 := rfl
@[simp] theorem spqrFin_length (w dst o : Nat) : (spqrFin w dst o).length = 111 := rfl

/-! ## 2. Arithmetic and bit-stream helpers -/

section Helpers

theorem fits_64 {w c : Nat} (hw : 64 ≤ w) (hc : c < 2 ^ 64) : Fits w c :=
  lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hw)

theorem shl_32 : (1 : Nat) <<< 32 = 2 ^ 32 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem mul_mask_64 : (2 ^ 32 - 1) * (2 ^ 32 + 1) = 2 ^ 64 - 1 := by decide

theorem byte1_testBit (t : Nat) (ht : t < 9) :
    (3 : Nat).testBit t = (true :: BitCodec.encode (1#8 : BitVec 8)).getD t false := by
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem enc8_getD (b : BitVec 8) (r : Nat) (hr : r < 8) :
    (BitCodec.encode b).getD r false = b.toNat.testBit r := by
  have hl : (BitCodec.encode b).length = 8 := by simp [BitCodec.encode]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp only [BitCodec.encode, List.getElem_ofFn]
  rfl

/-- A byte list whose bytes match `vbyte n j` has field stream `vB n`. -/
theorem fl_vbyte_getD :
    ∀ (xs : List (BitVec 8)) (n : Nat),
      (∀ j (hj : j < xs.length), (xs[j]'hj).toNat = vbyte n j) →
      ∀ t, t < 9 * xs.length → (fl xs).getD t false = vB n t
  | [], _, _, t, ht => by simp at ht
  | b :: xs, n, hb, t, ht => by
    have hb0 : b.toNat = vbyte n 0 := hb 0 (by simp)
    have hbs : ∀ j (hj : j < xs.length), (xs[j]'hj).toNat = vbyte (n / 128) j := by
      intro j hj
      rw [vbyte_succ]
      exact hb (j + 1) (by simp only [List.length_cons]; omega)
    have h9 : (true :: BitCodec.encode b).length = 9 := by simp [BitCodec.encode]
    rw [fl_cons]
    by_cases ht9 : t < 9
    · rw [gD_app_l (by rw [h9]; exact ht9)]
      rcases t with _ | r
      · simp [vB]
      · simp only [List.getD_cons_succ, vB, show (r + 1) % 9 = r + 1 by omega,
          show r + 1 ≠ 0 by omega, ite_false, show (r + 1) / 9 = 0 by omega,
          Nat.add_sub_cancel]
        rw [enc8_getD b r (by omega), hb0]
    · rw [gD_app_r (by rw [h9]; omega), h9]
      simp only [List.length_cons] at ht
      rw [fl_vbyte_getD xs (n / 128) hbs (t - 9) (by omega)]
      unfold vB
      rw [show (t - 9) % 9 = t % 9 by omega, vbyte_succ,
        show (t - 9) / 9 + 1 = t / 9 by omega]

theorem vB_testBit_frame (n j t : Nat) (ht : t < 9) :
    (2 * vbyte n j + 1).testBit t = vB n (9 * j + t) := by
  unfold vB
  rw [show (9 * j + t) % 9 = t by omega, show (9 * j + t) / 9 = j by omega]
  rcases t with _ | r
  · simp only [ite_true]
    exact frame_testBit_zero _
  · simp only [show r + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel]
    exact frame_testBit_succ _ _

theorem loopT_const (c K : Nat) : loopT (fun _ => c) K = (c + 2) * K + 1 := by
  induction K with
  | zero => simp [loopT_zero]
  | succ K ih => rw [loopT_succ, ih, Nat.mul_succ]; omega

end Helpers

/-! ## 3. Blocks and unified loop -/

section Blocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- `iteCode` taking the `then` branch (`Post` data/query-only). -/
theorem ite_true_det (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat)
    (hb : BlockAt p o (iteCode cnd e t o)) {Pre PreT Post : RAMCfg numRegs → Prop}
    {gT : RAMCfg numRegs → RAMCfg numRegs} {tT : Nat}
    (hT : DetB (spec := spec) w M p (o + e.length + 2) t.length PreT gT (fun _ c' => Post c') tT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c (o + e.length + 2))) :
    ∃ g, DetB (spec := spec) w M p o (e.length + 2 + t.length) Pre g (fun _ c' => Post c')
      (tT + 2) := by
  have hb' : BlockAt p o ([RAMInstr.branch cnd (o + e.length + 2)] ++
      (e ++ ([RAMInstr.jump (o + (e.length + 2 + t.length))] ++ t))) := hb
  have hbr : p[o]? = some (.branch cnd (o + e.length + 2)) := hb'.left.singleton
  have hj : p[o + 1 + e.length]? = some (.jump (o + (e.length + 2 + t.length))) :=
    hb'.right.right.left.singleton
  exact ⟨_, det_ite_true cnd hbr hj hT hc hPT⟩

/-- `iteCode` taking the `else` branch (`Post` invariant under `goto`). -/
theorem ite_false_det (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat)
    (hb : BlockAt p o (iteCode cnd e t o)) {Pre PreE Post : RAMCfg numRegs → Prop}
    {gE : RAMCfg numRegs → RAMCfg numRegs} {tE : Nat}
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hE : DetB (spec := spec) w M p (o + 1) e.length PreE gE (fun _ c' => Post c') tE)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1))) :
    ∃ g, DetB (spec := spec) w M p o (e.length + 2 + t.length) Pre g (fun _ c' => Post c')
      (tE + 2) := by
  have hb' : BlockAt p o ([RAMInstr.branch cnd (o + e.length + 2)] ++
      (e ++ ([RAMInstr.jump (o + (e.length + 2 + t.length))] ++ t))) := hb
  have hbr : p[o]? = some (.branch cnd (o + e.length + 2)) := hb'.left.singleton
  have hj : p[o + 1 + e.length]? = some (.jump (o + (e.length + 2 + t.length))) :=
    hb'.right.right.left.singleton
  exact ⟨_, (det_ite_false cnd hbr hj hE hc hPE).mono' (fun _ h => h)
    (fun _ _ _ hq => hPost _ _ hq) le_rfl⟩

/-- Phase-specific registers (`xF, xA, xS`) after `done` fields past `1#8`. -/
@[expose] def PhaseSt (n₁ n₂ N₁ N₂ pSfx done : Nat) (c : RAMCfg numRegs) : Prop :=
  if done < N₁ then
    c.data.regs xF = n₂ + 2 ∧ c.data.regs xA = n₁ / 128 ^ done ∧ c.data.regs xS = pSfx + 1
  else if done < N₁ + N₂ then
    c.data.regs xF = 1 ∧ c.data.regs xA = n₂ / 128 ^ (done - N₁) ∧ c.data.regs xS = pSfx + 1
  else
    c.data.regs xF = 0 ∧ c.data.regs xA = pSfx + 1 ∧ c.data.regs xS = 9 * (done - N₁ - N₂)

/-- Unified loop invariant with `k` of `K = N₁ + N₂ + ns'` fields remaining. -/
@[expose] def SpqrInv (w fp hp n₁ n₂ N₁ N₂ pSfx ns' : Nat) (m0 : Nat → Nat) (q0 : Nat)
    (cont : Nat → Bool) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let K := N₁ + N₂ + ns'
  let done := K - k
  k ≤ K ∧ c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧
  c.data.regs xD = hp + 1 ∧ c.data.regs xP = 9 * (1 + done) ∧ c.data.regs xE = 9 * ns' ∧
  c.data.regs u4 = 0 ∧ (c.data.regs u1 = 0 ↔ k = 0) ∧
  (∀ x, x ≤ hp → c.data.mem x = m0 x) ∧
  (∀ i, i < 9 * (1 + done) → sb w c.data.mem (hp + 1) i = cont i) ∧
  c.data.mem (hp + 1 + 9 * (1 + done) / w) < 2 ^ (9 * (1 + done) % w) ∧
  PhaseSt n₁ n₂ N₁ N₂ pSfx done c

theorem spqrInv_goto {fp hp n₁ n₂ N₁ N₂ pSfx ns' : Nat} {m0 : Nat → Nat} {q0 : Nat}
    {cont : Nat → Bool} {k : Nat} (c : RAMCfg numRegs) (pc' : Nat)
    (h : SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont k c) :
    SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont k (goto c pc') := by
  simpa [SpqrInv, PhaseSt] using h

/-- Mid-iteration state right before `wrTail`: field `g < 512` is in `u3` and `xF, xA, xS` are
already updated to `done + 1`. -/
@[expose] def PreWr (w fp hp n₁ n₂ N₁ N₂ pSfx ns' : Nat) (m0 : Nat → Nat) (q0 : Nat)
    (cont : Nat → Bool) (done g : Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧
  c.data.regs xD = hp + 1 ∧ c.data.regs xP = 9 * (1 + done) ∧ c.data.regs xE = 9 * ns' ∧
  c.data.regs u3 = g ∧
  (∀ x, x ≤ hp → c.data.mem x = m0 x) ∧
  (∀ i, i < 9 * (1 + done) → sb w c.data.mem (hp + 1) i = cont i) ∧
  c.data.mem (hp + 1 + 9 * (1 + done) / w) < 2 ^ (9 * (1 + done) % w) ∧
  PhaseSt n₁ n₂ N₁ N₂ pSfx (done + 1) c

theorem preWr_goto {fp hp n₁ n₂ N₁ N₂ pSfx ns' : Nat} {m0 : Nat → Nat} {q0 : Nat}
    {cont : Nat → Bool} {done g : Nat} (c : RAMCfg numRegs) (pc' : Nat)
    (h : PreWr w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont done g c) :
    PreWr w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont done g (goto c pc') := by
  simpa [PreWr, PhaseSt] using h

private def spqrPro1a (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++ [.const u5 1, .load u2 u1, .bin .add u2 u2 u5, .load xA u2]

private def spqrPro1b : List (RAMInstr numRegs) :=
  [.bin .add u1 u1 u5, .load u1 u1, .load u2 u1, .bin .add u2 u2 u5, .load u2 u2, .const u3 32]

private def spqrPro1c : List (RAMInstr numRegs) :=
  [.bin .shiftLeft u3 u5 u3, .bin .sub u4 u3 u5,
   .bin .and xF u2 u4, .bin .add u3 u3 u5, .bin .mul u3 u4 u3, .bin .and xA xA u3,
   .bin .add xF xF u5, .bin .add xF xF u5, .bin .add u1 u1 u5]

private theorem spqrPro1_split (dst : Nat) :
    spqrPro1 dst = spqrPro1a dst ++ (spqrPro1b ++ spqrPro1c) := rfl

private def spqrPro2a : List (RAMInstr numRegs) :=
  [.load u1 u1, .load u2 u1, .bin .sub xE u2 u5, .const u2 576, .bin .sub u2 xE u2,
   .bin .sub xE xE u2, .bin .add xS u1 u5]

private def spqrPro2b (w : Nat) : List (RAMInstr numRegs) :=
  [.bin .add xD regHp u5, .const u2 3, .store xD u2, .const xP 9, .const xW w,
   .bin .sub xMask xW u5]

private def spqrPro2c : List (RAMInstr numRegs) :=
  [.bin .shiftLeft u2 u5 xMask, .bin .sub xMask u2 u5, .bin .add xMask u2 xMask,
   .const xB 511, .copy u1 u5, .const u4 0]

private theorem spqrPro2_split (w : Nat) :
    spqrPro2 w = spqrPro2a ++ (spqrPro2b w ++ spqrPro2c) := rfl

private def Pro1aSt (fp hp v rawEp : Nat) (m0 : Nat → Nat) (q0 : Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
  c.data.regs u1 = v ∧ c.data.regs u5 = 1 ∧ c.data.regs xA = rawEp

private def Pro1bSt (fp hp v2 rawEp rawIdx : Nat) (m0 : Nat → Nat) (q0 : Nat)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
  c.data.regs u1 = v2 ∧ c.data.regs u2 = rawIdx ∧ c.data.regs u3 = 32 ∧
  c.data.regs u5 = 1 ∧ c.data.regs xA = rawEp

private def Pro1cSt (fp hp v2 n₁ n₂ : Nat) (m0 : Nat → Nat) (q0 : Nat)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
  c.data.regs u1 = v2 + 1 ∧ c.data.regs u5 = 1 ∧ c.data.regs xA = n₁ ∧ c.data.regs xF = n₂ + 1 + 1

private def Pro2aSt (fp hp pSfx n₁ n₂ ns' : Nat) (m0 : Nat → Nat) (q0 : Nat)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
  c.data.regs u5 = 1 ∧ c.data.regs xA = n₁ ∧ c.data.regs xF = n₂ + 1 + 1 ∧
  c.data.regs xE = 9 * ns' ∧ c.data.regs xS = pSfx + 1

private def Pro2bSt (w fp hp pSfx n₁ n₂ ns' : Nat) (m0 : Nat → Nat) (q0 : Nat)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
  c.data.mem = Function.update m0 (hp + 1) 3 ∧
  c.data.regs u5 = 1 ∧ c.data.regs xA = n₁ ∧ c.data.regs xF = n₂ + 1 + 1 ∧
  c.data.regs xE = 9 * ns' ∧ c.data.regs xS = pSfx + 1 ∧
  c.data.regs xD = hp + 1 ∧ c.data.regs xP = 9 ∧ c.data.regs xW = w ∧
  c.data.regs xMask = w - 1

set_option linter.unusedSimpArgs false in
private theorem spqrPro1a_safe {dst fp hp v pEp q0 f0 : Nat} {m0 : Nat → Nat}
    {c : RAMCfg numRegs} (hw : 64 ≤ w) (hc : ProPre fp hp m0 q0 f0 c)
    (hv : m0 (fp + (dst + 1)) = v) (hpEp : m0 v = pEp)
    (hf1 : Fits w (fp + (dst + 1))) (hfpEp : Fits w (pEp + 1)) :
    SafeAll w (spqrPro1a dst) c := by
  obtain ⟨_, hF, _, hm, _⟩ := hc
  simp +decide only [spqrPro1a, ldArg, List.cons_append, List.nil_append, SafeAll, Safe,
    execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
    ite_true, ite_false, hF, hm, hv, hpEp, true_and, and_true]
  exact ⟨fits_mono hf1 (by omega), hf1, fits_64 hw (by norm_num), hfpEp⟩

set_option linter.unusedSimpArgs false in
private theorem spqrPro1a_post {dst fp hp v pEp rawEp q0 f0 : Nat} {m0 : Nat → Nat}
    {c : RAMCfg numRegs} (hc : ProPre fp hp m0 q0 f0 c)
    (hv : m0 (fp + (dst + 1)) = v) (hpEp : m0 v = pEp) (hrEp : m0 (pEp + 1) = rawEp) :
    Pro1aSt fp hp v rawEp m0 q0 (execs (spqrPro1a dst) c) := by
  obtain ⟨hq, hF, hH, hm, _⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp +decide only [spqrPro1a, ldArg, List.cons_append, List.nil_append, execs_cons,
    execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false,
    hq, hF, hH, hm, hv, hpEp, hrEp, execs_queries]

set_option linter.unusedSimpArgs false in
private theorem spqrPro1b_safe {fp hp v v2 pIdx rawEp q0 : Nat} {m0 : Nat → Nat}
    {c : RAMCfg numRegs} (hw : 64 ≤ w) (hc : Pro1aSt fp hp v rawEp m0 q0 c)
    (hv2 : m0 (v + 1) = v2) (hpIdx : m0 v2 = pIdx)
    (hfv : Fits w (v + 1)) (hfpIdx : Fits w (pIdx + 1)) :
    SafeAll w spqrPro1b c := by
  obtain ⟨_, _, _, hm, hu1, hu5, _⟩ := hc
  simp +decide only [spqrPro1b, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_apply, ite_true, ite_false, hm, hu1, hu5, hv2, hpIdx,
    true_and, and_true]
  exact ⟨hfv, hfpIdx, fits_64 hw (by norm_num)⟩

set_option linter.unusedSimpArgs false in
private theorem spqrPro1b_post {fp hp v v2 pIdx rawEp rawIdx q0 : Nat} {m0 : Nat → Nat}
    {c : RAMCfg numRegs} (hc : Pro1aSt fp hp v rawEp m0 q0 c)
    (hv2 : m0 (v + 1) = v2) (hpIdx : m0 v2 = pIdx) (hrIdx : m0 (pIdx + 1) = rawIdx) :
    Pro1bSt fp hp v2 rawEp rawIdx m0 q0 (execs spqrPro1b c) := by
  obtain ⟨hq, hF, hH, hm, hu1, hu5, hA⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp +decide only [spqrPro1b, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
    set_mem, Function.update_apply, ite_true, ite_false, hq, hF, hH, hm, hu1, hu5, hA, hv2, hpIdx,
    hrIdx, execs_queries]

set_option linter.unusedSimpArgs false in
private theorem spqrPro1c_safe {fp hp v2 rawEp rawIdx n₁ n₂ q0 : Nat} {m0 : Nat → Nat}
    {c : RAMCfg numRegs} (hw : 64 ≤ w) (hc : Pro1bSt fp hp v2 rawEp rawIdx m0 q0 c)
    (hm32 : rawIdx &&& (2 ^ 32 - 1) = n₂) (hm64 : rawEp &&& (2 ^ 64 - 1) = n₁)
    (hn₁lt : n₁ < 2 ^ 64) (hn₂lt : n₂ < 2 ^ 32) (hfv2 : Fits w (v2 + 1)) :
    SafeAll w spqrPro1c c := by
  obtain ⟨_, _, _, _, hu1, hu2, hu3, hu5, hA⟩ := hc
  simp +decide only [spqrPro1c, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
    set_regs, Function.update_apply, ite_true, ite_false, hu1, hu2, hu3, hu5, hA, shl_32,
    mul_mask_64, hm32, hm64, true_and, and_true]
  exact ⟨fits_64 hw (by norm_num), fits_64 hw (by norm_num), fits_64 hw (by omega),
    fits_64 hw (by norm_num), fits_64 hw (by norm_num), fits_64 hw hn₁lt,
    fits_64 hw (by omega), fits_64 hw (by omega), hfv2⟩

set_option linter.unusedSimpArgs false in
private theorem spqrPro1c_post {fp hp v2 rawEp rawIdx n₁ n₂ q0 : Nat} {m0 : Nat → Nat}
    {c : RAMCfg numRegs} (hc : Pro1bSt fp hp v2 rawEp rawIdx m0 q0 c)
    (hm32 : rawIdx &&& (2 ^ 32 - 1) = n₂) (hm64 : rawEp &&& (2 ^ 64 - 1) = n₁) :
    Pro1cSt fp hp v2 n₁ n₂ m0 q0 (execs spqrPro1c c) := by
  obtain ⟨hq, hF, hH, hm, hu1, hu2, hu3, hu5, hA⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp +decide only [spqrPro1c, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
    set_mem, Function.update_apply, ite_true, ite_false, hq, hF, hH, hm, hu1, hu2, hu3, hu5, hA,
    shl_32, mul_mask_64, hm32, hm64, execs_queries]

set_option linter.unusedSimpArgs false in
private theorem spqrPro2a_safe {fp hp v2 pSfx n₁ n₂ ns ns' q0 : Nat} {m0 : Nat → Nat}
    {c : RAMCfg numRegs} (hw : 64 ≤ w) (hc : Pro1cSt fp hp v2 n₁ n₂ m0 q0 c)
    (hpSfx : m0 (v2 + 1) = pSfx) (hLsfx : m0 pSfx = 9 * ns + 1)
    (hns' : ns' = min ns 64) (hclamp : 9 * ns - (9 * ns - 576) = 9 * ns')
    (hfLsfx : Fits w (9 * ns + 1)) (hfpSfx : Fits w (pSfx + 1)) :
    SafeAll w spqrPro2a c := by
  obtain ⟨_, _, _, hm, hu1, hu5, _, _⟩ := hc
  simp +decide only [spqrPro2a, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_apply, ite_true, ite_false, hm, hu1, hu5, hpSfx, hLsfx,
    Nat.add_sub_cancel, hclamp, true_and, and_true]
  exact ⟨fits_mono hfLsfx (by omega), fits_64 hw (by norm_num), fits_mono hfLsfx (by omega),
    fits_64 hw (by rw [hns']; omega), hfpSfx⟩

set_option linter.unusedSimpArgs false in
private theorem spqrPro2a_post {fp hp v2 pSfx n₁ n₂ ns ns' q0 : Nat} {m0 : Nat → Nat}
    {c : RAMCfg numRegs} (hc : Pro1cSt fp hp v2 n₁ n₂ m0 q0 c)
    (hpSfx : m0 (v2 + 1) = pSfx) (hLsfx : m0 pSfx = 9 * ns + 1)
    (hclamp : 9 * ns - (9 * ns - 576) = 9 * ns') :
    Pro2aSt fp hp pSfx n₁ n₂ ns' m0 q0 (execs spqrPro2a c) := by
  obtain ⟨hq, hF, hH, hm, hu1, hu5, hA, hF'⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp +decide only [spqrPro2a, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
    set_mem, Function.update_apply, ite_true, ite_false, hq, hF, hH, hm, hu1, hu5, hA, hF',
    hpSfx, hLsfx, Nat.add_sub_cancel, hclamp, execs_queries]

set_option linter.unusedSimpArgs false in
private theorem spqrPro2b_safe {fp hp pSfx n₁ n₂ ns' q0 : Nat} {m0 : Nat → Nat}
    {c : RAMCfg numRegs} (hw : 64 ≤ w) (hc : Pro2aSt fp hp pSfx n₁ n₂ ns' m0 q0 c)
    (hfh : Fits w (hp + 1)) :
    SafeAll w (spqrPro2b w) c := by
  have hwfit : Fits w w := Nat.lt_two_pow_self
  obtain ⟨_, _, hH, _, hu5, _, _, _, _⟩ := hc
  simp +decide only [spqrPro2b, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_apply, ite_true, ite_false, hH, hu5, true_and, and_true]
  exact ⟨hfh, fits_64 hw (by norm_num), fits_64 hw (by norm_num), hwfit,
    fits_mono hwfit (Nat.sub_le _ _)⟩

set_option linter.unusedSimpArgs false in
private theorem spqrPro2b_post {fp hp pSfx n₁ n₂ ns' q0 : Nat} {m0 : Nat → Nat}
    {c : RAMCfg numRegs} (hc : Pro2aSt fp hp pSfx n₁ n₂ ns' m0 q0 c) :
    Pro2bSt w fp hp pSfx n₁ n₂ ns' m0 q0 (execs (spqrPro2b w) c) := by
  obtain ⟨hq, hF, hH, hm, hu5, hA, hF', hE, hS⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp +decide only [spqrPro2b, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
    set_mem, Function.update_apply, ite_true, ite_false, hq, hF, hH, hm, hu5, hA, hF', hE, hS,
    execs_queries]

set_option linter.unusedSimpArgs false in
private theorem spqrPro2c_safe {fp hp pSfx n₁ n₂ ns' q0 : Nat} {m0 : Nat → Nat}
    {c : RAMCfg numRegs} (hw : 64 ≤ w) (hc : Pro2bSt w fp hp pSfx n₁ n₂ ns' m0 q0 c) :
    SafeAll w spqrPro2c c := by
  have hw1 : 1 ≤ w := by omega
  obtain ⟨_, _, _, _, hu5, _, _, _, _, _, _, _, hMk⟩ := hc
  simp +decide only [spqrPro2c, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
    set_regs, Function.update_apply, ite_true, ite_false, hu5, hMk, true_and, and_true]
  exact ⟨shift_one_lt (by omega),
    fits_mono (shift_one_lt (w := w) (r := w - 1) (by omega)) (Nat.sub_le _ _),
    shift_mask_full_lt hw1, fits_64 hw (by norm_num), fits_64 hw (by norm_num)⟩

set_option linter.unusedSimpArgs false in
private theorem spqrPro2c_post {fp hp pSfx n₁ n₂ N₁ N₂ ns' q0 : Nat} {m0 : Nat → Nat}
    {cont : Nat → Bool} {c : RAMCfg numRegs} (hw : 64 ≤ w)
    (hN1 : 1 ≤ N₁) (hN2 : 1 ≤ N₂) (hc0 : ∀ i, i < 9 → (3 : Nat).testBit i = cont i)
    (hc : Pro2bSt w fp hp pSfx n₁ n₂ ns' m0 q0 c) :
    SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont (N₁ + N₂ + ns') (execs spqrPro2c c) := by
  have hw1 : 1 ≤ w := by omega
  obtain ⟨hq, hF, hH, hm, hu5, hA, hF', hE, hS, hD, hP, hW', hMk⟩ := hc
  simp only [SpqrInv, Nat.sub_self, Nat.add_zero, Nat.mul_one]
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try simp +decide only [spqrPro2c, execs_cons, execs_nil, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_apply, ite_true, ite_false, hq, hF, hH, hm, hu5, hA, hF',
    hE, hS, hD, hP, hW', hMk, execs_queries])
  · exact shift_mask_full hw1
  · simp only [false_iff]; omega
  · intro x hx
    rw [ite_eq_right_iff.mpr fun h => by omega]
  · intro i hi
    unfold sb
    rw [show (hp + 1) + i / w = hp + 1 by rw [Nat.div_eq_of_lt (by omega)],
      Function.update_self, Nat.mod_eq_of_lt (by omega)]
    exact hc0 i hi
  · rw [Nat.div_eq_of_lt (by omega), Nat.add_zero, ite_eq_left_iff.mpr fun h => (h rfl).elim,
      Nat.mod_eq_of_lt (by omega)]
    norm_num
  · simp only [PhaseSt, show 0 < N₁ by omega, ite_true, pow_zero, Nat.div_one]
    simp +decide only [spqrPro2c, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
      ite_false, hA, hF', hS]

theorem spqrPro_det (dst o : Nat) (hb : BlockAt p o (spqrPro dst w))
    (fp hp v v2 pEp pIdx pSfx rawEp rawIdx n₁ n₂ N₁ N₂ ns ns' f0 : Nat) (m0 : Nat → Nat)
    (q0 : Nat) (cont : Nat → Bool) (hw : 64 ≤ w)
    (hv : m0 (fp + (dst + 1)) = v) (hpEp : m0 v = pEp) (hrEp : m0 (pEp + 1) = rawEp)
    (hv2 : m0 (v + 1) = v2) (hpIdx : m0 v2 = pIdx) (hrIdx : m0 (pIdx + 1) = rawIdx)
    (hpSfx : m0 (v2 + 1) = pSfx) (hLsfx : m0 pSfx = 9 * ns + 1)
    (hn₁ : n₁ = rawEp % 2 ^ 64) (hn₂ : n₂ = rawIdx % 2 ^ 32)
    (hns' : ns' = min ns 64)
    (hN1 : 1 ≤ N₁) (hN2 : 1 ≤ N₂)
    (hc0 : ∀ i, i < 9 → (3 : Nat).testBit i = cont i)
    (hf1 : Fits w (fp + (dst + 1))) (hfv : Fits w (v + 1)) (hfv2 : Fits w (v2 + 1))
    (hfpEp : Fits w (pEp + 1)) (hfpIdx : Fits w (pIdx + 1)) (hfpSfx : Fits w (pSfx + 1))
    (hfLsfx : Fits w (9 * ns + 1)) (hfh : Fits w (hp + 1)) :
    DetB (spec := spec) w M p o 41 (ProPre fp hp m0 q0 f0) (execs (spqrPro dst w))
      (fun _ c' => SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont (N₁ + N₂ + ns') c') 41 := by
  have hm32 : rawIdx &&& (2 ^ 32 - 1) = n₂ := by rw [and_two_pow_sub_one, hn₂]
  have hm64 : rawEp &&& (2 ^ 64 - 1) = n₁ := by rw [and_two_pow_sub_one, hn₁]
  have hn₂lt : n₂ < 2 ^ 32 := by rw [hn₂]; exact Nat.mod_lt _ (by norm_num)
  have hn₁lt : n₁ < 2 ^ 64 := by rw [hn₁]; exact Nat.mod_lt _ (by norm_num)
  have hclamp : 9 * ns - (9 * ns - 576) = 9 * ns' := by rw [hns']; omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (spqrPro dst w) o hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · have h1a := spqrPro1a_post hc hv hpEp hrEp
    have h1b := spqrPro1b_post h1a hv2 hpIdx hrIdx
    have h1c := spqrPro1c_post h1b hm32 hm64
    have h2a := spqrPro2a_post h1c hpSfx hLsfx hclamp
    have h2b := spqrPro2b_post (w := w) h2a
    rw [spqrPro, spqrPro1_split, spqrPro2_split, safeAll_append, safeAll_append, safeAll_append,
      safeAll_append, safeAll_append, execs_append, execs_append]
    exact ⟨⟨spqrPro1a_safe hw hc hv hpEp hf1 hfpEp,
            spqrPro1b_safe hw h1a hv2 hpIdx hfv hfpIdx,
            spqrPro1c_safe hw h1b hm32 hm64 hn₁lt hn₂lt hfv2⟩,
           spqrPro2a_safe hw h1c hpSfx hLsfx hns' hclamp hfLsfx hfpSfx,
           spqrPro2b_safe hw h2a hfh,
           spqrPro2c_safe hw h2b⟩
  · have h1a := spqrPro1a_post hc hv hpEp hrEp
    have h1b := spqrPro1b_post h1a hv2 hpIdx hrIdx
    have h1c := spqrPro1c_post h1b hm32 hm64
    have h2a := spqrPro2a_post h1c hpSfx hLsfx hclamp
    have h2b := spqrPro2b_post (w := w) h2a
    rw [spqrPro, spqrPro1_split, spqrPro2_split, execs_append, execs_append, execs_append,
      execs_append, execs_append]
    exact spqrPro2c_post hw hN1 hN2 hc0 h2b

set_option linter.unusedSimpArgs false in
/-- Shared write tail `wrTail`: writes `g` at `9(1 + done)`, bumps `xP`, sets `u1`, `u4 = 0`. -/
theorem wrTail_det (oW : Nat) (hb : BlockAt p oW wrTail)
    (fp hp n₁ n₂ N₁ N₂ pSfx ns' : Nat) (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool)
    (k g : Nat) (hw : 64 ≤ w) (hk : k < N₁ + N₂ + ns') (hns64 : ns' ≤ 64) (hn₂ : n₂ < 2 ^ 32)
    (hg : g < 2 ^ 9)
    (hfd : Fits w (hp + 1 + 9 * (1 + (N₁ + N₂ + ns' - (k + 1))) / w + 1))
    (hfP : Fits w (9 * (1 + (N₁ + N₂ + ns' - k))))
    (hbits : ∀ t, t < 9 → g.testBit t = cont (9 * (1 + (N₁ + N₂ + ns' - (k + 1))) + t)) :
    ∃ fn, DetB (spec := spec) w M p oW 19
      (PreWr w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont (N₁ + N₂ + ns' - (k + 1)) g) fn
      (fun _ c' => SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont k c') 19 := by
  let K := N₁ + N₂ + ns'
  let done := K - (k + 1)
  have hd1 : done + 1 = K - k := by omega
  have hw0 : 0 < w := by omega
  have hw16 : 16 ≤ w := by omega
  have hbW : BlockAt p oW wrCode := hb.left
  have hbS : BlockAt p (oW + 14) wrStep := by simpa [wrTail] using hb.right
  refine det_param _ (fun c => (c.data.mem, c.data.regs xF, c.data.regs xA, c.data.regs xS))
    (fun ms c => PreWr w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont done g c ∧
      c.data.mem = ms.1 ∧ c.data.regs xF = ms.2.1 ∧ c.data.regs xA = ms.2.2.1 ∧
      c.data.regs xS = ms.2.2.2)
    _ (fun c hc => ⟨hc, rfl, rfl, rfl, rfl⟩) (fun ⟨m, rF, rA, rS⟩ => ?_)
  by_cases hV : ∃ c, PreWr w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont done g c ∧
      c.data.mem = m ∧ c.data.regs xF = rF ∧ c.data.regs xA = rA ∧ c.data.regs xS = rS
  swap
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oW 19 19 id _).mono'
      (fun c hc => hV ⟨c, hc⟩) (fun _ _ _ h _ => h) le_rfl⟩
  obtain ⟨c0, hc0, hm0, hrF0, hrA0, hrS0⟩ := hV
  have hrF_lt : rF ≤ n₂ + 2 := by
    have hp0 := hc0.2.2.2.2.2.2.2.2.2.2.2.2.2
    simp only [PhaseSt, hrF0] at hp0
    split_ifs at hp0 <;> omega
  have hW := (wr_det (spec := spec) (M := M) oW hbW (hp + 1) (9 * (1 + done)) g hw16 hg hfd
    (fits_mono hfP (by omega))).mono'
    (Pre' := fun c => PreWr w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont done g c ∧
      c.data.mem = m ∧ c.data.regs xF = rF ∧ c.data.regs xA = rA ∧ c.data.regs xS = rS)
    (Q' := fun _ c' => c'.queries = q0 ∧ c'.data.mem = memW w m (hp + 1) (9 * (1 + done)) g ∧
      c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧ c'.data.regs xW = w ∧
      c'.data.regs xMask = 2 ^ w - 1 ∧ c'.data.regs xB = 511 ∧ c'.data.regs xD = hp + 1 ∧
      c'.data.regs xP = 9 * (1 + done) ∧ c'.data.regs xE = 9 * ns' ∧
      c'.data.regs xF = rF ∧ c'.data.regs xA = rA ∧ c'.data.regs xS = rS)
    (fun c ⟨hc, _⟩ => ⟨hc.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    (fun c _ ⟨hc, hm, hF', hA', hS'⟩ ⟨hq, hmw, hkeep⟩ => by
      obtain ⟨hq0, hfp, hhp, hW', hMk, hB', hD', hP', hE', _⟩ := hc
      refine ⟨by rw [hq, hq0], by rw [hmw, hm], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hkeep regFp (by decide), hfp]
      · rw [hkeep regHp (by decide), hhp]
      · rw [hkeep xW (by decide), hW']
      · rw [hkeep xMask (by decide), hMk]
      · rw [hkeep xB (by decide), hB']
      · rw [hkeep xD (by decide), hD']
      · rw [hkeep xP (by decide), hP']
      · rw [hkeep xE (by decide), hE']
      · rw [hkeep xF (by decide), hF']
      · rw [hkeep xA (by decide), hA']
      · rw [hkeep xS (by decide), hS']) le_rfl
  have hS : DetB (spec := spec) w M p (oW + 14) 5
      (fun c => c.queries = q0 ∧ c.data.mem = memW w m (hp + 1) (9 * (1 + done)) g ∧
        c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
        c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧ c.data.regs xD = hp + 1 ∧
        c.data.regs xP = 9 * (1 + done) ∧ c.data.regs xE = 9 * ns' ∧
        c.data.regs xF = rF ∧ c.data.regs xA = rA ∧ c.data.regs xS = rS)
      (execs wrStep)
      (fun _ c' => SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont k c') 5 := by
    refine (det_straight (spec := spec) (w := w) (M := M) (p := p) wrStep (oW + 14) hbS).mono'
      (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
    · obtain ⟨_, _, _, _, _, _, _, _, hP', hE', hF', _, hS'⟩ := hc
      simp +decide only [wrStep, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
        set_regs, set_mem, Function.update_apply, ite_true, ite_false, hP', hE', hF', hS',
        true_and, and_true]
      exact ⟨fits_64 hw (by norm_num), fits_mono hfP (by omega), fits_64 hw (by omega),
        fits_64 hw (by omega), fits_64 hw (by norm_num)⟩
    · obtain ⟨hq, hm', hfp, hhp, hW', hMk, hB', hD', hP', hE', hF', hA', hS'⟩ := hc
      have hlow0 := hc0.2.2.2.2.2.2.2.2.2.2.1
      have hcopy0 := hc0.2.2.2.2.2.2.2.2.2.2.2.1
      have hinv0 := hc0.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hph0 := hc0.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [hm0] at hlow0 hcopy0 hinv0
      simp only [PhaseSt, hrF0, hrA0, hrS0] at hph0
      show SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont k _
      simp only [SpqrInv]
      rw [show N₁ + N₂ + ns' - k = done + 1 from hd1.symm]
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (try simp +decide only [wrStep, execs_cons, execs_nil, exec, RAMBinOp.eval,
        set_regs, set_mem, Function.update_apply, ite_true, ite_false, hq, hfp, hhp, hW',
        hMk, hB', hD', hP', hE', hF', hA', hS', execs_queries])
      · omega
      · split_ifs at hph0
        · obtain ⟨rfl, -, -⟩ := hph0
          have : k ≠ 0 := by omega
          omega
        · obtain ⟨rfl, -, -⟩ := hph0
          have : k ≠ 0 := by omega
          omega
        · obtain ⟨rfl, -, rfl⟩ := hph0
          have : 9 * ns' - 9 * (done + 1 - N₁ - N₂) + 0 = 9 * k := by omega
          omega
      · intro x hx
        have hzd := Nat.zero_le (9 * (1 + done) / w)
        rw [hm', memW_other (w := w) m (hp + 1) (9 * (1 + done)) g x (by omega) (by omega)]
        exact hlow0 x hx
      · intro i hi
        rw [hm']
        by_cases hiP : i < 9 * (1 + done)
        · rw [sb_memW_lt hw0 _ _ _ _ _ hiP]
          exact hcopy0 i hiP
        · obtain ⟨t, rfl⟩ : ∃ t, i = 9 * (1 + done) + t := ⟨i - 9 * (1 + done), by omega⟩
          rw [sb_memW_field hw0 _ _ _ _ _ (by omega) hinv0]
          exact hbits t (by omega)
      · rw [hm']
        have := memW_inv hw0 m (hp + 1) (9 * (1 + done)) g 9 (by omega) hg hinv0
        rwa [show 9 * (1 + done) + 9 = 9 * (1 + (done + 1)) by omega] at this
      · simp +decide only [PhaseSt, wrStep, execs_cons, execs_nil, exec, set_regs,
          Function.update_apply, ite_false, hF', hA', hS']
        exact hph0
  exact ⟨_, (det_seq hW hS (fun _ _ _ hq => hq)).mono' (fun _ h => h)
    (fun _ _ _ hq _ => hq.2) le_rfl⟩

set_option linter.unusedSimpArgs false in
/-- Phase-2 arm (`sfxArm`, `xF = 0`): reads field `j = done - N₁ - N₂` of `sfx`. -/
theorem sfxArm_det (o : Nat) (hb : BlockAt p o sfxArm)
    (fp hp n₁ n₂ N₁ N₂ pSfx ns' : Nat) (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool)
    (done : Nat) (hw : 64 ≤ w) (hd : N₁ + N₂ ≤ done) (hdK : done < N₁ + N₂ + ns')
    (hns64 : ns' ≤ 64)
    (hsrc0 : pSfx + 1 + 9 * (done - N₁ - N₂) / w + 1 ≤ hp)
    (hfp : Fits w hp) :
    let j := done - N₁ - N₂
    let g := rdVal w (m0 (pSfx + 1 + 9 * j / w)) (m0 (pSfx + 1 + 9 * j / w + 1)) (9 * j % w) 9
    ∃ fn, DetB (spec := spec) w M p o 21
      (fun c => SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont (N₁ + N₂ + ns' - done) c) fn
      (fun _ c' => PreWr w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont done g c') 21 := by
  intro j g
  have hw16 : 16 ≤ w := by omega
  have hbR : BlockAt p o rdCode := hb.left
  have hbA : BlockAt p (o + 19) [.const u5 9, .bin .add xS xS u5] := by
    simpa [sfxArm] using hb.right
  have hfa : Fits w (pSfx + 1 + 9 * j / w + 1) := fits_mono hfp (by dsimp only [j]; omega)
  have hfS : Fits w (9 * j) := fits_64 hw (by dsimp only [j]; omega)
  have h1 := (rd_det (spec := spec) (M := M) o hbR (pSfx + 1) (9 * j) hw16 hfa hfS).mono'
    (Pre' := fun c => SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont (N₁ + N₂ + ns' - done) c)
    (Q' := fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = g) ∧
      SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont (N₁ + N₂ + ns' - done) c)
    (fun c hc => by
      have hd' : N₁ + N₂ + ns' - (N₁ + N₂ + ns' - done) = done := by omega
      obtain ⟨_, _, _, _, hW', hMk, hB', _, _, _, _, _, _, _, _, hph⟩ := hc
      rw [hd'] at hph
      simp only [PhaseSt, show ¬ done < N₁ by omega, show ¬ done < N₁ + N₂ by omega,
        ite_false] at hph
      exact ⟨hW', hMk, hph.2.1, hph.2.2, hB'⟩)
    (fun c _ hc ⟨hq, hm, hkeep, hu3⟩ => by
      have hlow := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hlow _ (by dsimp only [j]; omega), hlow _ (by dsimp only [j]; omega)] at hu3
      exact ⟨⟨hq, hm, hkeep, hu3⟩, hc⟩) le_rfl
  have h2 : DetB (spec := spec) w M p (o + 19) 2
      (fun c => (∃ c0, (c.queries = c0.queries ∧ c.data.mem = c0.data.mem ∧ Keep c0 c ∧
          c.data.regs u3 = g) ∧
        SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont (N₁ + N₂ + ns' - done) c0))
      (execs [.const u5 9, .bin .add xS xS u5])
      (fun _ c' => PreWr w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont done g c') 2 := by
    refine (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [.const u5 9, .bin .add xS xS u5] (o + 19) hbA).mono'
      (fun c ⟨c0, ⟨_, _, hkeep, _⟩, hc0⟩ => ?_)
      (fun c _ ⟨c0, ⟨hq, hm, hkeep, hu3⟩, hc0⟩ _ => ?_) le_rfl
    · have hd' : N₁ + N₂ + ns' - (N₁ + N₂ + ns' - done) = done := by omega
      have hph := hc0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      simp only [PhaseSt, hd', show ¬ done < N₁ by omega, show ¬ done < N₁ + N₂ by omega,
        ite_false] at hph
      have hS' : c.data.regs xS = 9 * j := by rw [hkeep xS (by decide)]; exact hph.2.2
      simp +decide only [SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
        Function.update_apply, ite_true, ite_false, hS', true_and, and_true]
      exact ⟨fits_64 hw (by norm_num), fits_64 hw (by dsimp only [j]; omega)⟩
    · have hd' : N₁ + N₂ + ns' - (N₁ + N₂ + ns' - done) = done := by omega
      obtain ⟨_, hq0, hfp0, hhp0, hW0, hMk0, hB0, hD0, hP0, hE0, _, _, hlow0, hcp0, hinv0, hph0⟩ :=
        hc0
      rw [hd'] at hP0 hcp0 hinv0 hph0
      simp only [PhaseSt, show ¬ done < N₁ by omega, show ¬ done < N₁ + N₂ by omega,
        ite_false] at hph0
      have hF' : c.data.regs xF = 0 := by rw [hkeep xF (by decide)]; exact hph0.1
      have hA' : c.data.regs xA = pSfx + 1 := by rw [hkeep xA (by decide)]; exact hph0.2.1
      have hS' : c.data.regs xS = 9 * j := by rw [hkeep xS (by decide)]; exact hph0.2.2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp +decide only [execs_cons, execs_nil, exec, execs_queries, hq, hq0]
      · simp +decide only [execs_cons, execs_nil, exec, set_regs, Function.update_apply,
          ite_false]; rw [hkeep regFp (by decide), hfp0]
      · simp +decide only [execs_cons, execs_nil, exec, set_regs, Function.update_apply,
          ite_false]; rw [hkeep regHp (by decide), hhp0]
      · simp +decide only [execs_cons, execs_nil, exec, set_regs, Function.update_apply,
          ite_false]; rw [hkeep xW (by decide), hW0]
      · simp +decide only [execs_cons, execs_nil, exec, set_regs, Function.update_apply,
          ite_false]; rw [hkeep xMask (by decide), hMk0]
      · simp +decide only [execs_cons, execs_nil, exec, set_regs, Function.update_apply,
          ite_false]; rw [hkeep xB (by decide), hB0]
      · simp +decide only [execs_cons, execs_nil, exec, set_regs, Function.update_apply,
          ite_false]; rw [hkeep xD (by decide), hD0]
      · simp +decide only [execs_cons, execs_nil, exec, set_regs, Function.update_apply,
          ite_false]; rw [hkeep xP (by decide), hP0]
      · simp +decide only [execs_cons, execs_nil, exec, set_regs, Function.update_apply,
          ite_false]; rw [hkeep xE (by decide), hE0]
      · simp +decide only [execs_cons, execs_nil, exec, set_regs, Function.update_apply,
          ite_false, hu3]
      · simp +decide only [execs_cons, execs_nil, exec, set_mem, hm]; exact hlow0
      · simp +decide only [execs_cons, execs_nil, exec, set_mem, hm]; exact hcp0
      · simp +decide only [execs_cons, execs_nil, exec, set_mem, hm]; exact hinv0
      · simp only [PhaseSt, show ¬ done + 1 < N₁ by omega, show ¬ done + 1 < N₁ + N₂ by omega,
          ite_false]
        simp +decide only [execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          Function.update_apply, ite_true, ite_false, hF', hA', hS']
        refine ⟨trivial, trivial, by dsimp only [j]; omega⟩
  exact ⟨_, (det_seq h1 h2 (fun c _ _ hq => ⟨c, hq⟩)).mono' (fun _ h => h)
    (fun _ _ _ hq => hq.2) le_rfl⟩

set_option linter.unusedSimpArgs false in
/-- Varint arm (`varArm`, `0 < xF`): handles all 4 varint subcases (`done < N₁ + N₂`). -/
theorem varArm_det (o : Nat) (hb : BlockAt p o (varArm o))
    (fp hp n₁ n₂ N₁ N₂ pSfx ns' : Nat) (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool)
    (done : Nat) (hw : 64 ≤ w) (hd : done < N₁ + N₂) (hN1 : 1 ≤ N₁) (hN2 : 1 ≤ N₂)
    (hn₁ : n₁ < 2 ^ 64) (hn₂ : n₂ < 2 ^ 32)
    (h10 : n₁ / 128 ^ (N₁ - 1) < 128) (h1S : ∀ i, i + 1 < N₁ → 128 ≤ n₁ / 128 ^ i)
    (h20 : n₂ / 128 ^ (N₂ - 1) < 128) (h2S : ∀ i, i + 1 < N₂ → 128 ≤ n₂ / 128 ^ i) :
    let g := if done < N₁ then 2 * vbyte n₁ done + 1 else 2 * vbyte n₂ (done - N₁) + 1
    ∃ fn, DetB (spec := spec) w M p o 17
      (fun c => SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont (N₁ + N₂ + ns' - done) c) fn
      (fun _ c' => PreWr w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont done g c') 17 := by
  intro g
  have hd' : N₁ + N₂ + ns' - (N₁ + N₂ + ns' - done) = done := by omega
  have hbPre : BlockAt p o varPre := hb.left.left
  have hbMid : BlockAt p (o + 4) (varMid (o + 4)) := by simpa [varPre] using hb.left.right
  have hbPost : BlockAt p (o + 15) varPost := by
    have h := hb.right
    simp only [List.length_append, varPre_length, varMid_length] at h
    exact h
  set v := if done < N₁ then n₁ / 128 ^ done else n₂ / 128 ^ (done - N₁)
  set f0 := if done < N₁ then n₂ + 2 else 1
  have hvlt : v < 2 ^ 64 := by
    dsimp only [v]; split_ifs
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) hn₁
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hn₂ (by norm_num))
  -- Common state predicate for middle blocks
  let MidPre (c : RAMCfg numRegs) : Prop :=
    c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
    c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧
    c.data.regs xD = hp + 1 ∧ c.data.regs xP = 9 * (1 + done) ∧ c.data.regs xE = 9 * ns' ∧
    c.data.regs xF = f0 ∧ c.data.regs xA = v / 128 ∧ c.data.regs xS = pSfx + 1 ∧
    c.data.regs u1 = 128 ∧ c.data.regs u3 = v % 128 ∧ c.data.regs u4 = 0 ∧ c.data.regs u5 = 1 ∧
    (∀ x, x ≤ hp → c.data.mem x = m0 x) ∧
    (∀ i, i < 9 * (1 + done) → sb w c.data.mem (hp + 1) i = cont i) ∧
    c.data.mem (hp + 1 + 9 * (1 + done) / w) < 2 ^ (9 * (1 + done) % w)
  let bval := if done < N₁ then vbyte n₁ done else vbyte n₂ (done - N₁)
  have hbval_lt : bval < 256 := by dsimp only [bval]; split_ifs <;> exact vbyte_lt _ _
  let MidPost (c : RAMCfg numRegs) : Prop :=
    c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
    c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧
    c.data.regs xD = hp + 1 ∧ c.data.regs xP = 9 * (1 + done) ∧ c.data.regs xE = 9 * ns' ∧
    c.data.regs u3 = bval ∧ c.data.regs u5 = 1 ∧
    (∀ x, x ≤ hp → c.data.mem x = m0 x) ∧
    (∀ i, i < 9 * (1 + done) → sb w c.data.mem (hp + 1) i = cont i) ∧
    c.data.mem (hp + 1 + 9 * (1 + done) / w) < 2 ^ (9 * (1 + done) % w) ∧
    PhaseSt n₁ n₂ N₁ N₂ pSfx (done + 1) c
  have hMP_goto : ∀ c pc', MidPost c → MidPost (goto c pc') := fun c pc' h => by
    simpa [MidPost, PhaseSt] using h
  -- Step 1: varPre (4 instrs)
  have hPre : DetB (spec := spec) w M p o 4
      (fun c => SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont (N₁ + N₂ + ns' - done) c)
      (execs varPre) (fun _ c' => MidPre c') 4 := by
    refine (det_straight (spec := spec) (w := w) (M := M) (p := p) varPre o hbPre).mono'
      (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hph⟩ := hc
      rw [hd'] at hph
      have hA' : c.data.regs xA = v := by
        simp only [PhaseSt, hd, ite_true] at hph; dsimp only [v]
        split_ifs at hph ⊢ with h1 <;> exact hph.2.1
      simp +decide only [varPre, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
        set_regs, Function.update_apply, ite_true, ite_false, hA', true_and, and_true]
      exact ⟨fits_64 hw (by norm_num), fits_64 hw (by norm_num),
        fits_64 hw (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num)),
        fits_64 hw (lt_of_le_of_lt (Nat.div_le_self _ _) hvlt)⟩
    · obtain ⟨_, hq, hfp, hhp, hW', hMk, hB', hD', hP', hE', hu4, _, hlow, hcp, hinv, hph⟩ := hc
      rw [hd'] at hP' hcp hinv hph
      have hFA : c.data.regs xF = f0 ∧ c.data.regs xA = v ∧ c.data.regs xS = pSfx + 1 := by
        simp only [PhaseSt, hd, ite_true] at hph; dsimp only [f0, v]
        split_ifs at hph ⊢ with h1 <;> exact hph
      obtain ⟨hF', hA', hS'⟩ := hFA
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (try simp +decide only [varPre, execs_cons, execs_nil, exec, RAMBinOp.eval,
        set_regs, set_mem, Function.update_apply, ite_true, ite_false, hq, hfp, hhp, hW', hMk, hB',
        hD', hP', hE', hu4, hF', hA', hS', execs_queries])
      all_goals assumption
  -- Step 2: varMid (o + 4) (11 instrs, ≤ 11 steps)
  have hMid : ∃ gM, DetB (spec := spec) w M p (o + 4) 11 MidPre gM (fun _ c' => MidPost c') 11 := by
    by_cases hvz : v / 128 = 0
    · -- Last byte of current varint (`xA == 0` true -> `lastIte (o + 7)`)
      have hbLast : BlockAt p (o + 4 + 1 + 2) (lastIte (o + 7)) := by
        have h' : BlockAt p (o + 4) ([RAMInstr.branch (.eq xA u4) (o + 4 + 1 + 2)] ++
            ([.bin .add u3 u3 u1] ++ ([RAMInstr.jump (o + 4 + 11)] ++ lastIte (o + 7)))) := hbMid
        have h := h'.right.right.right
        simp only [List.length_singleton] at h
        rw [show o + 4 + 1 + 1 + 1 = o + 4 + 1 + 2 by omega] at h
        exact h
      have hbval_eq : v % 128 = bval := by
        dsimp only [v, bval] at hvz ⊢
        split_ifs with h1
        · simp only [h1, ↓reduceIte] at hvz; unfold vbyte; rw [div_pow_succ, hvz]; omega
        · simp only [h1, ↓reduceIte] at hvz; unfold vbyte; rw [div_pow_succ, hvz]; omega
      have hLast : ∃ gL, DetB (spec := spec) w M p (o + 4 + 1 + 2) 8 MidPre gL
          (fun _ c' => MidPost c') 5 := by
        have hbLast' : BlockAt p (o + 7) (iteCode (.eq xF u5) p0End p1End (o + 7)) := by
          rwa [show o + 4 + 1 + 2 = o + 7 by omega] at hbLast
        by_cases hd1 : done < N₁
        · -- End of Phase 0 (`done + 1 = N₁`, `xF = n₂ + 2 ≠ 1` -> else `p0End`)
          have hdN1 : done + 1 = N₁ := by
            by_contra hne
            have := h1S done (by omega)
            dsimp only [v] at hvz; simp only [hd1, ↓reduceIte] at hvz; omega
          have hbE : BlockAt p (o + 7 + 1) p0End := by
            have h' : BlockAt p (o + 7) ([RAMInstr.branch (.eq xF u5) (o + 7 + 3 + 2)] ++
                (p0End ++ ([RAMInstr.jump (o + 7 + 8)] ++ p1End))) := hbLast'
            exact h'.right.left
          have hE : DetB (spec := spec) w M p (o + 7 + 1) 3 MidPre (execs p0End)
              (fun _ c' => MidPost c') 3 := by
            refine (det_straight (spec := spec) (w := w) (M := M) (p := p) p0End (o + 7 + 1)
              hbE).mono' (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
            · have hF' : c.data.regs xF = n₂ + 2 := by
                have := hc.2.2.2.2.2.2.2.2.2.1
                dsimp only [f0] at this; simpa [hd1] using this
              simp +decide only [p0End, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
                set_regs, Function.update_apply, ite_true, ite_false, hF', true_and, and_true]
              exact ⟨fits_64 hw (by norm_num), fits_64 hw (by omega)⟩
            · obtain ⟨hq, hfp, hhp, hW', hMk, hB', hD', hP', hE', hF', _, hS', _, hu3, _, hu5,
                hlow, hcp, hinv⟩ := hc
              dsimp only [f0] at hF'; simp only [hd1, ↓reduceIte] at hF'
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlow, hcp, hinv, ?_⟩
              all_goals (try simp +decide only [p0End, execs_cons, execs_nil, exec, RAMBinOp.eval,
                set_regs, set_mem, Function.update_apply, ite_true, ite_false, hq, hfp, hhp, hW',
                hMk, hB', hD', hP', hE', hF', hS', hu3, hu5, hbval_eq, execs_queries])
              simp +decide only [PhaseSt, hdN1, Nat.lt_irrefl, show N₁ < N₁ + N₂ by omega,
                Nat.sub_self, pow_zero, Nat.div_one, ite_true, ite_false, p0End, execs_cons,
                execs_nil, exec, RAMBinOp.eval, set_regs, Function.update_apply, hF', hS', hu5]
              exact ⟨trivial, by omega, trivial⟩
          obtain ⟨gL, hgL⟩ := ite_false_det (Pre := MidPre) (.eq xF u5) p0End p1End (o + 7)
            hbLast' hMP_goto hE
            (fun c _ hc => by
              have hF' := hc.2.2.2.2.2.2.2.2.2.1
              have hu5 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              dsimp only [f0] at hF'; simp only [hd1, ↓reduceIte] at hF'
              simp [condHolds, hF', hu5])
            (fun c _ hc => by simpa [MidPre] using hc)
          rw [show o + 4 + 1 + 2 = o + 7 by omega]
          exact ⟨gL, hgL⟩
        · -- End of Phase 1 (`done + 1 = N₁ + N₂`, `xF = 1` -> then `p1End`)
          have hdN2 : done + 1 = N₁ + N₂ := by
            by_contra hne
            have := h2S (done - N₁) (by omega)
            dsimp only [v] at hvz; simp only [hd1, ↓reduceIte] at hvz; omega
          have hbT : BlockAt p (o + 7 + 3 + 2) p1End := by
            have h' : BlockAt p (o + 7) ([RAMInstr.branch (.eq xF u5) (o + 7 + 3 + 2)] ++
                (p0End ++ ([RAMInstr.jump (o + 7 + 8)] ++ p1End))) := hbLast'
            have h := h'.right.right.right
            simp only [p0End_length, List.length_singleton] at h
            rw [show o + 7 + 1 + 3 + 1 = o + 7 + 3 + 2 by omega] at h
            exact h
          have hT : DetB (spec := spec) w M p (o + 7 + 3 + 2) 3 MidPre (execs p1End)
              (fun _ c' => MidPost c') 3 := by
            refine (det_straight (spec := spec) (w := w) (M := M) (p := p) p1End (o + 7 + 3 + 2)
              hbT).mono' (fun c _ => ?_) (fun c _ hc _ => ?_) le_rfl
            · simp +decide only [p1End, SafeAll, Safe, execs_cons, execs_nil, exec, set_regs,
                Function.update_apply, ite_true, ite_false, true_and, and_true]
              exact ⟨fits_64 hw (by norm_num), fits_64 hw (by norm_num)⟩
            · obtain ⟨hq, hfp, hhp, hW', hMk, hB', hD', hP', hE', _, _, hS', _, hu3, _, hu5,
                hlow, hcp, hinv⟩ := hc
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlow, hcp, hinv, ?_⟩
              all_goals (try simp +decide only [p1End, execs_cons, execs_nil, exec, set_regs,
                set_mem, Function.update_apply, ite_true, ite_false, hq, hfp, hhp, hW', hMk, hB',
                hD', hP', hE', hS', hu3, hu5, hbval_eq, execs_queries])
              simp only [PhaseSt, hdN2, show ¬ N₁ + N₂ < N₁ by omega, Nat.lt_irrefl, ite_false]
              simp +decide only [p1End, execs_cons, execs_nil, exec, set_regs,
                Function.update_apply, ite_true, ite_false, hS']
              exact ⟨trivial, trivial, by omega⟩
          obtain ⟨gL, hgL⟩ := ite_true_det (Pre := MidPre) (.eq xF u5) p0End p1End (o + 7)
            hbLast' hT
            (fun c _ hc => by
              have hF' := hc.2.2.2.2.2.2.2.2.2.1
              have hu5 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              dsimp only [f0] at hF'; simp only [hd1, ↓reduceIte] at hF'
              simp [condHolds, hF', hu5])
            (fun c _ hc => by simpa [MidPre] using hc)
          rw [show o + 4 + 1 + 2 = o + 7 by omega]
          exact ⟨gL, hgL⟩
      obtain ⟨gL, hgL⟩ := hLast
      obtain ⟨gM, hgM⟩ := ite_true_det (Pre := MidPre) (.eq xA u4) [.bin .add u3 u3 u1]
        (lastIte (o + 7)) (o + 4) hbMid hgL
        (fun c _ hc => by
          have hA' := hc.2.2.2.2.2.2.2.2.2.2.1
          have hu4 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          simp [condHolds, hA', hu4, hvz])
        (fun c _ hc => by simpa [MidPre] using hc)
      exact ⟨gM, hgM.mono' (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩
    · -- Continuation byte (`v / 128 > 0` -> else `[.bin .add u3 u3 u1]`)
      have hbval_eq : v % 128 + 128 = bval := by
        have h1_eq : 1 - (1 - v / 128) = 1 := by omega
        dsimp only [v, bval] at h1_eq ⊢
        split_ifs with h1
        · simp only [h1, ↓reduceIte] at h1_eq; unfold vbyte; rw [div_pow_succ, h1_eq]
        · simp only [h1, ↓reduceIte] at h1_eq; unfold vbyte; rw [div_pow_succ, h1_eq]
      have hbE : BlockAt p (o + 4 + 1) [.bin .add u3 u3 u1] := by
        have h' : BlockAt p (o + 4) ([RAMInstr.branch (.eq xA u4) (o + 4 + 1 + 2)] ++
            ([.bin .add u3 u3 u1] ++ ([RAMInstr.jump (o + 4 + 11)] ++ lastIte (o + 7)))) := hbMid
        exact h'.right.left
      have hE : DetB (spec := spec) w M p (o + 4 + 1) 1 MidPre (execs [.bin .add u3 u3 u1])
          (fun _ c' => MidPost c') 1 := by
        refine (det_straight (spec := spec) (w := w) (M := M) (p := p) [.bin .add u3 u3 u1]
          (o + 4 + 1) hbE).mono' (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
        · have hu1 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hu3 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          simp +decide only [SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
            Function.update_apply, ite_true, ite_false, hu1, hu3, true_and, and_true]
          exact fits_64 hw (by rw [hbval_eq]; omega)
        · obtain ⟨hq, hfp, hhp, hW', hMk, hB', hD', hP', hE', hF', hA', hS', hu1, hu3, _, hu5,
            hlow, hcp, hinv⟩ := hc
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlow, hcp, hinv, ?_⟩
          all_goals (try simp +decide only [execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
            set_mem, Function.update_apply, ite_true, ite_false, hq, hfp, hhp, hW', hMk, hB', hD',
            hP', hE', hu1, hu3, hu5, hbval_eq, execs_queries])
          by_cases hd1 : done < N₁
          · have hd1' : done + 1 < N₁ := by
              by_contra hge
              have hN : done = N₁ - 1 := by omega
              dsimp only [v] at hvz; simp only [hd1, ↓reduceIte] at hvz; rw [hN] at hvz
              exact hvz (Nat.div_eq_of_lt h10)
            dsimp only [f0, v] at hF' hA'; simp only [hd1, ↓reduceIte] at hF' hA'
            simp only [PhaseSt, hd1', ite_true]
            simp +decide only [execs_cons, execs_nil, exec, set_regs, Function.update_apply,
              ite_false, hF', hA', hS', div_pow_succ]
          · have hd2' : done + 1 < N₁ + N₂ := by
              by_contra hge
              have hN : done - N₁ = N₂ - 1 := by omega
              dsimp only [v] at hvz; simp only [hd1, ↓reduceIte, hN] at hvz
              exact hvz (Nat.div_eq_of_lt h20)
            dsimp only [f0, v] at hF' hA'; simp only [hd1, ↓reduceIte] at hF' hA'
            simp only [PhaseSt, show ¬ done + 1 < N₁ by omega, hd2', ite_true, ite_false]
            simp +decide only [execs_cons, execs_nil, exec, set_regs, Function.update_apply,
              ite_false, hF', hA', hS']
            rw [show done + 1 - N₁ = done - N₁ + 1 by omega, div_pow_succ]
            exact ⟨trivial, rfl, trivial⟩
      obtain ⟨gM, hgM⟩ := ite_false_det (Pre := MidPre) (.eq xA u4) [.bin .add u3 u3 u1]
        (lastIte (o + 7)) (o + 4) hbMid hMP_goto hE
        (fun c _ hc => by
          have hA' := hc.2.2.2.2.2.2.2.2.2.2.1
          have hu4 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          simp [condHolds, hA', hu4, hvz])
        (fun c _ hc => by simpa [MidPre] using hc)
      exact ⟨gM, hgM.mono' (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩
  -- Step 3: varPost (2 instrs): `u3 := 2 * bval + 1`
  have hPost : DetB (spec := spec) w M p (o + 15) 2 MidPost (execs varPost)
      (fun _ c' => PreWr w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont done g c') 2 := by
    refine (det_straight (spec := spec) (w := w) (M := M) (p := p) varPost (o + 15) hbPost).mono'
      (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
    · have hu3 := hc.2.2.2.2.2.2.2.2.2.1
      have hu5 := hc.2.2.2.2.2.2.2.2.2.2.1
      simp +decide only [varPost, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
        set_regs, Function.update_apply, ite_true, ite_false, hu3, hu5, true_and, and_true]
      exact ⟨fits_64 hw (by omega), fits_64 hw (by omega)⟩
    · obtain ⟨hq, hfp, hhp, hW', hMk, hB', hD', hP', hE', hu3, hu5, hlow, hcp, hinv, hph⟩ := hc
      have hg_eq : bval + bval + 1 = g := by
        dsimp only [bval, g]; split_ifs <;> omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlow, hcp, hinv, ?_⟩
      all_goals (try simp +decide only [varPost, execs_cons, execs_nil, exec, RAMBinOp.eval,
        set_regs, set_mem, Function.update_apply, ite_true, ite_false, hq, hfp, hhp, hW', hMk, hB',
        hD', hP', hE', hu3, hu5, hg_eq, execs_queries])
      simpa [PhaseSt, varPost, execs_cons, execs_nil, exec, set_regs, Function.update_apply]
        using hph
  obtain ⟨gM, hgM⟩ := hMid
  have h12 := det_seq hPre hgM (fun _ _ _ hq => hq)
  have h123 := det_seq h12 hPost (fun _ _ _ hq => hq.2)
  exact ⟨_, h123.mono' (fun _ h => h) (fun _ _ _ hq => hq.2) (by omega)⟩

/-- One iteration of `spqrBody` (`≤ 45` steps). -/
theorem spqrBody_det (oB : Nat) (hb : BlockAt p oB (spqrBody oB))
    (fp hp n₁ n₂ N₁ N₂ pSfx ns' : Nat) (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool)
    (k : Nat) (hw : 64 ≤ w) (hN1 : 1 ≤ N₁) (hN2 : 1 ≤ N₂)
    (hN1_10 : N₁ ≤ 10) (hN2_10 : N₂ ≤ 10) (hns64 : ns' ≤ 64)
    (hn₁ : n₁ < 2 ^ 64) (hn₂ : n₂ < 2 ^ 32)
    (h10 : n₁ / 128 ^ (N₁ - 1) < 128) (h1S : ∀ i, i + 1 < N₁ → 128 ≤ n₁ / 128 ^ i)
    (h20 : n₂ / 128 ^ (N₂ - 1) < 128) (h2S : ∀ i, i + 1 < N₂ → 128 ≤ n₂ / 128 ^ i)
    (hsrc : ∀ j, j < ns' → pSfx + 1 + 9 * j / w + 1 ≤ hp)
    (hfh : Fits w (hp + 1 + 9 * (1 + (N₁ + N₂ + ns')) / w + 1))
    (hc1 : ∀ j, j < N₁ → ∀ t, t < 9 → (2 * vbyte n₁ j + 1).testBit t = cont (9 * (1 + j) + t))
    (hc2 : ∀ j, j < N₂ → ∀ t, t < 9 →
      (2 * vbyte n₂ j + 1).testBit t = cont (9 * (1 + N₁ + j) + t))
    (hc3 : ∀ j, j < ns' → ∀ t, t < 9 →
      sb w m0 (pSfx + 1) (9 * j + t) = cont (9 * (1 + N₁ + N₂ + j) + t)) :
    ∃ fn, DetB (spec := spec) w M p oB 59
      (SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont (k + 1)) fn
      (fun _ c' => SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont k c') 45 := by
  let K := N₁ + N₂ + ns'
  by_cases hk : k < K
  swap
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oB 59 45 id _).mono'
      (fun c hc => by have := hc.1; omega) (fun _ _ _ h => h) le_rfl⟩
  let done := K - (k + 1)
  have hk_eq : K - done = k + 1 := by omega
  have hw0 : 0 < w := by omega
  have hzK := Nat.zero_le (9 * (1 + K) / w)
  have hfp : Fits w hp := fits_mono hfh (by dsimp only [K] at *; omega)
  have hfd : Fits w (hp + 1 + 9 * (1 + done) / w + 1) :=
    fits_mono hfh (by
      have := Nat.div_le_div_right (c := w) (show 9 * (1 + done) ≤ 9 * (1 + K) by omega)
      dsimp only [K, done] at *; omega)
  have hfP : Fits w (9 * (1 + (K - k))) := fits_64 hw (by dsimp only [K]; omega)
  have hbD : BlockAt p oB (dispIte oB) := hb.left
  have hbW : BlockAt p (oB + 40) wrTail := by simpa [dispIte] using hb.right
  by_cases hd : done < N₁ + N₂
  · -- Phase 0 or 1: `0 < xF` true -> `varArm (oB + 23)`
    let g := if done < N₁ then 2 * vbyte n₁ done + 1 else 2 * vbyte n₂ (done - N₁) + 1
    have hg9 : g < 2 ^ 9 := by
      dsimp only [g]; split_ifs <;> exact frame_lt _ (vbyte_lt _ _)
    have hbV : BlockAt p (oB + 21 + 2) (varArm (oB + 23)) := by
      have h' : BlockAt p oB ([RAMInstr.branch (.lt u4 xF) (oB + 21 + 2)] ++
          (sfxArm ++ ([RAMInstr.jump (oB + 40)] ++ varArm (oB + 23)))) := hbD
      have h := h'.right.right.right
      simp only [sfxArm_length, List.length_singleton] at h
      rw [show oB + 1 + 21 + 1 = oB + 21 + 2 by omega] at h
      exact h
    obtain ⟨gV, hgV⟩ := varArm_det (spec := spec) (M := M) (oB + 23) hbV fp hp n₁ n₂ N₁ N₂ pSfx
      ns' m0 q0 cont done hw hd hN1 hN2 hn₁ hn₂ h10 h1S h20 h2S
    dsimp only [K] at hk_eq
    rw [hk_eq] at hgV
    obtain ⟨gD, hgD⟩ := ite_true_det (Pre := SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont (k + 1))
      (.lt u4 xF) sfxArm (varArm (oB + 23)) oB hbD hgV
      (fun c _ hc => by
        have hu4 := hc.2.2.2.2.2.2.2.2.2.2.1
        have hph := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        simp only [PhaseSt] at hph
        have hFpos : 0 < c.data.regs xF := by
          split_ifs at hph <;> omega
        simp [condHolds, hu4, hFpos])
      (fun c _ hc => spqrInv_goto c _ hc)
    obtain ⟨gW, hgW⟩ := wrTail_det (spec := spec) (M := M) (oB + 40) hbW fp hp n₁ n₂ N₁ N₂ pSfx
      ns' m0 q0 cont k g hw hk hns64 hn₂ hg9 hfd hfP (fun t ht => by
        dsimp only [g]; split_ifs with h1
        · exact hc1 done h1 t ht
        · rw [show 1 + done = 1 + N₁ + (done - N₁) by omega]
          exact hc2 (done - N₁) (by omega) t ht)
    have hDW := det_seq hgD hgW (fun _ _ _ hq => hq)
    exact ⟨_, hDW.mono' (fun _ h => h) (fun _ _ _ hq => hq.2) (by omega)⟩
  · -- Phase 2: `xF = 0` -> `sfxArm`
    let j := done - N₁ - N₂
    have hj : j < ns' := by omega
    let g := rdVal w (m0 (pSfx + 1 + 9 * j / w)) (m0 (pSfx + 1 + 9 * j / w + 1)) (9 * j % w) 9
    have hg9 : g < 2 ^ 9 := rdVal_lt _ _ _ 9 (by omega)
    have hbS : BlockAt p (oB + 1) sfxArm := by
      have h' : BlockAt p oB ([RAMInstr.branch (.lt u4 xF) (oB + 21 + 2)] ++
          (sfxArm ++ ([RAMInstr.jump (oB + 40)] ++ varArm (oB + 23)))) := hbD
      exact h'.right.left
    obtain ⟨gS, hgS⟩ := sfxArm_det (spec := spec) (M := M) (oB + 1) hbS fp hp n₁ n₂ N₁ N₂ pSfx
      ns' m0 q0 cont done hw (by omega) (by omega) hns64 (hsrc j hj) hfp
    dsimp only [K] at hk_eq
    rw [hk_eq] at hgS
    obtain ⟨gD, hgD⟩ := ite_false_det (Pre := SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont (k + 1))
      (.lt u4 xF) sfxArm (varArm (oB + 23)) oB hbD preWr_goto hgS
      (fun c _ hc => by
        have hu4 := hc.2.2.2.2.2.2.2.2.2.2.1
        have hph : PhaseSt n₁ n₂ N₁ N₂ pSfx done c := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        simp only [PhaseSt, show ¬ done < N₁ by omega, show ¬ done < N₁ + N₂ by omega,
          ite_false] at hph
        simp [condHolds, hu4, hph.1])
      (fun c _ hc => spqrInv_goto c _ hc)
    obtain ⟨gW, hgW⟩ := wrTail_det (spec := spec) (M := M) (oB + 40) hbW fp hp n₁ n₂ N₁ N₂ pSfx
      ns' m0 q0 cont k g hw hk hns64 hn₂ hg9 hfd hfP (fun t ht => by
        rw [rdVal_sb hw0 m0 (pSfx + 1) (9 * j) 9 t (by omega) ht,
          show 1 + done = 1 + N₁ + N₂ + j by omega]
        exact hc3 j hj t ht)
    have hDW := det_seq hgD hgW (fun _ _ _ hq => hq)
    exact ⟨_, hDW.mono' (fun _ h => h) (fun _ _ _ hq => hq.2) (by omega)⟩

set_option linter.unusedSimpArgs false in
theorem spqrClose_det (dst oC : Nat) (hb : BlockAt p oC (spqrClose dst))
    (fp hp hb0 n₁ n₂ N₁ N₂ pSfx ns' : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool)
    (hw : 64 ≤ w) (hL : bs.length = 9 * (1 + (N₁ + N₂ + ns')) + 1)
    (hlast : bs.getD (9 * (1 + (N₁ + N₂ + ns'))) false = false)
    (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp)
    (hfL : Fits w (9 * (1 + (N₁ + N₂ + ns')) + 1))
    (hfh : Fits w (hp + 9 * (1 + (N₁ + N₂ + ns')) / w + 2)) :
    DetB (spec := spec) w M p oC 9
      (SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 (fun i => bs.getD i false) 0)
      (execs (spqrClose dst))
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * (1 + (N₁ + N₂ + ns')) + 1) bs c') 9 := by
  let K := N₁ + N₂ + ns'
  let L := 9 * (1 + K) + 1
  have hw0 : 0 < w := by omega
  have hzK := Nat.zero_le (9 * (1 + (N₁ + N₂ + ns')) / w)
  have hfp : Fits w (fp + dst) := fits_mono hfh (by omega)
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (spqrClose dst) oC hb).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) le_rfl
  · obtain ⟨_, _, hF, hH, hW', _, _, hD', hP', _⟩ := hc
    simp only [Nat.sub_zero] at hP'
    simp +decide only [spqrClose, SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, hF, hH, hW', hD', hP',
      true_and, and_true]
    have hd := Nat.div_le_self (9 * (1 + (N₁ + N₂ + ns'))) w
    exact ⟨fits_64 hw (by norm_num), hfL, fits_mono hfL (by omega), fits_mono hfp (by omega),
      hfp, fits_mono hfh (by omega), fits_mono hfh (by omega)⟩
  · obtain ⟨_, hq, hF, hH, hW', _, _, hD', hP', _, _, _, hlow, hcp, hinv, _⟩ := hc
    simp only [Nat.sub_zero] at hP' hcp hinv
    have hfp0 : c.data.regs ⟨1, by decide⟩ = fp := hF
    have hhp0 : c.data.regs ⟨0, by decide⟩ = hp := hH
    set m' := Function.update (Function.update c.data.mem hp L) (fp + dst) hp
    have hm' : (execs (spqrClose dst) c).data.mem = m' := by
      simp +decide only [spqrClose, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, ite_true, ite_false, hF, hH, hW', hD', hP']
      rfl
    refine ⟨?_, ?_, ?_, fun x hx hne => ?_, ?_, ?_⟩
    · simp +decide only [spqrClose, execs_cons, execs_nil, exec, execs_queries, hq]
    · simp +decide only [spqrClose, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
        ite_false, hF, hfp0]
    · simp +decide only [spqrClose, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
        Function.update_apply, ite_true, ite_false, hH, hW', hD', hP']
      rw [wordsFor_eq hw0 (by dsimp only [L]; omega : 1 ≤ L)]
      have hLsub : L - 1 = 9 * (1 + (N₁ + N₂ + ns')) := by dsimp only [L, K]; omega
      rw [hLsub]; omega
    · rw [hm']
      simp only [m', Function.update_apply, hne, show x ≠ hp by omega, ite_false]
      exact hlow x (by omega)
    · rw [hm']
      simp only [m', Function.update_self]
    · refine ⟨?_, hhb, by rw [hL], ?_⟩
      · rw [hm', hL]
        simp only [m', Function.update_apply, show hp ≠ fp + dst by omega, ite_true, ite_false]
        rfl
      · rw [unpackWords_eq_iff_sb hw0]
        intro i hi
        have hzi := Nat.zero_le (i / w)
        have hsbm : sb w (execs (spqrClose dst) c).data.mem (hp + 1) i = sb w c.data.mem (hp + 1) i := by
          rw [hm']
          unfold sb
          dsimp only [m']
          rw [Function.update_of_ne (show hp + 1 + i / w ≠ fp + dst by omega),
            Function.update_of_ne (show hp + 1 + i / w ≠ hp by omega)]
        have hgd : bs[i] = bs.getD i false := by
          simp [List.getD, List.getElem?_eq_getElem hi]
        rw [hsbm, hgd]
        rw [hL] at hi
        by_cases hiP : i < 9 * (1 + (N₁ + N₂ + ns'))
        · exact hcp i hiP
        · have hiL : i = 9 * (1 + (N₁ + N₂ + ns')) := by omega
          subst hiL
          rw [hlast]
          exact testBit_false_of_lt_pow hinv le_rfl

/-- **`spqrAssembleMsg` finisher**: `(pEp, (pIdx, pSfx))` ↦ fresh blob
`encode (1#8 :: bs₁ ++ bs₂ ++ sfx.take 64)` in `spqrExtra = 4000` steps. -/
theorem spqr_det (dst o : Nat) (hb : BlockAt p o (spqrFin w dst o))
    (fp hp hb0 v v2 pEp pIdx pSfx : Nat) (m0 : Nat → Nat) (q0 f0 : Nat)
    (ep : BitVec 64) (idx : BitVec 32) (bs₁ bs₂ sfx : List (BitVec 8))
    (hw : 64 ≤ w)
    (hv : m0 (fp + (dst + 1)) = v) (hv2 : m0 (v + 1) = v2)
    (hpEp : m0 v = pEp) (hpIdx : m0 v2 = pIdx) (hpSfx : m0 (v2 + 1) = pSfx)
    (hvp : v + 2 ≤ hp) (hv2p : v2 + 2 ≤ hp) (hEpP : pEp + 2 ≤ hp) (hIdxP : pIdx + 2 ≤ hp)
    (hrEp : ep.toNat = m0 (pEp + 1) % 2 ^ 64) (hrIdx : idx.toNat = m0 (pIdx + 1) % 2 ^ 32)
    (hbSfx : BlobAt w m0 hb0 hp pSfx (BitCodec.encode sfx))
    (hdst : fp + (dst + 1) < hb0) (hhb : hb0 ≤ hp)
    (hfSfx : Fits w (9 * sfx.length + 1))
    (hfit : Fits w (hp + spqrExtra))
    (hN1 : 1 ≤ bs₁.length ∧ bs₁.length ≤ 10)
    (hb1 : ∀ j (hj : j < bs₁.length), (bs₁[j]'hj).toNat = vbyte ep.toNat j)
    (h10 : ep.toNat / 128 ^ (bs₁.length - 1) < 128)
    (h1S : ∀ i, i + 1 < bs₁.length → 128 ≤ ep.toNat / 128 ^ i)
    (hN2 : 1 ≤ bs₂.length ∧ bs₂.length ≤ 10)
    (hb2 : ∀ j (hj : j < bs₂.length), (bs₂[j]'hj).toNat = vbyte idx.toNat j)
    (h20 : idx.toNat / 128 ^ (bs₂.length - 1) < 128)
    (h2S : ∀ i, i + 1 < bs₂.length → 128 ≤ idx.toNat / 128 ^ i) :
    let out := (1#8 : BitVec 8) :: (bs₁ ++ bs₂ ++ sfx.take 64)
    ∃ g, DetB (spec := spec) w M p o 111 (ProPre fp hp m0 q0 f0) g
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * out.length + 1) (BitCodec.encode out) c')
      spqrExtra := by
  intro out
  have hw0 : 0 < w := by omega
  obtain ⟨hLsfx, _, hsfxH⟩ := blob_facts hw0 hbSfx
  let N₁ := bs₁.length
  let N₂ := bs₂.length
  let ns := sfx.length
  let ns' := min ns 64
  let K := N₁ + N₂ + ns'
  have hzSfx := Nat.zero_le (9 * ns / w)
  have htk : (sfx.take 64).length = ns' := by rw [List.length_take, Nat.min_comm]
  have hout_len : out.length = 1 + K := by
    simp only [out, List.length_cons, List.length_append, htk]; dsimp only [K, N₁, N₂]; omega
  have hns64 : ns' ≤ 64 := Nat.min_le_right _ _
  have hK84 : K ≤ 84 := by dsimp only [K, N₁, N₂]; omega
  have hfp : Fits w hp := fits_mono hfit (by unfold spqrExtra; omega)
  have h99 : (true :: BitCodec.encode (1#8 : BitVec 8)).length = 9 := by simp [BitCodec.encode]
  have hfl_out : fl out =
      (true :: BitCodec.encode (1#8 : BitVec 8)) ++ fl bs₁ ++ fl bs₂ ++ fl (sfx.take 64) := by
    simp only [out, fl_cons, fl_append, List.append_assoc]
  have hc0 : ∀ i, i < 9 → (3 : Nat).testBit i = (BitCodec.encode out).getD i false := by
    intro i hi
    rw [enc_gD_fl out (by rw [hout_len]; omega), hfl_out, List.append_assoc, List.append_assoc,
      gD_app_l (by rw [h99]; exact hi), byte1_testBit i hi]
  have hc1 : ∀ j, j < N₁ → ∀ t, t < 9 →
      (2 * vbyte ep.toNat j + 1).testBit t = (BitCodec.encode out).getD (9 * (1 + j) + t) false := by
    intro j hj t ht
    rw [vB_testBit_frame _ _ _ ht, ← fl_vbyte_getD bs₁ ep.toNat hb1 (9 * j + t) (by omega),
      enc_gD_fl out (by rw [hout_len]; omega), hfl_out,
      show (true :: BitCodec.encode (1#8 : BitVec 8)) ++ fl bs₁ ++ fl bs₂ ++ fl (sfx.take 64) =
        (true :: BitCodec.encode (1#8 : BitVec 8)) ++ (fl bs₁ ++ (fl bs₂ ++ fl (sfx.take 64))) by
        simp [List.append_assoc],
      gD_app_r (by rw [h99]; omega), h99,
      gD_app_l (by rw [fl_length]; dsimp only [N₁] at hj; omega),
      show 9 * (1 + j) + t - 9 = 9 * j + t by omega]
  have hc2 : ∀ j, j < N₂ → ∀ t, t < 9 →
      (2 * vbyte idx.toNat j + 1).testBit t =
        (BitCodec.encode out).getD (9 * (1 + N₁ + j) + t) false := by
    intro j hj t ht
    rw [vB_testBit_frame _ _ _ ht, ← fl_vbyte_getD bs₂ idx.toNat hb2 (9 * j + t) (by omega),
      enc_gD_fl out (by rw [hout_len]; omega), hfl_out, List.append_assoc,
      gD_app_r (by rw [List.length_append, h99, fl_length]; dsimp only [N₁]; omega),
      List.length_append, h99, fl_length,
      gD_app_l (by rw [fl_length]; dsimp only [N₁, N₂] at hj ⊢; omega),
      show 9 * (1 + N₁ + j) + t - (9 + 9 * bs₁.length) = 9 * j + t by dsimp only [N₁]; omega]
  have hc3 : ∀ j, j < ns' → ∀ t, t < 9 →
      sb w m0 (pSfx + 1) (9 * j + t) =
        (BitCodec.encode out).getD (9 * (1 + N₁ + N₂ + j) + t) false := by
    intro j hj t ht
    have hjn : 9 * j + t < 9 * sfx.length := by
      have := Nat.min_le_left sfx.length 64; dsimp only [ns', ns] at hj; omega
    rw [sb_blob_fl hw0 hbSfx _ hjn, enc_gD_fl out (by rw [hout_len]; omega), hfl_out,
      gD_app_r (by rw [List.length_append, List.length_append, h99, fl_length, fl_length]
                   dsimp only [N₁, N₂]; omega),
      List.length_append, List.length_append, h99, fl_length, fl_length,
      show 9 * (1 + N₁ + N₂ + j) + t - (9 + 9 * bs₁.length + 9 * bs₂.length) = 9 * j + t by
        dsimp only [N₁, N₂]; omega,
      fl_take, gD_take (by dsimp only [ns', ns] at hj; omega)]
  -- Block decomposition
  have hbP : BlockAt p o (spqrPro dst w) := hb.left.left
  have hbL : BlockAt p (o + 41) (spqrLoop (o + 41)) := by
    have h := hb.left.right; rwa [spqrPro_length] at h
  have hbC : BlockAt p (o + 102) (spqrClose dst) := by
    have h := hb.right
    simp only [List.length_append, spqrPro_length, spqrLoop_length] at h
    exact h
  -- 1. Prologue
  have hP := spqrPro_det (spec := spec) (M := M) dst o hbP
    fp hp v v2 pEp pIdx pSfx (m0 (pEp + 1)) (m0 (pIdx + 1)) ep.toNat idx.toNat N₁ N₂ ns ns' f0
    m0 q0 (fun i => (BitCodec.encode out).getD i false) hw hv hpEp rfl hv2 hpIdx rfl hpSfx hLsfx
    hrEp hrIdx rfl hN1.1 hN2.1 hc0
    (fits_mono hfp (by omega)) (fits_mono hfp (by omega)) (fits_mono hfp (by omega))
    (fits_mono hfp (by omega)) (fits_mono hfp (by omega))
    (fits_mono hfp (by dsimp only [ns] at hzSfx; omega))
    hfSfx (fits_mono hfit (by unfold spqrExtra; omega))
  -- 2. Loop via `det_loopK`
  have hbL' : BlockAt p (o + 41) ([RAMInstr.branch (.eq u1 u4) (o + 41 + 59 + 2)] ++
      (spqrBody (o + 41 + 1) ++ [RAMInstr.jump (o + 41)])) := hbL
  have hbr : p[o + 41]? = some (.branch (.eq u1 u4) (o + 41 + 59 + 2)) := hbL'.left.singleton
  have hj : p[o + 41 + 1 + 59]? = some (.jump (o + 41)) := by
    have h := hbL'.right.right
    simp only [List.length_singleton, spqrBody_length] at h
    exact h.singleton
  have hbody : BlockAt p (o + 41 + 1) (spqrBody (o + 41 + 1)) := by
    have h := hbL'.right.left
    simp only [List.length_singleton] at h
    exact h
  have hdK : 9 * (1 + K) / w ≤ 766 := le_trans (Nat.div_le_self _ _) (by omega)
  obtain ⟨gL, hL⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p) (fun _ => 45)
    (.eq u1 u4)
    (SpqrInv w fp hp ep.toNat idx.toNat N₁ N₂ pSfx ns' m0 q0
      (fun i => (BitCodec.encode out).getD i false))
    (fun c => (9 * (1 + K) - c.data.regs xP) / 9)
    hbr hj
    (fun _ c pc' h => spqrInv_goto c pc' h)
    (fun c _ hc => by
      have hu4 := hc.2.2.2.2.2.2.2.2.2.2.1
      have hu1 := (hc.2.2.2.2.2.2.2.2.2.2.2.1).2 rfl
      simp [condHolds, hu1, hu4])
    (fun k c _ hc => by
      have hu4 := hc.2.2.2.2.2.2.2.2.2.2.1
      have hu1 : c.data.regs u1 ≠ 0 := fun h0 => by
        have := (hc.2.2.2.2.2.2.2.2.2.2.2.1).1 h0; omega
      simp [condHolds, hu1, hu4])
    (fun k c hc => by
      have hk := hc.1
      have hP' := hc.2.2.2.2.2.2.2.2.1
      rw [hP']; dsimp only [K] at *; omega)
    (fun k => spqrBody_det (spec := spec) (M := M) (o + 41 + 1) hbody fp hp ep.toNat idx.toNat
      N₁ N₂ pSfx ns' m0 q0 (fun i => (BitCodec.encode out).getD i false) k hw hN1.1 hN2.1
      hN1.2 hN2.2 hns64 ep.isLt idx.isLt h10 h1S h20 h2S
      (fun j hj => by
        have : 9 * j / w ≤ 9 * sfx.length / w :=
          Nat.div_le_div_right (by have := Nat.min_le_left sfx.length 64; dsimp only [ns', ns] at hj; omega)
        omega)
      (fits_mono hfit (by dsimp only [K] at hdK; unfold spqrExtra; omega)) hc1 hc2 hc3)
    K
  -- 3. Close
  have hC := spqrClose_det (spec := spec) (M := M) dst (o + 102) hbC fp hp hb0 ep.toNat idx.toNat
    N₁ N₂ pSfx ns' m0 q0 (BitCodec.encode out) hw
    (by rw [enc_len, hout_len])
    (by
      have := enc_gD_last out
      rwa [hout_len] at this)
    (by omega) hhb
    (fits_64 hw (by dsimp only [K] at hK84; omega))
    (fits_mono hfit (by dsimp only [K] at hdK; unfold spqrExtra; omega))
  rw [hout_len]
  have h1 := det_seq hP hL (fun _ _ _ hq => hq)
  have h2 := det_seq h1 hC (fun _ _ _ hq => hq.2)
  refine ⟨_, h2.mono' (fun _ h => h) (fun _ _ _ hq => hq.2) ?_⟩
  rw [loopT_const]
  unfold spqrExtra
  omega

end Blocks

end Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
