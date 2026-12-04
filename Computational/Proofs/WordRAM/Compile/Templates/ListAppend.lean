/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.Lists  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Loop  -- proof-setup: allow-public-import

/-!
# Templates.ListAppend: the bounded list append `appendL K a b`

Untrusted. Code and `ExprOK` lemma for `appendL K a b`, whose value is `(a ++ b).take K`.

`a` evaluates into slot `dst + 1` and `b` into slot `dst + 2` (`Loop.binaryBlock`), then the
finisher `appendLTail` (37 instructions, time `10 * K + 28`):

* setup (23 steps): `n₁ := min K |a|`, `n := min K (|a| + |b|)` (computed as
  `K - ((K - n₁) - |b|)`, never forming `|a| + |b|`), a fresh header `H = [n, ?]`;
* a counted loop (`Loop.loop_det`, `n₁ ≤ K` iterations of an 8-step body): copy the next cell of
  `a` to a fresh cell `[head, ?]` and link it from the previous `next` field (initially `H + 1`);
* fin (4 steps): link the last `next` field to the cell chain of `b`, store `H` to slot `dst`.

The first `n₁` cells are fresh copies of `a`'s cells, the remaining ones are `b`'s own cells.
Fresh words: `2 + 2 * n₁ ≤ 10 * K + 28`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.ListAppend

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr exprFitsW
  cellPtr)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe AgreeOn Repr_transfer
  cellPtr_congr cellPtr_succ execs_queries)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost seq_det straight_det)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (pre_fits)
open Computational.Proofs.WordRAM.Compile.Templates.Loop (loopCode loopCode_length loopFn
  loopFn_queries loop_det binaryBlock)

/-! ## Scratch registers -/

/-- Scratch register 2. -/
@[expose] def r2 : Fin numRegs := ⟨2, by decide⟩
/-- Scratch register 3. -/
@[expose] def r3 : Fin numRegs := ⟨3, by decide⟩
/-- Scratch register 4. -/
@[expose] def r4 : Fin numRegs := ⟨4, by decide⟩
/-- Scratch register 5. -/
@[expose] def r5 : Fin numRegs := ⟨5, by decide⟩
/-- Scratch register 6. -/
@[expose] def r6 : Fin numRegs := ⟨6, by decide⟩
/-- Scratch register 7. -/
@[expose] def r7 : Fin numRegs := ⟨7, by decide⟩
/-- Scratch register 8. -/
@[expose] def r8 : Fin numRegs := ⟨8, by decide⟩
/-- Scratch register 9. -/
@[expose] def r9 : Fin numRegs := ⟨9, by decide⟩
/-- Scratch register 10. -/
@[expose] def r10 : Fin numRegs := ⟨10, by decide⟩
/-- Scratch register 11. -/
@[expose] def r11 : Fin numRegs := ⟨11, by decide⟩
/-- Scratch register 12. -/
@[expose] def r12 : Fin numRegs := ⟨12, by decide⟩
/-- Scratch register 13. -/
@[expose] def r13 : Fin numRegs := ⟨13, by decide⟩
/-- Scratch register 14. -/
@[expose] def r14 : Fin numRegs := ⟨14, by decide⟩
/-- Scratch register 15. -/
@[expose] def r15 : Fin numRegs := ⟨15, by decide⟩

/-! ## Representation lemmas -/

theorem cellPtr_add (m : Nat → Nat) :
    ∀ (a b p : Nat), cellPtr m p (a + b) = cellPtr m (cellPtr m p a) b
  | 0, b, p => by simp [cellPtr]
  | a + 1, b, p => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [cellPtr]
    exact cellPtr_add m a b _

section ReprLemmas

variable {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)

/-- **Append representation.** `xa` represents `la` and `xb` represents `lb` (window
`[hb, H)`); memory agrees on `[hb, H)`; the fresh header `H` holds `min K (|la| + |lb|)`, the
fresh cells `H + 1 + 2 i` (`i < n₁ = min K |la|`) link to `H + 2 + 2 i`, which hold the heads of
`la`; the last link `H + 1 + 2 n₁` is `lb`'s chain. Then `H` represents `(la ++ lb).take K`. -/
theorem repr_append {t : Ty S} {hb H K n1 xa xb : Nat} {m mF : Nat → Nat}
    {la lb : List t.denote}
    (hra : Repr w enc hb H m (.list t) la xa) (hrb : Repr w enc hb H m (.list t) lb xb)
    (hag : AgreeOn hb H m mF) (hK : Fits w K) (hn1 : n1 = min K la.length)
    (h0 : mF H = min K (la.length + lb.length))
    (hc : ∀ i, i < n1 → mF (H + 1 + 2 * i) = H + 2 + 2 * i ∧
      mF (H + 2 + 2 * i) = m (cellPtr m (m (xa + 1)) i))
    (hl : mF (H + 1 + 2 * n1) = m (xb + 1)) :
    Repr w enc hb (H + 2 + 2 * n1) mF (.list t) ((la ++ lb).take K) H := by
  simp only [Interface.Repr] at hra hrb ⊢
  obtain ⟨ha0, hba, hap, -, -, hacells⟩ := hra
  obtain ⟨-, -, -, -, -, hbcells⟩ := hrb
  have hcp : ∀ k, k ≤ n1 → cellPtr mF (mF (H + 1)) k = mF (H + 1 + 2 * k) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [cellPtr_succ, ih (by omega), (hc k (by omega)).1]
      congr 1
      omega
  refine ⟨by omega, by omega, by omega, by rw [h0, List.length_take, List.length_append], ?_,
    fun k hk => ?_⟩
  · simp only [Fits] at hK ⊢
    rw [List.length_take]
    exact lt_of_le_of_lt (Nat.min_le_left _ _) hK
  · have hkl : k < min K (la.length + lb.length) := by simpa using hk
    by_cases hk1 : k < n1
    · rw [hcp k hk1.le, (hc k hk1).1, (hc k hk1).2]
      have hka : k < la.length := by omega
      obtain ⟨-, -, c3⟩ := hacells k hka
      refine ⟨by omega, by omega, ?_⟩
      have := Repr_transfer w enc hag (by omega : H ≤ H + 2 + 2 * n1) t _ _ c3
      simpa [List.getElem_take, List.getElem_append_left hka] using this
    · have hn1a : n1 = la.length := by omega
      obtain ⟨d, rfl⟩ : ∃ d, k = n1 + d := ⟨k - n1, by omega⟩
      have hd : d < lb.length := by omega
      have hcb : cellPtr mF (mF (H + 1)) (n1 + d) = cellPtr m (m (xb + 1)) d := by
        rw [cellPtr_add, hcp n1 le_rfl, hl]
        exact cellPtr_congr hag _ d (fun j hj =>
          ⟨(hbcells j (by omega)).1, (hbcells j (by omega)).2.1⟩)
      rw [hcb]
      obtain ⟨c1, c2, c3⟩ := hbcells d hd
      refine ⟨c1, by omega, ?_⟩
      rw [hag _ c1 (by omega)]
      have := Repr_transfer w enc hag (by omega : H ≤ H + 2 + 2 * n1) t _ _ c3
      have hge : la.length ≤ n1 + d := by omega
      simpa [List.getElem_take, List.getElem_append_right hge, hn1a] using this

end ReprLemmas

/-! ## Code -/

section Code

variable {w : Nat}

/-- Setup of `appendL K` (headers `xa`, `xb` in slots `dst + 1`, `dst + 2`): `r2 := fp + dst`,
`r4 := xb`, `r15 := mem[xa + 1]` (cursor), `r9 := n₁ = min K |a|`, `r12 := H := hp`,
`mem[H] := min K (|a| + |b|)`, `r14 := H + 1` (tail), `hp := H + 2`, `r6 = 1`, `r11 = 2`,
`r10 = 0`. -/
@[expose] def appSetup (K dst : Nat) : List (RAMInstr numRegs) :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r6 1, .const r11 2,
   .bin .add r3 r2 r6, .load r3 r3, .bin .add r4 r2 r11, .load r4 r4,
   .load r5 r3, .load r7 r4, .bin .add r15 r3 r6, .load r15 r15,
   .const r8 K, .bin .sub r9 r8 r5, .bin .sub r9 r8 r9,
   .bin .sub r13 r8 r9, .bin .sub r13 r13 r7, .bin .sub r13 r8 r13,
   .copy r12 regHp, .store r12 r13, .bin .add r14 r12 r6, .bin .add regHp regHp r11,
   .const r10 0]

/-- Loop body of `appendL`: `r9 -= 1`; a fresh cell `C = hp` with `mem[C] := mem[q]`
(`q = r15`), `mem[tail] := C`, `tail := C + 1`, `hp := C + 2`, `q := mem[q + 1]`. -/
@[expose] def appBody : List (RAMInstr numRegs) :=
  [.bin .sub r9 r9 r6, .load r7 r15, .bin .add r8 r15 r6, .load r15 r8,
   .store regHp r7, .store r14 regHp, .bin .add r14 regHp r6, .bin .add regHp regHp r11]

/-- Fin of `appendL`: `mem[tail] := mem[xb + 1]`, `mem[fp + dst] := H`. -/
@[expose] def appFin : List (RAMInstr numRegs) :=
  [.bin .add r7 r4 r6, .load r7 r7, .store r14 r7, .store r2 r12]

/-- Finisher of `appendL K` at offset `o`: setup, the copy loop over `a`, fin. -/
@[expose] def appendLTail (K dst o : Nat) : List (RAMInstr numRegs) :=
  appSetup K dst ++ loopCode r9 r10 (o + 23) appBody ++ appFin

theorem appendLTail_length (K dst o : Nat) : (appendLTail K dst o).length = 37 := by
  simp [appendLTail, appSetup, loopCode_length, appBody, appFin]

theorem appSetup_exec (K dst : Nat) (c : RAMCfg numRegs) :
    (execs (appSetup K dst) c).data.mem = Function.update c.data.mem (c.data.regs regHp)
      (K - ((K - (K - (K - c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)))))) -
        c.data.mem (c.data.mem (c.data.regs regFp + (dst + 2))))) ∧
    (execs (appSetup K dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (appSetup K dst) c).data.regs regHp = c.data.regs regHp + 2 ∧
    (execs (appSetup K dst) c).data.regs r2 = c.data.regs regFp + dst ∧
    (execs (appSetup K dst) c).data.regs r4 = c.data.mem (c.data.regs regFp + (dst + 2)) ∧
    (execs (appSetup K dst) c).data.regs r6 = 1 ∧
    (execs (appSetup K dst) c).data.regs r10 = 0 ∧
    (execs (appSetup K dst) c).data.regs r11 = 2 ∧
    (execs (appSetup K dst) c).data.regs r12 = c.data.regs regHp ∧
    (execs (appSetup K dst) c).data.regs r9 =
      K - (K - c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)))) ∧
    (execs (appSetup K dst) c).data.regs r14 = c.data.regs regHp + 1 ∧
    (execs (appSetup K dst) c).data.regs r15 =
      c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1) := by
  simp [appSetup, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4, r5, r6, r7, r8,
    r9, r10, r11, r12, r13, r14, r15, regFp, regHp, Nat.add_assoc]

theorem appSetup_safe (K dst : Nat) (c : RAMCfg numRegs) (h1 : Fits w dst) (hK : Fits w K)
    (h2 : Fits w (c.data.regs regFp + (dst + 2)))
    (h3 : Fits w (c.data.mem (c.data.regs regFp + (dst + 1)) + 1))
    (h4 : Fits w (c.data.regs regHp + 3)) :
    SafeAll w (appSetup K dst) c := by
  simp only [Fits, regFp, regHp] at h1 hK h2 h3 h4
  simp [appSetup, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4,
    r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, regFp, regHp, Fits, Nat.add_assoc]
  have hw0 : w ≠ 0 := by rintro rfl; simp at h4
  exact ⟨h1, by omega, hw0, by omega⟩

theorem appBody_exec (c : RAMCfg numRegs) (h6 : c.data.regs r6 = 1)
    (h11 : c.data.regs r11 = 2) :
    (execs appBody c).data.mem = Function.update (Function.update c.data.mem
      (c.data.regs regHp) (c.data.mem (c.data.regs r15))) (c.data.regs r14) (c.data.regs regHp) ∧
    (execs appBody c).data.regs regFp = c.data.regs regFp ∧
    (execs appBody c).data.regs regHp = c.data.regs regHp + 2 ∧
    (execs appBody c).data.regs r2 = c.data.regs r2 ∧
    (execs appBody c).data.regs r4 = c.data.regs r4 ∧
    (execs appBody c).data.regs r6 = 1 ∧
    (execs appBody c).data.regs r10 = c.data.regs r10 ∧
    (execs appBody c).data.regs r11 = 2 ∧
    (execs appBody c).data.regs r12 = c.data.regs r12 ∧
    (execs appBody c).data.regs r9 = c.data.regs r9 - 1 ∧
    (execs appBody c).data.regs r14 = c.data.regs regHp + 1 ∧
    (execs appBody c).data.regs r15 = c.data.mem (c.data.regs r15 + 1) := by
  simp [r6, r11] at h6 h11
  simp [appBody, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r4, r6, r7, r8, r9, r10,
    r11, r12, r14, r15, regFp, regHp, h6, h11]

theorem appBody_safe (c : RAMCfg numRegs) (h6 : c.data.regs r6 = 1)
    (h11 : c.data.regs r11 = 2) (h9 : Fits w (c.data.regs r9))
    (h15 : Fits w (c.data.regs r15 + 1)) (hhp : Fits w (c.data.regs regHp + 2)) :
    SafeAll w appBody c := by
  simp only [Fits, r9, r15, regHp] at h9 h15 hhp
  simp [r6, r11] at h6 h11
  simp [appBody, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r6,
    r7, r8, r9, r11, r14, r15, regHp, Fits, h6, h11]
  omega

theorem appFin_exec (c : RAMCfg numRegs) (h6 : c.data.regs r6 = 1) :
    (execs appFin c).data.mem = Function.update (Function.update c.data.mem (c.data.regs r14)
      (c.data.mem (c.data.regs r4 + 1))) (c.data.regs r2) (c.data.regs r12) ∧
    (execs appFin c).data.regs regFp = c.data.regs regFp ∧
    (execs appFin c).data.regs regHp = c.data.regs regHp := by
  simp [r6] at h6
  simp [appFin, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r4, r6, r7, r12, r14,
    regFp, regHp, h6]

theorem appFin_safe (c : RAMCfg numRegs) (h6 : c.data.regs r6 = 1)
    (h4 : Fits w (c.data.regs r4 + 1)) : SafeAll w appFin c := by
  simp only [Fits, r4] at h4
  simp [r6] at h6
  simp [appFin, SafeAll, Safe, RAMBinOp.eval, r2, r4, r6, r7, r12, r14, Fits, h6]
  omega

end Code

/-! ## The copy loop -/

/-- Loop invariant of the `appendL` copy loop with `k` of `n1` iterations left (entry memory `m0`,
cursor start `P`, header `H`, slot address `A`, second header `xb`): the fixed registers, the
bounds, the tail `H + 1 + 2 (n1 - k)`, the fresh pointer `H + 2 + 2 (n1 - k)`, the cursor at cell
`n1 - k` of `a`, memory unchanged up to `H`, and the copied cells so far. -/
@[expose] def AppInv (w fp A xb H K n1 P : Nat) (m0 : Nat → Nat) (k : Nat) (d : RAMData numRegs) : Prop :=
  d.regs regFp = fp ∧ d.regs r2 = A ∧ d.regs r4 = xb ∧ d.regs r6 = 1 ∧ d.regs r10 = 0 ∧
  d.regs r11 = 2 ∧ d.regs r12 = H ∧ d.regs r9 = k ∧ k ≤ n1 ∧ n1 ≤ K ∧ A < H ∧ xb + 2 ≤ H ∧
  H + 3 + 2 * n1 < 2 ^ w ∧ (∀ i, i < n1 → cellPtr m0 P i + 2 ≤ H) ∧
  d.regs regHp = H + 2 + 2 * (n1 - k) ∧ d.regs r14 = H + 1 + 2 * (n1 - k) ∧
  d.regs r15 = cellPtr m0 P (n1 - k) ∧ (∀ a, a ≤ H → d.mem a = m0 a) ∧
  ∀ i, i < n1 - k → d.mem (H + 1 + 2 * i) = H + 2 + 2 * i ∧
    d.mem (H + 2 + 2 * i) = m0 (cellPtr m0 P i)

theorem app_step (w fp A xb H K n1 P : Nat) (m0 : Nat → Nat) (k : Nat) (c : RAMCfg numRegs)
    (h : AppInv w fp A xb H K n1 P m0 (k + 1) c.data) :
    SafeAll w appBody c ∧ AppInv w fp A xb H K n1 P m0 k (execs appBody c).data := by
  obtain ⟨hfp, h2, h4, h6, h10, h11, h12, h9, hk, hnK, hAH, hxb, hH, hcb, hhp, h14, h15, hm,
    hcells⟩ := h
  have hq := hcb _ (by omega : n1 - (k + 1) < n1)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := appBody_exec c h6 h11
  refine ⟨appBody_safe c h6 h11 (by simp only [Fits]; omega) (by simp only [Fits]; omega)
    (by simp only [Fits]; omega), ?_⟩
  refine ⟨by omega, by omega, by omega, e6, by omega, e8, by omega, by omega, by omega, hnK, hAH,
    hxb, hH, hcb, by omega, by omega, ?_, fun a ha => ?_, fun i hi => ?_⟩
  · rw [e12, h15, show n1 - k = n1 - (k + 1) + 1 by omega, cellPtr_succ, hm _ (by omega)]
  · rw [e1, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm a ha]
  · rw [e1]
    by_cases hij : i < n1 - (k + 1)
    · obtain ⟨c1, c2⟩ := hcells i hij
      refine ⟨?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), c1]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), c2]
    · obtain rfl : i = n1 - (k + 1) := by omega
      refine ⟨?_, ?_⟩
      · rw [show H + 1 + 2 * (n1 - (k + 1)) = c.data.regs r14 by omega, Function.update_self,
          hhp]
      · rw [Function.update_of_ne (by omega),
          show H + 2 + 2 * (n1 - (k + 1)) = c.data.regs regHp by omega, Function.update_self, h15,
          hm _ (by omega)]

section Spec

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs}

/-- Entry facts of the `appendL K` finisher: the frame (headroom `10 K + 28`), `X`, and the two
list headers in slots `dst + 1`, `dst + 2`. -/
@[expose] def AppPre {Γ : List (Ty S)} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (t : Ty S)
    (ρ : Env Γ) (offs : Slots) (hb dst room K : Nat) (la lb : List t.denote) (X : Prop)
    (c : RAMCfg numRegs) : Prop :=
  FramePre w enc ρ offs hb dst room (10 * K + 28) c ∧ X ∧
    Repr w enc hb (c.data.regs regHp) c.data.mem (.list t) la
      (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
    Repr w enc hb (c.data.regs regHp) c.data.mem (.list t) lb
      (c.data.mem (c.data.regs regFp + (dst + 2)))

/-- Model of the `appendL K` finisher at offset `o`. -/
@[expose] def appG (K dst o : Nat) (c : RAMCfg numRegs) : RAMCfg numRegs :=
  execs appFin (loopFn (o + 23) (o + 23 + 8 + 2) appBody
    ((execs (appSetup K dst) c).data.regs r9) (execs (appSetup K dst) c))

theorem appendL_fin {Γ : List (Ty S)} {t : Ty S} {ρ : Env Γ} {offs : Slots} {hb dst room K : Nat}
    {la lb : List t.denote} (c Sc L : RAMCfg numRegs) (hroom : 1 ≤ room)
    (hpre : FramePre w enc ρ offs hb dst room (10 * K + 28) c)
    (hra : Repr w enc hb (c.data.regs regHp) c.data.mem (.list t) la
      (c.data.mem (c.data.regs regFp + (dst + 1))))
    (hrb : Repr w enc hb (c.data.regs regHp) c.data.mem (.list t) lb
      (c.data.mem (c.data.regs regFp + (dst + 2))))
    (e1 : Sc.data.mem = Function.update c.data.mem (c.data.regs regHp)
      (K - ((K - (K - (K - c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)))))) -
        c.data.mem (c.data.mem (c.data.regs regFp + (dst + 2))))))
    (e2 : Sc.data.regs regFp = c.data.regs regFp)
    (e4 : Sc.data.regs r2 = c.data.regs regFp + dst)
    (e5 : Sc.data.regs r4 = c.data.mem (c.data.regs regFp + (dst + 2)))
    (e9 : Sc.data.regs r12 = c.data.regs regHp)
    (e10 : Sc.data.regs r9 = K - (K - c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)))))
    (e12 : Sc.data.regs r15 = c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1))
    (hI : AppInv w (Sc.data.regs regFp) (Sc.data.regs r2) (Sc.data.regs r4) (Sc.data.regs r12) K
      (Sc.data.regs r9) (Sc.data.regs r15) Sc.data.mem 0 L.data) :
    FinPost w enc (.list t) hb dst (10 * K + 28) ((la ++ lb).take K) c (execs appFin L) := by
  obtain ⟨hk, hh, hb0, hw, hbh⟩ := pre_fits hpre
  have hhK := hh (10 * K + 28) le_rfl
  have hK : Fits w K := by simp only [Fits] at hhK ⊢; omega
  obtain ⟨g1, g2, g4, g6, -, -, g12, -, -, hnK, -, -, -, -, ghp, g14, -, gm, gcells⟩ := hI
  obtain ⟨f1, f2, f3⟩ := appFin_exec L g6
  have hra' := hra
  simp only [Interface.Repr] at hra'
  obtain ⟨-, -, hxa, hla, -, hacells⟩ := hra'
  have hrb' := hrb
  simp only [Interface.Repr] at hrb'
  obtain ⟨-, -, hxb, hlb, -, -⟩ := hrb'
  rw [e2] at g1
  rw [e4] at g2
  rw [e5] at g4
  rw [e9] at ghp g14 gcells g12 gm
  rw [e10, hla] at ghp g14 gcells hnK
  rw [e12, e1] at gcells
  rw [e1, hla, hlb] at gm
  simp only [Nat.sub_zero] at ghp g14 gcells
  have hmF : ∀ a, a ≠ c.data.regs regFp + dst →
      a ≠ c.data.regs regHp + 1 + 2 * (K - (K - la.length)) →
      (execs appFin L).data.mem a = L.data.mem a := by
    intro a h1 h2
    rw [f1, g14, g2, Function.update_of_ne h1, Function.update_of_ne h2]
  have hmFA : (execs appFin L).data.mem (c.data.regs regFp + dst) = c.data.regs regHp := by
    rw [f1, g2, Function.update_self, g12]
  have hag : AgreeOn hb (c.data.regs regHp) c.data.mem (execs appFin L).data.mem :=
    fun a h1 h2 => by
      rw [hmF a (by omega) (by omega), gm a (by omega), Function.update_of_ne (by omega)]
  simp only [FinPost]
  refine ⟨by rw [f2, g1], by rw [f3, ghp]; omega, by rw [f3, ghp]; omega, fun a ha hne => ?_, ?_⟩
  · rw [hmF a hne (by omega), gm a (by omega), Function.update_of_ne (by omega)]
  · rw [f3, ghp, hmFA]
    refine repr_append w enc hra hrb hag hK (n1 := K - (K - la.length)) (by omega) ?_ ?_ ?_
    · rw [hmF _ (by omega) (by omega), gm _ le_rfl, Function.update_self]
      omega
    · intro i hi
      obtain ⟨c1, c2⟩ := gcells i hi
      have hcp : ∀ v, cellPtr (Function.update c.data.mem (c.data.regs regHp) v)
          (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1)) i =
          cellPtr c.data.mem (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1)) i :=
        fun v => cellPtr_congr (fun a h1 h2 => by rw [Function.update_of_ne (by omega)]) _ i
          (fun j hj => ⟨(hacells j (by omega)).1, (hacells j (by omega)).2.1⟩)
      have hci := (hacells i (by omega)).2.1
      refine ⟨by rw [hmF _ (by omega) (by omega), c1], ?_⟩
      rw [hmF _ (by omega) (by omega), c2, hcp, Function.update_of_ne (by omega)]
    · rw [f1, g14, g2, Function.update_of_ne (by omega), Function.update_self, g4,
        gm _ (by omega), Function.update_of_ne (by omega)]

theorem appendLTail_spec {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {Γ : List (Ty S)} (t : Ty S) (ρ : Env Γ)
    (offs : Slots) (hb dst room K o : Nat) (la lb : List t.denote) (X : Prop)
    (hroom : 3 ≤ room) (hp : BlockAt p o (appendLTail K dst o)) :
    BlockSpec (spec := spec) w M p o 37 (AppPre w enc t ρ offs hb dst room K la lb X)
      (fun c c' => c' = appG K dst o c ∧ c'.queries = c.queries ∧
        FinPost w enc (.list t) hb dst (10 * K + 28) ((la ++ lb).take K) c c')
      (10 * K + 28) (fun c => pure (some (appG K dst o c))) := by
  have hS0 := BlockAt.left (BlockAt.left hp)
  have hL0 := BlockAt.right (BlockAt.left hp)
  have hF0 := BlockAt.right hp
  have hsl : (appSetup K dst).length = 23 := rfl
  have hbl : appBody.length = 8 := rfl
  have hfl : appFin.length = 4 := rfl
  rw [hsl] at hL0
  rw [List.length_append, hsl, loopCode_length, hbl] at hF0
  have hS := (straight_det (spec := spec) (w := w) (M := M) (appSetup K dst) hS0).mono
    (Pre' := fun c => c.pc = o ∧ AppPre w enc t ρ offs hb dst room K la lb X c)
    (fun c h => by
      obtain ⟨hpc, hpre, -, hra, -⟩ := h
      obtain ⟨hk, hh, hb0, hw, hbh⟩ := pre_fits hpre
      obtain ⟨-, -, hxa, -⟩ := hra
      have hk2 := hk 2 (by omega)
      have hhK := hh (10 * K + 28) le_rfl
      simp only [Fits] at hhK hk2
      exact ⟨hpc, appSetup_safe K dst c (hk 0 (by omega)).1 (by simp only [Fits]; omega)
        (by simp only [Fits]; omega) (by simp only [Fits]; omega) (hh 3 (by omega))⟩)
    (fun _ _ _ h => h) le_rfl
  rw [hsl] at hS
  have hL := loop_det (spec := spec) (w := w) (M := M) (p := p) (o := o + 23) r9 r10 appBody K
    (fun c => c.data.regs r9)
    (fun c => AppInv w (c.data.regs regFp) (c.data.regs r2) (c.data.regs r4) (c.data.regs r12) K
      (c.data.regs r9) (c.data.regs r15) c.data.mem (c.data.regs r9) c.data)
    (fun c₀ k d => AppInv w (c₀.data.regs regFp) (c₀.data.regs r2) (c₀.data.regs r4)
      (c₀.data.regs r12) K (c₀.data.regs r9) (c₀.data.regs r15) c₀.data.mem k d)
    hL0 (fun _ h => h.2.2.2.2.2.2.2.2.2.1) (fun _ h => h)
    (fun _ _ _ h => ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.1⟩)
    (fun _ _ c h => app_step _ _ _ _ _ _ _ _ _ _ c h)
  rw [hbl] at hL
  have hSL := seq_det hS hL (fun c _ hP _ => by
    obtain ⟨hpre, -, hra, hrb⟩ := hP
    obtain ⟨hk, hh, hb0, hw, hbh⟩ := pre_fits hpre
    simp only [Interface.Repr] at hra hrb
    obtain ⟨-, -, hxa, hla, -, hacells⟩ := hra
    obtain ⟨-, -, hxb, -⟩ := hrb
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := appSetup_exec K dst c
    have hhK := hh (10 * K + 28) le_rfl
    simp only [Fits] at hhK
    refine ⟨rfl, rfl, rfl, e6, e7, e8, rfl, rfl, le_rfl, by omega, by omega, by omega, by omega,
      fun i hi => ?_, by omega, by omega, by rw [Nat.sub_self]; rfl, fun _ _ => rfl,
      fun i hi => by omega⟩
    rw [e10] at hi
    rw [e1, e12, e9, cellPtr_congr (fun a h1 h2 => by rw [Function.update_of_ne (by omega)]) _ i
      (fun j hj => ⟨(hacells j (by omega)).1, (hacells j (by omega)).2.1⟩)]
    exact (hacells i (by omega)).2.1)
  have hF := straight_det (spec := spec) (w := w) (M := M) appFin hF0
  have hAll := seq_det hSL hF (fun c _ hP hq => by
    obtain ⟨-, hI⟩ := hq
    obtain ⟨-, -, h4, h6, -, -, -, -, -, -, -, hxb, hH, -⟩ := hI
    exact appFin_safe _ h6 (by simp only [Fits]; omega))
  rw [hfl] at hAll
  refine hAll.mono (fun _ h => h) ?_ (by omega)
  rintro c c' ⟨-, hpre⟩ ⟨hpc, rfl, ⟨-, hI⟩, -⟩
  refine ⟨hpc, rfl, by simp [execs_queries, loopFn_queries], ?_⟩
  obtain ⟨hpre', -, hra, hrb⟩ := hpre
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := appSetup_exec K dst c
  exact appendL_fin c _ _ (by omega) hpre' hra hrb e1 e2 e4 e5 e9 e10 e12 hI

/-- **`appendL K a b`.** `a` evaluates into slot `dst + 1`, `b` into `dst + 2`
(`Loop.binaryBlock`), then `appendLTail`: 37 instructions, time `10 * K + 28`, at most
`2 + 2 * min K |a|` fresh words. -/
theorem appendL_ok {Γ : List (Ty S)} {t : Ty S} {o lenA lenB K : Nat} {a b : Expr O Γ (.list t)}
    {offs : Slots} {dst room : Nat} {tA tB : Env Γ → Nat} (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o lenA a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + lenA) lenB b offs (dst + 2) (room - 2) tB)
    (hp : BlockAt p (o + lenA + lenB) (appendLTail K dst (o + lenA + lenB))) :
    ExprOK w M enc p o (lenA + lenB + 37) (.appendL K a b) offs dst room
      (fun ρ => tA ρ + tB ρ + (10 * K + 28)) :=
  binaryBlock (.appendL K a b) a b offs dst room o lenA lenB 37 (10 * K + 28) tA tB
    (appG K dst (o + lenA + lenB)) hroom hA hB (fun _ h => ⟨h.2.1, h.2.2⟩)
    (fun ρ hb => appendLTail_spec t ρ offs hb dst room K (o + lenA + lenB) (a.eval ρ) (b.eval ρ)
      _ hroom hp)

end Spec

end Computational.Proofs.WordRAM.Compile.Templates.ListAppend
