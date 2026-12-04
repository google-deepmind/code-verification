/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.Nav  -- proof-setup: allow-public-import

/-!
# Operand serializer (op-call templates, H7)

**Not trusted.**

`serCode t o π` copies the heap value of type `t` (`tyFlat`) found at path `π` from the root
pointer `rR` into the word buffer at `rC`, in the loose word image the macro decoders accept
(`Ty.LooseWordEnc`). Every leaf re-navigates from `rR` (`navCode`), so no stack is needed; writes go
to `rC ≥ H` and navigation only reads below `H`, so later leaves see the same heap.

`ser_det`: `SerPre … → SerPost …` deterministically within `serTime t v π`; the buffer grows by
`serLen t v` words.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond Fits
  wordsFor writeWords unpackWords wordBits)
open ReductionDsl (Sig Ty SigCodec)

open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (CopyInv NavIn copyLoop copy_det fits_mono navCode navCode_data navCode_safe navFrom navFrom_append navIn_append navSteps_length_le nav_stable rC rI rONE rR rT rWR rX rZ set_mem set_regs writeWords_nil)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.Ser

open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds goto_data)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append
  execs_append execs_cons execs_nil Repr_update AgreeOn Repr_stable)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_loop
  det_seq det_ite_true det_ite_false det_vac det_of)
open Computational.Proofs.WordRAM.Compile.MacroWord.Words (writeWords_out writeWords_in)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open OracleComp OracleSpec

variable {S : Sig}

/-- The statement-side encoding of base sorts used by the word codec. -/
@[expose] def sEnc [SigCodec S] (b : S.Base) (v : S.den b) : List Bool := (ReductionDsl.SigCodec.codec b).encode v

/-! ## 1. Generic deterministic-block helpers -/

section Generic

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat} {w : Nat} {M : RAMMacros}
  {p : RAMProgram r}

/-- **Parameterized blocks.** If the precondition fixes a parameter `φ c` and each parameter value
has a deterministic block, so does the whole precondition. -/
theorem det_param {A : Type} {o len t : Nat} (Pre : RAMCfg r → Prop) (φ : RAMCfg r → A)
    (Pa : A → RAMCfg r → Prop) (Q : RAMCfg r → RAMCfg r → Prop)
    (hPa : ∀ c, Pre c → Pa (φ c) c)
    (h : ∀ a, ∃ g, DetB (spec := spec) w M p o len (Pa a) g
      (fun c c' => φ c = a → Q c c') t) :
    ∃ g, DetB (spec := spec) w M p o len Pre g Q t := by
  classical
  choose G hG using h
  refine ⟨fun c => G (φ c) c, ?_⟩
  refine ⟨fun c hc T hT => ?_, fun c hc c' hc' => ?_⟩
  · exact (hG (φ c)).run c ⟨hc.1, hPa c hc.2⟩ T hT
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := (hG (φ c)).post c ⟨hc.1, hPa c hc.2⟩ c' hc'
    exact ⟨⟨h1, h2, h3 rfl⟩, h4⟩

/-- Rewrite the length of a block. -/
theorem DetB.len_eq {o len len' t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} (h : DetB (spec := spec) w M p o len Pre g Q t)
    (e : len = len') : DetB (spec := spec) w M p o len' Pre g Q t := e ▸ h

end Generic

/-! ## 2. Code -/

/-- `rI := wordsFor w (mem rX)` without overflow: `n / w + (n % w) / (n % w)`; then `rI += 1`
(the length word). -/
@[expose] def basePre : List (RAMInstr numRegs) :=
  [.load rT rX, .bin .div rI rT rWR, .bin .mod rT rT rWR, .bin .div rT rT rT,
    .bin .add rI rI rT, .bin .add rI rI rONE]

/-- `if cnd then T else E`, laid out as `Control.ite_spec` at offset `o`. -/
@[expose] def iteC (cnd : RAMCond numRegs) (o : Nat) (E : Nat → List (RAMInstr numRegs))
    (T : Nat → List (RAMInstr numRegs)) : List (RAMInstr numRegs) :=
  let e := E (o + 1)
  let t := T (o + e.length + 2)
  .branch cnd (o + e.length + 2) :: e ++ .jump (o + (e.length + 2 + t.length)) :: t

/-- The serializer of a flat type at offset `o`, for the value at path `π` from `rR`. -/
@[expose] def serCode : Ty S → Nat → List Bool → List (RAMInstr numRegs)
  | .unit, _, _ => []
  | .bool, _, π => navCode π ++ [.store rC rX, .bin .add rC rC rONE]
  | .nat, _, π =>
      navCode π ++ [.store rC rONE, .bin .add rC rC rONE, .store rC rX, .bin .add rC rC rONE]
  | .base _, o, π => navCode π ++ basePre ++ copyLoop (o + (navCode π).length + basePre.length)
  | .opt t, o, π =>
      navCode π ++ iteC (.eq rX rZ) (o + (navCode π).length)
        (fun o' => [.store rC rONE, .bin .add rC rC rONE] ++ serCode t (o' + 2) (π ++ [false]))
        (fun _ => [.store rC rZ, .bin .add rC rC rONE])
  | .sum t u, o, π =>
      navCode π ++ .load rT rX :: iteC (.eq rT rZ) (o + (navCode π).length + 1)
        (fun o' => [.store rC rONE, .bin .add rC rC rONE] ++ serCode u (o' + 2) (π ++ [true]))
        (fun o' => [.store rC rZ, .bin .add rC rC rONE] ++ serCode t (o' + 2) (π ++ [true]))
  | .prod t u, o, π =>
      serCode t o (π ++ [false]) ++ serCode u (o + (serCode t o (π ++ [false])).length) (π ++ [true])
  | .list _, _, _ => []
  | .tbl _, _, _ => []

/-- Code size of the serializer (independent of the offset, `serCode_length`). -/
@[expose] def serSz (t : Ty S) (π : List Bool) : Nat := (serCode t 0 π).length

theorem serCode_length (t : Ty S) (o : Nat) (π : List Bool) :
    (serCode t o π).length = serSz t π := by
  unfold serSz
  induction t generalizing o π with
  | opt t ih => simp [serCode, iteC, ih _ (π ++ [false])]
  | sum t u iht ihu => simp [serCode, iteC, iht _ (π ++ [true]), ihu _ (π ++ [true])]
  | prod t u iht ihu => simp [serCode, iht _ (π ++ [false]), ihu _ (π ++ [true])]
  | _ => simp [serCode]

/-! ## 3. Length and time -/

/-- Words written for `v : t`. -/
@[expose] def serLen [SigCodec S] (w : Nat) : (t : Ty S) → t.denote → Nat
  | .base b, v => 1 + wordsFor w (sEnc b v).length
  | .unit, _ => 0
  | .bool, _ => 1
  | .nat, _ => 2
  | .opt _, none => 1
  | .opt t, some a => 1 + serLen w t a
  | .prod t u, v => serLen w t v.1 + serLen w u v.2
  | .sum t _, .inl a => 1 + serLen w t a
  | .sum _ u, .inr b => 1 + serLen w u b
  | .list _, _ => 0
  | .tbl _, _ => 0

/-- Time of `serCode t _ π` on `v`. -/
@[expose] def serTime [SigCodec S] (w : Nat) : (t : Ty S) → t.denote → List Bool → Nat
  | .base b, v, π => (navCode π).length + 6 + (1 + wordsFor w (sEnc b v).length) * 7 + 1
  | .unit, _, _ => 0
  | .bool, _, π => (navCode π).length + 2
  | .nat, _, π => (navCode π).length + 4
  | .opt _, none, π => (navCode π).length + 4
  | .opt t, some a, π => (navCode π).length + 4 + serTime w t a (π ++ [false])
  | .prod t u, v, π => serTime w t v.1 (π ++ [false]) + serTime w u v.2 (π ++ [true])
  | .sum t _, .inl a, π => (navCode π).length + 5 + serTime w t a (π ++ [true])
  | .sum _ u, .inr b, π => (navCode π).length + 5 + serTime w u b (π ++ [true])
  | .list _, _, _ => 0
  | .tbl _, _, _ => 0

/-! ## 4. Contract -/

/-- Entry of the serializer of `v : t` at path `π` from root `R`, heap window `[hb, H)`. -/
@[expose] def SerPre [SigCodec S] (w hb H R : Nat) (t : Ty S) (v : t.denote) (π : List Bool)
    (c : RAMCfg numRegs) : Prop :=
  c.data.regs rR = R ∧ c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
  H ≤ c.data.regs rC ∧ NavIn c.data.mem H R π ∧
  Computational.Proofs.WordRAM.Compile.Interface.Repr w sEnc hb H c.data.mem t v (navFrom c.data.mem R π) ∧
  Fits w (c.data.regs rC + serLen w t v)

/-- Exit: the words `ws` (a loose image of `v`) are appended at the old `rC`. -/
@[expose] def SerPost [SigCodec S] (w : Nat) (t : Ty S) (v : t.denote) (c c' : RAMCfg numRegs) : Prop :=
  ∃ ws, t.LooseWordEnc w v ws ∧ ws.length = serLen w t v ∧
    c'.data.mem = writeWords c.data.mem (c.data.regs rC) ws ∧
    c'.data.regs rC = c.data.regs rC + serLen w t v ∧
    ∀ i, i ≠ rX → i ≠ rC → i ≠ rT → i ≠ rI → c'.data.regs i = c.data.regs i

/-! ## 5. Word-list lemmas -/

theorem writeWords_cons (m : Nat → Nat) (a v : Nat) (ws : List Nat) :
    writeWords m a (v :: ws) = writeWords (Function.update m a v) (a + 1) ws := by
  funext i
  simp only [writeWords, Function.update_apply, List.length_cons]
  by_cases h1 : i = a
  · subst h1; simp
  · by_cases h2 : a + 1 ≤ i ∧ i < a + 1 + ws.length
    · obtain ⟨k, rfl⟩ : ∃ k, i = a + 1 + k := ⟨i - (a + 1), by omega⟩
      have h3 : a ≤ a + 1 + k ∧ a + 1 + k < a + (ws.length + 1) := ⟨by omega, by omega⟩
      simp only [h3, h2, and_self, ite_true]
      rw [show a + 1 + k - a = k + 1 by omega, show a + 1 + k - (a + 1) = k by omega]
      simp
    · have h3 : ¬ (a ≤ i ∧ i < a + (ws.length + 1)) := by omega
      simp only [h3, h2, h1, ite_false]

theorem writeWords_append (m : Nat → Nat) (a : Nat) (u v : List Nat) :
    writeWords m a (u ++ v) = writeWords (writeWords m a u) (a + u.length) v := by
  induction u generalizing m a with
  | nil => simp [writeWords_nil]
  | cons x u ih =>
      rw [List.cons_append, writeWords_cons, writeWords_cons, ih]
      simp [Nat.add_assoc, Nat.add_comm 1]

theorem writeWords_single (m : Nat → Nat) (a v : Nat) :
    writeWords m a [v] = Function.update m a v := by
  rw [writeWords_cons, writeWords_nil]

/-! ## 6. Leaf cases -/

section Leaves

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} [SigCodec S]

theorem ser_unit (o : Nat) (π : List Bool) (hb H R : Nat) (v : Unit) :
    ∃ g, DetB (spec := spec) w M p o (serCode (S := S) .unit o π).length
      (SerPre w hb H R (ReductionDsl.Ty.unit (S := S)) v π) g (SerPost w (ReductionDsl.Ty.unit (S := S)) v)
      (serTime w (ReductionDsl.Ty.unit (S := S)) v π) := by
  refine ⟨id, ?_⟩
  have h := det_straight (spec := spec) (w := w) (M := M) (p := p) [] o (fun i hi => by simp at hi)
  refine DetB.len_eq (h.mono' (fun c _ => trivial) (fun c _ _ _ => ?_) (by simp [serTime]))
    (by simp [serCode])
  exact ⟨[], rfl, by simp [serLen], by simp [writeWords_nil], by simp [serLen], fun _ _ _ _ _ => rfl⟩

theorem ser_bool (o : Nat) (π : List Bool) (hb H R : Nat) (v : Bool)
    (hcode : BlockAt p o (serCode (S := S) .bool o π)) (hH : Fits w H) :
    ∃ g, DetB (spec := spec) w M p o (serCode (S := S) .bool o π).length
      (SerPre w hb H R (ReductionDsl.Ty.bool (S := S)) v π) g (SerPost w (ReductionDsl.Ty.bool (S := S)) v)
      (serTime w (ReductionDsl.Ty.bool (S := S)) v π) := by
  refine ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcode).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) (by simp [serCode, serTime])⟩
  · obtain ⟨hR, h1, -, -, hHC, hn, -, hfit⟩ := hc
    simp only [serCode] at hfit ⊢
    rw [safeAll_append]
    refine ⟨navCode_safe w H hH π c h1 (hR ▸ hn), ?_⟩
    simp only [SafeAll, Safe, exec, navCode_data π c h1, set_regs, Function.update_apply,
      MainSecurity.RAMBinOp.eval, h1, and_true, true_and]
    simp only [show (rC = rX) = False by decide, show (rONE = rX) = False by decide, ite_false]
    simpa [serLen] using hfit
  · obtain ⟨hR, h1, -, -, hHC, hn, hr, hfit⟩ := hc
    simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr] at hr
    refine ⟨[if v then 1 else 0], rfl, by simp [serLen], ?_, ?_, ?_⟩
    · simp only [serCode, execs_append, execs_cons, execs_nil, exec, navCode_data π c h1, set_regs,
        set_mem, Function.update_apply, writeWords_single]
      simp only [show (rC = rX) = False by decide, ite_false, ite_true, hR, hr]
    · simp only [serCode, execs_append, execs_cons, execs_nil, exec, navCode_data π c h1, set_regs,
        Function.update_apply, MainSecurity.RAMBinOp.eval]
      simp [show (rC = rX) = False by decide, show (rONE = rX) = False by decide, h1, serLen]
    · intro i a b _ _
      simp only [serCode, execs_append, execs_cons, execs_nil, exec, navCode_data π c h1, set_regs,
        Function.update_apply]
      simp [a, b]

theorem ser_nat (o : Nat) (π : List Bool) (hb H R : Nat) (v : Nat)
    (hcode : BlockAt p o (serCode (S := S) .nat o π)) (hH : Fits w H) :
    ∃ g, DetB (spec := spec) w M p o (serCode (S := S) .nat o π).length
      (SerPre w hb H R (ReductionDsl.Ty.nat (S := S)) v π) g (SerPost w (ReductionDsl.Ty.nat (S := S)) v)
      (serTime w (ReductionDsl.Ty.nat (S := S)) v π) := by
  refine ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcode).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) (by simp [serCode, serTime])⟩
  · obtain ⟨hR, h1, -, -, hHC, hn, -, hfit⟩ := hc
    simp only [serCode] at hfit ⊢
    rw [safeAll_append]
    refine ⟨navCode_safe w H hH π c h1 (hR ▸ hn), ?_⟩
    simp only [SafeAll, Safe, exec, navCode_data π c h1, set_regs, Function.update_apply,
      MainSecurity.RAMBinOp.eval, h1, and_true, true_and]
    simp only [serLen] at hfit
    simp
    exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega)⟩
  · obtain ⟨hR, h1, -, -, hHC, hn, hr, hfit⟩ := hc
    simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr] at hr
    refine ⟨[1, v], Or.inr ⟨hr.2, rfl⟩, by simp [serLen], ?_, ?_, ?_⟩
    · simp only [serCode, execs_append, execs_cons, execs_nil, exec, navCode_data π c h1, set_regs,
        set_mem, Function.update_apply, writeWords_cons, writeWords_nil, MainSecurity.RAMBinOp.eval]
      simp only [show (rC = rX) = False by decide, show (rONE = rX) = False by decide, ite_false,
        ite_true, hR, hr.1, h1, show (rX = rC) = False by decide]
    · simp only [serCode, execs_append, execs_cons, execs_nil, exec, navCode_data π c h1, set_regs,
        set_mem, Function.update_apply, MainSecurity.RAMBinOp.eval]
      simp [show (rC = rX) = False by decide, show (rONE = rX) = False by decide, h1, serLen]
    · intro i a b _ _
      simp only [serCode, execs_append, execs_cons, execs_nil, exec, navCode_data π c h1, set_regs,
        set_mem, Function.update_apply]
      simp [a, b]

end Leaves

/-! ## 7. Blobs -/

theorem wordsFor_split {w n : Nat} (hw : 0 < w) : wordsFor w n = n / w + n % w / (n % w) := by
  have hr : n % w < w := Nat.mod_lt _ hw
  have hn : n = n % w + w * (n / w) := (Nat.mod_add_div n w).symm
  unfold wordsFor
  rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]
  generalize n / w = q at hn
  generalize n % w = r at hr hn
  subst hn
  rcases r with _ | r'
  · simp only [Nat.zero_add, Nat.zero_div, Nat.add_zero]
    rw [show w * q + w - 1 = (w - 1) + w * q by omega, Nat.add_mul_div_left _ _ hw,
      Nat.div_eq_of_lt (by omega)]; omega
  · rw [Nat.div_self (by omega), show r' + 1 + w * q + w - 1 = r' + w * (q + 1) by
      rw [Nat.mul_succ]; omega, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt (by omega)]; omega

section Blob

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} [SigCodec S]

/-- Registers after `navCode π ++ basePre`. -/
theorem basePre_regs (π : List Bool) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    let x := navFrom c.data.mem (c.data.regs rR) π
    let n := c.data.mem x
    let W := c.data.regs rWR
    (execs (navCode π ++ basePre) c).data.mem = c.data.mem ∧
    (execs (navCode π ++ basePre) c).data.regs rX = x ∧
    (execs (navCode π ++ basePre) c).data.regs rI = n / W + n % W / (n % W) + 1 ∧
    ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → (execs (navCode π ++ basePre) c).data.regs i = c.data.regs i := by
  intro x n W
  have hd := navCode_data π c h1
  simp only [execs_append, basePre, execs_cons, execs_nil, exec, set_regs, set_mem, hd,
    Function.update_apply, MainSecurity.RAMBinOp.eval]
  refine ⟨by simp, by simp [x], by simp [h1, x, n, W], fun i a b d => by simp [a, b, d]⟩

theorem basePre_safe (π : List Bool) (H : Nat) (hH : Fits w H) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) (hn : NavIn c.data.mem H (c.data.regs rR) π)
    (hw : c.data.regs rWR = w) (hwpos : 0 < w)
    (hnf : Fits w (c.data.mem (navFrom c.data.mem (c.data.regs rR) π)))
    (hK : Fits w (wordsFor w (c.data.mem (navFrom c.data.mem (c.data.regs rR) π)) + 1)) :
    SafeAll w (navCode π ++ basePre) c := by
  rw [safeAll_append]
  refine ⟨navCode_safe w H hH π c h1 hn, ?_⟩
  have hd := navCode_data π c h1
  generalize hx : navFrom c.data.mem (c.data.regs rR) π = x at hnf hK
  generalize hnn : c.data.mem x = n at hnf hK
  rw [wordsFor_split hwpos] at hK
  simp only [basePre, SafeAll, Safe, exec, set_regs, set_mem, hd, Function.update_apply,
    MainSecurity.RAMBinOp.eval]
  simp [hw, h1, hx, hnn]
  refine ⟨fits_mono hnf (Nat.div_le_self _ _), fits_mono hnf (Nat.mod_le _ _),
    fits_mono hnf ((Nat.div_le_self _ _).trans (Nat.mod_le _ _)), fits_mono hK (by omega), hK⟩

theorem ser_base (hwpos : 0 < w) (o : Nat) (π : List Bool) (hb H R : Nat) (b : S.Base)
    (v : S.den b) (hcode : BlockAt p o (serCode (S := S) (.base b) o π)) (hH : Fits w H) :
    ∃ g, DetB (spec := spec) w M p o (serCode (S := S) (.base b) o π).length
      (SerPre w hb H R (ReductionDsl.Ty.base b) v π) g (SerPost w (ReductionDsl.Ty.base b) v)
      (serTime w (ReductionDsl.Ty.base b) v π) := by
  set n := (sEnc b v).length with hn_def
  set K := 1 + wordsFor w n with hK_def
  have hcA : BlockAt p o (navCode π ++ basePre) := hcode.left
  have hcB : BlockAt p (o + (navCode π ++ basePre).length)
      (copyLoop (o + (navCode π ++ basePre).length)) := by
    have := hcode.right; simpa [List.length_append, Nat.add_assoc] using this
  let φ : RAMCfg numRegs → Nat × Nat × (Nat → Nat) × (Fin numRegs → Nat) :=
    fun c => (c.data.regs rX, c.data.regs rC, c.data.mem, c.data.regs)
  let facts : Nat × Nat × (Nat → Nat) × (Fin numRegs → Nat) → Prop :=
    fun a => a.2.2.2 rONE = 1 ∧ a.2.2.2 rZ = 0 ∧ a.1 + K ≤ a.2.1 ∧ Fits w (a.2.1 + K)
  obtain ⟨gB, hB⟩ := det_param (spec := spec) (w := w) (M := M) (p := p)
    (o := o + (navCode π ++ basePre).length) (len := 7) (t := K * 7 + 1)
    (fun c => facts (φ c) ∧ CopyInv (φ c).1 (φ c).2.1 K (φ c).2.2.1 (φ c).2.2.2 K c) φ
    (fun a c => facts a ∧ CopyInv a.1 a.2.1 K a.2.2.1 a.2.2.2 K c)
    (fun c c' => CopyInv (φ c).1 (φ c).2.1 K (φ c).2.2.1 (φ c).2.2.2 0 c')
    (fun c h => h) (fun a => by
      by_cases hf : facts a
      · obtain ⟨g, hg⟩ := copy_det (spec := spec) (w := w) (M := M) (p := p) _ hcB a.1 a.2.1 K
          a.2.2.1 a.2.2.2 hf.1 hf.2.1 hf.2.2.1 hf.2.2.2
        exact ⟨g, hg.mono' (fun c h => h.2) (fun c _ _ hq he => he ▸ hq) le_rfl⟩
      · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) _ 7 (K * 7 + 1) id
          (fun _ _ => True)).mono' (fun c h => hf h.1) (fun c _ h _ => absurd h.1 hf) le_rfl⟩)
  -- facts at entry
  have entry : ∀ c, SerPre w hb H R (ReductionDsl.Ty.base b) v π c →
      let x := navFrom c.data.mem R π
      c.data.regs rR = R ∧ c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
      NavIn c.data.mem H R π ∧ c.data.mem x = n ∧ x + K ≤ c.data.regs rC ∧
      Fits w (c.data.regs rC + K) ∧ Fits w n ∧ unpackWords w c.data.mem (x + 1) n = sEnc b v := by
    intro c hc x
    obtain ⟨hR, h1, hz, hw, hHC, hn, hr, hfit⟩ := hc
    obtain ⟨-, hnf, hm, -, hxH, hun⟩ := hr
    simp only [serLen] at hfit
    have hxH' : x + 1 + wordsFor w n ≤ H := hxH
    exact ⟨hR, h1, hz, hw, hn, hm, by omega, hfit, hnf, hun⟩
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcA).mono'
    (Pre' := SerPre w hb H R (ReductionDsl.Ty.base b) v π) (Q' := fun _ _ => True) (fun c hc => by
      obtain ⟨hR, h1, -, hw, hn, hm, -, hfit, hnf, -⟩ := entry c hc
      refine basePre_safe π H hH c h1 (hR ▸ hn) hw hwpos (by rw [hR, hm]; exact hnf) ?_
      rw [hR, hm]; exact fits_mono hfit (by omega)) (fun _ _ _ h => h) le_rfl
  refine ⟨_, DetB.len_eq ((det_seq hA hB ?_).mono' (fun c h => h) (fun c _ hc hq => ?_)
    (le_of_eq ?_)) ?_⟩
  · -- mid
    intro c _ hc _
    obtain ⟨hR, h1, hz, hw, -, hm, hxK, hfit, -, -⟩ := entry c hc
    obtain ⟨r1, r2, r3, r4⟩ := basePre_regs π c h1
    rw [hR] at r2 r3; rw [hm, hw, ← wordsFor_split hwpos] at r3
    refine ⟨⟨?_, ?_, ?_, ?_⟩, le_rfl, ?_, ?_, ?_, fun _ _ _ _ _ => rfl, ?_⟩
    · simp only [φ]; rw [r4 _ (by decide) (by decide) (by decide), h1]
    · simp only [φ]; rw [r4 _ (by decide) (by decide) (by decide), hz]
    · simp only [φ]; rw [r2, r4 _ (by decide) (by decide) (by decide)]; exact hxK
    · simp only [φ]; rw [r4 _ (by decide) (by decide) (by decide)]; exact hfit
    · rw [r3]; omega
    · simp [φ]
    · simp [φ]
    · simp [φ, writeWords_nil]
  · -- post
    obtain ⟨hR, h1, hz, hw, -, hm, hxK, hfit, -, hun⟩ := entry c hc
    obtain ⟨r1, r2, r3, r4⟩ := basePre_regs π c h1
    obtain ⟨-, hq⟩ := hq
    obtain ⟨-, q1, q2, q3, q4, q5⟩ := hq
    simp only [φ, Nat.sub_zero] at q1 q2 q3 q4 q5
    rw [r1, r2, hR] at q5
    rw [r4 _ (by decide) (by decide) (by decide)] at q3
    set x := navFrom c.data.mem R π with hx
    rw [r4 _ (by decide) (by decide) (by decide)] at q5
    refine ⟨(List.range K).map (fun j => c.data.mem (x + j)), ?_, by simp [serLen, K, n],
      q5, by rw [q3]; simp [serLen, K, n], fun i a b d e => ?_⟩
    · have hws : (List.range K).map (fun j => c.data.mem (x + j)) =
          n :: (List.range (wordsFor w n)).map (fun j => c.data.mem (x + 1 + j)) := by
        rw [hK_def, Nat.add_comm, List.range_succ_eq_map]
        simp [hm, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
      rw [hws]
      refine ⟨_, rfl, by simp [n, sEnc], ?_⟩
      have e : (sEnc b v) = (ReductionDsl.SigCodec.codec b).encode v := rfl
      show List.take (sEnc b v).length _ = sEnc b v
      conv_rhs => rw [← hun]
      simp only [unpackWords, List.flatMap_map, n]
    · rw [q4 i a b d e, r4 i a d e]
  · simp [serTime, K, n, sEnc, basePre]; ring
  · simp [serCode, Nat.add_assoc]

end Blob

/-! ## 8. Composite cases -/

section Composite

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} [SigCodec S] {hb H R : Nat}

theorem iteC_length (cnd : RAMCond numRegs) (o : Nat) (E T : Nat → List (RAMInstr numRegs)) :
    (iteC cnd o E T).length = (E (o + 1)).length + 2 + (T (o + (E (o + 1)).length + 2)).length := by
  simp [iteC]; omega

theorem iteC_parts {o : Nat} {cnd : RAMCond numRegs} {E T : Nat → List (RAMInstr numRegs)}
    (h : BlockAt p o (iteC cnd o E T)) :
    p[o]? = some (.branch cnd (o + (E (o + 1)).length + 2)) ∧
    p[o + 1 + (E (o + 1)).length]? =
      some (.jump (o + ((E (o + 1)).length + 2 + (T (o + (E (o + 1)).length + 2)).length))) ∧
    BlockAt p (o + 1) (E (o + 1)) ∧
    BlockAt p (o + (E (o + 1)).length + 2) (T (o + (E (o + 1)).length + 2)) := by
  have h' : BlockAt p o ([MainSecurity.RAMInstr.branch cnd (o + (E (o + 1)).length + 2)] ++ (E (o + 1) ++
      ([MainSecurity.RAMInstr.jump (o + ((E (o + 1)).length + 2 + (T (o + (E (o + 1)).length + 2)).length))] ++
        T (o + (E (o + 1)).length + 2)))) := by simpa [iteC] using h
  refine ⟨h'.left.singleton, ?_, by simpa using h'.right.left, ?_⟩
  · have := h'.right.right.left.singleton; simpa using this
  · have := h'.right.right.right
    simp only [List.length_singleton] at this
    rwa [show o + 1 + (E (o + 1)).length + 1 = o + (E (o + 1)).length + 2 by omega] at this

theorem serPost_data {t : Ty S} {v : t.denote} {c d c' : RAMCfg numRegs} (h : c.data = d.data)
    (hp : SerPost w t v d c') : SerPost w t v c c' := by
  simp only [SerPost, h] at hp ⊢; exact hp

theorem serPre_goto {t : Ty S} {v : t.denote} {π : List Bool} {c : RAMCfg numRegs} (x : Nat)
    (h : SerPre w hb H R t v π c) : SerPre w hb H R t v π (goto c x) := by
  simpa [SerPre, goto] using h

theorem nav_pre {t : Ty S} {v : t.denote} {π : List Bool} (c : RAMCfg numRegs)
    (h : SerPre w hb H R t v π c) :
    SerPre w hb H R t v π (execs (navCode π) c) ∧
      (execs (navCode π) c).data.regs rX = navFrom (execs (navCode π) c).data.mem R π := by
  have hd := navCode_data π c h.2.1
  obtain ⟨hR, h1, hz, hw, hC, hn, hr, hf⟩ := h
  simp only [SerPre, hd, set_regs, set_mem, Function.update_apply]
  simp [hR, h1, hz, hw, hC, hn, hr, hf]

theorem post_nav {t : Ty S} {v : t.denote} {π : List Bool} (c c' : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) (hp : SerPost w t v (execs (navCode π) c) c') :
    SerPost w t v c c' := by
  have hd := navCode_data π c h1
  obtain ⟨ws, a, b, m, r, q⟩ := hp
  simp only [hd, set_regs, set_mem, Function.update_apply] at m r q
  refine ⟨ws, a, b, m, by simpa using r, fun i i1 i2 i3 i4 => ?_⟩
  rw [q i i1 i2 i3 i4]; simp [i1]

/-- Navigation then a block that starts with `rX` at the value. -/
theorem det_after_nav {t : Ty S} {v : t.denote} {π : List Bool} {o L T : Nat}
    (hnav : BlockAt p o (navCode π)) (hH : Fits w H) {g : RAMCfg numRegs → RAMCfg numRegs}
    (hrest : DetB (spec := spec) w M p (o + (navCode π).length) L
      (fun c => SerPre w hb H R t v π c ∧ c.data.regs rX = navFrom c.data.mem R π) g
      (SerPost w t v) T) :
    DetB (spec := spec) w M p o ((navCode π).length + L) (SerPre w hb H R t v π)
      (fun c => g (execs (navCode π) c)) (fun c c' => SerPost w t v c c')
      ((navCode π).length + T) := by
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hnav).mono'
    (Pre' := SerPre w hb H R t v π) (Q' := fun _ _ => True)
    (fun c h => navCode_safe w H hH π c h.2.1 (h.1 ▸ h.2.2.2.2.2.1)) (fun _ _ _ h => h) le_rfl
  exact (det_seq hA hrest (fun c _ h _ => nav_pre c h)).mono' (fun _ h => h)
    (fun c _ h hq => post_nav c _ h.2.1 hq.2) le_rfl

/-- Prepending one word to a serialization. -/
theorem post_cons {t' : Ty S} {v' : t'.denote} {t : Ty S} {v : t.denote} (k : Nat)
    {c c1 c' : RAMCfg numRegs}
    (h1 : c1.data.mem = Function.update c.data.mem (c.data.regs rC) k)
    (h2 : c1.data.regs rC = c.data.regs rC + 1)
    (h3 : ∀ i, i ≠ rX → i ≠ rC → i ≠ rT → i ≠ rI → c1.data.regs i = c.data.regs i)
    (hl : serLen w t' v' = 1 + serLen w t v)
    (henc : ∀ ws, t.LooseWordEnc w v ws → t'.LooseWordEnc w v' (k :: ws))
    (hp : SerPost w t v c1 c') : SerPost w t' v' c c' := by
  obtain ⟨ws, he, hl', hm, hc, hr⟩ := hp
  refine ⟨k :: ws, henc ws he, by simp [hl', hl]; omega, by rw [hm, h1, h2, writeWords_cons],
    by rw [hc, h2, hl]; omega, fun i a b d e => by rw [hr i a b d e, h3 i a b d e]⟩

/-- Effect of the push pair `store rC k; rC += rONE`. -/
theorem push_data (k : Fin numRegs) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs [MainSecurity.RAMInstr.store rC k, .bin .add rC rC rONE] c).data.mem =
      Function.update c.data.mem (c.data.regs rC) (c.data.regs k) ∧
    (execs [MainSecurity.RAMInstr.store rC k, .bin .add rC rC rONE] c).data.regs rC = c.data.regs rC + 1 ∧
    ∀ i, i ≠ rC → (execs [MainSecurity.RAMInstr.store rC k, .bin .add rC rC rONE] c).data.regs i =
      c.data.regs i := by
  simp only [execs_cons, execs_nil, exec, set_regs, set_mem, Function.update_apply,
    MainSecurity.RAMBinOp.eval]
  refine ⟨?_, by simp [h1], fun i hi => by simp [hi]⟩
  simp

/-- **Tagged arm**: store the tag register `k` (value `kv`), then serialize the child at
`π ++ [b]`. -/
theorem ser_arm (o : Nat) (k : Fin numRegs) (kv : Nat)
    (t' : Ty S) (v' : t'.denote) (π : List Bool) (t : Ty S) (v : t.denote) (b : Bool)
    (hcode : BlockAt p o ([.store rC k, .bin .add rC rC rONE] ++ serCode t (o + 2) (π ++ [b])))
    (IH : BlockAt p (o + 2) (serCode t (o + 2) (π ++ [b])) →
      ∃ g, DetB (spec := spec) w M p (o + 2) (serCode t (o + 2) (π ++ [b])).length
        (SerPre w hb H R t v (π ++ [b])) g (SerPost w t v) (serTime w t v (π ++ [b])))
    (hk : ∀ c, SerPre w hb H R t' v' π c → c.data.regs k = kv)
    (hx : ∀ c, SerPre w hb H R t' v' π c →
      navFrom c.data.mem R π + (if b then 1 else 0) < H ∧
      Computational.Proofs.WordRAM.Compile.Interface.Repr w sEnc hb H c.data.mem t v
        (c.data.mem (navFrom c.data.mem R π + if b then 1 else 0)))
    (hl : serLen w t' v' = 1 + serLen w t v)
    (henc : ∀ ws, t.LooseWordEnc w v ws → t'.LooseWordEnc w v' (kv :: ws)) :
    ∃ g, DetB (spec := spec) w M p o (2 + (serCode t (o + 2) (π ++ [b])).length)
      (SerPre w hb H R t' v' π) g (SerPost w t' v') (2 + serTime w t v (π ++ [b])) := by
  obtain ⟨g, hg⟩ := IH (by simpa using hcode.right)
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcode.left).mono'
    (Pre' := SerPre w hb H R t' v' π) (Q' := fun _ _ => True) (fun c h => ?_) (fun _ _ _ h => h)
    le_rfl
  · refine ⟨_, (det_seq hA hg ?_).mono' (fun _ h => h) (fun c _ h hq => ?_) le_rfl⟩
    · intro c _ h _
      obtain ⟨hR, h1, hz, hw, hC, hn, hr, hf⟩ := h
      obtain ⟨hxH, hrx⟩ := hx c ⟨hR, h1, hz, hw, hC, hn, hr, hf⟩
      obtain ⟨pm, pc, pr⟩ := push_data k c h1
      have hagree : ∀ a, a < H →
          (execs [.store rC k, .bin .add rC rC rONE] c).data.mem a = c.data.mem a := by
        intro a ha
        rw [pm, Function.update_of_ne (by omega)]
      obtain ⟨e1, e2⟩ := nav_stable hagree R π hn
      refine ⟨by rw [pr _ (by decide), hR], by rw [pr _ (by decide), h1],
        by rw [pr _ (by decide), hz], by rw [pr _ (by decide), hw], by rw [pc]; omega, ?_, ?_, ?_⟩
      · exact navIn_append _ _ _ _ _ e2 (by rw [e1]; exact hxH)
      · rw [navFrom_append, e1, hagree _ hxH, pm]
        exact Repr_update w sEnc (Or.inr (by omega)) _ _ _ hrx
      · rw [pc]; rw [hl] at hf; rw [Nat.add_assoc]; exact hf
    · have hk' := hk c h
      obtain ⟨pm, pc, pr⟩ := push_data k c h.2.1
      refine post_cons kv (c1 := execs [.store rC k, .bin .add rC rC rONE] c) ?_ pc ?_ hl henc hq.2
      · rw [pm, hk']
      · intro i a b' d e; exact pr i b'
  · obtain ⟨-, h1, -, -, -, -, -, hf⟩ := h
    simp only [SafeAll, Safe, exec, MainSecurity.RAMBinOp.eval, true_and, and_true]
    simp [h1]; rw [hl] at hf; exact fits_mono hf (by omega)

theorem push_safe (k : Fin numRegs) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hf : Fits w (c.data.regs rC + 1)) :
    SafeAll w [MainSecurity.RAMInstr.store rC k, .bin .add rC rC rONE] c := by
  simp only [SafeAll, Safe, exec, MainSecurity.RAMBinOp.eval, true_and, and_true]
  simp [h1]; exact hf

theorem serPost_unit (c : RAMCfg numRegs) : SerPost w (ReductionDsl.Ty.unit (S := S)) () c c :=
  ⟨[], rfl, rfl, by simp [writeWords_nil], by simp [serLen], fun _ _ _ _ _ => rfl⟩

theorem serPost_goto {t : Ty S} {v : t.denote} {c c' : RAMCfg numRegs} (x : Nat)
    (h : SerPost w t v c c') : SerPost w t v c (goto c' x) := by
  simpa [SerPost, goto] using h

/-- A single tag word `k` (no child). -/
theorem det_tag (o : Nat) (k : Fin numRegs) (kv : Nat) (t' : Ty S) (v' : t'.denote) (π : List Bool)
    (hcode : BlockAt p o [MainSecurity.RAMInstr.store rC k, .bin .add rC rC rONE])
    (hk : ∀ c, SerPre w hb H R t' v' π c → c.data.regs k = kv)
    (hl : serLen w t' v' = 1)
    (henc : t'.LooseWordEnc w v' [kv]) :
    DetB (spec := spec) w M p o 2 (SerPre w hb H R t' v' π)
      (execs [MainSecurity.RAMInstr.store rC k, .bin .add rC rC rONE]) (SerPost w t' v') 2 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcode).mono'
    (fun c h => push_safe k c h.2.1 (by have := h.2.2.2.2.2.2.2; rwa [hl] at this))
    (fun c _ h _ => ?_) le_rfl
  obtain ⟨pm, pc, pr⟩ := push_data k c h.2.1
  refine post_cons kv (t := ReductionDsl.Ty.unit (S := S)) (v := ()) ?_ pc (fun i _ hi _ _ => pr i hi)
    (by simp [hl, serLen]) (fun ws (hw : ws = []) => by subst hw; exact henc) (serPost_unit _)
  rw [pm, hk c h]

theorem ser_opt (hH : Fits w H) (o : Nat) (π : List Bool) (t : Ty S) (v : (ReductionDsl.Ty.opt t).denote)
    (hcode : BlockAt p o (serCode (.opt t) o π))
    (IH : ∀ a o', BlockAt p o' (serCode t o' (π ++ [false])) →
      ∃ g, DetB (spec := spec) w M p o' (serCode t o' (π ++ [false])).length
        (SerPre w hb H R t a (π ++ [false])) g (SerPost w t a) (serTime w t a (π ++ [false]))) :
    ∃ g, DetB (spec := spec) w M p o (serCode (.opt t) o π).length
      (SerPre w hb H R (.opt t) v π) g (SerPost w (.opt t) v) (serTime w (.opt t) v π) := by
  have hc' : BlockAt p o (navCode π ++ iteC (.eq rX rZ) (o + (navCode π).length)
      (fun o' => [.store rC rONE, .bin .add rC rC rONE] ++ serCode t (o' + 2) (π ++ [false]))
      (fun _ => [.store rC rZ, .bin .add rC rC rONE])) := hcode
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hc'.right
  have hlen : (serCode (.opt t) o π).length = (navCode π).length +
      ((2 + (serCode t (o + (navCode π).length + 1 + 2) (π ++ [false])).length) + 2 + 2) := by
    simp [serCode, iteC]; omega
  cases v with
  | none =>
    have hT2 := det_tag (spec := spec) (w := w) (M := M) (hb := hb) (H := H) (R := R) _ rZ 0 (ReductionDsl.Ty.opt t) none π hT
      (fun c h => h.2.2.1) rfl rfl
    have hI := det_ite_true (.eq rX rZ)
      (Pre := fun c => SerPre w hb H R (ReductionDsl.Ty.opt t) none π c ∧ c.data.regs rX =
        navFrom c.data.mem R π) hbr hj hT2
      (fun c _ h => by
        simp only [condHolds, decide_eq_true_eq]; rw [h.2, h.1.2.2.1]; exact h.1.2.2.2.2.2.2.1)
      (fun c _ h => serPre_goto _ h.1)
    have hN := det_after_nav (spec := spec) (M := M) hc'.left hH
      (hI.mono' (fun _ h => h) (fun c _ _ hq => serPost_data (goto_data c _).symm hq) le_rfl)
    exact ⟨_, DetB.len_eq (hN.mono' (fun _ h => h) (fun _ _ _ h => h)
      (by simp [serTime])) (by rw [hlen]; simp; omega)⟩
  | some a =>
    obtain ⟨gA, hA⟩ := ser_arm (spec := spec) (M := M) (p := p) (hb := hb) (H := H) (R := R)
      (o + (navCode π).length + 1) rONE 1 (ReductionDsl.Ty.opt t) (some a) π t a false hE
      (IH a _) (fun c h => h.2.1)
      (fun c h => by
        obtain ⟨-, -, -, -, -, -, ⟨-, -, h3, h4⟩, -⟩ := h
        simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact ⟨by omega, h4⟩)
      rfl (fun ws h => ⟨ws, rfl, h⟩)
    have hI := det_ite_false (.eq rX rZ)
      (Pre := fun c => SerPre w hb H R (ReductionDsl.Ty.opt t) (some a) π c ∧ c.data.regs rX =
        navFrom c.data.mem R π) hbr hj (DetB.len_eq hA (by simp; omega))
      (fun c _ h => by
        simp only [condHolds, decide_eq_false_iff_not]; rw [h.2, h.1.2.2.1]
        have := h.1.2.2.2.2.2.2.1.1; omega)
      (fun c _ h => serPre_goto _ h.1)
    have hN := det_after_nav (spec := spec) (M := M) hc'.left hH
      (hI.mono' (fun _ h => h)
        (fun c _ _ hq => serPost_goto _ (serPost_data (goto_data c _).symm hq)) le_rfl)
    exact ⟨_, DetB.len_eq (hN.mono' (fun _ h => h) (fun _ _ _ h => h)
      (by simp [serTime]; omega)) (by rw [hlen]; simp [serCode_length]; omega)⟩

theorem load_data (c : RAMCfg numRegs) :
    (execs [MainSecurity.RAMInstr.load rT rX] c).data.mem = c.data.mem ∧
    (execs [MainSecurity.RAMInstr.load rT rX] c).data.regs rT = c.data.mem (c.data.regs rX) ∧
    ∀ i, i ≠ rT → (execs [MainSecurity.RAMInstr.load rT rX] c).data.regs i = c.data.regs i := by
  simp only [execs_cons, execs_nil, exec, set_regs, set_mem, Function.update_apply]
  exact ⟨by simp, by simp, fun i hi => by simp [hi]⟩

theorem serPre_frameT {t : Ty S} {v : t.denote} {π : List Bool} {c c1 : RAMCfg numRegs}
    (hm : c1.data.mem = c.data.mem) (hr : ∀ i, i ≠ rT → c1.data.regs i = c.data.regs i)
    (h : SerPre w hb H R t v π c) : SerPre w hb H R t v π c1 := by
  simp only [SerPre] at h ⊢
  rw [hm, hr rR (by decide), hr rONE (by decide), hr rZ (by decide), hr rWR (by decide),
    hr rC (by decide)]
  exact h

theorem serPost_frameT {t : Ty S} {v : t.denote} {c c1 c' : RAMCfg numRegs}
    (hm : c1.data.mem = c.data.mem) (hr : ∀ i, i ≠ rT → c1.data.regs i = c.data.regs i)
    (hp : SerPost w t v c1 c') : SerPost w t v c c' := by
  obtain ⟨ws, a, b, m, rc, q⟩ := hp
  refine ⟨ws, a, b, by rw [m, hm, hr rC (by decide)], by rw [rc, hr rC (by decide)],
    fun i i1 i2 i3 i4 => by rw [q i i1 i2 i3 i4, hr i i3]⟩

/-- `rT := mem rX`, then a block that may use the loaded tag. -/
theorem det_load_rest {t : Ty S} {v : t.denote} {π : List Bool} {o L T : Nat}
    (hL : BlockAt p o [MainSecurity.RAMInstr.load rT rX]) {g : RAMCfg numRegs → RAMCfg numRegs}
    (hI : DetB (spec := spec) w M p (o + 1) L
      (fun c => SerPre w hb H R t v π c ∧ c.data.regs rX = navFrom c.data.mem R π ∧
        c.data.regs rT = c.data.mem (navFrom c.data.mem R π)) g (SerPost w t v) T) :
    DetB (spec := spec) w M p o (1 + L)
      (fun c => SerPre w hb H R t v π c ∧ c.data.regs rX = navFrom c.data.mem R π)
      (fun c => g (execs [MainSecurity.RAMInstr.load rT rX] c)) (SerPost w t v) (1 + T) := by
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hL).mono'
    (Pre' := fun c => SerPre w hb H R t v π c ∧ c.data.regs rX = navFrom c.data.mem R π)
    (Q' := fun _ _ => True) (fun c _ => by simp [SafeAll, Safe]) (fun _ _ _ h => h) le_rfl
  refine DetB.len_eq ((det_seq hA hI (fun c _ h _ => ?_)).mono' (fun _ h => h)
    (fun c _ _ hq => ?_) (by simp only [List.length_singleton, le_refl]))
    (by simp only [List.length_singleton])
  · obtain ⟨lm, lt, lr⟩ := load_data c
    refine ⟨serPre_frameT lm lr h.1, by rw [lr rX (by decide), lm]; exact h.2, ?_⟩
    rw [lt, lm, h.2]
  · obtain ⟨lm, -, lr⟩ := load_data c
    exact serPost_frameT lm lr hq.2

theorem ser_sum (hH : Fits w H) (o : Nat) (π : List Bool) (t u : Ty S) (v : (ReductionDsl.Ty.sum t u).denote)
    (hcode : BlockAt p o (serCode (.sum t u) o π))
    (IHt : ∀ a o', BlockAt p o' (serCode t o' (π ++ [true])) →
      ∃ g, DetB (spec := spec) w M p o' (serCode t o' (π ++ [true])).length
        (SerPre w hb H R t a (π ++ [true])) g (SerPost w t a) (serTime w t a (π ++ [true])))
    (IHu : ∀ a o', BlockAt p o' (serCode u o' (π ++ [true])) →
      ∃ g, DetB (spec := spec) w M p o' (serCode u o' (π ++ [true])).length
        (SerPre w hb H R u a (π ++ [true])) g (SerPost w u a) (serTime w u a (π ++ [true]))) :
    ∃ g, DetB (spec := spec) w M p o (serCode (.sum t u) o π).length
      (SerPre w hb H R (.sum t u) v π) g (SerPost w (.sum t u) v) (serTime w (.sum t u) v π) := by
  have hc' : BlockAt p o (navCode π ++ ([.load rT rX] ++ iteC (.eq rT rZ)
      (o + (navCode π).length + 1)
      (fun o' => [.store rC rONE, .bin .add rC rC rONE] ++ serCode u (o' + 2) (π ++ [true]))
      (fun o' => [.store rC rZ, .bin .add rC rC rONE] ++ serCode t (o' + 2) (π ++ [true])))) :=
    hcode
  have hI : BlockAt p (o + (navCode π).length + 1) (iteC (.eq rT rZ)
      (o + (navCode π).length + 1)
      (fun o' => [.store rC rONE, .bin .add rC rC rONE] ++ serCode u (o' + 2) (π ++ [true]))
      (fun o' => [.store rC rZ, .bin .add rC rC rONE] ++ serCode t (o' + 2) (π ++ [true]))) :=
    hc'.right.right
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hI
  have hlen : (serCode (.sum t u) o π).length = (navCode π).length + (1 +
      ((2 + (serCode u (o + (navCode π).length + 1 + 1 + 2) (π ++ [true])).length) + 2 +
        (2 + (serCode t (o + (navCode π).length + 1 +
          (2 + (serCode u (o + (navCode π).length + 1 + 1 + 2) (π ++ [true])).length) + 2 + 2)
          (π ++ [true])).length))) := by
    simp [serCode, iteC]; simp only [serCode_length]; omega
  cases v with
  | inl a =>
    obtain ⟨gA, hA⟩ := ser_arm (spec := spec) (M := M) (p := p) (hb := hb) (H := H) (R := R)
      _ rZ 0 (ReductionDsl.Ty.sum t u) (.inl a) π t a true hT
      (IHt a _) (fun c h => h.2.2.1)
      (fun c h => by
        obtain ⟨-, -, -, -, -, -, ⟨-, -, h3, -, h5⟩, -⟩ := h
        simp only [ite_true]; exact ⟨by omega, h5⟩)
      rfl (fun ws h => ⟨ws, rfl, h⟩)
    have hI2 := det_ite_true (.eq rT rZ)
      (Pre := fun c => SerPre w hb H R (ReductionDsl.Ty.sum t u) (.inl a) π c ∧
        c.data.regs rX = navFrom c.data.mem R π ∧
        c.data.regs rT = c.data.mem (navFrom c.data.mem R π)) hbr hj
      (DetB.len_eq hA (by simp only [List.length_append, List.length_cons, List.length_nil]))
      (fun c _ h => by
        simp only [condHolds, decide_eq_true_eq]; rw [h.2.2, h.1.2.2.1]
        exact h.1.2.2.2.2.2.2.1.2.2.2.1)
      (fun c _ h => serPre_goto _ h.1)
    have hN := det_after_nav (spec := spec) (M := M) hc'.left hH
      (det_load_rest hc'.right.left
        (hI2.mono' (fun _ h => h) (fun c _ _ hq => serPost_data (goto_data c _).symm hq) le_rfl))
    exact ⟨_, DetB.len_eq (hN.mono' (fun _ h => h) (fun _ _ _ h => h)
      (by simp [serTime]; omega)) (by rw [hlen]; simp [serCode_length]; omega)⟩
  | inr b =>
    obtain ⟨gA, hA⟩ := ser_arm (spec := spec) (M := M) (p := p) (hb := hb) (H := H) (R := R)
      _ rONE 1 (ReductionDsl.Ty.sum t u) (.inr b) π u b true hE
      (IHu b _) (fun c h => h.2.1)
      (fun c h => by
        obtain ⟨-, -, -, -, -, -, ⟨-, -, h3, -, h5⟩, -⟩ := h
        simp only [ite_true]; exact ⟨by omega, h5⟩)
      rfl (fun ws h => ⟨ws, rfl, h⟩)
    have hI2 := det_ite_false (.eq rT rZ)
      (Pre := fun c => SerPre w hb H R (ReductionDsl.Ty.sum t u) (.inr b) π c ∧
        c.data.regs rX = navFrom c.data.mem R π ∧
        c.data.regs rT = c.data.mem (navFrom c.data.mem R π)) hbr hj
      (DetB.len_eq hA (by simp only [List.length_append, List.length_cons, List.length_nil]))
      (fun c _ h => by
        simp only [condHolds, decide_eq_false_iff_not]; rw [h.2.2, h.1.2.2.1]
        rw [h.1.2.2.2.2.2.2.1.2.2.2.1]; omega)
      (fun c _ h => serPre_goto _ h.1)
    have hN := det_after_nav (spec := spec) (M := M) hc'.left hH
      (det_load_rest hc'.right.left
        (hI2.mono' (fun _ h => h)
          (fun c _ _ hq => serPost_goto _ (serPost_data (goto_data c _).symm hq)) le_rfl))
    exact ⟨_, DetB.len_eq (hN.mono' (fun _ h => h) (fun _ _ _ h => h)
      (by simp [serTime]; omega)) (by rw [hlen]; simp [serCode_length]; omega)⟩

theorem serPre_fst {t u : Ty S} {v : (ReductionDsl.Ty.prod t u).denote} {π : List Bool} {c : RAMCfg numRegs}
    (h : SerPre w hb H R (.prod t u) v π c) : SerPre w hb H R t v.1 (π ++ [false]) c := by
  obtain ⟨hR, h1, hz, hw, hC, hn, ⟨-, -, h3, h4, -⟩, hf⟩ := h
  refine ⟨hR, h1, hz, hw, hC, navIn_append _ _ _ _ _ hn (by simp; omega), ?_,
    fits_mono hf (by simp [serLen])⟩
  rw [navFrom_append]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact h4

theorem serPre_snd {t u : Ty S} {v : (ReductionDsl.Ty.prod t u).denote} {π : List Bool} {c c1 : RAMCfg numRegs}
    (h : SerPre w hb H R (.prod t u) v π c) (hp : SerPost w t v.1 c c1) :
    SerPre w hb H R u v.2 (π ++ [true]) c1 := by
  obtain ⟨hR, h1, hz, hw, hC, hn, ⟨-, -, h3, -, h5⟩, hf⟩ := h
  obtain ⟨ws, -, hl, hm, hc, hr⟩ := hp
  have hagree : ∀ a, a < H → c1.data.mem a = c.data.mem a := by
    intro a ha; rw [hm]; exact writeWords_out _ _ _ _ (Or.inl (by omega))
  obtain ⟨e1, e2⟩ := nav_stable hagree R π hn
  refine ⟨by rw [hr _ (by decide) (by decide) (by decide) (by decide), hR],
    by rw [hr _ (by decide) (by decide) (by decide) (by decide), h1],
    by rw [hr _ (by decide) (by decide) (by decide) (by decide), hz],
    by rw [hr _ (by decide) (by decide) (by decide) (by decide), hw], by rw [hc]; omega,
    navIn_append _ _ _ _ _ e2 (by rw [e1]; simp; omega), ?_, ?_⟩
  · rw [navFrom_append, e1]; simp only [ite_true]; rw [hagree _ (by omega)]
    exact Repr_stable w sEnc (fun a _ ha => hagree a ha) _ _ _ h5
  · rw [hc, Nat.add_assoc]; simpa [serLen] using hf

theorem serPost_prod {t u : Ty S} {v : (ReductionDsl.Ty.prod t u).denote} {c c1 c' : RAMCfg numRegs}
    (h1 : SerPost w t v.1 c c1) (h2 : SerPost w u v.2 c1 c') : SerPost w (.prod t u) v c c' := by
  obtain ⟨ws1, he1, hl1, hm1, hc1, hr1⟩ := h1
  obtain ⟨ws2, he2, hl2, hm2, hc2, hr2⟩ := h2
  refine ⟨ws1 ++ ws2, ⟨ws1, ws2, rfl, he1, he2⟩, by simp [serLen, hl1, hl2], ?_, ?_,
    fun i a b d e => by rw [hr2 i a b d e, hr1 i a b d e]⟩
  · rw [hm2, hm1, hc1, writeWords_append, hl1]
  · rw [hc2, hc1]; simp [serLen]; omega

theorem ser_prod (o : Nat) (π : List Bool) (t u : Ty S) (v : (ReductionDsl.Ty.prod t u).denote)
    (hcode : BlockAt p o (serCode (.prod t u) o π))
    (IHt : ∀ a o', BlockAt p o' (serCode t o' (π ++ [false])) →
      ∃ g, DetB (spec := spec) w M p o' (serCode t o' (π ++ [false])).length
        (SerPre w hb H R t a (π ++ [false])) g (SerPost w t a) (serTime w t a (π ++ [false])))
    (IHu : ∀ a o', BlockAt p o' (serCode u o' (π ++ [true])) →
      ∃ g, DetB (spec := spec) w M p o' (serCode u o' (π ++ [true])).length
        (SerPre w hb H R u a (π ++ [true])) g (SerPost w u a) (serTime w u a (π ++ [true]))) :
    ∃ g, DetB (spec := spec) w M p o (serCode (.prod t u) o π).length
      (SerPre w hb H R (.prod t u) v π) g (SerPost w (.prod t u) v)
      (serTime w (.prod t u) v π) := by
  have hc' : BlockAt p o (serCode t o (π ++ [false]) ++
      serCode u (o + (serCode t o (π ++ [false])).length) (π ++ [true])) := hcode
  obtain ⟨g1, h1⟩ := IHt v.1 o hc'.left
  obtain ⟨g2, h2⟩ := IHu v.2 _ hc'.right
  have h1' := h1.mono' (Pre' := SerPre w hb H R (.prod t u) v π)
    (Q' := fun c c' => SerPre w hb H R (.prod t u) v π c ∧ SerPost w t v.1 c c')
    (fun _ h => serPre_fst h) (fun _ _ h hq => ⟨h, hq⟩) le_rfl
  exact ⟨_, DetB.len_eq ((det_seq h1' h2 (fun c _ _ hq => serPre_snd hq.1 hq.2)).mono'
    (fun _ h => h) (fun _ _ _ hq => serPost_prod hq.1.2 hq.2) (by simp [serTime]))
    (by simp [serCode])⟩

end Composite

section Main

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} [SigCodec S] {hb H R : Nat}

/-! ## 9. Main theorem -/

/-- **The operand serializer.** For a flat type `t`, `serCode t o π` turns `SerPre` into `SerPost`
deterministically within `serTime w t v π` steps. -/
theorem ser_det (hw : 0 < w) (hH : Fits w H) :
    ∀ (t : Ty S), tyFlat t → ∀ (o : Nat) (π : List Bool) (v : t.denote),
      BlockAt p o (serCode t o π) →
      ∃ g, DetB (spec := spec) w M p o (serCode t o π).length (SerPre w hb H R t v π) g
        (SerPost w t v) (serTime w t v π)
  | .unit, _, o, π, v, _ => ser_unit o π hb H R v
  | .bool, _, o, π, v, hc => ser_bool o π hb H R v hc hH
  | .nat, _, o, π, v, hc => ser_nat o π hb H R v hc hH
  | .base b, _, o, π, v, hc => ser_base hw o π hb H R b v hc hH
  | .opt t, ht, o, π, v, hc =>
      ser_opt hH o π t v hc (fun a o' h => ser_det hw hH t ht o' _ a h)
  | .sum t u, ht, o, π, v, hc =>
      ser_sum hH o π t u v hc (fun a o' h => ser_det hw hH t ht.1 o' _ a h)
        (fun a o' h => ser_det hw hH u ht.2 o' _ a h)
  | .prod t u, ht, o, π, v, hc =>
      ser_prod o π t u v hc (fun a o' h => ser_det hw hH t ht.1 o' _ a h)
        (fun a o' h => ser_det hw hH u ht.2 o' _ a h)
  | .list _, ht, _, _, _, _ => ht.elim
  | .tbl _, ht, _, _, _, _ => ht.elim

/-! ## 10. Closed-form time bound -/

theorem navCode_length_le (π : List Bool) : (navCode π).length ≤ 2 * π.length + 1 := by
  have := navSteps_length_le π; simp [navCode]; omega

/-- `serTime` is linear in the words written, plus a `nodes × (depth + nodes)` overhead. -/
theorem serTime_le (w : Nat) : ∀ (t : Ty S) (v : t.denote) (π : List Bool),
    serTime w t v π ≤ tyNodes t * (2 * π.length + 2 * tyNodes t + 8) + 7 * serLen w t v
  | .unit, _, π => by simp [serTime]
  | .bool, _, π => by have := navCode_length_le π; simp [serTime, tyNodes]; omega
  | .nat, _, π => by have := navCode_length_le π; simp [serTime, tyNodes]; omega
  | .base b, v, π => by have := navCode_length_le π; simp [serTime, tyNodes, serLen]; omega
  | .opt t, none, π => by have := navCode_length_le π; simp [serTime, tyNodes, serLen]; nlinarith
  | .opt t, some a, π => by
      have := navCode_length_le π; have ih := serTime_le w t a (π ++ [false])
      simp only [serTime, tyNodes, serLen, List.length_append, List.length_singleton] at ih ⊢
      nlinarith
  | .sum t u, .inl a, π => by
      have := navCode_length_le π; have ih := serTime_le w t a (π ++ [true])
      simp only [serTime, tyNodes, serLen, List.length_append, List.length_singleton] at ih ⊢
      nlinarith
  | .sum t u, .inr b, π => by
      have := navCode_length_le π; have ih := serTime_le w u b (π ++ [true])
      simp only [serTime, tyNodes, serLen, List.length_append, List.length_singleton] at ih ⊢
      nlinarith
  | .prod t u, v, π => by
      have ih1 := serTime_le w t v.1 (π ++ [false]); have ih2 := serTime_le w u v.2 (π ++ [true])
      simp only [serTime, tyNodes, serLen, List.length_append, List.length_singleton] at ih1 ih2 ⊢
      nlinarith
  | .list _, _, π => by simp [serTime]
  | .tbl _, _, π => by simp [serTime]

end Main

end Computational.Proofs.WordRAM.Compile.MacroWord.Ser
