/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.Nav  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec

/-! # Operand serializer (op-call templates, H7). **Not trusted.** -/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond Fits
  wordsFor writeWords unpackWords wordBits)
open ReductionDsl (Sig Ty SigCodec)

open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (CopyInv NavIn copyLoop copy_det fits_mono
  fne_of navCode navCode_data navCode_safe navFrom navFrom_append navIn_append navSteps_length_le
  nav_stable rC rI rONE rR rT rWR rX rZ set_mem set_regs writeWords_nil)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.Ser

open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds goto_data)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append
  execs_append execs_cons execs_nil Repr_update AgreeOn Repr_stable)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_loop
  det_seq det_ite_true det_ite_false det_vac det_of)
open Computational.Proofs.WordRAM.Compile.MacroWord.Words (writeWords_out writeWords_in)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (execs_onlyWrites execs_noStore
  execs_avoidReg)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open OracleComp OracleSpec

variable {S : Sig}

local notation "fne" => fne_of rfl

local macro "ev_ram" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [execs_append, execs_cons, execs_nil, exec, SafeAll, Safe, RAMBinOp.eval,
    set_mem, set_regs, Function.update_apply, Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
    true_and, and_true, $xs,*])

/-- The statement-side encoding of base sorts used by the word codec. -/
@[expose] def sEnc [SigCodec S] (b : S.Base) (v : S.den b) : List Bool :=
  (ReductionDsl.SigCodec.codec b).encode v

section Generic

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {r w : Nat} {M : RAMMacros} {p : RAMProgram r}

/-- **Parameterized blocks.** -/
theorem det_param {A : Type} {o len t : Nat} (Pre : RAMCfg r → Prop) (φ : RAMCfg r → A)
    (Pa : A → RAMCfg r → Prop) (Q : RAMCfg r → RAMCfg r → Prop)
    (hPa : ∀ c, Pre c → Pa (φ c) c)
    (h : ∀ a, ∃ g, DetB (spec := spec) w M p o len (Pa a) g (fun c c' => φ c = a → Q c c') t) :
    ∃ g, DetB (spec := spec) w M p o len Pre g Q t := by
  classical
  choose G hG using h
  exact ⟨fun c => G (φ c) c,
    fun c hc T hT => (hG (φ c)).run c ⟨hc.1, hPa c hc.2⟩ T hT,
    fun c hc c' hc' => let ⟨⟨h1, h2, h3⟩, h4⟩ := (hG (φ c)).post c ⟨hc.1, hPa c hc.2⟩ c' hc'
      ⟨⟨h1, h2, h3 rfl⟩, h4⟩⟩

/-- Rewrite the length of a block. -/
theorem DetB.len_eq {o len len' t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} (h : DetB (spec := spec) w M p o len Pre g Q t)
    (e : len = len') : DetB (spec := spec) w M p o len' Pre g Q t := e ▸ h

/-- Parameterized copy loop (shared by `ser_base` and `des_base`). -/
theorem copyLoop_det {p : RAMProgram numRegs} {o K : Nat} (hb : BlockAt p o (copyLoop o)) :
    ∃ g, DetB (spec := spec) w M p o 7
      (fun c => c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧
        c.data.regs rX + K ≤ c.data.regs rC ∧ Fits w (c.data.regs rC + K) ∧ c.data.regs rI = K) g
      (fun c c' => CopyInv (c.data.regs rX) (c.data.regs rC) K c.data.mem c.data.regs 0 c')
      (K * 7 + 1) := by
  let φ : RAMCfg numRegs → Nat × Nat × (Nat → Nat) × (Fin numRegs → Nat) :=
    fun c => (c.data.regs rX, c.data.regs rC, c.data.mem, c.data.regs)
  let facts : Nat × Nat × (Nat → Nat) × (Fin numRegs → Nat) → Prop :=
    fun a => a.2.2.2 rONE = 1 ∧ a.2.2.2 rZ = 0 ∧ a.1 + K ≤ a.2.1 ∧ Fits w (a.2.1 + K)
  refine det_param (spec := spec) _ φ (fun a c => facts a ∧ CopyInv a.1 a.2.1 K a.2.2.1 a.2.2.2 K c)
    _ (fun _ h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, le_rfl, h.2.2.2.2,
      by simp only [φ, Nat.sub_self, Nat.add_zero], by simp only [φ, Nat.sub_self, Nat.add_zero],
      fun _ _ _ _ _ => rfl, by simp only [φ, Nat.sub_self, List.range_zero, List.map_nil, writeWords_nil]⟩)
    fun a => ?_
  by_cases hf : facts a
  · obtain ⟨g, hg⟩ := copy_det (spec := spec) (w := w) (M := M) (p := p) o hb a.1 a.2.1 K
      a.2.2.1 a.2.2.2 hf.1 hf.2.1 hf.2.2.1 hf.2.2.2
    exact ⟨g, hg.mono' (fun _ h => h.2) (fun _ _ _ hq he => by subst he; exact hq) le_rfl⟩
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) o 7 (K * 7 + 1) id
      (fun _ _ => True)).mono' (fun _ h => hf h.1) (fun _ _ h _ => absurd h.1 hf) le_rfl⟩

end Generic

/-- `rI := wordsFor w (mem rX) + 1` without overflow. -/
@[expose] def basePre : List (RAMInstr numRegs) :=
  [.load rT rX, .bin .div rI rT rWR, .bin .mod rT rT rWR, .bin .div rT rT rT,
    .bin .add rI rI rT, .bin .add rI rI rONE]

/-- `if cnd then T else E`, laid out as `Control.ite_spec` at offset `o`. -/
@[expose] def iteC (cnd : RAMCond numRegs) (o : Nat) (E T : Nat → List (RAMInstr numRegs)) :
    List (RAMInstr numRegs) :=
  let e := E (o + 1); let t := T (o + e.length + 2)
  .branch cnd (o + e.length + 2) :: e ++ .jump (o + (e.length + 2 + t.length)) :: t

/-- The serializer of a flat type at offset `o`, for the value at path `π` from `rR`. -/
@[expose] def serCode : Ty S → Nat → List Bool → List (RAMInstr numRegs)
  | .unit, _, _ | .list _, _, _ | .tbl _, _, _ => []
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

/-- Code size of the serializer (independent of the offset, `serCode_length`). -/
@[expose] def serSz (t : Ty S) (π : List Bool) : Nat := (serCode t 0 π).length

theorem serCode_length (t : Ty S) (o : Nat) (π : List Bool) :
    (serCode t o π).length = serSz t π := by
  unfold serSz
  induction t generalizing o π with
  | opt t ih => simp only [serCode, iteC, List.length_append, List.length_cons, ih _ (π ++ [false])]
  | sum t u iht ihu => simp only [serCode, iteC, List.length_append, List.length_cons, iht _ (π ++ [true]), ihu _ (π ++ [true])]
  | prod t u iht ihu => simp only [serCode, List.length_append, iht _ (π ++ [false]), ihu _ (π ++ [true])]
  | _ => simp only [serCode, List.length_append, Nav.copyLoop_length]

/-- Words written for `v : t`. -/
@[expose] def serLen [SigCodec S] (w : Nat) : (t : Ty S) → t.denote → Nat
  | .base b, v => 1 + wordsFor w (sEnc b v).length
  | .unit, _ | .list _, _ | .tbl _, _ => 0
  | .bool, _ | .opt _, none => 1
  | .nat, _ => 2
  | .opt t, some a => 1 + serLen w t a
  | .prod t u, v => serLen w t v.1 + serLen w u v.2
  | .sum t _, .inl a => 1 + serLen w t a
  | .sum _ u, .inr b => 1 + serLen w u b

/-- Time of `serCode t _ π` on `v`. -/
@[expose] def serTime [SigCodec S] (w : Nat) : (t : Ty S) → t.denote → List Bool → Nat
  | .base b, v, π => (navCode π).length + 6 + (1 + wordsFor w (sEnc b v).length) * 7 + 1
  | .unit, _, _ | .list _, _, _ | .tbl _, _, _ => 0
  | .bool, _, π => (navCode π).length + 2
  | .nat, _, π | .opt _, none, π => (navCode π).length + 4
  | .opt t, some a, π => (navCode π).length + 4 + serTime w t a (π ++ [false])
  | .prod t u, v, π => serTime w t v.1 (π ++ [false]) + serTime w u v.2 (π ++ [true])
  | .sum t _, .inl a, π => (navCode π).length + 5 + serTime w t a (π ++ [true])
  | .sum _ u, .inr b, π => (navCode π).length + 5 + serTime w u b (π ++ [true])

/-- Entry of the serializer of `v : t` at path `π` from root `R`, heap window `[hb, H)`. -/
@[expose] def SerPre [SigCodec S] (w hb H R : Nat) (t : Ty S) (v : t.denote) (π : List Bool)
    (c : RAMCfg numRegs) : Prop :=
  c.data.regs rR = R ∧ c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
  H ≤ c.data.regs rC ∧ NavIn c.data.mem H R π ∧
  Repr w sEnc hb H c.data.mem t v (navFrom c.data.mem R π) ∧
  Fits w (c.data.regs rC + serLen w t v)

/-- Exit: the words `ws` (a loose image of `v`) are appended at the old `rC`. -/
@[expose] def SerPost [SigCodec S] (w : Nat) (t : Ty S) (v : t.denote) (c c' : RAMCfg numRegs) :
    Prop :=
  ∃ ws, t.LooseWordEnc w v ws ∧ ws.length = serLen w t v ∧
    c'.data.mem = writeWords c.data.mem (c.data.regs rC) ws ∧
    c'.data.regs rC = c.data.regs rC + serLen w t v ∧
    ∀ i, i ≠ rX → i ≠ rC → i ≠ rT → i ≠ rI → c'.data.regs i = c.data.regs i

theorem writeWords_cons (m : Nat → Nat) (a v : Nat) (ws : List Nat) :
    writeWords m a (v :: ws) = writeWords (Function.update m a v) (a + 1) ws := by
  funext i; simp only [writeWords, Function.update_apply, List.length_cons]
  by_cases h1 : i = a
  · subst h1; simp only [le_refl, Nat.lt_add_of_pos_right (Nat.succ_pos _), and_self, ite_true,
      Nat.sub_self, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      show ¬ (i + 1 ≤ i ∧ i < i + 1 + ws.length) by omega, ite_false]
  · by_cases h2 : a + 1 ≤ i ∧ i < a + 1 + ws.length
    · obtain ⟨k, rfl⟩ : ∃ k, i = a + 1 + k := ⟨i - (a + 1), by omega⟩
      simp only [show a ≤ a + 1 + k ∧ a + 1 + k < a + (ws.length + 1) by omega, h2, and_self,
        ite_true, show a + 1 + k - a = k + 1 by omega, show a + 1 + k - (a + 1) = k by omega,
        List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    · simp only [show ¬ (a ≤ i ∧ i < a + (ws.length + 1)) by omega, h2, h1, ite_false]

theorem writeWords_append (m : Nat → Nat) (a : Nat) (u v : List Nat) :
    writeWords m a (u ++ v) = writeWords (writeWords m a u) (a + u.length) v := by
  induction u generalizing m a with
  | nil => simp only [List.nil_append, writeWords_nil, List.length_nil, Nat.add_zero]
  | cons x u ih =>
      rw [List.cons_append, writeWords_cons, writeWords_cons, ih, List.length_cons]
      congr 1; omega

theorem writeWords_single (m : Nat → Nat) (a v : Nat) :
    writeWords m a [v] = Function.update m a v := by
  rw [writeWords_cons, writeWords_nil]

theorem wordsFor_split {w n : Nat} (hw : 0 < w) : wordsFor w n = n / w + n % w / (n % w) := by
  have hr : n % w < w := Nat.mod_lt _ hw
  have hn : n = n % w + w * (n / w) := (Nat.mod_add_div n w).symm
  unfold wordsFor; rw [ite_eq_right_iff.2 fun h => absurd h (by omega)]
  generalize n / w = q at hn; generalize n % w = r at hr hn; subst hn
  rcases r with _ | r'
  · rw [Nat.zero_add, Nat.zero_div, Nat.add_zero, show w * q + w - 1 = (w - 1) + w * q by omega,
      Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · rw [Nat.div_self (by omega), show r' + 1 + w * q + w - 1 = r' + w * (q + 1) by rw [Nat.mul_succ]; omega,
      Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt (by omega), Nat.zero_add]

section LeavesAndComposite

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} [SigCodec S]

theorem ser_unit (o : Nat) (π : List Bool) (hb H R : Nat) (v : Unit) :
    ∃ g, DetB (spec := spec) w M p o (serCode (S := S) .unit o π).length
      (SerPre w hb H R (Ty.unit (S := S)) v π) g (SerPost w (Ty.unit (S := S)) v)
      (serTime w (Ty.unit (S := S)) v π) :=
  ⟨id, DetB.len_eq ((det_straight (spec := spec) (w := w) (M := M) (p := p) [] o
      fun _ hi => by simp at hi).mono' (fun _ _ => trivial)
      (fun _ _ _ _ => ⟨[], rfl, rfl, (writeWords_nil _ _).symm, rfl, fun _ _ _ _ _ => rfl⟩)
      le_rfl) rfl⟩

theorem ser_bool (o : Nat) (π : List Bool) (hb H R : Nat) (v : Bool)
    (hcode : BlockAt p o (serCode (S := S) .bool o π)) (hH : Fits w H) :
    ∃ g, DetB (spec := spec) w M p o (serCode (S := S) .bool o π).length
      (SerPre w hb H R (Ty.bool (S := S)) v π) g (SerPost w (Ty.bool (S := S)) v)
      (serTime w (Ty.bool (S := S)) v π) := by
  refine ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcode).mono'
    (fun c ⟨hR, h1, _, _, _, hn, _, hfit⟩ => ?_) (fun c _ ⟨hR, h1, _, _, _, _, hr, _⟩ _ => ?_)
    (by simp only [serCode, serTime, List.length_append, List.length_cons, List.length_nil, le_refl])⟩
  · rw [serCode, safeAll_append]
    refine ⟨navCode_safe w H hH π c h1 (hR ▸ hn), ?_⟩
    ev_ram [navCode_data π c h1, h1]; exact hfit
  · simp only [Interface.Repr] at hr; have hd := navCode_data π c h1
    refine ⟨[if v then 1 else 0], rfl, rfl,
      by ev_ram [serCode, hd, hR, hr, writeWords_single],
      by ev_ram [serCode, hd, h1, serLen],
      fun i a b _ _ => by rw [serCode, execs_append, execs_onlyWrites [rC] _ _ rfl i (by simp only [List.mem_singleton]; exact b), hd, set_regs, Function.update_of_ne a]⟩

theorem ser_nat (o : Nat) (π : List Bool) (hb H R : Nat) (v : Nat)
    (hcode : BlockAt p o (serCode (S := S) .nat o π)) (hH : Fits w H) :
    ∃ g, DetB (spec := spec) w M p o (serCode (S := S) .nat o π).length
      (SerPre w hb H R (Ty.nat (S := S)) v π) g (SerPost w (Ty.nat (S := S)) v)
      (serTime w (Ty.nat (S := S)) v π) := by
  refine ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcode).mono'
    (fun c ⟨hR, h1, _, _, _, hn, _, hfit⟩ => ?_) (fun c _ ⟨hR, h1, _, _, _, _, hr, _⟩ _ => ?_)
    (by simp only [serCode, serTime, List.length_append, List.length_cons, List.length_nil, le_refl])⟩
  · rw [serCode, safeAll_append]; simp only [serLen] at hfit
    refine ⟨navCode_safe w H hH π c h1 (hR ▸ hn), ?_⟩
    ev_ram [navCode_data π c h1, h1]
    exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega)⟩
  · simp only [Interface.Repr] at hr; have hd := navCode_data π c h1
    refine ⟨[1, v], Or.inr ⟨hr.2, rfl⟩, rfl,
      by ev_ram [serCode, hd, h1, hR, hr.1, writeWords_cons, writeWords_nil],
      by ev_ram [serCode, hd, h1, serLen],
      fun i a b _ _ => by rw [serCode, execs_append, execs_onlyWrites [rC] _ _ rfl i (by simp only [List.mem_singleton]; exact b), hd, set_regs, Function.update_of_ne a]⟩

private theorem basePre_regs (π : List Bool) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    let x := navFrom c.data.mem (c.data.regs rR) π; let n := c.data.mem x; let W := c.data.regs rWR
    (execs (navCode π ++ basePre) c).data.mem = c.data.mem ∧
    (execs (navCode π ++ basePre) c).data.regs rX = x ∧
    (execs (navCode π ++ basePre) c).data.regs rI = n / W + n % W / (n % W) + 1 ∧
    ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → (execs (navCode π ++ basePre) c).data.regs i = c.data.regs i := by
  intro x n W; have hd := navCode_data π c h1
  refine ⟨by rw [execs_append, execs_noStore basePre _ rfl, hd, set_mem],
    by rw [execs_append, execs_avoidReg rX basePre _ rfl, hd, set_regs, Function.update_self],
    by ev_ram [basePre, hd, h1, x, n, W],
    fun i a b d => by
      rw [execs_append, execs_onlyWrites [rT, rI] basePre _ rfl i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto),
        hd, set_regs, Function.update_of_ne a]⟩

theorem ser_base (hwpos : 0 < w) (o : Nat) (π : List Bool) (hb H R : Nat) (b : S.Base)
    (v : S.den b) (hcode : BlockAt p o (serCode (S := S) (.base b) o π)) (hH : Fits w H) :
    ∃ g, DetB (spec := spec) w M p o (serCode (S := S) (.base b) o π).length
      (SerPre w hb H R (Ty.base b) v π) g (SerPost w (Ty.base b) v)
      (serTime w (Ty.base b) v π) := by
  set n := (sEnc b v).length; set K := 1 + wordsFor w n
  have hcA : BlockAt p o (navCode π ++ basePre) := hcode.left
  have hcB : BlockAt p (o + (navCode π ++ basePre).length) (copyLoop (o + (navCode π ++ basePre).length)) := by
    simpa only [List.length_append, Nat.add_assoc] using hcode.right
  obtain ⟨gB, hB⟩ := copyLoop_det (spec := spec) (w := w) (M := M) (K := K) hcB
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcA).mono'
    (Pre' := SerPre w hb H R (Ty.base b) v π) (Q' := fun _ _ => True)
    (fun c ⟨hR, h1, _, hw, _, hn, ⟨_, hnf, hm, _, _, _⟩, hfit⟩ => by
      rw [safeAll_append]; refine ⟨navCode_safe w H hH π c h1 (hR ▸ hn), ?_⟩
      have hd := navCode_data π c h1
      have hK : Fits w (wordsFor w (sEnc b v).length + 1) := fits_mono hfit (by simp only [serLen]; omega)
      rw [wordsFor_split hwpos] at hK; ev_ram [basePre, hd, hw, h1, hR, hm]
      exact ⟨fits_mono hnf (Nat.div_le_self _ _), fits_mono hnf (Nat.mod_le _ _),
        fits_mono hnf ((Nat.div_le_self _ _).trans (Nat.mod_le _ _)), fits_mono hK (by omega), hK⟩)
    (fun _ _ _ h => h) le_rfl
  refine ⟨_, DetB.len_eq ((det_seq hA hB fun c _ ⟨hR, h1, hz, hw, hHC, _, ⟨_, _, hm, _, hxH, _⟩, hfit⟩ _ => by
    obtain ⟨_, r2, r3, r4⟩ := basePre_regs π c h1
    rw [hR] at r2 r3; rw [hm, hw, ← wordsFor_split hwpos] at r3; simp only [serLen] at hfit
    exact ⟨by rw [r4 _ fne fne fne, h1], by rw [r4 _ fne fne fne, hz],
      by rw [r2, r4 _ fne fne fne]; dsimp only [K, n]; omega,
      by rw [r4 _ fne fne fne]; exact hfit, by rw [r3]; dsimp only [K, n]; omega⟩).mono'
    (fun _ h => h) (fun c _ ⟨hR, h1, _, _, _, _, ⟨_, _, hm, _, _, hun⟩, _⟩ ⟨_, _, _, _, q3, q4, q5⟩ => by
      obtain ⟨r1, r2, _, r4⟩ := basePre_regs π c h1
      simp only [Nat.sub_zero] at q3 q4 q5
      rw [r1, r2, hR, r4 _ fne fne fne] at q5; rw [r4 _ fne fne fne] at q3
      set x := navFrom c.data.mem R π
      refine ⟨(List.range K).map (fun j => c.data.mem (x + j)), ?_, by simp only [List.length_map, List.length_range, serLen, K, n],
        q5, by rw [q3]; rfl, fun i a b d e => by rw [q4 i a b d e, r4 i a d e]⟩
      have hws : (List.range K).map (fun j => c.data.mem (x + j)) =
          n :: (List.range (wordsFor w n)).map (fun j => c.data.mem (x + 1 + j)) := by
        rw [show K = wordsFor w n + 1 by omega, List.range_succ_eq_map, List.map_cons,
          List.map_map, Nat.add_zero, hm]
        congr 1; exact List.map_congr_left fun j _ => by simp only [Function.comp_apply, Nat.add_assoc, Nat.add_comm 1]
      rw [hws]; refine ⟨_, rfl, by simp only [List.length_map, List.length_range, n, sEnc], ?_⟩
      show List.take (sEnc b v).length _ = sEnc b v
      conv_rhs => rw [← hun]
      simp only [unpackWords, List.flatMap_map, n])
    (le_of_eq (by simp only [serTime, K, n, sEnc, basePre, List.length_append, List.length_cons, List.length_nil]; ring)))
    (by simp only [serCode, List.length_append, Nav.copyLoop_length, Nat.add_assoc])⟩

theorem iteC_length (cnd : RAMCond numRegs) (o : Nat) (E T : Nat → List (RAMInstr numRegs)) :
    (iteC cnd o E T).length = (E (o + 1)).length + 2 + (T (o + (E (o + 1)).length + 2)).length := by
  simp only [iteC, List.length_cons, List.length_append]; omega

theorem iteC_parts {o : Nat} {cnd : RAMCond numRegs} {E T : Nat → List (RAMInstr numRegs)}
    (h : BlockAt p o (iteC cnd o E T)) :
    p[o]? = some (.branch cnd (o + (E (o + 1)).length + 2)) ∧
    p[o + 1 + (E (o + 1)).length]? =
      some (.jump (o + ((E (o + 1)).length + 2 + (T (o + (E (o + 1)).length + 2)).length))) ∧
    BlockAt p (o + 1) (E (o + 1)) ∧
    BlockAt p (o + (E (o + 1)).length + 2) (T (o + (E (o + 1)).length + 2)) := by
  have h' : BlockAt p o ([RAMInstr.branch cnd (o + (E (o + 1)).length + 2)] ++ (E (o + 1) ++
      ([RAMInstr.jump (o + ((E (o + 1)).length + 2 + (T (o + (E (o + 1)).length + 2)).length))] ++
        T (o + (E (o + 1)).length + 2)))) := h
  refine ⟨h'.left.singleton, h'.right.right.left.singleton, h'.right.left, ?_⟩
  have hr := h'.right.right.right; simp only [List.length_singleton] at hr
  rwa [show o + 1 + (E (o + 1)).length + 1 = o + (E (o + 1)).length + 2 by omega] at hr

theorem serPre_goto {hb H R : Nat} {t : Ty S} {v : t.denote} {π : List Bool} {c : RAMCfg numRegs}
    (x : Nat) (h : SerPre w hb H R t v π c) : SerPre w hb H R t v π (goto c x) := h

theorem nav_pre {hb H R : Nat} {t : Ty S} {v : t.denote} {π : List Bool} (c : RAMCfg numRegs)
    (h : SerPre w hb H R t v π c) :
    SerPre w hb H R t v π (execs (navCode π) c) ∧
      (execs (navCode π) c).data.regs rX = navFrom (execs (navCode π) c).data.mem R π := by
  have hd := navCode_data π c h.2.1; obtain ⟨hR, h1, hz, hw, hC, hn, hr, hf⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> ev_ram [hd, hR, h1, hz, hw, hC, hn, hr, hf]

private theorem det_after_nav {hb H R : Nat} {t : Ty S} {v : t.denote} {π : List Bool} {o L T : Nat}
    (hnav : BlockAt p o (navCode π)) (hH : Fits w H) {g : RAMCfg numRegs → RAMCfg numRegs}
    (hrest : DetB (spec := spec) w M p (o + (navCode π).length) L
      (fun c => SerPre w hb H R t v π c ∧ c.data.regs rX = navFrom c.data.mem R π) g (SerPost w t v) T) :
    DetB (spec := spec) w M p o ((navCode π).length + L) (SerPre w hb H R t v π)
      (fun c => g (execs (navCode π) c)) (fun c c' => SerPost w t v c c') ((navCode π).length + T) := by
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hnav).mono'
    (Pre' := SerPre w hb H R t v π) (Q' := fun _ _ => True)
    (fun c h => navCode_safe w H hH π c h.2.1 (h.1 ▸ h.2.2.2.2.2.1)) (fun _ _ _ h => h) le_rfl
  refine (det_seq hA hrest fun c _ h _ => nav_pre c h).mono' (fun _ h => h) (fun c _ h ⟨_, ws, a, b, m, r, q⟩ => ?_) le_rfl
  have hd := navCode_data π c h.2.1
  simp only [hd, set_regs, set_mem, Function.update_apply, Fin.mk.injEq, Nat.reduceEqDiff, ite_false] at m r q
  exact ⟨ws, a, b, m, r, fun i i1 i2 i3 i4 => by rw [q i i1 i2 i3 i4, ite_eq_right_iff.2 fun e => absurd e i1]⟩

/-- Effect of the push pair `store rC k; rC += rONE`. -/
theorem push_data (k : Fin numRegs) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs [RAMInstr.store rC k, .bin .add rC rC rONE] c).data.mem =
      Function.update c.data.mem (c.data.regs rC) (c.data.regs k) ∧
    (execs [RAMInstr.store rC k, .bin .add rC rC rONE] c).data.regs rC = c.data.regs rC + 1 ∧
    ∀ i, i ≠ rC → (execs [RAMInstr.store rC k, .bin .add rC rC rONE] c).data.regs i = c.data.regs i :=
  ⟨rfl, by ev_ram [h1], fun i hi => by simp only [execs_cons, execs_nil, exec, set_regs, Function.update_of_ne hi]⟩

theorem push_safe (k : Fin numRegs) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hf : Fits w (c.data.regs rC + 1)) :
    SafeAll w [RAMInstr.store rC k, .bin .add rC rC rONE] c :=
  ⟨trivial, by simp only [Safe, exec, RAMBinOp.eval, h1]; exact hf, trivial⟩

/-- A single tag word `k` (no child). -/
theorem det_tag {hb H R : Nat} (o : Nat) (k : Fin numRegs) (kv : Nat) (t' : Ty S) (v' : t'.denote)
    (π : List Bool) (hcode : BlockAt p o [RAMInstr.store rC k, .bin .add rC rC rONE])
    (hk : ∀ c, SerPre w hb H R t' v' π c → c.data.regs k = kv)
    (hl : serLen w t' v' = 1) (henc : t'.LooseWordEnc w v' [kv]) :
    DetB (spec := spec) w M p o 2 (SerPre w hb H R t' v' π)
      (execs [RAMInstr.store rC k, .bin .add rC rC rONE]) (SerPost w t' v') 2 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcode).mono'
    (fun c h => push_safe k c h.2.1 (hl ▸ h.2.2.2.2.2.2.2)) (fun c _ h _ => ?_) le_rfl
  obtain ⟨pm, pc, pr⟩ := push_data k c h.2.1
  exact ⟨[kv], henc, by rw [hl]; rfl, by rw [pm, hk c h, writeWords_single], by rw [pc, hl],
    fun i _ hi _ _ => pr i hi⟩

theorem load_data (c : RAMCfg numRegs) :
    (execs [RAMInstr.load rT rX] c).data.mem = c.data.mem ∧
    (execs [RAMInstr.load rT rX] c).data.regs rT = c.data.mem (c.data.regs rX) ∧
    ∀ i, i ≠ rT → (execs [RAMInstr.load rT rX] c).data.regs i = c.data.regs i :=
  ⟨rfl, by ev_ram [], fun i hi => by simp only [execs_cons, execs_nil, exec, set_regs, Function.update_of_ne hi]⟩

theorem serPre_frameT {hb H R : Nat} {t : Ty S} {v : t.denote} {π : List Bool} {c c1 : RAMCfg numRegs}
    (hm : c1.data.mem = c.data.mem) (hr : ∀ i, i ≠ rT → c1.data.regs i = c.data.regs i)
    (h : SerPre w hb H R t v π c) : SerPre w hb H R t v π c1 := by
  simp only [SerPre] at h ⊢
  rw [hm, hr rR fne, hr rONE fne, hr rZ fne, hr rWR fne, hr rC fne]; exact h

theorem serPre_fst {hb H R : Nat} {t u : Ty S} {v : (Ty.prod t u).denote} {π : List Bool}
    {c : RAMCfg numRegs} (h : SerPre w hb H R (.prod t u) v π c) :
    SerPre w hb H R t v.1 (π ++ [false]) c := by
  obtain ⟨hR, h1, hz, hw, hC, hn, ⟨-, -, h3, h4, -⟩, hf⟩ := h
  exact ⟨hR, h1, hz, hw, hC, navIn_append _ _ _ _ _ hn (by simp only [Bool.false_eq_true, ite_false]; omega),
    by rw [navFrom_append]; simpa only [Bool.false_eq_true, ite_false, Nat.add_zero] using h4,
    fits_mono hf (by simp only [serLen]; omega)⟩

private theorem ser_arm {hb H R : Nat} (o : Nat) (k : Fin numRegs) (kv : Nat)
    (t' : Ty S) (v' : t'.denote) (π : List Bool) (t : Ty S) (v : t.denote) (b : Bool)
    (hcode : BlockAt p o ([.store rC k, .bin .add rC rC rONE] ++ serCode t (o + 2) (π ++ [b])))
    (IH : BlockAt p (o + 2) (serCode t (o + 2) (π ++ [b])) →
      ∃ g, DetB (spec := spec) w M p (o + 2) (serCode t (o + 2) (π ++ [b])).length
        (SerPre w hb H R t v (π ++ [b])) g (SerPost w t v) (serTime w t v (π ++ [b])))
    (hk : ∀ c, SerPre w hb H R t' v' π c → c.data.regs k = kv)
    (hx : ∀ c, SerPre w hb H R t' v' π c →
      navFrom c.data.mem R π + (if b then 1 else 0) < H ∧
      Repr w sEnc hb H c.data.mem t v (c.data.mem (navFrom c.data.mem R π + if b then 1 else 0)))
    (hl : serLen w t' v' = 1 + serLen w t v)
    (henc : ∀ ws, t.LooseWordEnc w v ws → t'.LooseWordEnc w v' (kv :: ws)) :
    ∃ g, DetB (spec := spec) w M p o (2 + (serCode t (o + 2) (π ++ [b])).length)
      (SerPre w hb H R t' v' π) g (SerPost w t' v') (2 + serTime w t v (π ++ [b])) := by
  obtain ⟨g, hg⟩ := IH hcode.right
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcode.left).mono'
    (Pre' := SerPre w hb H R t' v' π) (Q' := fun _ _ => True)
    (fun c h => push_safe k c h.2.1 (fits_mono (hl ▸ h.2.2.2.2.2.2.2) (by omega))) (fun _ _ _ h => h) le_rfl
  refine ⟨_, (det_seq hA hg fun c _ h _ => by
    obtain ⟨hR, h1, hz, hw, hC, hn, hr, hf⟩ := h
    obtain ⟨hxH, hrx⟩ := hx c ⟨hR, h1, hz, hw, hC, hn, hr, hf⟩
    obtain ⟨pm, pc, pr⟩ := push_data k c h1
    have hag : ∀ a, a < H → (execs [.store rC k, .bin .add rC rC rONE] c).data.mem a = c.data.mem a :=
      fun a ha => by rw [pm, Function.update_of_ne (by omega)]
    obtain ⟨e1, e2⟩ := nav_stable hag R π hn
    exact ⟨by rw [pr _ fne, hR], by rw [pr _ fne, h1], by rw [pr _ fne, hz], by rw [pr _ fne, hw],
      by rw [pc]; omega, navIn_append _ _ _ _ _ e2 (by rw [e1]; exact hxH),
      by rw [navFrom_append, e1, hag _ hxH, pm]; exact Repr_update w sEnc (Or.inr (by omega)) _ _ _ hrx,
      by rw [pc, Nat.add_assoc]; rw [hl] at hf; exact hf⟩).mono' (fun _ h => h)
    (fun c _ h ⟨_, ws, he, hl', hm, hc, hr⟩ => by
      obtain ⟨pm, pc, pr⟩ := push_data k c h.2.1
      exact ⟨kv :: ws, henc ws he, by simp only [List.length_cons, hl', hl]; omega,
        by rw [hm, pm, hk c h, pc, writeWords_cons], by rw [hc, pc, hl]; omega,
        fun i a b' d e => by rw [hr i a b' d e, pr i b']⟩) le_rfl⟩

/-- **The operand serializer.** -/
theorem ser_det {hb H R : Nat} (hw : 0 < w) (hH : Fits w H) :
    ∀ (t : Ty S), tyFlat t → ∀ (o : Nat) (π : List Bool) (v : t.denote),
      BlockAt p o (serCode t o π) →
      ∃ g, DetB (spec := spec) w M p o (serCode t o π).length (SerPre w hb H R t v π) g
        (SerPost w t v) (serTime w t v π)
  | .unit, _, o, π, v, _ => ser_unit o π hb H R v
  | .bool, _, o, π, v, hc => ser_bool o π hb H R v hc hH
  | .nat, _, o, π, v, hc => ser_nat o π hb H R v hc hH
  | .base b, _, o, π, v, hc => ser_base hw o π hb H R b v hc hH
  | .opt t, ht, o, π, v, hc => by
      have hc' : BlockAt p o (navCode π ++ iteC (.eq rX rZ) (o + (navCode π).length)
          (fun o' => [.store rC rONE, .bin .add rC rC rONE] ++ serCode t (o' + 2) (π ++ [false]))
          (fun _ => [.store rC rZ, .bin .add rC rC rONE])) := hc
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hc'.right
      have hlen : (serCode (.opt t) o π).length = (navCode π).length +
          ((2 + (serCode t (o + (navCode π).length + 1 + 2) (π ++ [false])).length) + 2 + 2) := by
        simp only [serCode, iteC, List.length_append, List.length_cons, List.length_nil]
      cases v with
      | none =>
        have hI := det_ite_true (.eq rX rZ) (Pre := fun c => SerPre w hb H R (.opt t) none π c ∧
            c.data.regs rX = navFrom c.data.mem R π) hbr hj
          (det_tag (spec := spec) (w := w) (M := M) (hb := hb) (H := H) (R := R) _ rZ 0 (.opt t) none π hT (fun _ h => h.2.2.1) rfl rfl)
          (fun _ _ h => by simp only [condHolds, decide_eq_true_eq]; rw [h.2, h.1.2.2.1]; exact h.1.2.2.2.2.2.2.1)
          (fun _ _ h => serPre_goto _ h.1)
        exact ⟨_, DetB.len_eq ((det_after_nav (spec := spec) (M := M) hc'.left hH
          (hI.mono' (fun _ h => h) (fun _ _ _ hq => hq) le_rfl)).mono'
          (fun _ h => h) (fun _ _ _ h => h) le_rfl)
          (by rw [hlen]; simp only [List.length_append, List.length_cons, List.length_nil])⟩
      | some a =>
        obtain ⟨_, hA⟩ := ser_arm (spec := spec) (M := M) (p := p) (hb := hb) (H := H) (R := R)
          (o + (navCode π).length + 1) rONE 1 (.opt t) (some a) π t a false hE
          (ser_det hw hH t ht _ _ a) (fun _ h => h.2.1)
          (fun _ h => by obtain ⟨-, -, -, -, -, -, ⟨-, -, h3, h4⟩, -⟩ := h; exact ⟨by simp only [Bool.false_eq_true, ite_false]; omega, h4⟩)
          rfl fun ws h => ⟨ws, rfl, h⟩
        have hI := det_ite_false (.eq rX rZ) (Pre := fun c => SerPre w hb H R (.opt t) (some a) π c ∧
            c.data.regs rX = navFrom c.data.mem R π) hbr hj
          (DetB.len_eq hA (by simp only [List.length_append, List.length_cons, List.length_nil]))
          (fun _ _ h => by simp only [condHolds, decide_eq_false_iff_not]; rw [h.2, h.1.2.2.1]; have := h.1.2.2.2.2.2.2.1.1; omega)
          (fun _ _ h => serPre_goto _ h.1)
        exact ⟨_, DetB.len_eq ((det_after_nav (spec := spec) (M := M) hc'.left hH
          (hI.mono' (fun _ h => h) (fun _ _ _ hq => hq) le_rfl)).mono'
          (fun _ h => h) (fun _ _ _ h => h) (by simp only [serTime]; omega))
          (by rw [hlen]; simp only [List.length_append, List.length_cons, List.length_nil, serCode_length])⟩
  | .sum t u, ht, o, π, v, hc => by
      have hc' : BlockAt p o (navCode π ++ ([.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode π).length + 1)
          (fun o' => [.store rC rONE, .bin .add rC rC rONE] ++ serCode u (o' + 2) (π ++ [true]))
          (fun o' => [.store rC rZ, .bin .add rC rC rONE] ++ serCode t (o' + 2) (π ++ [true])))) := hc
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hc'.right.right
      have hlen : (serCode (.sum t u) o π).length = (navCode π).length + (1 +
          ((2 + (serCode u (o + (navCode π).length + 1 + 1 + 2) (π ++ [true])).length) + 2 +
            (2 + (serCode t (o + (navCode π).length + 1 +
              (2 + (serCode u (o + (navCode π).length + 1 + 1 + 2) (π ++ [true])).length) + 2 + 2)
              (π ++ [true])).length))) := by
        simp only [serCode, iteC, List.length_append, List.length_cons, List.length_nil, serCode_length]; omega
      let PreS : RAMCfg numRegs → Prop := fun c => SerPre w hb H R (.sum t u) v π c ∧
        c.data.regs rX = navFrom c.data.mem R π ∧ c.data.regs rT = c.data.mem (navFrom c.data.mem R π)
      have wrapLoad : ∀ {L T : Nat} {g : RAMCfg numRegs → RAMCfg numRegs},
          DetB (spec := spec) w M p (o + (navCode π).length + 1) L PreS g (SerPost w (.sum t u) v) T →
          DetB (spec := spec) w M p o ((navCode π).length + (1 + L)) (SerPre w hb H R (.sum t u) v π)
            _ (SerPost w (.sum t u) v) ((navCode π).length + (1 + T)) := fun hI =>
        det_after_nav (spec := spec) (M := M) hc'.left hH (DetB.len_eq ((det_seq
          ((det_straight (spec := spec) (w := w) (M := M) (p := p) _ _ hc'.right.left).mono'
            (Pre' := fun c => SerPre w hb H R (.sum t u) v π c ∧ c.data.regs rX = navFrom c.data.mem R π)
            (Q' := fun _ _ => True) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ h => h) le_rfl)
          hI fun c _ h _ => let ⟨lm, lt, lr⟩ := load_data c
            ⟨serPre_frameT lm lr h.1, by rw [lr rX fne, lm]; exact h.2, by rw [lt, lm, h.2]⟩).mono'
          (fun _ h => h) (fun c _ _ ⟨_, ws, a, b, m, rc, q⟩ => let ⟨lm, _, lr⟩ := load_data c
            ⟨ws, a, b, by rw [m, lm, lr rC fne], by rw [rc, lr rC fne],
              fun i i1 i2 i3 i4 => by rw [q i i1 i2 i3 i4, lr i i3]⟩)
          le_rfl) (by rw [List.length_singleton]))
      cases v with
      | inl a =>
        obtain ⟨_, hA⟩ := ser_arm (spec := spec) (M := M) (p := p) (hb := hb) (H := H) (R := R)
          _ rZ 0 (.sum t u) (.inl a) π t a true hT (ser_det hw hH t ht.1 _ _ a) (fun _ h => h.2.2.1)
          (fun _ h => by obtain ⟨-, -, -, -, -, -, ⟨-, -, h3, -, h5⟩, -⟩ := h; exact ⟨by simp only [ite_true]; omega, h5⟩)
          rfl fun ws h => ⟨ws, rfl, h⟩
        have hI2 := det_ite_true (.eq rT rZ) (Pre := PreS) hbr hj
          (DetB.len_eq hA (by simp only [List.length_append, List.length_cons, List.length_nil]))
          (fun _ _ h => by simp only [condHolds, decide_eq_true_eq]; rw [h.2.2, h.1.2.2.1]; exact h.1.2.2.2.2.2.2.1.2.2.2.1)
          (fun _ _ h => serPre_goto _ h.1)
        exact ⟨_, DetB.len_eq ((wrapLoad (hI2.mono' (fun _ h => h) (fun _ _ _ hq => hq) le_rfl)).mono'
          (fun _ h => h) (fun _ _ _ h => h) (by simp only [serTime]; omega))
          (by rw [hlen]; simp only [List.length_append, List.length_cons, List.length_nil, serCode_length])⟩
      | inr b =>
        obtain ⟨_, hA⟩ := ser_arm (spec := spec) (M := M) (p := p) (hb := hb) (H := H) (R := R)
          _ rONE 1 (.sum t u) (.inr b) π u b true hE (ser_det hw hH u ht.2 _ _ b) (fun _ h => h.2.1)
          (fun _ h => by obtain ⟨-, -, -, -, -, -, ⟨-, -, h3, -, h5⟩, -⟩ := h; exact ⟨by simp only [ite_true]; omega, h5⟩)
          rfl fun ws h => ⟨ws, rfl, h⟩
        have hI2 := det_ite_false (.eq rT rZ) (Pre := PreS) hbr hj
          (DetB.len_eq hA (by simp only [List.length_append, List.length_cons, List.length_nil]))
          (fun _ _ h => by simp only [condHolds, decide_eq_false_iff_not]; rw [h.2.2, h.1.2.2.1, h.1.2.2.2.2.2.2.1.2.2.2.1]; omega)
          (fun _ _ h => serPre_goto _ h.1)
        exact ⟨_, DetB.len_eq ((wrapLoad (hI2.mono' (fun _ h => h) (fun _ _ _ hq => hq) le_rfl)).mono'
          (fun _ h => h) (fun _ _ _ h => h) (by simp only [serTime]; omega))
          (by rw [hlen]; simp only [List.length_append, List.length_cons, List.length_nil, serCode_length])⟩
  | .prod t u, ht, o, π, v, hc => by
      have hc' : BlockAt p o (serCode t o (π ++ [false]) ++ serCode u (o + (serCode t o (π ++ [false])).length) (π ++ [true])) := hc
      obtain ⟨g1, h1⟩ := ser_det (hb := hb) (R := R) hw hH t ht.1 o (π ++ [false]) v.1 hc'.left
      obtain ⟨_, h2⟩ := ser_det (hb := hb) (R := R) hw hH u ht.2 _ (π ++ [true]) v.2 hc'.right
      have h1' := h1.mono' (Pre' := SerPre w hb H R (.prod t u) v π)
        (Q' := fun c c' => SerPre w hb H R (.prod t u) v π c ∧ SerPost w t v.1 c c')
        (fun _ h => serPre_fst h) (fun _ _ h hq => ⟨h, hq⟩) le_rfl
      refine ⟨_, DetB.len_eq ((det_seq h1' h2 fun c _ _ ⟨⟨hR, h1, hz, hw', hC, hn, ⟨_, _, h3, _, h5⟩, hf⟩, ws, _, hl, hm, hc1, hr⟩ => by
        have hag : ∀ a, a < H → (g1 c).data.mem a = c.data.mem a := fun a ha => by rw [hm]; exact writeWords_out _ _ _ _ (Or.inl (by omega))
        obtain ⟨e1, e2⟩ := nav_stable hag R π hn
        exact ⟨by rw [hr _ fne fne fne fne, hR], by rw [hr _ fne fne fne fne, h1],
          by rw [hr _ fne fne fne fne, hz], by rw [hr _ fne fne fne fne, hw'],
          by rw [hc1]; omega, navIn_append _ _ _ _ _ e2 (by rw [e1]; simp only [ite_true]; omega),
          by rw [navFrom_append, e1]; simp only [ite_true]; rw [hag _ (by omega)]; exact Repr_stable w sEnc (fun a _ ha => hag a ha) _ _ _ h5,
          by rw [hc1, Nat.add_assoc]; exact hf⟩).mono' (fun _ h => h)
        (fun _ _ _ ⟨⟨_, ws1, he1, hl1, hm1, hc1, hr1⟩, ws2, he2, hl2, hm2, hc2, hr2⟩ =>
          ⟨ws1 ++ ws2, ⟨ws1, ws2, rfl, he1, he2⟩, by simp only [List.length_append, serLen, hl1, hl2],
            by rw [hm2, hm1, hc1, writeWords_append, hl1], by rw [hc2, hc1]; simp only [serLen]; omega,
            fun i a b d e => by rw [hr2 i a b d e, hr1 i a b d e]⟩)
        le_rfl) (by simp only [serCode, List.length_append])⟩
  | .list _, ht, _, _, _, _ | .tbl _, ht, _, _, _, _ => ht.elim

end LeavesAndComposite

theorem navCode_length_le (π : List Bool) : (navCode π).length ≤ 2 * π.length + 1 :=
  Nav.navCode_length_le π

/-- `serTime` is linear in the words written, plus a `nodes × (depth + nodes)` overhead. -/
theorem serTime_le [SigCodec S] (w : Nat) : ∀ (t : Ty S) (v : t.denote) (π : List Bool),
    serTime w t v π ≤ tyNodes t * (2 * π.length + 2 * tyNodes t + 8) + 7 * serLen w t v
  | .unit, _, _ | .list _, _, _ | .tbl _, _, _ => Nat.zero_le _
  | .bool, _, π | .nat, _, π | .base _, _, π => by
      have := navCode_length_le π; simp only [serTime, tyNodes, serLen]; omega
  | .opt t, none, π => by have := navCode_length_le π; simp only [serTime, tyNodes, serLen]; nlinarith
  | .opt t, some a, π => by
      have := navCode_length_le π; have ih := serTime_le w t a (π ++ [false])
      simp only [serTime, tyNodes, serLen, List.length_append, List.length_singleton] at ih ⊢; nlinarith
  | .sum t u, .inl a, π => by
      have := navCode_length_le π; have ih := serTime_le w t a (π ++ [true])
      simp only [serTime, tyNodes, serLen, List.length_append, List.length_singleton] at ih ⊢; nlinarith
  | .sum t u, .inr b, π => by
      have := navCode_length_le π; have ih := serTime_le w u b (π ++ [true])
      simp only [serTime, tyNodes, serLen, List.length_append, List.length_singleton] at ih ⊢; nlinarith
  | .prod t u, v, π => by
      have ih1 := serTime_le w t v.1 (π ++ [false]); have ih2 := serTime_le w u v.2 (π ++ [true])
      simp only [serTime, tyNodes, serLen, List.length_append, List.length_singleton] at ih1 ih2 ⊢; nlinarith

end Computational.Proofs.WordRAM.Compile.MacroWord.Ser
