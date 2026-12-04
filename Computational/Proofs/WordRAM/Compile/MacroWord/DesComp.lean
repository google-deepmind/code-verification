/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.Des  -- proof-setup: allow-public-import

/-!
# Result deserializer: composite cases and main theorem (op-call templates, H7)

**Not trusted.**

The `opt`/`sum`/`prod` cases of `desCode` and the main theorem `des_det`: for a flat type `t`,
`desCode t o ρ b` turns `DesPre` into `DesPost` deterministically within `desTime t v ρ b`.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond Fits
  wordsFor)
open ReductionDsl (Sig Ty SigCodec)

open Computational.Proofs.WordRAM.Compile.MacroWord.Des (DesPost DesPre NavInc Repr_lower desAlloc desCode desPre_safe_dst desTime des_base des_bool des_nat des_unit dst dstCode dstCode_data dstCode_length dst_append navInc_append navInc_mono navInc_stable)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navCode_length_le navFrom rC rD rI rN rONE rR rSB rT rWR rX rZ set_mem set_regs)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.DesComp

open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds goto_data)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr ValFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append
  execs_append execs_cons execs_nil Repr_stable Repr_mono AgreeOn)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq
  det_ite_true det_ite_false)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc iteC iteC_parts)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open OracleComp OracleSpec

variable {S : Sig}

/-! ## 1. Generic glue -/

section Generic

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- A straight prefix `P`, then a block that only knows that its entry came out of `P`. -/
theorem det_prefix {P : List (RAMInstr numRegs)} {o o2 L T : Nat} {Pre : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    (hP : BlockAt p o P) (ho : o + P.length = o2) (hsafe : ∀ c, Pre c → SafeAll w P c)
    (hB : DetB (spec := spec) w M p o2 L (fun c1 => ∃ c0, Pre c0 ∧ c1.data = (execs P c0).data) g
      (fun c1 c' => ∀ c0, Pre c0 → c1.data = (execs P c0).data → Q c0 c') T) :
    DetB (spec := spec) w M p o (P.length + L) Pre (fun c => g (execs P c)) Q (P.length + T) := by
  subst ho
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) P o hP).mono'
    (Pre' := Pre) (Q' := fun _ _ => True) hsafe (fun _ _ _ h => h) le_rfl
  exact (det_seq hA hB (fun c _ h _ => ⟨c, h, rfl⟩)).mono' (fun _ h => h)
    (fun c _ h hq => hq.2 c h rfl) le_rfl

end Generic

section Frame

variable [SigCodec S] {w : Nat}

theorem desPost_data {R : Nat} {t : Ty S} {v : t.denote} {ρ : List Bool} {b : Bool}
    {ws : List Nat} {c d c' d' : RAMCfg numRegs} (h : c.data = d.data) (h' : c'.data = d'.data)
    (hp : DesPost w R t v ρ b ws d d') : DesPost w R t v ρ b ws c c' := by
  simp only [DesPost, h, h'] at hp ⊢; exact hp

/-- Writing the node pointer `h` into the destination `D` of an increasing path keeps the path
and makes `h + b'` the destination of the child slot `b'`. -/
theorem dst_child {mem mem' : Nat → Nat} {hp R : Nat} {ρ : List Bool} {b b' : Bool}
    (hnav : NavInc mem hp R ρ) (hD : dst mem R ρ b < hp)
    (hag : ∀ a, a ≠ dst mem R ρ b → a < hp → mem' a = mem a)
    (h : Nat) (hmD : mem' (dst mem R ρ b) = h) :
    navFrom mem' R ρ = navFrom mem R ρ ∧ NavInc mem' hp R ρ ∧
      dst mem' R ρ b = dst mem R ρ b ∧ dst mem' R (ρ ++ [b]) b' = h + if b' then 1 else 0 := by
  have hge : navFrom mem R ρ ≤ dst mem R ρ b := by simp only [dst]; omega
  obtain ⟨e1, e2⟩ := navInc_stable (mem' := mem') R ρ hnav
    (fun a ha => hag a (by omega) (by omega))
  have e3 : dst mem' R ρ b = dst mem R ρ b := by simp only [dst, e1]
  refine ⟨e1, e2, e3, ?_⟩
  rw [dst_append, e3, hmD]

/-- **Child entry**: after linking the node `h` at `D`, the child `t'` at slot `b'` reading the
sub-buffer `ws'` (at offset `k` of `ws`) meets `DesPre`. -/
theorem child_pre {R : Nat} {t : Ty S} {v : t.denote} {ρ : List Bool} {b : Bool} {ws : List Nat}
    {c0 c1 : RAMCfg numRegs} (h0 : DesPre w R t v ρ b ws c0)
    (t' : Ty S) (v' : t'.denote) (b' : Bool) (k : Nat) (ws' : List Nat)
    (hk : k + ws'.length ≤ ws.length)
    (hsub : ∀ i (hi : i < ws'.length), ws'[i] = ws[k + i]'(by omega))
    (hm : ∀ a, a ≠ dst c0.data.mem R ρ b → a < c0.data.regs regHp →
      c1.data.mem a = c0.data.mem a)
    (hmD : c1.data.mem (dst c0.data.mem R ρ b) = c0.data.regs regHp)
    (hR : c1.data.regs rR = R) (h1 : c1.data.regs rONE = 1) (hz : c1.data.regs rZ = 0)
    (hw : c1.data.regs rWR = w)
    (hh : c0.data.regs regHp + (if b' then 1 else 0) < c1.data.regs regHp)
    (hsb : c1.data.regs rSB = c0.data.regs rSB + k)
    (hfit : Fits w (c1.data.regs regHp + desAlloc w t' v' + 2)) :
    DesPre w R t' v' (ρ ++ [b]) b' ws' c1 := by
  obtain ⟨e1, e2, e3, e4⟩ := dst_child (b' := b') h0.nav h0.dlt hm _ hmD
  have hDh := h0.dlt
  have hsb0 := h0.sb
  have hdsb := h0.dsb
  have e3' : navFrom c1.data.mem R ρ + (if b then 1 else 0) = dst c0.data.mem R ρ b := e3
  refine ⟨hR, h1, hz, hw, ?_, ?_, ?_, ?_, ?_, hfit⟩
  · refine navInc_append _ _ R ρ b (navInc_mono (by omega) _ _ e2) ?_ ?_
    · rw [e3']; omega
    · rw [e3', hmD]; omega
  · rw [e4]; omega
  · rw [hsb]; omega
  · right; rw [e4, hsb]; omega
  · intro i hi
    rw [hsb, hsub i hi, Nat.add_assoc, ← h0.buf (k + i) (by omega)]
    exact hm _ (by rcases hdsb with h | h <;> omega) (by omega)

/-- **Child exit**: the child's `DesPost`, read relative to the parent's entry `c0`. -/
theorem post_one {R : Nat} {t : Ty S} {v : t.denote} {ρ : List Bool} {b : Bool} {ws : List Nat}
    {c0 c1 c' : RAMCfg numRegs} (h0 : DesPre w R t v ρ b ws c0)
    (t' : Ty S) (v' : t'.denote) (b' : Bool) (ws' : List Nat) (n : Nat)
    (hm : ∀ a, a ≠ dst c0.data.mem R ρ b →
      (a < c0.data.regs regHp ∨ c0.data.regs regHp + n ≤ a) → c1.data.mem a = c0.data.mem a)
    (hmD : c1.data.mem (dst c0.data.mem R ρ b) = c0.data.regs regHp)
    (hh1 : c1.data.regs regHp = c0.data.regs regHp + n) (hb' : (if b' then 1 else 0) < n)
    (hpost : DesPost w R t' v' (ρ ++ [b]) b' ws' c1 c') :
    c'.data.regs regHp = c0.data.regs regHp + n + desAlloc w t' v' ∧
    c'.data.regs rSB = c1.data.regs rSB + ws'.length ∧
    c'.data.mem (dst c0.data.mem R ρ b) = c0.data.regs regHp ∧
    Computational.Proofs.WordRAM.Compile.Interface.Repr w sEnc (c0.data.regs regHp + n) (c0.data.regs regHp + n + desAlloc w t' v') c'.data.mem
      t' v' (c'.data.mem (c0.data.regs regHp + if b' then 1 else 0)) ∧
    (∀ a, a ≠ c0.data.regs regHp + (if b' then 1 else 0) →
      (a < c0.data.regs regHp + n ∨ c0.data.regs regHp + n + desAlloc w t' v' ≤ a) →
      c'.data.mem a = c1.data.mem a) ∧
    (∀ a, a ≠ dst c0.data.mem R ρ b →
      (a < c0.data.regs regHp ∨ c0.data.regs regHp + n + desAlloc w t' v' ≤ a) →
      c'.data.mem a = c0.data.mem a) ∧
    (∀ i, i ≠ rX → i ≠ rC → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ regHp →
      c'.data.regs i = c1.data.regs i) := by
  obtain ⟨-, -, -, e4⟩ := dst_child (b' := b') h0.nav h0.dlt
    (fun a ha hlt => hm a ha (Or.inl hlt)) _ hmD
  have hDh := h0.dlt
  obtain ⟨q1, q2, q3, q4, q5⟩ := hpost
  simp only [e4, hh1] at q1 q3 q4
  refine ⟨q1, q2, ?_, q3, q4, ?_, q5⟩
  · rw [q4 _ (by omega) (Or.inl (by omega)), hmD]
  · intro a ha hout
    rw [q4 a (by omega) (by omega), hm a ha (by omega)]

end Frame

/-! ## 2. `opt` -/

section Opt

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} [SigCodec S]

/-- The `opt` prefix: destination, then the tag into `rT`. -/
@[expose] def optP (ρ : List Bool) (b : Bool) : List (RAMInstr numRegs) :=
  dstCode ρ b ++ [.load rT rSB, .bin .add rSB rSB rONE]

theorem optP_data (ρ : List Bool) (b : Bool) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs (optP ρ b) c).data.mem = c.data.mem ∧
    (execs (optP ρ b) c).data.regs rD = dst c.data.mem (c.data.regs rR) ρ b ∧
    (execs (optP ρ b) c).data.regs rT = c.data.mem (c.data.regs rSB) ∧
    (execs (optP ρ b) c).data.regs rSB = c.data.regs rSB + 1 ∧
    ∀ i, i ≠ rX → i ≠ rD → i ≠ rT → i ≠ rSB → (execs (optP ρ b) c).data.regs i = c.data.regs i := by
  obtain ⟨m1, d1, r1⟩ := dstCode_data ρ b c h1
  simp only [optP, execs_append, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
    MainSecurity.RAMBinOp.eval]
  refine ⟨m1, ?_, ?_, ?_, fun i a d t s => ?_⟩
  · simp (config := {decide := true}) [d1]
  · simp (config := {decide := true}) [m1, r1 rSB (by decide) (by decide)]
  · simp (config := {decide := true}) [r1 rSB (by decide) (by decide),
      r1 rONE (by decide) (by decide), h1]
  · simp [s, t, r1 i a d]

theorem optP_safe {R : Nat} {t : Ty S} {v : t.denote} {ρ : List Bool} {b : Bool}
    {ws : List Nat} {c : RAMCfg numRegs} (h : DesPre w R t v ρ b ws c) (hne : 0 < ws.length) :
    SafeAll w (optP ρ b) c := by
  rw [optP, safeAll_append]
  refine ⟨desPre_safe_dst h, ?_⟩
  obtain ⟨-, -, r1⟩ := dstCode_data ρ b c h.one
  have hsb := h.sb; have hf := h.fit
  simp only [SafeAll, Safe, exec, set_regs, Function.update_apply, MainSecurity.RAMBinOp.eval, true_and,
    and_true]
  simp (config := {decide := true}) [r1 rSB (by decide) (by decide),
    r1 rONE (by decide) (by decide), h.one]
  exact fits_mono hf (by omega)

/-- The link pair `mem[rD] := hp; hp += 1`. -/
theorem link_data (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs [.store rD regHp, .bin .add regHp regHp rONE] c).data.mem =
      Function.update c.data.mem (c.data.regs rD) (c.data.regs regHp) ∧
    (execs [.store rD regHp, .bin .add regHp regHp rONE] c).data.regs regHp =
      c.data.regs regHp + 1 ∧
    ∀ i, i ≠ regHp → (execs [.store rD regHp, .bin .add regHp regHp rONE] c).data.regs i =
      c.data.regs i := by
  simp only [execs_cons, execs_nil, exec, set_regs, set_mem, Function.update_apply,
    MainSecurity.RAMBinOp.eval]
  refine ⟨by simp, by simp (config := {decide := true}) [h1], fun i hi => by simp [hi]⟩

theorem des_opt (o : Nat) (ρ : List Bool) (b : Bool) (R : Nat) (t : Ty S) (ht : tyFlat t)
    (v : (ReductionDsl.Ty.opt t).denote) (ws : List Nat) (henc : (ReductionDsl.Ty.opt t).LooseWordEnc w v ws)
    (hcode : BlockAt p o (desCode (.opt t) o ρ b))
    (IH : ∀ (a : t.denote) (ws' : List Nat) (o' : Nat), v = some a → t.LooseWordEnc w a ws' →
      BlockAt p o' (desCode t o' (ρ ++ [b]) false) →
      ∃ g, DetB (spec := spec) w M p o' (desCode t o' (ρ ++ [b]) false).length
        (DesPre w R t a (ρ ++ [b]) false ws') g (DesPost w R t a (ρ ++ [b]) false ws')
        (desTime w t a (ρ ++ [b]) false)) :
    ∃ g, DetB (spec := spec) w M p o (desCode (.opt t) o ρ b).length
      (DesPre w R (.opt t) v ρ b ws) g (DesPost w R (.opt t) v ρ b ws)
      (desTime w (.opt t) v ρ b) := by
  have hc' : BlockAt p o (optP ρ b ++ iteC (.eq rT rZ) (o + (dstCode ρ b).length + 2)
      (fun o' => [.store rD regHp, .bin .add regHp regHp rONE] ++
        desCode t (o' + 2) (ρ ++ [b]) false)
      (fun _ => [.store rD rZ])) := by
    have := hcode; simp only [desCode] at this; rwa [optP, List.append_assoc]
  have ho : o + (optP ρ b).length = o + (dstCode ρ b).length + 2 := by simp [optP]; omega
  have hI := hc'.right; rw [ho] at hI
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hI
  cases v with
  | none =>
    have hws : ws = [0] := henc
    subst hws
    have dT := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ _ hT).mono'
      (Pre' := fun c1 => ∃ c0, DesPre w R (ReductionDsl.Ty.opt t) none ρ b [0] c0 ∧
        c1.data = (execs (optP ρ b) c0).data)
      (Q' := fun c1 c' => ∀ c0, DesPre w R (ReductionDsl.Ty.opt t) none ρ b [0] c0 →
        c1.data = (execs (optP ρ b) c0).data → DesPost w R (ReductionDsl.Ty.opt t) none ρ b [0] c0 c')
      (fun c _ => by simp [SafeAll, Safe]) (fun c1 _ _ _ c0 h0 e => ?_) le_rfl
    · have hI2 := det_ite_true (.eq rT rZ)
        (Pre := fun c1 => ∃ c0, DesPre w R (ReductionDsl.Ty.opt t) none ρ b [0] c0 ∧
          c1.data = (execs (optP ρ b) c0).data) hbr hj dT
        (fun c _ ⟨c0, h0, e⟩ => by
          obtain ⟨-, -, t1, -, r1⟩ := optP_data ρ b c0 h0.one
          have hb0 := h0.buf 0 (by simp)
          simp only [condHolds, decide_eq_true_eq]
          rw [e, t1, r1 rZ (by decide) (by decide) (by decide) (by decide), h0.zero]
          simpa using hb0)
        (fun c _ ⟨c0, h0, e⟩ => ⟨c0, h0, e⟩)
      have hN := det_prefix (spec := spec) (Q := DesPost w R (ReductionDsl.Ty.opt t) none ρ b [0]) hc'.left ho
        (fun c h => optP_safe h (by simp))
        (hI2.mono' (fun _ h => h) (fun c _ _ hq c0 h0 e => hq c0 h0 e) le_rfl)
      exact ⟨_, Ser.DetB.len_eq (hN.mono' (fun _ h => h) (fun _ _ _ h => h)
        (by simp [desTime, optP, dstCode_length]))
        (by simp [desCode, optP, iteC]; omega)⟩
    · obtain ⟨m1, d1, -, s1, r1⟩ := optP_data ρ b c0 h0.one
      rw [h0.hR] at d1
      have em : (execs [.store rD rZ] c1).data.mem =
          Function.update c0.data.mem (dst c0.data.mem R ρ b) 0 := by
        simp only [execs_cons, execs_nil, exec, e, m1, d1,
          r1 rZ (by decide) (by decide) (by decide) (by decide), h0.zero]
      have er : ∀ i, (execs [.store rD rZ] c1).data.regs i = c1.data.regs i := by
        intro i; simp [exec]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [er, e, r1 _ (by decide) (by decide) (by decide) (by decide)]; simp [desAlloc]
      · rw [er, e, s1]; simp
      · rw [em]; simp [Computational.Proofs.WordRAM.Compile.Interface.Repr]
      · intro a ha _; rw [em, Function.update_of_ne ha]
      · intro i i1 _ i3 _ i5 _ i7 _; rw [er, e, r1 i i1 i5 i3 i7]
  | some a =>
    obtain ⟨ws', hws, henc'⟩ := henc
    subst hws
    have hE' : BlockAt p (o + (dstCode ρ b).length + 2 + 1)
        ([.store rD regHp, .bin .add regHp regHp rONE] ++
          desCode t (o + (dstCode ρ b).length + 2 + 1 + 2) (ρ ++ [b]) false) := hE
    have hC : BlockAt p (o + (dstCode ρ b).length + 2 + 1 + 2)
        (desCode t (o + (dstCode ρ b).length + 2 + 1 + 2) (ρ ++ [b]) false) := hE'.right
    obtain ⟨gC, dC⟩ := IH a ws' _ rfl henc' hC
    -- facts about the configuration after the prefix and the link pair
    have mid : ∀ c0 c1 c2 : RAMCfg numRegs, DesPre w R (ReductionDsl.Ty.opt t) (some a) ρ b (1 :: ws') c0 →
        c1.data = (execs (optP ρ b) c0).data →
        c2.data = (execs [.store rD regHp, .bin .add regHp regHp rONE] c1).data →
        (∀ x, x ≠ dst c0.data.mem R ρ b → c2.data.mem x = c0.data.mem x) ∧
        c2.data.mem (dst c0.data.mem R ρ b) = c0.data.regs regHp ∧
        c2.data.regs regHp = c0.data.regs regHp + 1 ∧
        c2.data.regs rSB = c0.data.regs rSB + 1 ∧
        (∀ i, i ≠ rX → i ≠ rD → i ≠ rT → i ≠ rSB → i ≠ regHp →
          c2.data.regs i = c0.data.regs i) := by
      intro c0 c1 c2 h0 e1 e2
      obtain ⟨m1, d1, -, s1, r1⟩ := optP_data ρ b c0 h0.one
      rw [h0.hR] at d1
      have h11 : c1.data.regs rONE = 1 := by
        rw [e1, r1 rONE (by decide) (by decide) (by decide) (by decide), h0.one]
      obtain ⟨lm, lh, lr⟩ := link_data c1 h11
      refine ⟨fun x hx => ?_, ?_, ?_, ?_, fun i i1 i2 i3 i4 i5 => ?_⟩
      · rw [e2, lm, e1, d1, m1, Function.update_of_ne hx]
      · rw [e2, lm, e1, d1, Function.update_self,
          r1 regHp (by decide) (by decide) (by decide) (by decide)]
      · rw [e2, lh, e1, r1 regHp (by decide) (by decide) (by decide) (by decide)]
      · rw [e2, lr rSB (by decide), e1, s1]
      · rw [e2, lr i i5, e1, r1 i i1 i2 i3 i4]
    let PreA : RAMCfg numRegs → Prop := fun c1 =>
      ∃ c0, DesPre w R (ReductionDsl.Ty.opt t) (some a) ρ b (1 :: ws') c0 ∧ c1.data = (execs (optP ρ b) c0).data
    let QA : RAMCfg numRegs → RAMCfg numRegs → Prop := fun c1 c' =>
      ∀ c0, DesPre w R (ReductionDsl.Ty.opt t) (some a) ρ b (1 :: ws') c0 →
        c1.data = (execs (optP ρ b) c0).data → DesPost w R (ReductionDsl.Ty.opt t) (some a) ρ b (1 :: ws') c0 c'
    have dC' := dC.mono'
      (Pre' := fun c2 => ∃ c1, PreA c1 ∧
        c2.data = (execs [.store rD regHp, .bin .add regHp regHp rONE] c1).data)
      (Q' := fun c2 c' => ∀ c1, PreA c1 →
        c2.data = (execs [.store rD regHp, .bin .add regHp regHp rONE] c1).data → QA c1 c')
      (fun c2 ⟨c1, ⟨c0, h0, e1⟩, e2⟩ => by
        obtain ⟨hm, hmD, hh, hsb, hr⟩ := mid c0 c1 c2 h0 e1 e2
        have hf := h0.fit; simp only [desAlloc] at hf
        exact child_pre h0 t a false 1 ws' (by simp; omega)
          (fun i hi => by simp only [Nat.add_comm 1 i, List.getElem_cons_succ])
          (fun x hx _ => hm x hx) hmD
          (by rw [hr rR (by decide) (by decide) (by decide) (by decide) (by decide), h0.hR])
          (by rw [hr rONE (by decide) (by decide) (by decide) (by decide) (by decide), h0.one])
          (by rw [hr rZ (by decide) (by decide) (by decide) (by decide) (by decide), h0.zero])
          (by rw [hr rWR (by decide) (by decide) (by decide) (by decide) (by decide), h0.wr])
          (by rw [hh]; simp) hsb (by rw [hh]; exact fits_mono hf (by omega)))
      (fun c2 c' _ hq c1 _ e2 c0 h0 e1 => by
        obtain ⟨hm, hmD, hh, hsb, hr⟩ := mid c0 c1 c2 h0 e1 e2
        obtain ⟨q1, q2, q3, q4, -, q6, q7⟩ := post_one h0 t a false ws' 1
          (fun x hx _ => hm x hx) hmD hh (by simp) hq
        have hDh := h0.dlt
        have e : c0.data.regs regHp + desAlloc w (ReductionDsl.Ty.opt t) (some a) =
            c0.data.regs regHp + 1 + desAlloc w t a := by simp [desAlloc]; omega
        refine ⟨by rw [q1, e], by rw [q2, hsb]; simp; omega, ?_, ?_, ?_⟩
        · show Computational.Proofs.WordRAM.Compile.Interface.Repr w sEnc _ _ _ _ _ _
          rw [q3, e]
          simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr]
          refine ⟨by omega, le_rfl, by omega, ?_⟩
          have q4' := q4; simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at q4'
          exact Repr_lower (Nat.le_succ _) t ht _ _ q4'
        · intro x hx hout; rw [e] at hout; exact q6 x hx hout
        · intro i i1 i2 i3 i4 i5 i6 i7 i8; rw [q7 i i1 i2 i3 i4 i5 i6 i7 i8, hr i i1 i5 i3 i7 i8])
      le_rfl
    have dL := det_prefix (spec := spec) (Pre := PreA) (Q := QA) hE'.left rfl
      (fun c1 ⟨c0, h0, e1⟩ => by
        obtain ⟨-, -, -, -, r1⟩ := optP_data ρ b c0 h0.one
        have hf := h0.fit; simp only [desAlloc] at hf
        simp only [SafeAll, Safe, exec, MainSecurity.RAMBinOp.eval, true_and, and_true]
        rw [e1, r1 regHp (by decide) (by decide) (by decide) (by decide),
          r1 rONE (by decide) (by decide) (by decide) (by decide), h0.one]
        exact fits_mono hf (by omega))
      dC'
    have hI2 := det_ite_false (.eq rT rZ) (Pre := PreA) hbr hj
      (Ser.DetB.len_eq dL (by rw [List.length_append]))
      (fun c _ ⟨c0, h0, e⟩ => by
        obtain ⟨-, -, t1, -, r1⟩ := optP_data ρ b c0 h0.one
        have hb0 := h0.buf 0 (by simp)
        simp only [condHolds, decide_eq_false_iff_not]
        rw [e, t1, r1 rZ (by decide) (by decide) (by decide) (by decide), h0.zero]
        simp at hb0; omega)
      (fun c _ ⟨c0, h0, e⟩ => ⟨c0, h0, e⟩)
    have hN := det_prefix (spec := spec) (Q := DesPost w R (ReductionDsl.Ty.opt t) (some a) ρ b (1 :: ws'))
      hc'.left ho (fun c h => optP_safe h (by simp))
      (hI2.mono' (fun _ h => h)
        (fun c _ _ hq c0 h0 e => desPost_data rfl (goto_data _ _) (hq c0 h0 e)) le_rfl)
    exact ⟨_, Ser.DetB.len_eq (hN.mono' (fun _ h => h) (fun _ _ _ h => h)
      (by simp [desTime, optP, dstCode_length]; omega))
      (by simp [desCode, optP, iteC]; omega)⟩

end Opt

/-! ## 3. `sum` -/

section Sum

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} [SigCodec S]

/-- The `sum` prefix: destination, link the node, allocate it, copy the tag into it and `rT`. -/
@[expose] def sumP (ρ : List Bool) (b : Bool) : List (RAMInstr numRegs) :=
  dstCode ρ b ++ [.store rD regHp, .copy rN regHp, .bin .add regHp regHp rONE,
    .bin .add regHp regHp rONE, .load rT rSB, .store rN rT, .bin .add rSB rSB rONE]

theorem sumP_data (ρ : List Bool) (b : Bool) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    let D := dst c.data.mem (c.data.regs rR) ρ b
    let h := c.data.regs regHp
    let m1 := Function.update c.data.mem D h
    (execs (sumP ρ b) c).data.mem = Function.update m1 h (m1 (c.data.regs rSB)) ∧
    (execs (sumP ρ b) c).data.regs rT = m1 (c.data.regs rSB) ∧
    (execs (sumP ρ b) c).data.regs regHp = h + 2 ∧
    (execs (sumP ρ b) c).data.regs rSB = c.data.regs rSB + 1 ∧
    ∀ i, i ≠ rX → i ≠ rD → i ≠ rT → i ≠ rN → i ≠ rSB → i ≠ regHp →
      (execs (sumP ρ b) c).data.regs i = c.data.regs i := by
  intro D h m1
  obtain ⟨m0, d0, r0⟩ := dstCode_data ρ b c h1
  simp only [sumP, execs_append, execs_cons, execs_nil, exec, set_regs, set_mem,
    MainSecurity.RAMBinOp.eval]
  refine ⟨?_, ?_, ?_, ?_, fun i i1 i2 i3 i4 i5 i6 => ?_⟩
  · simp (config := {decide := true}) only [Function.update_apply, m0, d0, ite_true, ite_false,
      r0 regHp (by decide) (by decide), r0 rSB (by decide) (by decide), m1, D, h]
  · simp (config := {decide := true}) only [Function.update_apply, m0, d0, ite_true, ite_false,
      r0 regHp (by decide) (by decide), r0 rSB (by decide) (by decide), m1, D, h]
  · simp (config := {decide := true}) [Function.update_apply, r0 regHp (by decide) (by decide),
      r0 rONE (by decide) (by decide), h1, h]
  · simp (config := {decide := true}) [Function.update_apply, r0 rSB (by decide) (by decide),
      r0 rONE (by decide) (by decide), h1]
  · simp [Function.update_apply, i3, i4, i5, i6, r0 i i1 i2]

theorem sumP_safe {R : Nat} {t : Ty S} {v : t.denote} {ρ : List Bool} {b : Bool}
    {ws : List Nat} {c : RAMCfg numRegs} (h : DesPre w R t v ρ b ws c) (hne : 0 < ws.length)
    (h2 : 2 ≤ desAlloc w t v) : SafeAll w (sumP ρ b) c := by
  rw [sumP, safeAll_append]
  refine ⟨desPre_safe_dst h, ?_⟩
  obtain ⟨-, -, r0⟩ := dstCode_data ρ b c h.one
  have hsb := h.sb; have hf := h.fit
  simp only [SafeAll, Safe, exec, set_regs, set_mem, Function.update_apply, MainSecurity.RAMBinOp.eval,
    true_and, and_true]
  simp (config := {decide := true}) [r0 rSB (by decide) (by decide),
    r0 regHp (by decide) (by decide), r0 rONE (by decide) (by decide), h.one]
  exact ⟨fits_mono hf (by omega), fits_mono hf (by omega), fits_mono hf (by omega)⟩

/-- **A `sum` arm**: after `sumP`, the arm deserializes the child `t'` at slot `true`. -/
theorem sum_arm {o : Nat} {ρ : List Bool} {b : Bool} {R : Nat} {t : Ty S} {v : t.denote}
    (t' : Ty S) (ht' : tyFlat t') (a : t'.denote) (tag : Nat) (ws' : List Nat)
    (halloc : desAlloc w t v = 2 + desAlloc w t' a)
    (hrepr : ∀ (mem : Nat → Nat) (x hp : Nat), 0 < x → x + 2 ≤ hp → mem x = tag →
      Computational.Proofs.WordRAM.Compile.Interface.Repr w sEnc x hp mem t' a (mem (x + 1)) → Computational.Proofs.WordRAM.Compile.Interface.Repr w sEnc x hp mem t v x)
    {g : RAMCfg numRegs → RAMCfg numRegs}
    (dC : DetB (spec := spec) w M p o (desCode t' o (ρ ++ [b]) true).length
      (DesPre w R t' a (ρ ++ [b]) true ws') g (DesPost w R t' a (ρ ++ [b]) true ws')
      (desTime w t' a (ρ ++ [b]) true)) :
    DetB (spec := spec) w M p o (desCode t' o (ρ ++ [b]) true).length
      (fun c1 => ∃ c0, DesPre w R t v ρ b (tag :: ws') c0 ∧ c1.data = (execs (sumP ρ b) c0).data)
      g
      (fun c1 c' => ∀ c0, DesPre w R t v ρ b (tag :: ws') c0 →
        c1.data = (execs (sumP ρ b) c0).data → DesPost w R t v ρ b (tag :: ws') c0 c')
      (desTime w t' a (ρ ++ [b]) true) := by
  have mid : ∀ c0 c1 : RAMCfg numRegs, DesPre w R t v ρ b (tag :: ws') c0 →
      c1.data = (execs (sumP ρ b) c0).data →
      (∀ x, x ≠ dst c0.data.mem R ρ b → x ≠ c0.data.regs regHp →
        c1.data.mem x = c0.data.mem x) ∧
      c1.data.mem (dst c0.data.mem R ρ b) = c0.data.regs regHp ∧
      c1.data.mem (c0.data.regs regHp) = tag ∧
      c1.data.regs regHp = c0.data.regs regHp + 2 ∧
      c1.data.regs rSB = c0.data.regs rSB + 1 ∧
      (∀ i, i ≠ rX → i ≠ rD → i ≠ rT → i ≠ rN → i ≠ rSB → i ≠ regHp →
        c1.data.regs i = c0.data.regs i) := by
    intro c0 c1 h0 e
    obtain ⟨m, -, hh, hs, hr⟩ := sumP_data ρ b c0 h0.one
    rw [h0.hR] at m
    have hDh := h0.dlt
    have hsb := h0.sb
    have hdsb := h0.dsb
    have hb0 := h0.buf 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hb0
    have hsD : c0.data.regs rSB ≠ dst c0.data.mem R ρ b := by simp at hdsb hsb; omega
    refine ⟨fun x hx hx' => ?_, ?_, ?_, by rw [e, hh], by rw [e, hs], fun i i1 i2 i3 i4 i5 i6 => ?_⟩
    · rw [e, m, Function.update_of_ne hx', Function.update_of_ne hx]
    · rw [e, m, Function.update_of_ne (by omega), Function.update_self]
    · rw [e, m, Function.update_self, Function.update_of_ne hsD, hb0]
    · rw [e, hr i i1 i2 i3 i4 i5 i6]
  refine dC.mono' (fun c1 ⟨c0, h0, e⟩ => ?_) (fun c1 _ ⟨c0', h0', e'⟩ hq c0 h0 e => ?_) le_rfl
  · obtain ⟨hm, hmD, -, hh, hsb, hr⟩ := mid c0 c1 h0 e
    have hf := h0.fit; rw [halloc] at hf
    exact child_pre h0 t' a true 1 ws' (by simp; omega)
      (fun i hi => by simp only [Nat.add_comm 1 i, List.getElem_cons_succ])
      (fun x hx hlt => hm x hx (by omega)) hmD
      (by rw [hr rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0.hR])
      (by rw [hr rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h0.one])
      (by rw [hr rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h0.zero])
      (by rw [hr rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h0.wr])
      (by rw [hh]; simp) hsb (by rw [hh]; exact fits_mono hf (by omega))
  · obtain ⟨hm, hmD, htag, hh, hsb, hr⟩ := mid c0 c1 h0 e
    have hDh := h0.dlt
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := post_one h0 t' a true ws' 2
      (fun x hx hout => hm x hx (by omega)) hmD hh (by simp) hq
    simp only [ite_true] at q4 q5
    have e2 : c0.data.regs regHp + desAlloc w t v = c0.data.regs regHp + 2 + desAlloc w t' a := by
      rw [halloc]; omega
    refine ⟨by rw [q1, e2], by rw [q2, hsb]; simp; omega, ?_, ?_, ?_⟩
    · show Computational.Proofs.WordRAM.Compile.Interface.Repr w sEnc _ _ _ _ _ _
      rw [q3, e2]
      refine hrepr _ _ _ (by omega) (by omega) ?_ (Repr_lower (by omega) t' ht' _ _ q4)
      rw [q5 _ (by omega) (Or.inl (by omega)), htag]
    · intro x hx hout; rw [e2] at hout; exact q6 x hx hout
    · intro i i1 i2 i3 i4 i5 i6 i7 i8
      rw [q7 i i1 i2 i3 i4 i5 i6 i7 i8, hr i i1 i5 i3 i6 i7 i8]

theorem sumP_tag (ρ : List Bool) (b : Bool) {R : Nat} {t : Ty S} {v : t.denote} {tag : Nat}
    {ws' : List Nat} (c0 : RAMCfg numRegs) (h0 : DesPre w R t v ρ b (tag :: ws') c0) :
    (execs (sumP ρ b) c0).data.regs rT = tag ∧
    (execs (sumP ρ b) c0).data.regs rZ = 0 := by
  obtain ⟨-, ht, -, -, hr⟩ := sumP_data ρ b c0 h0.one
  have hsb := h0.sb; have hdsb := h0.dsb
  have hb0 := h0.buf 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at hb0
  have hsD : c0.data.regs rSB ≠ dst c0.data.mem (c0.data.regs rR) ρ b := by
    rw [h0.hR]; simp at hdsb hsb; omega
  refine ⟨by rw [ht, Function.update_of_ne hsD, hb0], ?_⟩
  rw [hr rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0.zero]

theorem des_sum (o : Nat) (ρ : List Bool) (b : Bool) (R : Nat) (t u : Ty S) (ht : tyFlat t)
    (hu : tyFlat u) (v : (ReductionDsl.Ty.sum t u).denote) (ws : List Nat)
    (henc : (ReductionDsl.Ty.sum t u).LooseWordEnc w v ws)
    (hcode : BlockAt p o (desCode (.sum t u) o ρ b))
    (IHt : ∀ (a : t.denote) (ws' : List Nat) (o' : Nat), v = .inl a → t.LooseWordEnc w a ws' →
      BlockAt p o' (desCode t o' (ρ ++ [b]) true) →
      ∃ g, DetB (spec := spec) w M p o' (desCode t o' (ρ ++ [b]) true).length
        (DesPre w R t a (ρ ++ [b]) true ws') g (DesPost w R t a (ρ ++ [b]) true ws')
        (desTime w t a (ρ ++ [b]) true))
    (IHu : ∀ (a : u.denote) (ws' : List Nat) (o' : Nat), v = .inr a → u.LooseWordEnc w a ws' →
      BlockAt p o' (desCode u o' (ρ ++ [b]) true) →
      ∃ g, DetB (spec := spec) w M p o' (desCode u o' (ρ ++ [b]) true).length
        (DesPre w R u a (ρ ++ [b]) true ws') g (DesPost w R u a (ρ ++ [b]) true ws')
        (desTime w u a (ρ ++ [b]) true)) :
    ∃ g, DetB (spec := spec) w M p o (desCode (.sum t u) o ρ b).length
      (DesPre w R (.sum t u) v ρ b ws) g (DesPost w R (.sum t u) v ρ b ws)
      (desTime w (.sum t u) v ρ b) := by
  have hc' : BlockAt p o (sumP ρ b ++ iteC (.eq rT rZ) (o + (dstCode ρ b).length + 7)
      (fun o' => desCode u o' (ρ ++ [b]) true) (fun o' => desCode t o' (ρ ++ [b]) true)) := by
    have := hcode; simp only [desCode] at this; rwa [sumP, List.append_assoc]
  have ho : o + (sumP ρ b).length = o + (dstCode ρ b).length + 7 := by simp [sumP]; omega
  have hI := hc'.right; rw [ho] at hI
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hI
  cases v with
  | inl a =>
    obtain ⟨ws', hws, henc'⟩ := henc
    subst hws
    obtain ⟨gC, dC⟩ := IHt a ws' _ rfl henc' hT
    have dA := sum_arm (t := ReductionDsl.Ty.sum t u) (v := .inl a) t ht a 0 ws' (by simp [desAlloc])
      (fun mem x hp h1 h2 h3 h4 => by
        simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr]
        exact ⟨h1, le_rfl, h2, h3, h4⟩) dC
    have hI2 := det_ite_true (.eq rT rZ)
      (Pre := fun c1 => ∃ c0, DesPre w R (ReductionDsl.Ty.sum t u) (.inl a) ρ b (0 :: ws') c0 ∧
        c1.data = (execs (sumP ρ b) c0).data) hbr hj dA
      (fun c _ ⟨c0, h0, e⟩ => by
        obtain ⟨t1, z1⟩ := sumP_tag ρ b c0 h0
        simp only [condHolds, decide_eq_true_eq]; rw [e, t1, z1])
      (fun c _ ⟨c0, h0, e⟩ => ⟨c0, h0, e⟩)
    have hN := det_prefix (spec := spec) (Q := DesPost w R (ReductionDsl.Ty.sum t u) (.inl a) ρ b (0 :: ws'))
      hc'.left ho (fun c h => sumP_safe h (by simp) (by simp [desAlloc]))
      (hI2.mono' (fun _ h => h) (fun c _ _ hq c0 h0 e => hq c0 h0 e) le_rfl)
    exact ⟨_, Ser.DetB.len_eq (hN.mono' (fun _ h => h) (fun _ _ _ h => h)
      (by simp [desTime, sumP, dstCode_length]; omega))
      (by simp [desCode, sumP, iteC]; omega)⟩
  | inr a =>
    obtain ⟨ws', hws, henc'⟩ := henc
    subst hws
    obtain ⟨gC, dC⟩ := IHu a ws' _ rfl henc' hE
    have dA := sum_arm (t := ReductionDsl.Ty.sum t u) (v := .inr a) u hu a 1 ws' (by simp [desAlloc])
      (fun mem x hp h1 h2 h3 h4 => by
        simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr]
        exact ⟨h1, le_rfl, h2, h3, h4⟩) dC
    have hI2 := det_ite_false (.eq rT rZ)
      (Pre := fun c1 => ∃ c0, DesPre w R (ReductionDsl.Ty.sum t u) (.inr a) ρ b (1 :: ws') c0 ∧
        c1.data = (execs (sumP ρ b) c0).data) hbr hj dA
      (fun c _ ⟨c0, h0, e⟩ => by
        obtain ⟨t1, z1⟩ := sumP_tag ρ b c0 h0
        simp only [condHolds, decide_eq_false_iff_not]; rw [e, t1, z1]; omega)
      (fun c _ ⟨c0, h0, e⟩ => ⟨c0, h0, e⟩)
    have hN := det_prefix (spec := spec) (Q := DesPost w R (ReductionDsl.Ty.sum t u) (.inr a) ρ b (1 :: ws'))
      hc'.left ho (fun c h => sumP_safe h (by simp) (by simp [desAlloc]))
      (hI2.mono' (fun _ h => h)
        (fun c _ _ hq c0 h0 e => desPost_data rfl (goto_data _ _) (hq c0 h0 e)) le_rfl)
    exact ⟨_, Ser.DetB.len_eq (hN.mono' (fun _ h => h) (fun _ _ _ h => h)
      (by simp [desTime, sumP, dstCode_length]; omega))
      (by simp [desCode, sumP, iteC]; omega)⟩

end Sum

/-! ## 4. `prod` -/

section Prod

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} [SigCodec S]

/-- The `prod` prefix: destination, link the node, allocate both slots. -/
@[expose] def prodP (ρ : List Bool) (b : Bool) : List (RAMInstr numRegs) :=
  dstCode ρ b ++ [.store rD regHp, .bin .add regHp regHp rONE, .bin .add regHp regHp rONE]

theorem prodP_data (ρ : List Bool) (b : Bool) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs (prodP ρ b) c).data.mem =
      Function.update c.data.mem (dst c.data.mem (c.data.regs rR) ρ b) (c.data.regs regHp) ∧
    (execs (prodP ρ b) c).data.regs regHp = c.data.regs regHp + 2 ∧
    ∀ i, i ≠ rX → i ≠ rD → i ≠ regHp → (execs (prodP ρ b) c).data.regs i = c.data.regs i := by
  obtain ⟨m0, d0, r0⟩ := dstCode_data ρ b c h1
  simp only [prodP, execs_append, execs_cons, execs_nil, exec, set_regs, set_mem,
    MainSecurity.RAMBinOp.eval]
  refine ⟨?_, ?_, fun i i1 i2 i3 => ?_⟩
  · simp (config := {decide := true}) only [m0, d0,
      r0 regHp (by decide) (by decide)]
  · simp (config := {decide := true}) [r0 regHp (by decide) (by decide),
      r0 rONE (by decide) (by decide), h1]
  · simp [Function.update_apply, i3, r0 i i1 i2]

theorem prodP_safe {R : Nat} {t : Ty S} {v : t.denote} {ρ : List Bool} {b : Bool}
    {ws : List Nat} {c : RAMCfg numRegs} (h : DesPre w R t v ρ b ws c)
    (h2 : 2 ≤ desAlloc w t v) : SafeAll w (prodP ρ b) c := by
  rw [prodP, safeAll_append]
  refine ⟨desPre_safe_dst h, ?_⟩
  obtain ⟨-, -, r0⟩ := dstCode_data ρ b c h.one
  have hf := h.fit
  simp only [SafeAll, Safe, exec, set_regs, Function.update_apply, MainSecurity.RAMBinOp.eval,
    true_and, and_true]
  simp (config := {decide := true}) [r0 regHp (by decide) (by decide),
    r0 rONE (by decide) (by decide), h.one]
  exact ⟨fits_mono hf (by omega), fits_mono hf (by omega)⟩

theorem des_prod (o : Nat) (ρ : List Bool) (b : Bool) (R : Nat) (t u : Ty S) (ht : tyFlat t)
    (hu : tyFlat u) (v : (ReductionDsl.Ty.prod t u).denote) (ws : List Nat)
    (henc : (ReductionDsl.Ty.prod t u).LooseWordEnc w v ws)
    (hcode : BlockAt p o (desCode (.prod t u) o ρ b))
    (IHt : ∀ (ws' : List Nat) (o' : Nat), t.LooseWordEnc w v.1 ws' →
      BlockAt p o' (desCode t o' (ρ ++ [b]) false) →
      ∃ g, DetB (spec := spec) w M p o' (desCode t o' (ρ ++ [b]) false).length
        (DesPre w R t v.1 (ρ ++ [b]) false ws') g (DesPost w R t v.1 (ρ ++ [b]) false ws')
        (desTime w t v.1 (ρ ++ [b]) false))
    (IHu : ∀ (ws' : List Nat) (o' : Nat), u.LooseWordEnc w v.2 ws' →
      BlockAt p o' (desCode u o' (ρ ++ [b]) true) →
      ∃ g, DetB (spec := spec) w M p o' (desCode u o' (ρ ++ [b]) true).length
        (DesPre w R u v.2 (ρ ++ [b]) true ws') g (DesPost w R u v.2 (ρ ++ [b]) true ws')
        (desTime w u v.2 (ρ ++ [b]) true)) :
    ∃ g, DetB (spec := spec) w M p o (desCode (.prod t u) o ρ b).length
      (DesPre w R (.prod t u) v ρ b ws) g (DesPost w R (.prod t u) v ρ b ws)
      (desTime w (.prod t u) v ρ b) := by
  obtain ⟨w1, w2, hws, he1, he2⟩ := henc
  subst hws
  set o1 := o + (dstCode ρ b).length + 3 with ho1
  have hc' : BlockAt p o (prodP ρ b ++ (desCode t o1 (ρ ++ [b]) false ++
      desCode u (o1 + (desCode t o1 (ρ ++ [b]) false).length) (ρ ++ [b]) true)) := by
    have := hcode; simp only [desCode] at this; rwa [prodP, List.append_assoc]
  have ho : o + (prodP ρ b).length = o1 := by simp [prodP, o1]; omega
  have hI := hc'.right; rw [ho] at hI
  obtain ⟨g1, d1⟩ := IHt w1 o1 he1 hI.left
  obtain ⟨g2, d2⟩ := IHu w2 _ he2 hI.right
  let Pre0 : RAMCfg numRegs → Prop := DesPre w R (.prod t u) v ρ b (w1 ++ w2)
  -- the entry facts after the prefix
  have mid : ∀ c0 c1 : RAMCfg numRegs, Pre0 c0 → c1.data = (execs (prodP ρ b) c0).data →
      (∀ x, x ≠ dst c0.data.mem R ρ b → c1.data.mem x = c0.data.mem x) ∧
      c1.data.mem (dst c0.data.mem R ρ b) = c0.data.regs regHp ∧
      c1.data.regs regHp = c0.data.regs regHp + 2 ∧
      (∀ i, i ≠ rX → i ≠ rD → i ≠ regHp → c1.data.regs i = c0.data.regs i) := by
    intro c0 c1 h0 e
    obtain ⟨m, hh, hr⟩ := prodP_data ρ b c0 h0.one
    rw [h0.hR] at m
    refine ⟨fun x hx => by rw [e, m, Function.update_of_ne hx], by rw [e, m, Function.update_self],
      by rw [e, hh], fun i i1 i2 i3 => by rw [e, hr i i1 i2 i3]⟩
  have hfa : ∀ c0 : RAMCfg numRegs, Pre0 c0 →
      Fits w (c0.data.regs regHp + 2 + desAlloc w t v.1 + desAlloc w u v.2 + 2) := by
    intro c0 h0; have hf := h0.fit; simp only [desAlloc] at hf; exact fits_mono hf (by omega)
  -- child 1, then child 2
  let PreA : RAMCfg numRegs → Prop := fun c1 => ∃ c0, Pre0 c0 ∧ c1.data = (execs (prodP ρ b) c0).data
  have pre1 : ∀ c1, PreA c1 → DesPre w R t v.1 (ρ ++ [b]) false w1 c1 := by
    intro c1 hc
    obtain ⟨c0, h0, e⟩ := hc
    obtain ⟨hm, hmD, hh, hr⟩ := mid c0 c1 h0 e
    exact child_pre h0 t v.1 false 0 w1 (by simp)
      (fun i hi => by simp only [Nat.zero_add]; rw [List.getElem_append_left])
      (fun x hx _ => hm x hx) hmD
      (by rw [hr rR (by decide) (by decide) (by decide), h0.hR])
      (by rw [hr rONE (by decide) (by decide) (by decide), h0.one])
      (by rw [hr rZ (by decide) (by decide) (by decide), h0.zero])
      (by rw [hr rWR (by decide) (by decide) (by decide), h0.wr])
      (by rw [hh]; simp) (by rw [hr rSB (by decide) (by decide) (by decide)]; simp)
      (by rw [hh]; exact fits_mono (hfa c0 h0) (by omega))
  -- facts after child 1, relative to c0
  have after1 : ∀ c0 c1 c2 : RAMCfg numRegs, Pre0 c0 → c1.data = (execs (prodP ρ b) c0).data →
      DesPost w R t v.1 (ρ ++ [b]) false w1 c1 c2 →
      (∀ x, x ≠ dst c0.data.mem R ρ b →
        (x < c0.data.regs regHp ∨ c0.data.regs regHp + 2 + desAlloc w t v.1 ≤ x) →
        c2.data.mem x = c0.data.mem x) ∧
      c2.data.mem (dst c0.data.mem R ρ b) = c0.data.regs regHp ∧
      c2.data.regs regHp = c0.data.regs regHp + (2 + desAlloc w t v.1) ∧
      c2.data.regs rSB = c0.data.regs rSB + w1.length ∧
      Computational.Proofs.WordRAM.Compile.Interface.Repr w sEnc (c0.data.regs regHp + 2) (c0.data.regs regHp + 2 + desAlloc w t v.1)
        c2.data.mem t v.1 (c2.data.mem (c0.data.regs regHp)) ∧
      (∀ i, i ≠ rX → i ≠ rC → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ regHp →
        c2.data.regs i = c0.data.regs i) := by
    intro c0 c1 c2 h0 e hq
    obtain ⟨hm, hmD, hh, hr⟩ := mid c0 c1 h0 e
    obtain ⟨q1, q2, q3, q4, -, q6, q7⟩ := post_one h0 t v.1 false w1 2
      (fun x hx _ => hm x hx) hmD hh (by simp) hq
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at q4
    refine ⟨q6, q3, by rw [q1]; omega, by rw [q2, hr rSB (by decide) (by decide) (by decide)], q4,
      fun i i1 i2 i3 i4 i5 i6 i7 i8 => by rw [q7 i i1 i2 i3 i4 i5 i6 i7 i8, hr i i1 i5 i8]⟩
  have pre2 : ∀ c0 c1 c2 : RAMCfg numRegs, Pre0 c0 → c1.data = (execs (prodP ρ b) c0).data →
      DesPost w R t v.1 (ρ ++ [b]) false w1 c1 c2 → DesPre w R u v.2 (ρ ++ [b]) true w2 c2 := by
    intro c0 c1 c2 h0 e hq
    obtain ⟨hm, hmD, hh, hsb, -, hr⟩ := after1 c0 c1 c2 h0 e hq
    exact child_pre h0 u v.2 true w1.length w2 (by simp)
      (fun i hi => by rw [List.getElem_append_right (by omega)]; congr 1; omega)
      (fun x hx hlt => hm x hx (Or.inl hlt)) hmD
      (by rw [hr rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), h0.hR])
      (by rw [hr rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), h0.one])
      (by rw [hr rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), h0.zero])
      (by rw [hr rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), h0.wr])
      (by rw [hh]; simp; omega) hsb
      (by rw [hh]; exact fits_mono (hfa c0 h0) (by omega))
  have d1' := d1.mono' (Pre' := PreA)
    (Q' := fun c1 c2 => PreA c1 ∧ DesPost w R t v.1 (ρ ++ [b]) false w1 c1 c2)
    (fun c1 h => pre1 c1 h) (fun c1 _ h hq => ⟨h, hq⟩) le_rfl
  have d12 := det_seq d1' d2 (fun c1 _ _ hq => by
    obtain ⟨⟨c0, h0, e⟩, hq⟩ := hq; exact pre2 c0 c1 _ h0 e hq)
  have dB := d12.mono' (Pre' := PreA)
    (Q' := fun c1 c' => ∀ c0, Pre0 c0 → c1.data = (execs (prodP ρ b) c0).data →
      DesPost w R (.prod t u) v ρ b (w1 ++ w2) c0 c')
    (fun _ h => h) (fun c1 _ _ hq c0 h0 e => ?_) le_rfl
  · have hN := det_prefix (spec := spec) (Q := DesPost w R (.prod t u) v ρ b (w1 ++ w2))
      hc'.left ho (fun c h => prodP_safe h (by simp only [desAlloc]; omega)) dB
    exact ⟨_, Ser.DetB.len_eq (hN.mono' (fun _ h => h) (fun _ _ _ h => h)
      (by simp [desTime, prodP, dstCode_length]; omega))
      (by simp [desCode, prodP, o1]; omega)⟩
  · obtain ⟨⟨-, hq1⟩, hq2⟩ := hq
    set c2 := g1 c1
    obtain ⟨hm, hmD, hh, hsb, hr1, hr⟩ := after1 c0 c1 c2 h0 e hq1
    have hDh := h0.dlt
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := post_one (c1 := c2) h0 u v.2 true w2
      (2 + desAlloc w t v.1) (fun x hx hout => hm x hx (by omega)) hmD hh
      (by simp only [ite_true]; omega) hq2
    simp only [ite_true] at q4 q5
    set h := c0.data.regs regHp
    have e2 : h + desAlloc w (.prod t u) v = h + (2 + desAlloc w t v.1) + desAlloc w u v.2 := by
      simp [desAlloc]; omega
    refine ⟨by rw [q1, e2], by rw [q2, hsb]; simp; omega, ?_, ?_, ?_⟩
    · show Computational.Proofs.WordRAM.Compile.Interface.Repr w sEnc _ _ _ _ _ _
      rw [q3, e2]
      simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr]
      have r1 := Repr_stable w sEnc (mem' := (g2 c2).data.mem)
        (fun x hx1 hx2 => q5 x (by omega) (Or.inl (by omega))) t v.1 _ hr1
      have r2 := Repr_mono w sEnc _ (hp' := h + (2 + desAlloc w t v.1) + desAlloc w u v.2)
        (by omega) t v.1 _ r1
      have r3 := Repr_lower (hb' := h) (Nat.le_add_right h 2) t ht _ _ r2
      have r4 := Repr_lower (hb' := h) (by omega) u hu _ _ q4
      rw [q5 h (by omega) (Or.inl (by omega))]
      exact ⟨by omega, le_rfl, by omega, r3, r4⟩
    · intro x hx hout; rw [e2] at hout; exact q6 x hx hout
    · intro i i1 i2 i3 i4 i5 i6 i7 i8
      rw [q7 i i1 i2 i3 i4 i5 i6 i7 i8, hr i i1 i2 i3 i4 i5 i6 i7 i8]

end Prod

/-! ## 5. Main theorem -/

section Main

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} [SigCodec S]

/-- **The result deserializer.** For a flat type `t` and a value whose naturals and blobs fit,
`desCode t o ρ b` turns `DesPre` into `DesPost` deterministically within `desTime w t v ρ b`. -/
theorem des_det (hw : 0 < w) :
    ∀ (t : Ty S), tyFlat t → ∀ (o : Nat) (ρ : List Bool) (b : Bool) (R : Nat) (v : t.denote)
      (ws : List Nat), ValFitsW w sEnc t v → t.LooseWordEnc w v ws →
      BlockAt p o (desCode t o ρ b) →
      ∃ g, DetB (spec := spec) w M p o (desCode t o ρ b).length (DesPre w R t v ρ b ws) g
        (DesPost w R t v ρ b ws) (desTime w t v ρ b)
  | .unit, _, o, ρ, b, R, v, ws, _, he, hc => des_unit o ρ b R v ws he hc
  | .bool, _, o, ρ, b, R, v, ws, _, he, hc => des_bool o ρ b R v ws he hc
  | .nat, _, o, ρ, b, R, v, ws, hv, he, hc => des_nat hw o ρ b R v ws he hv hc
  | .base bs, _, o, ρ, b, R, v, ws, hv, he, hc => des_base hw o ρ b R bs v ws he hv hc
  | .opt t, ht, o, ρ, b, R, v, ws, hv, he, hc =>
      des_opt o ρ b R t ht v ws he hc (fun a ws' o' e he' hc' => by
        subst e; exact des_det hw t ht o' _ _ R a ws' hv he' hc')
  | .sum t u, ht, o, ρ, b, R, v, ws, hv, he, hc =>
      des_sum o ρ b R t u ht.1 ht.2 v ws he hc
        (fun a ws' o' e he' hc' => by subst e; exact des_det hw t ht.1 o' _ _ R a ws' hv he' hc')
        (fun a ws' o' e he' hc' => by subst e; exact des_det hw u ht.2 o' _ _ R a ws' hv he' hc')
  | .prod t u, ht, o, ρ, b, R, v, ws, hv, he, hc =>
      des_prod o ρ b R t u ht.1 ht.2 v ws he hc
        (fun ws' o' he' hc' => des_det hw t ht.1 o' _ _ R v.1 ws' hv.1 he' hc')
        (fun ws' o' he' hc' => des_det hw u ht.2 o' _ _ R v.2 ws' hv.2 he' hc')
  | .list _, ht, _, _, _, _, _, _, _, _, _ => ht.elim
  | .tbl _, ht, _, _, _, _, _, _, _, _, _ => ht.elim

end Main

/-! ## 6. Closed-form bounds -/

section Bounds

/-- Code size of the deserializer (independent of the offset, `desCode_length`). -/
@[expose] def desSz (t : Ty S) (ρ : List Bool) (b : Bool) : Nat := (desCode t 0 ρ b).length

theorem desCode_length (t : Ty S) (o : Nat) (ρ : List Bool) (b : Bool) :
    (desCode t o ρ b).length = desSz t ρ b := by
  unfold desSz
  induction t generalizing o ρ b with
  | opt t ih => simp [desCode, iteC, ih _ (ρ ++ [b])]
  | sum t u iht ihu => simp [desCode, iteC, iht _ (ρ ++ [b]), ihu _ (ρ ++ [b])]
  | prod t u iht ihu => simp [desCode, iht _ (ρ ++ [b]), ihu _ (ρ ++ [b])]
  | _ => simp [desCode]

/-- Closed code-size bound of the deserializer: quadratic in `tyNodes t`. -/
theorem desSz_le : ∀ (t : Ty S) (o : Nat) (ρ : List Bool) (b : Bool),
    (desCode t o ρ b).length ≤ tyNodes t * (2 * ρ.length + 2 * tyNodes t + 20)
  | .unit, _, ρ, b => by have := navCode_length_le ρ; simp [desCode, dstCode_length, tyNodes]; omega
  | .bool, _, ρ, b => by have := navCode_length_le ρ; simp [desCode, dstCode_length, tyNodes]; omega
  | .nat, _, ρ, b => by have := navCode_length_le ρ; simp [desCode, dstCode_length, tyNodes]; omega
  | .base _, _, ρ, b => by
      have := navCode_length_le ρ; simp [desCode, dstCode_length, tyNodes, Ser.basePre]; omega
  | .opt t, o, ρ, b => by
      have := navCode_length_le ρ; have ih := desSz_le t (o + (dstCode ρ b).length + 2 + 1 + 2)
        (ρ ++ [b]) false
      simp only [desCode, iteC, dstCode_length, tyNodes, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      nlinarith
  | .sum t u, o, ρ, b => by
      have := navCode_length_le ρ
      have ih1 := desSz_le u (o + (dstCode ρ b).length + 7 + 1) (ρ ++ [b]) true
      have ih2 := desSz_le t (o + (dstCode ρ b).length + 7 +
        (desCode u (o + (dstCode ρ b).length + 7 + 1) (ρ ++ [b]) true).length + 2) (ρ ++ [b]) true
      simp only [desCode, iteC, dstCode_length, tyNodes, List.length_append, List.length_cons,
        List.length_nil] at ih1 ih2 ⊢
      nlinarith
  | .prod t u, o, ρ, b => by
      have := navCode_length_le ρ
      have ih1 := desSz_le t (o + (dstCode ρ b).length + 3) (ρ ++ [b]) false
      have ih2 := desSz_le u (o + (dstCode ρ b).length + 3 +
        (desCode t (o + (dstCode ρ b).length + 3) (ρ ++ [b]) false).length) (ρ ++ [b]) true
      simp only [desCode, dstCode_length, tyNodes, List.length_append, List.length_cons,
        List.length_nil] at ih1 ih2 ⊢
      nlinarith
  | .list _, _, _, _ => by simp [desCode]
  | .tbl _, _, _, _ => by simp [desCode]

/-- Closed code-size bound of the serializer: quadratic in `tyNodes t`. -/
theorem serSz_le : ∀ (t : Ty S) (o : Nat) (π : List Bool),
    (Ser.serCode t o π).length ≤ tyNodes t * (2 * π.length + 2 * tyNodes t + 20)
  | .unit, _, π => by simp [Ser.serCode]
  | .bool, _, π => by have := navCode_length_le π; simp [Ser.serCode, tyNodes]; omega
  | .nat, _, π => by have := navCode_length_le π; simp [Ser.serCode, tyNodes]; omega
  | .base _, _, π => by have := navCode_length_le π; simp [Ser.serCode, tyNodes, Ser.basePre]; omega
  | .opt t, o, π => by
      have := navCode_length_le π
      have ih := serSz_le t (o + (navCode π).length + 1 + 2) (π ++ [false])
      simp only [Ser.serCode, iteC, tyNodes, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      nlinarith
  | .sum t u, o, π => by
      have := navCode_length_le π
      have ih1 := serSz_le u (o + (navCode π).length + 1 + 1 + 2) (π ++ [true])
      have ih2 := serSz_le t (o + (navCode π).length + 1 +
        ([MainSecurity.RAMInstr.store rC rONE, .bin .add rC rC rONE] ++
          Ser.serCode u (o + (navCode π).length + 1 + 1 + 2) (π ++ [true])).length + 2 + 2) (π ++ [true])
      simp only [Ser.serCode, iteC, tyNodes, List.length_append, List.length_cons,
        List.length_nil] at ih1 ih2 ⊢
      nlinarith
  | .prod t u, o, π => by
      have ih1 := serSz_le t o (π ++ [false])
      have ih2 := serSz_le u (o + (Ser.serCode t o (π ++ [false])).length) (π ++ [true])
      simp only [Ser.serCode, tyNodes, List.length_append, List.length_singleton] at ih1 ih2 ⊢
      nlinarith
  | .list _, _, _ => by simp [Ser.serCode]
  | .tbl _, _, _ => by simp [Ser.serCode]

/-- `desTime` is linear in the words allocated, plus a `nodes × (depth + nodes)` overhead. -/
theorem desTime_le [SigCodec S] (w : Nat) : ∀ (t : Ty S) (v : t.denote) (ρ : List Bool) (b : Bool),
    desTime w t v ρ b ≤ tyNodes t * (2 * ρ.length + 2 * tyNodes t + 14) + 7 * desAlloc w t v
  | .unit, _, ρ, _ => by have := navCode_length_le ρ; simp [desTime, tyNodes]; omega
  | .bool, _, ρ, _ => by have := navCode_length_le ρ; simp [desTime, tyNodes]; omega
  | .nat, _, ρ, _ => by have := navCode_length_le ρ; simp [desTime, tyNodes]; omega
  | .base _, _, ρ, _ => by have := navCode_length_le ρ; simp [desTime, tyNodes, desAlloc]; omega
  | .opt t, none, ρ, _ => by
      have := navCode_length_le ρ; simp [desTime, tyNodes, desAlloc]; nlinarith
  | .opt t, some a, ρ, b => by
      have := navCode_length_le ρ; have ih := desTime_le w t a (ρ ++ [b]) false
      simp only [desTime, tyNodes, desAlloc, List.length_append, List.length_singleton] at ih ⊢
      nlinarith
  | .sum t u, .inl a, ρ, b => by
      have := navCode_length_le ρ; have ih := desTime_le w t a (ρ ++ [b]) true
      simp only [desTime, tyNodes, desAlloc, List.length_append, List.length_singleton] at ih ⊢
      nlinarith
  | .sum t u, .inr a, ρ, b => by
      have := navCode_length_le ρ; have ih := desTime_le w u a (ρ ++ [b]) true
      simp only [desTime, tyNodes, desAlloc, List.length_append, List.length_singleton] at ih ⊢
      nlinarith
  | .prod t u, v, ρ, b => by
      have := navCode_length_le ρ
      have ih1 := desTime_le w t v.1 (ρ ++ [b]) false; have ih2 := desTime_le w u v.2 (ρ ++ [b]) true
      simp only [desTime, tyNodes, desAlloc, List.length_append, List.length_singleton] at ih1 ih2 ⊢
      nlinarith
  | .list _, _, _, _ => by simp [desTime]
  | .tbl _, _, _, _ => by simp [desTime]

end Bounds

end Computational.Proofs.WordRAM.Compile.MacroWord.DesComp
