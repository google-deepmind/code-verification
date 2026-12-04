/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Codec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.QueryG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeMacroWord  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.MacroExtDet

/-!
# Wrappers from `OpIface.SerI` / `OpIface.DesI` to `Codec.SerFOK` / `Codec.DesFOK` (`QueryCodec`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.QueryCodec

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp Fits
  writeWords packBits)
open _root_.ReductionDsl (Sig Ty SigCodec)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto_data)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr ValFitsW)
open Computational.Proofs.WordRAM.Compile.ExprCompile (blockAt_cast)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT regOut regSt Repr_valFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  straight_spec Repr_stable Repr_mono)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono)
open Computational.Proofs.WordRAM.Compile.Codec (SerFPost SerFOK DesFPre DesFOK)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_ite_true
  det_ite_false QFree noQ_of_block DetB.queries)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  navFrom fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc iteC iteC_parts det_param DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Des (desCode dstCode dstCode_length
  desAlloc desTime DesPre DesPost dst des_unit des_bool des_nat des_base)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComp (desSz desCode_length desTime_le
  det_prefix child_pre post_one desPost_data optP optP_data optP_safe link_data sumP sumP_data
  sumP_safe sumP_tag prodP prodP_data prodP_safe)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (SerIPre SerIPost DesIPre DesIPost
  SerI DesI qfree_desCode)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeMacroWord (sp_desCode)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open OracleSpec

/-! ## 1. Exact word length of loose word encodings without `nat` / `tbl` -/

@[expose] def NoNatTbl {S : Sig} : Ty S → Prop
  | .base _ | .unit | .bool => True
  | .nat | .tbl _ => False
  | .opt t | .list t => NoNatTbl t
  | .prod t u | .sum t u => NoNatTbl t ∧ NoNatTbl u

theorem NoNatTbl.noTbl {S : Sig} : ∀ {t : Ty S}, NoNatTbl t → t.NoTbl
  | .base _, _ | .unit, _ | .bool, _ => trivial
  | .nat, h | .tbl _, h => h.elim
  | .opt t, h | .list t, h => NoNatTbl.noTbl (t := t) h
  | .prod t u, h | .sum t u, h => ⟨NoNatTbl.noTbl (t := t) h.1, NoNatTbl.noTbl (t := u) h.2⟩

theorem forall₂_flatten_length {α : Type} {R : α → List Nat → Prop} {f : α → List Nat}
    (hf : ∀ x ws, R x ws → ws.length = (f x).length) :
    ∀ {l : List α} {cs : List (List Nat)}, List.Forall₂ R l cs → cs.flatten.length = (l.flatMap f).length
  | [], [], _ => rfl
  | x :: _, c :: _, .cons hx hxs => by
      simp only [List.flatten_cons, List.flatMap_cons, List.length_append, hf x c hx, forall₂_flatten_length hf hxs]

theorem looseWordEnc_length {S : Sig} [SigCodec S] {W : Nat} (hW : 0 < W) :
    ∀ (t : Ty S), NoNatTbl t → ∀ (v : t.denote) (ws : List Nat),
      t.LooseWordEnc W v ws → ws.length = (t.wordEnc W v).length
  | .base _, _, _, _, ⟨_, rfl, hpl, _⟩ => by simp [ReductionDsl.Ty.wordEnc, hpl, DslWordCodecProofs.packBits_length hW]
  | .unit, _, _, _, rfl => rfl
  | .bool, _, b, _, rfl => by cases b <;> rfl
  | .nat, h, _, _, _ | .tbl _, h, _, _, _ => h.elim
  | .opt _, _, none, _, rfl => rfl
  | .opt t, h, some a, _, ⟨ws', rfl, hl⟩ => by simp [ReductionDsl.Ty.wordEnc, looseWordEnc_length hW t h a ws' hl]
  | .prod t u, h, v, _, ⟨w₁, w₂, rfl, h₁, h₂⟩ => by
      simp [ReductionDsl.Ty.wordEnc, looseWordEnc_length hW t h.1 v.1 w₁ h₁, looseWordEnc_length hW u h.2 v.2 w₂ h₂]
  | .sum t _, h, .inl a, _, ⟨ws', rfl, hl⟩ => by simp [ReductionDsl.Ty.wordEnc, looseWordEnc_length hW t h.1 a ws' hl]
  | .sum _ u, h, .inr b, _, ⟨ws', rfl, hl⟩ => by simp [ReductionDsl.Ty.wordEnc, looseWordEnc_length hW u h.2 b ws' hl]
  | .list t, h, _, _, ⟨_, rfl, hcs⟩ => by
      simp [ReductionDsl.Ty.wordEnc, forall₂_flatten_length (fun x ws hx => looseWordEnc_length hW t h x ws hx) hcs]

/-! ## 2. Value-relative flatness (`ValFlat`) and deserializer determinism -/

@[expose] def ValFlat {S : Sig} : (t : Ty S) → t.denote → Prop
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => True
  | .opt _, none => True
  | .opt t, some a => ValFlat t a
  | .prod t u, v => ValFlat t v.1 ∧ ValFlat u v.2
  | .sum t _, .inl a => ValFlat t a
  | .sum _ u, .inr b => ValFlat u b
  | .list _, _ | .tbl _, _ => False

theorem valFlat_of_tyFlat {S : Sig} : ∀ (t : Ty S), tyFlat t → ∀ v : t.denote, ValFlat t v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ | .opt _, _, none => trivial
  | .opt t, ht, some a => valFlat_of_tyFlat t ht a
  | .prod t u, ht, v => ⟨valFlat_of_tyFlat t ht.1 v.1, valFlat_of_tyFlat u ht.2 v.2⟩
  | .sum t _, ht, .inl a => valFlat_of_tyFlat t ht.1 a
  | .sum _ u, ht, .inr b => valFlat_of_tyFlat u ht.2 b
  | .list _, ht, _ | .tbl _, ht, _ => ht.elim

theorem Repr_lower_valFlat {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {mem : Nat → Nat} {hb hb' hp : Nat} (h : hb' ≤ hb) :
    ∀ (t : Ty S) (v : t.denote), ValFlat t v → ∀ (x : Nat),
      Repr w enc hb hp mem t v x → Repr w enc hb' hp mem t v x
  | .base _, _, _, _, hr => ⟨hr.1, hr.2.1, hr.2.2.1, le_trans h hr.2.2.2.1, hr.2.2.2.2⟩
  | .unit, _, _, _, hr | .bool, _, _, _, hr | .nat, _, _, _, hr | .opt _, none, _, _, hr => hr
  | .opt t, some a, hv, _, hr => ⟨hr.1, le_trans h hr.2.1, hr.2.2.1, Repr_lower_valFlat h t a hv _ hr.2.2.2⟩
  | .prod t u, v, hv, _, hr =>
      ⟨hr.1, le_trans h hr.2.1, hr.2.2.1, Repr_lower_valFlat h t v.1 hv.1 _ hr.2.2.2.1,
        Repr_lower_valFlat h u v.2 hv.2 _ hr.2.2.2.2⟩
  | .sum t _, .inl a, hv, _, hr => ⟨hr.1, le_trans h hr.2.1, hr.2.2.1, hr.2.2.2.1, Repr_lower_valFlat h t a hv _ hr.2.2.2.2⟩
  | .sum _ u, .inr b, hv, _, hr => ⟨hr.1, le_trans h hr.2.1, hr.2.2.1, hr.2.2.2.1, Repr_lower_valFlat h u b hv _ hr.2.2.2.2⟩
  | .list _, _, hv, _, _ | .tbl _, _, hv, _, _ => hv.elim

section DesValFlat

variable {S : Sig} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} [SigCodec S]

theorem des_opt_valFlat (o : Nat) (ρ : List Bool) (b : Bool) (R : Nat) (t : Ty S)
    (v : (Ty.opt t).denote) (hvf : ValFlat (.opt t) v) (ws : List Nat)
    (henc : (Ty.opt t).LooseWordEnc w v ws) (hcode : BlockAt p o (desCode (.opt t) o ρ b))
    (IH : ∀ (a : t.denote) (ws' : List Nat) (o' : Nat), v = some a → ValFlat t a →
      t.LooseWordEnc w a ws' → BlockAt p o' (desCode t o' (ρ ++ [b]) false) →
      ∃ g, DetB (spec := spec) w M p o' (desCode t o' (ρ ++ [b]) false).length
        (DesPre w R t a (ρ ++ [b]) false ws') g (DesPost w R t a (ρ ++ [b]) false ws')
        (desTime w t a (ρ ++ [b]) false)) :
    ∃ g, DetB (spec := spec) w M p o (desCode (.opt t) o ρ b).length
      (DesPre w R (.opt t) v ρ b ws) g (DesPost w R (.opt t) v ρ b ws) (desTime w (.opt t) v ρ b) := by
  have hc' : BlockAt p o (optP ρ b ++ iteC (.eq rT rZ) (o + (dstCode ρ b).length + 2)
      (fun o' => [.store rD regHp, .bin .add regHp regHp rONE] ++ desCode t (o' + 2) (ρ ++ [b]) false)
      (fun _ => [.store rD rZ])) := by
    have := hcode; simp only [desCode] at this; rwa [optP, List.append_assoc]
  have ho : o + (optP ρ b).length = o + (dstCode ρ b).length + 2 := by simp [optP]; omega
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (ho ▸ hc'.right)
  cases v with
  | none =>
    have hws : ws = [0] := henc; subst hws
    have dT := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ _ hT).mono'
      (Pre' := fun c1 => ∃ c0, DesPre w R (Ty.opt t) none ρ b [0] c0 ∧ c1.data = (execs (optP ρ b) c0).data)
      (Q' := fun c1 c' => ∀ c0, DesPre w R (Ty.opt t) none ρ b [0] c0 →
        c1.data = (execs (optP ρ b) c0).data → DesPost w R (Ty.opt t) none ρ b [0] c0 c')
      (fun _ _ => by simp [SafeAll, Safe]) (fun c1 _ _ _ c0 h0 e => by
        obtain ⟨m1, d1, -, s1, r1⟩ := optP_data ρ b c0 h0.one; rw [h0.hR] at d1
        have em : (execs [.store rD rZ] c1).data.mem = Function.update c0.data.mem (dst c0.data.mem R ρ b) 0 := by
          simp only [execs_cons, execs_nil, exec, e, m1, d1, r1 rZ (by decide) (by decide) (by decide) (by decide), h0.zero]
        have er : ∀ i, (execs [.store rD rZ] c1).data.regs i = c1.data.regs i := fun _ => by simp [exec]
        exact ⟨by rw [er, e, r1 _ (by decide) (by decide) (by decide) (by decide)]; simp [desAlloc],
          by rw [er, e, s1]; simp, by rw [em]; simp [Interface.Repr],
          fun _ ha _ => by rw [em, Function.update_of_ne ha], fun i i1 _ i3 _ i5 _ i7 _ => by rw [er, e, r1 i i1 i5 i3 i7]⟩) le_rfl
    have hI2 := det_ite_true (.eq rT rZ)
      (Pre := fun c1 => ∃ c0, DesPre w R (Ty.opt t) none ρ b [0] c0 ∧ c1.data = (execs (optP ρ b) c0).data) hbr hj dT
      (fun c _ ⟨c0, h0, e⟩ => by
        obtain ⟨-, -, t1, -, r1⟩ := optP_data ρ b c0 h0.one; have hb0 := h0.buf 0 (by simp)
        simp only [condHolds, decide_eq_true_eq]
        rw [e, t1, r1 rZ (by decide) (by decide) (by decide) (by decide), h0.zero]; simpa using hb0)
      (fun _ _ ⟨c0, h0, e⟩ => ⟨c0, h0, e⟩)
    have hN := det_prefix (spec := spec) (Q := DesPost w R (Ty.opt t) none ρ b [0]) hc'.left ho
      (fun _ h => optP_safe h (by simp)) (hI2.mono' (fun _ h => h) (fun _ _ _ hq c0 h0 e => hq c0 h0 e) le_rfl)
    exact ⟨_, DetB.len_eq (hN.mono' (fun _ h => h) (fun _ _ _ h => h) (by simp [desTime, optP, dstCode_length]))
      (by simp [desCode, optP, iteC]; omega)⟩
  | some a =>
    obtain ⟨ws', rfl, henc'⟩ := henc
    obtain ⟨_, dC⟩ := IH a ws' _ rfl hvf henc' hE.right
    have mid : ∀ c0 c1 c2 : RAMCfg numRegs, DesPre w R (Ty.opt t) (some a) ρ b (1 :: ws') c0 →
        c1.data = (execs (optP ρ b) c0).data → c2.data = (execs [.store rD regHp, .bin .add regHp regHp rONE] c1).data →
        (∀ x, x ≠ dst c0.data.mem R ρ b → c2.data.mem x = c0.data.mem x) ∧
        c2.data.mem (dst c0.data.mem R ρ b) = c0.data.regs regHp ∧ c2.data.regs regHp = c0.data.regs regHp + 1 ∧
        c2.data.regs rSB = c0.data.regs rSB + 1 ∧
        (∀ i, i ≠ rX → i ≠ rD → i ≠ rT → i ≠ rSB → i ≠ regHp → c2.data.regs i = c0.data.regs i) := fun c0 c1 c2 h0 e1 e2 => by
      obtain ⟨m1, d1, -, s1, r1⟩ := optP_data ρ b c0 h0.one; rw [h0.hR] at d1
      obtain ⟨lm, lh, lr⟩ := link_data c1 (by rw [e1, r1 rONE (by decide) (by decide) (by decide) (by decide), h0.one])
      exact ⟨fun _ hx => by rw [e2, lm, e1, d1, m1, Function.update_of_ne hx],
        by rw [e2, lm, e1, d1, Function.update_self, r1 regHp (by decide) (by decide) (by decide) (by decide)],
        by rw [e2, lh, e1, r1 regHp (by decide) (by decide) (by decide) (by decide)],
        by rw [e2, lr rSB (by decide), e1, s1], fun i i1 i2 i3 i4 i5 => by rw [e2, lr i i5, e1, r1 i i1 i2 i3 i4]⟩
    let PreA : RAMCfg numRegs → Prop := fun c1 => ∃ c0, DesPre w R (Ty.opt t) (some a) ρ b (1 :: ws') c0 ∧ c1.data = (execs (optP ρ b) c0).data
    let QA : RAMCfg numRegs → RAMCfg numRegs → Prop := fun c1 c' =>
      ∀ c0, DesPre w R (Ty.opt t) (some a) ρ b (1 :: ws') c0 → c1.data = (execs (optP ρ b) c0).data → DesPost w R (Ty.opt t) (some a) ρ b (1 :: ws') c0 c'
    have dC' := dC.mono'
      (Pre' := fun c2 => ∃ c1, PreA c1 ∧ c2.data = (execs [.store rD regHp, .bin .add regHp regHp rONE] c1).data)
      (Q' := fun c2 c' => ∀ c1, PreA c1 → c2.data = (execs [.store rD regHp, .bin .add regHp regHp rONE] c1).data → QA c1 c')
      (fun c2 ⟨c1, ⟨c0, h0, e1⟩, e2⟩ => by
        obtain ⟨hm, hmD, hh, hsb, hr⟩ := mid c0 c1 c2 h0 e1 e2; have hf := h0.fit; simp only [desAlloc] at hf
        exact child_pre h0 t a false 1 ws' (by simp; omega) (fun i _ => by simp only [Nat.add_comm 1 i, List.getElem_cons_succ])
          (fun x hx _ => hm x hx) hmD (by rw [hr rR (by decide) (by decide) (by decide) (by decide) (by decide), h0.hR])
          (by rw [hr rONE (by decide) (by decide) (by decide) (by decide) (by decide), h0.one])
          (by rw [hr rZ (by decide) (by decide) (by decide) (by decide) (by decide), h0.zero])
          (by rw [hr rWR (by decide) (by decide) (by decide) (by decide) (by decide), h0.wr])
          (by rw [hh]; simp) hsb (by rw [hh]; exact fits_mono hf (by omega)))
      (fun c2 c' _ hq c1 _ e2 c0 h0 e1 => by
        obtain ⟨hm, hmD, hh, hsb, hr⟩ := mid c0 c1 c2 h0 e1 e2
        obtain ⟨q1, q2, q3, q4, -, q6, q7⟩ := post_one h0 t a false ws' 1 (fun x hx _ => hm x hx) hmD hh (by simp) hq
        have hDh := h0.dlt; have e : c0.data.regs regHp + desAlloc w (Ty.opt t) (some a) = c0.data.regs regHp + 1 + desAlloc w t a := by simp [desAlloc]; omega
        refine ⟨by rw [q1, e], by rw [q2, hsb]; simp; omega, ?_, fun x hx hout => by rw [e] at hout; exact q6 x hx hout,
          fun i i1 i2 i3 i4 i5 i6 i7 i8 => by rw [q7 i i1 i2 i3 i4 i5 i6 i7 i8, hr i i1 i5 i3 i7 i8]⟩
        show Repr w sEnc _ _ _ _ _ _; rw [q3, e]; dsimp only [Interface.Repr]
        exact ⟨by omega, le_rfl, by omega, Repr_lower_valFlat (Nat.le_succ _) t a hvf _ (by simpa using q4)⟩) le_rfl
    have dL := det_prefix (spec := spec) (Pre := PreA) (Q := QA) hE.left rfl (fun c1 ⟨c0, h0, e1⟩ => by
      obtain ⟨-, -, -, -, r1⟩ := optP_data ρ b c0 h0.one; have hf := h0.fit; simp only [desAlloc] at hf
      simp only [SafeAll, Safe, exec, RAMBinOp.eval, true_and, and_true]
      rw [e1, r1 regHp (by decide) (by decide) (by decide) (by decide), r1 rONE (by decide) (by decide) (by decide) (by decide), h0.one]
      exact fits_mono hf (by omega)) dC'
    have hI2 := det_ite_false (.eq rT rZ) (Pre := PreA) hbr hj (DetB.len_eq dL (by simp; omega)) (fun c _ ⟨c0, h0, e⟩ => by
      obtain ⟨-, -, t1, -, r1⟩ := optP_data ρ b c0 h0.one; have hb0 := h0.buf 0 (by simp)
      simp only [condHolds, decide_eq_false_iff_not]; rw [e, t1, r1 rZ (by decide) (by decide) (by decide) (by decide), h0.zero]; simp at hb0; omega) (fun _ _ h => h)
    have hN := det_prefix (spec := spec) (Q := DesPost w R (Ty.opt t) (some a) ρ b (1 :: ws')) hc'.left ho
      (fun _ h => optP_safe h (by simp)) (hI2.mono' (fun _ h => h) (fun _ _ _ hq c0 h0 e => desPost_data rfl (goto_data _ _) (hq c0 h0 e)) le_rfl)
    exact ⟨_, DetB.len_eq (hN.mono' (fun _ h => h) (fun _ _ _ h => h) (by simp [desTime, optP, dstCode_length]; omega))
      (by simp [desCode, optP, iteC]; omega)⟩

theorem sum_arm_valFlat {o : Nat} {ρ : List Bool} {b : Bool} {R : Nat} {t : Ty S} {v : t.denote}
    (t' : Ty S) (a : t'.denote) (ha : ValFlat t' a) (tag : Nat) (ws' : List Nat)
    (halloc : desAlloc w t v = 2 + desAlloc w t' a)
    (hrepr : ∀ (mem : Nat → Nat) (x hp : Nat), 0 < x → x + 2 ≤ hp → mem x = tag →
      Repr w sEnc x hp mem t' a (mem (x + 1)) → Repr w sEnc x hp mem t v x)
    {g : RAMCfg numRegs → RAMCfg numRegs}
    (dC : DetB (spec := spec) w M p o (desCode t' o (ρ ++ [b]) true).length
      (DesPre w R t' a (ρ ++ [b]) true ws') g (DesPost w R t' a (ρ ++ [b]) true ws') (desTime w t' a (ρ ++ [b]) true)) :
    DetB (spec := spec) w M p o (desCode t' o (ρ ++ [b]) true).length
      (fun c1 => ∃ c0, DesPre w R t v ρ b (tag :: ws') c0 ∧ c1.data = (execs (sumP ρ b) c0).data) g
      (fun c1 c' => ∀ c0, DesPre w R t v ρ b (tag :: ws') c0 →
        c1.data = (execs (sumP ρ b) c0).data → DesPost w R t v ρ b (tag :: ws') c0 c') (desTime w t' a (ρ ++ [b]) true) := by
  have mid : ∀ c0 c1 : RAMCfg numRegs, DesPre w R t v ρ b (tag :: ws') c0 → c1.data = (execs (sumP ρ b) c0).data →
      (∀ x, x ≠ dst c0.data.mem R ρ b → x ≠ c0.data.regs regHp → c1.data.mem x = c0.data.mem x) ∧
      c1.data.mem (dst c0.data.mem R ρ b) = c0.data.regs regHp ∧ c1.data.mem (c0.data.regs regHp) = tag ∧
      c1.data.regs regHp = c0.data.regs regHp + 2 ∧ c1.data.regs rSB = c0.data.regs rSB + 1 ∧
      (∀ i, i ≠ rX → i ≠ rD → i ≠ rT → i ≠ rN → i ≠ rSB → i ≠ regHp → c1.data.regs i = c0.data.regs i) := fun c0 c1 h0 e => by
    obtain ⟨m, -, hh, hs, hr⟩ := sumP_data ρ b c0 h0.one; rw [h0.hR] at m
    have hDh := h0.dlt; have hsb := h0.sb; have hdsb := h0.dsb; have hb0 := h0.buf 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hb0
    exact ⟨fun _ hx hx' => by rw [e, m, Function.update_of_ne hx', Function.update_of_ne hx],
      by rw [e, m, Function.update_of_ne (by omega), Function.update_self],
      by rw [e, m, Function.update_self, Function.update_of_ne (by simp at hdsb hsb; omega), hb0],
      by rw [e, hh], by rw [e, hs], fun i i1 i2 i3 i4 i5 i6 => by rw [e, hr i i1 i2 i3 i4 i5 i6]⟩
  refine dC.mono' (fun c1 ⟨c0, h0, e⟩ => by
    obtain ⟨hm, hmD, -, hh, hsb, hr⟩ := mid c0 c1 h0 e; have hf := h0.fit; rw [halloc] at hf
    exact child_pre h0 t' a true 1 ws' (by simp; omega) (fun i _ => by simp only [Nat.add_comm 1 i, List.getElem_cons_succ])
      (fun x hx hlt => hm x hx (by omega)) hmD
      (by rw [hr rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0.hR])
      (by rw [hr rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0.one])
      (by rw [hr rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0.zero])
      (by rw [hr rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0.wr])
      (by rw [hh]; simp) hsb (by rw [hh]; exact fits_mono hf (by omega)))
    (fun c1 _ _ hq c0 h0 e => by
      obtain ⟨hm, hmD, htag, hh, hsb, hr⟩ := mid c0 c1 h0 e; have hDh := h0.dlt
      obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := post_one h0 t' a true ws' 2 (fun x hx hout => hm x hx (by omega)) hmD hh (by simp) hq
      simp only [ite_true] at q4 q5
      have e2 : c0.data.regs regHp + desAlloc w t v = c0.data.regs regHp + 2 + desAlloc w t' a := by rw [halloc]; omega
      refine ⟨by rw [q1, e2], by rw [q2, hsb]; simp; omega, ?_, fun x hx hout => by rw [e2] at hout; exact q6 x hx hout,
        fun i i1 i2 i3 i4 i5 i6 i7 i8 => by rw [q7 i i1 i2 i3 i4 i5 i6 i7 i8, hr i i1 i5 i3 i6 i7 i8]⟩
      show Repr w sEnc _ _ _ _ _ _; rw [q3, e2]
      exact hrepr _ _ _ (by omega) (by omega) (by rw [q5 _ (by omega) (Or.inl (by omega)), htag]) (Repr_lower_valFlat (by omega) t' a ha _ q4)) le_rfl

theorem des_sum_valFlat (o : Nat) (ρ : List Bool) (b : Bool) (R : Nat) (t u : Ty S)
    (v : (Ty.sum t u).denote) (hvf : ValFlat (.sum t u) v) (ws : List Nat)
    (henc : (Ty.sum t u).LooseWordEnc w v ws) (hcode : BlockAt p o (desCode (.sum t u) o ρ b))
    (IHt : ∀ (a : t.denote) (ws' : List Nat) (o' : Nat), v = .inl a → ValFlat t a →
      t.LooseWordEnc w a ws' → BlockAt p o' (desCode t o' (ρ ++ [b]) true) →
      ∃ g, DetB (spec := spec) w M p o' (desCode t o' (ρ ++ [b]) true).length
        (DesPre w R t a (ρ ++ [b]) true ws') g (DesPost w R t a (ρ ++ [b]) true ws') (desTime w t a (ρ ++ [b]) true))
    (IHu : ∀ (a : u.denote) (ws' : List Nat) (o' : Nat), v = .inr a → ValFlat u a →
      u.LooseWordEnc w a ws' → BlockAt p o' (desCode u o' (ρ ++ [b]) true) →
      ∃ g, DetB (spec := spec) w M p o' (desCode u o' (ρ ++ [b]) true).length
        (DesPre w R u a (ρ ++ [b]) true ws') g (DesPost w R u a (ρ ++ [b]) true ws') (desTime w u a (ρ ++ [b]) true)) :
    ∃ g, DetB (spec := spec) w M p o (desCode (.sum t u) o ρ b).length
      (DesPre w R (.sum t u) v ρ b ws) g (DesPost w R (.sum t u) v ρ b ws) (desTime w (.sum t u) v ρ b) := by
  have hc' : BlockAt p o (sumP ρ b ++ iteC (.eq rT rZ) (o + (dstCode ρ b).length + 7)
      (fun o' => desCode u o' (ρ ++ [b]) true) (fun o' => desCode t o' (ρ ++ [b]) true)) := by
    have := hcode; simp only [desCode] at this; rwa [sumP, List.append_assoc]
  have ho : o + (sumP ρ b).length = o + (dstCode ρ b).length + 7 := by simp [sumP]; omega
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (ho ▸ hc'.right)
  cases v with
  | inl a =>
    obtain ⟨ws', rfl, henc'⟩ := henc; obtain ⟨_, dC⟩ := IHt a ws' _ rfl hvf henc' hT
    have hI2 := det_ite_true (.eq rT rZ)
      (Pre := fun c1 => ∃ c0, DesPre w R (Ty.sum t u) (.inl a) ρ b (0 :: ws') c0 ∧ c1.data = (execs (sumP ρ b) c0).data) hbr hj
      (sum_arm_valFlat (t := Ty.sum t u) (v := .inl a) t a hvf 0 ws' (by simp [desAlloc]) (fun _ _ _ h1 h2 h3 h4 => ⟨h1, le_rfl, h2, h3, h4⟩) dC)
      (fun _ _ ⟨c0, h0, e⟩ => by obtain ⟨t1, z1⟩ := sumP_tag ρ b c0 h0; simp only [condHolds, decide_eq_true_eq]; rw [e, t1, z1])
      (fun _ _ ⟨c0, h0, e⟩ => ⟨c0, h0, e⟩)
    have hN := det_prefix (spec := spec) (Q := DesPost w R (Ty.sum t u) (.inl a) ρ b (0 :: ws')) hc'.left ho
      (fun _ h => sumP_safe h (by simp) (by simp [desAlloc])) (hI2.mono' (fun _ h => h) (fun _ _ _ hq c0 h0 e => hq c0 h0 e) le_rfl)
    exact ⟨_, DetB.len_eq (hN.mono' (fun _ h => h) (fun _ _ _ h => h) (by simp [desTime, sumP, dstCode_length]; omega))
      (by simp [desCode, sumP, iteC]; omega)⟩
  | inr a =>
    obtain ⟨ws', rfl, henc'⟩ := henc; obtain ⟨_, dC⟩ := IHu a ws' _ rfl hvf henc' hE
    have hI2 := det_ite_false (.eq rT rZ)
      (Pre := fun c1 => ∃ c0, DesPre w R (Ty.sum t u) (.inr a) ρ b (1 :: ws') c0 ∧ c1.data = (execs (sumP ρ b) c0).data) hbr hj
      (sum_arm_valFlat (t := Ty.sum t u) (v := .inr a) u a hvf 1 ws' (by simp [desAlloc]) (fun _ _ _ h1 h2 h3 h4 => ⟨h1, le_rfl, h2, h3, h4⟩) dC)
      (fun _ _ ⟨c0, h0, e⟩ => by obtain ⟨t1, z1⟩ := sumP_tag ρ b c0 h0; simp only [condHolds, decide_eq_false_iff_not]; rw [e, t1, z1]; omega)
      (fun _ _ ⟨c0, h0, e⟩ => ⟨c0, h0, e⟩)
    have hN := det_prefix (spec := spec) (Q := DesPost w R (Ty.sum t u) (.inr a) ρ b (1 :: ws')) hc'.left ho
      (fun _ h => sumP_safe h (by simp) (by simp [desAlloc])) (hI2.mono' (fun _ h => h) (fun _ _ _ hq c0 h0 e => desPost_data rfl (goto_data _ _) (hq c0 h0 e)) le_rfl)
    exact ⟨_, DetB.len_eq (hN.mono' (fun _ h => h) (fun _ _ _ h => h) (by simp [desTime, sumP, dstCode_length]; omega))
      (by simp [desCode, sumP, iteC]; omega)⟩

theorem des_prod_valFlat (o : Nat) (ρ : List Bool) (b : Bool) (R : Nat) (t u : Ty S)
    (v : (Ty.prod t u).denote) (hvf : ValFlat (.prod t u) v) (ws : List Nat)
    (henc : (Ty.prod t u).LooseWordEnc w v ws) (hcode : BlockAt p o (desCode (.prod t u) o ρ b))
    (IHt : ∀ (ws' : List Nat) (o' : Nat), t.LooseWordEnc w v.1 ws' → BlockAt p o' (desCode t o' (ρ ++ [b]) false) →
      ∃ g, DetB (spec := spec) w M p o' (desCode t o' (ρ ++ [b]) false).length
        (DesPre w R t v.1 (ρ ++ [b]) false ws') g (DesPost w R t v.1 (ρ ++ [b]) false ws') (desTime w t v.1 (ρ ++ [b]) false))
    (IHu : ∀ (ws' : List Nat) (o' : Nat), u.LooseWordEnc w v.2 ws' → BlockAt p o' (desCode u o' (ρ ++ [b]) true) →
      ∃ g, DetB (spec := spec) w M p o' (desCode u o' (ρ ++ [b]) true).length
        (DesPre w R u v.2 (ρ ++ [b]) true ws') g (DesPost w R u v.2 (ρ ++ [b]) true ws') (desTime w u v.2 (ρ ++ [b]) true)) :
    ∃ g, DetB (spec := spec) w M p o (desCode (.prod t u) o ρ b).length
      (DesPre w R (.prod t u) v ρ b ws) g (DesPost w R (.prod t u) v ρ b ws) (desTime w (.prod t u) v ρ b) := by
  obtain ⟨w1, w2, rfl, he1, he2⟩ := henc
  set o1 := o + (dstCode ρ b).length + 3
  have hc' : BlockAt p o (prodP ρ b ++ (desCode t o1 (ρ ++ [b]) false ++ desCode u (o1 + (desCode t o1 (ρ ++ [b]) false).length) (ρ ++ [b]) true)) := by
    have := hcode; simp only [desCode] at this; rwa [prodP, List.append_assoc]
  have ho : o + (prodP ρ b).length = o1 := by simp [prodP, o1]; omega
  have hI := ho ▸ hc'.right
  obtain ⟨g1, d1⟩ := IHt w1 o1 he1 hI.left; obtain ⟨g2, d2⟩ := IHu w2 _ he2 hI.right
  let Pre0 : RAMCfg numRegs → Prop := DesPre w R (.prod t u) v ρ b (w1 ++ w2)
  have mid : ∀ c0 c1 : RAMCfg numRegs, Pre0 c0 → c1.data = (execs (prodP ρ b) c0).data →
      (∀ x, x ≠ dst c0.data.mem R ρ b → c1.data.mem x = c0.data.mem x) ∧
      c1.data.mem (dst c0.data.mem R ρ b) = c0.data.regs regHp ∧ c1.data.regs regHp = c0.data.regs regHp + 2 ∧
      (∀ i, i ≠ rX → i ≠ rD → i ≠ regHp → c1.data.regs i = c0.data.regs i) := fun c0 c1 h0 e => by
    obtain ⟨m, hh, hr⟩ := prodP_data ρ b c0 h0.one; rw [h0.hR] at m
    exact ⟨fun _ hx => by rw [e, m, Function.update_of_ne hx], by rw [e, m, Function.update_self], by rw [e, hh], fun i i1 i2 i3 => by rw [e, hr i i1 i2 i3]⟩
  have hfa : ∀ c0 : RAMCfg numRegs, Pre0 c0 → Fits w (c0.data.regs regHp + 2 + desAlloc w t v.1 + desAlloc w u v.2 + 2) := fun c0 h0 => by
    have hf := h0.fit; simp only [desAlloc] at hf; exact fits_mono hf (by omega)
  let PreA : RAMCfg numRegs → Prop := fun c1 => ∃ c0, Pre0 c0 ∧ c1.data = (execs (prodP ρ b) c0).data
  have after1 : ∀ c0 c1 c2 : RAMCfg numRegs, Pre0 c0 → c1.data = (execs (prodP ρ b) c0).data →
      DesPost w R t v.1 (ρ ++ [b]) false w1 c1 c2 →
      (∀ x, x ≠ dst c0.data.mem R ρ b → (x < c0.data.regs regHp ∨ c0.data.regs regHp + 2 + desAlloc w t v.1 ≤ x) → c2.data.mem x = c0.data.mem x) ∧
      c2.data.mem (dst c0.data.mem R ρ b) = c0.data.regs regHp ∧ c2.data.regs regHp = c0.data.regs regHp + (2 + desAlloc w t v.1) ∧
      c2.data.regs rSB = c0.data.regs rSB + w1.length ∧
      Repr w sEnc (c0.data.regs regHp + 2) (c0.data.regs regHp + 2 + desAlloc w t v.1) c2.data.mem t v.1 (c2.data.mem (c0.data.regs regHp)) ∧
      (∀ i, i ≠ rX → i ≠ rC → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ regHp → c2.data.regs i = c0.data.regs i) := fun c0 c1 c2 h0 e hq => by
    obtain ⟨hm, hmD, hh, hr⟩ := mid c0 c1 h0 e
    obtain ⟨q1, q2, q3, q4, -, q6, q7⟩ := post_one h0 t v.1 false w1 2 (fun x hx _ => hm x hx) hmD hh (by simp) hq
    exact ⟨q6, q3, by rw [q1]; omega, by rw [q2, hr rSB (by decide) (by decide) (by decide)], by simpa using q4,
      fun i i1 i2 i3 i4 i5 i6 i7 i8 => by rw [q7 i i1 i2 i3 i4 i5 i6 i7 i8, hr i i1 i5 i8]⟩
  have d1' := d1.mono' (Pre' := PreA) (Q' := fun c1 c2 => PreA c1 ∧ DesPost w R t v.1 (ρ ++ [b]) false w1 c1 c2)
    (fun c1 ⟨c0, h0, e⟩ => by
      obtain ⟨hm, hmD, hh, hr⟩ := mid c0 c1 h0 e
      exact child_pre h0 t v.1 false 0 w1 (by simp) (fun i _ => by simp only [Nat.zero_add]; rw [List.getElem_append_left])
        (fun x hx _ => hm x hx) hmD (by rw [hr rR (by decide) (by decide) (by decide), h0.hR])
        (by rw [hr rONE (by decide) (by decide) (by decide), h0.one]) (by rw [hr rZ (by decide) (by decide) (by decide), h0.zero])
        (by rw [hr rWR (by decide) (by decide) (by decide), h0.wr]) (by rw [hh]; simp)
        (by rw [hr rSB (by decide) (by decide) (by decide)]; simp) (by rw [hh]; exact fits_mono (hfa c0 h0) (by omega)))
    (fun _ _ h hq => ⟨h, hq⟩) le_rfl
  have d12 := Computational.Proofs.WordRAM.Compile.MacroExtDet.det_seq d1' d2
    (fun c1 _ _ ⟨⟨c0, h0, e⟩, hq⟩ => by
      obtain ⟨hm, hmD, hh, hsb, -, hr⟩ := after1 c0 c1 _ h0 e hq
      exact child_pre h0 u v.2 true w1.length w2 (by simp) (fun i _ => by rw [List.getElem_append_right (by omega)]; congr 1; omega)
        (fun x hx hlt => hm x hx (Or.inl hlt)) hmD
        (by rw [hr rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0.hR])
        (by rw [hr rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0.one])
        (by rw [hr rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0.zero])
        (by rw [hr rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0.wr])
        (by rw [hh]; simp; omega) hsb (by rw [hh]; exact fits_mono (hfa c0 h0) (by omega)))
  have dB := d12.mono' (Pre' := PreA) (Q' := fun c1 c' => ∀ c0, Pre0 c0 → c1.data = (execs (prodP ρ b) c0).data →
      DesPost w R (.prod t u) v ρ b (w1 ++ w2) c0 c') (fun _ h => h)
    (fun c1 _ _ ⟨⟨_, hq1⟩, hq2⟩ c0 h0 e => by
      set c2 := g1 c1; obtain ⟨hm, hmD, hh, hsb, hr1, hr⟩ := after1 c0 c1 c2 h0 e hq1; have hDh := h0.dlt
      obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := post_one (c1 := c2) h0 u v.2 true w2 (2 + desAlloc w t v.1) (fun x hx hout => hm x hx (by omega)) hmD hh (by simp only [ite_true]; omega) hq2
      simp only [ite_true] at q4 q5; set h := c0.data.regs regHp
      have e2 : h + desAlloc w (.prod t u) v = h + (2 + desAlloc w t v.1) + desAlloc w u v.2 := by simp [desAlloc]; omega
      refine ⟨by rw [q1, e2], by rw [q2, hsb]; simp; omega, ?_, fun x hx hout => by rw [e2] at hout; exact q6 x hx hout,
        fun i i1 i2 i3 i4 i5 i6 i7 i8 => by rw [q7 i i1 i2 i3 i4 i5 i6 i7 i8, hr i i1 i2 i3 i4 i5 i6 i7 i8]⟩
      show Repr w sEnc _ _ _ _ _ _; rw [q3, e2]; dsimp only [Interface.Repr]
      have r1 := Repr_stable w sEnc (mem' := (g2 c2).data.mem) (fun x _ _ => q5 x (by omega) (Or.inl (by omega))) t v.1 _ hr1
      rw [q5 h (by omega) (Or.inl (by omega))]
      exact ⟨by omega, le_rfl, by omega, Repr_lower_valFlat (Nat.le_add_right h 2) t v.1 hvf.1 _ (Repr_mono w sEnc _ (by omega) t v.1 _ r1),
        Repr_lower_valFlat (by omega) u v.2 hvf.2 _ q4⟩) le_rfl
  have hN := det_prefix (spec := spec) (Q := DesPost w R (.prod t u) v ρ b (w1 ++ w2)) hc'.left ho (fun _ h => prodP_safe h (by simp only [desAlloc]; omega)) dB
  exact ⟨_, DetB.len_eq (hN.mono' (fun _ h => h) (fun _ _ _ h => h) (by simp [desTime, prodP, dstCode_length]; omega)) (by simp [desCode, prodP, o1]; omega)⟩

theorem des_det_valFlat (hw : 0 < w) :
    ∀ (t : Ty S) (o : Nat) (ρ : List Bool) (b : Bool) (R : Nat) (v : t.denote) (ws : List Nat),
      ValFlat t v → ValFitsW w sEnc t v → t.LooseWordEnc w v ws → BlockAt p o (desCode t o ρ b) →
      ∃ g, DetB (spec := spec) w M p o (desCode t o ρ b).length (DesPre w R t v ρ b ws) g (DesPost w R t v ρ b ws) (desTime w t v ρ b)
  | .unit, o, ρ, b, R, v, ws, _, _, he, hc => des_unit o ρ b R v ws he hc
  | .bool, o, ρ, b, R, v, ws, _, _, he, hc => des_bool o ρ b R v ws he hc
  | .nat, o, ρ, b, R, v, ws, _, hv, he, hc => des_nat hw o ρ b R v ws he hv hc
  | .base bs, o, ρ, b, R, v, ws, _, hv, he, hc => des_base hw o ρ b R bs v ws he hv hc
  | .opt t, o, ρ, b, R, v, ws, hvf, hv, he, hc =>
      des_opt_valFlat o ρ b R t v hvf ws he hc (fun a ws' o' e hvf' he' hc' => by subst e; exact des_det_valFlat hw t o' _ _ R a ws' hvf' hv he' hc')
  | .sum t u, o, ρ, b, R, v, ws, hvf, hv, he, hc =>
      des_sum_valFlat o ρ b R t u v hvf ws he hc
        (fun a ws' o' e hvf' he' hc' => by subst e; exact des_det_valFlat hw t o' _ _ R a ws' hvf' hv he' hc')
        (fun a ws' o' e hvf' he' hc' => by subst e; exact des_det_valFlat hw u o' _ _ R a ws' hvf' hv he' hc')
  | .prod t u, o, ρ, b, R, v, ws, hvf, hv, he, hc =>
      des_prod_valFlat o ρ b R t u v hvf ws he hc
        (fun ws' o' he' hc' => des_det_valFlat hw t o' _ _ R v.1 ws' hvf.1 hv.1 he' hc')
        (fun ws' o' he' hc' => des_det_valFlat hw u o' _ _ R v.2 ws' hvf.2 hv.2 he' hc')
  | .list _, _, _, _, _, _, _, hvf, _, _, _ | .tbl _, _, _, _, _, _, _, hvf, _, _, _ => hvf.elim

end DesValFlat

structure DesIP {S : Sig} [SigCodec S] (w : Nat) (t : Ty S) (P : t.denote → Prop) where
  code : Nat → List (RAMInstr numRegs)
  len : Nat
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  alloc : t.denote → Nat
  time : t.denote → Nat
  ok : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o : Nat) (v : t.denote) (ws : List Nat),
    P v → ValFitsW w sEnc t v → t.LooseWordEnc w v ws → BlockAt p o (code o) →
    ∃ g, DetB (spec := spec) w M p o len (DesIPre w ws (alloc v)) g (DesIPost w t v ws (alloc v)) (time v)

@[expose] def DesI.toDesIP {S : Sig} [SigCodec S] {w : Nat} {t : Ty S} (D : DesI w t) : DesIP w t (fun _ => True) where
  code := D.code; len := D.len; code_length := D.code_length; qfree := D.qfree; alloc := D.alloc; time := D.time
  ok M p o v ws _ hv he hc := D.ok M p o v ws hv he hc

@[expose, reducible] def desValFlat {S : Sig} [SigCodec S] (w : Nat) (hw : 0 < w) (t : Ty S) : DesIP w t (ValFlat t) where
  code o := desCode t o [] false; len := desSz t [] false; code_length o := desCode_length t o [] false
  qfree o := qfree_desCode t o [] false; alloc := desAlloc w t; time v := desTime w t v [] false
  ok {ι spec _ _} M p o v ws hvf hv he hc := by
    refine det_param (spec := spec) (DesIPre w ws (desAlloc w t v)) (fun c => c.data.regs rR)
      (fun R c => c.data.regs rR = R ∧ DesIPre w ws (desAlloc w t v) c) (DesIPost w t v ws (desAlloc w t v)) (fun _ h => ⟨rfl, h⟩) fun R => ?_
    obtain ⟨g, hg⟩ := des_det_valFlat (spec := spec) (M := M) (p := p) hw t o [] false R v ws hvf hv he hc
    have hd : ∀ (mem : Nat → Nat), dst mem R [] false = R := fun _ => by simp [dst, navFrom]
    refine ⟨g, DetB.len_eq (hg.mono' (fun c ⟨e, h1, h0, hwr, hlt, hsb, hds, hbuf, hfit⟩ =>
      { hR := e, one := h1, zero := h0, wr := hwr, nav := trivial, dlt := by rw [hd, ← e]; exact hlt,
        sb := hsb, dsb := by rw [hd, ← e]; exact hds, buf := hbuf, fit := hfit })
      (fun _ _ _ ⟨q1, q2, q3, q4, q5⟩ e => by
        simp only [hd] at q3 q4; subst e
        refine ⟨q1, q5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), q2,
          fun _ hle => Repr_lower_valFlat hle t v hvf _ q3, q4, fun i hi hh => q5 i ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh⟩ <;>
          (rintro rfl; exact hi (by decide))) le_rfl) (desCode_length t o [] false)⟩

theorem desAlloc_le_wordEnc {S : Sig} [SigCodec S] {w : Nat} (hw : 0 < w) :
    ∀ (t : Ty S) (v : t.denote), desAlloc w t v ≤ 2 * tyNodes t + (t.wordEnc w v).length
  | .base _, _ => by simp [desAlloc, tyNodes, sEnc, ReductionDsl.Ty.wordEnc, DslWordCodecProofs.packBits_length hw]; omega
  | .unit, _ | .bool, _ | .nat, _ | .list _, _ | .tbl _, _ | .opt _, none => by simp [desAlloc, tyNodes]
  | .opt t, some a => by have := desAlloc_le_wordEnc hw t a; simp only [desAlloc, tyNodes, ReductionDsl.Ty.wordEnc, List.length_cons] at this ⊢; omega
  | .prod t u, v => by have := desAlloc_le_wordEnc hw t v.1; have := desAlloc_le_wordEnc hw u v.2; simp only [desAlloc, tyNodes, ReductionDsl.Ty.wordEnc, List.length_append] at *; omega
  | .sum t _, .inl a => by have := desAlloc_le_wordEnc hw t a; simp only [desAlloc, tyNodes, ReductionDsl.Ty.wordEnc, List.length_cons] at this ⊢; omega
  | .sum _ u, .inr b => by have := desAlloc_le_wordEnc hw u b; simp only [desAlloc, tyNodes, ReductionDsl.Ty.wordEnc, List.length_cons] at this ⊢; omega

/-! ## 3. `SerI` → `SerFOK` wrappers -/

@[expose] def SerKeep (i : Fin numRegs) : Prop := i = regFp ∨ i = regSt ∨ i = regOut
@[expose] def DesKeep (i : Fin numRegs) : Prop := i = regFp ∨ i = regSt ∨ i = regOut ∨ i = regQ

@[expose] def serWrapPro (w : Nat) : List (RAMInstr numRegs) :=
  [.const rONE 1, .const rZ 0, .const rWR w, .copy rR regX, .copy rSB regHp, .copy regQ regC]

@[expose] def serWrapTagPro (w tag : Nat) : List (RAMInstr numRegs) :=
  [.const rONE 1, .const rZ 0, .const rWR w, .copy rR regX, .copy rSB regHp, .copy regQ regC,
   .const rT tag, .store regC rT, .bin .add regC regC rONE]

@[expose] def serWrapEpi : List (RAMInstr numRegs) := [.bin .sub regQ regC regQ, .bin .mul regQ regQ rWR]

@[expose] def serWrapCode (w : Nat) (code : Nat → List (RAMInstr numRegs)) (o : Nat) : List (RAMInstr numRegs) :=
  serWrapPro w ++ code (o + 6) ++ serWrapEpi

@[expose] def serWrapTagCode (w tag : Nat) (code : Nat → List (RAMInstr numRegs)) (o : Nat) : List (RAMInstr numRegs) :=
  serWrapTagPro w tag ++ code (o + 9) ++ serWrapEpi

theorem serWrapTagCode_length {w tag len : Nat} {code : Nat → List (RAMInstr numRegs)}
    (hl : ∀ o, (code o).length = len) (o : Nat) : (serWrapTagCode w tag code o).length = len + 11 := by
  simp [serWrapTagCode, serWrapTagPro, serWrapEpi, hl]

theorem writeWords_update_cons (mem : Nat → Nat) (c0 tag : Nat) (ws : List Nat) :
    writeWords (Function.update mem c0 tag) (c0 + 1) ws = writeWords mem c0 (tag :: ws) := by
  funext i; simp only [writeWords, List.length_cons, Function.update_apply]
  by_cases h1 : c0 + 1 ≤ i ∧ i < c0 + 1 + ws.length
  · rw [ite_eq_left h1, ite_eq_left (⟨by omega, by omega⟩ : c0 ≤ i ∧ i < c0 + (ws.length + 1)), show i - c0 = (i - (c0 + 1)) + 1 by omega]; rfl
  · by_cases heq : i = c0
    · subst heq; simp
    · simp only [h1, ite_false]; split_ifs <;> omega

@[expose] def serWrapTime {S : Sig} [SigCodec S] (w : Nat) {t : Ty S} (S0 : SerI w t) (v : t.denote) : Nat :=
  S0.words v * w + S0.time v + 8

@[expose] def serWrapTagTime {S : Sig} [SigCodec S] (w : Nat) {t : Ty S} (S0 : SerI w t) (v : t.denote) : Nat :=
  (1 + S0.words v) * w + S0.time v + 11

@[expose] def SerWrapOut {S : Sig} [SigCodec S] (w : Nat) {t : Ty S} (S0 : SerI w t)
    (n : Nat) (ws : List Nat) (v : t.denote) : Prop :=
  t.LooseWordEnc w v ws ∧ ws.length = S0.words v ∧ n = ws.length * w ∧ ValFitsW w sEnc t v

@[expose] def SerWrapTagOut {S : Sig} [SigCodec S] (w tag : Nat) {t : Ty S} (S0 : SerI w t)
    (n : Nat) (wsFull : List Nat) (v : t.denote) : Prop :=
  ∃ ws, wsFull = tag :: ws ∧ t.LooseWordEnc w v ws ∧ ws.length = S0.words v ∧ n = wsFull.length * w ∧ ValFitsW w sEnc t v

theorem serWrapPro_exec (w : Nat) (c : RAMCfg numRegs) :
    let c1 := execs (serWrapPro w) c
    c1.data.mem = c.data.mem ∧ c1.data.regs rONE = 1 ∧ c1.data.regs rZ = 0 ∧ c1.data.regs rWR = w ∧
    c1.data.regs rR = c.data.regs regX ∧ c1.data.regs rSB = c.data.regs regHp ∧ c1.data.regs regQ = c.data.regs regC ∧
    c1.data.regs regC = c.data.regs regC ∧ c1.data.regs regHp = c.data.regs regHp ∧ c1.data.regs regFp = c.data.regs regFp ∧
    c1.data.regs regSt = c.data.regs regSt ∧ c1.data.regs regOut = c.data.regs regOut ∧ c1.queries = c.queries := by
  simp (config := {decide := true}) [serWrapPro, execs_cons, execs_nil, exec, RAMData.set]

theorem serWrapTagPro_exec (w tag : Nat) (c : RAMCfg numRegs) :
    let c1 := execs (serWrapTagPro w tag) c
    c1.data.mem = Function.update c.data.mem (c.data.regs regC) tag ∧ c1.data.regs rONE = 1 ∧ c1.data.regs rZ = 0 ∧
    c1.data.regs rWR = w ∧ c1.data.regs rR = c.data.regs regX ∧ c1.data.regs rSB = c.data.regs regHp ∧
    c1.data.regs regQ = c.data.regs regC ∧ c1.data.regs regC = c.data.regs regC + 1 ∧ c1.data.regs regHp = c.data.regs regHp ∧
    c1.data.regs regFp = c.data.regs regFp ∧ c1.data.regs regSt = c.data.regs regSt ∧ c1.data.regs regOut = c.data.regs regOut ∧
    c1.queries = c.queries := by
  simp (config := {decide := true}) [serWrapTagPro, execs_cons, execs_nil, exec, RAMData.set, RAMBinOp.eval]

theorem serWrapEpi_exec (c : RAMCfg numRegs) :
    let c' := execs serWrapEpi c
    c'.data.mem = c.data.mem ∧ c'.data.regs regQ = (c.data.regs regC - c.data.regs regQ) * c.data.regs rWR ∧
    c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regHp = c.data.regs regHp ∧ c'.data.regs regFp = c.data.regs regFp ∧
    c'.data.regs regSt = c.data.regs regSt ∧ c'.data.regs regOut = c.data.regs regOut ∧ c'.queries = c.queries := by
  simp (config := {decide := true}) [serWrapEpi, execs_cons, execs_nil, exec, RAMData.set, RAMBinOp.eval]

section SerFOK

variable {S : Sig} [SigCodec S] {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

theorem SerI.toSerWrap_gen {w lPro dW : Nat} (hw : 0 < w)
    (pro : List (RAMInstr numRegs)) (hlPro : pro.length = lPro)
    {t : Ty S} (S0 : SerI w t) (hstk : S0.stk = 0)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat)
    (hblk : BlockAt p o (pro ++ S0.code (o + lPro) ++ serWrapEpi))
    (hS tS : t.denote → Nat) (Out : Nat → List Nat → t.denote → Prop)
    (hhS : ∀ v, (dW + S0.words v) * w ≤ hS v) (htS : ∀ v, S0.time v + lPro + 2 ≤ tS v)
    (hSafe : ∀ v c, Repr w sEnc hb (c.data.regs regHp) c.data.mem t v (c.data.regs regX) →
      c.data.regs regHp ≤ c.data.regs regC → Fits w (c.data.regs regC + hS v) → SafeAll w pro c)
    (hExec : ∀ v c, Repr w sEnc hb (c.data.regs regHp) c.data.mem t v (c.data.regs regX) →
      c.data.regs regHp ≤ c.data.regs regC →
      let c1 := execs pro c
      Repr w sEnc hb (c1.data.regs regHp) c1.data.mem t v (c1.data.regs rR) ∧
      c1.data.regs rONE = 1 ∧ c1.data.regs rZ = 0 ∧ c1.data.regs rWR = w ∧
      c1.data.regs rSB = c.data.regs regHp ∧ c1.data.regs regQ = c.data.regs regC ∧
      c1.data.regs regC = c.data.regs regC + dW ∧ c1.data.regs regHp = c.data.regs regHp ∧
      c1.data.regs regFp = c.data.regs regFp ∧ c1.data.regs regSt = c.data.regs regSt ∧
      c1.data.regs regOut = c.data.regs regOut ∧ c1.queries = c.queries)
    (hOut : ∀ v c ws, Repr w sEnc hb (c.data.regs regHp) c.data.mem t v (c.data.regs regX) →
      t.LooseWordEnc w v ws → ws.length = S0.words v →
      ∃ wsFull, Out ((dW + S0.words v) * w) wsFull v ∧ wsFull.length = dW + S0.words v ∧
        writeWords (execs pro c).data.mem (c.data.regs regC + dW) ws = writeWords c.data.mem (c.data.regs regC) wsFull) :
    ∀ v : t.denote, ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o (S0.len + (lPro + 2))
        (fun c => Repr w sEnc hb (c.data.regs regHp) c.data.mem t v (c.data.regs regX) ∧
          c.data.regs regHp ≤ c.data.regs regC ∧ Fits w (c.data.regs regC + hS v))
        (SerFPost regC regQ SerKeep (hS v) Out v) (tS v) (fun c => pure (some (g c))) := by
  intro v
  have hrC : rC = regC := rfl; have hmul := Nat.le_mul_of_pos_right (dW + S0.words v) hw
  have hhSv := hhS v; have htSv := htS v; simp only [List.append_assoc] at hblk
  have hBody : BlockAt p (o + lPro) (S0.code (o + lPro)) := blockAt_cast _ hblk.right.left (by rw [hlPro])
  have hEpi : BlockAt p (o + (lPro + S0.len)) serWrapEpi := blockAt_cast _ hblk.right.right (by rw [hlPro, S0.code_length]; omega)
  obtain ⟨gS, hSB⟩ := S0.ok (spec := spec) M p (o + lPro) hb v hBody
  have hNQ := noQ_of_block hBody (S0.qfree (o + lPro)); rw [S0.code_length] at hNQ
  have hSBq : BlockSpec (spec := spec) w M p (o + lPro) S0.len (SerIPre w hb t v S0.stk (S0.words v))
      (fun c c' => c' = gS c ∧ SerIPost w t v S0.stk (S0.words v) c c' ∧ c'.queries = c.queries) (S0.time v) (fun c => pure (some (gS c))) :=
    hSB.mono' (fun _ h => h) (fun c hpc hpre h2 => ⟨h2, DetB.queries hSB hNQ hpc hpre⟩) le_rfl
  have h1 := block_mono (straight_spec (spec := spec) w M p pro o hblk.left)
    (Pre' := fun c => Repr w sEnc hb (c.data.regs regHp) c.data.mem t v (c.data.regs regX) ∧ c.data.regs regHp ≤ c.data.regs regC ∧ Fits w (c.data.regs regC + hS v))
    (Post' := fun c c1 => c1 = execs pro c ∧ (Repr w sEnc hb (c.data.regs regHp) c.data.mem t v (c.data.regs regX) ∧ c.data.regs regHp ≤ c.data.regs regC ∧ Fits w (c.data.regs regC + hS v)))
    (fun c _ ⟨hR, hcur, hF⟩ => hSafe v c hR hcur hF) (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl
  rw [hlPro] at h1
  have h12 := det_seq h1 hSBq fun c _ _ _ ⟨_, hR, hcur, hF⟩ => by
    obtain ⟨hR1, h1', h0', hwr, hsb, -, hC, hhp, -, -, -, -⟩ := hExec v c hR hcur
    exact ⟨h1', h0', hwr, by rw [hhp, hsb], by rw [hsb, hstk, hrC, hC]; omega, hR1, by rw [hrC, hC]; exact Phase.fits_mono (by omega) hF⟩
  have h123 := det_seq h12 (straight_spec (spec := spec) w M p serWrapEpi (o + (lPro + S0.len)) hEpi) fun c _ _ _ h => by
    obtain ⟨⟨-, hR, hcur, hF⟩, -, -, ⟨ws, -, hwsl, -, hC2, -, hK2⟩, -⟩ := h; rw [hrC] at hC2
    obtain ⟨-, -, -, hwr1, -, hQ1, hC1, -, -, -, -, -⟩ := hExec v c hR hcur
    have hQ2 : (gS (execs pro c)).data.regs regQ = c.data.regs regC := by rw [hK2 regQ (by decide), hQ1]
    have hWR2 : (gS (execs pro c)).data.regs rWR = w := by rw [hK2 rWR (by decide), hwr1]
    have hd : (gS (execs pro c)).data.regs regC - (gS (execs pro c)).data.regs regQ = dW + S0.words v := by rw [hC2, hC1, hQ2]; omega
    have hsub := Phase.fits_mono (by omega : dW + S0.words v ≤ c.data.regs regC + hS v) hF
    have hmulF := Phase.fits_mono (by omega : (dW + S0.words v) * w ≤ c.data.regs regC + hS v) hF
    simp (config := {decide := true}) only [serWrapEpi, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
      Function.update_apply, hd, hWR2, hsub, hmulF, ite_true, ite_false, and_self]
  rw [show lPro + S0.len + serWrapEpi.length = S0.len + (lPro + 2) by simp [serWrapEpi]; omega] at h123
  refine ⟨_, block_mono h123 (fun _ _ h => h) ?_ (by simp [serWrapEpi]; omega)⟩
  rintro c c' - ⟨hR, hcur, -⟩ - ⟨⟨⟨-, -⟩, -, -, ⟨ws, hl, hwsl, hm2, hC2, -, hK2⟩, hq2⟩, rfl, -⟩
  rw [hrC] at hC2 hm2
  obtain ⟨-, -, -, hwr1, -, hQ1, hC1, hhp1, hfp1, hst1, hout1, hq1⟩ := hExec v c hR hcur
  obtain ⟨hm3, hQ3, hC3, hhp3, hfp3, hst3, hout3, hq3⟩ := serWrapEpi_exec (gS (execs pro c))
  have hQ2 : (gS (execs pro c)).data.regs regQ = c.data.regs regC := by rw [hK2 regQ (by decide), hQ1]
  have hWR2 : (gS (execs pro c)).data.regs rWR = w := by rw [hK2 rWR (by decide), hwr1]
  obtain ⟨wsFull, hOutV, hFullLen, hMemEq⟩ := hOut v c ws hR hl hwsl
  refine ⟨wsFull, by rwa [show (execs serWrapEpi (gS (execs pro c))).data.regs regQ = (dW + S0.words v) * w by rw [hQ3, hC2, hC1, hQ2, hWR2]; congr 1; omega],
    by omega, by rw [hm3, ← hMemEq]; funext a; rw [hm2 a (by rw [hstk]; omega), hC1], by rw [hC3, hC2, hC1, hFullLen]; omega,
    by rw [hhp3, hK2 regHp (by decide), hhp1], by rw [hq3, hq2, hq1], ?_⟩
  rintro i (rfl | rfl | rfl)
  · rw [hfp3, hK2 regFp (by decide), hfp1]
  · rw [hst3, hK2 regSt (by decide), hst1]
  · rw [hout3, hK2 regOut (by decide), hout1]

theorem SerI.toSerFOK {w : Nat} (hw : 0 < w) {t : Ty S} (S0 : SerI w t) (hstk : S0.stk = 0)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat) (hblk : BlockAt p o (serWrapCode w S0.code o)) :
    SerFOK (spec := spec) w M sEnc p o (S0.len + 8) hb regX regC regQ SerKeep t (serWrapTime w S0) (SerWrapOut w S0) :=
  SerI.toSerWrap_gen (lPro := 6) (dW := 0) hw (serWrapPro w) rfl S0 hstk M p o hb hblk
    (serWrapTime w S0) (serWrapTime w S0) (SerWrapOut w S0)
    (fun _ => by simp only [serWrapTime, Nat.zero_add]; omega) (fun _ => by dsimp only [serWrapTime]; omega)
    (fun _ _ _ _ hF => by
      have hfw : Fits w w := Nat.lt_two_pow_self
      have hf1 : Fits w 1 := Phase.fits_mono (by dsimp only [serWrapTime]; omega) hF
      simp [serWrapPro, SafeAll, Safe, hf1, Phase.fits_mono (Nat.zero_le 1) hf1, hfw])
    (fun _ c hR _ => by
      obtain ⟨hm, h1', h0', hwr, hR', hsb, hQ, hC, hhp, hfp, hst, hout, hq⟩ := serWrapPro_exec w c
      exact ⟨by rw [hm, hhp, hR']; exact hR, h1', h0', hwr, hsb, hQ, hC, hhp, hfp, hst, hout, hq⟩)
    (fun _ c ws hR hl hwsl => ⟨ws, ⟨hl, hwsl, by rw [hwsl]; simp, Repr_valFitsW w sEnc hb _ _ t _ _ hR⟩,
      by omega, by rw [(serWrapPro_exec w c).1]; simp⟩)

theorem SerI.toSerFHOK_tag_gen {w tag : Nat} (hw : 0 < w) (htag : Fits w tag) {t : Ty S}
    (S0 : SerI w t) (hstk : S0.stk = 0) (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat)
    (hblk : BlockAt p o (serWrapTagCode w tag S0.code o))
    (hS tS : t.denote → Nat) (hhS : ∀ v, (1 + S0.words v) * w ≤ hS v) (htS : ∀ v, S0.time v + 11 ≤ tS v) :
    ∀ v : t.denote, ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o (S0.len + 11)
        (fun c => Repr w sEnc hb (c.data.regs regHp) c.data.mem t v (c.data.regs regX) ∧
          c.data.regs regHp ≤ c.data.regs regC ∧ Fits w (c.data.regs regC + hS v))
        (SerFPost regC regQ SerKeep (hS v) (SerWrapTagOut w tag S0) v) (tS v) (fun c => pure (some (g c))) :=
  SerI.toSerWrap_gen (lPro := 9) (dW := 1) hw (serWrapTagPro w tag) rfl S0 hstk M p o hb hblk
    hS tS (SerWrapTagOut w tag S0) hhS (fun v => by have := htS v; omega)
    (fun v c _ _ hF => by
      have hh := hhS v; have hmul := Nat.le_mul_of_pos_right (1 + S0.words v) hw
      have hfw : Fits w w := Nat.lt_two_pow_self
      have hf1 : Fits w 1 := Phase.fits_mono (by omega) hF
      simp (config := {decide := true}) [serWrapTagPro, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
        hf1, Phase.fits_mono (Nat.zero_le 1) hf1, hfw, htag, Phase.fits_mono (by omega : c.data.regs regC + 1 ≤ c.data.regs regC + hS v) hF])
    (fun _ c hR hcur => by
      obtain ⟨hm, h1', h0', hwr, hR', hsb, hQ, hC, hhp, hfp, hst, hout, hq⟩ := serWrapTagPro_exec w tag c
      exact ⟨by rw [hm, hhp, hR']; exact Repr_stable w sEnc (fun _ _ _ => Function.update_of_ne (by omega) tag c.data.mem) t _ _ hR,
        h1', h0', hwr, hsb, hQ, hC, hhp, hfp, hst, hout, hq⟩)
    (fun _ c ws hR hl hwsl => ⟨tag :: ws,
      ⟨ws, rfl, hl, hwsl, by simp [hwsl, Nat.add_comm], Repr_valFitsW w sEnc hb _ _ t _ _ hR⟩,
      by simp [hwsl, Nat.add_comm], by rw [(serWrapTagPro_exec w tag c).1, writeWords_update_cons]⟩)

theorem SerI.toSerFOK_tag {w tag : Nat} (hw : 0 < w) (htag : Fits w tag) {t : Ty S}
    (S0 : SerI w t) (hstk : S0.stk = 0) (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat)
    (hblk : BlockAt p o (serWrapTagCode w tag S0.code o)) :
    SerFOK (spec := spec) w M sEnc p o (S0.len + 11) hb regX regC regQ SerKeep t (serWrapTagTime w S0) (SerWrapTagOut w tag S0) :=
  SerI.toSerFHOK_tag_gen hw htag S0 hstk M p o hb hblk (serWrapTagTime w S0) (serWrapTagTime w S0)
    (fun _ => by dsimp only [serWrapTagTime]; omega) (fun _ => by dsimp only [serWrapTagTime]; omega)

end SerFOK

/-! ## 4. `DesIP` / `DesI` → `Codec.DesFOK` wrappers -/

@[expose] def desWrapPro (w : Nat) : List (RAMInstr numRegs) :=
  [.const rONE 1, .const rZ 0, .const rWR w, .copy rSB regC, .copy rR regHp, .bin .add regHp regHp rONE]

@[expose] def desWrapEpi : List (RAMInstr numRegs) := [.load regX rR]

@[expose] def desWrapCode (w : Nat) (code : Nat → List (RAMInstr numRegs)) (o : Nat) : List (RAMInstr numRegs) :=
  desWrapPro w ++ code (o + 6) ++ desWrapEpi

theorem desWrapCode_length {w len : Nat} {code : Nat → List (RAMInstr numRegs)}
    (hl : ∀ o, (code o).length = len) (o : Nat) : (desWrapCode w code o).length = len + 7 := by
  simp [desWrapCode, desWrapPro, desWrapEpi, hl]

theorem desWrapPro_exec (w : Nat) (c : RAMCfg numRegs) :
    let c1 := execs (desWrapPro w) c
    c1.data.mem = c.data.mem ∧ c1.data.regs rONE = 1 ∧ c1.data.regs rZ = 0 ∧ c1.data.regs rWR = w ∧
    c1.data.regs rSB = c.data.regs regC ∧ c1.data.regs rR = c.data.regs regHp ∧ c1.data.regs regHp = c.data.regs regHp + 1 ∧
    c1.data.regs regFp = c.data.regs regFp ∧ c1.data.regs regSt = c.data.regs regSt ∧ c1.data.regs regOut = c.data.regs regOut ∧
    c1.data.regs regQ = c.data.regs regQ ∧ c1.queries = c.queries := by
  simp (config := {decide := true}) [desWrapPro, execs_cons, execs_nil, exec, RAMData.set, RAMBinOp.eval]

theorem desWrapEpi_exec (c : RAMCfg numRegs) :
    let c' := execs desWrapEpi c
    c'.data.mem = c.data.mem ∧ c'.data.regs regX = c.data.mem (c.data.regs rR) ∧ c'.data.regs regHp = c.data.regs regHp ∧
    c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regSt = c.data.regs regSt ∧ c'.data.regs regOut = c.data.regs regOut ∧
    c'.data.regs regQ = c.data.regs regQ ∧ c'.queries = c.queries := by
  simp (config := {decide := true}) [desWrapEpi, execs_cons, execs_nil, exec, RAMData.set]

section DesFOK

variable {S : Sig} [SigCodec S] {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

theorem DesIP.toDesFOK {w : Nat} {t : Ty S} {P : t.denote → Prop} (D0 : DesIP w t P)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat) (hblk : BlockAt p o (desWrapCode w D0.code o))
    (tD : Nat → Nat) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v → P v ∧ ValFitsW w sEnc t v ∧ t.LooseWordEnc w v (packBits w bs) ∧
      D0.alloc v + 3 ≤ tD bs.length ∧ D0.time v + 7 ≤ tD bs.length) :
    DesFOK (spec := spec) w M sEnc p o (D0.len + 7) hb regC regT regX DesKeep t tD In := by
  intro bs v hin; obtain ⟨hPv, hvf, hl, halloc, htime⟩ := hIn bs v hin
  simp only [desWrapCode, List.append_assoc] at hblk
  have hBody : BlockAt p (o + 6) (D0.code (o + 6)) := blockAt_cast _ hblk.right.left (by simp [desWrapPro])
  have hEpi : BlockAt p (o + (6 + D0.len)) desWrapEpi := blockAt_cast _ hblk.right.right (by simp [desWrapPro, D0.code_length]; omega)
  obtain ⟨gD, hDB⟩ := D0.ok (spec := spec) M p (o + 6) v (packBits w bs) hPv hvf hl hBody
  have hNQ := noQ_of_block hBody (D0.qfree (o + 6)); rw [D0.code_length] at hNQ
  have hDBq : BlockSpec (spec := spec) w M p (o + 6) D0.len (DesIPre w (packBits w bs) (D0.alloc v))
      (fun c c' => c' = gD c ∧ DesIPost w t v (packBits w bs) (D0.alloc v) c c' ∧ c'.queries = c.queries) (D0.time v) (fun c => pure (some (gD c))) :=
    hDB.mono' (fun _ h => h) (fun c hpc hpre h2 => ⟨h2, DetB.queries hDB hNQ hpc hpre⟩) le_rfl
  have h1 := block_mono (straight_spec (spec := spec) w M p (desWrapPro w) o hblk.left)
    (Pre' := DesFPre w hb regC regT (tD bs.length) bs)
    (Post' := fun c c1 => c1 = execs (desWrapPro w) c ∧ DesFPre w hb regC regT (tD bs.length) bs c)
    (fun c _ ⟨_, _, _, _, _, hF⟩ => by
      have hfw : Fits w w := Nat.lt_two_pow_self
      have hf1 : Fits w 1 := Phase.fits_mono (by omega) hF
      simp (config := {decide := true}) [desWrapPro, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
        hf1, Phase.fits_mono (Nat.zero_le 1) hf1, hfw, Phase.fits_mono (by omega : c.data.regs regHp + 1 ≤ c.data.regs regHp + tD bs.length) hF])
    (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl
  have h12 := det_seq h1 hDBq fun c _ _ _ ⟨_, _, hW, hbelow, _, _, hF⟩ => by
    obtain ⟨hm, h1', h0', hwr, hsb, hR', hhp, -, -, -, -, -⟩ := desWrapPro_exec w c
    exact ⟨h1', h0', hwr, by rw [hR', hhp]; omega, by rw [hsb, hhp]; omega, Or.inr (by rw [hsb, hR']; exact hbelow),
      fun i hi => by rw [hm, hsb]; exact hW i hi, by rw [hhp]; exact Phase.fits_mono (by omega) hF⟩
  have h123 := det_seq h12 (straight_spec (spec := spec) w M p desWrapEpi (o + (6 + D0.len)) hEpi)
    (fun _ _ _ _ _ => by simp [desWrapEpi, SafeAll, Safe])
  rw [show ((desWrapPro w).length + D0.len) + desWrapEpi.length = D0.len + 7 by simp [desWrapPro, desWrapEpi]; omega] at h123
  refine ⟨_, block_mono h123 (fun _ _ h => h) ?_ (by dsimp only [desWrapPro, desWrapEpi, List.length]; omega)⟩
  rintro c c' - ⟨-, -, -, -, hbhp, -⟩ - ⟨⟨⟨-, -⟩, -, -, ⟨hhp2, hrR2, -, hRepr2, hmem2, hK2⟩, hq2⟩, rfl, -⟩
  obtain ⟨hm1, -, -, -, -, hR1, hhp1, hfp1, hst1, hout1, hQ1, hq1⟩ := desWrapPro_exec w c
  obtain ⟨hm3, hX3, hhp3, hfp3, hst3, hout3, hQ3, hq3⟩ := desWrapEpi_exec (gD (execs (desWrapPro w) c))
  refine ⟨by rw [hm3, hhp3, hhp2, hX3, hrR2]; exact hRepr2 hb (by rw [hhp1]; omega),
    by rw [hhp3, hhp2, hhp1]; omega, by rw [hhp3, hhp2, hhp1]; omega,
    fun a _ => by rw [hm3, hmem2 a (by rw [hR1]; omega) (Or.inl (by rw [hhp1]; omega)), hm1], by rw [hq3, hq2, hq1], ?_⟩
  rintro i (rfl | rfl | rfl | rfl)
  · rw [hfp3, hK2 regFp (by decide) (by decide), hfp1]
  · rw [hst3, hK2 regSt (by decide) (by decide), hst1]
  · rw [hout3, hK2 regOut (by decide) (by decide), hout1]
  · rw [hQ3, hK2 regQ (by decide) (by decide), hQ1]

theorem DesI.toDesFOK {w : Nat} {t : Ty S} (D0 : DesI w t) (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (hblk : BlockAt p o (desWrapCode w D0.code o)) (tD : Nat → Nat) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v → ValFitsW w sEnc t v ∧ t.LooseWordEnc w v (packBits w bs) ∧
      D0.alloc v + 3 ≤ tD bs.length ∧ D0.time v + 7 ≤ tD bs.length) :
    DesFOK (spec := spec) w M sEnc p o (D0.len + 7) hb regC regT regX DesKeep t tD In :=
  (DesI.toDesIP D0).toDesFOK M p o hb hblk tD In (fun bs v h => ⟨trivial, hIn bs v h⟩)

@[expose] def desValFlatTD {S : Sig} (t : Ty S) (n : Nat) : Nat := tyNodes t * (2 * tyNodes t + 28) + 7 * n + 10

theorem monotone_desValFlatTD {S : Sig} (t : Ty S) : Monotone (desValFlatTD t) := fun _ _ _ => by simp only [desValFlatTD]; omega

@[expose] def DesValFlatIn {S : Sig} [SigCodec S] (w : Nat) (t : Ty S) (bs : List Bool) (v : t.denote) : Prop :=
  bs = @BitCodec.encode _ (t.wordCodec w) v ∧ ValFitsW w sEnc t v ∧ ValFlat t v

theorem desValFlat_toDesFOK_gen {w : Nat} (hw : 0 < w) {t : Ty S} (hno : t.NoTbl)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat)
    (hblk : BlockAt p o (desWrapCode w (fun o' => desCode t o' [] false) o))
    (tD : Nat → Nat) (htD : ∀ n, tyNodes t * (2 * tyNodes t + 28) + 7 * (n / w) + 10 ≤ tD n) :
    DesFOK (spec := spec) w M sEnc p o (desSz t [] false + 7) hb regC regT regX DesKeep t tD (DesValFlatIn w t) := by
  refine (desValFlat w hw t).toDesFOK M p o hb hblk tD (DesValFlatIn w t) ?_
  rintro bs v ⟨rfl, hvf, hvflat⟩
  have hmax : max w 1 = w := Nat.max_eq_left hw
  have hpk : packBits w (@BitCodec.encode _ (t.wordCodec w) v) = t.wordEnc w v := by
    simpa [hmax] using DslWordCodecProofs.packBits_encode w t v (by rw [hmax]; exact DslWordCodecProofs.wFits_of_valFitsW hw t v hvf)
  have hwe : (t.wordEnc w v).length = (@BitCodec.encode _ (t.wordCodec w) v).length / w := by
    rw [show (@BitCodec.encode _ (t.wordCodec w) v).length = (t.wordEnc w v).length * w by simpa [hmax] using DslWordCodecProofs.encode_length w t v,
      Nat.mul_div_cancel _ hw]
  have halloc := desAlloc_le_wordEnc hw t v; have htime := desTime_le w t v [] false
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at htime
  have : tyNodes t * (2 * tyNodes t + 14) + 14 * tyNodes t = tyNodes t * (2 * tyNodes t + 28) := by ring
  have := htD (@BitCodec.encode _ (t.wordCodec w) v).length
  exact ⟨hvflat, hvf, hpk ▸ DslWordCodecProofs.looseWordEnc_wordEnc hw t hno v, by dsimp only [desValFlat]; omega, by dsimp only [desValFlat]; omega⟩

theorem desValFlat_toDesFOK {w : Nat} (hw : 0 < w) {t : Ty S} (hno : t.NoTbl)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat)
    (hblk : BlockAt p o (desWrapCode w (fun o' => desCode t o' [] false) o)) :
    DesFOK (spec := spec) w M sEnc p o (desSz t [] false + 7) hb regC regT regX DesKeep t (desValFlatTD t) (DesValFlatIn w t) :=
  desValFlat_toDesFOK_gen hw hno M p o hb hblk (desValFlatTD t) fun n => by have := Nat.div_le_self n w; dsimp only [desValFlatTD]; omega

end DesFOK

/-! ## 5. Code-size (`SmallP N` and `GenW N`) bounds for query blocks -/

section CodeSize

variable {S : Sig}

theorem sp_serWrapTagPro {N w tag : Nat} (hN : 1 ≤ N) (hw : w ≤ N) (htag : tag ≤ N) : SmallP N (serWrapTagPro w tag) := by
  simp [serWrapTagPro, SmallP, SmallF]; omega

theorem sp_serWrapEpi (N : Nat) : SmallP N serWrapEpi := by simp [serWrapEpi, SmallP, SmallF]

theorem sp_desWrapPro {N w : Nat} (hN : 1 ≤ N) (hw : w ≤ N) : SmallP N (desWrapPro w) := by
  simp [desWrapPro, SmallP, SmallF]; omega

theorem sp_desWrapEpi (N : Nat) : SmallP N desWrapEpi := by simp [desWrapEpi, SmallP, SmallF]

theorem sp_desWrap {N w o : Nat} {code : Nat → List (RAMInstr numRegs)} (hN : 1 ≤ N) (hw : w ≤ N)
    (hc : SmallP N (code (o + 6))) : SmallP N (desWrapCode w code o) :=
  smallP_append.2 ⟨smallP_append.2 ⟨sp_desWrapPro hN hw, hc⟩, sp_desWrapEpi N⟩

theorem sp_desWrap_flat {N w o : Nat} (t : Ty S) (hN : 1 ≤ N) (hw : w ≤ N)
    (hend : o + (desSz t [] false + 7) ≤ N) :
    SmallP N (desWrapCode w (fun o' => desCode t o' [] false) o) :=
  sp_desWrap hN hw (sp_desCode N t (o + 6) [] false (by rw [desCode_length]; omega))

end CodeSize

end Computational.Proofs.WordRAM.Compile.QueryCodec
