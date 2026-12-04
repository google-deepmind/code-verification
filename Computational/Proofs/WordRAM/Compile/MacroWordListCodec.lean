/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWordCodecIface  -- proof-setup: allow-public-import

/-!
# Stack-free list serializer (`MacroWordListCodec`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.MacroWordListCodec

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits writeWords)
open _root_.ReductionDsl (Sig Ty SigCodec)
open OracleSpec
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds goto_data)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr cellPtr ValFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append
  execs_append execs_cons execs_nil Repr_update Repr_stable straight_spec)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_ite_true
  det_ite_false det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  navCode navCode_data navCode_safe navFrom navFrom_append navIn_append NavIn nav_stable fits_mono
  set_mem set_regs writeWords_nil)
open Computational.Proofs.WordRAM.Compile.MacroWord.Words (writeWords_out)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc serCode serSz serCode_length
  serLen serTime iteC iteC_parts push_data push_safe load_data writeWords_cons writeWords_append
  ser_det det_param DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (det_point blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerList (cellPtr_succ sum_take_le sum_take_succ)

variable {S : Sig}

/-! ## 1. List-flat types and the code -/

@[expose] def tyLF : Ty S → Prop
  | .base _ | .unit | .bool | .nat => True
  | .opt t => tyLF t
  | .prod t u | .sum t u => tyLF t ∧ tyLF u
  | .list t => tyFlat t
  | .tbl _ => False

theorem tyLF_of_tyFlat : ∀ t : Ty S, tyFlat t → tyLF t
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h => tyLF_of_tyFlat t h
  | .prod t u, h | .sum t u, h => ⟨tyLF_of_tyFlat t h.1, tyLF_of_tyFlat u h.2⟩
  | .list _, h | .tbl _, h => h.elim

instance decTyFlat : (t : Ty S) → Decidable (tyFlat t)
  | .base _ | .unit | .bool | .nat => isTrue trivial
  | .list _ | .tbl _ => isFalse id
  | .opt t => decTyFlat t
  | .prod t u | .sum t u =>
      match decTyFlat t, decTyFlat u with
      | isTrue ht, isTrue hu => isTrue ⟨ht, hu⟩
      | isFalse ht, _ => isFalse fun h => ht h.1
      | _, isFalse hu => isFalse fun h => hu h.2

instance decTyLF : (t : Ty S) → Decidable (tyLF t)
  | .base _ | .unit | .bool | .nat => isTrue trivial
  | .tbl _ => isFalse id
  | .list t => decTyFlat t
  | .opt t => decTyLF t
  | .prod t u | .sum t u =>
      match decTyLF t, decTyLF u with
      | isTrue ht, isTrue hu => isTrue ⟨ht, hu⟩
      | isFalse ht, _ => isFalse fun h => ht h.1
      | _, isFalse hu => isFalse fun h => hu h.2

@[expose] def lmid : List (RAMInstr numRegs) :=
  [.load rN rX, .store rC rN, .bin .add rC rC rONE, .bin .add rD rX rONE, .load rD rD, .copy rSB rR]

@[expose] def lpost : List (RAMInstr numRegs) :=
  [.bin .add rD rD rONE, .load rD rD, .bin .sub rN rN rONE]

@[expose] def lloop (t : Ty S) (a : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq rN rZ) (a + (1 + serSz t [] + 3) + 2) :: ([.load rR rD] ++ serCode t (a + 2) [] ++ lpost ++ [.jump a])

theorem lloop_length (t : Ty S) (a : Nat) : (lloop t a).length = serSz t [] + 6 := by simp [lloop, lpost, serCode_length]

@[expose] def serCodeL : Ty S → Nat → List Bool → List (RAMInstr numRegs)
  | .unit, o, π => serCode (S := S) .unit o π
  | .bool, o, π => serCode (S := S) .bool o π
  | .nat, o, π => serCode (S := S) .nat o π
  | .base b, o, π => serCode (.base b) o π
  | .tbl t, o, π => serCode (.tbl t) o π
  | .list t, o, π => navCode π ++ lmid ++ lloop t (o + (navCode π).length + 6) ++ [.copy rR rSB]
  | .opt t, o, π =>
      navCode π ++ iteC (.eq rX rZ) (o + (navCode π).length)
        (fun o' => [.store rC rONE, .bin .add rC rC rONE] ++ serCodeL t (o' + 2) (π ++ [false]))
        (fun _ => [.store rC rZ, .bin .add rC rC rONE])
  | .sum t u, o, π =>
      navCode π ++ .load rT rX :: iteC (.eq rT rZ) (o + (navCode π).length + 1)
        (fun o' => [.store rC rONE, .bin .add rC rC rONE] ++ serCodeL u (o' + 2) (π ++ [true]))
        (fun o' => [.store rC rZ, .bin .add rC rC rONE] ++ serCodeL t (o' + 2) (π ++ [true]))
  | .prod t u, o, π =>
      serCodeL t o (π ++ [false]) ++ serCodeL u (o + (serCodeL t o (π ++ [false])).length) (π ++ [true])

@[expose] def serSzL (t : Ty S) (π : List Bool) : Nat := (serCodeL t 0 π).length

theorem serCodeL_length (t : Ty S) (o : Nat) (π : List Bool) : (serCodeL t o π).length = serSzL t π := by
  unfold serSzL
  induction t generalizing o π with
  | opt t ih => simp [serCodeL, iteC, ih _ (π ++ [false])]
  | sum t u iht ihu => simp [serCodeL, iteC, iht _ (π ++ [true]), ihu _ (π ++ [true])]
  | prod t u iht ihu => simp [serCodeL, iht _ (π ++ [false]), ihu _ (π ++ [true])]
  | list t => simp [serCodeL, lloop_length]
  | _ => simp [serCodeL, serCode_length]

/-! ## 2. Length, time, contract -/

section Contract

variable [SigCodec S]

@[expose] def serLenL (w : Nat) : (t : Ty S) → t.denote → Nat
  | .base b, v => serLen w (.base b) v | .unit, v => serLen w .unit v
  | .bool, v => serLen w .bool v | .nat, v => serLen w .nat v | .tbl t, v => serLen w (.tbl t) v
  | .opt _, none => 1 | .opt t, some a => 1 + serLenL w t a
  | .prod t u, v => serLenL w t v.1 + serLenL w u v.2
  | .sum t _, .inl a => 1 + serLenL w t a | .sum _ u, .inr b => 1 + serLenL w u b
  | .list t, l => 1 + (l.map (serLen w t)).sum

@[expose] def serTimeL (w : Nat) : (t : Ty S) → t.denote → List Bool → Nat
  | .base b, v, π => serTime w (.base b) v π | .unit, v, π => serTime w .unit v π
  | .bool, v, π => serTime w .bool v π | .nat, v, π => serTime w .nat v π | .tbl t, v, π => serTime w (.tbl t) v π
  | .opt _, none, π => (navCode π).length + 4
  | .opt t, some a, π => (navCode π).length + 4 + serTimeL w t a (π ++ [false])
  | .prod t u, v, π => serTimeL w t v.1 (π ++ [false]) + serTimeL w u v.2 (π ++ [true])
  | .sum t _, .inl a, π => (navCode π).length + 5 + serTimeL w t a (π ++ [true])
  | .sum _ u, .inr b, π => (navCode π).length + 5 + serTimeL w u b (π ++ [true])
  | .list t, l, π => (navCode π).length + 6 + ((l.map fun a => serTime w t a [] + 6).sum + 1) + 1

@[expose] def LClob (i : Fin numRegs) : Prop := i.val ∈ [3, 4, 5, 6, 10, 11, 12]

instance (i : Fin numRegs) : Decidable (LClob i) := by unfold LClob; infer_instance

@[expose] def SerPreL (w hb H R : Nat) (t : Ty S) (v : t.denote) (π : List Bool) (c : RAMCfg numRegs) : Prop :=
  c.data.regs rR = R ∧ c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
  H ≤ c.data.regs rC ∧ NavIn c.data.mem H R π ∧
  Repr w sEnc hb H c.data.mem t v (navFrom c.data.mem R π) ∧ Fits w (c.data.regs rC + serLenL w t v)

@[expose] def SerPostL (w : Nat) (t : Ty S) (v : t.denote) (c c' : RAMCfg numRegs) : Prop :=
  ∃ ws, t.LooseWordEnc w v ws ∧ ws.length = serLenL w t v ∧
    c'.data.mem = writeWords c.data.mem (c.data.regs rC) ws ∧
    c'.data.regs rC = c.data.regs rC + serLenL w t v ∧ ∀ i, ¬ LClob i → c'.data.regs i = c.data.regs i

theorem serPreL_toSerPre {w hb H R : Nat} {t : Ty S} {v : t.denote} {π : List Bool}
    {c : RAMCfg numRegs} (hl : serLenL w t v = serLen w t v) (h : SerPreL w hb H R t v π c) :
    MacroWord.Ser.SerPre w hb H R t v π c :=
  let ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h; ⟨a1, a2, a3, a4, a5, a6, a7, hl ▸ a8⟩

theorem serPostL_of_serPost {w : Nat} {t : Ty S} {v : t.denote} {c c' : RAMCfg numRegs}
    (hl : serLenL w t v = serLen w t v) (h : MacroWord.Ser.SerPost w t v c c') : SerPostL w t v c c' := by
  obtain ⟨ws, he, hws, hm, hc, hr⟩ := h
  refine ⟨ws, he, hl ▸ hws, hm, hl ▸ hc, fun i hi => hr i ?_ ?_ ?_ ?_⟩ <;> (rintro rfl; exact hi (by decide))

theorem serPostL_data {w : Nat} {t : Ty S} {v : t.denote} {c d c' : RAMCfg numRegs}
    (h : c.data = d.data) (hp : SerPostL w t v d c') : SerPostL w t v c c' := by simp only [SerPostL, h] at hp ⊢; exact hp

theorem serPostL_goto {w : Nat} {t : Ty S} {v : t.denote} {c c' : RAMCfg numRegs} (x : Nat)
    (h : SerPostL w t v c c') : SerPostL w t v c (goto c' x) := by simpa [SerPostL, goto] using h

theorem serPreL_goto {w hb H R : Nat} {t : Ty S} {v : t.denote} {π : List Bool}
    {c : RAMCfg numRegs} (x : Nat) (h : SerPreL w hb H R t v π c) : SerPreL w hb H R t v π (goto c x) := by
  simpa [SerPreL, goto] using h

end Contract

/-! ## 3. The list arm -/

section ListArm

variable [SigCodec S] {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} {hb H R : Nat}

@[expose] def tBL0 {α : Type} (f : α → Nat) (l : List α) (k : Nat) : Nat :=
  1 + ((l.reverse[k]?.map f).getD 0 + 3)

theorem loopT_tBL0 {α : Type} (f : α → Nat) (l : List α) :
    loopT (tBL0 f l) l.length = (l.map fun a => f a + 6).sum + 1 := by
  unfold loopT tBL0; congr 1; rw [← List.sum_reverse (l.map _), ← List.map_reverse]; congr 1
  apply List.ext_getElem (by simp); intro i h1 _
  simp only [List.length_map, List.length_range] at h1
  simp [List.getElem?_eq_getElem (by simpa using h1 : i < l.reverse.length)]; omega

theorem lmid_facts (π : List Bool) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hne : navFrom c.data.mem (c.data.regs rR) π + 1 ≠ c.data.regs rC) :
    let x := navFrom c.data.mem (c.data.regs rR) π; let c1 := execs (navCode π ++ lmid) c
    c1.data.mem = Function.update c.data.mem (c.data.regs rC) (c.data.mem x) ∧
    c1.data.regs rN = c.data.mem x ∧ c1.data.regs rC = c.data.regs rC + 1 ∧
    c1.data.regs rD = c.data.mem (x + 1) ∧ c1.data.regs rSB = c.data.regs rR ∧
    ∀ i, i ≠ rX → i ≠ rN → i ≠ rC → i ≠ rD → i ≠ rSB → c1.data.regs i = c.data.regs i := by
  have hd := navCode_data π c h1
  simp only [execs_append, lmid, execs_cons, execs_nil, exec, set_regs, set_mem, hd,
    Function.update_apply, MainSecurity.RAMBinOp.eval]
  exact ⟨by simp, by simp, by simp [h1], by simp [h1, hne], by simp, fun _ a b d e f => by simp [a, b, d, e, f]⟩

theorem lpost_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs lpost c).data.mem = c.data.mem ∧ (execs lpost c).data.regs rD = c.data.mem (c.data.regs rD + 1) ∧
    (execs lpost c).data.regs rN = c.data.regs rN - 1 ∧
    ∀ i, i ≠ rD → i ≠ rN → (execs lpost c).data.regs i = c.data.regs i := by
  refine ⟨?_, ?_, ?_, fun i a b => ?_⟩ <;> simp +decide [lpost, exec, set_regs, MainSecurity.RAMBinOp.eval, *]

@[expose] def LInv (w : Nat) (t : Ty S) (l : List t.denote) (c0 : RAMCfg numRegs) (x R : Nat) (k : Nat)
    (c : RAMCfg numRegs) : Prop :=
  k ≤ l.length ∧ c.data.regs rN = k ∧ c.data.regs rD = cellPtr c0.data.mem (c0.data.mem (x + 1)) (l.length - k) ∧
  c.data.regs rSB = R ∧ (∀ i, ¬ LClob i → i ≠ rR → c.data.regs i = c0.data.regs i) ∧
  ∃ cs : List (List Nat), List.Forall₂ (t.LooseWordEnc w) (l.take (l.length - k)) cs ∧
    cs.flatten.length = ((l.take (l.length - k)).map (serLen w t)).sum ∧
    c.data.regs rC = c0.data.regs rC + 1 + cs.flatten.length ∧
    c.data.mem = writeWords c0.data.mem (c0.data.regs rC) (l.length :: cs.flatten)

theorem lInv_goto {t : Ty S} {l : List t.denote} {c0 : RAMCfg numRegs} {x R k : Nat} {c : RAMCfg numRegs}
    (pc' : Nat) (h : LInv w t l c0 x R k c) : LInv w t l c0 x R k (goto c pc') := by simpa [LInv, goto] using h

theorem ser_listL_body (hw : 0 < w) (hH : Fits w H) (t : Ty S) (hf : tyFlat t)
    (l : List t.denote) (π : List Bool) (c0 : RAMCfg numRegs) (h0 : SerPreL w hb H R (.list t) l π c0)
    (a : Nat) (hcode : BlockAt p (a + 1) ([.load rR rD] ++ serCode t (a + 2) [] ++ lpost)) (k : Nat) :
    ∃ g, DetB (spec := spec) w M p (a + 1) (1 + serSz t [] + 3)
      (LInv w t l c0 (navFrom c0.data.mem R π) R (k + 1)) g
      (fun _ c' => LInv w t l c0 (navFrom c0.data.mem R π) R k c') (tBL0 (fun v => serTime w t v []) l k) := by
  set x := navFrom c0.data.mem R π with hx
  by_cases hk : k + 1 ≤ l.length
  swap
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) _ _ _ id _).mono' (fun _ h => hk h.1) (fun _ _ _ h => h) le_rfl⟩
  obtain ⟨hR0, h10, hz0, hw0, hHC, hn, hr, hfit⟩ := h0; simp only [Interface.Repr] at hr
  obtain ⟨hx0, hbx, hxh, hlen, hfn, hcells⟩ := hr; rw [← hx] at hx0 hbx hxh hlen hcells
  have hi : l.length - (k + 1) < l.length := by omega
  obtain ⟨cur, hcur⟩ : ∃ cur, cellPtr c0.data.mem (c0.data.mem (x + 1)) (l.length - (k + 1)) = cur := ⟨_, rfl⟩
  obtain ⟨hbcur, hcurh, hrepr⟩ := hcells (l.length - (k + 1)) hi; rw [hcur] at hbcur hcurh hrepr
  set e := l[l.length - (k + 1)] with he
  have hsum_le : ((l.take (l.length - (k + 1))).map (serLen w t)).sum + serLen w t e ≤ (l.map (serLen w t)).sum := by
    rw [he, ← sum_take_succ _ _ _ hi]; exact sum_take_le _ _ _
  have hcE : BlockAt p (a + 2) (serCode t (a + 2) []) := by simpa [Nat.add_assoc] using hcode.left.right
  have hcP : BlockAt p (a + 2 + serSz t []) lpost := by
    rw [show a + 2 + serSz t [] = a + 1 + ([RAMInstr.load rR rD] ++ serCode t (a + 2) []).length by simp [serCode_length]; omega]
    exact hcode.right
  refine det_point _ _ fun c hpc ⟨_, rNc, rDc, rSBc, regc, cs, hcs, hcsl, rCc, memc⟩ => ?_
  rw [hcur] at rDc
  have cONE : c.data.regs rONE = 1 := (regc rONE (by decide) (by decide)).trans h10
  have hlow : ∀ b, b < H → c.data.mem b = c0.data.mem b := fun b _ => by rw [memc, writeWords_out _ _ _ _ (Or.inl (by omega))]
  obtain ⟨c1, hc1⟩ : ∃ c1, execs [RAMInstr.load rR rD] c = c1 := ⟨_, rfl⟩
  have m1 : c1.data.mem = c.data.mem := by rw [← hc1]; simp [exec]
  have r1R : c1.data.regs rR = c0.data.mem cur := by rw [← hc1]; simp [exec, set_regs, rDc, hlow cur (by omega)]
  have r1o : ∀ i, i ≠ rR → c1.data.regs i = c.data.regs i := fun i hi' => by rw [← hc1]; simp [exec, hi']
  have hpreE : MacroWord.Ser.SerPre w hb H (c0.data.mem cur) t e [] c1 :=
    ⟨r1R, (r1o rONE (by decide)).trans cONE, (r1o rZ (by decide)).trans ((regc rZ (by decide) (by decide)).trans hz0),
      (r1o rWR (by decide)).trans ((regc rWR (by decide) (by decide)).trans hw0), by rw [r1o rC (by decide), rCc]; omega,
      trivial, m1 ▸ Repr_stable w sEnc (fun b _ hb' => hlow b hb') t e _ hrepr,
      by rw [r1o rC (by decide), rCc, hcsl]; simp only [serLenL] at hfit; exact fits_mono hfit (by omega)⟩
  obtain ⟨gE, hE⟩ := ser_det (spec := spec) (M := M) (p := p) (hb := hb) (R := c0.data.mem cur) hw hH t hf (a + 2) [] e hcE
  obtain ⟨c2, hc2⟩ : ∃ c2, gE c1 = c2 := ⟨_, rfl⟩
  obtain ⟨hpc2, ⟨wsE, encE, lenE, memE, rCE, regsE⟩, -⟩ := hE.facts (by rw [← hc1]; simp [execs_cons, execs_nil, hpc]) hpreE
  rw [hc2] at hpc2 memE rCE regsE
  have r2 : ∀ i, i ≠ rX → i ≠ rC → i ≠ rT → i ≠ rI → i ≠ rR → c2.data.regs i = c.data.regs i := fun i a1 a2 a3 a4 a5 => by
    rw [regsE i a1 a2 a3 a4, r1o i a5]
  have r2D : c2.data.regs rD = cur := (r2 rD (by decide) (by decide) (by decide) (by decide) (by decide)).trans rDc
  have r2N : c2.data.regs rN = k + 1 := (r2 rN (by decide) (by decide) (by decide) (by decide) (by decide)).trans rNc
  have c2ONE : c2.data.regs rONE = 1 := (r2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)).trans cONE
  have m2cur : c2.data.mem (cur + 1) = c0.data.mem (cur + 1) := by
    rw [memE, writeWords_out _ _ _ _ (Or.inl (by rw [r1o rC (by decide), rCc]; omega)), m1, hlow _ (by omega)]
  obtain ⟨c3, hc3⟩ : ∃ c3, execs lpost c2 = c3 := ⟨_, rfl⟩
  obtain ⟨m3, r3D, r3N, r3o⟩ := lpost_facts c2 c2ONE; rw [hc3] at m3 r3D r3N r3o; rw [r2D, m2cur] at r3D; rw [r2N] at r3N
  have hInvK : LInv w t l c0 x R k c3 := by
    refine ⟨by omega, by rw [r3N]; rfl, by rw [r3D, show l.length - k = l.length - (k + 1) + 1 by omega, cellPtr_succ, hcur],
      by rw [r3o rSB (by decide) (by decide), r2 rSB (by decide) (by decide) (by decide) (by decide) (by decide), rSBc],
      fun i hi1 hi2 => by rw [r3o i (fun h => hi1 (h ▸ by decide)) (fun h => hi1 (h ▸ by decide)),
        r2 i (fun h => hi1 (h ▸ by decide)) (fun h => hi1 (h ▸ by decide)) (fun h => hi1 (h ▸ by decide)) (fun h => hi1 (h ▸ by decide)) hi2, regc i hi1 hi2],
      cs ++ [wsE], ?_, ?_, ?_, ?_⟩
    · rw [show l.length - k = l.length - (k + 1) + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
      exact List.rel_append hcs (.cons encE .nil)
    · rw [show l.length - k = l.length - (k + 1) + 1 by omega, sum_take_succ _ _ _ hi, List.flatten_append, List.length_append, hcsl]; simp [lenE, he]
    · rw [r3o rC (by decide) (by decide), rCE, r1o rC (by decide), rCc, List.flatten_append, List.length_append]; simp; omega
    · rw [m3, memE, m1, memc, r1o rC (by decide), rCc, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, ← List.cons_append, writeWords_append, List.length_cons]; congr 1; omega
  have h13 := det_seq
    ((det_straight (spec := spec) (w := w) (M := M) (p := p) _ _ hcode.left.left).mono'
      (Pre' := fun c' => c' = c) (Q' := fun _ _ => True) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ _ => trivial) le_rfl)
    (det_seq (hE.mono' (Pre' := fun c' => c' = c1) (Q' := fun _ _ => True) (fun _ h => h ▸ hpreE) (fun _ _ _ _ => trivial) le_rfl)
      ((det_straight (spec := spec) (w := w) (M := M) (p := p) lpost _ (by rw [serCode_length]; simpa [Nat.add_assoc] using hcP)).mono'
        (Pre' := fun c' => c' = c2) (Q' := fun _ _ => True)
        (fun _ h => h ▸ by simp +decide [lpost, SafeAll, Safe, exec, set_regs, MainSecurity.RAMBinOp.eval, c2ONE, r2D, r2N]; exact ⟨fits_mono hH (by omega), fits_mono hfn (by omega)⟩)
        (fun _ _ _ _ => trivial) le_rfl) (fun _ _ h _ => by rw [h, hc2])) (fun _ _ h _ => by rw [h, hc1])
  refine ⟨_, DetB.len_eq (h13.mono' (fun _ h => h) (fun _ _ e' _ _ => by subst e'; show LInv w t l c0 x R k (execs lpost (gE (execs [.load rR rD] _))); rw [hc1, hc2, hc3]; exact hInvK) ?_) (by simp [lpost, serCode_length]; omega)⟩
  unfold tBL0; rw [List.getElem?_reverse (by omega), show l.length - 1 - k = l.length - (k + 1) by omega, List.getElem?_eq_getElem hi]; simp [lpost, he]

theorem ser_listL (hw : 0 < w) (hH : Fits w H) (t : Ty S) (hf : tyFlat t) (o : Nat)
    (π : List Bool) (l : List t.denote) (hc : BlockAt p o (serCodeL (.list t) o π)) :
    ∃ g, DetB (spec := spec) w M p o (serSzL (.list t) π) (SerPreL w hb H R (.list t) l π) g
      (SerPostL w (.list t) l) (serTimeL w (.list t) l π) := by
  set a := o + (navCode π).length + 6; set lb := 1 + serSz t [] + 3
  simp only [serCodeL] at hc
  obtain ⟨hc123, hcCp⟩ := blockAt_app hc rfl; obtain ⟨hc12, hcLp⟩ := blockAt_app hc123 rfl
  have hcL : BlockAt p a (lloop t a) := by simpa [a, lmid, Nat.add_assoc] using hcLp
  have hcC : BlockAt p (a + (lb + 2)) [RAMInstr.copy rR rSB] := by
    simp only [List.length_append, lmid, List.length_cons, List.length_nil, lloop_length] at hcCp
    rwa [show a + (lb + 2) = o + ((navCode π).length + (0 + 1 + 1 + 1 + 1 + 1 + 1) + (serSz t [] + 6)) by omega]
  obtain ⟨hbrB, hR2⟩ := blockAt_app (b₁ := [RAMInstr.branch (.eq rN rZ) (a + (1 + serSz t [] + 3) + 2)]) hcL (rfl : _ = 1)
  obtain ⟨hBody, hJ⟩ := blockAt_app (b₁ := [RAMInstr.load rR rD] ++ serCode t (a + 2) [] ++ lpost) hR2 (by simp [lpost, serCode_length, lb]; omega : _ = lb)
  have hbr := hbrB.singleton; rw [show a + (1 + serSz t [] + 3) + 2 = a + lb + 2 by omega] at hbr
  refine det_point _ _ fun c0 hpc hpre => ?_
  have hBodyK := fun k => ser_listL_body (spec := spec) (M := M) (p := p) (hb := hb) (R := R) hw hH t hf l π c0 hpre a hBody k
  obtain ⟨hR0, h10, hz0, hw0, hHC, hn, hr, hfit⟩ := hpre
  set x := navFrom c0.data.mem R π; have hr' := hr; simp only [Interface.Repr] at hr'
  obtain ⟨hx0, hbx, hxh, hlen, hfn, hcells⟩ := hr'
  obtain ⟨m1, r1N, r1C, r1D, r1SB, r1o⟩ := lmid_facts π c0 h10 (by rw [hR0]; omega)
  rw [hR0] at m1 r1N r1D r1SB; obtain ⟨c1, hc1⟩ : ∃ c1, execs (navCode π ++ lmid) c0 = c1 := ⟨_, rfl⟩
  rw [hc1] at m1 r1N r1C r1D r1SB r1o
  have hsafe : SafeAll w (navCode π ++ lmid) c0 := by
    rw [safeAll_append]; refine ⟨navCode_safe w H hH π c0 h10 (hR0 ▸ hn), ?_⟩
    simp +decide [lmid, SafeAll, Safe, exec, set_regs, MainSecurity.RAMBinOp.eval, navCode_data π c0 h10, h10]
    exact ⟨fits_mono hfit (by simp only [serLenL]; omega), fits_mono hH (by rw [hR0]; omega)⟩
  have hD0 : DetB (spec := spec) w M p o ((navCode π).length + 6) (fun c => c = c0) (execs (navCode π ++ lmid)) (fun _ _ => True) ((navCode π).length + 6) :=
    DetB.len_eq ((det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hc12).mono'
      (Pre' := fun c => c = c0) (Q' := fun _ _ => True) (t' := (navCode π).length + 6)
      (fun _ h => h ▸ hsafe) (fun _ _ _ _ => trivial) (by simp [lmid])) (by simp [lmid])
  have hInv0 : LInv w t l c0 x R l.length c1 := by
    refine ⟨le_rfl, r1N.trans hlen, by rw [r1D, Nat.sub_self]; rfl, r1SB, fun j hj1 _ => r1o j ?_ ?_ ?_ ?_ ?_, [],
      by rw [Nat.sub_self]; exact .nil, by rw [Nat.sub_self]; rfl, by rw [r1C]; rfl, by rw [m1, List.flatten_nil, writeWords_cons, writeWords_nil, hlen]⟩
    all_goals (intro e; exact hj1 (e ▸ by decide))
  obtain ⟨_, hL⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p) (o := a) (lb := lb)
    (tBL0 (fun v => serTime w t v []) l) (.eq rN rZ) (LInv w t l c0 x R) (fun c => c.data.regs rN) hbr hJ.singleton
    (fun _ _ pc' h => lInv_goto pc' h)
    (fun _ _ h => by simp [condHolds, h.2.1, (h.2.2.2.2.1 rZ (by decide) (by decide)).trans hz0])
    (fun _ _ _ h => by simp [condHolds, h.2.1, (h.2.2.2.2.1 rZ (by decide) (by decide)).trans hz0])
    (fun _ _ h => h.2.1) hBodyK l.length
  have hDC : DetB (spec := spec) w M p (o + ((navCode π).length + 6 + (lb + 2))) 1 (fun _ => True) (execs [.copy rR rSB]) (fun _ _ => True) 1 := by
    rw [show o + ((navCode π).length + 6 + (lb + 2)) = a + (lb + 2) by omega]
    exact (det_straight (spec := spec) (w := w) (M := M) (p := p) _ _ hcC).mono' (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ _ => trivial) le_rfl
  have h012 := det_seq (det_seq hD0 hL fun _ _ h _ => by rw [h, hc1]; exact hInv0) hDC (fun _ _ _ _ => trivial)
  refine ⟨_, DetB.len_eq (h012.mono' (fun _ h => h) (fun _ _ e ⟨⟨_, _, _, _, rSBf, regsf, cs, hcs, hcsl, rCf, memf⟩, _⟩ _ => by
    subst e; rw [Nat.sub_zero, List.take_length] at hcs hcsl
    refine ⟨l.length :: cs.flatten, ⟨cs, rfl, hcs⟩, by simp only [List.length_cons, serLenL]; omega,
      by simpa [exec] using memf, by simp [exec, rCf, hcsl, serLenL]; omega, fun i hi => ?_⟩
    by_cases hiR : i = rR
    · subst hiR; simp [exec, rSBf, hR0]
    · simp [exec, hiR, regsf i hi hiR]) (by rw [loopT_tBL0]; simp [serTimeL]))
    (by simp [serSzL, serCodeL, lloop_length, lmid]; omega)⟩

end ListArm

/-! ## 4. Composite arms (`L` versions of `MacroWord.Ser`) -/

section Composite

variable [SigCodec S] {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} {hb H R : Nat}

theorem nav_preL {t : Ty S} {v : t.denote} {π : List Bool} (c : RAMCfg numRegs) (h : SerPreL w hb H R t v π c) :
    SerPreL w hb H R t v π (execs (navCode π) c) ∧ (execs (navCode π) c).data.regs rX = navFrom (execs (navCode π) c).data.mem R π := by
  have hd := navCode_data π c h.2.1; obtain ⟨hR, h1, hz, hw, hC, hn, hr, hf⟩ := h
  simp only [SerPreL, hd, set_regs, set_mem, Function.update_apply]; simp [hR, h1, hz, hw, hC, hn, hr, hf]

theorem post_navL {t : Ty S} {v : t.denote} {π : List Bool} (c c' : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) (hp : SerPostL w t v (execs (navCode π) c) c') : SerPostL w t v c c' := by
  have hd := navCode_data π c h1; obtain ⟨ws, a, b, m, r, q⟩ := hp
  simp only [hd, set_regs, set_mem, Function.update_apply] at m r q
  exact ⟨ws, a, b, m, by simpa using r, fun i hi => by rw [q i hi]; simp [show i ≠ rX from fun e => hi (e ▸ by decide)]⟩

theorem det_after_navL {t : Ty S} {v : t.denote} {π : List Bool} {o L T : Nat}
    (hnav : BlockAt p o (navCode π)) (hH : Fits w H) {g : RAMCfg numRegs → RAMCfg numRegs}
    (hrest : DetB (spec := spec) w M p (o + (navCode π).length) L
      (fun c => SerPreL w hb H R t v π c ∧ c.data.regs rX = navFrom c.data.mem R π) g (SerPostL w t v) T) :
    DetB (spec := spec) w M p o ((navCode π).length + L) (SerPreL w hb H R t v π)
      (fun c => g (execs (navCode π) c)) (fun c c' => SerPostL w t v c c') ((navCode π).length + T) :=
  (det_seq ((det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hnav).mono' (Pre' := SerPreL w hb H R t v π) (Q' := fun _ _ => True)
    (fun c h => navCode_safe w H hH π c h.2.1 (h.1 ▸ h.2.2.2.2.2.1)) (fun _ _ _ h => h) le_rfl) hrest (fun c _ h _ => nav_preL c h)).mono'
    (fun _ h => h) (fun c _ h hq => post_navL c _ h.2.1 hq.2) le_rfl

theorem post_consL {t' : Ty S} {v' : t'.denote} {t : Ty S} {v : t.denote} (k : Nat) {c c1 c' : RAMCfg numRegs}
    (h1 : c1.data.mem = Function.update c.data.mem (c.data.regs rC) k) (h2 : c1.data.regs rC = c.data.regs rC + 1)
    (h3 : ∀ i, ¬ LClob i → c1.data.regs i = c.data.regs i) (hl : serLenL w t' v' = 1 + serLenL w t v)
    (henc : ∀ ws, t.LooseWordEnc w v ws → t'.LooseWordEnc w v' (k :: ws)) (hp : SerPostL w t v c1 c') :
    SerPostL w t' v' c c' :=
  let ⟨ws, he, hl', hm, hc, hr⟩ := hp
  ⟨k :: ws, henc ws he, by simp [hl', hl]; omega, by rw [hm, h1, h2, writeWords_cons],
    by rw [hc, h2, hl]; omega, fun i hi => by rw [hr i hi, h3 i hi]⟩

theorem ser_armL (o : Nat) (k : Fin numRegs) (kv : Nat) (t' : Ty S) (v' : t'.denote) (π : List Bool)
    (t : Ty S) (v : t.denote) (b : Bool)
    (hcode : BlockAt p o ([.store rC k, .bin .add rC rC rONE] ++ serCodeL t (o + 2) (π ++ [b])))
    (IH : BlockAt p (o + 2) (serCodeL t (o + 2) (π ++ [b])) →
      ∃ g, DetB (spec := spec) w M p (o + 2) (serCodeL t (o + 2) (π ++ [b])).length
        (SerPreL w hb H R t v (π ++ [b])) g (SerPostL w t v) (serTimeL w t v (π ++ [b])))
    (hk : ∀ c, SerPreL w hb H R t' v' π c → c.data.regs k = kv)
    (hx : ∀ c, SerPreL w hb H R t' v' π c → navFrom c.data.mem R π + (if b then 1 else 0) < H ∧
      Repr w sEnc hb H c.data.mem t v (c.data.mem (navFrom c.data.mem R π + if b then 1 else 0)))
    (hl : serLenL w t' v' = 1 + serLenL w t v)
    (henc : ∀ ws, t.LooseWordEnc w v ws → t'.LooseWordEnc w v' (kv :: ws)) :
    ∃ g, DetB (spec := spec) w M p o (2 + (serCodeL t (o + 2) (π ++ [b])).length)
      (SerPreL w hb H R t' v' π) g (SerPostL w t' v') (2 + serTimeL w t v (π ++ [b])) := by
  obtain ⟨_, hg⟩ := IH (by simpa using hcode.right)
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcode.left).mono'
    (Pre' := SerPreL w hb H R t' v' π) (Q' := fun _ _ => True)
    (fun _ ⟨_, h1, _, _, _, _, _, hf⟩ => by simp only [SafeAll, Safe, exec, MainSecurity.RAMBinOp.eval, true_and, and_true, h1]; rw [hl] at hf; exact fits_mono hf (by omega))
    (fun _ _ _ h => h) le_rfl
  refine ⟨_, (det_seq hA hg fun c _ ⟨hR, h1, hz, hw, hC, hn, hr, hf⟩ _ => by
    obtain ⟨hxH, hrx⟩ := hx c ⟨hR, h1, hz, hw, hC, hn, hr, hf⟩; obtain ⟨pm, pc, pr⟩ := push_data k c h1
    have hagree : ∀ a, a < H → (execs [.store rC k, .bin .add rC rC rONE] c).data.mem a = c.data.mem a := fun _ _ => by rw [pm, Function.update_of_ne (by omega)]
    obtain ⟨e1, e2⟩ := nav_stable hagree R π hn
    exact ⟨by rw [pr _ (by decide), hR], by rw [pr _ (by decide), h1], by rw [pr _ (by decide), hz], by rw [pr _ (by decide), hw],
      by rw [pc]; omega, navIn_append _ _ _ _ _ e2 (e1 ▸ hxH),
      by rw [navFrom_append, e1, hagree _ hxH, pm]; exact Repr_update w sEnc (Or.inr (by omega)) _ _ _ hrx,
      by rw [pc, Nat.add_assoc]; rwa [hl] at hf⟩).mono' (fun _ h => h) (fun c _ h hq => by
        obtain ⟨pm, pc, pr⟩ := push_data k c h.2.1
        exact post_consL kv (c1 := execs [.store rC k, .bin .add rC rC rONE] c) (pm.trans (by rw [hk c h])) pc
          (fun i hi => pr i (fun e => hi (e ▸ by decide))) hl henc hq.2) le_rfl⟩

theorem serPost_unitL (c : RAMCfg numRegs) : SerPostL w (Ty.unit (S := S)) () c c :=
  ⟨[], rfl, rfl, by simp [writeWords_nil], by simp [serLenL, serLen], fun _ _ => rfl⟩

theorem serPost_gotoL {t : Ty S} {v : t.denote} {c c' : RAMCfg numRegs} (x : Nat)
    (h : SerPostL w t v c c') : SerPostL w t v c (goto c' x) := by simpa [SerPostL, goto] using h

theorem det_tagL (o : Nat) (k : Fin numRegs) (kv : Nat) (t' : Ty S) (v' : t'.denote) (π : List Bool)
    (hcode : BlockAt p o [RAMInstr.store rC k, .bin .add rC rC rONE])
    (hk : ∀ c, SerPreL w hb H R t' v' π c → c.data.regs k = kv) (hl : serLenL w t' v' = 1) (henc : t'.LooseWordEnc w v' [kv]) :
    DetB (spec := spec) w M p o 2 (SerPreL w hb H R t' v' π) (execs [RAMInstr.store rC k, .bin .add rC rC rONE]) (SerPostL w t' v') 2 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcode).mono'
    (fun c h => push_safe k c h.2.1 (by have := h.2.2.2.2.2.2.2; rwa [hl] at this))
    (fun c _ h _ => by
      obtain ⟨pm, pc, pr⟩ := push_data k c h.2.1
      exact post_consL kv (t := Ty.unit (S := S)) (v := ()) (pm.trans (by rw [hk c h])) pc
        (fun i hi => pr i (fun e => hi (e ▸ by decide))) (by simp [hl, serLenL, serLen])
        (fun ws (hw : ws = []) => hw ▸ henc) (serPost_unitL _)) le_rfl

theorem ser_optL (hH : Fits w H) (o : Nat) (π : List Bool) (t : Ty S) (v : (Ty.opt t).denote)
    (hcode : BlockAt p o (serCodeL (.opt t) o π))
    (IH : ∀ a o', BlockAt p o' (serCodeL t o' (π ++ [false])) →
      ∃ g, DetB (spec := spec) w M p o' (serCodeL t o' (π ++ [false])).length
        (SerPreL w hb H R t a (π ++ [false])) g (SerPostL w t a) (serTimeL w t a (π ++ [false]))) :
    ∃ g, DetB (spec := spec) w M p o (serCodeL (.opt t) o π).length
      (SerPreL w hb H R (.opt t) v π) g (SerPostL w (.opt t) v) (serTimeL w (.opt t) v π) := by
  have hc' : BlockAt p o (navCode π ++ iteC (.eq rX rZ) (o + (navCode π).length)
      (fun o' => [.store rC rONE, .bin .add rC rC rONE] ++ serCodeL t (o' + 2) (π ++ [false]))
      (fun _ => [.store rC rZ, .bin .add rC rC rONE])) := hcode
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hc'.right
  have hlen : (serCodeL (.opt t) o π).length = (navCode π).length +
      ((2 + (serCodeL t (o + (navCode π).length + 1 + 2) (π ++ [false])).length) + 2 + 2) := by simp [serCodeL, iteC]; omega
  cases v with
  | none =>
    have hI := det_ite_true (.eq rX rZ) (Pre := fun c => SerPreL w hb H R (Ty.opt t) none π c ∧ c.data.regs rX = navFrom c.data.mem R π)
      hbr hj (det_tagL (spec := spec) (w := w) (M := M) (hb := hb) (H := H) (R := R) _ rZ 0 (Ty.opt t) none π hT (fun _ h => h.2.2.1) rfl rfl)
      (fun _ _ h => by simp only [condHolds, decide_eq_true_eq]; rw [h.2, h.1.2.2.1]; exact h.1.2.2.2.2.2.2.1) (fun _ _ h => serPreL_goto _ h.1)
    exact ⟨_, DetB.len_eq ((det_after_navL (spec := spec) (M := M) hc'.left hH
      (hI.mono' (fun _ h => h) (fun c _ _ hq => serPostL_data (goto_data c _).symm hq) le_rfl)).mono'
      (fun _ h => h) (fun _ _ _ h => h) (by simp [serTimeL])) (by rw [hlen]; simp; omega)⟩
  | some a =>
    obtain ⟨_, hA⟩ := ser_armL (spec := spec) (M := M) (p := p) (hb := hb) (H := H) (R := R)
      (o + (navCode π).length + 1) rONE 1 (Ty.opt t) (some a) π t a false hE (IH a _) (fun _ h => h.2.1)
      (fun _ ⟨_, _, _, _, _, _, ⟨_, _, h3, h4⟩, _⟩ => by simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact ⟨by omega, h4⟩)
      rfl (fun ws h => ⟨ws, rfl, h⟩)
    have hI := det_ite_false (.eq rX rZ) (Pre := fun c => SerPreL w hb H R (Ty.opt t) (some a) π c ∧ c.data.regs rX = navFrom c.data.mem R π)
      hbr hj (DetB.len_eq hA (by simp; omega))
      (fun _ _ h => by simp only [condHolds, decide_eq_false_iff_not]; rw [h.2, h.1.2.2.1]; have := h.1.2.2.2.2.2.2.1.1; omega)
      (fun _ _ h => serPreL_goto _ h.1)
    exact ⟨_, DetB.len_eq ((det_after_navL (spec := spec) (M := M) hc'.left hH
      (hI.mono' (fun _ h => h) (fun c _ _ hq => serPost_gotoL _ (serPostL_data (goto_data c _).symm hq)) le_rfl)).mono'
      (fun _ h => h) (fun _ _ _ h => h) (by simp [serTimeL]; omega)) (by rw [hlen]; simp [serCodeL_length]; omega)⟩

theorem serPre_frameTL {t : Ty S} {v : t.denote} {π : List Bool} {c c1 : RAMCfg numRegs}
    (hm : c1.data.mem = c.data.mem) (hr : ∀ i, i ≠ rT → c1.data.regs i = c.data.regs i)
    (h : SerPreL w hb H R t v π c) : SerPreL w hb H R t v π c1 := by
  simp only [SerPreL] at h ⊢; rw [hm, hr rR (by decide), hr rONE (by decide), hr rZ (by decide), hr rWR (by decide), hr rC (by decide)]; exact h

theorem serPost_frameTL {t : Ty S} {v : t.denote} {c c1 c' : RAMCfg numRegs}
    (hm : c1.data.mem = c.data.mem) (hr : ∀ i, i ≠ rT → c1.data.regs i = c.data.regs i)
    (hp : SerPostL w t v c1 c') : SerPostL w t v c c' :=
  let ⟨ws, a, b, m, rc, q⟩ := hp
  ⟨ws, a, b, by rw [m, hm, hr rC (by decide)], by rw [rc, hr rC (by decide)], fun i hi => by rw [q i hi, hr i (fun e => hi (e ▸ by decide))]⟩

theorem det_load_restL {t : Ty S} {v : t.denote} {π : List Bool} {o L T : Nat}
    (hL : BlockAt p o [RAMInstr.load rT rX]) {g : RAMCfg numRegs → RAMCfg numRegs}
    (hI : DetB (spec := spec) w M p (o + 1) L
      (fun c => SerPreL w hb H R t v π c ∧ c.data.regs rX = navFrom c.data.mem R π ∧ c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
      g (SerPostL w t v) T) :
    DetB (spec := spec) w M p o (1 + L)
      (fun c => SerPreL w hb H R t v π c ∧ c.data.regs rX = navFrom c.data.mem R π)
      (fun c => g (execs [RAMInstr.load rT rX] c)) (SerPostL w t v) (1 + T) :=
  DetB.len_eq ((det_seq
    ((det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hL).mono'
      (Pre' := fun c => SerPreL w hb H R t v π c ∧ c.data.regs rX = navFrom c.data.mem R π) (Q' := fun _ _ => True)
      (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ h => h) le_rfl) hI
    (fun c _ h _ => by obtain ⟨lm, lt, lr⟩ := load_data c; exact ⟨serPre_frameTL lm lr h.1, by rw [lr rX (by decide), lm]; exact h.2, by rw [lt, lm, h.2]⟩)).mono'
    (fun _ h => h) (fun c _ _ hq => by obtain ⟨lm, -, lr⟩ := load_data c; exact serPost_frameTL lm lr hq.2) le_rfl) rfl

theorem ser_sumL (hH : Fits w H) (o : Nat) (π : List Bool) (t u : Ty S) (v : (Ty.sum t u).denote)
    (hcode : BlockAt p o (serCodeL (.sum t u) o π))
    (IHt : ∀ a o', BlockAt p o' (serCodeL t o' (π ++ [true])) →
      ∃ g, DetB (spec := spec) w M p o' (serCodeL t o' (π ++ [true])).length (SerPreL w hb H R t a (π ++ [true])) g (SerPostL w t a) (serTimeL w t a (π ++ [true])))
    (IHu : ∀ a o', BlockAt p o' (serCodeL u o' (π ++ [true])) →
      ∃ g, DetB (spec := spec) w M p o' (serCodeL u o' (π ++ [true])).length (SerPreL w hb H R u a (π ++ [true])) g (SerPostL w u a) (serTimeL w u a (π ++ [true]))) :
    ∃ g, DetB (spec := spec) w M p o (serCodeL (.sum t u) o π).length (SerPreL w hb H R (.sum t u) v π) g (SerPostL w (.sum t u) v) (serTimeL w (.sum t u) v π) := by
  have hc' : BlockAt p o (navCode π ++ ([.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode π).length + 1)
      (fun o' => [.store rC rONE, .bin .add rC rC rONE] ++ serCodeL u (o' + 2) (π ++ [true]))
      (fun o' => [.store rC rZ, .bin .add rC rC rONE] ++ serCodeL t (o' + 2) (π ++ [true])))) := hcode
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hc'.right.right
  have hlen : (serCodeL (.sum t u) o π).length = (navCode π).length + (1 +
      ((2 + (serCodeL u (o + (navCode π).length + 1 + 1 + 2) (π ++ [true])).length) + 2 +
        (2 + (serCodeL t (o + (navCode π).length + 1 + (2 + (serCodeL u (o + (navCode π).length + 1 + 1 + 2) (π ++ [true])).length) + 2 + 2) (π ++ [true])).length))) := by
    simp [serCodeL, iteC]; simp only [serCodeL_length]; omega
  cases v with
  | inl a =>
    obtain ⟨_, hA⟩ := ser_armL (spec := spec) (M := M) (p := p) (hb := hb) (H := H) (R := R)
      _ rZ 0 (Ty.sum t u) (.inl a) π t a true hT (IHt a _) (fun _ h => h.2.2.1)
      (fun _ ⟨_, _, _, _, _, _, ⟨_, _, h3, _, h5⟩, _⟩ => by simp only [ite_true]; exact ⟨by omega, h5⟩) rfl (fun ws h => ⟨ws, rfl, h⟩)
    have hI2 := det_ite_true (.eq rT rZ) (Pre := fun c => SerPreL w hb H R (Ty.sum t u) (.inl a) π c ∧ c.data.regs rX = navFrom c.data.mem R π ∧ c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
      hbr hj (DetB.len_eq hA (by simp; omega)) (fun _ _ h => by simp only [condHolds, decide_eq_true_eq]; rw [h.2.2, h.1.2.2.1]; exact h.1.2.2.2.2.2.2.1.2.2.2.1) (fun _ _ h => serPreL_goto _ h.1)
    exact ⟨_, DetB.len_eq ((det_after_navL (spec := spec) (M := M) hc'.left hH (det_load_restL hc'.right.left
      (hI2.mono' (fun _ h => h) (fun c _ _ hq => serPostL_data (goto_data c _).symm hq) le_rfl))).mono'
      (fun _ h => h) (fun _ _ _ h => h) (by simp [serTimeL]; omega)) (by rw [hlen]; simp [serCodeL_length]; omega)⟩
  | inr b =>
    obtain ⟨_, hA⟩ := ser_armL (spec := spec) (M := M) (p := p) (hb := hb) (H := H) (R := R)
      _ rONE 1 (Ty.sum t u) (.inr b) π u b true hE (IHu b _) (fun _ h => h.2.1)
      (fun _ ⟨_, _, _, _, _, _, ⟨_, _, h3, _, h5⟩, _⟩ => by simp only [ite_true]; exact ⟨by omega, h5⟩) rfl (fun ws h => ⟨ws, rfl, h⟩)
    have hI2 := det_ite_false (.eq rT rZ) (Pre := fun c => SerPreL w hb H R (Ty.sum t u) (.inr b) π c ∧ c.data.regs rX = navFrom c.data.mem R π ∧ c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
      hbr hj (DetB.len_eq hA (by simp; omega)) (fun _ _ h => by simp only [condHolds, decide_eq_false_iff_not]; rw [h.2.2, h.1.2.2.1, h.1.2.2.2.2.2.2.1.2.2.2.1]; omega) (fun _ _ h => serPreL_goto _ h.1)
    exact ⟨_, DetB.len_eq ((det_after_navL (spec := spec) (M := M) hc'.left hH (det_load_restL hc'.right.left
      (hI2.mono' (fun _ h => h) (fun c _ _ hq => serPost_gotoL _ (serPostL_data (goto_data c _).symm hq)) le_rfl))).mono'
      (fun _ h => h) (fun _ _ _ h => h) (by simp [serTimeL]; omega)) (by rw [hlen]; simp [serCodeL_length]; omega)⟩

theorem serPre_fstL {t u : Ty S} {v : (Ty.prod t u).denote} {π : List Bool} {c : RAMCfg numRegs}
    (h : SerPreL w hb H R (.prod t u) v π c) : SerPreL w hb H R t v.1 (π ++ [false]) c := by
  obtain ⟨hR, h1, hz, hw, hC, hn, ⟨-, -, h3, h4, -⟩, hf⟩ := h
  exact ⟨hR, h1, hz, hw, hC, navIn_append _ _ _ _ _ hn (by simp; omega), by rw [navFrom_append]; simpa using h4, fits_mono hf (by simp [serLenL])⟩

theorem serPre_sndL {t u : Ty S} {v : (Ty.prod t u).denote} {π : List Bool} {c c1 : RAMCfg numRegs}
    (h : SerPreL w hb H R (.prod t u) v π c) (hp : SerPostL w t v.1 c c1) : SerPreL w hb H R u v.2 (π ++ [true]) c1 := by
  obtain ⟨hR, h1, hz, hw, hC, hn, ⟨-, -, h3, -, h5⟩, hf⟩ := h; obtain ⟨ws, -, hl, hm, hc, hr⟩ := hp
  have hagree : ∀ a, a < H → c1.data.mem a = c.data.mem a := fun _ _ => by rw [hm]; exact writeWords_out _ _ _ _ (Or.inl (by omega))
  obtain ⟨e1, e2⟩ := nav_stable hagree R π hn
  exact ⟨by rw [hr _ (by decide), hR], by rw [hr _ (by decide), h1], by rw [hr _ (by decide), hz], by rw [hr _ (by decide), hw],
    by rw [hc]; omega, navIn_append _ _ _ _ _ e2 (by rw [e1]; simp; omega),
    by rw [navFrom_append, e1]; simp only [ite_true]; rw [hagree _ (by omega)]; exact Repr_stable w sEnc (fun a _ ha => hagree a ha) _ _ _ h5,
    by rw [hc, Nat.add_assoc]; simpa [serLenL] using hf⟩

theorem serPost_prodL {t u : Ty S} {v : (Ty.prod t u).denote} {c c1 c' : RAMCfg numRegs}
    (h1 : SerPostL w t v.1 c c1) (h2 : SerPostL w u v.2 c1 c') : SerPostL w (.prod t u) v c c' :=
  let ⟨ws1, he1, hl1, hm1, hc1, hr1⟩ := h1; let ⟨ws2, he2, hl2, hm2, hc2, hr2⟩ := h2
  ⟨ws1 ++ ws2, ⟨ws1, ws2, rfl, he1, he2⟩, by simp [serLenL, hl1, hl2], by rw [hm2, hm1, hc1, writeWords_append, hl1],
    by rw [hc2, hc1]; simp [serLenL]; omega, fun i hi => by rw [hr2 i hi, hr1 i hi]⟩

theorem ser_prodL (o : Nat) (π : List Bool) (t u : Ty S) (v : (Ty.prod t u).denote)
    (hcode : BlockAt p o (serCodeL (.prod t u) o π))
    (IHt : ∀ a o', BlockAt p o' (serCodeL t o' (π ++ [false])) →
      ∃ g, DetB (spec := spec) w M p o' (serCodeL t o' (π ++ [false])).length (SerPreL w hb H R t a (π ++ [false])) g (SerPostL w t a) (serTimeL w t a (π ++ [false])))
    (IHu : ∀ a o', BlockAt p o' (serCodeL u o' (π ++ [true])) →
      ∃ g, DetB (spec := spec) w M p o' (serCodeL u o' (π ++ [true])).length (SerPreL w hb H R u a (π ++ [true])) g (SerPostL w u a) (serTimeL w u a (π ++ [true]))) :
    ∃ g, DetB (spec := spec) w M p o (serCodeL (.prod t u) o π).length (SerPreL w hb H R (.prod t u) v π) g (SerPostL w (.prod t u) v) (serTimeL w (.prod t u) v π) := by
  have hc' : BlockAt p o (serCodeL t o (π ++ [false]) ++ serCodeL u (o + (serCodeL t o (π ++ [false])).length) (π ++ [true])) := hcode
  obtain ⟨_, h1⟩ := IHt v.1 o hc'.left; obtain ⟨_, h2⟩ := IHu v.2 _ hc'.right
  exact ⟨_, DetB.len_eq ((det_seq (h1.mono' (Pre' := SerPreL w hb H R (.prod t u) v π)
    (Q' := fun c c' => SerPreL w hb H R (.prod t u) v π c ∧ SerPostL w t v.1 c c') (fun _ h => serPre_fstL h) (fun _ _ h hq => ⟨h, hq⟩) le_rfl)
    h2 (fun _ _ _ hq => serPre_sndL hq.1 hq.2)).mono' (fun _ h => h) (fun _ _ _ hq => serPost_prodL hq.1.2 hq.2) (by simp [serTimeL])) (by simp [serCodeL])⟩

end Composite

/-! ## 5. Main theorem -/

section Main

variable [SigCodec S] {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} {hb H R : Nat}

theorem ser_leafL (t : Ty S) (o : Nat) (π : List Bool) (v : t.denote)
    (hcode : serCodeL t o π = serCode t o π) (hl : serLenL w t v = serLen w t v) (ht : serTimeL w t v π = serTime w t v π)
    (h : ∃ g, DetB (spec := spec) w M p o (serCode t o π).length (MacroWord.Ser.SerPre w hb H R t v π) g (MacroWord.Ser.SerPost w t v) (serTime w t v π)) :
    ∃ g, DetB (spec := spec) w M p o (serCodeL t o π).length (SerPreL w hb H R t v π) g (SerPostL w t v) (serTimeL w t v π) :=
  let ⟨g, hg⟩ := h; ⟨g, DetB.len_eq (hg.mono' (fun _ h => serPreL_toSerPre hl h) (fun _ _ _ hq => serPostL_of_serPost hl hq) ht.ge) (by rw [hcode])⟩

theorem ser_detL (hw : 0 < w) (hH : Fits w H) :
    ∀ (t : Ty S), tyLF t → ∀ (o : Nat) (π : List Bool) (v : t.denote), BlockAt p o (serCodeL t o π) →
      ∃ g, DetB (spec := spec) w M p o (serCodeL t o π).length (SerPreL w hb H R t v π) g (SerPostL w t v) (serTimeL w t v π)
  | .unit, _, o, π, v, _ => ser_leafL _ o π v rfl rfl rfl (MacroWord.Ser.ser_unit o π hb H R v)
  | .bool, _, o, π, v, hc => ser_leafL _ o π v rfl rfl rfl (MacroWord.Ser.ser_bool o π hb H R v hc hH)
  | .nat, _, o, π, v, hc => ser_leafL _ o π v rfl rfl rfl (MacroWord.Ser.ser_nat o π hb H R v hc hH)
  | .base b, _, o, π, v, hc => ser_leafL _ o π v rfl rfl rfl (MacroWord.Ser.ser_base hw o π hb H R b v hc hH)
  | .opt t, ht, o, π, v, hc => ser_optL hH o π t v hc (fun a o' h => ser_detL hw hH t ht o' _ a h)
  | .sum t u, ht, o, π, v, hc => ser_sumL hH o π t u v hc (fun a o' h => ser_detL hw hH t ht.1 o' _ a h) (fun a o' h => ser_detL hw hH u ht.2 o' _ a h)
  | .prod t u, ht, o, π, v, hc => ser_prodL o π t u v hc (fun a o' h => ser_detL hw hH t ht.1 o' _ a h) (fun a o' h => ser_detL hw hH u ht.2 o' _ a h)
  | .list t, ht, o, π, l, hc => let ⟨g, hg⟩ := ser_listL (spec := spec) (M := M) (hb := hb) (R := R) hw hH t ht o π l hc; ⟨g, DetB.len_eq hg (serCodeL_length _ _ _).symm⟩
  | .tbl _, ht, _, _, _, _ => ht.elim

end Main

/-! ## 6. Phase-level wrapper -/

section PhaseWrap

open Computational.Proofs.WordRAM.Compile.MacroWordCodecIface (serPhaseWrap serPhasePro serPhasePro_exec OutWord)
open Computational.Proofs.WordRAM.Compile.Phase (regC regOut regSt Repr_valFitsW)
open Computational.Proofs.WordRAM.Compile.ExprCompile (blockAt_cast)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)

variable [SigCodec S] {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)]

theorem serPhaseWrap_serOKP_list {w : Nat} (hw : 0 < w) (t : Ty S) (htl : tyLF t)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax tS : Nat)
    (hblk : BlockAt p o (serPhaseWrap w (fun o' => serCodeL t o' []) o))
    (P : t.denote → Prop) (tS0 hw0 : Nat) (hcap : tS0 + hw0 ≤ tS)
    (hbound : ∀ v c, P v → Phase.SerPre w sEnc HB Hmax tS t v c → serLenL w t v ≤ hw0 ∧ serTimeL w t v [] + 5 ≤ tS0) :
    CompileSim.SerOKP (spec := spec) w M sEnc p o (serSzL t [] + 5) HB Hmax tS t P
      (fun bs v => OutWord w t bs v ∧ ValFitsW w sEnc t v) := by
  refine ⟨tS0, hw0, hcap, fun v hP => ?_⟩
  by_cases hex : ∃ c, Phase.SerPre w sEnc HB Hmax tS t v c
  · obtain ⟨c₀, hc₀⟩ := hex; obtain ⟨hwords, htime⟩ := hbound v c₀ hP hc₀
    have hrC : rC = regC := rfl; simp only [serPhaseWrap] at hblk
    have hBody : BlockAt p (o + 5) (serCodeL t (o + 5) []) := blockAt_cast _ hblk.right (by simp [serPhasePro])
    have hSB : ∃ g, DetB (spec := spec) w M p (o + 5) (serSzL t [])
        (fun c => c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧ c.data.regs regHp = c.data.regs rC ∧
          Fits w (c.data.regs regHp) ∧ Repr w sEnc HB (c.data.regs regHp) c.data.mem t v (c.data.regs rR) ∧ Fits w (c.data.regs rC + serLenL w t v))
        g (SerPostL w t v) (serTimeL w t v []) := by
      refine det_param (spec := spec) _ (fun c => (c.data.regs regHp, c.data.regs rR))
        (fun P c => c.data.regs regHp = P.1 ∧ c.data.regs rR = P.2 ∧ c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
          c.data.regs regHp = c.data.regs rC ∧ Fits w (c.data.regs regHp) ∧ Repr w sEnc HB (c.data.regs regHp) c.data.mem t v (c.data.regs rR) ∧
          Fits w (c.data.regs rC + serLenL w t v)) (SerPostL w t v) (fun _ h => ⟨rfl, rfl, h⟩) fun ⟨H, R⟩ => ?_
      by_cases hH : Fits w H
      · obtain ⟨g, hg⟩ := ser_detL (spec := spec) (M := M) (p := p) (hb := HB) (H := H) (R := R) hw hH t htl (o + 5) [] v hBody
        exact ⟨g, DetB.len_eq (hg.mono' (fun _ ⟨eH, eR, h1, h0, hwr, hc, _, hrep, hf⟩ =>
          ⟨eR, h1, h0, hwr, by omega, trivial, by simpa [navFrom, eH, eR] using hrep, hf⟩) (fun _ _ _ hq _ => hq) le_rfl) (serCodeL_length t (o + 5) [])⟩
      · exact ⟨id, DetB.len_eq ⟨fun _ ⟨_, eH, _, _, _, _, _, hF, _⟩ _ _ => (hH (by simpa only [eH] using hF)).elim,
          fun _ ⟨_, eH, _, _, _, _, _, hF, _⟩ _ _ => (hH (by simpa only [eH] using hF)).elim⟩ (serCodeL_length t (o + 5) [])⟩
    obtain ⟨_, hSB⟩ := hSB
    have h1 := block_mono (straight_spec (spec := spec) w M p (serPhasePro w) o hblk.left)
      (Pre' := Phase.SerPre w sEnc HB Hmax tS t v) (Post' := fun c c1 => c1 = execs (serPhasePro w) c ∧ Phase.SerPre w sEnc HB Hmax tS t v c)
      (fun _ _ _ => by have hfw : Fits w w := Nat.lt_two_pow_self; have hf1 : Fits w 1 := Nat.one_lt_two_pow (by omega); simp [serPhasePro, SafeAll, Safe, hf1, Phase.fits_mono (Nat.zero_le 1) hf1, hfw])
      (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl
    have h12 := Templates.Common.det_seq h1 hSB fun c _ _ _ ⟨_, hR, hcur, _, hHmax, hF⟩ => by
      obtain ⟨hm, h1', h0', hwr, hR', _, hC, hhp, -, -, -⟩ := serPhasePro_exec w c
      exact ⟨h1', h0', hwr, by rw [hhp, hrC, hC, hcur], hhp ▸ Phase.fits_mono (by omega) hF, by rw [hm, hhp, hR']; exact hR, by rw [hrC, hC, hcur]; exact Phase.fits_mono (by omega) hF⟩
    rw [show (serPhasePro w).length + serSzL t [] = serSzL t [] + 5 by simp [serPhasePro]; omega] at h12
    refine ⟨_, block_mono h12 (fun _ _ h => h) ?_ (by dsimp only [serPhasePro, List.length]; omega)⟩
    rintro c c' - ⟨hR, -, -, -, -⟩ - ⟨-, rfl, -, ⟨ws, hl, hwsl, hm2, hC2, hK2⟩⟩; rw [hrC] at hm2 hC2
    obtain ⟨hm1, -, -, -, -, -, hC1, hhp1, hfp1, hst1, hout1⟩ := serPhasePro_exec w c
    exact ⟨ws, ⟨⟨ws, rfl, hl⟩, Repr_valFitsW w sEnc HB _ _ t v _ hR⟩, by omega, by rw [hm2, hm1, hC1], by rw [hC2, hC1, hwsl],
      by rw [hK2 regHp (by decide), hhp1], by rw [hK2 regFp (by decide), hfp1], by rw [hK2 regOut (by decide), hout1], by rw [hK2 regSt (by decide), hst1]⟩
  · exact ⟨id, fun _ ⟨_, hc⟩ _ _ => (hex ⟨_, hc⟩).elim, fun _ ⟨_, hc⟩ _ _ => (hex ⟨_, hc⟩).elim⟩

end PhaseWrap

/-! ## 7. Caps linear in the list-length bound `L` -/

section Caps

open Computational.Proofs.WordRAM.Compile.MacroWordFlatCodec (flatReprTS serLen_le_repr serLen_le_fits)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyAllBase SortLenLe)

variable [SigCodec S]

@[expose] def ListsLe (L : Nat) : (t : Ty S) → t.denote → Prop
  | .opt _, none => True | .opt t, some a => ListsLe L t a
  | .prod t u, v => ListsLe L t v.1 ∧ ListsLe L u v.2
  | .sum t _, .inl a => ListsLe L t a | .sum _ u, .inr b => ListsLe L u b
  | .list _, l => l.length ≤ L | _, _ => True

theorem sum_map_le_aux {α : Type} (f g : α → Nat) (c k : Nat) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ c + k * g a) → (l.map f).sum ≤ l.length * c + k * (l.map g).sum
  | [], _ => by simp
  | a :: l, h => by
      have := h a (by simp); have := sum_map_le_aux f g c k l (fun b hb => h b (by simp [hb]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.mul_add]; omega

theorem kd_pos (L d : Nat) : 1 ≤ (1 + L) * (2 + d) := Nat.mul_pos (by omega) (by omega)
theorem leaf_aux {a b c K : Nat} (hK : 0 < K) (h : a ≤ b + c) : a ≤ K * b + c := le_trans h (Nat.add_le_add_right (Nat.le_mul_of_pos_left b hK) c)
theorem step_aux {Bc Bp c0 K X Y : Nat} (hK : 0 < K) (hB : Bc + c0 ≤ Bp) (h : X ≤ K * Bc + Y + c0) : X ≤ K * Bp + Y := by
  have h1 := Nat.mul_le_mul_left K hB; have := Nat.le_mul_of_pos_left c0 hK; rw [Nat.mul_add] at h1; omega

theorem serLenL_le_repr {w hb hp L : Nat} {mem : Nat → Nat} :
    ∀ (t : Ty S) (v : t.denote) (x : Nat), ListsLe L t v → Repr w sEnc hb hp mem t v x →
      serLenL w t v ≤ tyNodes t * (1 + L) * (2 + (hp - hb))
  | .base _, v, x, _, hr | .unit, v, x, _, hr | .bool, v, x, _, hr | .nat, v, x, _, hr | .tbl _, v, x, _, hr => by
      have := serLen_le_repr _ v x hr; simp only [serLenL]; nlinarith
  | .opt _, none, _, _, _ => by simp only [serLenL, tyNodes]; rw [Nat.mul_assoc]; exact Nat.mul_pos (by omega) (kd_pos L _)
  | .opt t, some a, x, hL, hr => by have := serLenL_le_repr t a (mem x) hL hr.2.2.2; simp only [serLenL, tyNodes]; nlinarith
  | .prod t u, v, x, hL, hr => by have := serLenL_le_repr t v.1 (mem x) hL.1 hr.2.2.2.1; have := serLenL_le_repr u v.2 (mem (x + 1)) hL.2 hr.2.2.2.2; simp only [serLenL, tyNodes]; nlinarith
  | .sum t _, .inl a, x, hL, hr => by have ih := serLenL_le_repr t a (mem (x + 1)) hL hr.2.2.2.2; have := kd_pos L (hp - hb); simp only [serLenL, tyNodes]; rw [Nat.mul_assoc] at ih ⊢; generalize (1 + L) * (2 + (hp - hb)) = Y at *; nlinarith
  | .sum _ u, .inr b, x, hL, hr => by have ih := serLenL_le_repr u b (mem (x + 1)) hL hr.2.2.2.2; have := kd_pos L (hp - hb); simp only [serLenL, tyNodes]; rw [Nat.mul_assoc] at ih ⊢; generalize (1 + L) * (2 + (hp - hb)) = Y at *; nlinarith
  | .list t, l, _, hL, hr => by
      have hs := sum_map_le_aux (serLen w t) (fun _ => 0) (tyNodes t * (2 + (hp - hb))) 0 l
        (fun a ha => by obtain ⟨k, rfl⟩ := List.get_of_mem ha; exact (serLen_le_repr t _ _ (hr.2.2.2.2.2 k.1 k.2).2.2).trans (by simp))
      have := Nat.mul_le_mul_right (tyNodes t * (2 + (hp - hb))) hL
      simp only [serLenL, tyNodes, Nat.zero_mul, Nat.add_zero] at hs ⊢; nlinarith

theorem serTimeL_le (w L : Nat) : ∀ (t : Ty S) (v : t.denote) (π : List Bool), ListsLe L t v →
    serTimeL w t v π ≤ (1 + L) * (tyNodes t * (2 * π.length + 2 * tyNodes t + 8)) + 7 * serLenL w t v
  | .unit, v, π, _ | .bool, v, π, _ | .nat, v, π, _ | .base _, v, π, _ | .tbl _, v, π, _ => by
      simp only [serTimeL, serLenL]; exact leaf_aux (by omega) (MacroWord.Ser.serTime_le w _ v π)
  | .opt _, none, π, _ => by have := MacroWord.Ser.navCode_length_le π; simp only [serTimeL, tyNodes, serLenL]; exact step_aux (Bc := 0) (c0 := 2 * π.length + 10) (by omega) (by nlinarith) (by omega)
  | .opt t, some a, π, hL => by have := MacroWord.Ser.navCode_length_le π; have := serTimeL_le w L t a (π ++ [false]) hL; simp only [serTimeL, tyNodes, serLenL, List.length_append, List.length_singleton] at *; nlinarith
  | .sum t _, .inl a, π, hL => by have := MacroWord.Ser.navCode_length_le π; have := serTimeL_le w L t a (π ++ [true]) hL; simp only [serTimeL, tyNodes, serLenL, List.length_append, List.length_singleton] at *; exact step_aux (Bc := tyNodes t * (2 * (π.length + 1) + 2 * tyNodes t + 8)) (c0 := 2 * π.length + 10) (by omega) (by nlinarith) (by omega)
  | .sum _ u, .inr b, π, hL => by have := MacroWord.Ser.navCode_length_le π; have := serTimeL_le w L u b (π ++ [true]) hL; simp only [serTimeL, tyNodes, serLenL, List.length_append, List.length_singleton] at *; exact step_aux (Bc := tyNodes u * (2 * (π.length + 1) + 2 * tyNodes u + 8)) (c0 := 2 * π.length + 10) (by omega) (by nlinarith) (by omega)
  | .prod t u, v, π, hL => by
      have := serTimeL_le w L t v.1 (π ++ [false]) hL.1; have := serTimeL_le w L u v.2 (π ++ [true]) hL.2
      simp only [serTimeL, tyNodes, serLenL, List.length_append, List.length_singleton] at *
      exact step_aux (Bc := tyNodes t * (2 * (π.length + 1) + 2 * tyNodes t + 8) + tyNodes u * (2 * (π.length + 1) + 2 * tyNodes u + 8)) (c0 := 0) (by omega) (by nlinarith) (by rw [Nat.mul_add]; omega)
  | .list t, l, π, hL => by
      have := MacroWord.Ser.navCode_length_le π
      have hs := sum_map_le_aux (fun a => serTime w t a [] + 6) (serLen w t) (tyNodes t * (2 * tyNodes t + 8) + 6) 7 l
        (fun a _ => by have := MacroWord.Ser.serTime_le w t a []; simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at this; omega)
      have := Nat.mul_le_mul hL (by nlinarith : tyNodes t * (2 * tyNodes t + 8) + 6 ≤ (tyNodes t + 1) * (2 * π.length + 2 * (tyNodes t + 1) + 8))
      have : 2 * π.length + 2 ≤ (tyNodes t + 1) * (2 * π.length + 2 * (tyNodes t + 1) + 8) := by nlinarith
      simp only [serTimeL, tyNodes, serLenL] at hs ⊢; nlinarith

theorem serLenL_serTimeL_le_repr {w hb hp L nd m : Nat} {mem : Nat → Nat} (t : Ty S)
    (v : t.denote) (x : Nat) (hL : ListsLe L t v) (hr : Repr w sEnc hb hp mem t v x) (hnd : tyNodes t ≤ nd) (hm : hp - hb ≤ m) :
    serLenL w t v ≤ (1 + L) * (nd * (2 + m)) ∧ serTimeL w t v [] ≤ (1 + L) * flatReprTS nd m := by
  have := serLenL_le_repr t v x hL hr; have h2 := serTimeL_le w L t v [] hL
  have := Nat.mul_le_mul_left (1 + L) (Nat.mul_le_mul hnd (by omega : 2 + (hp - hb) ≤ 2 + m))
  have := Nat.mul_le_mul_left (1 + L) (Nat.mul_le_mul hnd (by omega : 2 * tyNodes t + 8 ≤ 2 * nd + 8))
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at h2; unfold flatReprTS; exact ⟨by nlinarith, by nlinarith⟩

theorem serLenL_le_fits {w K k B L : Nat} (hw : 0 < w) (hk : K ≤ k * w) :
    ∀ (t : Ty S) (v : t.denote), tyAllBase (SortLenLe K) t → ListsLe L t v → t.Fits B v →
      serLenL w t v ≤ tyNodes t * (1 + L) * (2 + k * (B + 1))
  | .base _, v, hK, _, hv | .unit, v, hK, _, hv | .bool, v, hK, _, hv | .nat, v, hK, _, hv | .tbl _, v, hK, _, hv => by
      have := serLen_le_fits hw hk _ v hK hv; simp only [serLenL]; nlinarith
  | .opt _, none, _, _, _ => by simp only [serLenL, tyNodes]; rw [Nat.mul_assoc]; exact Nat.mul_pos (by omega) (kd_pos L _)
  | .opt t, some a, hK, hL, hv => by have ih := serLenL_le_fits hw hk t a hK hL hv; have := kd_pos L (k * (B + 1)); simp only [serLenL, tyNodes]; rw [Nat.mul_assoc] at ih ⊢; generalize (1 + L) * (2 + k * (B + 1)) = Y at *; nlinarith
  | .prod t u, v, hK, hL, hv => by have ih1 := serLenL_le_fits hw hk t v.1 hK.1 hL.1 hv.1; have ih2 := serLenL_le_fits hw hk u v.2 hK.2 hL.2 hv.2; have := kd_pos L (k * (B + 1)); simp only [serLenL, tyNodes]; rw [Nat.mul_assoc] at ih1 ih2 ⊢; generalize (1 + L) * (2 + k * (B + 1)) = Y at *; nlinarith
  | .sum t _, .inl a, hK, hL, hv => by have ih := serLenL_le_fits hw hk t a hK.1 hL hv; have := kd_pos L (k * (B + 1)); simp only [serLenL, tyNodes]; rw [Nat.mul_assoc] at ih ⊢; generalize (1 + L) * (2 + k * (B + 1)) = Y at *; nlinarith
  | .sum _ u, .inr b, hK, hL, hv => by have ih := serLenL_le_fits hw hk u b hK.2 hL hv; have := kd_pos L (k * (B + 1)); simp only [serLenL, tyNodes]; rw [Nat.mul_assoc] at ih ⊢; generalize (1 + L) * (2 + k * (B + 1)) = Y at *; nlinarith
  | .list t, l, hK, hL, hv => by
      have hs := sum_map_le_aux (serLen w t) (fun _ => 0) (tyNodes t * (2 + k * (B + 1))) 0 l
        (fun a ha => (serLen_le_fits hw hk t a hK (hv.2 a ha)).trans (by simp))
      have := Nat.mul_le_mul_right (tyNodes t * (2 + k * (B + 1))) hL
      simp only [serLenL, tyNodes, Nat.zero_mul, Nat.add_zero] at hs ⊢
      have : 2 ≤ 2 + k * (B + 1) := Nat.le_add_right 2 _; generalize 2 + k * (B + 1) = D at *
      have : (tyNodes t + 1) * (1 + L) * D = tyNodes t * D + L * (tyNodes t * D) + (1 + L) * D := by ring
      have : 1 ≤ (1 + L) * D := Nat.mul_pos (by omega) (by omega); omega

theorem serLenL_serTimeL_le_fits {w K k B L nd : Nat} (hw : 0 < w) (hk : K ≤ k * w) (t : Ty S)
    (hK : tyAllBase (SortLenLe K) t) (v : t.denote) (hL : ListsLe L t v) (hv : t.Fits B v) (hnd : tyNodes t ≤ nd) :
    serLenL w t v ≤ (1 + L) * (nd * (2 + k * (B + 1))) ∧ serTimeL w t v [] ≤ (1 + L) * flatReprTS nd (k * (B + 1)) := by
  have := serLenL_le_fits hw hk t v hK hL hv; have h2 := serTimeL_le w L t v [] hL
  have := Nat.mul_le_mul_left (1 + L) (Nat.mul_le_mul_right (2 + k * (B + 1)) hnd)
  have := Nat.mul_le_mul_left (1 + L) (Nat.mul_le_mul hnd (by omega : 2 * tyNodes t + 8 ≤ 2 * nd + 8))
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at h2; unfold flatReprTS; exact ⟨by nlinarith, by nlinarith⟩

end Caps

/-! ## 8. Uniform-cap Phase wrapper -/

section PhaseRepr

open Computational.Proofs.WordRAM.Compile.MacroWordCodecIface (serPhaseWrap OutWord)
open Computational.Proofs.WordRAM.Compile.Phase (regX)
open Computational.Proofs.WordRAM.Compile.MacroWordFlatCodec (flatReprTS)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyAllBase SortLenLe)

variable [SigCodec S] {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)]

theorem serPhaseWrap_serOKP_list_repr {w nd m L : Nat} (hw : 0 < w) (t : Ty S) (htl : tyLF t)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax tS : Nat) (hnd : tyNodes t ≤ nd) (hm : Hmax - HB ≤ m)
    (htS : 2 * ((1 + L) * flatReprTS nd m + 5) ≤ tS)
    (hblk : BlockAt p o (serPhaseWrap w (fun o' => serCodeL t o' []) o)) :
    CompileSim.SerOKP (spec := spec) w M sEnc p o (serSzL t [] + 5) HB Hmax tS t (ListsLe L t)
      (fun bs v => OutWord w t bs v ∧ ValFitsW w sEnc t v) :=
  serPhaseWrap_serOKP_list (spec := spec) hw t htl M p o HB Hmax tS hblk (ListsLe L t)
    ((1 + L) * flatReprTS nd m + 5) ((1 + L) * flatReprTS nd m + 5) (by omega) fun v c hL ⟨hR, _, hHB, hHmax, _⟩ => by
      obtain ⟨h1, h2⟩ := serLenL_serTimeL_le_repr (m := m) t v (c.data.regs regX) hL hR hnd (by omega)
      have : nd * (2 + m) ≤ flatReprTS nd m := by unfold flatReprTS; nlinarith
      exact ⟨by nlinarith, by omega⟩

theorem serPhaseWrap_serOKP_list_fits {w K k B nd L : Nat} (hw : 0 < w) (hk : K ≤ k * w)
    (t : Ty S) (htl : tyLF t) (hK : tyAllBase (SortLenLe K) t)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax tS : Nat) (hnd : tyNodes t ≤ nd)
    (htS : 2 * ((1 + L) * flatReprTS nd (k * (B + 1)) + 5) ≤ tS)
    (hblk : BlockAt p o (serPhaseWrap w (fun o' => serCodeL t o' []) o)) :
    CompileSim.SerOKP (spec := spec) w M sEnc p o (serSzL t [] + 5) HB Hmax tS t
      (fun v => ListsLe L t v ∧ t.Fits B v) (fun bs v => OutWord w t bs v ∧ ValFitsW w sEnc t v) :=
  serPhaseWrap_serOKP_list (spec := spec) hw t htl M p o HB Hmax tS hblk _
    ((1 + L) * flatReprTS nd (k * (B + 1)) + 5) ((1 + L) * flatReprTS nd (k * (B + 1)) + 5) (by omega) fun v _ hP _ => by
      obtain ⟨h1, h2⟩ := serLenL_serTimeL_le_fits hw hk t hK v hP.1 hP.2 hnd
      have : nd * (2 + k * (B + 1)) ≤ flatReprTS nd (k * (B + 1)) := by unfold flatReprTS; generalize k * (B + 1) = m; nlinarith
      exact ⟨by nlinarith, by omega⟩

end PhaseRepr

end Computational.Proofs.WordRAM.Compile.MacroWordListCodec
