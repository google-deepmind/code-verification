/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser  -- proof-setup: allow-public-import

/-!
# Result deserializer (op-call templates, H7)

**Not trusted.**

`desCode t o ρ b` reads a loose word image (`Ty.LooseWordEnc`) of a value of flat type `t` from
the buffer at `rSB` and builds its heap representation at `regHp`, storing the result word into
the *destination cell* `D = navFrom mem rR ρ + b` (pre-order, destination passing: a node is
allocated and linked into its parent before its children are built, so every later destination
is reachable from the root slot `rR` by `navCode`). Blobs are copied, so the input buffer is dead
afterwards.

Main theorem `des_det`: `DesPre … → DesPost …`, deterministic, within `desTime t v ρ`; the heap
grows by exactly `desAlloc t v` words.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond Fits
  wordsFor writeWords unpackWords wordBits packBits natToBits)
open ReductionDsl (Sig Ty SigCodec)

open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (CopyInv NavIn copyLoop copy_det fits_mono navCode navCode_data navCode_safe navFrom navFrom_append rC rD rI rN rONE rR rSB rT rWR rX rZ set_mem set_regs writeWords_nil)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.Des

open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds goto_data)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append
  execs_append execs_cons execs_nil Repr_update AgreeOn Repr_stable Repr_mono)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_loop
  det_seq det_ite_true det_ite_false det_vac det_of)
open Computational.Proofs.WordRAM.Compile.MacroWord.Words (writeWords_out writeWords_in
  range_flatMap_eq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc iteC iteC_parts iteC_length
  det_param basePre wordsFor_split writeWords_cons writeWords_append writeWords_single)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open OracleComp OracleSpec

variable {S : Sig}

/-! ## 1. Code -/

/-- `rD := navFrom mem rR ρ + b` (the destination cell). -/
@[expose] def dstCode (ρ : List Bool) (b : Bool) : List (RAMInstr numRegs) :=
  navCode ρ ++ (if b then [.bin .add rD rX rONE] else [.copy rD rX])

/-- The destination cell of path `ρ ++ [b]`. -/
@[expose] def dst (mem : Nat → Nat) (R : Nat) (ρ : List Bool) (b : Bool) : Nat :=
  navFrom mem R ρ + if b then 1 else 0

/-- The deserializer of a flat type at offset `o`, with destination `dst mem rR ρ b`. -/
@[expose] def desCode : Ty S → Nat → List Bool → Bool → List (RAMInstr numRegs)
  | .unit, _, ρ, b => dstCode ρ b ++ [.store rD rZ]
  | .bool, _, ρ, b => dstCode ρ b ++ [.load rT rSB, .store rD rT, .bin .add rSB rSB rONE]
  | .nat, _, ρ, b => dstCode ρ b ++
      [.load rN rSB, .bin .add rSB rSB rONE, .load rT rSB, .bin .mul rT rT rN, .store rD rT,
        .bin .add rSB rSB rN]
  | .base _, o, ρ, b => dstCode ρ b ++
      ([.store rD regHp, .copy rC regHp, .copy rX rSB] ++ basePre ++
        copyLoop (o + (dstCode ρ b).length + 3 + basePre.length) ++
        [.copy rSB rX, .copy regHp rC])
  | .opt t, o, ρ, b => dstCode ρ b ++ ([.load rT rSB, .bin .add rSB rSB rONE] ++
      iteC (.eq rT rZ) (o + (dstCode ρ b).length + 2)
        (fun o' => [.store rD regHp, .bin .add regHp regHp rONE] ++
          desCode t (o' + 2) (ρ ++ [b]) false)
        (fun _ => [.store rD rZ]))
  | .sum t u, o, ρ, b => dstCode ρ b ++ ([.store rD regHp, .copy rN regHp,
      .bin .add regHp regHp rONE, .bin .add regHp regHp rONE, .load rT rSB, .store rN rT,
      .bin .add rSB rSB rONE] ++
      iteC (.eq rT rZ) (o + (dstCode ρ b).length + 7)
        (fun o' => desCode u o' (ρ ++ [b]) true)
        (fun o' => desCode t o' (ρ ++ [b]) true))
  | .prod t u, o, ρ, b => dstCode ρ b ++ ([.store rD regHp, .bin .add regHp regHp rONE,
      .bin .add regHp regHp rONE] ++
      (desCode t (o + (dstCode ρ b).length + 3) (ρ ++ [b]) false ++
        desCode u (o + (dstCode ρ b).length + 3 +
          (desCode t (o + (dstCode ρ b).length + 3) (ρ ++ [b]) false).length) (ρ ++ [b]) true))
  | .list _, _, _, _ => []
  | .tbl _, _, _, _ => []

/-! ## 2. Allocation, time -/

/-- Heap words allocated for `v : t`. -/
@[expose] def desAlloc [SigCodec S] (w : Nat) : (t : Ty S) → t.denote → Nat
  | .base b, v => 1 + wordsFor w (sEnc b v).length
  | .unit, _ => 0
  | .bool, _ => 0
  | .nat, _ => 0
  | .opt _, none => 0
  | .opt t, some a => 1 + desAlloc w t a
  | .prod t u, v => 2 + desAlloc w t v.1 + desAlloc w u v.2
  | .sum t _, .inl a => 2 + desAlloc w t a
  | .sum _ u, .inr b => 2 + desAlloc w u b
  | .list _, _ => 0
  | .tbl _, _ => 0

/-- Time of `desCode t _ ρ b` on `v`. -/
@[expose] def desTime [SigCodec S] (w : Nat) : (t : Ty S) → t.denote → List Bool → Bool → Nat
  | .unit, _, ρ, _ => (navCode ρ).length + 2
  | .bool, _, ρ, _ => (navCode ρ).length + 4
  | .nat, _, ρ, _ => (navCode ρ).length + 7
  | .base b, v, ρ, _ =>
      (navCode ρ).length + 1 + 3 + 6 + (1 + wordsFor w (sEnc b v).length) * 7 + 1 + 2
  | .opt _, none, ρ, _ => (navCode ρ).length + 1 + 2 + 3
  | .opt t, some a, ρ, b => (navCode ρ).length + 1 + 2 + 4 + desTime w t a (ρ ++ [b]) false
  | .sum t _, .inl a, ρ, b => (navCode ρ).length + 1 + 7 + 2 + desTime w t a (ρ ++ [b]) true
  | .sum _ u, .inr c, ρ, b => (navCode ρ).length + 1 + 7 + 2 + desTime w u c (ρ ++ [b]) true
  | .prod t u, v, ρ, b => (navCode ρ).length + 1 + 3 + desTime w t v.1 (ρ ++ [b]) false +
      desTime w u v.2 (ρ ++ [b]) true
  | .list _, _, _, _ => 0
  | .tbl _, _, _, _ => 0

section Basic

/-! ## 3. Basic lemmas -/

/-- Lowering `hb` keeps a flat representation. -/
theorem Repr_lower [SigCodec S] {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {mem : Nat → Nat} {hb hb' hp : Nat} (h : hb' ≤ hb) :
    ∀ (t : Ty S), tyFlat t → ∀ (v : t.denote) (x : Nat),
      Computational.Proofs.WordRAM.Compile.Interface.Repr w enc hb hp mem t v x → Computational.Proofs.WordRAM.Compile.Interface.Repr w enc hb' hp mem t v x
  | .base _, _, _, _, hr => ⟨hr.1, hr.2.1, hr.2.2.1, by have := hr.2.2.2.1; omega, hr.2.2.2.2⟩
  | .unit, _, _, _, hr => hr
  | .bool, _, _, _, hr => hr
  | .nat, _, _, _, hr => hr
  | .opt _, _, none, _, hr => hr
  | .opt t, ht, some a, _, hr =>
      ⟨hr.1, by have := hr.2.1; omega, hr.2.2.1, Repr_lower h t ht a _ hr.2.2.2⟩
  | .prod t u, ht, v, _, hr =>
      ⟨hr.1, by have := hr.2.1; omega, hr.2.2.1, Repr_lower h t ht.1 _ _ hr.2.2.2.1,
        Repr_lower h u ht.2 _ _ hr.2.2.2.2⟩
  | .sum t _, ht, .inl a, _, hr =>
      ⟨hr.1, by have := hr.2.1; omega, hr.2.2.1, hr.2.2.2.1, Repr_lower h t ht.1 a _ hr.2.2.2.2⟩
  | .sum _ u, ht, .inr a, _, hr =>
      ⟨hr.1, by have := hr.2.1; omega, hr.2.2.1, hr.2.2.2.1, Repr_lower h u ht.2 a _ hr.2.2.2.2⟩

theorem NavIn_mono {mem : Nat → Nat} {hp hp' : Nat} (h : hp ≤ hp') :
    ∀ (x : Nat) (π : List Bool), NavIn mem hp x π → NavIn mem hp' x π
  | _, [], _ => trivial
  | _, _ :: π, hn => ⟨by have := hn.1; omega, NavIn_mono h _ π hn.2⟩

/-- The canonical limbs of a fitting `nat`. -/
theorem packBits_natToBits {W n : Nat} (hW : 0 < W) (hn : n < 2 ^ W) :
    packBits W (natToBits n) = if n = 0 then [] else [n] := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp only [natToBits, packBits, List.length_nil, wordsFor]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), Nat.div_eq_of_lt (by omega)]
    rfl
  · have hl := DslWordCodecProofs.natToBits_length_le_of_lt W n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hwf : wordsFor W (natToBits (k + 1)).length = 1 := by
      have hl0 : 0 < (natToBits (k + 1)).length := by simp [natToBits]
      unfold wordsFor
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    have hne : natToBits (k + 1) ≠ [] := by simp [natToBits]
    unfold packBits; rw [hwf]
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    rw [hx]
    simp only [MainSecurity.packBitsAux, Nat.add_one_ne_zero, ite_false]
    rw [← hx, List.take_of_length_le hl,
      Computational.Proofs.MainSecurity.BitCodecProofs.bitsToNat_natToBits]

/-! ## 4. Increasing paths -/

/-- `NavIn` with strictly increasing cells: every read cell lies below the next node. Pre-order
allocation makes every live path increasing, so a write at the destination of a path does not
disturb the path itself. -/
@[expose] def NavInc (mem : Nat → Nat) (hp : Nat) : Nat → List Bool → Prop
  | _, [] => True
  | x, b :: π => x + (if b then 1 else 0) < hp ∧
      x + (if b then 1 else 0) < mem (x + if b then 1 else 0) ∧
      NavInc mem hp (mem (x + if b then 1 else 0)) π

theorem NavInc.navIn {mem : Nat → Nat} {hp : Nat} :
    ∀ (x : Nat) (π : List Bool), NavInc mem hp x π → NavIn mem hp x π
  | _, [], _ => trivial
  | _, _ :: π, h => ⟨h.1, NavInc.navIn _ π h.2.2⟩

theorem navFrom_ge {mem : Nat → Nat} {hp : Nat} :
    ∀ (x : Nat) (π : List Bool), NavInc mem hp x π → x ≤ navFrom mem x π
  | _, [], _ => le_rfl
  | x, b :: π, h => by
      have := navFrom_ge _ π h.2.2
      have h2 := h.2.1
      simp only [navFrom]
      cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h2 this ⊢ <;> omega

/-- Navigation of an increasing path only reads cells below its end. -/
theorem navInc_stable {mem mem' : Nat → Nat} {hp : Nat} :
    ∀ (x : Nat) (π : List Bool), NavInc mem hp x π →
      (∀ a, a < navFrom mem x π → mem' a = mem a) →
      navFrom mem' x π = navFrom mem x π ∧ NavInc mem' hp x π
  | _, [], _, _ => ⟨rfl, trivial⟩
  | x, b :: π, h, hm => by
      have hge := navFrom_ge _ π h.2.2
      have e : mem' (x + if b then 1 else 0) = mem (x + if b then 1 else 0) :=
        hm _ (by simp only [navFrom] at hge ⊢; have := h.2.1; omega)
      have ih := navInc_stable _ π h.2.2 (fun a ha => hm a (by simpa [navFrom] using ha))
      simp only [navFrom, NavInc, e]
      exact ⟨ih.1, h.1, h.2.1, ih.2⟩

theorem navInc_mono {mem : Nat → Nat} {hp hp' : Nat} (h : hp ≤ hp') :
    ∀ (x : Nat) (π : List Bool), NavInc mem hp x π → NavInc mem hp' x π
  | _, [], _ => trivial
  | _, _ :: π, hn => ⟨by have := hn.1; omega, hn.2.1, navInc_mono h _ π hn.2.2⟩

theorem navInc_append (mem : Nat → Nat) (hp : Nat) : ∀ (x : Nat) (π : List Bool) (b : Bool),
    NavInc mem hp x π → navFrom mem x π + (if b then 1 else 0) < hp →
    navFrom mem x π + (if b then 1 else 0) < mem (navFrom mem x π + if b then 1 else 0) →
    NavInc mem hp x (π ++ [b])
  | _, [], _, _, h, h' => ⟨h, h', trivial⟩
  | _, _ :: π, b, h, h', h'' => ⟨h.1, h.2.1, navInc_append mem hp _ π b h.2.2 h' h''⟩

theorem dst_append (mem : Nat → Nat) (R : Nat) (ρ : List Bool) (b b' : Bool) :
    dst mem R (ρ ++ [b]) b' = mem (dst mem R ρ b) + if b' then 1 else 0 := by
  simp only [dst, navFrom_append]

/-! ## 5. Contract -/

/-- Entry of `desCode t o ρ b` reading the words `ws` at `rSB`; `D = dst mem R ρ b`. -/
structure DesPre [SigCodec S] (w R : Nat) (t : Ty S) (v : t.denote) (ρ : List Bool) (b : Bool)
    (ws : List Nat) (c : RAMCfg numRegs) : Prop where
  hR : c.data.regs rR = R
  one : c.data.regs rONE = 1
  zero : c.data.regs rZ = 0
  wr : c.data.regs rWR = w
  nav : NavInc c.data.mem (c.data.regs regHp) R ρ
  dlt : dst c.data.mem R ρ b < c.data.regs regHp
  sb : c.data.regs rSB + ws.length ≤ c.data.regs regHp
  dsb : dst c.data.mem R ρ b + 1 ≤ c.data.regs rSB ∨ c.data.regs rSB + ws.length ≤ dst c.data.mem R ρ b
  buf : ∀ i (hi : i < ws.length), c.data.mem (c.data.regs rSB + i) = ws[i]
  fit : Fits w (c.data.regs regHp + desAlloc w t v + 2)

/-- Exit: `v` is represented at `D` in the fresh window `[hp, hp + desAlloc)`; only `D` and the
window are written; `rSB` has consumed `ws`. -/
@[expose] def DesPost [SigCodec S] (w R : Nat) (t : Ty S) (v : t.denote) (ρ : List Bool) (b : Bool)
    (ws : List Nat) (c c' : RAMCfg numRegs) : Prop :=
  let D := dst c.data.mem R ρ b
  let h := c.data.regs regHp
  c'.data.regs regHp = h + desAlloc w t v ∧
  c'.data.regs rSB = c.data.regs rSB + ws.length ∧
  Computational.Proofs.WordRAM.Compile.Interface.Repr w sEnc h (h + desAlloc w t v) c'.data.mem t v (c'.data.mem D) ∧
  (∀ a, a ≠ D → (a < h ∨ h + desAlloc w t v ≤ a) → c'.data.mem a = c.data.mem a) ∧
  ∀ i, i ≠ rX → i ≠ rC → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ regHp →
    c'.data.regs i = c.data.regs i

/-! ## 6. The destination prefix -/

theorem dstCode_data (ρ : List Bool) (b : Bool) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs (dstCode ρ b) c).data.mem = c.data.mem ∧
    (execs (dstCode ρ b) c).data.regs rD = dst c.data.mem (c.data.regs rR) ρ b ∧
    ∀ i, i ≠ rX → i ≠ rD → (execs (dstCode ρ b) c).data.regs i = c.data.regs i := by
  have hd := navCode_data ρ c h1
  cases b <;>
  · simp only [dstCode, dst, Bool.false_eq_true, ite_true, ite_false, execs_append, execs_cons,
      execs_nil]
    simp only [exec, hd, set_regs, set_mem, Function.update_apply, MainSecurity.RAMBinOp.eval]
    refine ⟨trivial, by simp [h1], fun i a d => by simp [a, d]⟩

theorem dstCode_safe (w hp : Nat) (hfit : Fits w hp) (ρ : List Bool) (b : Bool) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) (hn : NavIn c.data.mem hp (c.data.regs rR) ρ)
    (hd : dst c.data.mem (c.data.regs rR) ρ b < hp) :
    SafeAll w (dstCode ρ b) c := by
  rw [dstCode, safeAll_append]
  refine ⟨navCode_safe w hp hfit ρ c h1 hn, ?_⟩
  have e := navCode_data ρ c h1
  cases b
  · simp [SafeAll, Safe]
  · simp only [dst, ite_true] at hd
    simp only [ite_true, SafeAll, Safe, e, set_regs, Function.update_apply, MainSecurity.RAMBinOp.eval, and_true]
    simp [h1]; exact fits_mono hfit hd.le

theorem dstCode_length (ρ : List Bool) (b : Bool) : (dstCode ρ b).length = (navCode ρ).length + 1 := by
  cases b <;> simp [dstCode]

end Basic

/-! ## 7. Leaf cases -/

section Leaves

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} [SigCodec S]

theorem desPre_safe_dst {R : Nat} {t : Ty S} {v : t.denote} {ρ : List Bool} {b : Bool}
    {ws : List Nat} {c : RAMCfg numRegs} (h : DesPre w R t v ρ b ws c) :
    SafeAll w (dstCode ρ b) c :=
  dstCode_safe w (c.data.regs regHp) (fits_mono h.fit (by omega)) ρ b c h.one
    (h.hR ▸ h.nav.navIn _ _) (h.hR ▸ h.dlt)

theorem des_unit (o : Nat) (ρ : List Bool) (b : Bool) (R : Nat) (v : Unit) (ws : List Nat)
    (henc : (ReductionDsl.Ty.unit (S := S)).LooseWordEnc w v ws)
    (hcode : BlockAt p o (desCode (S := S) .unit o ρ b)) :
    ∃ g, DetB (spec := spec) w M p o (desCode (S := S) .unit o ρ b).length
      (DesPre w R (ReductionDsl.Ty.unit (S := S)) v ρ b ws) g (DesPost w R (ReductionDsl.Ty.unit (S := S)) v ρ b ws)
      (desTime w (ReductionDsl.Ty.unit (S := S)) v ρ b) := by
  have hws : ws = [] := henc
  subst hws
  refine ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcode).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) (by simp [desCode, desTime, dstCode_length])⟩
  · simp only [desCode]; rw [safeAll_append]
    exact ⟨desPre_safe_dst hc, by simp [SafeAll, Safe]⟩
  · obtain ⟨m1, d1, r1⟩ := dstCode_data ρ b c hc.one
    simp only [desCode, execs_append, execs_cons, execs_nil, exec, m1, d1, hc.hR,
      r1 rZ (by decide) (by decide), hc.zero]
    refine ⟨by simp (config := {decide := true}) [r1 regHp (by decide) (by decide), desAlloc],
      by simp [r1 rSB (by decide) (by decide)], ?_, ?_, ?_⟩
    · simp [Computational.Proofs.WordRAM.Compile.Interface.Repr]
    · intro a ha _; simp [ha]
    · intro i a _ _ _ d _ _ _; simp [r1 i a d]

theorem des_bool (o : Nat) (ρ : List Bool) (b : Bool) (R : Nat) (v : Bool) (ws : List Nat)
    (henc : (ReductionDsl.Ty.bool (S := S)).LooseWordEnc w v ws)
    (hcode : BlockAt p o (desCode (S := S) .bool o ρ b)) :
    ∃ g, DetB (spec := spec) w M p o (desCode (S := S) .bool o ρ b).length
      (DesPre w R (ReductionDsl.Ty.bool (S := S)) v ρ b ws) g (DesPost w R (ReductionDsl.Ty.bool (S := S)) v ρ b ws)
      (desTime w (ReductionDsl.Ty.bool (S := S)) v ρ b) := by
  have hws : ws = [if v then 1 else 0] := henc
  subst hws
  refine ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcode).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) (by simp [desCode, desTime, dstCode_length])⟩
  · simp only [desCode]; rw [safeAll_append]
    refine ⟨desPre_safe_dst hc, ?_⟩
    obtain ⟨m1, d1, r1⟩ := dstCode_data ρ b c hc.one
    have hsb := hc.sb; have hf := hc.fit
    simp only [SafeAll, Safe, exec, set_regs, Function.update_apply, MainSecurity.RAMBinOp.eval, true_and,
      and_true]
    simp [r1 rSB (by decide) (by decide), r1 rONE (by decide) (by decide), hc.one]
    exact fits_mono hf (by simp at hsb; omega)
  · obtain ⟨m1, d1, r1⟩ := dstCode_data ρ b c hc.one
    have hb0 := hc.buf 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hb0
    simp only [desCode, execs_append, execs_cons, execs_nil, exec, set_regs, set_mem,
      Function.update_apply, MainSecurity.RAMBinOp.eval]
    refine ⟨by simp (config := {decide := true}) [r1 regHp (by decide) (by decide), desAlloc],
      by simp [r1 rSB (by decide) (by decide), r1 rONE (by decide) (by decide), hc.one], ?_, ?_, ?_⟩
    · simp [Computational.Proofs.WordRAM.Compile.Interface.Repr, m1, d1, hc.hR,
        r1 rSB (by decide) (by decide), hb0]
    · intro a ha _; simp [d1, hc.hR, ha, m1]
    · intro i a _ t _ d _ s _; simp [r1 i a d, t, s]

/-- The word image of a fitting `nat`. -/
theorem nat_ws {n : Nat} {ws : List Nat} (hw : 0 < w) (hn : Fits w n)
    (henc : (ReductionDsl.Ty.nat (S := S)).LooseWordEnc w n ws) : (n = 0 ∧ ws = [0]) ∨ ws = [1, n] := by
  rcases henc with h | ⟨-, h⟩
  · rw [packBits_natToBits hw hn] at h
    by_cases h0 : n = 0
    · left; simp [h0] at h; exact ⟨h0, h⟩
    · right; simp [h0] at h; exact h
  · exact Or.inr h

theorem des_nat (hw : 0 < w) (o : Nat) (ρ : List Bool) (b : Bool) (R : Nat) (v : Nat)
    (ws : List Nat) (henc : (ReductionDsl.Ty.nat (S := S)).LooseWordEnc w v ws) (hv : Fits w v)
    (hcode : BlockAt p o (desCode (S := S) .nat o ρ b)) :
    ∃ g, DetB (spec := spec) w M p o (desCode (S := S) .nat o ρ b).length
      (DesPre w R (ReductionDsl.Ty.nat (S := S)) v ρ b ws) g (DesPost w R (ReductionDsl.Ty.nat (S := S)) v ρ b ws)
      (desTime w (ReductionDsl.Ty.nat (S := S)) v ρ b) := by
  have hws := nat_ws hw hv henc
  refine ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcode).mono'
    (fun c hc => ?_) (fun c _ hc _ => ?_) (by simp [desCode, desTime, dstCode_length])⟩
  · simp only [desCode]; rw [safeAll_append]
    refine ⟨desPre_safe_dst hc, ?_⟩
    obtain ⟨m1, d1, r1⟩ := dstCode_data ρ b c hc.one
    have hsb := hc.sb; have hf := hc.fit
    have hb0 := hc.buf 0 (by rcases hws with ⟨-, h⟩ | h <;> simp [h])
    simp only [SafeAll, Safe, exec, set_regs, set_mem, Function.update_apply, MainSecurity.RAMBinOp.eval,
      true_and, and_true]
    simp [r1 rSB (by decide) (by decide), r1 rONE (by decide) (by decide), hc.one, m1]
    rcases hws with ⟨rfl, rfl⟩ | rfl
    · simp at hb0 hsb; simp [hb0]
      refine ⟨fits_mono hf (by omega), by simp [Fits], fits_mono hf (by omega)⟩
    · have hb1 := hc.buf 1 (by simp)
      simp at hb0 hb1 hsb; simp [hb0, hb1]
      exact ⟨fits_mono hf (by omega), hv, fits_mono hf (by omega)⟩
  · obtain ⟨m1, d1, r1⟩ := dstCode_data ρ b c hc.one
    have hb0 := hc.buf 0 (by rcases hws with ⟨-, h⟩ | h <;> simp [h])
    simp only [desCode, execs_append, execs_cons, execs_nil, exec, set_regs, set_mem,
      Function.update_apply, MainSecurity.RAMBinOp.eval]
    rcases hws with ⟨rfl, rfl⟩ | rfl
    · simp at hb0
      refine ⟨by simp (config := {decide := true}) [r1 regHp (by decide) (by decide), desAlloc],
        by simp [r1 rSB (by decide) (by decide), r1 rONE (by decide) (by decide), hc.one, m1, hb0],
        ?_, ?_, ?_⟩
      · simp [Computational.Proofs.WordRAM.Compile.Interface.Repr, m1, d1, hc.hR,
          r1 rSB (by decide) (by decide), hb0, Fits]
      · intro a ha _; simp [d1, hc.hR, ha, m1]
      · intro i a _ t _ d n s _; simp [r1 i a d, t, s, n]
    · have hb1 := hc.buf 1 (by simp)
      simp at hb0 hb1
      refine ⟨by simp (config := {decide := true}) [r1 regHp (by decide) (by decide), desAlloc],
        by simp [r1 rSB (by decide) (by decide), r1 rONE (by decide) (by decide), hc.one, m1, hb0],
        ?_, ?_, ?_⟩
      · simp [Computational.Proofs.WordRAM.Compile.Interface.Repr, m1, d1, hc.hR,
          r1 rSB (by decide) (by decide), r1 rONE (by decide) (by decide), hc.one, hb0, hb1, hv]
      · intro a ha _; simp [d1, hc.hR, ha, m1]
      · intro i a _ t _ d n s _; simp [r1 i a d, t, s, n]

end Leaves

/-! ## 8. Blobs -/

section Blob

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} [SigCodec S]

theorem basePre_data (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs basePre c).data.mem = c.data.mem ∧
    (execs basePre c).data.regs rI =
      c.data.mem (c.data.regs rX) / c.data.regs rWR +
        c.data.mem (c.data.regs rX) % c.data.regs rWR /
          (c.data.mem (c.data.regs rX) % c.data.regs rWR) + 1 ∧
    ∀ i, i ≠ rT → i ≠ rI → (execs basePre c).data.regs i = c.data.regs i := by
  simp only [basePre, execs_cons, execs_nil, exec, set_regs, set_mem, Function.update_apply,
    MainSecurity.RAMBinOp.eval]
  refine ⟨by simp, by simp [h1], fun i a b => by simp [a, b]⟩

theorem basePre_safe' (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) (hw : c.data.regs rWR = w)
    (hwpos : 0 < w) (hnf : Fits w (c.data.mem (c.data.regs rX)))
    (hK : Fits w (wordsFor w (c.data.mem (c.data.regs rX)) + 1)) : SafeAll w basePre c := by
  generalize hnn : c.data.mem (c.data.regs rX) = n at hnf hK
  rw [wordsFor_split hwpos] at hK
  simp only [basePre, SafeAll, Safe, exec, set_regs, Function.update_apply, MainSecurity.RAMBinOp.eval]
  simp [hw, h1, hnn]
  refine ⟨fits_mono hnf (Nat.div_le_self _ _), fits_mono hnf (Nat.mod_le _ _),
    fits_mono hnf ((Nat.div_le_self _ _).trans (Nat.mod_le _ _)), fits_mono hK (by omega), hK⟩

/-- The copy loop as a block whose parameters are read off the entry registers. -/
theorem copy_block (o K : Nat) (hB : BlockAt p o (copyLoop o)) :
    ∃ g, DetB (spec := spec) w M p o 7
      (fun c => c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧
        c.data.regs rX + K ≤ c.data.regs rC ∧ Fits w (c.data.regs rC + K) ∧ c.data.regs rI = K) g
      (fun c c' => CopyInv (c.data.regs rX) (c.data.regs rC) K c.data.mem c.data.regs 0 c')
      (K * 7 + 1) := by
  let φ : RAMCfg numRegs → Nat × Nat × (Nat → Nat) × (Fin numRegs → Nat) :=
    fun c => (c.data.regs rX, c.data.regs rC, c.data.mem, c.data.regs)
  let facts : Nat × Nat × (Nat → Nat) × (Fin numRegs → Nat) → Prop :=
    fun a => a.2.2.2 rONE = 1 ∧ a.2.2.2 rZ = 0 ∧ a.1 + K ≤ a.2.1 ∧ Fits w (a.2.1 + K)
  exact det_param (spec := spec) (w := w) (M := M) (p := p) (o := o) (len := 7) (t := K * 7 + 1)
    _ φ (fun a c => facts a ∧ CopyInv a.1 a.2.1 K a.2.2.1 a.2.2.2 K c)
    (fun c c' => CopyInv (φ c).1 (φ c).2.1 K (φ c).2.2.1 (φ c).2.2.2 0 c')
    (fun c h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, le_rfl, h.2.2.2.2, by simp [φ], by simp [φ],
      fun _ _ _ _ _ => rfl, by simp [φ, writeWords_nil]⟩)
    (fun a => by
      by_cases hf : facts a
      · obtain ⟨g, hg⟩ := copy_det (spec := spec) (w := w) (M := M) (p := p) _ hB a.1 a.2.1 K
          a.2.2.1 a.2.2.2 hf.1 hf.2.1 hf.2.2.1 hf.2.2.2
        exact ⟨g, hg.mono' (fun c h => h.2) (fun c _ _ hq he => he ▸ hq) le_rfl⟩
      · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) _ 7 (K * 7 + 1) id
          (fun _ _ => True)).mono' (fun c h => hf h.1) (fun c _ h _ => absurd h.1 hf) le_rfl⟩)

/-- The blob prefix: destination, link, `rC := hp`, `rX := rSB`, `rI := 1 + wordsFor`. -/
@[expose] def baseA (ρ : List Bool) (b : Bool) : List (RAMInstr numRegs) :=
  dstCode ρ b ++ ([.store rD regHp, .copy rC regHp, .copy rX rSB] ++ basePre)

theorem baseA_data (ρ : List Bool) (b : Bool) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    let D := dst c.data.mem (c.data.regs rR) ρ b
    let m1 := Function.update c.data.mem D (c.data.regs regHp)
    let n := m1 (c.data.regs rSB)
    (execs (baseA ρ b) c).data.mem = m1 ∧
    (execs (baseA ρ b) c).data.regs rC = c.data.regs regHp ∧
    (execs (baseA ρ b) c).data.regs rX = c.data.regs rSB ∧
    (execs (baseA ρ b) c).data.regs rI =
      n / c.data.regs rWR + n % c.data.regs rWR / (n % c.data.regs rWR) + 1 ∧
    (execs (baseA ρ b) c).data.regs rD = D ∧
    ∀ i, i ≠ rX → i ≠ rC → i ≠ rT → i ≠ rI → i ≠ rD →
      (execs (baseA ρ b) c).data.regs i = c.data.regs i := by
  intro D m1 n
  obtain ⟨m0, d0, r0⟩ := dstCode_data ρ b c h1
  have e : execs (baseA ρ b) c = execs basePre (execs [.store rD regHp, .copy rC regHp,
      .copy rX rSB] (execs (dstCode ρ b) c)) := by
    simp only [baseA, execs_append]
  set c2 := execs [.store rD regHp, .copy rC regHp, .copy rX rSB] (execs (dstCode ρ b) c) with hc2
  have h2m : c2.data.mem = m1 := by
    simp only [hc2, execs_cons, execs_nil, exec, set_mem, m0, d0,
      r0 regHp (by decide) (by decide), m1, D]
  have h2r : ∀ i, c2.data.regs i = if i = rX then c.data.regs rSB else if i = rC then
      c.data.regs regHp else if i = rD then D else c.data.regs i := by
    intro i
    simp only [hc2, execs_cons, execs_nil, exec, set_regs, Function.update_apply]
    by_cases a : i = rX
    · subst a; simp (config := {decide := true}) [r0 rSB (by decide) (by decide)]
    · by_cases b' : i = rC
      · subst b'; simp (config := {decide := true}) [r0 regHp (by decide) (by decide)]
      · by_cases d : i = rD
        · subst d; simp (config := {decide := true}) [d0, D]
        · simp [a, b', d, r0 i a d]
  have h21 : c2.data.regs rONE = 1 := by rw [h2r]; simp (config := {decide := true}) [h1]
  obtain ⟨pm, pI, pr⟩ := basePre_data c2 h21
  rw [e]
  refine ⟨by rw [pm, h2m], ?_, ?_, ?_, ?_, fun i a b' t ii d => ?_⟩
  · rw [pr _ (by decide) (by decide), h2r]; simp (config := {decide := true})
  · rw [pr _ (by decide) (by decide), h2r]; simp (config := {decide := true})
  · rw [pI, h2m, h2r, h2r]; simp (config := {decide := true}) [n]
  · rw [pr _ (by decide) (by decide), h2r]; simp (config := {decide := true})
  · rw [pr i t ii, h2r]; simp [a, b', d]

theorem baseA_safe (hwpos : 0 < w) (ρ : List Bool) (b : Bool) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) (hw : c.data.regs rWR = w)
    (hfit : Fits w (c.data.regs regHp))
    (hn : NavIn c.data.mem (c.data.regs regHp) (c.data.regs rR) ρ)
    (hd : dst c.data.mem (c.data.regs rR) ρ b < c.data.regs regHp)
    (hnf : Fits w (Function.update c.data.mem (dst c.data.mem (c.data.regs rR) ρ b)
      (c.data.regs regHp) (c.data.regs rSB)))
    (hK : Fits w (wordsFor w (Function.update c.data.mem (dst c.data.mem (c.data.regs rR) ρ b)
      (c.data.regs regHp) (c.data.regs rSB)) + 1)) :
    SafeAll w (baseA ρ b) c := by
  obtain ⟨m0, d0, r0⟩ := dstCode_data ρ b c h1
  rw [baseA, safeAll_append, safeAll_append]
  refine ⟨dstCode_safe w _ hfit ρ b c h1 hn hd, by simp [SafeAll, Safe], ?_⟩
  set c2 := execs [.store rD regHp, .copy rC regHp, .copy rX rSB] (execs (dstCode ρ b) c) with hc2
  have h2m : c2.data.mem = Function.update c.data.mem (dst c.data.mem (c.data.regs rR) ρ b)
      (c.data.regs regHp) := by
    simp only [hc2, execs_cons, execs_nil, exec, set_mem, m0, d0, r0 regHp (by decide) (by decide)]
  have h2r : ∀ i, i ≠ rX → i ≠ rC → i ≠ rD → c2.data.regs i = c.data.regs i := by
    intro i a b' d
    simp only [hc2, execs_cons, execs_nil, exec, set_regs, Function.update_apply]
    simp [a, b', r0 i a d]
  have h2x : c2.data.regs rX = c.data.regs rSB := by
    simp only [hc2, execs_cons, execs_nil, exec, set_regs, Function.update_apply]
    simp (config := {decide := true}) [r0 rSB (by decide) (by decide)]
  refine basePre_safe' c2 (by rw [h2r _ (by decide) (by decide) (by decide), h1])
    (by rw [h2r _ (by decide) (by decide) (by decide), hw]) hwpos ?_ ?_
  · rw [h2x, h2m]; exact hnf
  · rw [h2x, h2m]; exact hK

theorem des_base (hwpos : 0 < w) (o : Nat) (ρ : List Bool) (b : Bool) (R : Nat) (bs : S.Base)
    (v : S.den bs) (ws : List Nat) (henc : (ReductionDsl.Ty.base bs).LooseWordEnc w v ws)
    (hv : Fits w (sEnc bs v).length)
    (hcode : BlockAt p o (desCode (S := S) (.base bs) o ρ b)) :
    ∃ g, DetB (spec := spec) w M p o (desCode (S := S) (.base bs) o ρ b).length
      (DesPre w R (ReductionDsl.Ty.base bs) v ρ b ws) g (DesPost w R (ReductionDsl.Ty.base bs) v ρ b ws)
      (desTime w (ReductionDsl.Ty.base bs) v ρ b) := by
  obtain ⟨pw, hws, hpl, hpb⟩ := henc
  set n := (sEnc bs v).length with hn_def
  have hn' : ((ReductionDsl.SigCodec.codec bs).encode v).length = n := rfl
  rw [hn'] at hws hpl hpb
  set K := 1 + wordsFor w n with hK_def
  have hwl : ws.length = K := by rw [hws]; simp [hpl, K]; omega
  have hsplit : desCode (S := S) (.base bs) o ρ b =
      baseA ρ b ++ copyLoop (o + (baseA ρ b).length) ++ [.copy rSB rX, .copy regHp rC] := by
    simp only [desCode, baseA, List.append_assoc, List.length_append]
    congr 3
  rw [hsplit] at hcode
  have hcA : BlockAt p o (baseA ρ b) := hcode.left.left
  have hcB : BlockAt p (o + (baseA ρ b).length) (copyLoop (o + (baseA ρ b).length)) :=
    hcode.left.right
  have hcC : BlockAt p (o + (baseA ρ b).length + 7) [.copy rSB rX, .copy regHp rC] := by
    have := hcode.right; simpa [Nat.add_assoc] using this
  -- facts at entry
  have entry : ∀ c, DesPre w R (ReductionDsl.Ty.base bs) v ρ b ws c →
      let D := dst c.data.mem R ρ b
      let m1 := Function.update c.data.mem D (c.data.regs regHp)
      (∀ i (hi : i < ws.length), m1 (c.data.regs rSB + i) = ws[i]) ∧
      m1 (c.data.regs rSB) = n ∧ c.data.regs rSB + K ≤ c.data.regs regHp ∧
      Fits w (c.data.regs regHp + K + 1) ∧ 0 < c.data.regs regHp := by
    intro c hc D m1
    have hb' : ∀ i (hi : i < ws.length), m1 (c.data.regs rSB + i) = ws[i] := by
      intro i hi
      have hne : c.data.regs rSB + i ≠ D := by have := hc.dsb; omega
      simp only [m1, Function.update_of_ne hne]; exact hc.buf i hi
    refine ⟨hb', ?_, by have := hc.sb; omega, ?_, by have := hc.dlt; omega⟩
    · have := hb' 0 (by omega); simp only [Nat.add_zero] at this; rw [this]; simp [hws]
    · have := hc.fit; simp only [desAlloc] at this
      exact fits_mono this (by rw [← hn_def]; omega)
  obtain ⟨gB, dB⟩ := copy_block (spec := spec) (w := w) (M := M) (p := p) _ K hcB
  have dA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcA).mono'
    (Pre' := DesPre w R (ReductionDsl.Ty.base bs) v ρ b ws) (Q' := fun _ _ => True) (fun c hc => by
      obtain ⟨-, hm, -, hf, -⟩ := entry c hc
      refine baseA_safe hwpos ρ b c hc.one hc.wr (fits_mono hf (by omega))
        (hc.hR ▸ hc.nav.navIn _ _) (hc.hR ▸ hc.dlt) ?_ ?_
      · rw [hc.hR, hm]; exact hv
      · rw [hc.hR, hm]; exact fits_mono hf (by omega)) (fun _ _ _ h => h) le_rfl
  have dC := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ _ hcC).mono'
    (Pre' := fun _ => True) (Q' := fun _ _ => True) (fun c _ => by simp [SafeAll, Safe])
    (fun _ _ _ h => h) le_rfl
  have dAB := det_seq dA dB (fun c _ hc _ => by
    obtain ⟨-, hm, hsK, hf, -⟩ := entry c hc
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := baseA_data ρ b c hc.one
    rw [hc.hR] at a1 a4 a5
    refine ⟨by rw [a6 _ (by decide) (by decide) (by decide) (by decide) (by decide), hc.one],
      by rw [a6 _ (by decide) (by decide) (by decide) (by decide) (by decide), hc.zero],
      by rw [a2, a3]; omega, by rw [a2]; exact fits_mono hf (by omega), ?_⟩
    rw [a4, hm, hc.wr, ← wordsFor_split hwpos]; omega)
  have dABC := det_seq dAB dC (fun _ _ _ _ => trivial)
  refine ⟨_, Ser.DetB.len_eq (dABC.mono' (fun c h => h) (fun c _ hc hq => ?_) (le_of_eq ?_)) ?_⟩
  · obtain ⟨hb', -, hsK, -, hpos⟩ := entry c hc
    obtain ⟨a1, a2, a3, -, a5, a6⟩ := baseA_data ρ b c hc.one
    rw [hc.hR] at a1
    obtain ⟨⟨-, q⟩, -⟩ := hq
    obtain ⟨-, -, q2, q3, q4, q5⟩ := q
    simp only [Nat.sub_zero] at q2 q3 q5
    rw [a1, a2, a3] at q5; rw [a3] at q2; rw [a2] at q3
    set D := dst c.data.mem R ρ b with hD
    set hp := c.data.regs regHp with hhp
    set sb := c.data.regs rSB with hsb
    set m1 := Function.update c.data.mem D hp with hm1
    set c2 := gB (execs (baseA ρ b) c) with hc2
    have hL : (List.range K).map (fun j => m1 (sb + j)) = ws := by
      apply List.ext_getElem (by simp [hwl])
      intro i h1 h2; simp only [List.getElem_map, List.getElem_range]; exact hb' i h2
    rw [hL] at q5
    have fm : (execs [.copy rSB rX, .copy regHp rC] c2).data.mem = c2.data.mem := by
      simp [exec]
    have fr : ∀ i, (execs [.copy rSB rX, .copy regHp rC] c2).data.regs i =
        if i = regHp then c2.data.regs rC else if i = rSB then c2.data.regs rX
        else c2.data.regs i := by
      intro i
      simp only [execs_cons, execs_nil, exec, set_regs, Function.update_apply]
      by_cases e1 : i = regHp
      · simp [e1]
      · by_cases e2 : i = rSB
        · subst e2; simp (config := {decide := true})
        · simp [e1, e2]
    have hDhp : D < hp := hc.dlt
    have mD : c2.data.mem D = hp := by
      rw [q5, writeWords_out _ _ _ _ (Or.inl hDhp), hm1, Function.update_self]
    have hK' : desAlloc w (ReductionDsl.Ty.base bs) v = K := by simp [desAlloc, K, n]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [fr]; simp only [ite_true]; rw [q3, hK']
    · rw [fr]; simp (config := {decide := true}) only [ite_false, ite_true]; rw [q2, hwl]
    · rw [fm, mD, hK']
      refine ⟨hpos, hv, ?_, le_rfl, le_of_eq (by simp only [K, n]; omega), ?_⟩
      · rw [q5]; have := writeWords_in m1 hp ws 0 (by omega)
        simp only [Nat.add_zero] at this; rw [this]; simp [hws, hn_def]
      · unfold unpackWords
        rw [← hpl, range_flatMap_eq (W := w) _ (hp + 1) pw (fun i hi => ?_)]
        · exact hpb
        · rw [q5, show hp + 1 + i = hp + (i + 1) by omega,
            writeWords_in _ _ _ _ (by rw [hws]; simp; omega)]
          simp [hws]
    · intro a ha hout
      rw [fm, q5, writeWords_out _ _ _ _ (by rw [hwl, ← hK']; exact hout), hm1,
        Function.update_of_ne ha]
    · intro i i1 i2 i3 i4 i5 i6 i7 i8
      rw [fr]; simp only [i8, i7, ite_false]
      rw [q4 i i1 i2 i3 i4, a6 i i1 i2 i3 i4 i5]
  · simp [desTime, baseA, dstCode_length, basePre, K, n]; omega
  · rw [hsplit]; simp [baseA, dstCode_length, basePre]

end Blob

end Computational.Proofs.WordRAM.Compile.MacroWord.Des
