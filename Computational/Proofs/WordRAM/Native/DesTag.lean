/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.DesComb  -- proof-setup: allow-public-import

/-!
# Native deserializer: tag chains (NativeDes)

**Not trusted.**

`Lay.tag T` reads a framed `ℕ` constructor index (`rdNat`) and copies it to `rD`; the chain `T` is
then walked statically. At a `cons L T'` level, `rD = 0` builds an `inl` sum cell
`[0, slot, savedD]` with the `L` payload in its slot; otherwise `rD` is decremented, an `inr` cell
`[1, slot, savedD]` is built and the rest of the chain fills its slot. A `one L` level is just the
`L` deserializer.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open ReductionDsl (Sig Ty)

namespace Computational.Proofs.WordRAM.Native.DesTag

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp Repr ValFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq QFree QFree.append
  det_ite_true det_ite_false)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_lit qfree_iteC)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (det_point blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all desRestoreR
  desSumArmP desSumArmP_facts)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay layEnc tagPay LayOK TagOK)
open Computational.Proofs.WordRAM.Native.Code (rdNat)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_append)
open Computational.Proofs.WordRAM.Native.DesI (NScratch nscr_ne NDesPre NDesPost NDesI bitsAt_frame
  RdAll rdPre_prefix)
open Computational.Proofs.WordRAM.Native.DesComb (arm_coreQ)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPre RdPost rdNatT)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open OracleComp OracleSpec

variable {S : Sig}

/-! ## 1. Chain facts -/

/-- Number of `cons` levels of a tag chain (the largest constructor index). -/
@[expose] def TagLay.depth : {t : Ty S} → TagLay t → Nat
  | _, .one _ => 0
  | _, .cons _ T => TagLay.depth T + 1

theorem idx_le_depth : ∀ {t : Ty S} (T : TagLay t) (v : t.denote), T.idx v ≤ TagLay.depth T
  | _, .one _, _ => by simp [TagLay.idx, TagLay.depth]
  | _, .cons _ _, .inl _ => by simp [TagLay.idx, TagLay.depth]
  | _, .cons _ T, .inr b => by
      have := idx_le_depth T b
      simp only [TagLay.idx, TagLay.depth]; omega

section Lemmas

variable {enc : (b : S.Base) → S.den b → List Bool}

theorem tagPay_one {t : Ty S} (L : Lay t) (v : t.denote) :
    tagPay enc (TagLay.one L) v = layEnc enc L v := by simp [tagPay]

theorem tagPay_inl {t u : Ty S} (L : Lay t) (T : TagLay u) (a : t.denote) :
    tagPay enc (TagLay.cons L T) (.inl a : (Ty.sum t u).denote) = layEnc enc L a := by
  simp [tagPay]

theorem tagPay_inr {t u : Ty S} (L : Lay t) (T : TagLay u) (b : u.denote) :
    tagPay enc (TagLay.cons L T) (.inr b : (Ty.sum t u).denote) = tagPay enc T b := by
  simp [tagPay]

theorem tagOK_one {t : Ty S} {L : Lay t} {v : t.denote} (h : TagOK enc (TagLay.one L) v) :
    LayOK enc L v := by simpa [TagOK] using h

theorem tagOK_inl {t u : Ty S} {L : Lay t} {T : TagLay u} {a : t.denote}
    (h : TagOK enc (TagLay.cons L T) (.inl a : (Ty.sum t u).denote)) : LayOK enc L a := by
  simpa [TagOK] using h

theorem tagOK_inr {t u : Ty S} {L : Lay t} {T : TagLay u} {b : u.denote}
    (h : TagOK enc (TagLay.cons L T) (.inr b : (Ty.sum t u).denote)) : TagOK enc T b := by
  simpa [TagOK] using h

theorem idx_inl {t u : Ty S} (L : Lay t) (T : TagLay u) (a : t.denote) :
    (TagLay.cons L T).idx (.inl a : (Ty.sum t u).denote) = 0 := by simp [TagLay.idx]

theorem idx_inr {t u : Ty S} (L : Lay t) (T : TagLay u) (b : u.denote) :
    (TagLay.cons L T).idx (.inr b : (Ty.sum t u).denote) = T.idx b + 1 := by simp [TagLay.idx]

theorem layEnc_tag {t : Ty S} (T : TagLay t) (v : t.denote) :
    layEnc enc (Lay.tag T) v = BitCodec.encode (T.idx v) ++ tagPay enc T v := by simp [layEnc]

theorem layOK_tag {t : Ty S} {T : TagLay t} {v : t.denote} (h : LayOK enc (Lay.tag T) v) :
    TagOK enc T v := by simpa [LayOK] using h

end Lemmas

/-! ## 2. Chain deserializers -/

/-- **Native deserializer of a tag chain `T`**, entered with the constructor index in `rD`. -/
structure NTagI (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) {t : Ty S} (T : TagLay t) where
  code : Nat → List (RAMInstr numRegs)
  len : Nat
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  alloc : t.denote → Nat
  time : t.denote → Nat
  ok : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote), TagOK enc T v → ValFitsW w enc t v → BlockAt p o (code o) →
    ∃ g, DetB (spec := spec) w M p o len
      (fun c => NDesPre w (tagPay enc T v) (alloc v) c ∧ c.data.regs rD = T.idx v ∧
        Fits w (T.idx v)) g
      (NDesPost w enc t v (tagPay enc T v) (alloc v)) (time v)

section Chain

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

/-- **Last level**: the branch payload alone. -/
@[expose] def ntagOne {t : Ty S} {L : Lay t} (A : NDesI w enc L) : NTagI w enc (TagLay.one L) where
  code := A.code
  len := A.len
  code_length := A.code_length
  qfree := A.qfree
  alloc := A.alloc
  time := A.time
  ok {ι spec _ _} M p o v hl hv hc := by
    obtain ⟨g, hg⟩ := A.ok (spec := spec) M p o v (tagOK_one hl) hv hc
    rw [tagPay_one]
    exact ⟨g, hg.mono' (fun _ h => h.1) (fun _ _ _ h => h) le_rfl⟩

/-- Decrement `rD`, then the `inr` cell prologue. -/
@[expose] def ntagP : List (RAMInstr numRegs) := .bin .sub rD rD rONE :: desSumArmP rONE

theorem ntagP_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs ntagP c).data.mem =
      Function.update (Function.update (Function.update c.data.mem (c.data.regs rR)
        (c.data.regs regHp)) (c.data.regs regHp) 1)
        (c.data.regs regHp + 1 + 1) (c.data.regs rR) ∧
    (execs ntagP c).data.regs rR = c.data.regs regHp + 1 ∧
    (execs ntagP c).data.regs regHp = c.data.regs regHp + 1 + 1 + 1 ∧
    (execs ntagP c).data.regs rD = c.data.regs rD - 1 ∧
    (∀ i, i ≠ rR → i ≠ rT → i ≠ rN → i ≠ regHp → i ≠ rD →
      (execs ntagP c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, ?_, ?_, fun i h2 h3 h4 h5 h6 => ?_⟩ <;>
    simp +decide [ntagP, desSumArmP, exec, set_regs, RAMBinOp.eval, *]

@[expose] def ntagConsCode {t u : Ty S} {L : Lay t} {T : TagLay u} (A : NDesI w enc L)
    (B : NTagI w enc T) (o : Nat) : List (RAMInstr numRegs) :=
  iteC (.eq rD rZ) o
    (fun o' => ntagP ++ (B.code (o' + 8) ++ desRestoreR))
    (fun o' => desSumArmP rZ ++ (A.code (o' + 7) ++ desRestoreR))

@[expose] def ntagConsAlloc {t u : Ty S} {L : Lay t} {T : TagLay u} (A : NDesI w enc L)
    (B : NTagI w enc T) : (Ty.sum t u).denote → Nat
  | .inl a => 1 + 2 + A.alloc a
  | .inr b => 1 + 2 + B.alloc b

@[expose] def ntagConsTime {t u : Ty S} {L : Lay t} {T : TagLay u} (A : NDesI w enc L)
    (B : NTagI w enc T) : (Ty.sum t u).denote → Nat
  | .inl a => (7 + (A.time a + 2)) + 2
  | .inr b => (8 + (B.time b + 2)) + 2

private theorem ntagCons_arm_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    {tc t u : Ty S} {Q : RAMCfg numRegs → Prop}
    (bs : List Bool) (val : tc.denote) (vsum : (Ty.sum t u).denote)
    (o armO iteLen lp nA lA tA tagVal : Nat) (P : List (RAMInstr numRegs))
    (gA : RAMCfg numRegs → RAMCfg numRegs) (c0 : RAMCfg numRegs)
    (hPl : P.length = lp) (hPb : BlockAt p armO P)
    (hA : DetB (spec := spec) w M p (armO + lp) lA (fun c => NDesPre w bs nA c ∧ Q c) gA
      (NDesPost w enc tc val bs nA) tA)
    (hRb : BlockAt p (armO + lp + lA) desRestoreR)
    (hpre : NDesPre w bs (1 + 2 + nA) c0)
    (hsafeP : SafeAll w P (goto c0 armO))
    (hP_m : (execs P (goto c0 armO)).data.mem =
      Function.update (Function.update (Function.update c0.data.mem (c0.data.regs rR)
        (c0.data.regs regHp)) (c0.data.regs regHp) tagVal)
        (c0.data.regs regHp + 1 + 1) (c0.data.regs rR))
    (hP_rR : (execs P (goto c0 armO)).data.regs rR = c0.data.regs regHp + 1)
    (hP_hp : (execs P (goto c0 armO)).data.regs regHp = c0.data.regs regHp + 1 + 1 + 1)
    (hP_sb : (execs P (goto c0 armO)).data.regs rSB = c0.data.regs rSB)
    (hP_regs : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → (execs P (goto c0 armO)).data.regs i = c0.data.regs i)
    (hQ : Q (execs P (goto c0 armO)))
    (hmk : ∀ (mem : Nat → Nat), mem (c0.data.regs regHp) = tagVal →
      Repr w enc (c0.data.regs regHp + 3) (c0.data.regs regHp + (3 + nA)) mem tc val
        (mem (c0.data.regs regHp + 1)) →
      ∀ hb', hb' ≤ c0.data.regs regHp →
        Repr w enc hb' (c0.data.regs regHp + (3 + nA)) mem (.sum t u) vsum (c0.data.regs regHp))
    (hIte : ∀ {gE}, DetB (spec := spec) w M p armO (lp + (lA + 2)) (fun c => c = goto c0 armO) gE
        (fun c c' => c = goto c0 armO → NDesPost w enc (.sum t u) vsum ([] ++ bs) (1 + 2 + nA) c0 c')
        (lp + (tA + 2)) →
      ∃ g, DetB (spec := spec) w M p o iteLen (fun c => c = c0) g
        (fun c c' => c = c0 → NDesPost w enc (.sum t u) vsum bs (1 + 2 + nA) c c')
        ((lp + (tA + 2)) + 2)) :
    ∃ g, DetB (spec := spec) w M p o iteLen (fun c => c = c0) g
      (fun c c' => c = c0 → NDesPost w enc (.sum t u) vsum bs (1 + 2 + nA) c c')
      ((lp + (tA + 2)) + 2) := by
  have hRhp := hpre.Rhp
  obtain ⟨gE, hE2⟩ := arm_coreQ (spec := spec) (M := M) (p := p) (enc := enc) (t' := .sum t u)
    (Q := Q) val vsum [] bs nA lA tA gA P lp 1 armO c0 (goto c0 armO) hPl hPb hA hRb hpre
    hsafeP (by omega) (by omega) (by simpa using hP_sb) hP_regs
    (by rw [hP_m, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self])
    (by rw [hP_m, Function.update_self])
    (fun x hx hout => by
      rw [hP_m, Function.update_of_ne (by rcases hout with h | h <;> omega),
        Function.update_of_ne (by rcases hout with h | h <;> omega), Function.update_of_ne hx])
    (fun mem hlow hr hb' hle => hmk mem
      (by rw [hlow _ (by omega) (by omega), hP_m, Function.update_of_ne (by omega), Function.update_self])
      hr hb' hle) hQ
  exact hIte hE2

theorem ntagCons_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    {t u : Ty S} {L : Lay t} {T : TagLay u} (A : NDesI w enc L) (B : NTagI w enc T) (o : Nat)
    (v : (Ty.sum t u).denote) (hl : TagOK enc (TagLay.cons L T) v)
    (hv : ValFitsW w enc (.sum t u) v) (hc : BlockAt p o (ntagConsCode A B o)) :
    ∃ g, DetB (spec := spec) w M p o ((8 + (B.len + 2)) + 2 + (7 + (A.len + 2)))
      (fun c => NDesPre w (tagPay enc (TagLay.cons L T) v) (ntagConsAlloc A B v) c ∧
        c.data.regs rD = (TagLay.cons L T).idx v ∧ Fits w ((TagLay.cons L T).idx v)) g
      (NDesPost w enc (.sum t u) v (tagPay enc (TagLay.cons L T) v) (ntagConsAlloc A B v))
      (ntagConsTime A B v) := by
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hc
  have hEl : (ntagP ++ (B.code (o + 1 + 8) ++ desRestoreR)).length = 8 + (B.len + 2) := by
    simp [ntagP, desSumArmP, desRestoreR, B.code_length]; omega
  simp only [hEl] at hbr hj hT
  have hTl : (desSumArmP rZ ++ (A.code (o + (8 + (B.len + 2)) + 2 + 7) ++ desRestoreR)).length =
      7 + (A.len + 2) := by simp [desSumArmP, desRestoreR, A.code_length]; omega
  simp only [hTl] at hj
  cases v with
  | inl a =>
    rw [tagPay_inl, idx_inl]
    obtain ⟨hPb, hrest⟩ := blockAt_app hT (by rfl : (desSumArmP rZ).length = 7)
    obtain ⟨hAc, hRb⟩ := blockAt_app hrest (A.code_length _)
    obtain ⟨gA, hA⟩ := A.ok (spec := spec) M p _ a (tagOK_inl hl) hv hAc
    refine det_point _ _ (fun c0 _ ⟨hpre, hD0, _⟩ => ?_)
    have hRhp := hpre.Rhp; have hfit := hpre.fitH; have h1Z := hpre.zero; have h1ONE := hpre.one
    obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts rZ (Or.inl rfl) (goto c0 (o + (8 + (B.len + 2)) + 2)) h1ONE
    simp only [goto_data, h1Z] at mP rPR rPHp rPo
    exact ntagCons_arm_ok (Q := fun _ => True) M p (layEnc enc L a) a (.inl a) o _ _ 7 _ _ _ 0 (desSumArmP rZ) gA c0
      rfl hPb (hA.mono' (fun _ h => h.1) (fun _ _ _ h => h) le_rfl) hRb hpre
      (by dsimp only [ntagConsAlloc] at hfit
          simp +decide [desSumArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1ONE]
          exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega)⟩)
      mP rPR rPHp (rPo rSB (by decide) (by decide) (by decide) (by decide))
      (fun i hi hR' hh => rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh) trivial
      (fun mem htag hr hb' hle => ⟨by omega, hle, by omega, htag, Repr_lower_all (by omega) t a _ hr⟩)
      (fun hE2 => ⟨_, (det_ite_true (.eq rD rZ) (Pre := fun c => c = c0) hbr hj hE2
        (fun _ _ e => by subst e; simp [condHolds, hD0, h1Z]) (fun _ _ e => by rw [e])).mono'
        (fun _ h => h) (fun _ _ e hq _ => by subst e; simpa only [ntagConsAlloc, NDesPost, goto_data, List.nil_append] using hq rfl) le_rfl⟩)
  | inr bv =>
    rw [tagPay_inr, idx_inr]
    obtain ⟨hPb, hrest⟩ := blockAt_app hE (by rfl : ntagP.length = 8)
    obtain ⟨hBc, hRb⟩ := blockAt_app hrest (B.code_length _)
    obtain ⟨gA, hA⟩ := B.ok (spec := spec) M p _ bv (tagOK_inr hl) hv hBc
    refine det_point _ _ (fun c0 _ ⟨hpre, hD0, hfD⟩ => ?_)
    have hRhp := hpre.Rhp; have hfit := hpre.fitH; have h1Z := hpre.zero; have h1ONE := hpre.one
    obtain ⟨mP, rPR, rPHp, rPD, rPo⟩ := ntagP_facts (goto c0 (o + 1)) h1ONE
    simp only [goto_data] at mP rPR rPHp rPD rPo
    exact ntagCons_arm_ok M p (tagPay enc T bv) bv (.inr bv) o _ _ 8 _ _ _ 1 ntagP gA c0
      rfl hPb hA hRb hpre
      (by dsimp only [ntagConsAlloc] at hfit
          simp +decide [ntagP, desSumArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1ONE, hD0]
          exact ⟨fits_mono hfD (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega)⟩)
      mP rPR rPHp (rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide))
      (fun i hi hR' hh => rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh (nscr_ne hi).2.2.2.1)
      ⟨by rw [rPD, hD0]; rfl, fits_mono hfD (by omega)⟩
      (fun mem htag hr hb' hle => ⟨by omega, hle, by omega, htag, Repr_lower_all (by omega) u bv _ hr⟩)
      (fun hE2 => ⟨_, (det_ite_false (.eq rD rZ) (Pre := fun c => c = c0) hbr hj hE2
        (fun _ _ e => by subst e; simp [condHolds, hD0, h1Z]) (fun _ _ e => by rw [e])).mono'
        (fun _ h => h) (fun _ _ e hq _ => by subst e; simpa only [ntagConsAlloc, NDesPost, goto_data, List.nil_append] using hq rfl) le_rfl⟩)

/-- **Inner level** `cons L T`: index `0` is `inl` with an `L` payload, else `inr` and the rest. -/
@[expose] def ntagCons {t u : Ty S} {L : Lay t} {T : TagLay u} (A : NDesI w enc L)
    (B : NTagI w enc T) : NTagI w enc (TagLay.cons L T) where
  code := ntagConsCode A B
  len := (8 + (B.len + 2)) + 2 + (7 + (A.len + 2))
  code_length o := by
    simp [ntagConsCode, iteC, ntagP, desSumArmP, desRestoreR, A.code_length, B.code_length]
    omega
  qfree o := qfree_iteC _ _ _ _
    (fun _ => (qfree_lit rfl).append ((B.qfree _).append (qfree_lit rfl)))
    (fun _ => (qfree_lit rfl).append ((A.qfree _).append (qfree_lit rfl)))
  alloc := ntagConsAlloc A B
  time := ntagConsTime A B
  ok {ι spec _ _} M p o v hl hv hc := ntagCons_ok (spec := spec) M p A B o v hl hv hc

end Chain

/-! ## 3. The tag node -/

section Node

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

theorem cpD_facts (c : RAMCfg numRegs) :
    (execs [.copy rD rN] c).data.mem = c.data.mem ∧
    (execs [.copy rD rN] c).data.regs rD = c.data.regs rN ∧
    (∀ i, i ≠ rD → (execs [.copy rD rN] c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, fun i h => ?_⟩ <;> simp +decide [execs, exec, set_regs, *]

@[expose] def ndesTagCode {t : Ty S} {T : TagLay t} (B : NTagI w enc T) (o : Nat) :
    List (RAMInstr numRegs) :=
  rdNat o ++ ([.copy rD rN] ++ B.code (o + 48 + 1))

theorem ndesTag_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (hR : RdAll w) {t : Ty S} {T : TagLay t} (B : NTagI w enc T) (hdep : TagLay.depth T < 2 ^ w)
    (o : Nat) (v : t.denote) (hl : LayOK enc (Lay.tag T) v) (hv : ValFitsW w enc t v)
    (hc : BlockAt p o (ndesTagCode B o)) :
    ∃ g, DetB (spec := spec) w M p o (48 + 1 + B.len)
      (NDesPre w (layEnc enc (Lay.tag T) v) (B.alloc v)) g
      (NDesPost w enc t v (layEnc enc (Lay.tag T) v) (B.alloc v))
      (rdNatT (T.idx v) + 1 + B.time v) := by
  rw [layEnc_tag]
  obtain ⟨hRd, hR1⟩ := blockAt_app hc (Code.rdNat_length o)
  obtain ⟨hCp, hBc⟩ := blockAt_app (b₁ := [_]) hR1 rfl
  rw [List.length_singleton] at hBc
  obtain ⟨gB, hB⟩ := B.ok (spec := spec) M p (o + 48 + 1) v (layOK_tag hl) hv hBc
  obtain ⟨gN, hN⟩ := (hR spec M p).1 o (T.idx v) hRd
  have hidx : T.idx v < 2 ^ w := lt_of_le_of_lt (idx_le_depth T v) hdep
  have hmin : min (T.idx v) (2 ^ w - 1) = T.idx v := Nat.min_eq_left (Nat.le_sub_one_of_lt hidx)
  rw [Code.rdNat_length, hmin] at hN
  have hN' : DetB (spec := spec) w M p o 48
      (NDesPre w (BitCodec.encode (T.idx v) ++ tagPay enc T v) (B.alloc v)) gN
      (fun c c' => NDesPre w (BitCodec.encode (T.idx v) ++ tagPay enc T v) (B.alloc v) c ∧
        RdPost (BitCodec.encode (T.idx v)) (T.idx v) c c') (rdNatT (T.idx v)) :=
    hN.mono' (fun c h => rdPre_prefix h) (fun c _ h hq => ⟨h, hq⟩) le_rfl
  have hC : DetB (spec := spec) w M p (o + 48) 1 (fun _ => True) (execs [.copy rD rN])
      (fun _ _ => True) 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) [.copy rD rN] _ hCp).mono'
      (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ _ => trivial) le_rfl
  have hNC := det_seq hN' hC (fun _ _ _ _ => trivial)
  -- the state after the index read and copy
  have hmid : ∀ c, NDesPre w (BitCodec.encode (T.idx v) ++ tagPay enc T v) (B.alloc v) c →
      RdPost (BitCodec.encode (T.idx v)) (T.idx v) c (gN c) →
      (execs [.copy rD rN] (gN c)).data.mem = c.data.mem ∧
      (execs [.copy rD rN] (gN c)).data.regs rD = T.idx v ∧
      (execs [.copy rD rN] (gN c)).data.regs rSB =
        c.data.regs rSB + (BitCodec.encode (T.idx v)).length ∧
      (∀ i, ¬ NScratch i → (execs [.copy rD rN] (gN c)).data.regs i = c.data.regs i) := by
    intro c _ hq
    obtain ⟨hNv, hSB, hM, hRg⟩ := hq
    obtain ⟨m2, r2D, r2o⟩ := cpD_facts (gN c)
    refine ⟨by rw [m2, hM], by rw [r2D, hNv], by rw [r2o rSB (by decide), hSB], fun i hi => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nscr_ne hi
    rw [r2o i h4, hRg i h1 h2 h3 h4 h5 h6]
  have hAll := det_seq hNC hB (fun c _ hpre hq => by
    obtain ⟨m2, r2D, r2SB, r2o⟩ := hmid c hpre hq.1.2
    obtain ⟨hw, h1, hz, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩ := hpre
    simp only [List.length_append] at hsR hfitS hfitH
    refine ⟨⟨hw, by rw [r2o rONE (by decide)]; exact h1, by rw [r2o rZ (by decide)]; exact hz,
      by rw [r2o rWR (by decide)]; exact hwr, ?_, ?_, ?_, ?_, ?_⟩, r2D, hidx⟩
    · rw [m2, r2o rC (by decide), r2SB]
      exact ((bitsAt_append (xs := BitCodec.encode (T.idx v))).mp hbits).2
    · rw [r2o rC (by decide), r2SB, r2o rR (by decide)]
      rw [show c.data.regs rSB + (BitCodec.encode (T.idx v)).length + (tagPay enc T v).length =
        c.data.regs rSB + ((BitCodec.encode (T.idx v)).length + (tagPay enc T v).length) by omega]
      exact hsR
    · rw [r2o rR (by decide), r2o regHp (by decide)]; exact hRhp
    · rw [r2o rC (by decide), r2SB]; exact fits_mono hfitS (by omega)
    · rw [r2o regHp (by decide)]; exact fits_mono hfitH (by omega))
  refine ⟨_, hAll.mono' (fun c h => h) ?_ le_rfl⟩
  rintro c - hpre ⟨⟨⟨-, hq⟩, -⟩, hpost⟩
  obtain ⟨m2, -, r2SB, r2o⟩ := hmid c hpre hq
  obtain ⟨hHp, hSB, hRep, hMem, hRegs⟩ := hpost
  rw [r2o regHp (by decide)] at hHp hRep hMem
  rw [r2o rR (by decide)] at hRep hMem
  rw [r2SB] at hSB
  refine ⟨hHp, by rw [hSB, List.length_append]; omega, hRep, fun a ha hout => ?_,
    fun i hi hh => ?_⟩
  · rw [hMem a ha hout, m2]
  · rw [hRegs i hi hh, r2o i hi]

/-- **Tag node**: a framed `ℕ` constructor index, then the selected branch through the chain. The
index is read exactly when the chain depth fits a word. -/
@[expose] def ndesTag (hR : RdAll w) {t : Ty S} {T : TagLay t} (B : NTagI w enc T)
    (hdep : TagLay.depth T < 2 ^ w) : NDesI w enc (Lay.tag T) where
  code := ndesTagCode B
  len := 48 + 1 + B.len
  code_length o := by simp [ndesTagCode, Code.rdNat_length, B.code_length]; omega
  qfree o := (Computational.Proofs.WordRAM.Native.DesI.qfree_rdNat o).append
    ((qfree_lit rfl).append (B.qfree _))
  alloc := B.alloc
  time v := rdNatT (T.idx v) + 1 + B.time v
  ok {ι spec _ _} M p o v hl hv hc := ndesTag_ok (spec := spec) M p hR B hdep o v hl hv hc

end Node

end Computational.Proofs.WordRAM.Native.DesTag
