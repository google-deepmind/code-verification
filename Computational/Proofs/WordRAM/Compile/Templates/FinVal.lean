/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW -- proof-setup: allow-public-import

/-! # Macro-free framed-unary `Nat` decoding (`FinVal`, 59 instrs, lane L1b) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.FinVal

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp Fits wordsFor unpackWords bitsToNat)
open _root_.ReductionDsl (Sig Ty Ops)
open RamLib.Spec (BlockAt)
open RamLib.Instr (goto condHolds)
open Interface (numRegs regHp regFp BlobAt)
open Prims (exec execs Safe SafeAll safeAll_append execs_append execs_queries)
open ExprCompile (Gen codeUn)
open CodeSizeCompile (SmallF SmallP wideSum_of_smallP GenW genW_un)
open MacroWord.Nav (fits_mono set_regs)
open MacroExt (opReq)
open Templates.BlobEqW (unpackWords_getElem unpackWords_length_eq le_wordsFor_mul shift_one_lt)
open Touched.Basic (InstrTouchedBelow InstrsTouchedBelow instrsTouchedBelow_append)
open RamSymExec.DetBT4 (DetBT4Ex forBlk maxField maxFields qfreeCheck smallP_of_maxFields_le qfree_of_check
  detBT4_straight detBT4_for detBT4Ex_seq detBT4_param_wit blockAt_whileBlk_parts)

local notation "Cfg" => RAMCfg numRegs
local notation "Instr" => RAMInstr numRegs
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

local macro "fv_ev" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp +decide only [SafeAll, Safe, InstrsTouchedBelow, InstrTouchedBelow, execs, exec, RAMBinOp.eval,
    set_regs, _root_.MainSecurity.RAMData.set, Function.update_apply, ite_true, ite_false, true_and, and_true, $ls,*])

@[expose] def encN (l : List Bool) : List Bool := (l.flatMap fun b => [true, b]) ++ [false, false]

theorem encN_length (l : List Bool) : (encN l).length = 2 * l.length + 2 := by
  induction l with | nil => rfl | cons _ _ ih => simp only [encN, List.flatMap_cons, List.length_append] at ih ⊢; simp at ih ⊢; omega

private theorem encN_odd : ∀ (l : List Bool) (i : Nat) (hi : i < l.length), (encN l)[2 * i + 1]? = some l[i]
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, hi => by
    have h := encN_odd l i (by simp at hi; omega)
    simp only [encN, List.flatMap_cons, List.append_assoc] at h ⊢
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 1 + 1 by omega]; simpa using h

private theorem bitsToNat_drop_le : ∀ (l : List Bool) (j : Nat), bitsToNat (l.drop j) ≤ bitsToNat l
  | [], _ => by simp | _ :: _, 0 => le_rfl
  | _ :: l, j + 1 => by simp only [List.drop_succ_cons, bitsToNat]; have := bitsToNat_drop_le l j; omega

private theorem and_shift_bit (X r : Nat) : (X &&& (1 <<< r)) >>> r = if X.testBit r then 1 else 0 := by
  rw [Nat.one_shiftLeft]; apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow]
  rcases i with _ | j; · split <;> simp_all
  · simp only [show r ≠ r + (j + 1) by omega, decide_false, Bool.and_false]; split <;> simp [Nat.testBit_succ]

theorem div_lt_wordsFor {w L idx : Nat} (hw : 0 < w) (h : idx < L) : idx / w < wordsFor w L :=
  (Nat.div_lt_iff_lt_mul hw).mpr (lt_of_lt_of_le h (le_wordsFor_mul hw))

private theorem blob_bit {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a : Nat) (l : List Bool)
    (hunp : unpackWords w mem a (2 * l.length + 2) = encN l) (k : Nat) (hk : k < l.length) :
    (mem (a + (2 * k + 1) / w)).testBit ((2 * k + 1) % w) = l[k] := by
  have h := unpackWords_getElem hw mem a (2 * l.length + 2) (2 * k + 1) (by omega)
  have h2 := encN_odd l k hk
  rw [← hunp, List.getElem?_eq_getElem (by rw [unpackWords_length_eq hw]; omega), h] at h2; exact Option.some.inj h2

local notation "rOne" => (⟨2, by decide⟩ : Fin numRegs)
local notation "rZero" => (⟨3, by decide⟩ : Fin numRegs)
local notation "rTwo" => (⟨4, by decide⟩ : Fin numRegs)
local notation "rW" => (⟨5, by decide⟩ : Fin numRegs)
local notation "rDst" => (⟨6, by decide⟩ : Fin numRegs)
local notation "rP" => (⟨7, by decide⟩ : Fin numRegs)
local notation "rJ" => (⟨8, by decide⟩ : Fin numRegs)
local notation "rQ" => (⟨9, by decide⟩ : Fin numRegs)
local notation "rR" => (⟨10, by decide⟩ : Fin numRegs)
local notation "rT" => (⟨11, by decide⟩ : Fin numRegs)
local notation "rAcc" => (⟨12, by decide⟩ : Fin numRegs)
local notation "rFive" => (⟨13, by decide⟩ : Fin numRegs)

@[expose] def fvOpen (w dst : Nat) : List Instr :=
  [.const rOne 1, .const rZero 0, .const rTwo 2, .const rFive 5, .const rW w, .const rDst dst,
   .bin .add rDst regFp rDst, .bin .add rP rDst rOne, .load rP rP, .load rJ rP,
   .bin .add rP rP rOne, .bin .sub rJ rJ rOne, .bin .sub rJ rJ rTwo, .copy rAcc rZero]
@[expose] def fvBit : List Instr :=
  [.bin .div rQ rJ rW, .bin .mod rR rJ rW, .bin .add rQ rP rQ, .load rQ rQ,
   .bin .shiftLeft rT rOne rR, .bin .and rQ rQ rT, .bin .shiftRight rQ rQ rR,
   .bin .add rAcc rAcc rAcc, .bin .add rAcc rAcc rQ, .bin .sub rJ rJ rTwo]
@[expose] def fvTri (oL : Nat) : List Instr := .branch (.lt rJ rFive) (oL + 32) :: (fvBit ++ (fvBit ++ fvBit)) ++ [.jump oL]
@[expose] def fvTail (oL : Nat) : List Instr := .branch (.eq rJ rZero) (oL + 12) :: fvBit ++ [.jump oL]
@[expose] def finValFin (w dst oF : Nat) : List Instr := fvOpen w dst ++ (fvTri (oF + 14) ++ (fvTail (oF + 46) ++ [.store rDst rAcc]))
@[simp] theorem finValFin_length (w dst oF : Nat) : (finValFin w dst oF).length = 59 := rfl
@[expose] def finValExtra (m : Nat) : Nat := 17 + 32 * (m / 3) + 12 * (m % 3)

private structure FvInv (w fp hp dst p : Nat) (l : List Bool) (m0 : Nat → Nat) (q0 k : Nat) (c : Cfg) : Prop where
  q : c.queries = q0
  le : k ≤ l.length
  hm : mm c = m0
  hfp : rfp c = fp
  hhp : rhp c = hp
  r1 : rg c rOne = 1
  r0 : rg c rZero = 0
  r2 : rg c rTwo = 2
  r5 : rg c rFive = 5
  rw : rg c rW = w
  rd : rg c rDst = fp + dst
  rp : rg c rP = p + 1
  rj : rg c rJ = 2 * k - 1
  ra : rg c rAcc = bitsToNat (l.drop k)

section LoopAndFinisher

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

local notation "D4E" => DetBT4Ex (spec := spec) w M p

private theorem fvBit_facts {fp hp dst pb : Nat} {l : List Bool} {m0 : Nat → Nat} {q0 k : Nat}
    (hw2 : 2 ≤ w) (hfitHp : Fits w hp) (hfitN : Fits w (bitsToNat l)) (hfitL : Fits w (2 * l.length + 2))
    (hpb : pb + 1 + wordsFor w (2 * l.length + 2) ≤ hp) (hunp : unpackWords w m0 (pb + 1) (2 * l.length + 2) = encN l)
    {c : Cfg} (h : FvInv w fp hp dst pb l m0 q0 (k + 1) c) :
    SafeAll w fvBit c ∧ InstrsTouchedBelow (hp + 1) fvBit c ∧ FvInv w fp hp dst pb l m0 q0 k (execs fvBit c) := by
  have hw0 : 0 < w := by omega
  have hkl : k < l.length := by have := h.le; omega
  have hrj : rg c rJ = 2 * k + 1 := by rw [h.rj]; omega
  have hqw := div_lt_wordsFor hw0 (show 2 * k + 1 < 2 * l.length + 2 by omega)
  have hrw : (2 * k + 1) % w < w := Nat.mod_lt _ hw0; have hsh := shift_one_lt hrw
  have hstep : bitsToNat (l.drop k) = (if l[k] then 1 else 0) + 2 * bitsToNat (l.drop (k + 1)) := by
    rw [List.drop_eq_getElem_cons hkl, bitsToNat]
  have hle := bitsToNat_drop_le l k
  have hbit := blob_bit hw0 m0 (pb + 1) l hunp k hkl
  refine ⟨by fv_ev [fvBit, h.hm, h.r1, h.r2, h.rw, h.rp, hrj, h.ra]; rw [and_shift_bit, hbit]
             exact ⟨fits_mono hfitL (le_trans (Nat.div_le_self _ _) (by omega)), fits_mono Nat.lt_two_pow_self hrw.le,
               fits_mono hfitHp (by omega), hsh, fits_mono hsh Nat.and_le_right, fits_mono hfitL (by split <;> omega),
               fits_mono hfitN (by by_cases hb : l[k] <;> simp [hb] at hstep <;> omega),
               fits_mono hfitN (by by_cases hb : l[k] <;> simp [hb] at hstep ⊢ <;> omega), fits_mono hfitL (by omega)⟩,
    by fv_ev [fvBit, h.rw, h.rp, hrj]; omega, by
      constructor
      · exact (execs_queries _ _).trans h.q
      · omega
      all_goals fv_ev [fvBit, h.hm, h.hfp, h.hhp, h.r1, h.r0, h.r2, h.r5, h.rw, h.rd, h.rp, hrj, h.ra]
      · omega
      · rw [and_shift_bit, hbit, hstep]; split <;> omega⟩

private theorem fv_str {o N B : Nat} {blk : List Instr} {P Q : Cfg → Prop}
    (hb : BlockAt p o blk) (hsm : maxFields blk ≤ N) (hqf : qfreeCheck blk = true)
    (h : ∀ c, P c → SafeAll w blk c ∧ InstrsTouchedBelow B blk c ∧ Q (execs blk c)) :
    RamSymExec.DetBT4.DetBT4 (spec := spec) w M p o blk N P (execs blk) (fun _ => Q) blk.length (fun _ => B) :=
  (detBT4_straight blk o N hb (fun c hc => (h c hc).1) (fun c hc => (h c hc).2.1)
    (smallP_of_maxFields_le hsm) (qfree_of_check hqf)).mono' (fun _ h => h) (fun c _ hc _ => (h c hc).2.2) le_rfl

private theorem fv_for {oL N hp n : Nat} {cnd : MainSecurity.RAMCond numRegs} {body blk : List Instr}
    {Inv : Nat → Cfg → Prop} (hblk : BlockAt p oL blk) (heq : blk = forBlk cnd body oL)
    (hsm : maxFields body ≤ N) (hqf : qfreeCheck body = true) (ho : oL + (body.length + 2) ≤ N)
    (hG : ∀ k c pc', Inv k c → Inv k (goto c pc')) (h0 : ∀ c, Inv 0 c → condHolds c cnd = true)
    (hS : ∀ k c, Inv (k + 1) c → condHolds c cnd = false)
    (hStep : ∀ k c, Inv (k + 1) c → SafeAll w body c ∧ InstrsTouchedBelow (hp + 1) body c ∧ Inv k (execs body c)) :
    D4E oL blk N (Inv n) (fun _ => Inv 0) (n * (body.length + 2) + 1) (fun _ => hp + 1) :=
  ⟨_, (detBT4_for cnd Inv (gB := execs body) (fun _ => hp + 1) (heq ▸ hblk) (smallP_of_maxFields_le hsm) (qfree_of_check hqf) ho
    hG (fun _ _ => rfl) (fun _ _ h => h0 _ h) (fun _ _ _ h => hS _ _ h)
    (fun k => fv_str (blockAt_whileBlk_parts (heq ▸ hblk)).2.1 hsm hqf (hStep k)) (fun _ _ _ => le_rfl) n).eq_blk heq.symm⟩

private theorem fv_seq {o1 o2 N t1 t2 t B : Nat} {b1 b2 : List Instr} {P Q R : Cfg → Prop}
    (h1 : D4E o1 b1 N P (fun _ => Q) t1 (fun _ => B)) (h2 : D4E o2 b2 N Q (fun _ => R) t2 (fun _ => B))
    (ho : o1 + b1.length = o2) (ht : t1 + t2 ≤ t) : D4E o1 (b1 ++ b2) N P (fun _ => R) t (fun _ => B) :=
  detBT4Ex_seq h1 h2 ho (fun _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl) ht

theorem finValFin_detBT4 (l : List Bool) (hb_base dst room oF N : Nat) (hroom : 2 ≤ room)
    (hw5 : 5 ≤ w) (hblk : BlockAt p oF (finValFin w dst oF)) (hN : maxFields (finValFin w dst oF) ≤ N) :
    D4E oF (finValFin w dst oF) N
      (fun c => (rfp c + dst + room ≤ hb_base ∧ 0 < hb_base ∧ hb_base ≤ rhp c ∧ Fits w (rhp c + finValExtra l.length)) ∧
        Fits w (bitsToNat l) ∧ Fits w (2 * l.length + 2) ∧ BlobAt w (mm c) hb_base (rhp c) (mm c (rfp c + (dst + 1))) (encN l))
      (fun c c' => c'.queries = c.queries ∧ rfp c' = rfp c ∧ rhp c' = rhp c ∧ mm c' = Function.update (mm c) (rfp c + dst) (bitsToNat l))
      (finValExtra l.length) (fun c => rhp c + 1) := by
  have hblk0 : BlockAt p oF (fvOpen w dst ++ (fvTri (oF + 14) ++ (fvTail (oF + 46) ++ [.store rDst rAcc]))) := hblk
  have hw2 : 2 ≤ w := by omega
  have hL := encN_length l
  have hmO : maxFields (fvOpen w dst) ≤ N := le_trans (by simp [finValFin, maxFields]) hN
  have hmTri : maxFields (fvBit ++ (fvBit ++ fvBit)) ≤ N := le_trans (by simp [finValFin, fvTri, maxFields]) hN
  have hoTri : (oF + 14) + ((fvBit ++ (fvBit ++ fvBit)).length + 2) ≤ N := by
    have : oF + 14 + 32 ≤ maxFields (finValFin w dst oF) := by simp [finValFin, fvTri, maxFields, maxField]
    simp only [List.length_append, show fvBit.length = 10 from rfl]; omega
  have hmBit : maxFields fvBit ≤ N := le_trans (by simp [finValFin, fvTail, maxFields]) hN
  have hoTail : (oF + 46) + (fvBit.length + 2) ≤ N := by
    have : oF + 46 + 12 ≤ maxFields (finValFin w dst oF) := by simp [finValFin, fvTail, maxFields, maxField]
    simp only [show fvBit.length = 10 from rfl]; omega
  refine detBT4_param_wit hblk (smallP_of_maxFields_le hN) (qfree_of_check rfl) (fun c => (c.queries, rfp c, rhp c, mm c)) ?_
  rintro ⟨q0, fp, hp, m0⟩ ⟨c0, ⟨⟨hdst, hb0, hbh, hfit⟩, hfitN, hfitL, hmL, _, hpb, hunp⟩, heq⟩
  simp only [Prod.mk.injEq] at heq; obtain ⟨_, hfp0, hhp0, hm0⟩ := heq; simp only [hfp0, hhp0, hm0] at hdst hbh hfit hmL hpb hunp
  set pb := m0 (fp + (dst + 1)); rw [hL] at hmL hpb hunp
  have hfitHp : Fits w hp := fits_mono hfit (by omega); have hdm : 3 * (l.length / 3) + l.length % 3 = l.length := Nat.div_add_mod _ _
  let FI := FvInv w fp hp dst pb l m0 q0
  have hpb' : m0 (fp + dst + 1) = pb := by rw [Nat.add_assoc]
  have hOpen4 : D4E oF (fvOpen w dst) N (fun c => c.queries = q0 ∧ rfp c = fp ∧ rhp c = hp ∧ mm c = m0)
      (fun _ => FI (3 * (l.length / 3) + l.length % 3)) 14 (fun _ => hp + 1) :=
    (fv_str hblk0.left hmO rfl fun c ⟨hq, hfp, hhp, hm⟩ => by
      have hwf : Fits w w := Nat.lt_two_pow_self
      have h5 : Fits w 5 := by unfold Fits; have : 2 ^ 5 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw5; omega
      refine ⟨by fv_ev [fvOpen, hfp, hm, hpb', hmL]; exact ⟨fits_mono h5 (by omega), fits_mono h5 (by omega),
          fits_mono h5 (by omega), h5, hwf, fits_mono hfitHp (by omega), fits_mono hfitHp (by omega),
          fits_mono hfitHp (by omega), fits_mono hfitHp (by omega), fits_mono hfitL (by omega), fits_mono hfitL (by omega)⟩,
        by fv_ev [fvOpen, hfp, hm, hpb']; omega, by
          constructor
          · exact (execs_queries _ _).trans hq
          · omega
          all_goals fv_ev [fvOpen, hfp, hhp, hm, hpb', hmL]
          · omega
          · rw [hdm, List.drop_length]; rfl⟩).toEx
  have hG : ∀ k c pc', FI k c → FI k (goto c pc') :=
    fun _ _ _ hI => ⟨hI.q, hI.le, hI.hm, hI.hfp, hI.hhp, hI.r1, hI.r0, hI.r2, hI.r5, hI.rw, hI.rd, hI.rp, hI.rj, hI.ra⟩
  have hrem : l.length % 3 < 3 := Nat.mod_lt _ (by decide)
  have hTri4 := (fv_for (spec := spec) (M := M) (Inv := fun n => FI (3 * n + l.length % 3)) (n := l.length / 3) hblk0.right.left rfl hmTri rfl hoTri
    (fun n => hG _)
    (fun _ hI => by simp only [condHolds, hI.rj, hI.r5, decide_eq_true_eq]; omega)
    (fun _ _ hI => by simp only [condHolds, hI.rj, hI.r5, decide_eq_false_iff_not]; omega)
    (fun n c h => by
      rw [show 3 * (n + 1) + l.length % 3 = 3 * n + l.length % 3 + 2 + 1 by omega] at h
      have ⟨s1, t1, h1⟩ := fvBit_facts hw2 hfitHp hfitN hfitL hpb hunp h
      have ⟨s2, t2, h2⟩ := fvBit_facts hw2 hfitHp hfitN hfitL hpb hunp h1
      have ⟨s3, t3, h3⟩ := fvBit_facts hw2 hfitHp hfitN hfitL hpb hunp h2
      exact ⟨by simp only [safeAll_append]; exact ⟨s1, s2, s3⟩, by simp only [instrsTouchedBelow_append]; exact ⟨t1, t2, t3⟩, by simpa only [execs_append] using h3⟩)).mono
    (fun _ h => h) (fun _ _ _ _ h => by simpa using h) le_rfl (fun _ _ _ => le_rfl) le_rfl
  have hTail4 := fv_for (spec := spec) (M := M) (Inv := FI) (n := l.length % 3) hblk0.right.right.left rfl hmBit rfl hoTail
    hG (fun _ hI => by simp only [condHolds, hI.rj, hI.r0, decide_eq_true_eq])
    (fun _ _ hI => by simp only [condHolds, hI.rj, hI.r0, decide_eq_false_iff_not]; omega)
    (fun _ _ h => fvBit_facts hw2 hfitHp hfitN hfitL hpb hunp h)
  have hSt4 : D4E (oF + 58) [.store rDst rAcc] N (FI 0)
      (fun _ c' => c'.queries = q0 ∧ rfp c' = fp ∧ rhp c' = hp ∧ mm c' = Function.update m0 (fp + dst) (bitsToNat l)) 1 (fun _ => hp + 1) :=
    (fv_str hblk0.right.right.right (le_trans (by simp [finValFin, maxFields]) hN) rfl fun c hI =>
      ⟨by fv_ev [], by fv_ev [hI.rd]; omega, (execs_queries _ _).trans hI.q, by fv_ev [hI.hfp], by fv_ev [hI.hhp],
       by fv_ev [hI.hm, hI.rd, hI.ra, List.drop_zero]⟩).toEx
  exact (fv_seq hOpen4 (fv_seq hTri4 (fv_seq hTail4 hSt4 (by simp [fvOpen, fvTri, fvTail, fvBit]) le_rfl) (by simp [fvOpen, fvTri, fvBit]) le_rfl)
    (by simp [fvOpen]) (by simp only [fvBit, List.length_append, List.length_cons, List.length_nil, finValExtra]; omega)).mono
    (fun _ ⟨_, heq'⟩ => by simp only [Prod.mk.injEq] at heq'; exact ⟨heq'.1, heq'.2.1, heq'.2.2.1, heq'.2.2.2⟩)
    (fun _ _ _ ⟨_, heq'⟩ hpost => by simp only [Prod.mk.injEq] at heq'; obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'; exact hpost)
    le_rfl (fun _ _ ⟨_, heq'⟩ => by simp only [Prod.mk.injEq] at heq'; rw [heq'.2.2.1]) le_rfl

end LoopAndFinisher

variable {S : Sig} {O : Ops S}

@[expose] def codeFinVal (w : Nat) (ga : Gen) (la : Nat) : Gen := codeUn ga la (fun _ dst oF => finValFin w dst oF)
@[expose] def castDomBase {ta : Ty S} {b : S.Base} (h : ta = .base b) (v : ta.denote) : S.den b := by cases h; exact v
@[expose] def uncastDomBase {ta : Ty S} {b : S.Base} (h : ta = .base b) (x : S.den b) : ta.denote := by cases h; exact x
@[expose] def castCodNat {tc : Ty S} (h : tc = .nat) (v : tc.denote) : Nat := by cases h; exact v

structure FinValSpec (enc : (b : S.Base) → S.den b → List Bool) (o : O.Op) where
  b : S.Base
  hdom : O.dom o = .base b
  hcod : O.cod o = .nat
  bits : S.den b → List Bool
  enc_eq : ∀ x, enc b x = encN (bits x)
  eval_eq : ∀ x, castCodNat hcod (O.eval o (uncastDomBase hdom x)) = bitsToNat (bits x)

@[expose] def FinValSpec.extra {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (sp : FinValSpec enc o) (v : (O.dom o).denote) : Nat :=
  finValExtra (sp.bits (castDomBase sp.hdom v)).length

theorem genW_finVal {N w : Nat} (hN : 15 ≤ N) (hw : w ≤ N) (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeFinVal w ga la) (la + 59) (opReq ra) La :=
  genW_un hA (fun _ _ _ _ ho => ⟨finValFin_length .., (wideSum_of_smallP hN (by
    simp only [finValFin, fvOpen, fvTri, fvTail, fvBit, List.cons_append, List.nil_append, SmallP, SmallF, true_and, and_true]; omega)).le⟩) (by omega)

end Computational.Proofs.WordRAM.Compile.Templates.FinVal
