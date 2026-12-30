/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.AtomicBitset
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
import ProofLib.Arm64.Concurrent.Lib.Ipm

/-!
# Memory & Instruction Stepping Helpers for `prodcons_queue`

Self-contained `wpStop` memory-step rules (`LDR` 64-bit with optional `SP`, `LDRB` post-index,
`STP`/`LDP` 64-bit offset/pre-index/post-index), `ptsToBytes`/`ptsTo64` persistence to `.discard`,
and stack-frame splitting lemmas over `ProofLib.Core.MtWpUnified`.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueue

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep (MachineRegs fragPtsTo fragPtsToUninit fragCodeAt fragRegs DataCellUR
  MachineFrag MachineRelProp arm64LinuxCpuView UserVaMapped DiscreteVal
  canRead_and_readBytes_of_fragPtsToCore canWrite_of_fragPtsToUninitCore
  machineRelPropCore_update_regs_writeBytes_uninit fragPtsTo_append)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open Iris Iris.BI

private theorem sep_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P with | mk hP mP =>
  cases Q with | mk hQ mQ =>
  congr; funext n x; exact propext ⟨fun hp => h.1 n x hp, fun hq => h.2 n x hq⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc P Q R := sep_eq_of_equiv (BI.sep_assoc (P := P) (Q := Q) (R := R))

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm P Q := sep_eq_of_equiv (BI.sep_comm (P := P) (Q := Q))

private theorem entails_of_ac {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} (h : P = Q) :
    P ⊢ Q := h ▸ .rfl

private theorem pure_intro_sep {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (hφ : φ) (h : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  Entails.trans BI.emp_sep.mpr (BI.sep_mono (BI.pure_intro hφ) h)

private theorem pure_elim_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  Entails.trans BI.sep_and (BI.pure_elim_left h)

private theorem persist_extract_pure {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q R : MtIPropFor Extra}
    (hobs : P ⊢ ⌜φ⌝) (hcont : φ → iprop(P ∗ Q) ⊢ R) : iprop(P ∗ Q) ⊢ R := by
  have h1 : iprop(P ∗ Q) ⊢ iprop((⌜φ⌝ ∧ P) ∗ Q) :=
    BI.sep_mono_left (BI.and_intro hobs .rfl)
  refine Entails.trans h1 ?_
  have h2 : iprop((⌜φ⌝ ∧ P) ∗ Q) ⊢ iprop(⌜φ⌝ ∗ (P ∗ Q)) :=
    Entails.trans (BI.sep_mono_left BI.persistent_and_sep.mp) BI.sep_assoc.mp
  exact Entails.trans h2 (pure_elim_sep_l hcont)

public theorem entails_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra} (h : A ⊢ B) :
    iprop(A ∗ (B -∗ Q)) ⊢ Q := by
  mt_start as ⟨ha, hk⟩; mt_apply hk; mt_apply h; mt_exact ha

/-! ## 1. Persistence (`(.own 1) ~~> .discard`) & Points-To Splitting -/

private theorem atTid_fragPtsTo_threads (tid : Tid) (addr : BitVec 64) (dq : DFrac)
    (bs : List (BitVec 8)) :
    (atTid tid (fragPtsTo addr dq bs)).threads = fun _ => {} := by
  funext t; simp only [atTid, toThreadCpu, fragPtsTo]; split <;> rfl

private theorem mtMachine_discard_ptsToBytes (addr : BitVec 64) (dq : DFrac)
    (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    (◯V (atTid mainTid (fragPtsTo addr dq bs)) : MtMachineUR) ~~>
      (◯V (atTid mainTid (fragPtsTo addr .discard bs)) : MtMachineUR) := by
  let f1 : MtMachineFrag := atTid mainTid (fragPtsTo addr dq bs)
  let f2 : MtMachineFrag := atTid mainTid (fragPtsTo addr .discard bs)
  refine Iris.View.frag_update (R := MtMachineViewRel) fun a _ bf hvr => ?_
  rcases a with ⟨⟨mode, allowOom, ms⟩⟩
  rcases hvr with ⟨hva, hsig, ⟨hthreads, hshared, hlinux, hrx⟩, hconc, htot, hfpcr⟩
  have hth_eq : (f2 • bf).threads = (f1 • bf).threads := by
    funext t; change f2.threads t • bf.threads t = f1.threads t • bf.threads t
    rw [atTid_fragPtsTo_threads, atTid_fragPtsTo_threads]
  have hth_t : ∀ t, (atTid mainTid (fragPtsTo addr .discard bs) • bf).threads t =
      (atTid mainTid (fragPtsTo addr dq bs) • bf).threads t := fun t => congrFun hth_eq t
  refine ⟨hva, hsig, ⟨fun t ht => by rw [hth_eq] at ht ⊢; exact hthreads t ht, hshared, ?_, hrx⟩,
    ?_, ?_, ⟨hfpcr.1, hfpcr.2.1, ?_⟩⟩
  · rcases hlinux with ⟨hdata, hrest⟩
    refine ⟨fun x c hc => ?_, hrest⟩
    change f2.linux.dataMem x • bf.linux.dataMem x = some c at hc
    by_cases hidx : (x - addr).toNat < bs.length
    · let b : DiscreteVal (BitVec 8) := ⟨bs[(x - addr).toNat]'hidx⟩
      have hf2 : f2.linux.dataMem x = some (.inr (.discard, Iris.toAgree b)) := by
        change (fragPtsTo addr .discard bs).dataMem x = _
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
      have hf1 : f1.linux.dataMem x = some (.inr (dq, Iris.toAgree b)) := by
        change (fragPtsTo addr dq bs).dataMem x = _
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
      rw [hf2] at hc
      cases hbfx : bf.linux.dataMem x with
      | none =>
        rw [hbfx] at hc; injection hc with hc_eq; subst hc_eq
        have hold : (f1 • bf).linux.dataMem x = some (.inr (dq, Iris.toAgree b)) := by
          change f1.linux.dataMem x • bf.linux.dataMem x = _; rw [hf1, hbfx]; rfl
        obtain ⟨_, b', hb', hnlf, hr8, hperm⟩ := hdata x _ hold
        refine ⟨Iris.DFrac.valid_discard, b', hb', hnlf, hr8, ?_⟩
        cases dq with | discard => exact hperm | own _ | ownDiscard _ => rw [hperm]; rfl
      | some c2 =>
        rw [hbfx] at hc
        have hold : (f1 • bf).linux.dataMem x =
            Iris.ORA.op (some (.inr (dq, Iris.toAgree b) : DataCellUR)) (some c2) := by
          change f1.linux.dataMem x • bf.linux.dataMem x = _; rw [hf1, hbfx]
        cases c2 with
        | inl _ => exact False.elim (hdata x .invalid hold)
        | invalid => exact False.elim (hdata x .invalid hold)
        | inr p2 =>
          rcases p2 with ⟨dq2, ag2⟩; injection hc with hc_eq; subst hc_eq
          obtain ⟨hdq_op, b', hb', hnlf, hr8, hperm⟩ := hdata x _ hold
          refine ⟨Iris.ORA.Discrete.discrete_valid (Iris.DFrac.update_discard 0 (some dq2) hdq_op.validN),
            b', hb', hnlf, hr8, ?_⟩
          cases dq2 with
          | discard =>
            cases dq with
            | discard => exact hperm
            | own _ | ownDiscard _ =>
              change ms.shared.mem.perm x = some Perm.rw at hperm
              change (ms.shared.mem.perm x).r = true; rw [hperm]; rfl
          | own _ | ownDiscard _ => cases dq <;> exact hperm
    · have hf2 : f2.linux.dataMem x = none := by
        change (fragPtsTo addr .discard bs).dataMem x = none
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      have hf1 : f1.linux.dataMem x = none := by
        change (fragPtsTo addr dq bs).dataMem x = none
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      rw [hf2] at hc
      exact hdata x c (by change f1.linux.dataMem x • bf.linux.dataMem x = some c; rw [hf1]; exact hc)
  · intro hm; obtain ⟨htp, hdit, hexcl⟩ := hconc hm
    exact ⟨fun t => by have := htp t; rw [← hth_t t] at this; exact this,
           fun t hne => by rw [hth_t t] at hne ⊢; exact hdit t hne,
           fun t => by have := hexcl t; rw [← hth_t t] at this; exact this⟩
  · intro hm
    have h := htot hm
    cases mode with
    | conc => exact False.elim hm
    | total => intro t ts hts; rw [hth_t t]; exact h t ts hts
    | totalMon mons =>
      intro t
      have ht := h t
      cases hfind : mons.find? (fun p => p.1 == t) with
      | some p => rw [hfind] at ht; rw [hth_t t]; exact ht
      | none => rw [hfind] at ht; intro ts hts; rw [hth_t t]; exact ht ts hts
  · rcases hfpcr.2.2 with ⟨hm_hw, hzva, hcl, hcpu⟩
    refine ⟨?_, hzva, hcl, hcpu⟩
    cases mode with
    | conc =>
      rcases hm_hw with ⟨h1, h2, h3, h4⟩
      exact ⟨fun t => by rw [hth_t t]; exact h1 t,
             fun t ts hts => by rw [hth_t t]; exact h2 t ts hts,
             fun t => by rw [hth_t t]; exact h3 t,
             fun t => by rw [hth_t t]; exact h4 t⟩
    | total | totalMon _ =>
      exact ⟨fun t ts hts => by rw [hth_t t]; exact hm_hw.1 t ts hts,
             fun t => by rw [hth_t t]; exact hm_hw.2 t⟩

/-- Persist any `ptsToBytes` ownership to `.discard`. -/
public theorem ptsToBytes_persist {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq : DFrac)
    (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq bs ⊢ |==> ptsToBytes addr .discard bs := by
  rw [ptsToBytes_eq, ptsToBytes_eq]
  exact ownUCMRA_update 2 MachineGName (mtMachine_discard_ptsToBytes addr dq bs hlen)

/-- Persist any `ptsTo64` ownership to `.discard`. -/
public theorem ptsTo64_persist {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq : DFrac)
    (v : BitVec 64) :
    ptsTo64 (Extra := Extra) addr dq v ⊢ |==> ptsTo64 addr .discard v := by
  rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq]
  exact ptsToBytes_persist addr dq (leBytes64 v) (by simp [leBytes64])

public theorem ptsToBytes_cons {Extra : Nat → Iris.GFunctor} {addr : BitVec 64} {dq : DFrac}
    {b : BitVec 8} {bs : List (BitVec 8)} (hlen : bs.length + 1 ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq (b :: bs) ⊢
      iprop(ptsTo8 addr dq b ∗ ptsToBytes (addr + 1#64) dq bs) := by
  have h1 : b :: bs = [b] ++ bs := rfl
  rw [h1, ptsToBytes_append addr dq [b] bs (by simp; omega)]
  refine sep_mono ?_ (by simp)
  rw [ptsToBytes_eq, ptsTo8_eq]

public theorem ptsToBytes_split_mid {Extra : Nat → Iris.GFunctor} {addr : BitVec 64} {dq : DFrac}
    {bs : List (BitVec 8)} {off n : Nat} (hle : off + n ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq bs ⊢
      ptsToBytes (addr + BitVec.ofNat 64 off) dq ((bs.drop off).take n) := by
  rw [ptsToBytes_split_at addr dq bs off (by omega) h64]
  refine sep_elim_right.trans ?_
  rw [ptsToBytes_split_at (addr + BitVec.ofNat 64 off) dq (bs.drop off) n
    (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega)]
  exact sep_elim_left

public theorem ptsToBytes_split_16 {Extra : Nat → Iris.GFunctor} {addr : BitVec 64} {dq : DFrac}
    {bs : List (BitVec 8)} (hlen : bs.length = 16) :
    ptsToBytes (Extra := Extra) addr dq bs ⊢
      iprop(∃ v0 v1 : BitVec 64, ptsTo64 addr dq v0 ∗ ptsTo64 (addr + 8#64) dq v1) := by
  rw [ptsToBytes_split_ptsTo64 addr dq bs (by omega) (by omega),
      ptsToBytes_split_ptsTo64 (addr + 8#64) dq (bs.drop 8) (by simp [hlen]) (by simp [hlen])]
  mt_start as ⟨p0, ⟨p1, _⟩⟩
  mt_exists (Arm64.word64OfBytesLE bs 0), (Arm64.word64OfBytesLE (bs.drop 8) 0)
  mt_frame

public theorem ptsToBytes_join2_16 {Extra : Nat → Iris.GFunctor} {addr : BitVec 64}
    {v0 v1 : BitVec 64} :
    iprop(ptsTo64 (Extra := Extra) addr (.own 1) v0 ∗ ptsTo64 (addr + 8#64) (.own 1) v1) ⊢
      iprop(∃ bs : List (BitVec 8), ⌜bs.length = 16⌝ ∗ ptsToBytes addr (.own 1) bs) := by
  mt_start as ⟨h0, h1⟩
  mt_exists (leBytes64 v0 ++ leBytes64 v1)
  mt_splitl []
  · mt_pure; simp [leBytes64]
  · rw [ptsToBytes_append addr (.own 1) (leBytes64 v0) (leBytes64 v1) (by simp [leBytes64])]
    have hlen8 : (leBytes64 v0).length = 8 := by simp [leBytes64]
    rw [hlen8, ptsToBytes_leBytes64_eq, ptsToBytes_leBytes64_eq]
    mt_frame

public theorem ptsToBytes_split_frame96 {Extra : Nat → Iris.GFunctor} {sp : BitVec 64}
    {bs : List (BitVec 8)} (hlen : bs.length = 96) :
    ptsToBytes (Extra := Extra) (sp - 96#64) (.own 1) bs ⊢
      iprop(∃ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : BitVec 64),
        ptsTo64 (sp - 96#64) (.own 1) a0 ∗ ptsTo64 (sp - 88#64) (.own 1) a1 ∗
        ptsTo64 (sp - 80#64) (.own 1) a2 ∗ ptsTo64 (sp - 72#64) (.own 1) a3 ∗
        ptsTo64 (sp - 64#64) (.own 1) a4 ∗ ptsTo64 (sp - 56#64) (.own 1) a5 ∗
        ptsTo64 (sp - 48#64) (.own 1) a6 ∗ ptsTo64 (sp - 40#64) (.own 1) a7 ∗
        ptsTo64 (sp - 32#64) (.own 1) a8 ∗ ptsTo64 (sp - 24#64) (.own 1) a9 ∗
        ptsTo64 (sp - 16#64) (.own 1) a10 ∗ ptsTo64 (sp - 8#64) (.own 1) a11) := by
  have hstep : ∀ (a : BitVec 64) (k : Nat) (xs : List (BitVec 8)), xs.length = 8 * (k + 1) →
      k ≤ 12 →
      ptsToBytes (Extra := Extra) a (.own 1) xs =
        iprop(ptsTo64 a (.own 1) (Arm64.word64OfBytesLE xs 0) ∗
              ptsToBytes (a + 8#64) (.own 1) (xs.drop 8)) :=
    fun a k xs h hk => ptsToBytes_split_ptsTo64 a (.own 1) xs (by omega) (by omega)
  have ha1 : sp - 96#64 + 8#64 = sp - 88#64 := by bv_omega
  have ha2 : sp - 88#64 + 8#64 = sp - 80#64 := by bv_omega
  have ha3 : sp - 80#64 + 8#64 = sp - 72#64 := by bv_omega
  have ha4 : sp - 72#64 + 8#64 = sp - 64#64 := by bv_omega
  have ha5 : sp - 64#64 + 8#64 = sp - 56#64 := by bv_omega
  have ha6 : sp - 56#64 + 8#64 = sp - 48#64 := by bv_omega
  have ha7 : sp - 48#64 + 8#64 = sp - 40#64 := by bv_omega
  have ha8 : sp - 40#64 + 8#64 = sp - 32#64 := by bv_omega
  have ha9 : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
  have ha10 : sp - 24#64 + 8#64 = sp - 16#64 := by bv_omega
  have ha11 : sp - 16#64 + 8#64 = sp - 8#64 := by bv_omega
  rw [hstep _ 11 _ (by omega) (by omega), ha1,
      hstep _ 10 _ (by simp [hlen]) (by omega), ha2,
      hstep _ 9 _ (by simp [hlen]) (by omega), ha3,
      hstep _ 8 _ (by simp [hlen]) (by omega), ha4,
      hstep _ 7 _ (by simp [hlen]) (by omega), ha5,
      hstep _ 6 _ (by simp [hlen]) (by omega), ha6,
      hstep _ 5 _ (by simp [hlen]) (by omega), ha7,
      hstep _ 4 _ (by simp [hlen]) (by omega), ha8,
      hstep _ 3 _ (by simp [hlen]) (by omega), ha9,
      hstep _ 2 _ (by simp [hlen]) (by omega), ha10,
      hstep _ 1 _ (by simp [hlen]) (by omega), ha11,
      hstep _ 0 _ (by simp [hlen]) (by omega)]
  mt_start as ⟨p0, ⟨p1, ⟨p2, ⟨p3, ⟨p4, ⟨p5, ⟨p6, ⟨p7, ⟨p8, ⟨p9, ⟨p10, ⟨p11, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_exists (Arm64.word64OfBytesLE bs 0),
    (Arm64.word64OfBytesLE (bs.drop 8) 0),
    (Arm64.word64OfBytesLE ((bs.drop 8).drop 8) 0),
    (Arm64.word64OfBytesLE (((bs.drop 8).drop 8).drop 8) 0),
    (Arm64.word64OfBytesLE ((((bs.drop 8).drop 8).drop 8).drop 8) 0),
    (Arm64.word64OfBytesLE (((((bs.drop 8).drop 8).drop 8).drop 8).drop 8) 0),
    (Arm64.word64OfBytesLE ((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) 0),
    (Arm64.word64OfBytesLE (((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) 0),
    (Arm64.word64OfBytesLE ((((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) 0),
    (Arm64.word64OfBytesLE (((((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) 0),
    (Arm64.word64OfBytesLE ((((((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) 0),
    (Arm64.word64OfBytesLE (((((((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) 0)
  mt_frame

public theorem ptsToBytes_split_frame112 {Extra : Nat → Iris.GFunctor} {sp : BitVec 64}
    {bs : List (BitVec 8)} (hlen : bs.length = 112) :
    ptsToBytes (Extra := Extra) (sp - 112#64) (.own 1) bs ⊢
      iprop(∃ (l0 l1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : BitVec 64),
        ptsTo64 (sp - 112#64) (.own 1) l0 ∗ ptsTo64 (sp - 104#64) (.own 1) l1 ∗
        ptsTo64 (sp - 96#64) (.own 1) a0 ∗ ptsTo64 (sp - 88#64) (.own 1) a1 ∗
        ptsTo64 (sp - 80#64) (.own 1) a2 ∗ ptsTo64 (sp - 72#64) (.own 1) a3 ∗
        ptsTo64 (sp - 64#64) (.own 1) a4 ∗ ptsTo64 (sp - 56#64) (.own 1) a5 ∗
        ptsTo64 (sp - 48#64) (.own 1) a6 ∗ ptsTo64 (sp - 40#64) (.own 1) a7 ∗
        ptsTo64 (sp - 32#64) (.own 1) a8 ∗ ptsTo64 (sp - 24#64) (.own 1) a9 ∗
        ptsTo64 (sp - 16#64) (.own 1) a10 ∗ ptsTo64 (sp - 8#64) (.own 1) a11) := by
  have ha1 : sp - 112#64 + 8#64 = sp - 104#64 := by bv_omega
  have ha2 : sp - 104#64 + 8#64 = sp - 96#64 := by bv_omega
  rw [ptsToBytes_split_ptsTo64 (sp - 112#64) (.own 1) bs (by omega) (by omega), ha1,
      ptsToBytes_split_ptsTo64 (sp - 104#64) (.own 1) (bs.drop 8) (by simp [hlen]) (by simp [hlen]), ha2]
  refine (sep_mono .rfl (sep_mono .rfl (ptsToBytes_split_frame96 (sp := sp) (by simp [hlen])))).trans ?_
  mt_start as ⟨pl0, ⟨pl1, ⟨%a0, ⟨%a1, ⟨%a2, ⟨%a3, ⟨%a4, ⟨%a5, ⟨%a6, ⟨%a7, ⟨%a8, ⟨%a9, ⟨%a10, ⟨%a11,
    ⟨p0, ⟨p1, ⟨p2, ⟨p3, ⟨p4, ⟨p5, ⟨p6, ⟨p7, ⟨p8, ⟨p9, ⟨p10, p11⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_exists (Arm64.word64OfBytesLE bs 0), (Arm64.word64OfBytesLE (bs.drop 8) 0),
    a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11
  mt_frame

public theorem mod16_sub {x c : BitVec 64} (hx : x.toNat % 16 = 0) (hc : c.toNat % 16 = 0) :
    (x - c).toNat % 16 = 0 := by
  have h1 : x.toNat < 2 ^ 64 := x.isLt
  have h2 : c.toNat < 2 ^ 64 := c.isLt
  have h3 : (x - c).toNat = (x.toNat + (2 ^ 64 - c.toNat)) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]; omega
  rw [h3]; omega

public theorem mod16_add {x c : BitVec 64} (hx : x.toNat % 16 = 0) (hc : c.toNat % 16 = 0) :
    (x + c).toNat % 16 = 0 := by
  rw [BitVec.toNat_add]; omega

/-! ## 2. Low-Level Read/Write Auth Helpers -/

private theorem checkRegSPAligned_of_cond {s : Arm64.State} {rn : Reg} {rb : MachineRegs}
    (hrb : MachineRegs.ofState s = rb) (hsp : rn = .sp → rb.sp.toNat % 16 = 0) :
    checkRegSPAligned s rn = true := by
  cases rn with
  | sp =>
    have hsp_eq : s.sp = rb.sp := by
      have := congrArg MachineRegs.sp hrb
      simpa [MachineRegs.ofState] using this
    have hm : s.sp.toNat % 16 = 0 := by rw [hsp_eq]; exact hsp rfl
    simp only [checkRegSPAligned, CpuState.spAligned]
    have h15 : s.sp &&& 15#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      change s.sp.toNat &&& (2 ^ 4 - 1) = 0
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact hm
    simp [h15]
  | _ => simp [checkRegSPAligned]

private theorem read64_of_read8_leBytes64 {m : Memory} {addr : BitVec 64} {v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < 8), m.read8 (addr + BitVec.ofNat 64 i) = (leBytes64 v)[i]'hi) :
    m.read64 addr = v := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [AsmCore.Mem.read64]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8
  · simp [c0]
  by_cases c1 : i < 16
  · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  by_cases c2 : i < 24
  · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega,
      show 16 + (i - 8 - 8) = i by omega]
  by_cases c3 : i < 32
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
  by_cases c4 : i < 40
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
      show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
  by_cases c5 : i < 48
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
  by_cases c6 : i < 56
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
      show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem write64_eq_writeBytes {m : Memory} {addr v : BitVec 64} :
    m.write64 addr v = m.writeBytes addr (leBytes64 v) :=
  AtomSep.write64_eq_writeBytes_core m addr v

private theorem writeBytes_append {m : Memory} {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)} :
    m.writeBytes addr (bs1 ++ bs2) = (m.writeBytes addr bs1).writeBytes (addr + BitVec.ofNat 64 bs1.length) bs2 := by
  induction bs1 generalizing m addr with
  | nil => simp [AsmCore.Mem.writeBytes]
  | cons b bs ih =>
    simp only [List.cons_append, AsmCore.Mem.writeBytes, List.length_cons]
    rw [ih]; congr 1; bv_omega

private theorem userVaMapped_writeBytes {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hva : UserVaMapped m) : UserVaMapped (m.writeBytes addr bs) := by
  intro a hmp
  rw [AtomSep.perm_writeBytes_core] at hmp
  exact hva a hmp

private theorem ptsTo8_read_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {b : BitVec 8}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr dq [b]))) :
    ms.shared.mem.canRead addr 1 = true ∧ ms.shared.mem.read8 addr = b := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1; rw [projectTid_atTid] at hm
  have hm' : MachineRelProp (ms.toThreadSingle ts) (fragPtsTo addr dq [b] • HasUnit.unit) := by
    rwa [ORA.unit_right_id_L]
  have hcr := canRead_and_readBytes_of_fragPtsToCore arm64LinuxCpuView hm'
  refine ⟨?_, ?_⟩
  · simpa [arm64LinuxCpuView, GhostMtState.shared, MtState.toThreadSingle] using hcr.2.1
  · have h0 := hcr.2.2.2 0 (by simp)
    simpa [arm64LinuxCpuView, GhostMtState.shared, MtState.toThreadSingle] using h0

private theorem ownMtStateAuth_ptsTo8_read {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {b : BitVec 8}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo8 addr dq b) ⊢
      ⌜ms.shared.mem.canRead addr 1 = true ∧ ms.shared.mem.read8 addr = b⌝ := by
  rw [ptsTo8_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans (BI.pure_mono (fun h => ptsTo8_read_of_mtRel hts h.2.2))

private theorem ptsTo64_read_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {v : BitVec 64}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr dq (leBytes64 v)))) :
    ms.shared.mem.canRead addr 8 = true ∧ ms.shared.mem.read64 addr = v := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1; rw [projectTid_atTid] at hm
  have hm' : MachineRelProp (ms.toThreadSingle ts) (fragPtsTo addr dq (leBytes64 v) • HasUnit.unit) := by
    rwa [ORA.unit_right_id_L]
  have hcr := canRead_and_readBytes_of_fragPtsToCore arm64LinuxCpuView hm'
  refine ⟨?_, read64_of_read8_leBytes64 fun i hi => hcr.2.2.2 i hi⟩
  simpa [leBytes64, arm64LinuxCpuView, GhostMtState.shared, MtState.toThreadSingle] using hcr.2.1

private theorem ownMtStateAuth_ptsTo64_read {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {v : BitVec 64}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 addr dq v) ⊢
      ⌜ms.shared.mem.canRead addr 8 = true ∧ ms.shared.mem.read64 addr = v⌝ := by
  rw [ptsTo64_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans (BI.pure_mono (fun h => ptsTo64_read_of_mtRel hts h.2.2))

private theorem ptsTo64_canWrite_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {v : BitVec 64}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr (.own 1) (leBytes64 v)))) :
    ms.shared.mem.canWrite addr 8 = true := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1; rw [projectTid_atTid] at hm
  have hm' : MachineRelProp (ms.toThreadSingle ts) (fragPtsTo addr (.own 1) (leBytes64 v) • HasUnit.unit) := by
    rwa [ORA.unit_right_id_L]
  have huninit := ptsTo_to_uninit_rel (by simp [leBytes64]) hm'
  have hcw := canWrite_of_fragPtsToUninitCore arm64LinuxCpuView huninit
  simpa [leBytes64, arm64LinuxCpuView, GhostMtState.shared, MtState.toThreadSingle] using hcw.2

private theorem ownMtStateAuth_ptsTo64_canWrite {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {v : BitVec 64}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 addr (.own 1) v) ⊢
      ⌜ms.shared.mem.canWrite addr 8 = true⌝ := by
  rw [ptsTo64_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans (BI.pure_mono (fun h => ptsTo64_canWrite_of_mtRel hts h.2.2))

private theorem mtHwMonRel_conc_regs_applyThreadSingle_pq
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {f f' : MachineFrag} {ff : MtMachineFrag}
    (hf_hw : f.hwMon = { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none })
    (hf'_hw : f'.hwMon = { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none })
    (hzva : s'.zvaGranule = ms.shared.zvaGranule)
    (hcache : s'.cacheLine = ms.shared.cacheLine)
    (hcpu : s'.cpu = ms.shared.cpu)
    (hhw : MtHwMonRel .conc ms (atTid tid f • ff)) :
    MtHwMonRel .conc (ms.applyThreadSingle tid ts s' newMon invOthers) (atTid tid f' • ff) := by
  have heq_excl : ∀ t, ((atTid tid f' • ff).threads t).exclMonAddr =
      ((atTid tid f • ff).threads t).exclMonAddr := fun t => by
    simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMonAddr]
    split <;> simp [hf_hw, hf'_hw]
  have heq_conc : ∀ t, ((atTid tid f' • ff).threads t).concExclMonAddr =
      ((atTid tid f • ff).threads t).concExclMonAddr := fun t => by
    simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr]
    split <;> rfl
  have hzf : (atTid tid f').zvaGranule = (atTid tid f).zvaGranule := by simp [atTid, hf_hw, hf'_hw]
  have hcf : (atTid tid f').cacheLine = (atTid tid f).cacheLine := by simp [atTid, hf_hw, hf'_hw]
  have hcpuf : (atTid tid f').cpuBits = (atTid tid f).cpuBits := by simp [atTid, hf_hw, hf'_hw]
  refine ⟨⟨fun t => by rw [heq_excl t]; exact hhw.1.1 t, fun t ts' hts' => ?_,
    fun t => by rw [heq_conc t]; exact hhw.1.2.2.1 t,
    fun t => by rw [heq_excl t, heq_conc t]; exact hhw.1.2.2.2 t⟩,
    fun ag hag => ?_, fun ag hag => ?_, fun ag hag => ?_⟩
  · rw [heq_conc t]
    by_cases ht : t = tid
    · subst t
      have hnone : ((atTid tid f • ff).threads tid).concExclMonAddr = none :=
        mtExclMonAddrConcDisjoint_conc_none_of_excl_some hhw.1.2.2.2 (by
          simp only [MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte, toThreadCpu,
            ThreadCpuFrag.op_exclMonAddr, hf_hw]
          cases (ff.threads tid).exclMonAddr <;> rfl)
      rw [hnone]; trivial
    · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts'
      cases invOthers with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hts'
        exact hhw.1.2.1 t ts' hts'
      | true =>
        simp only [↓reduceIte] at hts'
        cases hprev : ms.threads t with
        | none => rw [hprev] at hts'; cases hts'
        | some ts0 =>
          rw [hprev] at hts'; simp only [Option.map_some, Option.some.injEq] at hts'; subst hts'
          have hrel0 := hhw.1.2.1 t ts0 hprev
          unfold ThreadState.invalidateExclMonIfChanged
          cases hm0 : ts0.exclMon with
          | none => exact exclMonAddrRelConc_none_mon (hhw.1.2.2.1 t)
          | some mon0 =>
            dsimp only
            split
            · exact exclMonAddrRelConc_none_mon (hhw.1.2.2.1 t)
            · rw [← hm0]; exact hrel0
  · have hag' : (atTid tid f • ff).zvaGranule = some ag := by
      simpa only [MtMachineFrag.op_zvaGranule, hzf] using hag
    have hsz : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.zvaGranule =
        ms.shared.zvaGranule := hzva
    rw [hsz]; exact hhw.2.1 ag hag'
  · have hag' : (atTid tid f • ff).cacheLine = some ag := by
      simpa only [MtMachineFrag.op_cacheLine, hcf] using hag
    have hsc : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.cacheLine =
        ms.shared.cacheLine := hcache
    rw [hsc]; exact hhw.2.2.1 ag hag'
  · have hag' : (atTid tid f • ff).cpuBits = some ag := by
      simpa only [MtMachineFrag.op_cpuBits, hcpuf] using hag
    have hsc : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.cpu =
        ms.shared.cpu := hcpu
    rw [hsc]; exact hhw.2.2.2 ag hag'

private theorem mtStateAuth_update_regs_write64x2_apply {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {s' : Arm64.State}
    {newMon : Option ExclMonitor} {invOthers : Bool}
    {rb rb' : MachineRegs} {ea : BitVec 64} {old1 old2 new1 new2 : BitVec 64}
    (hts : ms.threads tid = some ts)
    (hva : UserVaMapped ms.shared.mem)
    (hsig : MtSigStateInv ms)
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = (ms.shared.mem.write64 ea new1).write64 (ea + 8#64) new2)
    (htpidr : s'.tpidrEl0 = ts.tpidrEl0)
    (hdit : s'.dit = ts.dit)
    (hos : s'.os = (ms.toThreadSingle ts).os)
    (hexcl : s'.exclFails.length ≤ ts.exclFails.length)
    (hicache : ∀ a, (ms.shared.icache a).rank ≤ (s'.icache a).rank := by
      intro _; exact Nat.le_refl _)
    (hfpcr : s'.fpcr = ts.fpcr := by rfl)
    (hmov : ts.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none := by intro h; exact h)
    (hzva : s'.zvaGranule = ms.shared.zvaGranule := by rfl)
    (hcache : s'.cacheLine = ms.shared.cacheLine := by rfl)
    (hcpu : s'.cpu = ms.shared.cpu := by rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗
          ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                  regsOwnAt tid rb' ∗
                  ptsTo64 ea (.own 1) new1 ∗ ptsTo64 (ea + 8#64) (.own 1) new2) := by
  simp only [regsOwnAt_eq, ptsTo64_eq_atTid tid]
  have hop_old : (atTid tid (fragPtsTo ea (.own 1) (leBytes64 old1)) •
      atTid tid (fragPtsTo (ea + 8#64) (.own 1) (leBytes64 old2)) : MtMachineFrag) =
      atTid tid (fragPtsTo ea (.own 1) (leBytes64 old1 ++ leBytes64 old2)) := by
    rw [← atTid_op]
    congr 1
    have := fragPtsTo_append (addr := ea) (dq := .own 1) (bs1 := leBytes64 old1) (bs2 := leBytes64 old2)
      (by simp [leBytes64])
    simpa [leBytes64] using this.symm
  have hop_new : (atTid tid (fragPtsTo ea (.own 1) (leBytes64 new1)) •
      atTid tid (fragPtsTo (ea + 8#64) (.own 1) (leBytes64 new2)) : MtMachineFrag) =
      atTid tid (fragPtsTo ea (.own 1) (leBytes64 new1 ++ leBytes64 new2)) := by
    rw [← atTid_op]
    congr 1
    have := fragPtsTo_append (addr := ea) (dq := .own 1) (bs1 := leBytes64 new1) (bs2 := leBytes64 new2)
      (by simp [leBytes64])
    simpa [leBytes64] using this.symm
  have hmem_wb : s'.mem = ms.shared.mem.writeBytes ea (leBytes64 new1 ++ leBytes64 new2) := by
    rw [hmem, write64_eq_writeBytes, write64_eq_writeBytes]
    have := writeBytes_append (m := ms.shared.mem) (addr := ea) (bs1 := leBytes64 new1) (bs2 := leBytes64 new2)
    simpa [leBytes64] using this.symm
  rw [← ownMtFrag_op (atTid tid (fragPtsTo ea (.own 1) (leBytes64 old1))),
      ← ownMtFrag_op (atTid tid (fragPtsTo ea (.own 1) (leBytes64 new1))),
      hop_old, hop_new,
      ← ownMtFrag_op (atTid tid (fragRegs rb)), ← ownMtFrag_op (atTid tid (fragRegs rb')),
      ← atTid_op, ← atTid_op]
  refine ownMtStateAuth_frag_update
    (hva' := by change UserVaMapped s'.mem; rw [hmem_wb]; exact userVaMapped_writeBytes hva)
    (hsig' := mtSigStateInv_applyThreadSingle hts hsig hos)
    (hrel := fun ff _ _ hmr => ?_)
    (hnoOwn := fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
    (hdit := fun ff hd => mtDitRel_applyThreadSingle hts hdit (mtDitRel_mono_right hd))
    (hmon := fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
    (hfpcr' := fun h => mtFpcrInv_applyThreadSingle hts h hfpcr)
    (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h (hmov (mtMovprfxInv_toThreadSingle h hts)))
    (hhw' := fun ff _ hhw => mtHwMonRel_conc_regs_applyThreadSingle_pq rfl rfl hzva hcache hcpu hhw)
  have hts_mr := (mtMachineRelProp_threadSingle_iff hts _).mp hmr
  refine mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_right hmr) ?_ ?_ ?_
  · have hs := hts_mr.2.1
    rw [projectTid_op, projectTid_atTid] at hs
    let oldBs := leBytes64 old1 ++ leBytes64 old2
    let newBs := leBytes64 new1 ++ leBytes64 new2
    have hswap1 : (fragRegs rb • fragPtsTo ea (.own 1) oldBs) • projectTid tid ff =
        fragPtsTo ea (.own 1) oldBs • (fragRegs rb • projectTid tid ff) := by
      rw [ORA.comm (x := fragRegs rb), ← ORA.assoc]
    have hswap2 : fragPtsToUninit ea newBs.length • (fragRegs rb • projectTid tid ff) =
        (fragRegs rb • fragPtsToUninit ea newBs.length) • projectTid tid ff := by
      rw [ORA.assoc, ORA.comm (x := fragPtsToUninit ea _)]
    rw [hswap1] at hs
    have hu := ptsTo_to_uninit_rel (by show oldBs.length ≤ 2 ^ 64; simp [oldBs, leBytes64]) hs
    have hlen_eq : oldBs.length = newBs.length := by simp [oldBs, newBs, leBytes64]
    rw [hlen_eq, hswap2] at hu
    have hu_ef := machineRelProp_exclFails_le (ef' := s'.exclFails) hexcl hu
    exact machineRelPropCore_update_regs_writeBytes_uninit arm64LinuxCpuView
      (s := { ms.toThreadSingle ts with exclFails := s'.exclFails }) (s' := s')
      hrb' (by change s'.mem = ms.shared.mem.writeBytes ea newBs; exact hmem_wb)
      htpidr ⟨congrArg (·.brkStart) hos, congrArg (·.brk) hos⟩
      (congrArg (·.physMemAvail) hos) (congrArg (·.fs) hos) (congrArg (·.trace) hos)
      (congrArg (·.sigActions) hos) (congrArg (·.sigAltStack) hos) rfl hu_ef
      (congrArg (·.sigMask) hos) (congrArg (·.sigPending) hos) hicache
      (hstk := congrArg (·.isStackByte) hos)
  · have hmon := hts_mr.2.2.2.2.1
    simpa [atTid, projectTid, toThreadCpu, fragRegs, AtomSep.fragRegsCore, fragPtsTo,
      AtomSep.fragPtsToCore] using hmon
  · have hhw := hts_mr.2.2.2.2.2.1; rw [projectTid_op, projectTid_atTid] at hhw; exact hhw

/-! ## 3. Single-Step `wpOneStepModeStop .tot` Rules -/

private theorem wpOneStep_ldrb_postIdx {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {b : BitVec 8} {rn rt : Reg} {dq : DFrac}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W8 false rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo8 ea dq b) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg32 rt (b.zeroExtend 32)) ∗
              ptsTo8 ea dq b)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo8 ea dq b ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _) fun hagree => ?_
  have hva : UserVaMapped ms.shared.mem := hagree.1
  have hsig : MtSigStateInv ms := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) = some (.ldr .W32 .W8 false rt (.PostIndex rn off)) :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            codeWord pc word ∗ erasedTrace ∗ ptsTo8 ea dq b ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb_eq => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo8 ea dq b) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_ptsTo8_read hts) fun hread => ?_
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  have hs_rn : (ms.toThreadSingle ts).readReg64 rn = ea := by
    have := congrArg (fun r => r.readReg64 rn) hrb_eq
    simpa [MachineRegs.readReg64_ofState, hea] using this
  let s := ms.toThreadSingle ts
  let s' := Arm64.execInstPure (.ldr .W32 .W8 false rt (.PostIndex rn off)) s
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hread.1
  have hs'_eq : s' = ((s.writeReg64 rn (ea + off)).writeReg .W32 rt (b.zeroExtend 64)).advancePC := by
    simp only [s', Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, show s.readReg64 rn = ea from hs_rn, huntag, MemWidth.bytes,
      show s.mem = ms.shared.mem from rfl, hread.1, AsmCore.Mem.readSized, hread.2]
  have hpc' : s'.pc = pc + 4#64 := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
      s, MtState.toThreadSingle, hts_pc]
  have hrun' : s'.status = .Running := by
    rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64,
      s, MtState.toThreadSingle, htrun]
  have hrb' : MachineRegs.ofState s' = (rb.writeReg64 rn (ea + off)).writeReg32 rt (b.zeroExtend 32) := by
    rw [hs'_eq]
    have htr : (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by bv_omega
    have hw32 : ∀ st : Arm64.State, st.writeReg .W32 rt (b.zeroExtend 64) = st.writeReg32 rt (b.zeroExtend 32) := by
      intro st; simp only [CpuState.writeReg, CpuState.writeReg32]
      congr 1; bv_omega
    rw [hw32]
    calc MachineRegs.ofState ((s.writeReg64 rn (ea + off)).writeReg32 rt (b.zeroExtend 32)).advancePC
      _ = MachineRegs.ofState ((s.writeReg64 rn (ea + off)).writeReg32 rt (b.zeroExtend 32)) := by
        simp [CpuState.advancePC, MachineRegs.ofState]
      _ = (MachineRegs.ofState (s.writeReg64 rn (ea + off))).writeReg32 rt (b.zeroExtend 32) :=
        MachineRegs.ofState_writeReg32 _ rt _
      _ = (rb.writeReg64 rn (ea + off)).writeReg32 rt (b.zeroExtend 32) := by
        rw [MachineRegs.ofState_writeReg64, hrb_eq]
  have hmem' : s'.mem = ms.shared.mem := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s, GhostMtState.shared, MtState.toThreadSingle]
  have htpidr' : s'.tpidrEl0 = ts.tpidrEl0 := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s, MtState.toThreadSingle]
  have hdit' : s'.dit = ts.dit := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s, MtState.toThreadSingle]
  have hos' : s'.os = s.os := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s]
  have hexcl' : s'.exclFails.length ≤ ts.exclFails.length := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s, MtState.toThreadSingle]
  have hfpcr' : s'.fpcr = ts.fpcr := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s, MtState.toThreadSingle]
  have hsve' : s'.sve = ts.sve := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s, MtState.toThreadSingle]
  have hcpu' : s'.cpu = ms.shared.cpu := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s, GhostMtState.shared, MtState.toThreadSingle]
  have hzva' : s'.zvaGranule = ms.shared.zvaGranule := congrArg (·.zvaGranule) hcpu'
  have hcache' : s'.cacheLine = ms.shared.cacheLine := congrArg (·.cacheLine) hcpu'
  have hexclMon' : s'.exclMon = ts.exclMon := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s, MtState.toThreadSingle]
  have hex_det : (Arm64.execInst (.ldr .W32 .W8 false rt (.PostIndex rn off)) s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts (.ldr .W32 .W8 false rt (.PostIndex rn off)),
    MtStep.exec hge hos_ms htrun hts_fw hfetch (by simp) hex_det⟩ ?_
  apply BI.forall_intro; intro ms'_raw; apply BI.wand_intro_left; refine pure_elim_sep_l fun hstep => ?_
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' ts.exclMon false := by
    simpa [execThreadPure, applyThreadExec, instrMayWriteMem, hexclMon', s, s', GhostMtState.toThreadSingle] using
      mtStep_exec_inv hos_ms hts_fw hfetch (by simp) hstep hmov rfl
        (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
        (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' ts.exclMon false
  have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hmon_pres : ExclMonPreservedOrCleared ms ms' :=
    exclMonPreserved_applyThreadSingle hts (Or.inr rfl)
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := by
    simp [ms', GhostMtState.applyThreadSingle]
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ownExclMonAuth ms ∗
             erasedTrace ∗ codeWord pc word ∗ ptsTo8 ea dq b ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step (mtStateAuth_update_regs_apply (newMon := ts.exclMon) (invOthers := false)
      hts hva hsig hrb' hmem' htpidr' hdit' hos' hexcl'
      (hicache := fun a => by
        rw [hs'_eq]; exact Nat.le_refl _)
      (hfpcr := hfpcr')
      (hmov := fun h => by rw [hsve']; exact h)
      (hzva := hzva') (hcache := hcache') (hcpu := hcpu'))
    (entails_of_ac (show _ = iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
      (ownTraceChanAuth tr rem ∗ ownExclMonAuth ms ∗ erasedTrace ∗ codeWord pc word ∗
       ptsTo8 ea dq b ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step (exclMon_step_ro (ms' := ms') (by simp [ms', GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, hmem'])
      (by simp [ms', GhostMtState.applyThreadSingle]) hmon_pres)
    (entails_of_ac (show _ = iprop(ownExclMonAuth (Extra := Extra) ms ∗
      (ownMtStateAuth ms' ∗
       regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg32 rt (b.zeroExtend 32)) ∗
       ownTraceChanAuth tr rem ∗ erasedTrace ∗ codeWord pc word ∗ ptsTo8 ea dq b ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem)
    (entails_of_ac (show _ = iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
      (ownMtStateAuth ms' ∗
       regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg32 rt (b.zeroExtend 32)) ∗
       ownExclMonAuth ms' ∗
       codeWord pc word ∗ ptsTo8 ea dq b ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem') ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg32 rt (b.zeroExtend 32)) ∗
             ownExclMonAuth ms' ∗
             erasedTrace ∗ codeWord pc word ∗ ptsTo8 ea dq b ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (BI.exists_intro ms')
  simp only [hnot_gt, ↓reduceIte]
  refine pure_intro_sep ⟨ms_applyThreadSingle_of_lthreads hl,
    ghostMtStepRel_applyThreadSingle ms tid ts s' ts.exclMon false⟩ ?_
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra)
    (prog := prog) (stop := stop) (newMon := ts.exclMon) (invOthers := false)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' ts.exclMon false))
    (rem' := rem') hwf hge hts htrun hts_fw hrun'
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms' ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os
               (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem' ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗
             ownExclMonAuth ms') ∗
            (regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg32 rt (b.zeroExtend 32)) ∗
             ptsTo8 ea dq b) ∗ (erasedTrace ∗ codeWord pc word)) by ac_rfl)) ?_
  refine (BI.sep_mono_left hsi).trans ((BI.sep_mono_right BI.sep_elim_left).trans (BI.sep_mono_right ?_))
  refine (pure_intro_sep htn .rfl).trans (BI.sep_emp.mpr.trans (BI.sep_mono_right ?_))
  exact BI.sep_emp.mpr.trans (BI.sep_mono_left wokenRegsPoolU_applyThreadSingle)

private theorem wpOneStep_ldr64_any {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64} {rn rt : Reg} {dq : DFrac}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea dq v)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _) fun hagree => ?_
  have hva := hagree.1; have hsig := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) = some (.ldr .W64 .W64 false rt (.Offset rn off)) :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            codeWord pc word ∗ erasedTrace ∗ ptsTo64 ea dq v ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb_eq => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 ea dq v) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_ptsTo64_read hts) fun hread => ?_
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  let s := ms.toThreadSingle ts
  have hs_rn : s.readReg64 rn = rb.readReg64 rn := by
    have := congrArg (fun r => r.readReg64 rn) hrb_eq; simpa [MachineRegs.readReg64_ofState, s] using this
  have hsp_ok : checkRegSPAligned s rn = true := checkRegSPAligned_of_cond hrb_eq hsp
  let s' := Arm64.execInstPure (.ldr .W64 .W64 false rt (.Offset rn off)) s
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hread.1
  have hs'_eq : s' = (s.writeReg .W64 rt v).advancePC := by
    simp only [s', Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
      hsp_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalAddrMode, hs_rn, hea, huntag,
      MemWidth.bytes, show s.mem = ms.shared.mem from rfl, hread.1, AsmCore.Mem.readSized, hread.2]
  have hpc' : s'.pc = pc + 4#64 := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s, MtState.toThreadSingle, hts_pc]
  have hrun' : s'.status = .Running := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s, MtState.toThreadSingle, htrun]
  have hrb' : MachineRegs.ofState s' = rb.writeReg64 rt v := by
    rw [hs'_eq]
    calc MachineRegs.ofState ((s.writeReg .W64 rt v).advancePC)
      _ = MachineRegs.ofState (s.writeReg64 rt v) := by simp [CpuState.advancePC, CpuState.writeReg, MachineRegs.ofState]
      _ = rb.writeReg64 rt v := by rw [MachineRegs.ofState_writeReg64, hrb_eq]
  have hmem' : s'.mem = ms.shared.mem := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s, GhostMtState.shared, MtState.toThreadSingle]
  have htpidr' : s'.tpidrEl0 = ts.tpidrEl0 := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s, MtState.toThreadSingle]
  have hdit' : s'.dit = ts.dit := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s, MtState.toThreadSingle]
  have hos' : s'.os = s.os := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s]
  have hexcl' : s'.exclFails.length ≤ ts.exclFails.length := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s, MtState.toThreadSingle]
  have hfpcr' : s'.fpcr = ts.fpcr := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s, MtState.toThreadSingle]
  have hsve' : s'.sve = ts.sve := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s, MtState.toThreadSingle]
  have hcpu' : s'.cpu = ms.shared.cpu := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s, GhostMtState.shared, MtState.toThreadSingle]
  have hzva' : s'.zvaGranule = ms.shared.zvaGranule := congrArg (·.zvaGranule) hcpu'
  have hcache' : s'.cacheLine = ms.shared.cacheLine := congrArg (·.cacheLine) hcpu'
  have hexclMon' : s'.exclMon = ts.exclMon := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s, MtState.toThreadSingle]
  have hex_det : (Arm64.execInst (.ldr .W64 .W64 false rt (.Offset rn off)) s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts (.ldr .W64 .W64 false rt (.Offset rn off)),
    MtStep.exec hge hos_ms htrun hts_fw hfetch (by simp) hex_det⟩ ?_
  apply BI.forall_intro; intro ms'_raw; apply BI.wand_intro_left; refine pure_elim_sep_l fun hstep => ?_
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' ts.exclMon false := by
    simpa [execThreadPure, applyThreadExec, instrMayWriteMem, hexclMon', s, s', GhostMtState.toThreadSingle] using
      mtStep_exec_inv hos_ms hts_fw hfetch (by simp) hstep hmov rfl
        (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
        (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' ts.exclMon false
  have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hmon_pres : ExclMonPreservedOrCleared ms ms' :=
    exclMonPreserved_applyThreadSingle hts (Or.inr rfl)
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := by simp [ms', GhostMtState.applyThreadSingle]
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ownExclMonAuth ms ∗
             erasedTrace ∗ codeWord pc word ∗ ptsTo64 ea dq v ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step (mtStateAuth_update_regs_apply (newMon := ts.exclMon) (invOthers := false)
      hts hva hsig hrb' hmem' htpidr' hdit' hos' hexcl'
      (hicache := fun a => by
        rw [hs'_eq]; exact Nat.le_refl _)
      (hfpcr := hfpcr')
      (hmov := fun h => by rw [hsve']; exact h)
      (hzva := hzva') (hcache := hcache') (hcpu := hcpu'))
    (entails_of_ac (show _ = iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
      (ownTraceChanAuth tr rem ∗ ownExclMonAuth ms ∗ erasedTrace ∗ codeWord pc word ∗
       ptsTo64 ea dq v ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step (exclMon_step_ro (ms' := ms') (by simp [ms', GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, hmem'])
      (by simp [ms', GhostMtState.applyThreadSingle]) hmon_pres)
    (entails_of_ac (show _ = iprop(ownExclMonAuth (Extra := Extra) ms ∗
      (ownMtStateAuth ms' ∗ regsOwnAt tid (rb.writeReg64 rt v) ∗
       ownTraceChanAuth tr rem ∗ erasedTrace ∗ codeWord pc word ∗ ptsTo64 ea dq v ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem)
    (entails_of_ac (show _ = iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
      (ownMtStateAuth ms' ∗ regsOwnAt tid (rb.writeReg64 rt v) ∗
       ownExclMonAuth ms' ∗
       codeWord pc word ∗ ptsTo64 ea dq v ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem') ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid (rb.writeReg64 rt v) ∗
             ownExclMonAuth ms' ∗
             erasedTrace ∗ codeWord pc word ∗ ptsTo64 ea dq v ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (BI.exists_intro ms')
  simp only [hnot_gt, ↓reduceIte]
  refine pure_intro_sep ⟨ms_applyThreadSingle_of_lthreads hl,
    ghostMtStepRel_applyThreadSingle ms tid ts s' ts.exclMon false⟩ ?_
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra)
    (prog := prog) (stop := stop) (newMon := ts.exclMon) (invOthers := false)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' ts.exclMon false))
    (rem' := rem') hwf hge hts htrun hts_fw hrun'
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms' ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os
               (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem' ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗
             ownExclMonAuth ms') ∗
            (regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea dq v) ∗
            (erasedTrace ∗ codeWord pc word)) by ac_rfl)) ?_
  refine (BI.sep_mono_left hsi).trans ((BI.sep_mono_right BI.sep_elim_left).trans (BI.sep_mono_right ?_))
  refine (pure_intro_sep htn .rfl).trans (BI.sep_emp.mpr.trans (BI.sep_mono_right ?_))
  exact BI.sep_emp.mpr.trans (BI.sep_mono_left wokenRegsPoolU_applyThreadSingle)

private theorem wpOneStep_ldp64_gen {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64} {rt1 rt2 : Reg} {addr : AddrMode}
    {dq : DFrac} {rb rb1 : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 addr))
    (hsp : addr.baseReg = .sp → rb.sp.toNat % 16 = 0)
    (heval : ∀ s : Arm64.State, MachineRegs.ofState s = rb →
      (evalAddrMode s addr).1 = ea ∧
      MachineRegs.ofState (match (evalAddrMode s addr).2 with
        | some (b, nb) => s.writeReg64 b nb | none => s) = rb1) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb1.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
              ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2 ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _) fun hagree => ?_
  have hva := hagree.1; have hsig := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) = some (.ldp .W64 false rt1 rt2 addr) :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            codeWord pc word ∗ erasedTrace ∗ ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2 ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb_eq => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 ea dq v1) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 (ea + 8#64) dq v2 ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_ptsTo64_read hts) fun hread1 => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 (ea + 8#64) dq v2) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v1 ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_ptsTo64_read hts) fun hread2 => ?_
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  let s := ms.toThreadSingle ts
  have hsp_ok : checkRegSPAligned s addr.baseReg = true := checkRegSPAligned_of_cond hrb_eq hsp
  obtain ⟨hea_eq, hrb1_eq⟩ := heval s hrb_eq
  let s1 := match (evalAddrMode s addr).2 with | some (b, nb) => s.writeReg64 b nb | none => s
  let s' := Arm64.execInstPure (.ldp .W64 false rt1 rt2 addr) s
  have huntag1 : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hread1.1
  have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hread2.1
  have hs'_eq : s' = ((s1.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2).advancePC := by
    dsimp only [s', Arm64.execInstPure, execLdp]
    rw [show checkAddrSPAligned s addr = true from hsp_ok]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hpair : evalAddrMode s addr with
    | mk ea0 wb0 =>
      have hea0 : ea0 = ea := by rw [← hea_eq, hpair]
      have hwb0 : wb0 = (evalAddrMode s addr).2 := by rw [hpair]
      subst hea0
      simp only [huntag1, huntag2, MemWidth.bytes, show s.mem = ms.shared.mem from rfl, hread1.1, hread2.1,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, AsmCore.Mem.readSized,
        hread1.2, hread2.2, hwb0, s1]; rfl
  have hs1_meta : s1.pc = ts.pc ∧ s1.status = ts.status ∧ s1.mem = ms.shared.mem ∧
      s1.tpidrEl0 = ts.tpidrEl0 ∧ s1.dit = ts.dit ∧ s1.os = s.os ∧
      s1.exclFails.length = ts.exclFails.length := by
    dsimp only [s1]; cases (evalAddrMode s addr).2 with
    | none => simp [s, GhostMtState.shared, MtState.toThreadSingle]
    | some p => rcases p with ⟨b, nb⟩; simp [CpuState.writeReg64, s, GhostMtState.shared, MtState.toThreadSingle]
  have hpc' : s'.pc = pc + 4#64 := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hs1_meta.1, hts_pc]
  have hrun' : s'.status = .Running := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hs1_meta.2.1, htrun]
  have hrb' : MachineRegs.ofState s' = (rb1.writeReg64 rt1 v1).writeReg64 rt2 v2 := by
    rw [hs'_eq]
    calc MachineRegs.ofState (((s1.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2).advancePC)
      _ = MachineRegs.ofState ((s1.writeReg64 rt1 v1).writeReg64 rt2 v2) := by simp [CpuState.advancePC, CpuState.writeReg, MachineRegs.ofState]
      _ = ((MachineRegs.ofState s1).writeReg64 rt1 v1).writeReg64 rt2 v2 := by rw [MachineRegs.ofState_writeReg64, MachineRegs.ofState_writeReg64]
      _ = (rb1.writeReg64 rt1 v1).writeReg64 rt2 v2 := by rw [hrb1_eq]
  have hmem' : s'.mem = ms.shared.mem := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hs1_meta.2.2.1]
  have htpidr' : s'.tpidrEl0 = ts.tpidrEl0 := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hs1_meta.2.2.2.1]
  have hdit' : s'.dit = ts.dit := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hs1_meta.2.2.2.2.1]
  have hos' : s'.os = s.os := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hs1_meta.2.2.2.2.2.1]
  have hexcl' : s'.exclFails.length ≤ ts.exclFails.length := by rw [hs'_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hs1_meta.2.2.2.2.2.2]
  have hfpcr' : s'.fpcr = ts.fpcr := by
    rw [hs'_eq]; simp only [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s1]
    cases (evalAddrMode s addr).2 <;> simp [s, MtState.toThreadSingle]
  have hsve' : s'.sve = ts.sve := by
    rw [hs'_eq]; simp only [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s1]
    cases (evalAddrMode s addr).2 <;> simp [s, MtState.toThreadSingle]
  have hcpu' : s'.cpu = ms.shared.cpu := by
    rw [hs'_eq]; simp only [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s1]
    cases (evalAddrMode s addr).2 <;> simp [s, GhostMtState.shared, MtState.toThreadSingle]
  have hzva' : s'.zvaGranule = ms.shared.zvaGranule := congrArg (·.zvaGranule) hcpu'
  have hcache' : s'.cacheLine = ms.shared.cacheLine := congrArg (·.cacheLine) hcpu'
  have hexclMon' : s'.exclMon = ts.exclMon := by
    rw [hs'_eq]; simp only [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, s1]
    cases (evalAddrMode s addr).2 <;> simp [s, MtState.toThreadSingle]
  have hex_det : (Arm64.execInst (.ldp .W64 false rt1 rt2 addr) s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts (.ldp .W64 false rt1 rt2 addr),
    MtStep.exec hge hos_ms htrun hts_fw hfetch (by simp) hex_det⟩ ?_
  apply BI.forall_intro; intro ms'_raw; apply BI.wand_intro_left; refine pure_elim_sep_l fun hstep => ?_
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' ts.exclMon false := by
    simpa [execThreadPure, applyThreadExec, instrMayWriteMem, hexclMon', s, s', GhostMtState.toThreadSingle] using
      mtStep_exec_inv hos_ms hts_fw hfetch (by simp) hstep hmov rfl
        (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
        (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' ts.exclMon false
  have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hmon_pres : ExclMonPreservedOrCleared ms ms' :=
    exclMonPreserved_applyThreadSingle hts (Or.inr rfl)
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := by simp [ms', GhostMtState.applyThreadSingle]
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ownExclMonAuth ms ∗
             erasedTrace ∗ codeWord pc word ∗ ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2 ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step (mtStateAuth_update_regs_apply (newMon := ts.exclMon) (invOthers := false)
      hts hva hsig hrb' hmem' htpidr' hdit' hos' hexcl'
      (hicache := fun a => by
        rw [hs'_eq]; dsimp only [s1]; cases (evalAddrMode s addr).2 <;> exact Nat.le_refl _)
      (hfpcr := hfpcr')
      (hmov := fun h => by rw [hsve']; exact h)
      (hzva := hzva') (hcache := hcache') (hcpu := hcpu'))
    (entails_of_ac (show _ = iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
      (ownTraceChanAuth tr rem ∗ ownExclMonAuth ms ∗ erasedTrace ∗ codeWord pc word ∗
       ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2 ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step (exclMon_step_ro (ms' := ms') (by simp [ms', GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, hmem'])
      (by simp [ms', GhostMtState.applyThreadSingle]) hmon_pres)
    (entails_of_ac (show _ = iprop(ownExclMonAuth (Extra := Extra) ms ∗
      (ownMtStateAuth ms' ∗
       regsOwnAt tid ((rb1.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
       ownTraceChanAuth tr rem ∗ erasedTrace ∗ codeWord pc word ∗
       ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2 ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem)
    (entails_of_ac (show _ = iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
      (ownMtStateAuth ms' ∗
       regsOwnAt tid ((rb1.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
       ownExclMonAuth ms' ∗
       codeWord pc word ∗ ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2 ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem') ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid ((rb1.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
             ownExclMonAuth ms' ∗
             erasedTrace ∗ codeWord pc word ∗ ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2 ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (BI.exists_intro ms')
  simp only [hnot_gt, ↓reduceIte]
  refine pure_intro_sep ⟨ms_applyThreadSingle_of_lthreads hl,
    ghostMtStepRel_applyThreadSingle ms tid ts s' ts.exclMon false⟩ ?_
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra)
    (prog := prog) (stop := stop) (newMon := ts.exclMon) (invOthers := false)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' ts.exclMon false))
    (rem' := rem') hwf hge hts htrun hts_fw hrun'
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms' ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os
               (ms.ms.applyThreadSingle os ts s' ts.exclMon false)) rem' ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗
             ownExclMonAuth ms') ∗
            (regsOwnAt tid ((rb1.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
             ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) ∗
            (erasedTrace ∗ codeWord pc word)) by ac_rfl)) ?_
  refine (BI.sep_mono_left hsi).trans ((BI.sep_mono_right BI.sep_elim_left).trans (BI.sep_mono_right ?_))
  refine (pure_intro_sep htn .rfl).trans (BI.sep_emp.mpr.trans (BI.sep_mono_right ?_))
  exact BI.sep_emp.mpr.trans (BI.sep_mono_left wokenRegsPoolU_applyThreadSingle)

private theorem wpOneStep_stp64_gen {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64} {rt1 rt2 : Reg} {addr : AddrMode}
    {rb rb' : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 addr))
    (hsp : addr.baseReg = .sp → rb.sp.toNat % 16 = 0)
    (heval : ∀ s : Arm64.State, MachineRegs.ofState s = rb →
      (evalAddrMode s addr).1 = ea ∧
      MachineRegs.ofState (match (evalAddrMode s addr).2 with
        | some (b, nb) => s.writeReg64 b nb | none => s) = rb') :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗
              ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗
              ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2))) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2 ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _) fun hagree => ?_
  have hva := hagree.1; have hsig := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) = some (.stp .W64 rt1 rt2 addr) :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            codeWord pc word ∗ erasedTrace ∗ exclMonAt tid r ∗
            ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2 ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb_eq => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 ea (.own 1) old1) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsTo64 (ea + 8#64) (.own 1) old2 ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_ptsTo64_canWrite hts) fun hcw1 => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsTo64 ea (.own 1) old1 ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_ptsTo64_canWrite hts) fun hcw2 => ?_
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  let s := ms.toThreadSingle ts
  have hsp_ok : checkRegSPAligned s addr.baseReg = true := checkRegSPAligned_of_cond hrb_eq hsp
  have hrt1 : s.readReg64 rt1 = rb.readReg64 rt1 := by
    have := congrArg (fun x => x.readReg64 rt1) hrb_eq; simpa [MachineRegs.readReg64_ofState, s] using this
  have hrt2 : s.readReg64 rt2 = rb.readReg64 rt2 := by
    have := congrArg (fun x => x.readReg64 rt2) hrb_eq; simpa [MachineRegs.readReg64_ofState, s] using this
  let m2 := (ms.shared.mem.write64 ea (rb.readReg64 rt1)).write64 (ea + 8#64) (rb.readReg64 rt2)
  have hrb_storeMem : MachineRegs.ofState (s.storeMem m2) = rb := by simpa [CpuState.storeMem, MachineRegs.ofState] using hrb_eq
  obtain ⟨hea_eq, _⟩ := heval s hrb_eq
  obtain ⟨_, hrb'_eq⟩ := heval (s.storeMem m2) hrb_storeMem
  have hev_m2 : (evalAddrMode (s.storeMem m2) addr).2 = (evalAddrMode s addr).2 := by
    cases addr <;> simp [evalAddrMode, CpuState.storeMem, CpuState.readReg64]
  let s' := Arm64.execInstPure (.stp .W64 rt1 rt2 addr) s
  have huntag1 : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw1
  have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw2
  have hs'_eq : s' = (match (evalAddrMode (s.storeMem m2) addr).2 with
      | some (b, nb) => (s.storeMem m2).writeReg64 b nb | none => s.storeMem m2).advancePC := by
    dsimp only [s', Arm64.execInstPure, execStp]
    rw [show checkAddrSPAligned s addr = true from hsp_ok]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hpair : evalAddrMode s addr with
    | mk ea0 wb0 =>
      have hea0 : ea0 = ea := by rw [← hea_eq, hpair]
      have hwb0 : wb0 = (evalAddrMode (s.storeMem m2) addr).2 := by rw [hev_m2, hpair]
      subst hea0
      simp only [huntag1, huntag2, MemWidth.bytes, show s.mem = ms.shared.mem from rfl, hcw1, hcw2,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrt1, hrt2,
        AsmCore.Mem.writeSized, m2, hwb0]; rfl
  have hs'_meta : s'.pc = pc + 4#64 ∧ s'.status = .Running ∧ s'.mem = m2 ∧
      s'.tpidrEl0 = ts.tpidrEl0 ∧ s'.dit = ts.dit ∧ s'.os = s.os ∧
      s'.exclFails.length ≤ ts.exclFails.length := by
    rw [hs'_eq]; cases (evalAddrMode (s.storeMem m2) addr).2 with
    | none => simp [CpuState.advancePC, CpuState.storeMem, s, MtState.toThreadSingle, hts_pc, htrun]
    | some p => rcases p with ⟨b, nb⟩; simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem, s, MtState.toThreadSingle, hts_pc, htrun]
  have hrb' : MachineRegs.ofState s' = rb' := by
    rw [hs'_eq]; simpa [CpuState.advancePC, MachineRegs.ofState] using hrb'_eq
  have hfpcr' : s'.fpcr = ts.fpcr := by
    rw [hs'_eq]; cases (evalAddrMode (s.storeMem m2) addr).2 <;>
      simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem, s, MtState.toThreadSingle]
  have hsve' : s'.sve = ts.sve := by
    rw [hs'_eq]; cases (evalAddrMode (s.storeMem m2) addr).2 <;>
      simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem, s, MtState.toThreadSingle]
  have hcpu' : s'.cpu = ms.shared.cpu := by
    rw [hs'_eq]; cases (evalAddrMode (s.storeMem m2) addr).2 <;>
      simp [CpuState.advancePC, CpuState.writeReg64, CpuState.storeMem, s, GhostMtState.shared, MtState.toThreadSingle]
  have hzva' : s'.zvaGranule = ms.shared.zvaGranule := congrArg (·.zvaGranule) hcpu'
  have hcache' : s'.cacheLine = ms.shared.cacheLine := congrArg (·.cacheLine) hcpu'
  have hex_det : (Arm64.execInst (.stp .W64 rt1 rt2 addr) s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts (.stp .W64 rt1 rt2 addr),
    MtStep.exec hge hos_ms htrun hts_fw hfetch (by simp) hex_det⟩ ?_
  apply BI.forall_intro; intro ms'_raw; apply BI.wand_intro_left; refine pure_elim_sep_l fun hstep => ?_
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' s'.exclMon true := by
    simpa [execThreadPure, applyThreadExec, instrMayWriteMem, s, s', GhostMtState.toThreadSingle] using
      mtStep_exec_inv hos_ms hts_fw hfetch (by simp) hstep hmov rfl
        (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
        (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' s'.exclMon true
  have htn : threadNextU ms' tid = .runnable (pc + 4#64) := by
    rw [threadNextU_applyThreadSingle_running hge hs'_meta.2.1, hs'_meta.1]
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := by simp [ms', GhostMtState.applyThreadSingle]
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) old1 ∗
             ptsTo64 (ea + 8#64) (.own 1) old2 ∗ ownExclMonAuth ms ∗ exclMonAt tid r ∗
             erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step (mtStateAuth_update_regs_write64x2_apply (newMon := s'.exclMon) (invOthers := true)
      hts hva hsig hrb' hs'_meta.2.2.1 hs'_meta.2.2.2.1 hs'_meta.2.2.2.2.1 hs'_meta.2.2.2.2.2.1 hs'_meta.2.2.2.2.2.2
      (hicache := fun a => by
        rw [hs'_eq]; cases (evalAddrMode (s.storeMem m2) addr).2 <;> exact Nat.le_refl _)
      (hfpcr := hfpcr')
      (hmov := fun h => by rw [hsve']; exact h)
      (hzva := hzva') (hcache := hcache') (hcpu := hcpu'))
    (entails_of_ac (show _ = iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗
      ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ∗
      (ownExclMonAuth ms ∗ exclMonAt tid r ∗ ownTraceChanAuth tr rem ∗ erasedTrace ∗
       codeWord pc word ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step (exclMon_step_write (ms := ms) (tid := tid) (ts := ts) (s' := s') (newMon := s'.exclMon) (r := r))
    (entails_of_ac (show _ = iprop((ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid r) ∗
      (ownMtStateAuth ms' ∗ regsOwnAt tid rb' ∗
       ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2) ∗
       ownTraceChanAuth tr rem ∗ erasedTrace ∗ codeWord pc word ∗
       ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem)
    (entails_of_ac (show _ = iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
      (ownMtStateAuth ms' ∗ regsOwnAt tid rb' ∗
       exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗
       ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2) ∗
       ownExclMonAuth ms' ∗
       codeWord pc word ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem') ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ exclMonAt tid none ∗
             ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2) ∗
             ownExclMonAuth ms' ∗
             erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (BI.exists_intro ms')
  simp only [hnot_gt, ↓reduceIte]
  refine pure_intro_sep ⟨ms_applyThreadSingle_of_lthreads hl,
    ghostMtStepRel_applyThreadSingle ms tid ts s' s'.exclMon true⟩ ?_
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra)
    (prog := prog) (stop := stop) (newMon := s'.exclMon) (invOthers := true)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon true))
    (rem' := rem') hwf hge hts htrun hts_fw hs'_meta.2.1
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms' ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os
               (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem' ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗
             ownExclMonAuth ms') ∗
            (regsOwnAt tid rb' ∗ exclMonAt tid none ∗
             ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗
             ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2)) ∗
            (erasedTrace ∗ codeWord pc word)) by ac_rfl)) ?_
  refine (BI.sep_mono_left hsi).trans ((BI.sep_mono_right BI.sep_elim_left).trans (BI.sep_mono_right ?_))
  refine (pure_intro_sep htn .rfl).trans (BI.sep_emp.mpr.trans (BI.sep_mono_right ?_))
  exact BI.sep_emp.mpr.trans (BI.sep_mono_left wokenRegsPoolU_applyThreadSingle)

/-! ## 4. Ready-to-Use CPS `wpStop` Stepping Rules -/

private theorem wpModeStop_div_at {Extra : Nat → Iris.GFunctor} (prog : Arm64.Program)
    (stop : MtState → List Arm64.Effect → Prop) (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    wpModeStop (Extra := Extra) .div prog stop tid E pc ⊢ wpStop prog stop tid E pc :=
  entails_of_ac (congrFun (congrFun (congrFun (wpModeStop_div prog stop) tid) E) pc)

public theorem wpStop_pure_step {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0) (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc := by
  refine Entails.trans ?_ (wpModeStop_div_at prog stop tid E pc)
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt (Extra := Extra) tid rb' -∗ wpStop prog stop tid E pc'))
    (wpOneStep_evalPureWord halign heval)
    (entails_of_ac (by ac_rfl)) ?_
  rw [wpModeStop_div]; mt_start as ⟨hr, hk⟩; mt_apply hk; mt_exact hr

public theorem wpStop_pure_step_lc {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0) (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc
    (R := iprop((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E pc'))
    (wpOneStep_evalPureWord halign heval)
    (entails_of_ac (by ac_rfl)) ?_
  mt_start as ⟨hlc, ⟨hr, hk⟩⟩
  mt_specialize hk with hlc hr; mt_exact hk

public theorem wpStop_ldr32_off {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word v : BitVec 32} {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W32 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗
          (regsOwnAt tid (rb.writeReg32 rt v) -∗ ptsTo32 ea dq v -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine Entails.trans ?_ (wpModeStop_div_at prog stop tid E pc)
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt (Extra := Extra) tid (rb.writeReg32 rt v) -∗ ptsTo32 ea dq v -∗
      wpStop prog stop tid E (pc + 4#64)))
    (wpOneStep_ldr32 (v := v) (dq := dq) halign hdec hrn hea) (entails_of_ac (by ac_rfl)) ?_
  rw [wpModeStop_div]
  have hw : rb.writeReg .W32 rt (v.zeroExtend 64) = rb.writeReg32 rt v := by
    simp only [MachineRegs.writeReg]; congr 1; bv_omega
  mt_start as ⟨⟨hr, hp⟩, hk⟩; rw [hw] at *; mt_specialize hk with hr hp; mt_exact hk

public theorem wpStop_str32_off {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word old : BitVec 32} {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W32 rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo32 ea (.own 1) old ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo32 ea (.own 1) (rb.readReg32 rt) -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine Entails.trans ?_ (wpModeStop_div_at prog stop tid E pc)
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt (Extra := Extra) tid rb -∗ exclMonAt tid none -∗
      ptsTo32 ea (.own 1) (rb.readReg32 rt) -∗ wpStop prog stop tid E (pc + 4#64)))
    (wpOneStep_str32 (old := old) (r := r) halign hdec hrn hea) (entails_of_ac (by ac_rfl)) ?_
  rw [wpModeStop_div]
  have hr32 : (rb.readReg64 rt).truncate 32 = rb.readReg32 rt := by
    cases rt <;> simp [MachineRegs.readReg64, MachineRegs.readReg32]
  mt_start as ⟨h1, hk⟩; mt_cases h1 as ⟨hr, h2⟩; mt_cases h2 as ⟨hp, hm⟩
  rw [hr32] at *; mt_specialize hk with hr hm hp; mt_exact hk

public theorem wpStop_ldr64_any {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64} {rn rt : Reg} {dq : DFrac}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗
          (regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine Entails.trans ?_ (wpModeStop_div_at prog stop tid E pc)
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt (Extra := Extra) tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
      wpStop prog stop tid E (pc + 4#64)))
    (wpOneStep_ldr64_any (v := v) (dq := dq) halign hdec hsp hea) (entails_of_ac (by ac_rfl)) ?_
  rw [wpModeStop_div]; mt_start as ⟨⟨hr, hp⟩, hk⟩; mt_specialize hk with hr hp; mt_exact hk

public theorem wpStop_str64_off {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old : BitVec 64} {rn rt : Reg} {rb : MachineRegs}
    {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo64 ea (.own 1) old ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine Entails.trans ?_ (wpModeStop_div_at prog stop tid E pc)
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt (Extra := Extra) tid rb -∗ exclMonAt tid none -∗
      ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗ wpStop prog stop tid E (pc + 4#64)))
    (wpOneStep_str64 (old := old) (r := r) halign hdec hrn hea) (entails_of_ac (by ac_rfl)) ?_
  rw [wpModeStop_div]; mt_start as ⟨h1, hk⟩; mt_cases h1 as ⟨hr, h2⟩; mt_cases h2 as ⟨hm, hp⟩; mt_specialize hk with hr hm hp; mt_exact hk

public theorem wpStop_ldrb_postIdx {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {b : BitVec 8} {rn rt : Reg} {dq : DFrac}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W8 false rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo8 ea dq b ∗
          (regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg32 rt (b.zeroExtend 32)) -∗
            ptsTo8 ea dq b -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine Entails.trans ?_ (wpModeStop_div_at prog stop tid E pc)
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt (Extra := Extra) tid ((rb.writeReg64 rn (ea + off)).writeReg32 rt (b.zeroExtend 32)) -∗
      ptsTo8 ea dq b -∗ wpStop prog stop tid E (pc + 4#64)))
    (wpOneStep_ldrb_postIdx (b := b) (dq := dq) halign hdec hrn hea) (entails_of_ac (by ac_rfl)) ?_
  rw [wpModeStop_div]; mt_start as ⟨⟨hr, hp⟩, hk⟩; mt_specialize hk with hr hp; mt_exact hk

public theorem wpStop_ldp64_off {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64} {rn rt1 rt2 : Reg} {dq : DFrac}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2 ∗
          (regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) -∗
            ptsTo64 ea dq v1 -∗ ptsTo64 (ea + 8#64) dq v2 -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have heval : ∀ s : Arm64.State, MachineRegs.ofState s = rb →
      (evalAddrMode s (.Offset rn off)).1 = ea ∧
      MachineRegs.ofState (match (evalAddrMode s (.Offset rn off)).2 with
        | some (b, nb) => s.writeReg64 b nb | none => s) = rb := fun s hrb => by
    have hsrn : s.readReg64 rn = rb.readReg64 rn := by
      have := congrArg (fun x => x.readReg64 rn) hrb; simpa [MachineRegs.readReg64_ofState] using this
    simp [evalAddrMode, hsrn, hea, hrb]
  refine Entails.trans ?_ (wpModeStop_div_at prog stop tid E pc)
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt (Extra := Extra) tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) -∗
      ptsTo64 ea dq v1 -∗ ptsTo64 (ea + 8#64) dq v2 -∗ wpStop prog stop tid E (pc + 4#64)))
    (wpOneStep_ldp64_gen (v1 := v1) (v2 := v2) (dq := dq) halign hdec hsp heval) (entails_of_ac (by ac_rfl)) ?_
  rw [wpModeStop_div]; mt_start as ⟨h1, hk⟩; mt_cases h1 as ⟨hr, h2⟩; mt_cases h2 as ⟨hp1, hp2⟩; mt_specialize hk with hr hp1 hp2; mt_exact hk

public theorem wpStop_ldp64_postIdx {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64} {rn rt1 rt2 : Reg} {dq : DFrac}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.PostIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2 ∗
          (regsOwnAt tid (((rb.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2) -∗
            ptsTo64 ea dq v1 -∗ ptsTo64 (ea + 8#64) dq v2 -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have heval : ∀ s : Arm64.State, MachineRegs.ofState s = rb →
      (evalAddrMode s (.PostIndex rn off)).1 = ea ∧
      MachineRegs.ofState (match (evalAddrMode s (.PostIndex rn off)).2 with
        | some (b, nb) => s.writeReg64 b nb | none => s) = rb.writeReg64 rn (ea + off) := fun s hrb => by
    have hsrn : s.readReg64 rn = ea := by
      have := congrArg (fun x => x.readReg64 rn) hrb; simpa [MachineRegs.readReg64_ofState, hea] using this
    simp [evalAddrMode, hsrn, MachineRegs.ofState_writeReg64, hrb]
  refine Entails.trans ?_ (wpModeStop_div_at prog stop tid E pc)
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt (Extra := Extra) tid (((rb.writeReg64 rn (ea + off)).writeReg64 rt1 v1).writeReg64 rt2 v2) -∗
      ptsTo64 ea dq v1 -∗ ptsTo64 (ea + 8#64) dq v2 -∗ wpStop prog stop tid E (pc + 4#64)))
    (wpOneStep_ldp64_gen (v1 := v1) (v2 := v2) (dq := dq) halign hdec hsp heval) (entails_of_ac (by ac_rfl)) ?_
  rw [wpModeStop_div]; mt_start as ⟨h1, hk⟩; mt_cases h1 as ⟨hr, h2⟩; mt_cases h2 as ⟨hp1, hp2⟩; mt_specialize hk with hr hp1 hp2; mt_exact hk

public theorem wpStop_stp64_off {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64} {rn rt1 rt2 : Reg}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2 ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗
            ptsTo64 ea (.own 1) (rb.readReg64 rt1) -∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2) -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have heval : ∀ s : Arm64.State, MachineRegs.ofState s = rb →
      (evalAddrMode s (.Offset rn off)).1 = ea ∧
      MachineRegs.ofState (match (evalAddrMode s (.Offset rn off)).2 with
        | some (b, nb) => s.writeReg64 b nb | none => s) = rb := fun s hrb => by
    have hsrn : s.readReg64 rn = rb.readReg64 rn := by
      have := congrArg (fun x => x.readReg64 rn) hrb; simpa [MachineRegs.readReg64_ofState] using this
    simp [evalAddrMode, hsrn, hea, hrb]
  refine Entails.trans ?_ (wpModeStop_div_at prog stop tid E pc)
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt (Extra := Extra) tid rb -∗ exclMonAt tid none -∗
      ptsTo64 ea (.own 1) (rb.readReg64 rt1) -∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2) -∗
      wpStop prog stop tid E (pc + 4#64)))
    (wpOneStep_stp64_gen (old1 := old1) (old2 := old2) (r := r) halign hdec hsp heval) (entails_of_ac (by ac_rfl)) ?_
  rw [wpModeStop_div]; mt_start as ⟨h1, hk⟩; mt_cases h1 as ⟨hr, h2⟩; mt_cases h2 as ⟨hm, h3⟩; mt_cases h3 as ⟨hp1, hp2⟩; mt_specialize hk with hr hm hp1 hp2; mt_exact hk

public theorem wpStop_stp64_preIdx {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64} {rn rt1 rt2 : Reg}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.PreIndex rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0) (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2 ∗
          (regsOwnAt tid (rb.writeReg64 rn ea) -∗ exclMonAt tid none -∗
            ptsTo64 ea (.own 1) (rb.readReg64 rt1) -∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2) -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have heval : ∀ s : Arm64.State, MachineRegs.ofState s = rb →
      (evalAddrMode s (.PreIndex rn off)).1 = ea ∧
      MachineRegs.ofState (match (evalAddrMode s (.PreIndex rn off)).2 with
        | some (b, nb) => s.writeReg64 b nb | none => s) = rb.writeReg64 rn ea := fun s hrb => by
    have hsrn : s.readReg64 rn = rb.readReg64 rn := by
      have := congrArg (fun x => x.readReg64 rn) hrb; simpa [MachineRegs.readReg64_ofState] using this
    simp [evalAddrMode, hsrn, hea, MachineRegs.ofState_writeReg64, hrb]
  refine Entails.trans ?_ (wpModeStop_div_at prog stop tid E pc)
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt (Extra := Extra) tid (rb.writeReg64 rn ea) -∗ exclMonAt tid none -∗
      ptsTo64 ea (.own 1) (rb.readReg64 rt1) -∗ ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2) -∗
      wpStop prog stop tid E (pc + 4#64)))
    (wpOneStep_stp64_gen (old1 := old1) (old2 := old2) (r := r) halign hdec hsp heval) (entails_of_ac (by ac_rfl)) ?_
  rw [wpModeStop_div]; mt_start as ⟨h1, hk⟩; mt_cases h1 as ⟨hr, h2⟩; mt_cases h2 as ⟨hm, h3⟩; mt_cases h3 as ⟨hp1, hp2⟩; mt_specialize hk with hr hm hp1 hp2; mt_exact hk

end CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueue
