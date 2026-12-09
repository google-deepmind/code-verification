/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.VDec.V2
public import LibsignalBinary.Proofs.V2Bridge -- proof-setup: allow-public-import

/-!
# ProofLib V2 Interop & Spatial Helpers for `Wire` (`Wire.WireV2Defs`)

Re-exports the shared V2 live-veneer soundness wrapper and `AbiSpec` ↔ `CallSpec`
adapters from `LibsignalBinary.Proofs.V2Bridge`, and provides:
- Fast `ArgsMatchSig` unpackers (`argsMatch_c1`..`argsMatch_sret3`).
- Shared alignment, `ptsToU64`, `ptsToUninit`, BitVec, and atomic `CallSpec` helpers for `Wire`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.WireV2Defs

open Arm64 (leBytes64)
open AtomSep (
  SepProp Dfrac Entails
  ptsTo ptsToU8 ptsToU64 ptsToUninit
  sepConj_mono pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_mono bupd_sepConj ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ABI.V2 (RegLoc CallSpec)
open VDec.IR (Val)
open VDec.V2 (ArgsMatchSig ArgsMatchLocs)

export LibsignalBinary.Proofs.V2Bridge (
  abiC abiSret fnSpecAt_of_abi liftFn_sound_liveVen liftFn_abi_liveVen
)

/-! ## 1. Fast `ArgsMatchSig` Unpackers (Zero `List.finRange` Boilerplate) -/

private theorem argsMatchLocs_cons_gpr {l : RegLoc} {ls : List RegLoc} {v : Val} {vs : List Val}
    (hl : (∃ i, l = .x i) ∨ l = .sret) (h : ArgsMatchLocs (l :: ls) (v :: vs)) :
    (∃ x : BitVec 64, v = .i64 x) ∧ ArgsMatchLocs ls vs := by
  rcases hl with ⟨_, rfl⟩ | rfl <;> cases v <;> first | exact ⟨⟨_, rfl⟩, h.2⟩ | exact False.elim h.1

private theorem argsMatchLocs_nil_iff {args : List Val} (h : ArgsMatchLocs [] args) : args = [] := by
  cases args with | nil => rfl | cons _ _ => exact False.elim h

theorem argsMatch_c1 {nRets stk : Nat} {args : List Val}
    (h : ArgsMatchSig (.c 1 nRets stk) args) : ∃ a0 : BitVec 64, args = [.i64 a0] := by
  have h1 : ArgsMatchLocs [.x 0] args := h
  rcases args with _ | ⟨v0, rest⟩; · cases h1
  obtain ⟨⟨a0, rfl⟩, h2⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h1
  rw [argsMatchLocs_nil_iff h2]; exact ⟨a0, rfl⟩

theorem argsMatch_c2 {nRets stk : Nat} {args : List Val}
    (h : ArgsMatchSig (.c 2 nRets stk) args) : ∃ a0 a1 : BitVec 64, args = [.i64 a0, .i64 a1] := by
  have h1 : ArgsMatchLocs [.x 0, .x 1] args := h
  rcases args with _ | ⟨v0, _ | ⟨v1, rest⟩⟩
  · cases h1
  · cases h1.2
  obtain ⟨⟨a0, rfl⟩, h2⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h1
  obtain ⟨⟨a1, rfl⟩, h3⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h2
  rw [argsMatchLocs_nil_iff h3]; exact ⟨a0, a1, rfl⟩

theorem argsMatch_c3 {nRets stk : Nat} {args : List Val}
    (h : ArgsMatchSig (.c 3 nRets stk) args) :
    ∃ a0 a1 a2 : BitVec 64, args = [.i64 a0, .i64 a1, .i64 a2] := by
  have h1 : ArgsMatchLocs [.x 0, .x 1, .x 2] args := h
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, rest⟩⟩⟩
  · cases h1
  · cases h1.2
  · cases h1.2.2
  obtain ⟨⟨a0, rfl⟩, h2⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h1
  obtain ⟨⟨a1, rfl⟩, h3⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h2
  obtain ⟨⟨a2, rfl⟩, h4⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h3
  rw [argsMatchLocs_nil_iff h4]; exact ⟨a0, a1, a2, rfl⟩

theorem argsMatch_c4 {nRets stk : Nat} {args : List Val}
    (h : ArgsMatchSig (.c 4 nRets stk) args) :
    ∃ a0 a1 a2 a3 : BitVec 64, args = [.i64 a0, .i64 a1, .i64 a2, .i64 a3] := by
  have h1 : ArgsMatchLocs [.x 0, .x 1, .x 2, .x 3] args := h
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩⟩
  · cases h1
  · cases h1.2
  · cases h1.2.2
  · cases h1.2.2.2
  obtain ⟨⟨a0, rfl⟩, h2⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h1
  obtain ⟨⟨a1, rfl⟩, h3⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h2
  obtain ⟨⟨a2, rfl⟩, h4⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h3
  obtain ⟨⟨a3, rfl⟩, h5⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h4
  rw [argsMatchLocs_nil_iff h5]; exact ⟨a0, a1, a2, a3, rfl⟩

theorem argsMatch_c5 {nRets stk : Nat} {args : List Val}
    (h : ArgsMatchSig (.c 5 nRets stk) args) :
    ∃ a0 a1 a2 a3 a4 : BitVec 64, args = [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] := by
  have h1 : ArgsMatchLocs [.x 0, .x 1, .x 2, .x 3, .x 4] args := h
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, rest⟩⟩⟩⟩⟩
  · cases h1
  · cases h1.2
  · cases h1.2.2
  · cases h1.2.2.2
  · cases h1.2.2.2.2
  obtain ⟨⟨a0, rfl⟩, h2⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h1
  obtain ⟨⟨a1, rfl⟩, h3⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h2
  obtain ⟨⟨a2, rfl⟩, h4⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h3
  obtain ⟨⟨a3, rfl⟩, h5⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h4
  obtain ⟨⟨a4, rfl⟩, h6⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h5
  rw [argsMatchLocs_nil_iff h6]; exact ⟨a0, a1, a2, a3, a4, rfl⟩

theorem argsMatch_c6 {nRets stk : Nat} {args : List Val}
    (h : ArgsMatchSig (.c 6 nRets stk) args) :
    ∃ a0 a1 a2 a3 a4 a5 : BitVec 64, args = [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] := by
  have h1 : ArgsMatchLocs [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5] args := h
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, rest⟩⟩⟩⟩⟩⟩
  · cases h1
  · cases h1.2
  · cases h1.2.2
  · cases h1.2.2.2
  · cases h1.2.2.2.2
  · cases h1.2.2.2.2.2
  obtain ⟨⟨a0, rfl⟩, h2⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h1
  obtain ⟨⟨a1, rfl⟩, h3⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h2
  obtain ⟨⟨a2, rfl⟩, h4⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h3
  obtain ⟨⟨a3, rfl⟩, h5⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h4
  obtain ⟨⟨a4, rfl⟩, h6⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h5
  obtain ⟨⟨a5, rfl⟩, h7⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h6
  rw [argsMatchLocs_nil_iff h7]; exact ⟨a0, a1, a2, a3, a4, a5, rfl⟩

theorem argsMatch_sret1 {stk : Nat} {args : List Val}
    (h : ArgsMatchSig (.sret 1 stk) args) : ∃ s0 a0 : BitVec 64, args = [.i64 s0, .i64 a0] := by
  have h1 : ArgsMatchLocs [.sret, .x 0] args := h
  rcases args with _ | ⟨v0, _ | ⟨v1, rest⟩⟩
  · cases h1
  · cases h1.2
  obtain ⟨⟨s0, rfl⟩, h2⟩ := argsMatchLocs_cons_gpr (.inr rfl) h1
  obtain ⟨⟨a0, rfl⟩, h3⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h2
  rw [argsMatchLocs_nil_iff h3]; exact ⟨s0, a0, rfl⟩

theorem argsMatch_sret2 {stk : Nat} {args : List Val}
    (h : ArgsMatchSig (.sret 2 stk) args) : ∃ s0 a0 a1 : BitVec 64, args = [.i64 s0, .i64 a0, .i64 a1] := by
  have h1 : ArgsMatchLocs [.sret, .x 0, .x 1] args := h
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, rest⟩⟩⟩
  · cases h1
  · cases h1.2
  · cases h1.2.2
  obtain ⟨⟨s0, rfl⟩, h2⟩ := argsMatchLocs_cons_gpr (.inr rfl) h1
  obtain ⟨⟨a0, rfl⟩, h3⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h2
  obtain ⟨⟨a1, rfl⟩, h4⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h3
  rw [argsMatchLocs_nil_iff h4]; exact ⟨s0, a0, a1, rfl⟩

theorem argsMatch_sret3 {stk : Nat} {args : List Val}
    (h : ArgsMatchSig (.sret 3 stk) args) :
    ∃ s0 a0 a1 a2 : BitVec 64, args = [.i64 s0, .i64 a0, .i64 a1, .i64 a2] := by
  have h1 : ArgsMatchLocs [.sret, .x 0, .x 1, .x 2] args := h
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩⟩
  · cases h1
  · cases h1.2
  · cases h1.2.2
  · cases h1.2.2.2
  obtain ⟨⟨s0, rfl⟩, h2⟩ := argsMatchLocs_cons_gpr (.inr rfl) h1
  obtain ⟨⟨a0, rfl⟩, h3⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h2
  obtain ⟨⟨a1, rfl⟩, h4⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h3
  obtain ⟨⟨a2, rfl⟩, h5⟩ := argsMatchLocs_cons_gpr (.inl ⟨_, rfl⟩) h4
  rw [argsMatchLocs_nil_iff h5]; exact ⟨s0, a0, a1, a2, rfl⟩

/-! ## 2. Shared Alignment, Spatial, & BitVec Helpers -/

theorem isAligned_X64_of_mod8 {p : BitVec 64} (h : p.toNat % 8 = 0) :
    Arm64.MemWidth.X64.isAligned p = true := by
  dsimp [Arm64.MemWidth.isAligned]; rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0#64 : BitVec 64).toNat = 0 from rfl]; exact h

theorem ptsToU64_to_uninit8 (addr v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 := by
  have hlen : (leBytes64 v).length = 8 := by simp
  unfold ptsToU64; rw [← hlen]; exact ptsTo_uninit_of_full addr (leBytes64 v)

theorem ptsToU64_triple_to_uninit24 (addr w0 w1 w2 : BitVec 64) :
    (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1 ∗ ptsToU64 (addr + 16#64) .full w2) ⊢
      |==> ptsToUninit addr 24 := by
  refine Entails.trans
    (sepConj_mono (ptsToU64_to_uninit8 addr w0)
      (sepConj_mono (ptsToU64_to_uninit8 _ w1) (ptsToU64_to_uninit8 _ w2))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _))
    (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by omega), ptsToUninit_add (by omega),
      BitVec.add_assoc]; exact Entails.rfl

theorem ptsToU64_five_to_uninit40 (addr w0 w1 w2 w3 w4 : BitVec 64) :
    (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1 ∗ ptsToU64 (addr + 16#64) .full w2 ∗
     ptsToU64 (addr + 24#64) .full w3 ∗ ptsToU64 (addr + 32#64) .full w4) ⊢
      |==> ptsToUninit addr 40 := by
  refine Entails.trans
    (sepConj_mono (ptsToU64_to_uninit8 addr w0)
      (sepConj_mono (ptsToU64_to_uninit8 _ w1)
        (sepConj_mono (ptsToU64_to_uninit8 _ w2)
          (sepConj_mono (ptsToU64_to_uninit8 _ w3) (ptsToU64_to_uninit8 _ w4))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _)))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _))
    (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  rw [show (40 : Nat) = 8 + (8 + (8 + (8 + 8))) from rfl]
  iterate 4 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl

theorem ptsToUninit_split24 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by omega), ptsToUninit_add (by omega), BitVec.add_assoc]; rfl

theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) = (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) := by
  simpa [ptsToU64] using AtomSep.ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)

theorem ptsToU64_pair_at16_eq (addr a b : BitVec 64) :
    ptsTo (addr + 16#64) .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 (addr + 16#64) .full a ∗ ptsToU64 (addr + 24#64) .full b) := by
  rw [ptsToU64_pair_eq, BitVec.add_assoc]; rfl

theorem add_neg_one_eq_sub_one (x : BitVec 64) : x + 0xffffffffffffffff#64 = x - 1#64 := by bv_omega

theorem shared_plus_mod8 {p : BitVec 64} {k : Nat} (hk : k % 8 = 0)
    (hal : p.toNat % 8 = 0) (hbnd : p.toNat + k < 2 ^ 64) :
    (p + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  have hklt : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt hbnd]; omega

theorem entails_pure_and_left {P Q : Prop} {R : SepProp} :
    (⌜P ∧ Q⌝ ∗ R) ⊢ (⌜P⌝ ∗ R) :=
  pure_sepConj_elim_left fun h => pure_sepConj_intro_left h.1 Entails.rfl

/-- V2 `CallSpec` for `__aarch64_ldadd8_{rel,relax}(val : x0, ptr : x1)`. -/
@[expose] def ldadd8CallSpec (lseAddr : BitVec 64) (dqLse : Dfrac)
    (lseFlag : BitVec 8) (old0 : BitVec 64) : CallSpec where
  sig  := .c 2 1 0
  pre  := fun args =>
    ⌜(CallSpec.a64 args 1).toNat % 8 = 0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (CallSpec.a64 args 1) .full old0
  post := fun args rets =>
    ⌜CallSpec.a64 rets 0 = old0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (CallSpec.a64 args 1) .full (old0 + CallSpec.a64 args 0)

/-- V2 `CallSpec` for `__aarch64_cas8_acq_rel(expected : x0, desired : x1, ptr : x2)`. -/
@[expose] def cas8CallSpec (lseAddr : BitVec 64) (dqLse : Dfrac)
    (lseFlag : BitVec 8) (old0 : BitVec 64) : CallSpec where
  sig  := .c 3 1 0
  pre  := fun args =>
    ⌜(CallSpec.a64 args 2).toNat % 8 = 0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (CallSpec.a64 args 2) .full old0
  post := fun args rets =>
    ⌜CallSpec.a64 rets 0 = old0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (CallSpec.a64 args 2) .full
      (if old0 == CallSpec.a64 args 0 then CallSpec.a64 args 1 else old0)

end LibsignalBinary.Proofs.Wire.WireV2Defs
