/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR1Base
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

/-!
# `encapsulate1_serialized` Phase 2 Binomial NEON `NTT` Layers `128..8` (`Encaps1NoiseR18h`)

Steps the `795`-instruction unrolled Layer 7 + Stages `8h` (`vCnt ∈ {8, 4, 2, 1}`) block
(`+0x3c2c .. +0x4898`) across 4 relocation-free sub-atoms via `AutoFastNttStepper` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18h

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (MachineRegs SepProp Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (libcrux_ml_kem_cst16_off190Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (
  vecBinomLayer7 vecStage8h vecBinomAfter8
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1LoadedCtx ctx_ser polySlots128 vecSlotsFrom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base (p2OuterRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR1Base (cst190_bytes_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front bind_regs2
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep (bnAt)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (
  sub_pc_adv_gen sub_pc_enter_gen
)

private def bnSlotsFrom (base : BitVec 64) (u : Fin 32 → BitVec 128) (startOff k : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 (bnAt u k)) ∗
    bnSlotsFrom base u (startOff + 16) (k + 1) n

private theorem polySlots128_in_eq_bnSlots (sp : BitVec 64) (v : Fin 32 → BitVec 128) :
    polySlots128 (sp + 0x10d0#64) .full v = bnSlotsFrom sp v 0x10d0 0 32 := by
  have haux : ∀ off k n, vecSlotsFrom (sp + 0x10d0#64) .full v off k n =
      bnSlotsFrom sp v (0x10d0 + off) k n := by
    intro off k n; induction n generalizing off k with
    | zero => rfl
    | succ m ih =>
      dsimp only [vecSlotsFrom, bnSlotsFrom]
      rw [ih (off + 16) (k + 1), BitVec.add_assoc, ← BitVec.ofNat_add,
          show 0x10d0 + off + 16 = 0x10d0 + (off + 16) by omega]
      rfl
  exact haux 0 0 32

private theorem bnSlots_out_eq_polySlots128 (outBase : BitVec 64) (u : Fin 32 → BitVec 128) :
    bnSlotsFrom outBase u 0 0 32 = polySlots128 outBase .full u := by
  have haux : ∀ off k n, bnSlotsFrom outBase u off k n = vecSlotsFrom outBase .full u off k n := by
    intro off k n; induction n generalizing off k with
    | zero => rfl
    | succ m ih => dsimp only [bnSlotsFrom, vecSlotsFrom]; rw [ih (off + 16) (k + 1)]; rfl
  exact haux 0 0 32

attribute [local irreducible] bnAt vecBinomLayer7 vecStage8h

private theorem parent_len_ser : encapsulate1SerializedAtom.bytes.length = 31732 := by decide +kernel

set_option maxRecDepth 8192 in
private def r18hs0 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x3c2c 0x2ac
set_option maxRecDepth 8192 in
private def r18hs1 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x3ed8 0x2b4
set_option maxRecDepth 8192 in
private def r18hs2 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x418c 0x388
set_option maxRecDepth 8192 in
private def r18hs3 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4514 0x384

private theorem cal_r18hs0 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 280 r18hs0) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x3c2c#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 280) (start := 0x3c2c) (len := 0x2ac) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide +kernel))
private theorem cal_r18hs1 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 281 r18hs1) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x3ed8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 281) (start := 0x3ed8) (len := 0x2b4) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide +kernel))
private theorem cal_r18hs2 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 282 r18hs2) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x418c#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 282) (start := 0x418c) (len := 0x388) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide +kernel))
private theorem cal_r18hs3 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 283 r18hs3) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x4514#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 283) (start := 0x4514) (len := 0x384) (by decide +kernel) (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide +kernel))

/-- Preserved GPRs across `+0x3c2c .. +0x4898`. -/
@[expose] def R18hPreserved (rb rb' : MachineRegs) : Prop :=
  rb'.sp = rb.sp ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x8 = rb.x8 ∧ rb'.x10 = rb.x10 ∧
  rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧
  rb'.x16 = rb.x16 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧
  rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
  rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
/-- Steps the unrolled Layer 7 + Stages `8h` block (`+0x3c2c .. +0x4898`, `795` insns), computing
`polySlots128 outBase .full (vecBinomAfter8 v)` and freeing `sp + 0x5c0..0x750` and
`sp + 0x10d0..0x12d0` back to `ptsToUninit`. -/
theorem step_p2_ntt8h {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp outBase : BitVec 64} {i : Nat} {rb : MachineRegs}
    {v : Fin 32 → BitVec 128} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : sp.toNat % 16 = 0)
    (hrb : rb = { p2OuterRegs rb pl sp i with x18 := BitVec.ofNat 64 (i + 1) })
    (hout : ((sp + 12288#64) + 192#64) + (BitVec.ofNat 64 i <<< 9) = outBase)
    (hcont : ∀ rb' : MachineRegs, R18hPreserved rb rb' →
      rb'.x0 = 0#64 → rb'.x9 = rb.x8 → rb'.x17 = outBase →
      rb'.simd.v15 = 0x03020302030203020100010001000100#128 →
      rb'.simd.v19 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4898#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗
          ptsTo (sp + 0x5b0#64) .full libcrux_ml_kem_cst16_off190Atom.bytes ∗
          ptsToUninit (sp + 0x5c0#64) 0x190 ∗
          ptsToUninit (sp + 0x10d0#64) 0x200 ∗
          polySlots128 outBase .full (vecBinomAfter8 v) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x3c2c#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo (sp + 0x5b0#64) .full libcrux_ml_kem_cst16_off190Atom.bytes ∗
        ptsToUninit (sp + 0x5c0#64) 0x190 ∗
        polySlots128 (sp + 0x10d0#64) .full v ∗
        ptsToUninit outBase 0x200 ∗ R) post := by
  have hp1 : ∀ {a b c d e f rest : SepProp},
      (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ rest) = (d ∗ f ∗ a ∗ b ∗ c ∗ e ∗ rest) := by
    intro a b c d e f rest; sep_perm
  rw [hp1,
      show sp + 0x5c0#64 = sp + BitVec.ofNat 64 (16 * 92) from rfl,
      show (0x190 : Nat) = 16 * 25 from rfl]
  refine Encaps1SampleBase.materialize_rawSlots16 sp 92 25 (by decide) fun fSc => ?_
  have hp2 : ∀ {sc out rest : SepProp}, (sc ∗ out ∗ rest) = (out ∗ sc ∗ rest) := by
    intro sc out rest; sep_perm
  rw [hp2,
      show ptsToUninit outBase 0x200 = ptsToUninit (outBase + BitVec.ofNat 64 (16 * 0)) (16 * 32) by
        rw [Nat.mul_zero, BitVec.add_zero]]
  refine Encaps1SampleBase.materialize_rawSlots16 outBase 0 32 (by decide) fun fOut => ?_
  have hp3 : ∀ {out sc a b rest : SepProp}, (out ∗ sc ∗ a ∗ b ∗ rest) = (a ∗ b ∗ sc ∗ out ∗ rest) := by
    intro out sc a b rest; sep_perm
  rw [hp3, cst190_bytes_eq, polySlots128_in_eq_bnSlots sp v]
  dsimp only [Encaps1SampleBase.rawSlots16, bnSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  conv => arg 3; arg 2; arg 1; rw [hrb]
  dsimp only [p2OuterRegs]
  rcases hr_s : rb.simd with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  apply with_sub_front (cal_r18hs0 pl); conv => arg 2; rw [sub_pc_enter_gen encapsulate1SerializedAtom pl 280 r18hs0 0x3c2c#64]
  fast_binom_steps to 0x2ac
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encapsulate1SerializedAtom pl 280 r18hs0 0x3c2c#64 0x2ac#64 0x3ed8#64 rfl]
  apply with_sub_front (cal_r18hs1 pl); conv => arg 2; rw [sub_pc_enter_gen encapsulate1SerializedAtom pl 281 r18hs1 0x3ed8#64]
  fast_binom_steps to 0x2b4
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encapsulate1SerializedAtom pl 281 r18hs1 0x3ed8#64 0x2b4#64 0x418c#64 rfl]
  rw [hout]
  apply with_sub_front (cal_r18hs2 pl); conv => arg 2; rw [sub_pc_enter_gen encapsulate1SerializedAtom pl 282 r18hs2 0x418c#64]
  fast_binom_steps to 0x388
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encapsulate1SerializedAtom pl 282 r18hs2 0x418c#64 0x388#64 0x4514#64 rfl]
  apply with_sub_front (cal_r18hs3 pl); conv => arg 2; rw [sub_pc_enter_gen encapsulate1SerializedAtom pl 283 r18hs3 0x4514#64]
  fast_binom_steps to 0x384
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen encapsulate1SerializedAtom pl 283 r18hs3 0x4514#64 0x384#64 0x4898#64 rfl]
  sponge_free_range sp 0x5c0 0x750
  sponge_free_range sp 0x10d0 0x12d0
  have hfold_out : bnSlotsFrom outBase (vecBinomAfter8 v) 0 0 32 =
      polySlots128 outBase .full (vecBinomAfter8 v) :=
    bnSlots_out_eq_polySlots128 outBase (vecBinomAfter8 v)
  dsimp only [vecBinomAfter8, bnSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hfold_out
  simp only [AtomSep.sepConj_emp] at hfold_out
  have hp_free : ∀ {f1 f2 c r rest : SepProp}, (f1 ∗ f2 ∗ c ∗ r ∗ rest) = (c ∗ r ∗ f1 ∗ f2 ∗ rest) := by
    intro f1 f2 c r rest; sep_perm
  rw [hp_free, ← cst190_bytes_eq]
  apply bind_regs2; intro rb' hrb'
  have hpres : R18hPreserved rb rb' := by
    subst hrb'; conv => lhs; rw [hrb]
    dsimp only [R18hPreserved, p2OuterRegs]
    ((repeat refine ⟨rfl, ?_⟩); rfl)
  have hx9 : rb'.x9 = rb.x8 := by
    subst hrb'; conv => rhs; rw [hrb]
    rfl
  refine Reaches.mono_pre ?_
    (hcont rb' hpres (by subst hrb'; rfl) hx9 (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
  simp only [AtomSep.emp_sepConj]
  dsimp only [vecBinomAfter8]
  rw [← hfold_out]
  invntt_frame

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18h
