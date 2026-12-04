/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P9P10
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step

/-!
# `libcrux_ml_kem::mlkem768::incremental::encapsulate2` End-to-End Contract (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2`)

Proves the `0-sorry` AAPCS64 binary contract (`mlkem_encaps2_sym_ok` and `mlkem_encaps2_vec_sym_ok`)
for `rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom` (`2,759`
instructions, `11,036` B) against `CryptoGames.MLKEM.mlkem768Encaps2List` and
`(mlkem768Incremental.encaps2 esVec ekVec).toList` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon.Pure (leBytes64_length)
open Carbon (AbiSpec AbiCallOk CalleeSavedPreserved Dfrac SepProp SepPersistent Entails
  MachineRegs Reaches emp ptsTo ptsTo_uninit_of_full ptsToUninit ptsToUninit_add
  regsOwn StackBelow stackBelow_free_uninit
  pure_sepConj_intro_left sepExists_intro sepConj_mono_left)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom)
open CryptoGames.MLKEM (mlkem768Encaps2List mlkem768Incremental)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom
  cst16_off3b70Atom cst16_off3b80Atom cst16_off3b90Atom cst16_off3ba0Atom cst16_off3bb0Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  mlkem768Incremental_encaps2_toList
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue (
  encaps2Atom encaps2_bytes_len bind_regs2 drop_pers stackBelow_sp_bound calleeSaveFrame with_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P9P10 (step_encaps2_p0_p10)

/-! ## 1. Public Symbol, Placement Bundle, Persistent Context, & ABI Specifications -/

/-- Mangled symbol name of `libcrux_ml_kem::mlkem768::incremental::encapsulate2`. -/
@[expose] def mlkemEncaps2Sym : String :=
  "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2"

/-- Static symbol-binding, veneer-absence, and `.rodata` alignment/bounds invariants for
    `mlkem768::incremental::encapsulate2`. Every field defaults to `by decide`. -/
structure Encaps2Placement (pl : LinkPlacement) : Prop where
  sym_encaps2 :
    pl.symAddr mlkemEncaps2Sym =
      pl.atomAddr rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom.id := by
    decide
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  ndef_memcpy : pl.undefWeak "memcpy" = false := by decide
  veneer_51c :
    pl.veneerAt rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom.id 0x051c =
      none := by decide
  veneer_610 :
    pl.veneerAt rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom.id 0x0610 =
      none := by decide
  veneer_70c :
    pl.veneerAt rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom.id 0x070c =
      none := by decide
  veneer_28c0 :
    pl.veneerAt rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom.id 0x28c0 =
      none := by decide
  align_3b70 : (pl.atomAddr cst16_off3b70Atom.id).toNat % 16 = 0 := by decide
  bound_3b70 : (pl.atomAddr cst16_off3b70Atom.id).toNat + 16 ≤ 2 ^ 48 := by decide
  align_3b80 : (pl.atomAddr cst16_off3b80Atom.id).toNat % 16 = 0 := by decide
  bound_3b80 : (pl.atomAddr cst16_off3b80Atom.id).toNat + 16 ≤ 2 ^ 48 := by decide
  align_3b90 : (pl.atomAddr cst16_off3b90Atom.id).toNat % 16 = 0 := by decide
  bound_3b90 : (pl.atomAddr cst16_off3b90Atom.id).toNat + 16 ≤ 2 ^ 48 := by decide
  align_3ba0 : (pl.atomAddr cst16_off3ba0Atom.id).toNat % 16 = 0 := by decide
  bound_3ba0 : (pl.atomAddr cst16_off3ba0Atom.id).toNat + 16 ≤ 2 ^ 48 := by decide
  align_3bb0 : (pl.atomAddr cst16_off3bb0Atom.id).toNat % 16 = 0 := by decide
  bound_3bb0 : (pl.atomAddr cst16_off3bb0Atom.id).toNat + 16 ≤ 2 ^ 48 := by decide
  align_zetas :
    (pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id).toNat % 2 = 0 := by decide
  bound_zetas :
    (pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id).toNat + 256 ≤ 2 ^ 48 := by decide

/-- Persistent code and `.rodata` context required by `mlkem768::incremental::encapsulate2`. -/
@[expose] def Encaps2LoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded
    rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  RODataAtomLoaded cst16_off3b70Atom pl ∗
  RODataAtomLoaded cst16_off3b80Atom pl ∗
  RODataAtomLoaded cst16_off3b90Atom pl ∗
  RODataAtomLoaded cst16_off3ba0Atom pl ∗
  RODataAtomLoaded cst16_off3bb0Atom pl ∗
  RODataAtomLoaded lanon_20fd3809e27370e8d94213001821c248_0Atom pl

instance instSepPersistentEncaps2LoadedCtx (pl : LinkPlacement) :
    SepPersistent (Encaps2LoadedCtx pl) := by
  unfold Encaps2LoadedCtx; infer_instance

/-- AAPCS64 specification for `mlkem768::incremental::encapsulate2` (`sret` in `x8`, `es` (`2080` B)
    in `x0`, `ek` (`1152` B) in `x1`, `6128`-byte stack frame). -/
@[expose] def mlkemEncaps2Spec (sretPtr esPtr ekPtr : BitVec 64) (dqEs dqEk : Dfrac)
    (es ek : List (BitVec 8)) : AbiSpec where
  stackNeed := 6128
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = esPtr ∧ rb.x1 = ekPtr ∧ es.length = 2080 ∧ ek.length = 1152⌝ ∗
      ptsToUninit sretPtr 128 ∗ ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek
  post := fun _ _ =>
    ptsTo sretPtr .full (mlkem768Encaps2List es ek) ∗ ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek

theorem mlkemEncaps2Spec_frameX16 (sretPtr esPtr ekPtr : BitVec 64) (dqEs dqEk : Dfrac)
    (es ek : List (BitVec 8)) :
    (mlkemEncaps2Spec sretPtr esPtr ekPtr dqEs dqEk es ek).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem mlkemEncaps2Spec_frameX30 (sretPtr esPtr ekPtr : BitVec 64) (dqEs dqEk : Dfrac)
    (es ek : List (BitVec 8)) :
    (mlkemEncaps2Spec sretPtr esPtr ekPtr dqEs dqEk es ek).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Length-indexed `List.Vector` specification producing `(mlkem768Incremental.encaps2 esVec ekVec).toList`. -/
@[expose] noncomputable def mlkemEncaps2VecSpec (sretPtr esPtr ekPtr : BitVec 64) (dqEs dqEk : Dfrac)
    (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152) : AbiSpec where
  stackNeed := 6128
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = esPtr ∧ rb.x1 = ekPtr⌝ ∗
      ptsToUninit sretPtr 128 ∗ ptsTo esPtr dqEs esVec.toList ∗ ptsTo ekPtr dqEk ekVec.toList
  post := fun _ _ =>
    ptsTo sretPtr .full (mlkem768Incremental.encaps2 esVec ekVec).toList ∗
      ptsTo esPtr dqEs esVec.toList ∗ ptsTo ekPtr dqEk ekVec.toList

theorem mlkemEncaps2VecSpec_frameX16 (sretPtr esPtr ekPtr : BitVec 64) (dqEs dqEk : Dfrac)
    (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152) :
    (mlkemEncaps2VecSpec sretPtr esPtr ekPtr dqEs dqEk esVec ekVec).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem mlkemEncaps2VecSpec_frameX30 (sretPtr esPtr ekPtr : BitVec 64) (dqEs dqEk : Dfrac)
    (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152) :
    (mlkemEncaps2VecSpec sretPtr esPtr ekPtr dqEs dqEk esVec ekVec).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Epilogue (`+0x2ac0 .. +0x2ae8`, `11` Instructions) & End-to-End Proofs -/

private def segEpi : CodeAtom := subAtom 19 (slice_sub_atom% encaps2Atom 0x2ac0 0x002c)
private theorem segEpi_len : segEpi.bytes.length = 0x002c := rfl
private theorem segEpi_norel : segEpi.relocs = [] := rfl
private theorem segEpi_al : Nat.max segEpi.align 4 % 4 = 0 := rfl

set_option maxRecDepth 65536 in
private theorem subslice_epi (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segEpi (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x2ac0#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x2ac0) (len := 0x002c) rfl
    (hbnd := by rw [encaps2_bytes_len]; decide)

private theorem calleeSaveFrame_bupd_uninit (spCS : BitVec 64) (rb0 : MachineRegs) :
    calleeSaveFrame spCS rb0 ⊢ Carbon.bupd (ptsToUninit spCS 128) := by
  dsimp only [calleeSaveFrame]
  have hd16 (addr : BitVec 64) (a b : BitVec 64) :
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) ⊢ Carbon.bupd (ptsToUninit addr 16) := by
    refine Entails.trans (ptsTo_uninit_of_full _ _) ?_
    rw [List.length_append, leBytes64_length, leBytes64_length]; exact Entails.rfl
  sep_rw [hd16 spCS (rb0.simd.v15.truncate 64) (rb0.simd.v14.truncate 64)]
  sep_rw [hd16 (spCS + 0x10#64) (rb0.simd.v13.truncate 64) (rb0.simd.v12.truncate 64)]
  sep_rw [hd16 (spCS + 0x20#64) (rb0.simd.v11.truncate 64) (rb0.simd.v10.truncate 64)]
  sep_rw [hd16 (spCS + 0x30#64) (rb0.simd.v9.truncate 64) (rb0.simd.v8.truncate 64)]
  sep_rw [hd16 (spCS + 0x40#64) rb0.x29 rb0.x30]
  sep_rw [hd16 (spCS + 0x50#64) rb0.x28 rb0.x23]
  sep_rw [hd16 (spCS + 0x60#64) rb0.x22 rb0.x21]
  sep_rw [hd16 (spCS + 0x70#64) rb0.x20 rb0.x19]
  refine Entails.trans ?_ (Carbon.bupd_intro _)
  have hsplit : ptsToUninit spCS 128 =
      (ptsToUninit spCS 16 ∗ ptsToUninit (spCS + 0x10#64) 16 ∗
       ptsToUninit (spCS + 0x20#64) 16 ∗ ptsToUninit (spCS + 0x30#64) 16 ∗
       ptsToUninit (spCS + 0x40#64) 16 ∗ ptsToUninit (spCS + 0x50#64) 16 ∗
       ptsToUninit (spCS + 0x60#64) 16 ∗ ptsToUninit (spCS + 0x70#64) 16) := by
    have hs (p : BitVec 64) (a b : Nat) (h : a + b ≤ 2 ^ 64) :
        ptsToUninit p (a + b) = (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b) :=
      ptsToUninit_add h
    conv_lhs =>
      rw [show (128 : Nat) = 16 + 112 from rfl, hs _ 16 112 (by omega),
          show (112 : Nat) = 16 + 96 from rfl, hs _ 16 96 (by omega),
          show (96 : Nat) = 16 + 80 from rfl, hs _ 16 80 (by omega),
          show (80 : Nat) = 16 + 64 from rfl, hs _ 16 64 (by omega),
          hs (spCS + 16#64 + 16#64 + 16#64 + 16#64) 16 48 (by omega),
          show (48 : Nat) = 16 + 32 from rfl, hs _ 16 32 (by omega),
          show (32 : Nat) = 16 + 16 from rfl, hs _ 16 16 (by omega)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [hsplit]; sep_cancel

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_epilogue {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb rb0 : MachineRegs} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (h6128 : 6128 ≤ rb0.sp.toNat) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = ((rb0.sp - 128#64) - 4096#64) - 0x770#64)
    (hx24 : rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27)
    (hcont : ∀ rbF : MachineRegs,
      CalleeSavedPreserved rb0 rbF →
      Reaches onExit rb0.x30
        (regsOwn rbF ∗ StackBelow rb0.sp 6128 ∗ R) post) :
    Reaches onExit (pl.atomAddr segEpi.id + 0#64)
      (CodeAtomLoaded segEpi pl ∗ regsOwn rb ∗
        StackBelow (((rb0.sp - 128#64) - 4096#64) - 0x770#64) 0 ∗
        calleeSaveFrame (rb0.sp - 128#64) rb0 ∗
        ptsToUninit (((rb0.sp - 128#64) - 4096#64) - 0x770#64) 6000 ∗ R) post := by
  set spCS := rb0.sp - 128#64
  set sp := (spCS - 4096#64) - 0x770#64
  have hspCS_nat : spCS.toNat = rb0.sp.toNat - 128 := by
    dsimp only [spCS]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp1_nat : (spCS - 4096#64).toNat = spCS.toNat - 4096 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp_nat : sp.toNat = rb0.sp.toNat - 6128 := by
    dsimp only [sp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hsp1_nat, hspCS_nat]; omega
  have hsp_al : sp.toNat % 16 = 0 := by omega
  have hspCS_al : spCS.toNat % 16 = 0 := by omega
  have hadd_to_spCS : sp + BitVec.ofNat 64 (4096 + 1904) = spCS := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsp_nat, hspCS_nat]; omega
  have hspCS_add_128 : spCS + 128#64 = rb0.sp := by
    apply BitVec.eq_of_toNat_eq
    have := rb0.sp.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hspCS_nat]; omega
  have hrb_sp : rb = { rb with sp := sp } := by cases rb; dsimp only at hsp; subst hsp; rfl
  rw [hrb_sp]
  dsimp only [calleeSaveFrame]
  have hl16 (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := by simp
  sym_steps 2
  rw [hadd_to_spCS]
  sym_steps 9
  apply bind_regs2; intro rbF hrbF
  have hcs : CalleeSavedPreserved rb0 rbF := by
    subst hrbF
    refine {
      x19_eq := rfl
      x20_eq := rfl
      x21_eq := rfl
      x22_eq := rfl
      x23_eq := rfl
      x24_eq := hx24.1
      x25_eq := hx24.2.1
      x26_eq := hx24.2.2.1
      x27_eq := hx24.2.2.2
      x28_eq := rfl
      x29_eq := rfl
      sp_eq  := hspCS_add_128
      d8_eq  := by simp
      d9_eq  := by simp
      d10_eq := by simp
      d11_eq := by simp
      d12_eq := by simp
      d13_eq := by simp
      d14_eq := by simp
      d15_eq := by simp
    }
  refine Reaches.mono_pre drop_pers ?_
  have hbupd_cs := calleeSaveFrame_bupd_uninit spCS rb0
  dsimp only [calleeSaveFrame] at hbupd_cs
  refine Carbon.Reaches.bupd_left
    (Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left (regsOwn rbF ∗ StackBelow sp 0 ∗ ptsToUninit sp 6000 ∗ R) hbupd_cs)
        (Carbon.bupd_frame_r _ _))) ?_
  have hstack_rejoin :
      (StackBelow sp 0 ∗ ptsToUninit sp 6000 ∗ ptsToUninit spCS 128) = StackBelow rb0.sp 6128 := by
    have hadd6000 : sp + BitVec.ofNat 64 6000 = spCS := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsp_nat, hspCS_nat]; omega
    have hsp_eq_sub : sp = rb0.sp - BitVec.ofNat 64 6128 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hsp_nat]; omega
    have hmerge : (ptsToUninit sp 6000 ∗ ptsToUninit spCS 128) = ptsToUninit sp 6128 := by
      rw [show (6128 : Nat) = 6000 + 128 from rfl, ptsToUninit_add (by decide), hadd6000]
    rw [hmerge, hsp_eq_sub, stackBelow_free_uninit h6128, Nat.zero_add]
  refine Reaches.mono_pre ?_ (hcont rbF hcs)
  rw [← hstack_rejoin]
  sep_perm

/-- `0-sorry` AAPCS64 contract verification for `libcrux_ml_kem::mlkem768::incremental::encapsulate2`. -/
theorem mlkem_encaps2_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : Encaps2Placement pl)
    (hctx : ctx ⊢ Encaps2LoadedCtx pl)
    (sretPtr esPtr ekPtr : BitVec 64) (dqEs dqEk : Dfrac)
    (es ek : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr mlkemEncaps2Sym) ctx
      (mlkemEncaps2Spec sretPtr esPtr ekPtr dqEs dqEk es ek) := by
  rw [hpl.sym_encaps2]
  refine AbiCallOk.mono_ctx hctx ?_
  refine AbiCallOk.of_exact_stack fun rb0 hsp0_al => ?_
  dsimp only [mlkemEncaps2Spec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x8 = sretPtr ∧ rb0.x0 = esPtr ∧ rb0.x1 = ekPtr ∧ es.length = 2080 ∧ ek.length = 1152⌝ ∗
      (Encaps2LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6128 ∗
       ptsToUninit sretPtr 128 ∗ ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek))
    (by sep_perm) ?_
  refine Carbon.Reaches.pure_left fun ⟨hx8, hx0, hx1, hesLen, hekLen⟩ => ?_
  sep_rw [stackBelow_sp_bound rb0.sp 6128]
  refine Reaches.mono_pre
    (P' := ⌜6128 ≤ rb0.sp.toNat⌝ ∗
      (Encaps2LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6128 ∗
       ptsToUninit sretPtr 128 ∗ ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek))
    (by sep_perm) ?_
  refine Carbon.Reaches.pure_left fun h6128 => ?_
  have hcode : Encaps2LoadedCtx pl ⊢ CodeAtomLoaded encaps2Atom pl := by
    unfold Encaps2LoadedCtx encaps2Atom; sep_cancel
  have hmc_code : Encaps2LoadedCtx pl ⊢ CodeAtomLoaded memcpyAtom pl := by
    unfold Encaps2LoadedCtx; sep_cancel
  have hro70 : Encaps2LoadedCtx pl ⊢ RODataAtomLoaded cst16_off3b70Atom pl := by
    unfold Encaps2LoadedCtx; sep_cancel
  have hro80 : Encaps2LoadedCtx pl ⊢ RODataAtomLoaded cst16_off3b80Atom pl := by
    unfold Encaps2LoadedCtx; sep_cancel
  have hro90 : Encaps2LoadedCtx pl ⊢ RODataAtomLoaded cst16_off3b90Atom pl := by
    unfold Encaps2LoadedCtx; sep_cancel
  have hroa0 : Encaps2LoadedCtx pl ⊢ RODataAtomLoaded cst16_off3ba0Atom pl := by
    unfold Encaps2LoadedCtx; sep_cancel
  have hrob0 : Encaps2LoadedCtx pl ⊢ RODataAtomLoaded cst16_off3bb0Atom pl := by
    unfold Encaps2LoadedCtx; sep_cancel
  have hroz : Encaps2LoadedCtx pl ⊢ RODataAtomLoaded lanon_20fd3809e27370e8d94213001821c248_0Atom pl := by
    unfold Encaps2LoadedCtx; sep_cancel
  refine Reaches.mono_pre (by sep_cancel)
    (step_encaps2_p0_p10 (ctx := Encaps2LoadedCtx pl) (R := emp)
      (dqEs := dqEs) (dqEk := dqEk)
      hcode hmc_code hro70 hro80 hro90 hroa0 hrob0 hroz
      hpl.sym_memcpy hpl.veneer_51c hpl.veneer_610 hpl.veneer_70c hpl.veneer_28c0
      hsp0_al (Nat.le_refl 6128) hesLen hekLen hx8 hx0 hx1
      fun rb10 _hsp_va _hsp_al hsp10 hx24_10 => ?_)
  simp only [Nat.sub_self]
  refine with_subAtom hcode (subslice_epi pl) (hstep := ?_)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_epilogue (pl := shiftPl pl (pl.atomAddr encaps2Atom.id + 0x2ac0#64))
      h6128 hsp0_al hsp10 hx24_10 fun rbF hcs => ?_)
  refine Reaches.mono_pre ?_ (Reaches.refl onExit rb0.x30 _)
  refine Entails.trans ?_ (sepExists_intro _ rbF)
  refine pure_sepConj_intro_left hcs ?_
  sep_cancel

/-- `0-sorry` `List.Vector` corollary producing `(mlkem768Incremental.encaps2 esVec ekVec).toList`. -/
theorem mlkem_encaps2_vec_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : Encaps2Placement pl)
    (hctx : ctx ⊢ Encaps2LoadedCtx pl)
    (sretPtr esPtr ekPtr : BitVec 64) (dqEs dqEk : Dfrac)
    (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152) :
    AbiCallOk onExit (pl.symAddr mlkemEncaps2Sym) ctx
      (mlkemEncaps2VecSpec sretPtr esPtr ekPtr dqEs dqEk esVec ekVec) := by
  refine AbiCallOk.conseq (Nat.le_refl 6128)
    (fun rb => ?_)
    (fun _ _ => ?_)
    (mlkem_encaps2_sym_ok hpl hctx sretPtr esPtr ekPtr dqEs dqEk esVec.toList ekVec.toList)
  · dsimp only [mlkemEncaps2VecSpec, mlkemEncaps2Spec]
    apply Carbon.pure_sepConj_elim_left; intro ⟨hx8, hx0, hx1⟩
    exact pure_sepConj_intro_left ⟨hx8, hx0, hx1, esVec.toList_length, ekVec.toList_length⟩ Entails.rfl
  · dsimp only [mlkemEncaps2VecSpec, mlkemEncaps2Spec]
    rw [mlkem768Incremental_encaps2_toList]
    exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2
