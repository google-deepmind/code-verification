/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.F128
public import VerifiedLibraries.Musl.Proofs.F128.Specs
public import VerifiedLibraries.Musl.Proofs.F128.Atoms
public import VerifiedLibraries.Musl.Proofs.AtomTemplate

import ProofLib.Arm64.V5
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.F128Addf128V4
import VerifiedLibraries.Musl.Generated.F128Addtf3V4
import VerifiedLibraries.Musl.Proofs.F128.AddSubPureBase
import VerifiedLibraries.Musl.Proofs.F128.AddSubPureSame
import VerifiedLibraries.Musl.Proofs.F128.AddSubPureOpp

/-!
# IEEE-754 `binary128` Addition & Subtraction (`add_f128`, `__addtf3`, `__subtf3`)

Full IEEE-754 total-correctness machine-code proofs (ProofLib V5 `MidProg`) for Zig 0.17.1
`compiler_rt` `binary128` addition and subtraction over all `BitVec 128` inputs (normals,
subnormals, signed zeros, infinities, and NaNs):
- `add_f128` (`addf128CanonAtom`, 258 insns, 2 `.rodata` atoms `cst16ZeroCanonAtom` and
  `cst16QnanCanonAtom`)
- `__addtf3` (`addtf3CanonAtom`, 4 insns, tail-calls `add_f128`)
- `__subtf3` (`subtf3CanonAtom`, 11 insns, flips bit 127 of `q1` and tail-calls `add_f128`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.F128

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.F128Addf128V4
open VerifiedLibraries.Musl.Generated.F128Addtf3V4

/-! ## 2. Template Transport & Pure Helpers -/

private theorem atomVeneersLoaded_of_matchesCodeAtomTemplate
    {idMap : AtomId → AtomId} {canon atom : CodeAtom} {pl : LinkPlacement}
    (hMatch : matchesCodeAtomTemplate idMap canon atom = true) :
    AtomVeneersLoaded atom pl ⊢ AtomVeneersLoaded canon (remapAtomPlacement idMap pl) := by
  unfold matchesCodeAtomTemplate at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨⟨⟨hId, _⟩, hRelocs⟩, _⟩, _⟩ := hMatch
  unfold AtomVeneersLoaded
  refine pers_mono ?_
  refine sepForall_intro fun r => sepForall_intro fun v => ?_
  refine sepImp_intro (pure_sepConj_elim_right fun ⟨hMem, hKind, hVen⟩ => ?_)
  have hMem' : remapReloc idMap r ∈ atom.relocs := by
    rw [hRelocs]; exact List.mem_map_of_mem hMem
  have hVen' : pl.veneerAt atom.id (remapReloc idMap r).offset = some v := by
    simpa [remapAtomPlacement, remapReloc, hId] using hVen
  have hRes : (remapAtomPlacement idMap pl).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc idMap r).target (remapReloc idMap r).addend := by
    cases hr : r.target <;>
      simp [hr, remapAtomPlacement, remapReloc, remapTargetRef,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  rw [hRes]
  have hCond : (remapReloc idMap r) ∈ atom.relocs ∧
      ((remapReloc idMap r).kind = .call26 ∨ (remapReloc idMap r).kind = .jump26) ∧
      pl.veneerAt atom.id (remapReloc idMap r).offset = some v :=
    ⟨hMem', hKind, hVen'⟩
  refine Entails.trans (sepForall_elim _ (remapReloc idMap r)) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  refine Entails.trans (pure_sepConj_intro_right hCond Entails.rfl) ?_
  exact sepImp_elim Entails.rfl

private theorem leBytes128_flip_msb (b : BitVec 128) :
    (leBytes128 b).set 15 (((leBytes128 b).getD 15 0#8) ^^^ 0x80#8) =
      leBytes128 (f128Neg b) := by
  have h64 : ∀ (y : BitVec 64) (j : Nat) (hj : j < 8),
      (leBytes64 y)[j]'(by simp [leBytes64]; omega) = y.extractLsb' (8 * j) 8 := by
    intro y j hj
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      apply BitVec.eq_of_getLsbD_eq; intro t ht; simp [leBytes64, BitVec.getLsbD_extractLsb']
  have hbyte : ∀ (x : BitVec 128) (k : Nat) (hk : k < 16),
      (leBytes128 x)[k]'(by simp [leBytes128, leBytes64]; omega) = x.extractLsb' (8 * k) 8 := by
    intro x k hk
    unfold leBytes128
    by_cases hk8 : k < 8
    · rw [List.getElem_append_left (by simp [leBytes64]; omega), h64 _ k hk8]
      apply BitVec.eq_of_getLsbD_eq; intro t ht
      simp only [BitVec.getLsbD_extractLsb']
      have h1 : 8 * k + t < 64 := by omega
      simp [ht, h1]
    · rw [List.getElem_append_right (by simp [leBytes64]; omega)]
      have hlen8 : (leBytes64 (x.extractLsb' 0 64)).length = 8 := by simp [leBytes64]
      simp only [hlen8]
      rw [h64 _ (k - 8) (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro t ht
      simp only [BitVec.getLsbD_extractLsb']
      have h1 : 8 * (k - 8) + t < 64 := by omega
      have h2 : 64 + (8 * (k - 8) + t) = 8 * k + t := by omega
      simp [ht, h1, h2]
  have hlen : (leBytes128 b).length = 16 := by simp [leBytes128, leBytes64]
  apply List.ext_getElem
  · simp [leBytes128, leBytes64]
  · intro i h1 h2
    have hi : i < 16 := by simp [leBytes128, leBytes64] at h1; omega
    have hNegXor : f128Neg b = b ^^^ (1#128 <<< 127) := rfl
    rw [List.getElem_set]
    by_cases hi15 : 15 = i
    · subst hi15
      simp only [↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hbyte b 15 (by omega), hbyte (f128Neg b) 15 (by omega), hNegXor]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb']
      by_cases hj7 : j = 7
      · subst hj7
        have h1 : (0x80#8 : BitVec 8).getLsbD 7 = true := by decide
        have h2 : (1#128 <<< 127 : BitVec 128).getLsbD 127 = true := by decide
        rw [h1, h2]; simp
      · have h1 : (0x80#8 : BitVec 8).getLsbD j = false := by
          have : ∀ k : Fin 7, (0x80#8 : BitVec 8).getLsbD k.val = false := by decide
          exact this ⟨j, by omega⟩
        have h2 : (1#128 <<< 127 : BitVec 128).getLsbD (8 * 15 + j) = false := by
          rw [BitVec.getLsbD_shiftLeft]
          have : ¬ (127 ≤ 8 * 15 + j) := by omega
          simp [this]
        rw [h1, h2]; simp
    · simp only [hi15, ↓reduceIte]
      rw [hbyte b i hi, hbyte (f128Neg b) i hi, hNegXor]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor]
      have h0 : (1#128 <<< 127 : BitVec 128).getLsbD (8 * i + j) = false := by
        rw [BitVec.getLsbD_shiftLeft]
        have : ¬ (127 ≤ 8 * i + j) := by omega
        simp [this]
      rw [h0, Bool.xor_false]

/-! ## 3. Wrapper Proofs: `__addtf3` and `__subtf3` (Parametric on `add_f128`) -/

private def addf128V4Spec (ccId : CallConvId) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    match args with
    | [.v128 _, .v128 _] => emp
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.v128 a, .v128 b], [.v128 r] => ⌜F128ResultEq (f128Add a b) r⌝
    | _, _ => ⌜False⌝

private theorem addtf3_canon_of_addf128
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded addtf3CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded addtf3CanonAtom pl)
    (hAddf128 : AbiCallOk onExit (pl.atomAddr addf128CanonId) ctx addf128Spec .sysv) :
    AbiCallOk onExit (pl.atomAddr addtf3CanonId) ctx addtf3Spec .sysv := by
  let extBase : Arm64EnvCtx :=
    { symAddr := fun s => if s == 0 then pl.atomAddr addf128CanonId else pl.atomAddr addtf3CanonId
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := addtf3_ccTable }
  let ext : Arm64EnvCtx := extBase.withCall 0 1 (addf128V4Spec 1)
  let stackOf : SymId → Nat := fun s => if s == 0 then 144 else 160
  have hSig1 : callConvToCallSig? addf128_cc 144 .sysv =
      some (CallSig.mk [.v 0, .v 1] [.v 0] 144 .sysv) := rfl
  have hSig0 : callConvToCallSig? addtf3_cc 160 .sysv =
      some (CallSig.mk [.v 0, .v 1] [.v 0] 160 .sysv) := rfl
  have hAddFn : ctx ⊢ FnSpecAt onExit (ext.symAddr 0)
      (V4CallSpec.toCallSpec (CallSig.mk [.v 0, .v 1] [.v 0] 144 .sysv) (addf128V4Spec 1)) := by
    refine abiCallOk_seam_fnSpecAt hSig1 (Nat.le_refl 144) ?_ ?_ hAddf128
    · intro rb; exact Entails.rfl
    · intro rb rb'; exact Entails.rfl
  have hExt : ∀ s cId c sig' sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) .sysv = some sig' →
      ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp) := by
    intro s cId c sig' sp hCall hLk hSig'
    rcases hCall with ⟨rfl, rfl, rfl⟩ | hFalse
    · have hC : c = addf128_cc := by
        change addtf3_ccTable.lookup 1 = some c at hLk
        have h1 : addtf3_ccTable.lookup 1 = some addf128_cc := rfl
        rw [h1] at hLk; exact Option.some.inj hLk.symm
      subst hC
      have hS : sig' = CallSig.mk [.v 0, .v 1] [.v 0] 144 .sysv := by
        change callConvToCallSig? addf128_cc 144 .sysv = some sig' at hSig'
        rw [hSig1] at hSig'; exact Option.some.inj hSig'.symm
      subst hS
      exact hAddFn
    · exact False.elim hFalse
  have hLk0 : ext.callConvs.lookup 0 = some addtf3_cc := rfl
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 1) ctx envCtx addtf3_cc (stackOf 1) .sysv addtf3_l2 := by
    intro envCtx hSym hInd hConv hEnv
    have hLow := addtf3_lowerSoundWith onExit pl ctx envCtx 144 (fun _ => 144) hCode hVen
      (by intro d hd; simp [addtf3_hints] at hd; subst hd; omega)
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [addtf3_hints, List.mem_singleton] at hMem
        subst hMem
        refine ⟨rfl, ?_⟩
        dsimp only
        have hSym0 : ext.symAddr 0 = pl.resolveTarget (.atom addf128CanonId 0) 0 := by
          change pl.atomAddr addf128CanonId = pl.resolveTarget (.atom addf128CanonId 0) 0
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [← hSym0]
        exact hEnv 0 1 calleeCc sig spec hLk hSig hCall)
    change Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr addtf3CanonId) ctx envCtx addtf3_cc 160 .sysv addtf3_l2
    exact hLow.forget
  have hAbi := abiCallOk_of_singleMidFn_noTpidr (sym := 1) (ccId := 0) (spec := addf128V4Spec 0)
    hExt hLk0 hSig0 hLower fun args => by
      match args with
      | [.v128 a, .v128 b] =>
        prog_inline
        intro ab _
        prog_enter
        dsimp only [wpOps]
        exact arm64WpProgTerm_tailCall_ext
          (F := emp)
          (spec := addf128V4Spec 1)
          rfl
          (Arm64EnvCtx.withCall_self ..)
          (by change emp ⊢ emp ∗ emp; sep_perm)
          (fun rets => by
            change ((addf128V4Spec 1).post [.v128 a, .v128 b] rets ∗ emp) ⊢
              (addf128V4Spec 0).post [.v128 a, .v128 b] rets
            dsimp only [addf128V4Spec]; sep_perm)
      | [] | [.int _ _] | [.bool _] | [.v128 _]
      | .int _ _ :: _ :: _ | .bool _ :: _ :: _
      | .v128 _ :: .int _ _ :: _ | .v128 _ :: .bool _ :: _
      | .v128 _ :: .v128 _ :: _ :: _ =>
        exact pure_elim False.elim
  exact hAbi.conseq (Nat.le_refl 160) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)

private theorem subtf3_canon_of_addf128
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded subtf3CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded subtf3CanonAtom pl)
    (hAddf128 : AbiCallOk onExit (pl.atomAddr addf128CanonId) ctx addf128Spec .sysv) :
    AbiCallOk onExit (pl.atomAddr subtf3CanonId) ctx subtf3Spec .sysv := by
  have hSig1 : callConvToCallSig? addf128_cc 144 .sysv =
      some (CallSig.mk [.v 0, .v 1] [.v 0] 144 .sysv) := rfl
  have hAddFn : ctx ⊢ FnSpecAt onExit (pl.atomAddr addf128CanonId)
      (V4CallSpec.toCallSpec (CallSig.mk [.v 0, .v 1] [.v 0] 144 .sysv) (addf128V4Spec 1)) := by
    refine abiCallOk_seam_fnSpecAt hSig1 (Nat.le_refl 144) ?_ ?_ hAddf128
    · intro rb; exact Entails.rfl
    · intro rb rb'; exact Entails.rfl
  have hTargetFn : ctx ⊢ FnSpecAt onExit
      (pl.callTargetAddend subtf3CanonId 0x28 (.atom addf128CanonId 0) 0)
      (V4CallSpec.toCallSpec (CallSig.mk [.v 0, .v 1] [.v 0] 144 .sysv) (addf128V4Spec 1)) := by
    have hRes : pl.resolveTarget (.atom addf128CanonId 0) 0 = pl.atomAddr addf128CanonId := by
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    refine Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx) ?_
    refine Entails.trans (sepConj_mono hVen hAddFn) ?_
    rw [← hRes]
    exact atomVeneersLoaded_callTargetAddend (atom := subtf3CanonAtom)
      (r := { offset := 0x28, kind := .jump26, target := .atom addf128CanonId 0, addend := 0 })
      (by decide) (Or.inr rfl)
  have hTargetOk : AbiCallOk onExit
      (pl.callTargetAddend subtf3CanonId 0x28 (.atom addf128CanonId 0) 0) ctx addf128Spec .sysv := by
    have hAbi1 := abiCallOk_of_fnSpecAt (ctx := ctx) hTargetFn
    exact hAbi1.conseq (Nat.le_refl 144) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  sym_stack_alloc 32
  sym_steps 10
  sym_stack_free
  have hRel : relocSiteAt subtf3CanonAtom.relocs 0x28 =
      some { offset := 0x28, kind := .jump26, target := .atom addf128CanonId 0, addend := 0 } := by
    decide
  have hV1Flip : word128OfBytesLE
      (Pure.writeSlice (leBytes128 rb.simd.v1) 15
        [BitVec.truncate 8
          (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64 ((Pure.readSlice (leBytes128 rb.simd.v1) 15 1).getD 0 0#8) ^^^
                549755814016#64)))])
      0 = f128Neg rb.simd.v1 := by
    have hByte : BitVec.truncate 8
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 ((Pure.readSlice (leBytes128 rb.simd.v1) 15 1).getD 0 0#8) ^^^
              549755814016#64))) =
        ((leBytes128 rb.simd.v1).getD 15 0#8) ^^^ 0x80#8 := by
      have hRead : (Pure.readSlice (leBytes128 rb.simd.v1) 15 1).getD 0 0#8 =
          (leBytes128 rb.simd.v1).getD 15 0#8 := by
        unfold Pure.readSlice
        have hlen : (leBytes128 rb.simd.v1).length = 16 := by simp [leBytes128, leBytes64]
        simp [List.getD_eq_getElem?_getD, hlen]
      rw [hRead]
      generalize ((leBytes128 rb.simd.v1).getD 15 0#8) = x
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : ∀ (k : Fin 8),
          (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 x ^^^ 549755814016#64)))).getLsbD k.val =
          (x ^^^ 0x80#8).getLsbD k.val := by
        intro ⟨k, hk⟩
        have hk32 : k < 32 := by omega
        have hk64 : k < 64 := by omega
        have hm : (549755814016#64 : BitVec 64).getLsbD k = (0x80#8 : BitVec 8).getLsbD k := by
          exact (by decide : ∀ j : Fin 8, (549755814016#64 : BitVec 64).getLsbD j.val = (0x80#8 : BitVec 8).getLsbD j.val) ⟨k, hk⟩
        change (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
            (BitVec.setWidth 64 x ^^^ 549755814016#64)))).getLsbD k = _
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor,
          hk, hk32, hk64, decide_true, Bool.true_and, hm]
      exact this ⟨i, hi⟩
    rw [hByte]
    have hWr : Pure.writeSlice (leBytes128 rb.simd.v1) 15
        [((leBytes128 rb.simd.v1).getD 15 0#8) ^^^ 0x80#8] =
        (leBytes128 rb.simd.v1).set 15 (((leBytes128 rb.simd.v1).getD 15 0#8) ^^^ 0x80#8) := by
      unfold Pure.writeSlice
      have hlen : (leBytes128 rb.simd.v1).length = 16 := by simp [leBytes128, leBytes64]
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2
        have hi : i < 16 := by simp [hlen] at h2; omega
        rw [List.getElem_set]
        by_cases hi15 : 15 = i
        · subst hi15
          have hdrop : (leBytes128 rb.simd.v1).drop (15 + 1) = [] := by
            rw [List.drop_eq_nil_iff]; omega
          simp only [List.length_cons, List.length_nil, Nat.zero_add, hdrop, List.append_nil,
            ↓reduceIte]
          rw [List.getElem_append_right (by simp [hlen])]
          simp [hlen]
        · have hlt : i < 15 := by omega
          have hdrop : (leBytes128 rb.simd.v1).drop (15 + 1) = [] := by
            rw [List.drop_eq_nil_iff]; omega
          simp only [List.length_cons, List.length_nil, Nat.zero_add, hdrop, List.append_nil,
            hi15, ↓reduceIte]
          rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
    rw [hWr, leBytes128_flip_msb]
    exact word128OfBytesLE_leBytes128 (f128Neg rb.simd.v1)
  have hCs : CalleeSavedPreserved rb
      { rb with
        x8 := BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 ((Pure.readSlice (leBytes128 rb.simd.v1) 15 1).getD 0 0#8) ^^^
            549755814016#64))
        simd := { rb.simd with
          v1 := word128OfBytesLE
            (Pure.writeSlice (leBytes128 rb.simd.v1) 15
              [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
                (BitVec.zeroExtend 64 ((Pure.readSlice (leBytes128 rb.simd.v1) 15 1).getD 0 0#8) ^^^
                  549755814016#64)))])
            0 } } := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Reaches.mono_pre ?_
    (step_atom_tail_jump26_addend_conseq (R := emp) (rb0 := rb)
      (rb := { rb with
        x8 := BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 ((Pure.readSlice (leBytes128 rb.simd.v1) 15 1).getD 0 0#8) ^^^
            549755814016#64))
        simd := { rb.simd with
          v1 := word128OfBytesLE
            (Pure.writeSlice (leBytes128 rb.simd.v1) 15
              [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
                (BitVec.zeroExtend 64 ((Pure.readSlice (leBytes128 rb.simd.v1) 15 1).getD 0 0#8) ^^^
                  549755814016#64)))])
            0 } })
      hCode hRel
      (by decide) rfl (by decide) (by decide)
      rfl hCs hsp (Nat.le_refl 144) hTargetOk
      fun rb' _ => ?_)
  · dsimp only [addf128Spec, subtf3Spec]
    sep_perm
  · dsimp only [addf128Spec, subtf3Spec]
    rw [hV1Flip]
    refine Entails.trans (by sep_perm :
        (StackBelow rb.sp 144 ∗ ⌜F128ResultEq (f128Add rb.simd.v0 (f128Neg rb.simd.v1)) rb'.simd.v0⌝ ∗ emp) ⊢
        (StackBelow rb.sp 144 ∗ ⌜F128ResultEq (f128Add rb.simd.v0 (f128Neg rb.simd.v1)) rb'.simd.v0⌝)) ?_
    refine pure_sepConj_elim_right fun hEq => ?_
    exact pure_sepConj_intro_right (f128Sub_eq_f128Add_neg_rel rb.simd.v0 rb.simd.v1 rb'.simd.v0 hEq) Entails.rfl


/-- Special-case guard (`b0`/`b1`): `sbcs xzr, (absHi + c), c` with borrow iff `x` is `±0`, `±Inf`, or `NaN`. -/
private theorem special_guard_iff (x : BitVec 128) :
    let lo := x.extractLsb' 0 64
    let absHi := x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64
    let c : BitVec 64 := 0x8001000000000000#64
    ((absHi + c).toNat < c.toNat + if 1#64 ≤ lo then 0 else 1) ↔
      (f128IsZero x = true ∨ f128IsInf x = true ∨ f128IsNaN x = true) := by
  rcases f128_decomp x with ⟨_, _, _, habsHi, hlo, _, _, _, habsNat⟩
  dsimp only
  have hc : (0x8001000000000000#64 : BitVec 64).toNat = 32769 * 2 ^ 48 := rfl
  have h264 : (2 : Nat) ^ 64 = 65536 * 2 ^ 48 := rfl
  have hmantHiLt : (f128Mant x).toNat / 2 ^ 64 < 2 ^ 48 := by
    have hlt : (f128Mant x).toNat < 2 ^ 48 * 2 ^ 64 := (f128Mant x).isLt
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr hlt
  have hexpLt : (f128Exp x).toNat < 32768 := (f128Exp x).isLt
  have hdm : (f128Mant x).toNat = (f128Mant x).toNat / 2 ^ 64 * 2 ^ 64 + (f128Mant x).toNat % 2 ^ 64 := by
    have := Nat.div_add_mod (f128Mant x).toNat (2 ^ 64); rw [Nat.mul_comm] at this; exact this.symm
  have hZeroIff : f128IsZero x = true ↔ (f128Exp x).toNat = 0 ∧ (f128Mant x).toNat = 0 := by
    unfold f128IsZero
    rw [beq_iff_eq, BitVec.toNat_eq, habsNat, habsHi, hlo,
      show (0#128 : BitVec 128).toNat = 0 from rfl,
      nat_mul_add_eq_zero_iff (Nat.two_pow_pos 64),
      nat_mul_add_eq_zero_iff (Nat.two_pow_pos 48)]
    constructor
    · rintro ⟨⟨he0, hmh0⟩, hml0⟩; exact ⟨he0, by rw [hdm, hmh0, hml0]⟩
    · rintro ⟨he0, hm0⟩; rw [hm0]; simp [he0]
  have hInfOrNaN : (f128IsInf x = true ∨ f128IsNaN x = true) ↔ (f128Exp x).toNat = 32767 := by
    unfold f128IsInf f128IsNaN
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, BitVec.toNat_eq]
    have h32767 : (0x7fff#15 : BitVec 15).toNat = 32767 := rfl
    have h0m : (0#112 : BitVec 112).toNat = 0 := rfl
    rw [h32767, h0m]
    by_cases hm : (f128Mant x).toNat = 0 <;> simp [hm]
  rw [hZeroIff, hInfOrNaN]
  have hloGe1 : (1#64 ≤ x.extractLsb' 0 64) ↔ (f128Mant x).toNat % 2 ^ 64 ≠ 0 := by
    rw [BitVec.le_def, hlo]; change 1 ≤ _ ↔ _; omega
  by_cases hexpMax : (f128Exp x).toNat = 32767
  · simp only [hexpMax, or_true, iff_true]
    have hsum : (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64).toNat + (0x8001000000000000#64).toNat =
        2 ^ 64 + (f128Mant x).toNat / 2 ^ 64 := by
      rw [habsHi, hexpMax, hc, h264]; omega
    rw [BitVec.toNat_add, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by rw [h264]; omega), hc]
    split <;> omega
  · have hsumLt : (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64).toNat + (0x8001000000000000#64).toNat < 2 ^ 64 := by
      rw [habsHi, hc, h264]
      have hmul : ((f128Exp x).toNat + 1) * 2 ^ 48 ≤ 32767 * 2 ^ 48 := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsumLt, habsHi, hc]
    simp only [hexpMax, or_false]
    by_cases h1 : 1#64 ≤ x.extractLsb' 0 64
    · simp only [h1, ↓reduceIte, Nat.add_zero]
      have hne : (f128Mant x).toNat % 2 ^ 64 ≠ 0 := hloGe1.mp h1
      constructor <;> intro h <;> omega
    · simp only [h1, ↓reduceIte]
      have h0 : (f128Mant x).toNat % 2 ^ 64 = 0 := Classical.not_not.mp (mt hloGe1.mpr h1)
      constructor
      · intro hlt
        have hzero : (f128Exp x).toNat * 2 ^ 48 + (f128Mant x).toNat / 2 ^ 64 = 0 := by omega
        rcases (nat_mul_add_eq_zero_iff (Nat.two_pow_pos 48)).mp hzero with ⟨he0, hmh0⟩
        exact ⟨he0, by rw [hdm, hmh0, h0]⟩
      · rintro ⟨he0, hm0⟩
        rw [he0, hm0]; simp

/-- NaN guard (`b10`/`b13`): `absHi < 0x7fff000000000000 + (if 1 ≤ lo then 0 else 1)` iff `x` is not NaN. -/
private theorem nan_guard_iff (x : BitVec 128) :
    let lo := x.extractLsb' 0 64
    let absHi := x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64
    (absHi.toNat < (0x7fff000000000000#64 : BitVec 64).toNat + if 1#64 ≤ lo then 0 else 1) ↔
      f128IsNaN x = false := by
  rcases f128_decomp x with ⟨_, _, _, habsHi, hlo, _, _, _, _⟩
  dsimp only
  have hinf : (0x7fff000000000000#64 : BitVec 64).toNat = 32767 * 2 ^ 48 := rfl
  have hmantHiLt : (f128Mant x).toNat / 2 ^ 64 < 2 ^ 48 := by
    have hlt : (f128Mant x).toNat < 2 ^ 48 * 2 ^ 64 := (f128Mant x).isLt
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr hlt
  have hexpLt : (f128Exp x).toNat < 32768 := (f128Exp x).isLt
  have hdm : (f128Mant x).toNat = (f128Mant x).toNat / 2 ^ 64 * 2 ^ 64 + (f128Mant x).toNat % 2 ^ 64 := by
    have := Nat.div_add_mod (f128Mant x).toNat (2 ^ 64); rw [Nat.mul_comm] at this; exact this.symm
  have hloGe1 : (1#64 ≤ x.extractLsb' 0 64) ↔ (f128Mant x).toNat % 2 ^ 64 ≠ 0 := by
    rw [BitVec.le_def, hlo]; change 1 ≤ _ ↔ _; omega
  have hNaNIff : f128IsNaN x = false ↔ ¬ ((f128Exp x).toNat = 32767 ∧ (f128Mant x).toNat ≠ 0) := by
    unfold f128IsNaN
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq, ne_eq,
      BitVec.toNat_eq]
    have h32767 : (0x7fff#15 : BitVec 15).toNat = 32767 := rfl
    have h0 : (0#112 : BitVec 112).toNat = 0 := rfl
    rw [h32767, h0]; omega
  rw [habsHi, hinf, hNaNIff]
  by_cases h1 : 1#64 ≤ x.extractLsb' 0 64
  · simp only [h1, ↓reduceIte, Nat.add_zero]
    have hne : (f128Mant x).toNat % 2 ^ 64 ≠ 0 := hloGe1.mp h1
    constructor <;> intro h
    · rintro ⟨he, _⟩; rw [he] at h; omega
    · have hlt : (f128Exp x).toNat < 32767 := by omega
      have hmul : ((f128Exp x).toNat + 1) * 2 ^ 48 ≤ 32767 * 2 ^ 48 := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  · simp only [h1, ↓reduceIte]
    have h0 : (f128Mant x).toNat % 2 ^ 64 = 0 := Classical.not_not.mp (mt hloGe1.mpr h1)
    constructor <;> intro h
    · rintro ⟨he, hm⟩
      have hmhPos : 0 < (f128Mant x).toNat / 2 ^ 64 := by omega
      rw [he] at h; omega
    · by_cases he : (f128Exp x).toNat = 32767
      · have hm0 : (f128Mant x).toNat = 0 := by omega
        rw [he, hm0]; simp
      · have hlt : (f128Exp x).toNat < 32767 := by omega
        have hmul : ((f128Exp x).toNat + 1) * 2 ^ 48 ≤ 32767 * 2 ^ 48 := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega

/-- Infinity guard (`b20`/`b31`): `lo ||| (absHi ^^^ 0x7fff000000000000) = 0` iff `f128IsInf x = true`. -/
private theorem inf_guard_iff (x : BitVec 128) :
    (x.extractLsb' 0 64 ||| ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) ^^^ 0x7fff000000000000#64) = 0#64) ↔
      f128IsInf x = true := by
  rcases f128_decomp x with ⟨_, _, _, habsHi, hlo, _, _, _, _⟩
  rw [bv64_or_eq_zero_iff, bv64_xor_eq_zero_iff, BitVec.toNat_eq, BitVec.toNat_eq, habsHi, hlo]
  have hinf : (0x7fff000000000000#64 : BitVec 64).toNat = 32767 * 2 ^ 48 := rfl
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  have hmantHiLt : (f128Mant x).toNat / 2 ^ 64 < 2 ^ 48 := by
    have hlt : (f128Mant x).toNat < 2 ^ 48 * 2 ^ 64 := (f128Mant x).isLt
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr hlt
  have hdm : (f128Mant x).toNat = (f128Mant x).toNat / 2 ^ 64 * 2 ^ 64 + (f128Mant x).toNat % 2 ^ 64 := by
    have := Nat.div_add_mod (f128Mant x).toNat (2 ^ 64); rw [Nat.mul_comm] at this; exact this.symm
  unfold f128IsInf
  simp only [Bool.and_eq_true, beq_iff_eq, BitVec.toNat_eq, hinf, h0]
  have h32767 : (0x7fff#15 : BitVec 15).toNat = 32767 := rfl
  have h0m : (0#112 : BitVec 112).toNat = 0 := rfl
  rw [h32767, h0m]
  constructor
  · rintro ⟨hlo0, hhi⟩
    have hdiv : ((f128Exp x).toNat * 2 ^ 48 + (f128Mant x).toNat / 2 ^ 64) / 2 ^ 48 = 32767 := by
      rw [hhi, Nat.mul_div_cancel _ (Nat.two_pow_pos 48)]
    have hmod : ((f128Exp x).toNat * 2 ^ 48 + (f128Mant x).toNat / 2 ^ 64) % 2 ^ 48 = 0 := by
      rw [hhi, Nat.mul_mod_left]
    rw [Nat.mul_comm _ (2 ^ 48), Nat.mul_add_div (Nat.two_pow_pos 48),
      Nat.div_eq_of_lt hmantHiLt, Nat.add_zero] at hdiv
    rw [Nat.mul_comm _ (2 ^ 48), Nat.mul_add_mod, Nat.mod_eq_of_lt hmantHiLt] at hmod
    exact ⟨hdiv, by rw [hdm, hmod, hlo0]⟩
  · rintro ⟨he, hm⟩
    rw [he, hm]; simp

/-- Zero guard (`b32`/`b33`/`b35`): `lo ||| absHi = 0` iff `f128IsZero x = true`. -/
private theorem zero_guard_iff (x : BitVec 128) :
    (x.extractLsb' 0 64 ||| (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) = 0#64) ↔
      f128IsZero x = true := by
  rcases f128_decomp x with ⟨_, _, _, _, _, _, _, _, habsNat⟩
  unfold f128IsZero
  rw [bv64_or_eq_zero_iff, beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_eq, BitVec.toNat_eq, habsNat,
    show (0#64 : BitVec 64).toNat = 0 from rfl,
    show (0#128 : BitVec 128).toNat = 0 from rfl,
    nat_mul_add_eq_zero_iff (Nat.two_pow_pos 64)]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

/-- Opposite-infinity test (`b21`): `((bLo ^^^ aLo) ||| ((bHi ^^^ aHi) ^^^ 0x8000000000000000)) = 0` iff `b = f128Neg a`. -/
private theorem opp_eq_iff (a b : BitVec 128) :
    ((b.extractLsb' 0 64 ^^^ a.extractLsb' 0 64) |||
      ((b.extractLsb' 64 64 ^^^ a.extractLsb' 64 64) ^^^ 0x8000000000000000#64) = 0#64) ↔
      b = f128Neg a := by
  rw [bv64_or_eq_zero_iff, bv64_xor_eq_zero_iff, bv64_xor_eq_zero_iff]
  have hNegHi : (f128Neg a).extractLsb' 64 64 = a.extractLsb' 64 64 ^^^ 0x8000000000000000#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold f128Neg; simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_append]
    have h1 : ¬ (64 + i < 64) := by omega
    have h2 : 64 + i - 64 = i := by omega
    simp [hi, h1, h2]
  have hNegLo : (f128Neg a).extractLsb' 0 64 = a.extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold f128Neg; simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_append]
    simp [hi]
  constructor
  · rintro ⟨hLo, hHi⟩
    have hHi' : b.extractLsb' 64 64 = a.extractLsb' 64 64 ^^^ 0x8000000000000000#64 := by
      have h1 := congrArg (· ^^^ a.extractLsb' 64 64) hHi
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.xor_comm] at h1
      exact h1
    rw [← (f128_decomp b).1, ← (f128_decomp (f128Neg a)).1, hNegHi, hNegLo, hLo, hHi']
  · rintro rfl
    rw [hNegLo, hNegHi]
    refine ⟨rfl, ?_⟩
    rw [BitVec.xor_comm (a.extractLsb' 64 64), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Magnitude ordering (`b2`): `absHiA < absHiB + (if loB ≤ loA then 0 else 1)` iff `|a| < |b|`. -/
private theorem mag_lt_iff (a b : BitVec 128) :
    let absHiA := a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64
    let absHiB := b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64
    let loA := a.extractLsb' 0 64
    let loB := b.extractLsb' 0 64
    (absHiA.toNat < absHiB.toNat + if loB ≤ loA then 0 else 1) ↔
      (f128Abs a).toNat < (f128Abs b).toNat := by
  have ha := (f128_decomp a).2.2.2.2.2.2.2.2
  have hb := (f128_decomp b).2.2.2.2.2.2.2.2
  rw [ha, hb, nat_lex_lt_iff (a.extractLsb' 0 64).isLt (b.extractLsb' 0 64).isLt]
  dsimp only
  by_cases hle : b.extractLsb' 0 64 ≤ a.extractLsb' 0 64
  · simp only [hle, ↓reduceIte, Nat.add_zero]
    rw [BitVec.le_def] at hle; omega
  · simp only [hle, ↓reduceIte]
    rw [BitVec.le_def] at hle; omega

/-- `bvClz v = n - 1 - Nat.log2 v.toNat` for every non-zero `v : BitVec n`. -/
private theorem bvClz_eq_sub_log2 {n : Nat} (v : BitVec n) (hv : v.toNat ≠ 0) :
    bvClz v = n - 1 - Nat.log2 v.toNat := by
  unfold bvClz
  have hgo : ∀ k ≤ n, (∀ j, k ≤ j → j < n → v.getLsbD j = false) →
      bvClz.go v k = n - 1 - Nat.log2 v.toNat := by
    intro k hk hhi
    induction k with
    | zero =>
      exfalso
      apply hv
      have h0 : v = BitVec.ofNat n 0 := BitVec.eq_of_getLsbD_eq fun i hi => by
        rw [hhi i (Nat.zero_le i) hi]; simp
      rw [h0]; simp
    | succ k ih =>
      simp only [bvClz.go]
      by_cases hbit : v.getLsbD k = true
      · simp only [hbit, ↓reduceIte]
        have hlog : Nat.log2 v.toNat = k := by
          apply Nat.le_antisymm
          · have hlt : v.toNat < 2 ^ (k + 1) := by
              have hlt' : ∀ j, k + 1 ≤ j → v.toNat.testBit j = false := by
                intro j hj
                by_cases hjn : j < n
                · exact hhi j hj hjn
                · exact Nat.testBit_lt_two_pow
                    (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
              have hmod : v.toNat = v.toNat % 2 ^ (k + 1) := by
                apply Nat.eq_of_testBit_eq; intro j
                rw [Nat.testBit_mod_two_pow]
                by_cases hj : j < k + 1
                · simp [hj]
                · simp [hj, hlt' j (by omega)]
              rw [hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
            exact Nat.lt_succ_iff.mp ((Nat.log2_lt hv).mpr hlt)
          · have hge : 2 ^ k ≤ v.toNat := by
              apply Classical.byContradiction; intro hlt
              have := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt)
              have hbit' : v.toNat.testBit k = true := hbit
              rw [hbit'] at this; cases this
            exact (Nat.le_log2 hv).mpr hge
        rw [hlog]
      · have hbitF : v.getLsbD k = false := by cases h : v.getLsbD k <;> simp_all
        simp only [hbitF, Bool.false_eq_true, ↓reduceIte]
        exact ih (by omega) fun j hj hjn => by
          by_cases hjk : j = k
          · subst hjk; exact hbitF
          · exact hhi j (by omega) hjn
  exact hgo n (Nat.le_refl n) (fun _ h1 h2 => absurd h1 (Nat.not_le_of_lt h2))

/-- 128-bit `clz` from two 64-bit halves: `127 - Nat.log2 (hi * 2^64 + lo)`. -/
private theorem clz128_eq_sub_log2 (hi lo : BitVec 64) (hne : hi.toNat * 2 ^ 64 + lo.toNat ≠ 0) :
    (if hi ≠ 0#64 then bvClz hi else bvClz lo + 64) = 127 - Nat.log2 (hi.toNat * 2 ^ 64 + lo.toNat) := by
  by_cases hhi : hi = 0#64
  · subst hhi
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    have hlo : lo.toNat ≠ 0 := by simpa using hne
    rw [bvClz_eq_sub_log2 lo hlo]
    have hlogLt : Nat.log2 lo.toNat < 64 := (Nat.log2_lt hlo).mpr lo.isLt
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add]
    omega
  · simp only [ne_eq, hhi, not_false_eq_true, ↓reduceIte]
    have hhiN : hi.toNat ≠ 0 := fun h => hhi (BitVec.eq_of_toNat_eq h)
    rw [bvClz_eq_sub_log2 hi hhiN]
    have hlog : Nat.log2 (hi.toNat * 2 ^ 64 + lo.toNat) = Nat.log2 hi.toNat + 64 := by
      have hge1 : 2 ^ Nat.log2 hi.toNat ≤ hi.toNat := Nat.log2_self_le hhiN
      have hlt1 : hi.toNat < 2 ^ (Nat.log2 hi.toNat + 1) := Nat.lt_log2_self
      have hloLt := lo.isLt
      apply Nat.le_antisymm
      · refine Nat.lt_succ_iff.mp ((Nat.log2_lt hne).mpr ?_)
        have hpow : 2 ^ (Nat.log2 hi.toNat + 64 + 1) = 2 ^ (Nat.log2 hi.toNat + 1) * 2 ^ 64 := by
          rw [← Nat.pow_add, Nat.add_right_comm]
        rw [hpow]
        have hmul : (hi.toNat + 1) * 2 ^ 64 ≤ 2 ^ (Nat.log2 hi.toNat + 1) * 2 ^ 64 :=
          Nat.mul_le_mul_right _ hlt1
        rw [Nat.add_mul, Nat.one_mul] at hmul
        generalize (2 : Nat) ^ 64 = p64 at hmul hloLt ⊢; omega
      · refine (Nat.le_log2 hne).mpr ?_
        rw [Nat.pow_add]
        have hmul : 2 ^ Nat.log2 hi.toNat * 2 ^ 64 ≤ hi.toNat * 2 ^ 64 :=
          Nat.mul_le_mul_right _ hge1
        generalize (2 : Nat) ^ 64 = p64 at hmul ⊢; omega
    have hlogLt : Nat.log2 hi.toNat < 64 := (Nat.log2_lt hhiN).mpr hi.isLt
    omega

/-- 128-bit left shift `(hi, lo) <<< s` (`1 ≤ s < 128`) as computed by `b15`/`b16`/`b25`. -/
private theorem shl128_pair (hi lo : BitVec 64) (s : Nat) (hs1 : 1 ≤ s) (hs2 : s < 128) :
    let s64 : Nat := s % 64
    let loShl := lo <<< s64
    let hiShl := hi <<< s64
    let carry := (lo >>> 1) >>> (63 - s64)
    let hi' := if 64 ≤ s then loShl else (hiShl ||| carry)
    let lo' := if 64 ≤ s then 0#64 else loShl
    hi'.toNat * 2 ^ 64 + lo'.toNat = ((hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ s) % 2 ^ 128 := by
  dsimp only
  have hpack : ∀ x y : BitVec 64, x.toNat * 2 ^ 64 + y.toNat = (x ++ y).toNat := by
    intro x y
    rw [BitVec.toNat_append, Nat.shiftLeft_eq]
    exact (nat_or_shiftLeft_eq_add y.isLt).symm
  have h128 : ((hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ s) % 2 ^ 128 = ((hi ++ lo) <<< s).toNat := by
    rw [hpack hi lo, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [hpack, h128]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi128
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft]
  by_cases h64 : 64 ≤ s
  · simp only [h64, ↓reduceIte]
    by_cases hi64 : i < 64
    · have hlt : i < s := by omega
      simp [hi64, hlt]
    · simp only [hi64, ↓reduceIte, BitVec.getLsbD_shiftLeft]
      have hmod : s % 64 = s - 64 := by omega
      rw [hmod]
      have hi64' : i - 64 < 64 := by omega
      have hi128' : i < 128 := by omega
      by_cases hlt : i < s
      · have hlt' : i - 64 < s - 64 := by omega
        simp [hi64', hi128', hlt, hlt']
      · have hlt' : ¬ (i - 64 < s - 64) := by omega
        have hlt64 : i - s < 64 := by omega
        have heq : i - 64 - (s - 64) = i - s := by omega
        simp [hi64', hi128', hlt, hlt', hlt64, heq]
  · simp only [h64, ↓reduceIte]
    have hmod : s % 64 = s := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hi128' : i < 128 := by omega
    by_cases hi64 : i < 64
    · simp only [hi64, ↓reduceIte, BitVec.getLsbD_shiftLeft]
      by_cases hlt : i < s
      · simp [hi128', hlt]
      · have hlt64 : i - s < 64 := by omega
        simp [hi128', hlt, hlt64]
    · simp only [hi64, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight]
      have hi64' : i - 64 < 64 := by omega
      have hnotLt : ¬ (i < s) := by omega
      by_cases hlt : i - 64 < s
      · have hlt64 : i - s < 64 := by omega
        have h4 : 1 + (63 - s + (i - 64)) = i - s := by omega
        simp [hi64', hi128', hnotLt, hlt, hlt64, h4]
      · have hge64 : ¬ (i - s < 64) := by omega
        have h2 : lo.getLsbD (1 + (63 - s + (i - 64))) = false :=
          BitVec.getLsbD_of_ge lo _ (by omega)
        have h3 : i - s - 64 = i - 64 - s := by omega
        simp [hi64', hi128', hnotLt, hlt, hge64, h2, h3]

/-- 128-bit logical right shift `(hi, lo) >>> s` (`1 ≤ s < 128`) as computed by `b6` and `b30`. -/
private theorem shr128_pair (hi lo : BitVec 64) (s : Nat) (hs1 : 1 ≤ s) (hs2 : s < 128) :
    let s64 : Nat := s % 64
    let hiShr := hi >>> s64
    let loShr := lo >>> s64
    let carry := (hi <<< 1) <<< (63 - s64)
    let hi' := if 64 ≤ s then 0#64 else hiShr
    let lo' := if 64 ≤ s then hiShr else (carry ||| loShr)
    hi'.toNat * 2 ^ 64 + lo'.toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ s := by
  dsimp only
  have hpack : ∀ x y : BitVec 64, x.toNat * 2 ^ 64 + y.toNat = (x ++ y).toNat := by
    intro x y
    rw [BitVec.toNat_append, Nat.shiftLeft_eq]
    exact (nat_or_shiftLeft_eq_add y.isLt).symm
  have h128 : (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ s = ((hi ++ lo) >>> s).toNat := by
    rw [hpack hi lo, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hpack, h128]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi128
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight]
  by_cases h64 : 64 ≤ s
  · simp only [h64, ↓reduceIte]
    have hmod : s % 64 = s - 64 := by omega
    rw [hmod]
    by_cases hi64 : i < 64
    · simp only [hi64, ↓reduceIte, BitVec.getLsbD_ushiftRight]
      have hge64 : ¬ (s + i < 64) := by omega
      have heq : s + i - 64 = s - 64 + i := by omega
      simp [hge64, heq]
    · have hge64 : ¬ (s + i < 64) := by omega
      have h1 : hi.getLsbD (s + i - 64) = false := BitVec.getLsbD_of_ge hi _ (by omega)
      simp [hi64, hge64, h1]
  · simp only [h64, ↓reduceIte]
    have hmod : s % 64 = s := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    by_cases hi64 : i < 64
    · simp only [hi64, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight]
      by_cases hlt : s + i < 64
      · have hnot : i < 63 - s ∨ i = 63 - s := by omega
        rcases hnot with h1 | h2
        · simp [hlt, h1]
        · subst h2; simp [hlt]
      · have hnotLt : ¬ (i < 63 - s) := by omega
        have hnotLt1 : ¬ (i - (63 - s) < 1) := by omega
        have hlt1 : i - (63 - s) < 64 := by omega
        have hlo0 : lo.getLsbD (s + i) = false := BitVec.getLsbD_of_ge lo _ (by omega)
        have heq : i - (63 - s) - 1 = s + i - 64 := by omega
        simp [hlt, hnotLt, hnotLt1, hlt1, hlo0, heq]
    · simp only [hi64, ↓reduceIte, BitVec.getLsbD_ushiftRight]
      have hge64 : ¬ (s + i < 64) := by omega
      have heq : s + i - 64 = s + (i - 64) := by omega
      simp [hge64, heq]

/-- Sticky test of `b6`: shifting `(hi, lo)` left by `128 - s` (`1 ≤ s ≤ 127`) is non-zero iff
    `(hi * 2^64 + lo) % 2^s ≠ 0`. -/
private theorem sticky_shl_ne_zero_iff (hi lo : BitVec 64) (s : Nat) (hs1 : 1 ≤ s) (hs2 : s ≤ 127) :
    let ns := (128 - s) % 64
    let loShl := lo <<< ns
    let hiShl := hi <<< ns
    let loCarry := (lo >>> 1) >>> ((s - 1) % 64)
    let hiOut := if 64 ≤ 128 - s then loShl else (hiShl ||| loCarry)
    let loOut := if 64 ≤ 128 - s then 0#64 else loShl
    ((loOut ||| hiOut) ≠ 0#64) ↔ (hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ s ≠ 0 := by
  dsimp only
  have h128s : 1 ≤ 128 - s ∧ 128 - s < 128 := by omega
  have hshl := shl128_pair hi lo (128 - s) h128s.1 h128s.2
  have hhiEq : (if 64 ≤ 128 - s then lo <<< ((128 - s) % 64)
        else hi <<< ((128 - s) % 64) ||| (lo >>> 1) >>> ((s - 1) % 64)) =
      (if 64 ≤ 128 - s then lo <<< ((128 - s) % 64)
        else hi <<< ((128 - s) % 64) ||| (lo >>> 1) >>> (63 - (128 - s) % 64)) := by
    by_cases h64 : 64 ≤ 128 - s
    · simp [h64]
    · simp only [h64, ↓reduceIte]
      have hmod1 : (128 - s) % 64 = 128 - s := Nat.mod_eq_of_lt (by omega)
      have hmod2 : (s - 1) % 64 = s - 65 := by omega
      have hsub : 63 - (128 - s) % 64 = (s - 1) % 64 := by rw [hmod1, hmod2]; omega
      rw [hsub]
  rw [hhiEq]
  generalize hHi' : (if 64 ≤ 128 - s then lo <<< ((128 - s) % 64)
      else hi <<< ((128 - s) % 64) ||| (lo >>> 1) >>> (63 - (128 - s) % 64)) = hi' at hshl ⊢
  generalize hLo' : (if 64 ≤ 128 - s then 0#64 else lo <<< ((128 - s) % 64)) = lo' at hshl ⊢
  have horNe : (lo' ||| hi' ≠ 0#64) ↔ hi'.toNat * 2 ^ 64 + lo'.toNat ≠ 0 := by
    rw [ne_eq, bv64_or_eq_zero_iff, BitVec.toNat_eq, BitVec.toNat_eq,
      show (0#64 : BitVec 64).toNat = 0 from rfl,
      ne_eq, nat_mul_add_eq_zero_iff (Nat.two_pow_pos 64)]
    exact ⟨fun h ⟨h1, h2⟩ => h ⟨h2, h1⟩, fun h ⟨h1, h2⟩ => h ⟨h2, h1⟩⟩
  rw [horNe]
  dsimp only at hshl
  rw [hHi', hLo'] at hshl
  rw [hshl]
  have hmod : ((hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ (128 - s)) % 2 ^ 128 =
      ((hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ s) * 2 ^ (128 - s) := by
    have hpow : (2 : Nat) ^ 128 = 2 ^ s * 2 ^ (128 - s) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, Nat.mul_mod_mul_right]
  rw [hmod]
  have hp : 2 ^ (128 - s) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  exact ⟨fun h hm => h (by rw [hm, Nat.zero_mul]), fun h hm => h ((Nat.mul_eq_zero.mp hm).resolve_right hp)⟩


/-! ## 6. Machine Proof of `add_f128` on ProofLib V5 (`MidProg`) -/

private theorem cst16Zero_bytes_eq :
    cst16ZeroCanonAtom.bytes = AsmCore.leBytes128 0#128 := by decide

private theorem cst16Qnan_bytes_eq :
    cst16QnanCanonAtom.bytes = AsmCore.leBytes128 f128DefaultQNaN := by decide

private def addf128EnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s =>
    if s == 0 then pl.atomAddr cst16ZeroCanonId
    else if s == 1 then pl.atomAddr cst16QnanCanonId
    else pl.atomAddr addf128CanonId
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False
  callConvs := addf128_ccTable

private def addf128MidProg : MidProg :=
  MidProg.add MidProg.empty 2 { fn := addf128_l2, cc := 0 }

private def addf128RoRes (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr cst16ZeroCanonId) .discarded (AsmCore.leBytes128 0#128) ∗
  ptsTo (pl.atomAddr cst16QnanCanonId) .discarded (AsmCore.leBytes128 f128DefaultQNaN)

private def addf128BaseRes (pl : LinkPlacement) (ab : AllocaId → BitVec 64) : SepProp :=
  addf128RoRes pl ∗ midAllocaRes arm64V4Arch.logic addf128_l2.allocas ab

private abbrev addf128MidCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) : MidBlockCtx arm64V4Arch .erased where
  prog := addf128MidProg
  ext := addf128EnvCtx pl
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := addf128_l2
  ab := ab
  post := fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic addf128_l2.allocas ab ∗
      (addf128V4Spec 0).post [.v128 a, .v128 b] rets)

private def addf128AfterB0Res (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (a b : BitVec 128) : SepProp :=
  addf128RoRes pl ∗
  ⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗
  ptsToUninit (ab 0) 96 ∗
  ptsTo (ab 0 + 96#64) .full (AsmCore.leBytes128 b) ∗
  ptsTo (ab 0 + 112#64) .full (AsmCore.leBytes128 a)

private theorem addf128AfterB0Res_reclaim (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (a b : BitVec 128) :
    addf128AfterB0Res pl ab a b ⊢ |==> midAllocaRes arm64V4Arch.logic addf128_l2.allocas ab := by
  unfold addf128AfterB0Res
  refine Entails.trans (sepConj_elim_right _ _) ?_
  prog_reclaim

private theorem addf128_finish_post_of_reclaim (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b r : BitVec 128) (P : SepProp)
    (hRec : P ⊢ |==> midAllocaRes arm64V4Arch.logic addf128_l2.allocas ab)
    (hRes : F128ResultEq (f128Add a b) r) :
    P ⊢ (addf128MidCtx onExit pl ab a b).post [.v128 r] := by
  dsimp only [addf128MidCtx, addf128V4Spec]
  refine Entails.trans hRec ?_
  refine Entails.trans (by sep_perm : (|==> midAllocaRes arm64V4Arch.logic addf128_l2.allocas ab) ⊢
    (|==> midAllocaRes arm64V4Arch.logic addf128_l2.allocas ab) ∗ emp) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (pure_intro hRes)) ?_
  exact bupd_frame_r _ _

/-- Helper: combine two adjacent 64-bit `ptsTo` chunks into a 128-bit `ptsTo` before a `.w128` load. -/
private theorem ptsTo_u64_pair_to_u128 (addr : BitVec 64) (lo hi : BitVec 64) :
    (ptsTo addr .full (AsmCore.leBytes64 lo) ∗
      ptsTo (addr + 8#64) .full (AsmCore.leBytes64 hi)) ⊢
    ptsTo addr .full (AsmCore.leBytes128 (hi ++ lo)) := by
  rw [leBytes128_append64 hi lo, ptsTo_append (by simp [leBytes64])]
  have hlen : BitVec.ofNat 64 (AsmCore.leBytes64 lo).length = 8#64 := by simp [leBytes64]
  rw [hlen]
  exact Entails.rfl

/-- Helper: split `ptsTo addr .full (leBytes128 v)` into two adjacent 64-bit `ptsTo` chunks. -/
private theorem ptsTo_u128_to_u64_pair (addr : BitVec 64) (v : BitVec 128) :
    ptsTo addr .full (AsmCore.leBytes128 v) ⊢
    (ptsTo addr .full (AsmCore.leBytes64 (v.extractLsb' 0 64)) ∗
      ptsTo (addr + 8#64) .full (AsmCore.leBytes64 (v.extractLsb' 64 64))) := by
  rw [AtomSep.Pure.leBytes128_eq_append_leBytes64 v, ptsTo_append (by simp [leBytes64])]
  have hlen : BitVec.ofNat 64 (AsmCore.leBytes64 (v.extractLsb' 0 64)).length = 8#64 := by simp [leBytes64]
  rw [hlen]
  exact Entails.rfl

private theorem wpBlk_b12 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b r : BitVec 128) (P : SepProp)
    (hRec : P ⊢ |==> midAllocaRes arm64V4Arch.logic addf128_l2.allocas ab)
    (hRes : F128ResultEq (f128Add a b) r) :
    P ⊢ (addf128MidCtx onExit pl ab a b).wpBlk 12 [.v128 r] := by
  prog_steps_block
  rw [BitVec.or_self]
  exact addf128_finish_post_of_reclaim onExit pl ab a b r P hRec hRes

private theorem wpBlk_b23 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b r : BitVec 128) (P : SepProp)
    (hRec : P ⊢ |==> midAllocaRes arm64V4Arch.logic addf128_l2.allocas ab)
    (hRes : F128ResultEq (f128Add a b) r) :
    P ⊢ (addf128MidCtx onExit pl ab a b).wpBlk 23 [.v128 r] := by
  prog_steps_block
  rw [BitVec.or_self, BitVec.or_self]
  exact addf128_finish_post_of_reclaim onExit pl ab a b r P hRec hRes

/-- Helper: fuse two adjacent `.w64` `Val.encodeLE` stores into one 128-bit `ptsTo`. -/
private theorem ptsTo_encodeLE_u64_pair_to_u128 {addr addr8 : BitVec 64} {lo hi : BitVec 64} {R : SepProp}
    (hOff : addr + 8#64 = addr8) :
    (ptsTo addr8 .full (Val.encodeLE .w64 (.int .w64 hi)) ∗
      ptsTo addr .full (Val.encodeLE .w64 (.int .w64 lo)) ∗ R) ⊢
    (ptsTo addr .full (AsmCore.leBytes128 (hi ++ lo)) ∗ R) := by
  subst hOff
  have h1 : Val.encodeLE .w64 (.int .w64 hi) = AsmCore.leBytes64 hi := rfl
  have h2 : Val.encodeLE .w64 (.int .w64 lo) = AsmCore.leBytes64 lo := rfl
  rw [h1, h2]
  refine Entails.trans (by sep_perm) (sepConj_mono (ptsTo_u64_pair_to_u128 addr lo hi) Entails.rfl)

private theorem wpBlk_b27 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (sOut : Bool) (signMask : BitVec 64)
    (hSign : signMask = if sOut then 0x8000000000000000#64 else 0#64)
    (hRes : F128ResultEq (f128Add a b)
      (BitVec.ofNat 128 ((if sOut then 1 else 0) * 2 ^ 127 + 0x7fff * 2 ^ 112))) :
    addf128AfterB0Res pl ab a b ⊢ (addf128MidCtx onExit pl ab a b).wpBlk 27 [.int .w64 signMask] := by
  unfold addf128AfterB0Res
  prog_alloca_split (ab 0) into [48, 8, 8, 32]
  prog_steps_block
  refine Entails.trans (ptsTo_encodeLE_u64_pair_to_u128 (by bv_omega)) ?_
  prog_steps_block
  rw [BitVec.or_self]
  refine addf128_finish_post_of_reclaim onExit pl ab a b _ _ ?_ ?_
  · refine Entails.trans (sepConj_mono Entails.rfl (sepConj_elim_right _ _)) ?_
    prog_reclaim
  · have hEq : (signMask ||| 0x7fff000000000000#64) ++ 0#64 =
        BitVec.ofNat 128 ((if sOut then 1 else 0) * 2 ^ 127 + 0x7fff * 2 ^ 112) := by
      subst hSign; cases sOut <;> decide
    rw [hEq]; exact hRes

private theorem bv64_bit6_ne_zero (k : Nat) (hk : k < 128) :
    (BitVec.ofNat 64 k &&& 64#64 != 0#64) = decide (64 ≤ k) := by
  have hGet : ∀ i, i < 64 → (BitVec.ofNat 64 k &&& 64#64).getLsbD i =
      if i = 6 then decide (64 ≤ k) else false := by
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
    by_cases hi6 : i = 6
    · subst hi6
      have h64 : (64#64 : BitVec 64).getLsbD 6 = true := by decide
      rw [h64, Bool.and_true]
      simp only [↓reduceIte, show (6 : Nat) < 64 by decide, decide_true, Bool.true_and]
      rw [Nat.testBit_eq_decide_div_mod_eq, show (2 : Nat) ^ 6 = 64 from rfl]
      by_cases h : 64 ≤ k <;> simp [h] <;> omega
    · have h64 : (64#64 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]; simp only [hi, decide_true, Bool.true_and]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        by_cases hlt : i < 6
        · have : 64 / 2 ^ i = 2 ^ (6 - i) := by
            have h1 : (64 : Nat) = 2 ^ (6 - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
            rw [h1, Nat.mul_div_cancel _ (Nat.two_pow_pos i)]
          rw [this, show 2 ^ (6 - i) = 2 ^ (5 - i) * 2 by rw [← Nat.pow_succ]; congr 1; omega]
          simp
        · have hge7 : 7 ≤ i := by omega
          have : 64 < 2 ^ i := by
            have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) hge7
            have h2 : (64 : Nat) < 2 ^ 7 := by decide
            omega
          rw [Nat.div_eq_of_lt this]; simp
      rw [h64, Bool.and_false]; simp [hi6]
  by_cases h : 64 ≤ k
  · simp only [h, decide_true, bne_iff_ne, ne_eq]
    intro heq
    have := congrArg (fun x => x.getLsbD 6) heq
    rw [hGet 6 (by decide)] at this; simp [h] at this
  · simp only [h, decide_false, bne_eq_false_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hGet i hi]; simp [h]

private theorem add128_u64_carry (hi lo d : BitVec 64) :
    ((if (!evalOvfPred OvfPred.addU .w64 lo d) = true then hi else hi + 1#64) ++ (lo + d)) =
      (hi ++ lo) + d.zeroExtend 128 := by
  have hOvf : evalOvfPred OvfPred.addU .w64 lo d = decide (2 ^ 64 ≤ lo.toNat + d.toNat) := by
    simp [evalOvfPred, W.bits]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, nat_or_shiftLeft_eq_add (lo + d).isLt,
    BitVec.toNat_add (hi ++ lo), BitVec.toNat_append, Nat.shiftLeft_eq, nat_or_shiftLeft_eq_add lo.isLt,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans d.isLt (by decide : 2 ^ 64 < 2 ^ 128)), hOvf]
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
  by_cases hc : 2 ^ 64 ≤ lo.toNat + d.toNat
  · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlo : (lo.toNat + d.toNat) % 2 ^ 64 = lo.toNat + d.toNat - 2 ^ 64 := by
      have := lo.isLt; have := d.isLt; omega
    rw [hlo]
    by_cases hh : hi.toNat + 1 < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hh, Nat.add_mul, Nat.one_mul]
      have hlt : hi.toNat * 2 ^ 64 + lo.toNat + d.toNat < 2 ^ 128 := by
        rw [h128]; have := lo.isLt; have := d.isLt
        have hmul : (hi.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    · have hmax : hi.toNat = 2 ^ 64 - 1 := by have := hi.isLt; omega
      rw [hmax, show (2 ^ 64 - 1 + 1) % 2 ^ 64 = 0 by decide, Nat.zero_mul, Nat.zero_add]
      have hge : (2 ^ 64 - 1) * 2 ^ 64 + lo.toNat + d.toNat = 2 ^ (64 + 64) + (lo.toNat + d.toNat - 2 ^ 64) := by
        rw [show (64 : Nat) + 64 = 128 from rfl, h128, Nat.sub_mul, Nat.one_mul]; omega
      rw [hge, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := lo.isLt; have := d.isLt; omega)]
  · simp only [hc, decide_false, Bool.not_false, ↓reduceIte, BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega : lo.toNat + d.toNat < 2 ^ 64)]
    have hlt : hi.toNat * 2 ^ 64 + lo.toNat + d.toNat < 2 ^ 128 := by
      rw [h128]
      have hmul : (hi.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ (by have := hi.isLt; omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    rw [Nat.mod_eq_of_lt hlt]; omega

private theorem wpBlk_b30 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (sOut : Bool) (resSig : Nat) (resExp : Int)
    (exp64 signMask sigHi sigLo : BitVec 64)
    (hExpLo : -111 ≤ resExp) (hExpLe0 : resExp ≤ 0)
    (hExpVal : exp64.extractLsb' 0 32 = BitVec.ofInt 32 resExp)
    (hSign : signMask = if sOut then 0x8000000000000000#64 else 0#64)
    (hSig : sigHi.toNat * 2 ^ 64 + sigLo.toNat = resSig)
    (hSigHi : resSig < 2 ^ 116)
    (hRes : F128ResultEq (f128Add a b) (hwPackF128 sOut resSig resExp)) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 30
        [.int .w64 exp64, .int .w64 signMask, .int .w64 sigHi, .int .w64 sigLo] := by
  unfold addf128AfterB0Res
  prog_alloca_split (ab 0) into [64, 8, 8, 16]
  prog_steps_block
  refine Entails.trans (ptsTo_encodeLE_u64_pair_to_u128 (by bv_omega)) ?_
  prog_steps_block
  rw [BitVec.or_self]
  refine addf128_finish_post_of_reclaim onExit pl ab a b _ _ ?_ ?_
  · refine Entails.trans (sepConj_mono Entails.rfl (sepConj_elim_right _ _)) ?_
    prog_reclaim
  · let k : Nat := (4 - resExp).toNat
    have hk4 : 4 ≤ k := by dsimp only [k]; omega
    have hk115 : k ≤ 115 := by dsimp only [k]; omega
    have hTrunc : BitVec.truncate 32 exp64 = BitVec.ofInt 32 resExp := hExpVal
    have hExpToNat : (BitVec.ofInt 32 resExp).toNat = if resExp = 0 then 0 else 2 ^ 32 - (-resExp).toNat := by
      rw [BitVec.toNat_ofInt]
      by_cases h0 : resExp = 0
      · subst h0; decide
      · simp only [h0, ↓reduceIte]
        have h1 : resExp % ((2 ^ 32 : Nat) : Int) = resExp + ((2 ^ 32 : Nat) : Int) := by omega
        rw [h1]; omega
    have hSub4 : BitVec.zeroExtend 64 (4#32 - BitVec.truncate 32 exp64) = BitVec.ofNat 64 k := by
      rw [hTrunc]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub, hExpToNat]
      simp only [BitVec.toNat_ofNat]
      dsimp only [k]
      by_cases h0 : resExp = 0 <;> simp [h0] <;> omega
    have hSub5 : (BitVec.zeroExtend 64 (BitVec.truncate 32 exp64 - 5#32)).toNat % 64 = 63 - k % 64 := by
      rw [hTrunc, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub, hExpToNat]
      simp only [BitVec.toNat_ofNat]
      dsimp only [k]
      by_cases h0 : resExp = 0 <;> simp [h0] <;> omega
    have hBit6 := bv64_bit6_ne_zero k (by omega)
    rw [hSub4, hSub5, hBit6]
    have hKMod : (BitVec.ofNat 64 k).toNat % 64 = k % 64 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    rw [hKMod]
    have hShr := shr128_pair sigHi sigLo k (by omega) (by omega)
    dsimp only at hShr
    rw [hSig] at hShr
    let hi' : BitVec 64 := if decide (64 ≤ k) = true then 0#64 else sigHi >>> (k % 64)
    let lo' : BitVec 64 := if decide (64 ≤ k) = true then sigHi >>> (k % 64)
        else (sigHi <<< 1) <<< (63 - k % 64) ||| sigLo >>> (k % 64)
    have hShrEq : hi'.toNat * 2 ^ 64 + lo'.toNat = resSig / 2 ^ k := by
      dsimp only [hi', lo']
      by_cases h : 64 ≤ k <;> simp [h] at hShr ⊢ <;> exact hShr
    have hPack : (hi' ||| signMask) ++ lo' = hwPackF128 sOut resSig resExp := by
      have hDivLt : resSig / 2 ^ k < 2 ^ 112 := by
        refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr ?_
        have h1 : (2 : Nat) ^ 116 = 2 ^ 112 * 2 ^ 4 := by rw [← Nat.pow_add]
        have h2 : (2 : Nat) ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk4
        have h3 : 2 ^ 112 * 2 ^ 4 ≤ 2 ^ 112 * 2 ^ k := Nat.mul_le_mul_left _ h2
        omega
      have hHiLt : hi'.toNat < 2 ^ 48 := by
        have h1 : (2 : Nat) ^ 112 = 2 ^ 48 * 2 ^ 64 := by rw [← Nat.pow_add]
        omega
      have hHiOr : (hi' ||| signMask).toNat = (if sOut then 2 ^ 63 else 0) + hi'.toNat := by
        rw [hSign]
        cases sOut
        · simp
        · simp only [↓reduceIte]
          have h1 : (0x8000000000000000#64 : BitVec 64).toNat = 1 * 2 ^ 63 := by decide
          rw [BitVec.toNat_or, h1, Nat.or_comm]
          have hlt63 : hi'.toNat < 2 ^ 63 := by
            have : (2 : Nat) ^ 48 < 2 ^ 63 := by decide
            omega
          rw [nat_or_shiftLeft_eq_add hlt63, Nat.one_mul]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_append, Nat.shiftLeft_eq, nat_or_shiftLeft_eq_add lo'.isLt, hHiOr]
      unfold hwPackF128
      have hNotGt : ¬ (32767 ≤ resExp) := by omega
      simp only [hNotGt, hExpLe0, ↓reduceIte]
      have h127 : (2 : Nat) ^ 127 = 2 ^ 63 * 2 ^ 64 := by rw [← Nat.pow_add]
      have hSumEq : ((if sOut then 2 ^ 63 else 0) + hi'.toNat) * 2 ^ 64 + lo'.toNat =
          (if sOut then 1 else 0) * 2 ^ 127 + resSig / 2 ^ k := by
        rw [Nat.add_mul, Nat.add_assoc, hShrEq]
        cases sOut <;> simp [h127]
      rw [hSumEq]
      have hMod : (BitVec.ofNat 128 (resSig / 2 ^ (4 - resExp).toNat)).toNat = resSig / 2 ^ k := by
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (Nat.lt_trans hDivLt (by decide : 2 ^ 112 < 2 ^ 128))
      cases sOut
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add, BitVec.zero_or, hMod]
      · simp only [↓reduceIte, Nat.one_mul, BitVec.toNat_or, hMod]
        have hS127 : (1#128 <<< 127 : BitVec 128).toNat = 1 * 2 ^ 127 := by decide
        rw [hS127]
        have hlt127 : resSig / 2 ^ k < 2 ^ 127 := Nat.lt_trans hDivLt (by decide)
        rw [nat_or_shiftLeft_eq_add hlt127, Nat.one_mul]
    change F128ResultEq (f128Add a b) ((hi' ||| signMask) ++ lo')
    rw [hPack]
    exact hRes

private theorem b29_pack_eq_hwPackF128
    (sOut : Bool) (resSig : Nat) (resExp : Int)
    (exp64 signMask sigHi sigLo : BitVec 64)
    (hExpGe1 : 1 ≤ resExp) (hExpLeMax : resExp ≤ 32766)
    (hExpVal : exp64.extractLsb' 0 32 = BitVec.ofInt 32 resExp)
    (hSign : signMask = if sOut then 0x8000000000000000#64 else 0#64)
    (hSig : sigHi.toNat * 2 ^ 64 + sigLo.toNat = resSig)
    (hSigLo : 2 ^ 115 ≤ resSig) (hSigHi : resSig < 2 ^ 116) :
    let qLo : BitVec 64 := sigLo >>> 3 ||| sigHi <<< 61
    let rgs : BitVec 64 := sigLo &&& 7#64
    let gt4 : BitVec 64 := BitVec.zeroExtend 64 (if rgs.ule 4#64 = true then 0#32 else 1#32)
    let lo1 : BitVec 64 := qLo + gt4
    let hi0 : BitVec 64 := bvInsertBits 48 16 (sigHi >>> 3) exp64 ||| signMask
    let hi1 : BitVec 64 := if (!evalOvfPred OvfPred.addU .w64 qLo gt4) = true then hi0 else hi0 + 1#64
    let tieOdd : BitVec 64 := BitVec.zeroExtend 64 ((if (rgs != 4#64) = true then 0#32 else 1#32) &&& BitVec.truncate 32 lo1)
    ((if (!evalOvfPred OvfPred.addU .w64 tieOdd lo1) = true then hi1 else hi1 + 1#64) ++ (tieOdd + lo1)) =
      hwPackF128 sOut resSig resExp := by
  intro qLo rgs gt4 lo1 hi0 hi1 tieOdd
  have hStep2 : ((if (!evalOvfPred OvfPred.addU .w64 tieOdd lo1) = true then hi1 else hi1 + 1#64) ++ (tieOdd + lo1)) =
      (hi1 ++ lo1) + tieOdd.zeroExtend 128 := by
    have hcomm : tieOdd + lo1 = lo1 + tieOdd := BitVec.add_comm _ _
    have hovf : evalOvfPred OvfPred.addU .w64 tieOdd lo1 = evalOvfPred OvfPred.addU .w64 lo1 tieOdd := by
      simp [evalOvfPred, Nat.add_comm]
    rw [hcomm, hovf]
    exact add128_u64_carry hi1 lo1 tieOdd
  have hStep1 : hi1 ++ lo1 = (hi0 ++ qLo) + gt4.zeroExtend 128 := add128_u64_carry hi0 qLo gt4
  rw [hStep2, hStep1]
  have hShr3 := shr128_pair sigHi sigLo 3 (by decide) (by decide)
  dsimp only at hShr3
  simp only [show ¬ (64 ≤ 3) by decide, ↓reduceIte, show 3 % 64 = 3 from rfl,
    show 63 - 3 = 60 from rfl, hSig] at hShr3
  have hQLoEq : qLo = (sigHi <<< 1) <<< 60 ||| sigLo >>> 3 := by
    dsimp only [qLo]; rw [BitVec.or_comm]
    apply congrArg (· ||| sigLo >>> 3)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft]
    by_cases h61 : i < 61
    · by_cases h60 : i < 60
      · simp [hi, h61, h60]
      · have h0 : i - 60 = 0 := by omega
        simp [hi, h61, h60, h0]
    · have h60 : ¬ (i < 60) := by omega
      have hlt64 : i - 60 < 64 := by omega
      have hge1 : ¬ (i - 60 < 1) := by omega
      have heq : i - 60 - 1 = i - 61 := by omega
      simp [hi, h61, h60, hlt64, hge1, heq]
  have hQPair : (sigHi >>> 3).toNat * 2 ^ 64 + qLo.toNat = resSig / 8 := by
    rw [hQLoEq]; exact hShr3
  have hSigHiBounds : 2 ^ 51 ≤ sigHi.toNat ∧ sigHi.toNat < 2 ^ 52 := by
    have h115 : (2 : Nat) ^ 115 = 2 ^ 51 * 2 ^ 64 := by rw [← Nat.pow_add]
    have h116 : (2 : Nat) ^ 116 = 2 ^ 52 * 2 ^ 64 := by rw [← Nat.pow_add]
    have := sigLo.isLt; omega
  have hQHiBounds : 2 ^ 48 ≤ (sigHi >>> 3).toNat ∧ (sigHi >>> 3).toNat < 2 ^ 49 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have h51 : (2 : Nat) ^ 51 = 2 ^ 48 * 2 ^ 3 := by rw [← Nat.pow_add]
    have h52 : (2 : Nat) ^ 52 = 2 ^ 49 * 2 ^ 3 := by rw [← Nat.pow_add]
    omega
  have hExpLow16 : ∀ j, j < 16 → exp64.getLsbD j = (BitVec.ofNat 16 resExp.toNat).getLsbD j := by
    intro j hj
    have h1 : exp64.getLsbD j = (exp64.extractLsb' 0 32).getLsbD j := by
      rw [BitVec.getLsbD_extractLsb']; simp [show j < 32 by omega]
    have hOfInt : BitVec.ofInt 32 resExp = BitVec.ofNat 32 resExp.toNat := by
      rw [show resExp = (resExp.toNat : Int) by omega]; rfl
    rw [h1, hExpVal, hOfInt, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simp [hj, show j < 32 by omega]
  have hHi0Nat : hi0.toNat = (if sOut then 2 ^ 63 else 0) + resExp.toNat * 2 ^ 48 + ((sigHi >>> 3).toNat - 2 ^ 48) := by
    have hSubLt : (sigHi >>> 3).toNat - 2 ^ 48 < 2 ^ 48 := by
      have : (2 : Nat) ^ 49 = 2 ^ 48 + 2 ^ 48 := by rw [Nat.pow_succ, Nat.mul_two]
      omega
    have hIns : bvInsertBits 48 16 (sigHi >>> 3) exp64 =
        BitVec.ofNat 64 (resExp.toNat * 2 ^ 48 + ((sigHi >>> 3).toNat - 2 ^ 48)) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi64
      rw [bvInsertBits_getLsbD 48 16 _ _ hi64, BitVec.getLsbD_ofNat]
      simp only [hi64, decide_true, Bool.true_and]
      rw [← nat_or_shiftLeft_eq_add hSubLt, Nat.testBit_or, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      by_cases h48 : 48 ≤ i
      · have hhi : 48 ≤ i ∧ i < 48 + 16 := ⟨h48, by omega⟩
        simp only [hhi, and_self, ↓reduceIte, decide_true, Bool.true_and]
        have hZero : ((sigHi >>> 3).toNat - 2 ^ 48).testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hSubLt (Nat.pow_le_pow_right (by decide : 0 < 2) h48))
        rw [hZero, Bool.or_false, hExpLow16 (i - 48) (by omega), BitVec.getLsbD_ofNat]
        simp [show i - 48 < 16 by omega]
      · simp only [h48, false_and, ↓reduceIte, decide_false, Bool.false_and, Bool.false_or]
        have hEqBit : (sigHi >>> 3).toNat.testBit i = ((sigHi >>> 3).toNat - 2 ^ 48).testBit i := by
          have hdecomp : (sigHi >>> 3).toNat = 1 * 2 ^ 48 ||| ((sigHi >>> 3).toNat - 2 ^ 48) := by
            rw [nat_or_shiftLeft_eq_add hSubLt]; omega
          have hStep : (1 * 2 ^ 48 ||| ((sigHi >>> 3).toNat - 2 ^ 48)).testBit i =
              ((sigHi >>> 3).toNat - 2 ^ 48).testBit i := by
            rw [Nat.testBit_or, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
            simp [show ¬ (48 ≤ i) by omega]
          exact Eq.trans (congrArg (·.testBit i) hdecomp) hStep
        rw [BitVec.getLsbD_eq_getElem hi64, BitVec.getElem_eq_testBit_toNat, hEqBit]
    dsimp only [hi0]
    rw [hIns, hSign]
    have hInsLt : resExp.toNat * 2 ^ 48 + ((sigHi >>> 3).toNat - 2 ^ 48) < 2 ^ 63 := by
      have h1 : (2 : Nat) ^ 63 = 32768 * 2 ^ 48 := by decide
      have h2 : resExp.toNat ≤ 32766 := by omega
      have h3 : resExp.toNat * 2 ^ 48 ≤ 32766 * 2 ^ 48 := Nat.mul_le_mul_right _ h2
      omega
    cases sOut
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.or_zero, BitVec.toNat_ofNat, Nat.zero_add]
      exact Nat.mod_eq_of_lt (Nat.lt_trans hInsLt (by decide : 2 ^ 63 < 2 ^ 64))
    · simp only [↓reduceIte, BitVec.toNat_or, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (Nat.lt_trans hInsLt (by decide : 2 ^ 63 < 2 ^ 64))]
      have h1 : (0x8000000000000000 : Nat) % 2 ^ 64 = 1 * 2 ^ 63 := by decide
      rw [h1, Nat.or_comm, nat_or_shiftLeft_eq_add hInsLt, Nat.one_mul, Nat.add_assoc]
  have hBaseNat : (hi0 ++ qLo).toNat =
      (if sOut then 1 else 0) * 2 ^ 127 + resExp.toNat * 2 ^ 112 + (resSig / 8 - 2 ^ 112) := by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq, nat_or_shiftLeft_eq_add qLo.isLt, hHi0Nat]
    have h127 : (2 : Nat) ^ 127 = 2 ^ 63 * 2 ^ 64 := by rw [← Nat.pow_add]
    have h112 : (2 : Nat) ^ 112 = 2 ^ 48 * 2 ^ 64 := by rw [← Nat.pow_add]
    have hMant : ((sigHi >>> 3).toNat - 2 ^ 48) * 2 ^ 64 + qLo.toNat = resSig / 8 - 2 ^ 112 := by
      rw [Nat.sub_mul, ← h112]; omega
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc, hMant, Nat.mul_assoc, ← h112]
    cases sOut <;> simp [h127]
  have hRgsNat : rgs.toNat = resSig % 8 := by
    dsimp only [rgs]
    rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      nat_and_pow2_sub1, ← hSig]
    have h64 : (2 : Nat) ^ 64 = 2 ^ 61 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
    rw [h64, ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
  have hRoundNat : gt4.toNat + tieOdd.toNat =
      if resSig % 8 > 4 ∨ (resSig % 8 = 4 ∧ (resSig / 8) % 2 = 1) then 1 else 0 := by
    have hQMod2 : qLo.toNat % 2 = (resSig / 8) % 2 := by
      rw [← hQPair, show (2 : Nat) ^ 64 = 2 ^ 63 * 2 from Nat.pow_succ 2 63,
        ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
    have hUle : rgs.ule 4#64 = decide (resSig % 8 ≤ 4) := by
      simp [BitVec.ule, hRgsNat]
    have hNe4 : (rgs != 4#64) = decide (resSig % 8 ≠ 4) := by
      by_cases h4 : resSig % 8 = 4
      · simp only [h4, ne_eq, not_true_eq_false, decide_false, bne_eq_false_iff_eq]
        apply BitVec.eq_of_toNat_eq; rw [hRgsNat, h4]; rfl
      · simp only [h4, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
        intro heq; apply h4; have := congrArg BitVec.toNat heq; rw [hRgsNat] at this; exact this
    have hGt4 : gt4.toNat = if 4 < resSig % 8 then 1 else 0 := by
      dsimp only [gt4]; rw [hUle]
      by_cases h : resSig % 8 ≤ 4 <;> simp [h, show ¬ (4 < resSig % 8) ↔ resSig % 8 ≤ 4 by omega]
    have hTie : tieOdd.toNat = if resSig % 8 = 4 ∧ (resSig / 8) % 2 = 1 then 1 else 0 := by
      dsimp only [tieOdd]; rw [hNe4]
      by_cases h4 : resSig % 8 = 4
      · simp only [h4, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, true_and]
        have hGt0 : gt4 = 0#64 := by apply BitVec.eq_of_toNat_eq; rw [hGt4]; simp [h4]
        have hLo1Eq : lo1 = qLo := by dsimp only [lo1]; rw [hGt0, BitVec.add_zero]
        rw [hLo1Eq, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
          Nat.and_comm, nat_and_pow2_sub1, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
        have hMod2 : (qLo.toNat % 2 ^ 32) % 2 = qLo.toNat % 2 := by
          have : (2 : Nat) ^ 32 = 2 ^ 31 * 2 := Nat.pow_succ 2 31
          rw [this, Nat.mod_mul_left_mod]
        rw [show (2 : Nat) ^ 1 = 2 from rfl, hMod2, hQMod2]
        have h2 : (resSig / 8) % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [Nat.mod_eq_of_lt (by omega : (resSig / 8) % 2 < 2 ^ 64)]
        by_cases ho : (resSig / 8) % 2 = 1 <;> simp [ho] <;> omega
      · simp [h4]
    rw [hGt4, hTie]
    by_cases hgt : 4 < resSig % 8
    · have hne : resSig % 8 ≠ 4 := by omega
      simp [hgt, hne]
    · by_cases h4 : resSig % 8 = 4 <;> simp [hgt, h4]
  have hGtZ : (gt4.zeroExtend 128).toNat = gt4.toNat := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans gt4.isLt (by decide : 2 ^ 64 < 2 ^ 128))
  have hTieZ : (tieOdd.zeroExtend 128).toNat = tieOdd.toNat := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans tieOdd.isLt (by decide : 2 ^ 64 < 2 ^ 128))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, hBaseNat, hGtZ, hTieZ]
  unfold hwPackF128
  have hNotGt : ¬ (32767 ≤ resExp) := by omega
  have hNotLe : ¬ (resExp ≤ 0) := by omega
  simp only [hNotGt, hNotLe, ↓reduceIte, BitVec.toNat_ofNat]
  rw [show (64 : Nat) + 64 = 128 from rfl, Nat.mod_add_mod, Nat.add_assoc _ gt4.toNat tieOdd.toNat, hRoundNat]
  cases sOut <;> simp

private theorem wpBlk_b29 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (sOut : Bool) (resSig : Nat) (resExp : Int)
    (exp64 signMask sigHi sigLo : BitVec 64)
    (hExpGe1 : 1 ≤ resExp) (hExpLeMax : resExp ≤ 32766)
    (hExpVal : exp64.extractLsb' 0 32 = BitVec.ofInt 32 resExp)
    (hSign : signMask = if sOut then 0x8000000000000000#64 else 0#64)
    (hSig : sigHi.toNat * 2 ^ 64 + sigLo.toNat = resSig)
    (hSigLo : 2 ^ 115 ≤ resSig) (hSigHi : resSig < 2 ^ 116)
    (hRes : F128ResultEq (f128Add a b) (hwPackF128 sOut resSig resExp)) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 29
        [.int .w64 exp64, .int .w64 signMask, .int .w64 sigHi, .int .w64 sigLo, .int .w64 (ab 0 + 128#64)] := by
  unfold addf128AfterB0Res
  prog_alloca_split (ab 0) into [80, 8, 8]
  prog_enter
  prog_pure_n 16
  prog_pure_n 16
  prog_pure_n 16
  prog_steps_block
  refine Entails.trans (ptsTo_encodeLE_u64_pair_to_u128 (by bv_omega)) ?_
  prog_steps_block
  rw [BitVec.or_self]
  refine addf128_finish_post_of_reclaim onExit pl ab a b _ _ ?_ ?_
  · refine Entails.trans (sepConj_mono Entails.rfl (sepConj_elim_right _ _)) ?_
    prog_reclaim
  · rw [b29_pack_eq_hwPackF128 sOut resSig resExp exp64 signMask sigHi sigLo
      hExpGe1 hExpLeMax hExpVal hSign hSig hSigLo hSigHi]
    exact hRes

private theorem bv32_ofInt_toInt_small (x : Int) (hLo : -(2 ^ 31 : Int) ≤ x) (hHi : x < (2 ^ 31 : Int)) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem wpBlk_b28 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (sOut : Bool) (resSig : Nat) (resExp : Int)
    (exp64 signMask sigHi sigLo : BitVec 64)
    (hExpLo : -111 ≤ resExp) (hExpLeMax : resExp ≤ 32766)
    (hExpVal : exp64.extractLsb' 0 32 = BitVec.ofInt 32 resExp)
    (hSign : signMask = if sOut then 0x8000000000000000#64 else 0#64)
    (hSig : sigHi.toNat * 2 ^ 64 + sigLo.toNat = resSig)
    (hSigLo : 2 ^ 115 ≤ resSig) (hSigHi : resSig < 2 ^ 116)
    (hRes : F128ResultEq (f128Add a b) (hwPackF128 sOut resSig resExp)) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 28
        [.int .w64 exp64, .int .w64 signMask, .int .w64 sigHi, .int .w64 sigLo, .int .w64 (ab 0 + 128#64)] := by
  have hToInt : (BitVec.truncate 32 exp64).toInt = resExp := by
    have hTrunc : BitVec.truncate 32 exp64 = BitVec.ofInt 32 resExp := hExpVal
    rw [hTrunc]; exact bv32_ofInt_toInt_small resExp (by omega) (by omega)
  prog_steps_block
  split
  · case isTrue hCond =>
    have hLe0 : resExp ≤ 0 := by
      simp only [BitVec.sle, hToInt, decide_eq_true_eq] at hCond; exact hCond
    exact wpBlk_b30 onExit pl ab a b sOut resSig resExp exp64 signMask sigHi sigLo
      hExpLo hLe0 hExpVal hSign hSig hSigHi hRes
  · case isFalse hCond =>
    have hGe1 : 1 ≤ resExp := by
      simp only [BitVec.sle, hToInt, decide_eq_true_eq] at hCond
      have h0 : (0#32 : BitVec 32).toInt = 0 := rfl
      rw [h0] at hCond; omega
    exact wpBlk_b29 onExit pl ab a b sOut resSig resExp exp64 signMask sigHi sigLo
      hGe1 hExpLeMax hExpVal hSign hSig hSigLo hSigHi hRes

private theorem wpBlk_b26 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (sOut : Bool) (resSig : Nat) (resExp : Int)
    (exp64 signMask sigHi sigLo : BitVec 64)
    (hExpLo : -111 ≤ resExp) (hExpLeMax : resExp ≤ 32767)
    (hExpVal : exp64.extractLsb' 0 32 = BitVec.ofInt 32 resExp)
    (hSign : signMask = if sOut then 0x8000000000000000#64 else 0#64)
    (hSig : sigHi.toNat * 2 ^ 64 + sigLo.toNat = resSig)
    (hSigLo : 2 ^ 115 ≤ resSig) (hSigHi : resSig < 2 ^ 116)
    (hRes : F128ResultEq (f128Add a b) (hwPackF128 sOut resSig resExp)) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 26
        [.int .w64 exp64, .int .w64 signMask, .int .w64 sigHi, .int .w64 sigLo, .int .w64 (ab 0 + 128#64)] := by
  have hToInt : (BitVec.truncate 32 exp64).toInt = resExp := by
    have hTrunc : BitVec.truncate 32 exp64 = BitVec.ofInt 32 resExp := hExpVal
    rw [hTrunc]; exact bv32_ofInt_toInt_small resExp (by omega) (by omega)
  prog_steps_block
  split
  · case isTrue hCond =>
    have hLe : resExp ≤ 32766 := by
      simp only [BitVec.sle, hToInt, decide_eq_true_eq] at hCond
      have hC : (32766#32 : BitVec 32).toInt = 32766 := by decide
      rw [hC] at hCond; exact hCond
    exact wpBlk_b28 onExit pl ab a b sOut resSig resExp exp64 signMask sigHi sigLo
      hExpLo hLe hExpVal hSign hSig hSigLo hSigHi hRes
  · case isFalse hCond =>
    have hEq : resExp = 32767 := by
      simp only [BitVec.sle, hToInt, decide_eq_true_eq] at hCond
      have hC : (32766#32 : BitVec 32).toInt = 32766 := by decide
      rw [hC] at hCond; omega
    have hInf : hwPackF128 sOut resSig resExp =
        BitVec.ofNat 128 ((if sOut then 1 else 0) * 2 ^ 127 + 0x7fff * 2 ^ 112) := by
      subst hEq; unfold hwPackF128; simp only [show (32767 : Int) ≤ 32767 by omega, ↓reduceIte]
      cases sOut <;> decide
    rw [hInf] at hRes
    exact wpBlk_b27 onExit pl ab a b sOut signMask hSign hRes

private theorem bv32_zext64_trunc (x : BitVec 32) :
    (BitVec.zeroExtend 64 x).extractLsb' 0 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  simp [hi, show i < 64 by omega]

private theorem add128_pair_toNat (bHi bLo sHi sLo : BitVec 64)
    (hNoOvf : (bHi.toNat * 2 ^ 64 + bLo.toNat) + (sHi.toNat * 2 ^ 64 + sLo.toNat) < 2 ^ 128) :
    (evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)).toNat * 2 ^ 64 + (sLo + bLo).toNat =
      (bHi.toNat * 2 ^ 64 + bLo.toNat) + (sHi.toNat * 2 ^ 64 + sLo.toNat) := by
  have hOvf : evalOvfPred OvfPred.addU .w64 sLo bLo = decide (2 ^ 64 ≤ sLo.toNat + bLo.toNat) := by
    simp [evalOvfPred, W.bits]
  have hAdc : evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo) =
      sHi + bHi + (if decide (2 ^ 64 ≤ sLo.toNat + bLo.toNat) then 1#64 else 0#64) := by
    rw [hOvf]; by_cases hc : 2 ^ 64 ≤ sLo.toNat + bLo.toNat <;> simp [hc, evalAdc, W.bits]
  rw [hAdc]
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
  by_cases hc : 2 ^ 64 ≤ sLo.toNat + bLo.toNat
  · have hLo : (sLo + bLo).toNat = sLo.toNat + bLo.toNat - 2 ^ 64 := by
      rw [BitVec.toNat_add]; have := sLo.isLt; have := bLo.isLt; omega
    have hHiLt : sHi.toNat + bHi.toNat + 1 < 2 ^ 64 := by
      have h1 : (bHi.toNat + sHi.toNat + 1) * 2 ^ 64 ≤ (bHi.toNat * 2 ^ 64 + bLo.toNat) + (sHi.toNat * 2 ^ 64 + sLo.toNat) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      have h2 : (bHi.toNat + sHi.toNat + 1) * 2 ^ 64 < 2 ^ 64 * 2 ^ 64 := by rw [← h128]; omega
      have := Nat.lt_of_mul_lt_mul_right h2; omega
    have hHi : (sHi + bHi + (if decide (2 ^ 64 ≤ sLo.toNat + bLo.toNat) then 1#64 else 0#64)).toNat =
        sHi.toNat + bHi.toNat + 1 := by
      simp only [hc, decide_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : (sHi.toNat + bHi.toNat) % 2 ^ 64 = sHi.toNat + bHi.toNat := Nat.mod_eq_of_lt (by omega)
      rw [h1, show (1 : Nat) % 2 ^ 64 = 1 by decide, Nat.mod_eq_of_lt hHiLt]
    rw [hHi, hLo, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  · have hLo : (sLo + bLo).toNat = sLo.toNat + bLo.toNat := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    have hHiLt : sHi.toNat + bHi.toNat < 2 ^ 64 := by
      have h1 : (bHi.toNat + sHi.toNat) * 2 ^ 64 < 2 ^ 64 * 2 ^ 64 := by
        rw [Nat.add_mul, ← h128]
        generalize (2 : Nat) ^ 64 = p64 at hNoOvf ⊢; omega
      have := Nat.lt_of_mul_lt_mul_right h1; omega
    have hHi : (sHi + bHi + (if decide (2 ^ 64 ≤ sLo.toNat + bLo.toNat) then 1#64 else 0#64)).toNat =
        sHi.toNat + bHi.toNat := by
      simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, BitVec.toNat_add]
      exact Nat.mod_eq_of_lt hHiLt
    rw [hHi, hLo, Nat.add_mul]; omega

private theorem sub128_pair_toNat (bHi bLo sHi sLo : BitVec 64)
    (hLe : sHi.toNat * 2 ^ 64 + sLo.toNat ≤ bHi.toNat * 2 ^ 64 + bLo.toNat) :
    (evalSbb .w64 bHi sHi (bLo.ult sLo)).toNat * 2 ^ 64 + (bLo - sLo).toNat =
      (bHi.toNat * 2 ^ 64 + bLo.toNat) - (sHi.toNat * 2 ^ 64 + sLo.toNat) := by
  have hUlt : bLo.ult sLo = decide (bLo.toNat < sLo.toNat) := rfl
  have hSbb : evalSbb .w64 bHi sHi (bLo.ult sLo) =
      bHi - sHi - (if decide (bLo.toNat < sLo.toNat) then 1#64 else 0#64) := by
    rw [hUlt]; by_cases hlt : bLo.toNat < sLo.toNat <;> simp [hlt, evalSbb, W.bits]
  rw [hSbb]
  by_cases hlt : bLo.toNat < sLo.toNat
  · have hLo : (bLo - sLo).toNat = 2 ^ 64 + bLo.toNat - sLo.toNat := by
      rw [BitVec.toNat_sub]; have := bLo.isLt; have := sLo.isLt; omega
    have hHiGt : sHi.toNat + 1 ≤ bHi.toNat := by
      by_cases h : bHi.toNat ≤ sHi.toNat
      · have h1 : bHi.toNat * 2 ^ 64 ≤ sHi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ h
        omega
      · omega
    have hHi : (bHi - sHi - (if decide (bLo.toNat < sLo.toNat) then 1#64 else 0#64)).toNat =
        bHi.toNat - sHi.toNat - 1 := by
      simp only [hlt, decide_true, ↓reduceIte, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have h1 : (2 ^ 64 - sHi.toNat + bHi.toNat) % 2 ^ 64 = bHi.toNat - sHi.toNat := by
        have := bHi.isLt; have := sHi.isLt; omega
      rw [h1, show (1 : Nat) % 2 ^ 64 = 1 by decide]; have := bHi.isLt; omega
    have hSub : (bHi.toNat - sHi.toNat - 1) * 2 ^ 64 + (2 ^ 64 + bLo.toNat - sLo.toNat) =
        bHi.toNat * 2 ^ 64 + bLo.toNat - (sHi.toNat * 2 ^ 64 + sLo.toNat) := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul]
      have hge1 : (sHi.toNat + 1) * 2 ^ 64 ≤ bHi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ hHiGt
      rw [Nat.add_mul, Nat.one_mul] at hge1; omega
    rw [hHi, hLo, hSub]
  · have hLo : (bLo - sLo).toNat = bLo.toNat - sLo.toNat := by
      rw [BitVec.toNat_sub]; have := bLo.isLt; have := sLo.isLt; omega
    have hHiGe : sHi.toNat ≤ bHi.toNat := by
      by_cases h : bHi.toNat < sHi.toNat
      · have h1 : (bHi.toNat + 1) * 2 ^ 64 ≤ sHi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ h
        rw [Nat.add_mul, Nat.one_mul] at h1; have := bLo.isLt; omega
      · omega
    have hHi : (bHi - sHi - (if decide (bLo.toNat < sLo.toNat) then 1#64 else 0#64)).toNat =
        bHi.toNat - sHi.toNat := by
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, BitVec.toNat_sub]
      have := bHi.isLt; have := sHi.isLt; omega
    have hSub : (bHi.toNat - sHi.toNat) * 2 ^ 64 + (bLo.toNat - sLo.toNat) =
        bHi.toNat * 2 ^ 64 + bLo.toNat - (sHi.toNat * 2 ^ 64 + sLo.toNat) := by
      rw [Nat.sub_mul]
      have hge1 : sHi.toNat * 2 ^ 64 ≤ bHi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ hHiGe
      omega
    rw [hHi, hLo, hSub]

private theorem b8_carry_pure (sumHi sumLo sLo : BitVec 64) (sum sHw : Nat)
    (hSumPair : sumHi.toNat * 2 ^ 64 + sumLo.toNat = sum)
    (hSMod : sLo.toNat % 2 = sHw % 2)
    (hGe116 : 2 ^ 116 ≤ sum) (hLt117 : sum < 2 ^ 117) :
    ((sumHi >>> 1).toNat * 2 ^ 64 + ((sumLo >>> 1 ||| sumHi <<< 63) ||| (sLo &&& 1#64)).toNat =
      (sum / 2) ||| (sHw % 2)) ∧
    2 ^ 115 ≤ (sum / 2) ||| (sHw % 2) ∧
    (sum / 2) ||| (sHw % 2) < 2 ^ 116 := by
  have hShr1 := shr128_pair sumHi sumLo 1 (by decide) (by decide)
  dsimp only at hShr1
  simp only [show ¬ (64 ≤ 1) by decide, ↓reduceIte, show 1 % 64 = 1 from rfl,
    show 63 - 1 = 62 from rfl] at hShr1
  rw [hSumPair, Nat.pow_one] at hShr1
  have hExtrEq : sumLo >>> 1 ||| sumHi <<< 63 = (sumHi <<< 1) <<< 62 ||| sumLo >>> 1 := by
    rw [BitVec.or_comm]
    apply congrArg (· ||| sumLo >>> 1)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft]
    by_cases h63 : i < 63
    · by_cases h62 : i < 62
      · simp [hi, h63, h62]
      · have h0 : i - 62 = 0 := by omega
        simp [hi, h63, h62, h0]
    · have h62 : ¬ (i < 62) := by omega
      have hlt64 : i - 62 < 64 := by omega
      have hge1 : ¬ (i - 62 < 1) := by omega
      have heq : i - 62 - 1 = i - 63 := by omega
      simp [hi, h63, h62, hlt64, hge1, heq]
  have hDivPair : (sumHi >>> 1).toNat * 2 ^ 64 + (sumLo >>> 1 ||| sumHi <<< 63).toNat = sum / 2 := by
    rw [hExtrEq]; exact hShr1
  have hStickyNat : (sLo &&& 1#64).toNat = sHw % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      nat_and_pow2_sub1, show (2 : Nat) ^ 1 = 2 from rfl, hSMod]
  have hMod2 : ((sumLo >>> 1 ||| sumHi <<< 63).toNat) % 2 = (sum / 2) % 2 := by
    rw [← hDivPair, show (2 : Nat) ^ 64 = 2 ^ 63 * 2 from Nat.pow_succ 2 63,
      ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
  have hOr1 := nat_or_bit0_props ((sumLo >>> 1 ||| sumHi <<< 63).toNat) true
  have hOr2 := nat_or_bit0_props (sum / 2) true
  have hDivLo : 2 ^ 115 ≤ sum / 2 := by
    rw [show (2 : Nat) ^ 116 = 2 ^ 115 * 2 from Nat.pow_succ 2 115] at hGe116; omega
  have hDivHi : sum / 2 < 2 ^ 116 := by
    rw [show (2 : Nat) ^ 117 = 2 ^ 116 * 2 from Nat.pow_succ 2 116] at hLt117; omega
  have hEven : (2 : Nat) ^ 116 % 2 = 0 := by rw [Nat.pow_succ 2 115, Nat.mul_mod_left]
  have hlt2 : sHw % 2 < 2 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.toNat_or, hStickyNat]
    by_cases ho : sHw % 2 = 1
    · rw [ho]
      have hp1 := hOr1.2.2.2.2 rfl
      have hp2 := hOr2.2.2.2.2 rfl
      simp only [↓reduceIte] at hp1 hp2
      by_cases he : (sum / 2) % 2 = 0
      · rw [hp1.1 (by omega), hp2.1 he, ← Nat.add_assoc, hDivPair]
      · rw [hp1.2 (by omega), hp2.2 (by omega), hDivPair]
    · have h0 : sHw % 2 = 0 := by omega
      rw [h0, Nat.or_zero, Nat.or_zero]; exact hDivPair
  · by_cases ho : sHw % 2 = 1
    · rw [ho]
      have hp2 := hOr2.2.2.2.2 rfl; simp only [↓reduceIte] at hp2
      by_cases he : (sum / 2) % 2 = 0
      · rw [hp2.1 he]; omega
      · rw [hp2.2 (by omega)]; omega
    · have h0 : sHw % 2 = 0 := by omega
      rw [h0, Nat.or_zero]; exact hDivLo
  · by_cases ho : sHw % 2 = 1
    · rw [ho]
      have hp2 := hOr2.2.2.2.2 rfl; simp only [↓reduceIte] at hp2
      by_cases he : (sum / 2) % 2 = 0
      · rw [hp2.1 he]; omega
      · rw [hp2.2 (by omega)]; omega
    · have h0 : sHw % 2 = 0 := by omega
      rw [h0, Nat.or_zero]; exact hDivHi

private theorem bv64_bit52_zero_iff (x : BitVec 64) (hx : x.toNat < 2 ^ 53) :
    (x &&& 0x10000000000000#64 == 0#64) = true ↔ x.toNat < 2 ^ 52 := by
  have hMask : (0x10000000000000#64 : BitVec 64) = 1#64 <<< 52 := by decide
  rw [hMask]
  constructor
  · intro hCond
    have hEq0 : x &&& (1#64 <<< 52) = 0#64 := by simpa using hCond
    have hBit52 : x.getLsbD 52 = false := by
      have hget := congrArg (fun v => v.getLsbD 52) hEq0
      rw [BitVec.getLsbD_and, show (1#64 <<< 52 : BitVec 64).getLsbD 52 = true by decide,
        Bool.and_true] at hget
      exact hget
    apply Classical.byContradiction; intro hge
    have h53 : (2 : Nat) ^ 53 = 2 ^ 52 + 2 ^ 52 := by rw [Nat.pow_succ, Nat.mul_two]
    have hdiv : x.toNat / 2 ^ 52 = 1 := by omega
    have htb : x.toNat.testBit 52 = true := by rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
    have h2 : x.getLsbD 52 = x.toNat.testBit 52 := by
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat]
    rw [hBit52, htb] at h2; cases h2
  · intro hlt
    have hEq0 : x &&& (1#64 <<< 52) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hi52 : i = 52
      · subst hi52
        have htb : x.getLsbD 52 = false := by
          rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat]
          exact Nat.testBit_lt_two_pow hlt
        rw [htb, Bool.false_and]
      · have hm : (1#64 <<< 52 : BitVec 64).getLsbD i = false := by
          rw [BitVec.getLsbD_shiftLeft]
          by_cases hlt' : i < 52
          · simp [hlt']
          · simp [hlt', hi, show i - 52 ≠ 0 by omega]
        rw [hm, Bool.and_false]
    rw [hEq0]; rfl

private theorem bv64_top13_ne_zero_iff (x : BitVec 64) (hx : x.toNat < 2 ^ 52) :
    (x &&& 0xfff8000000000000#64 != 0#64) = true ↔ 2 ^ 51 ≤ x.toNat := by
  constructor
  · intro hBit
    apply Classical.byContradiction; intro hlt
    have hlt51 : x.toNat < 2 ^ 51 := by omega
    have hZero : x &&& 0xfff8000000000000#64 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases h51 : i < 51
      · have hm : (0xfff8000000000000#64 : BitVec 64).getLsbD i = false := by
          have : ∀ k : Fin 51, (0xfff8000000000000#64 : BitVec 64).getLsbD k.val = false := by decide
          exact this ⟨i, h51⟩
        rw [hm, Bool.and_false]
      · have hd : x.getLsbD i = false := by
          rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt51 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        rw [hd, Bool.false_and]
    simp [hZero] at hBit
  · intro hGe51
    have h52 : (2 : Nat) ^ 52 = 2 ^ 51 + 2 ^ 51 := by rw [Nat.pow_succ, Nat.mul_two]
    have hdiv : x.toNat / 2 ^ 51 = 1 := by omega
    have htb : x.getLsbD 51 = true := by
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
    have hNe0 : x &&& 0xfff8000000000000#64 ≠ 0#64 := by
      intro h0
      have hget := congrArg (fun v => v.getLsbD 51) h0
      rw [BitVec.getLsbD_and, htb, show (0xfff8000000000000#64 : BitVec 64).getLsbD 51 = true by decide,
        BitVec.getLsbD_zero] at hget
      cases hget
    exact bne_iff_ne.mpr hNe0

private theorem wpBlk_b8 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (sOut : Bool) (sigB8 sHw : Nat) (expB : Int)
    (exp64 signMask bLo bHi sLo sHi : BitVec 64)
    (hExpLo : -111 ≤ expB) (hExpHi : expB ≤ 32766)
    (hExpVal : exp64.extractLsb' 0 32 = BitVec.ofInt 32 expB)
    (hSign : signMask = if sOut then 0x8000000000000000#64 else 0#64)
    (hB : bHi.toNat * 2 ^ 64 + bLo.toNat = sigB8)
    (hBLo : 2 ^ 115 ≤ sigB8) (hBHi : sigB8 < 2 ^ 116)
    (hS : sHi.toNat * 2 ^ 64 + sLo.toNat = sHw)
    (hSHi : sHw < 2 ^ 116)
    (hRes : F128ResultEq (f128Add a b)
      (if 2 ^ 116 ≤ sigB8 + sHw then
        hwPackF128 sOut (((sigB8 + sHw) / 2) ||| (sHw % 2)) (expB + 1)
       else hwPackF128 sOut (sigB8 + sHw) expB)) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 8
        [.int .w64 exp64, .int .w64 signMask, .int .w64 bLo, .int .w64 bHi,
         .int .w64 (ab 0 + 128#64), .int .w64 sLo, .int .w64 sHi] := by
  have hSumLt117 : sigB8 + sHw < 2 ^ 117 := by
    have : (2 : Nat) ^ 117 = 2 ^ 116 + 2 ^ 116 := by rw [Nat.pow_succ, Nat.mul_two]
    omega
  have hNoOvf : (bHi.toNat * 2 ^ 64 + bLo.toNat) + (sHi.toNat * 2 ^ 64 + sLo.toNat) < 2 ^ 128 := by
    rw [hB, hS]; exact Nat.lt_trans hSumLt117 (by decide)
  have hSumPair := add128_pair_toNat bHi bLo sHi sLo hNoOvf
  rw [hB, hS] at hSumPair
  have hSumHiLt53 : (evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)).toNat < 2 ^ 53 := by
    have h117 : (2 : Nat) ^ 117 = 2 ^ 53 * 2 ^ 64 := by rw [← Nat.pow_add]
    have h1 : (evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)).toNat * 2 ^ 64 < 2 ^ 53 * 2 ^ 64 := by
      rw [← h117]
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ (sLo + bLo).toNat) (hSumPair.symm ▸ hSumLt117)
    exact Nat.lt_of_mul_lt_mul_right h1
  have hBit52Iff := bv64_bit52_zero_iff (evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)) hSumHiLt53
  have h116 : (2 : Nat) ^ 116 = 2 ^ 52 * 2 ^ 64 := by rw [← Nat.pow_add]
  prog_steps_block
  split
  · case isTrue hCond =>
    have hLt52 : (evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)).toNat < 2 ^ 52 :=
      hBit52Iff.mp hCond
    have hLt116 : sigB8 + sHw < 2 ^ 116 := by
      have hmul : ((evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)).toNat + 1) * 2 ^ 64 ≤ 2 ^ 52 * 2 ^ 64 :=
        Nat.mul_le_mul_right _ hLt52
      rw [Nat.add_mul, Nat.one_mul, ← h116] at hmul
      have := (sLo + bLo).isLt; omega
    have hNotGe : ¬ (2 ^ 116 ≤ sigB8 + sHw) := by omega
    simp only [hNotGe, ↓reduceIte] at hRes
    exact wpBlk_b26 onExit pl ab a b sOut (sigB8 + sHw) expB exp64 signMask _ _
      hExpLo (by omega) hExpVal hSign hSumPair (by omega) hLt116 hRes
  · case isFalse hCond =>
    prog_steps_block
    have hGe52 : 2 ^ 52 ≤ (evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)).toNat := by
      by_cases h : (evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)).toNat < 2 ^ 52
      · exact absurd (hBit52Iff.mpr h) hCond
      · omega
    have hGe116 : 2 ^ 116 ≤ sigB8 + sHw := by
      have hmul : 2 ^ 52 * 2 ^ 64 ≤ (evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)).toNat * 2 ^ 64 :=
        Nat.mul_le_mul_right _ hGe52
      rw [← h116] at hmul; omega
    simp only [hGe116, ↓reduceIte] at hRes
    have hSMod : sLo.toNat % 2 = sHw % 2 := by
      rw [← hS, show (2 : Nat) ^ 64 = 2 ^ 63 * 2 from Nat.pow_succ 2 63,
        ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
    have ⟨hResPair, hResLo, hResHi⟩ := b8_carry_pure
      (evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)) (sLo + bLo) sLo (sigB8 + sHw) sHw
      hSumPair hSMod hGe116 hSumLt117
    have hExpInc : (BitVec.zeroExtend 64 (BitVec.truncate 32 exp64 + 1#32)).extractLsb' 0 32 =
        BitVec.ofInt 32 (expB + 1) := by
      have hTrunc : BitVec.truncate 32 exp64 = BitVec.ofInt 32 expB := hExpVal
      rw [bv32_zext64_trunc, hTrunc, show (1#32 : BitVec 32) = BitVec.ofInt 32 1 from rfl, ← BitVec.ofInt_add]
    exact wpBlk_b26 onExit pl ab a b sOut (((sigB8 + sHw) / 2) ||| (sHw % 2)) (expB + 1)
      (BitVec.zeroExtend 64 (BitVec.truncate 32 exp64 + 1#32)) signMask _ _
      (by omega) (by omega) hExpInc hSign hResPair hResLo hResHi hRes

private theorem b25_norm_pure (diffHi diffLo exp64 : BitVec 64) (diff : Nat) (expB : Int)
    (hDiffPair : diffHi.toNat * 2 ^ 64 + diffLo.toNat = diff)
    (hDiffPos : 0 < diff) (hDiffLt115 : diff < 2 ^ 115)
    (hExpVal : exp64.extractLsb' 0 32 = BitVec.ofInt 32 expB) :
    let sh := 115 - Nat.log2 diff
    let sh32 : BitVec 32 :=
      (if (diffHi != 0#64) = true then BitVec.truncate 32 (BitVec.ofNat 64 (bvClz diffHi))
       else BitVec.truncate 32 (BitVec.ofNat 64 (bvClz diffLo)) + 64#32) - 12#32
    let sh64 : BitVec 64 := BitVec.zeroExtend 64 sh32
    let outHi : BitVec 64 :=
      if (sh64 &&& 64#64 != 0#64) = true then diffLo <<< (sh64.toNat % 64)
      else diffHi <<< (sh64.toNat % 64) ||| diffLo >>> 1 >>> ((BitVec.zeroExtend 64 (~~~sh32)).toNat % 64)
    let outLo : BitVec 64 :=
      if (sh64 &&& 64#64 != 0#64) = true then 0#64 else diffLo <<< (sh64.toNat % 64)
    (BitVec.zeroExtend 64 (BitVec.truncate 32 exp64 - sh32)).extractLsb' 0 32 = BitVec.ofInt 32 (expB - Int.ofNat sh) ∧
    outHi.toNat * 2 ^ 64 + outLo.toNat = diff * 2 ^ sh ∧
    2 ^ 115 ≤ diff * 2 ^ sh ∧ diff * 2 ^ sh < 2 ^ 116 := by
  intro sh sh32 sh64 outHi outLo
  have hDiffNe : diff ≠ 0 := Nat.ne_of_gt hDiffPos
  have hLogLt115 : Nat.log2 diff < 115 := (Nat.log2_lt hDiffNe).mpr hDiffLt115
  have hSh1 : 1 ≤ sh := by dsimp only [sh]; omega
  have hSh115 : sh ≤ 115 := by dsimp only [sh]; omega
  have hClz := clz128_eq_sub_log2 diffHi diffLo (by rw [hDiffPair]; exact hDiffNe)
  rw [hDiffPair] at hClz
  have hClzHiLe : bvClz diffHi ≤ 64 := by
    by_cases h0 : diffHi = 0#64
    · rw [h0]; decide
    · have := bvClz_eq_sub_log2 diffHi (fun h => h0 (BitVec.eq_of_toNat_eq h)); omega
  have hClzLoLe : bvClz diffLo ≤ 64 := by
    by_cases h0 : diffLo = 0#64
    · rw [h0]; decide
    · have := bvClz_eq_sub_log2 diffLo (fun h => h0 (BitVec.eq_of_toNat_eq h)); omega
  have hSh64Eq : sh64 = BitVec.ofNat 64 sh := by
    dsimp only [sh64, sh32]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)]
    by_cases hhi0 : diffHi = 0#64
    · simp only [hhi0, ne_eq, not_true_eq_false, ↓reduceIte] at hClz
      simp only [hhi0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have h1 : bvClz diffLo % 2 ^ 64 % 2 ^ 32 = bvClz diffLo := by
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1]; dsimp only [sh]; omega
    · simp only [hhi0, ne_eq, not_false_eq_true, ↓reduceIte] at hClz
      have hbne : (diffHi != 0#64) = true := bne_iff_ne.mpr hhi0
      simp only [hbne, ↓reduceIte]
      rw [BitVec.toNat_sub, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have h1 : bvClz diffHi % 2 ^ 64 % 2 ^ 32 = bvClz diffHi := by
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1]; dsimp only [sh]; omega
  have hSh32Eq : sh32 = BitVec.ofNat 32 sh := by
    have := congrArg (BitVec.extractLsb' 0 32) hSh64Eq
    rw [bv32_zext64_trunc] at this
    rw [this]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simp [hi, show i < 64 by omega]
  have hExpSub : (BitVec.zeroExtend 64 (BitVec.truncate 32 exp64 - sh32)).extractLsb' 0 32 =
      BitVec.ofInt 32 (expB - Int.ofNat sh) := by
    have hTrunc : BitVec.truncate 32 exp64 = BitVec.ofInt 32 expB := hExpVal
    rw [bv32_zext64_trunc, hTrunc, hSh32Eq,
      show BitVec.ofNat 32 sh = BitVec.ofInt 32 (Int.ofNat sh) from rfl,
      BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
    rfl
  have hResLo : 2 ^ 115 ≤ diff * 2 ^ sh := by
    have hge := Nat.log2_self_le hDiffNe
    have h1 : 2 ^ Nat.log2 diff * 2 ^ sh ≤ diff * 2 ^ sh := Nat.mul_le_mul_right _ hge
    rw [← Nat.pow_add, show Nat.log2 diff + sh = 115 by dsimp only [sh]; omega] at h1
    exact h1
  have hResHi : diff * 2 ^ sh < 2 ^ 116 := by
    have hlt := Nat.lt_log2_self (n := diff)
    have h1 : diff * 2 ^ sh < 2 ^ (Nat.log2 diff + 1) * 2 ^ sh :=
      Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos sh)
    rw [← Nat.pow_add, show Nat.log2 diff + 1 + sh = 116 by dsimp only [sh]; omega] at h1
    exact h1
  have hShl := shl128_pair diffHi diffLo sh hSh1 (by omega)
  dsimp only at hShl
  rw [hDiffPair, Nat.mod_eq_of_lt (Nat.lt_trans hResHi (by decide : 2 ^ 116 < 2 ^ 128))] at hShl
  have hNotSh : (BitVec.zeroExtend 64 (~~~(BitVec.ofNat 32 sh))).toNat % 64 = 63 - sh % 64 := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32)]
    have hlt64 : 2 ^ 32 - 1 - sh < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64]; omega
  have hShMod : (BitVec.ofNat 64 sh).toNat % 64 = sh % 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)]
  have hBit6 := bv64_bit6_ne_zero sh (by omega)
  refine ⟨hExpSub, ?_, hResLo, hResHi⟩
  dsimp only [outHi, outLo]
  rw [hSh64Eq, hSh32Eq, hBit6, hShMod, hNotSh]
  by_cases h64 : 64 ≤ sh <;> simp [h64] at hShl ⊢ <;> exact hShl

private theorem wpBlk_b18 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (sOut : Bool) (sigB8 sHw : Nat) (expB : Int)
    (exp64 signMask bLo bHi sLo sHi : BitVec 64)
    (hExpLo : -111 ≤ expB) (hExpHi : expB ≤ 32766)
    (hExpVal : exp64.extractLsb' 0 32 = BitVec.ofInt 32 expB)
    (hSign : signMask = if sOut then 0x8000000000000000#64 else 0#64)
    (hB : bHi.toNat * 2 ^ 64 + bLo.toNat = sigB8)
    (hBLo : 2 ^ 115 ≤ sigB8) (hBHi : sigB8 < 2 ^ 116)
    (hS : sHi.toNat * 2 ^ 64 + sLo.toNat = sHw)
    (hSLe : sHw ≤ sigB8)
    (hResEq : sigB8 = sHw → F128ResultEq (f128Add a b) 0#128)
    (hResLt : sHw < sigB8 →
      let diff := sigB8 - sHw
      let sh := 115 - Nat.log2 diff
      (-111 ≤ expB - Int.ofNat sh) ∧
        F128ResultEq (f128Add a b) (hwPackF128 sOut (diff * 2 ^ sh) (expB - Int.ofNat sh))) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 18
        [.int .w64 exp64, .int .w64 signMask, .int .w64 bLo, .int .w64 bHi,
         .int .w64 (ab 0 + 128#64), .int .w64 sLo, .int .w64 sHi] := by
  have hLePair : sHi.toNat * 2 ^ 64 + sLo.toNat ≤ bHi.toNat * 2 ^ 64 + bLo.toNat := by
    rw [hB, hS]; exact hSLe
  have hDiffPair := sub128_pair_toNat bHi bLo sHi sLo hLePair
  rw [hB, hS] at hDiffPair
  prog_steps_block
  by_cases hEq : sigB8 = sHw
  · have hHiEq : bHi = sHi := by
      apply BitVec.eq_of_toNat_eq; have := bLo.isLt; have := sLo.isLt; omega
    have hLoEq : bLo = sLo := by
      apply BitVec.eq_of_toNat_eq; have : bHi.toNat = sHi.toNat := congrArg BitVec.toNat hHiEq; omega
    simp only [hHiEq, hLoEq, beq_self_eq_true, ↓reduceIte]
    unfold addf128AfterB0Res addf128RoRes
    prog_steps_block
    rw [BitVec.or_self]
    refine addf128_finish_post_of_reclaim onExit pl ab a b 0#128 _ ?_ (hResEq hEq)
    exact addf128AfterB0Res_reclaim pl ab a b
  · have hLt : sHw < sigB8 := by omega
    have hNotBoth : (if (bHi == sHi) = true then (bLo == sLo) else false) = false := by
      by_cases hhi : bHi = sHi
      · have hlo : bLo ≠ sLo := fun h => hEq (by rw [← hB, ← hS, hhi, h])
        simp [hhi, hlo]
      · simp [hhi]
    have hBr : ((if (bHi == sHi) = true then (bLo == sLo) else false) = true) ↔ False := by
      rw [hNotBoth]; decide
    simp only [hBr, ↓reduceIte]
    have ⟨hExpShLo, hResDiff⟩ := hResLt hLt
    let diff := sigB8 - sHw
    have hDiffPos : 0 < diff := by dsimp only [diff]; omega
    have hDiffNe : diff ≠ 0 := Nat.ne_of_gt hDiffPos
    have hDiffLt116 : diff < 2 ^ 116 := by dsimp only [diff]; omega
    have h115 : (2 : Nat) ^ 115 = 2 ^ 51 * 2 ^ 64 := by rw [← Nat.pow_add]
    have h116 : (2 : Nat) ^ 116 = 2 ^ 52 * 2 ^ 64 := by rw [← Nat.pow_add]
    have hDiffHiLt52 : (evalSbb .w64 bHi sHi (bLo.ult sLo)).toNat < 2 ^ 52 := by
      have h1 : (evalSbb .w64 bHi sHi (bLo.ult sLo)).toNat * 2 ^ 64 < 2 ^ 52 * 2 ^ 64 := by
        rw [← h116]; dsimp only [diff] at hDiffLt116; omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hTop13 := bv64_top13_ne_zero_iff (evalSbb .w64 bHi sHi (bLo.ult sLo)) hDiffHiLt52
    prog_steps_block
    split
    · case isTrue hBit =>
      have hGe51 : 2 ^ 51 ≤ (evalSbb .w64 bHi sHi (bLo.ult sLo)).toNat := hTop13.mp hBit
      have hGe115 : 2 ^ 115 ≤ diff := by
        have hmul : 2 ^ 51 * 2 ^ 64 ≤ (evalSbb .w64 bHi sHi (bLo.ult sLo)).toNat * 2 ^ 64 :=
          Nat.mul_le_mul_right _ hGe51
        rw [← h115] at hmul; dsimp only [diff]; omega
      have hSh0 : 115 - Nat.log2 diff = 0 := by
        have hlog : 115 ≤ Nat.log2 diff := (Nat.le_log2 hDiffNe).mpr hGe115
        omega
      change F128ResultEq (f128Add a b)
        (hwPackF128 sOut (diff * 2 ^ (115 - Nat.log2 diff)) (expB - Int.ofNat (115 - Nat.log2 diff))) at hResDiff
      rw [hSh0, Nat.pow_zero, Nat.mul_one, show Int.ofNat 0 = 0 from rfl, Int.sub_zero] at hResDiff
      exact wpBlk_b26 onExit pl ab a b sOut diff expB exp64 signMask _ _
        hExpLo (by omega) hExpVal hSign hDiffPair hGe115 hDiffLt116 hResDiff
    · case isFalse hBit =>
      have hLt51 : (evalSbb .w64 bHi sHi (bLo.ult sLo)).toNat < 2 ^ 51 := by
        by_cases h : 2 ^ 51 ≤ (evalSbb .w64 bHi sHi (bLo.ult sLo)).toNat
        · exact absurd (hTop13.mpr h) hBit
        · omega
      have hLt115 : diff < 2 ^ 115 := by
        have hmul : ((evalSbb .w64 bHi sHi (bLo.ult sLo)).toNat + 1) * 2 ^ 64 ≤ 2 ^ 51 * 2 ^ 64 :=
          Nat.mul_le_mul_right _ hLt51
        rw [Nat.add_mul, Nat.one_mul, ← h115] at hmul
        have := (bLo - sLo).isLt; dsimp only [diff]; omega
      prog_enter
      prog_pure_n 16
      prog_pure_n 15
      prog_steps 1
      have ⟨hExpSub, hShlPair, hResLo, hResHi⟩ := b25_norm_pure
        (evalSbb .w64 bHi sHi (bLo.ult sLo)) (bLo - sLo) exp64 diff expB hDiffPair hDiffPos hLt115 hExpVal
      exact wpBlk_b28 onExit pl ab a b sOut (diff * 2 ^ (115 - Nat.log2 diff))
        (expB - Int.ofNat (115 - Nat.log2 diff)) _ signMask _ _
        hExpShLo (by rw [Int.ofNat_eq_natCast]; omega) hExpSub hSign hShlPair hResLo hResHi hResDiff

private theorem sig116_hi_lo_of_norm (sigHi sigLo : BitVec 64) (sig : Nat)
    (hSig : sigHi.toNat * 2 ^ 64 + sigLo.toNat = sig)
    (hLo : 2 ^ 112 ≤ sig) (hHi : sig < 2 ^ 113) :
    let hiShl3 := sigLo >>> 61 ||| sigHi <<< 3
    let hi116 := hiShl3 ||| 0x8000000000000#64
    let lo116 := sigLo <<< 3
    hi116.toNat * 2 ^ 64 + lo116.toNat = sig * 8 := by
  intro hiShl3 hi116 lo116
  have hShl3 := shl128_pair sigHi sigLo 3 (by decide) (by decide)
  dsimp only at hShl3
  simp only [show ¬ (64 ≤ 3) by decide, ↓reduceIte, show 3 % 64 = 3 from rfl,
    show 63 - 3 = 60 from rfl, hSig] at hShl3
  have hLt128 : sig * 2 ^ 3 < 2 ^ 128 := by
    have : (2 : Nat) ^ 113 * 2 ^ 3 < 2 ^ 128 := by decide
    omega
  rw [Nat.mod_eq_of_lt hLt128] at hShl3
  have hHiShlEq : hiShl3 = sigHi <<< 3 ||| (sigLo >>> 1) >>> 60 := by
    dsimp only [hiShl3]; rw [BitVec.or_comm]
    apply congrArg (sigHi <<< 3 ||| ·)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight]
    have h1 : 1 + (60 + i) = 61 + i := by omega
    rw [h1]
  have hBit51 : hiShl3.getLsbD 51 = true := by
    have h115 : (2 : Nat) ^ 115 = 2 ^ 51 * 2 ^ 64 := by rw [← Nat.pow_add]
    have h116 : (2 : Nat) ^ 116 = 2 ^ 52 * 2 ^ 64 := by rw [← Nat.pow_add]
    have hPair : hiShl3.toNat * 2 ^ 64 + lo116.toNat = sig * 8 := by rw [hHiShlEq]; exact hShl3
    have hGe115 : 2 ^ 115 ≤ sig * 8 := by
      rw [show (2 : Nat) ^ 115 = 2 ^ 112 * 8 from by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]]; omega
    have hLt116 : sig * 8 < 2 ^ 116 := by
      rw [show (2 : Nat) ^ 116 = 2 ^ 113 * 8 from by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]]; omega
    have hGe51 : 2 ^ 51 ≤ hiShl3.toNat := by
      have := lo116.isLt
      have h1 : hiShl3.toNat * 2 ^ 64 + 2 ^ 64 > 2 ^ 51 * 2 ^ 64 := by rw [← h115]; omega
      by_cases h : hiShl3.toNat < 2 ^ 51
      · have hmul : (hiShl3.toNat + 1) * 2 ^ 64 ≤ 2 ^ 51 * 2 ^ 64 := Nat.mul_le_mul_right _ h
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      · omega
    have hLt52 : hiShl3.toNat < 2 ^ 52 := by
      have h1 : hiShl3.toNat * 2 ^ 64 < 2 ^ 52 * 2 ^ 64 := by rw [← h116]; omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have h52 : (2 : Nat) ^ 52 = 2 ^ 51 + 2 ^ 51 := by rw [Nat.pow_succ, Nat.mul_two]
    have hdiv : hiShl3.toNat / 2 ^ 51 = 1 := by omega
    rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
  have hOrEq : hi116 = hiShl3 := by
    dsimp only [hi116]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_or]
    by_cases hi51 : i = 51
    · subst hi51; rw [hBit51]; simp
    · have hm : (0x8000000000000#64 : BitVec 64).getLsbD i = false := by
        have h1 : (0x8000000000000#64 : BitVec 64) = 1#64 <<< 51 := by decide
        rw [h1, BitVec.getLsbD_shiftLeft]
        by_cases hlt : i < 51
        · simp [hlt]
        · simp [hlt, hi, show i - 51 ≠ 0 by omega]
      rw [hm, Bool.or_false]
  rw [hOrEq, hHiShlEq]; exact hShl3

private theorem sig116_hi_lo_of_mant (mantHi sigLo : BitVec 64) (sig : Nat)
    (hMant : mantHi.toNat < 2 ^ 48)
    (hSig : (2 ^ 48 + mantHi.toNat) * 2 ^ 64 + sigLo.toNat = sig) :
    let hiShl3 := sigLo >>> 61 ||| mantHi <<< 3
    let hi116 := hiShl3 ||| 0x8000000000000#64
    let lo116 := sigLo <<< 3
    hi116.toNat * 2 ^ 64 + lo116.toNat = sig * 8 := by
  intro hiShl3 hi116 lo116
  let fullHi : BitVec 64 := mantHi ||| 0x1000000000000#64
  have hFullNat : fullHi.toNat = 2 ^ 48 + mantHi.toNat := by
    dsimp only [fullHi]
    rw [BitVec.toNat_or, show (0x1000000000000#64 : BitVec 64).toNat = 1 * 2 ^ 48 by decide,
      Nat.or_comm, nat_or_shiftLeft_eq_add hMant, Nat.one_mul]
  have hFullSig : fullHi.toNat * 2 ^ 64 + sigLo.toNat = sig := by rw [hFullNat]; exact hSig
  have hLo : 2 ^ 112 ≤ sig := by
    have h112 : (2 : Nat) ^ 112 = 2 ^ 48 * 2 ^ 64 := by rw [← Nat.pow_add]
    rw [← hSig, Nat.add_mul, ← h112]; omega
  have hHi : sig < 2 ^ 113 := by
    have h113 : (2 : Nat) ^ 113 = 2 ^ 49 * 2 ^ 64 := by rw [← Nat.pow_add]
    have h49 : (2 : Nat) ^ 49 = 2 ^ 48 + 2 ^ 48 := by rw [Nat.pow_succ, Nat.mul_two]
    have hmul : (2 ^ 48 + mantHi.toNat + 1) * 2 ^ 64 ≤ 2 ^ 49 * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul, ← h113] at hmul
    have := sigLo.isLt; omega
  have hNorm := sig116_hi_lo_of_norm fullHi sigLo sig hFullSig hLo hHi
  have hEqHi : hi116 = (sigLo >>> 61 ||| fullHi <<< 3) ||| 0x8000000000000#64 := by
    dsimp only [hi116, hiShl3, fullHi]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hi51 : i = 51
    · subst hi51
      simp
    · by_cases hlt3 : i < 3
      · simp [hlt3]
      · have hm1 : (0x1000000000000#64 : BitVec 64).getLsbD (i - 3) = false := by
          have h1 : (0x1000000000000#64 : BitVec 64) = 1#64 <<< 48 := by decide
          rw [h1, BitVec.getLsbD_shiftLeft]
          by_cases h48 : i - 3 < 48
          · simp [h48]
          · simp [h48, show i - 3 < 64 by omega, show i - 3 - 48 ≠ 0 by omega]
        simp [hlt3, hm1]
  rw [hEqHi]; exact hNorm

private theorem expB_sub_sh_ge_neg111 (big small : BitVec 128)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (hAlignLe : (normF128 big).2 - (normF128 small).2 ≤ 127)
    (hLtHw : let align := ((normF128 big).2 - (normF128 small).2).toNat
      let qS := ((normF128 small).1 * 8) / 2 ^ align
      let remS := ((normF128 small).1 * 8) % 2 ^ align
      (qS ||| (if remS ≠ 0 then 1 else 0)) < (normF128 big).1 * 8) :
    let align := ((normF128 big).2 - (normF128 small).2).toNat
    let qS := ((normF128 small).1 * 8) / 2 ^ align
    let remS := ((normF128 small).1 * 8) % 2 ^ align
    let diff := (normF128 big).1 * 8 - (qS ||| (if remS ≠ 0 then 1 else 0))
    (-111 ≤ (normF128 big).2 - Int.ofNat (115 - Nat.log2 diff)) := by
  dsimp only at hLtHw ⊢
  rcases normF128_props big hbZ hbI hbN with ⟨hSigBLo, hSigBHi, hExpBLo, hExpBHi, hB0, hBne⟩
  rcases normF128_props small hsZ hsI hsN with ⟨hSigSLo, hSigSHi, hExpSLo, hExpSHi, hS0, hSne⟩
  rcases f128Add_finite_align_le_127 big small hbZ hbI hbN hsZ hsI hsN hle hAlignLe with
    ⟨hExpLe, heSGe, heSEq, _, hDvdS, hDvdB, _, _, _⟩
  let sigB := (normF128 big).1
  let expB := (normF128 big).2
  let sigS := (normF128 small).1
  let expS := (normF128 small).2
  let align := (expB - expS).toNat
  let shiftS := if (f128Exp small).toNat = 0 then (1 - expS).toNat else 0
  let qS := (sigS * 8) / 2 ^ align
  let remS := (sigS * 8) % 2 ^ align
  let sHw := qS ||| (if remS ≠ 0 then 1 else 0)
  let diff := sigB * 8 - sHw
  change -111 ≤ expB - Int.ofNat (115 - diff.log2)
  have hDiffPos : 0 < diff := by change sHw < sigB * 8 at hLtHw; dsimp only [diff]; omega
  have hDiffNe : diff ≠ 0 := Nat.ne_of_gt hDiffPos
  by_cases hRem0 : remS = 0
  · have hsHwQ : sHw = qS := by dsimp only [sHw]; simp [hRem0]
    by_cases hGe4 : 4 ≤ expB
    · rw [Int.ofNat_eq_natCast]; omega
    · have hDvdB8 : 2 ^ (4 - expB).toNat ∣ sigB * 8 := by
        by_cases hb0 : (f128Exp big).toNat = 0
        · have ⟨hExpBLe0, _, hDvdB0⟩ := hB0 hb0
          have h1 : (4 - expB).toNat = (1 - expB).toNat + 3 := by omega
          rw [h1, Nat.pow_add, show (2 : Nat) ^ 3 = 8 from rfl]
          exact Nat.mul_dvd_mul_right hDvdB0 8
        · have hExpBGe1 : 1 ≤ expB := by have := (hBne hb0).1; omega
          refine Nat.dvd_trans (Nat.pow_dvd_pow 2 (show (4 - expB).toNat ≤ 3 by omega)) ?_
          exact Nat.dvd_mul_left 8 sigB
      have hDvdS8 : 2 ^ ((4 - expB).toNat + align) ∣ sigS * 8 := by
        by_cases hS0' : (f128Exp small).toNat = 0
        · have ⟨hExpSLe0, _, hDvdS0⟩ := hS0 hS0'
          have h1 : (4 - expB).toNat + align = (1 - expS).toNat + 3 := by dsimp only [align]; omega
          rw [h1, Nat.pow_add, show (2 : Nat) ^ 3 = 8 from rfl]
          exact Nat.mul_dvd_mul_right hDvdS0 8
        · have hExpSGe1 : 1 ≤ expS := by have := (hSne hS0').1; omega
          have h1 : (4 - expB).toNat + align ≤ 3 := by dsimp only [align]; omega
          exact Nat.dvd_trans (Nat.pow_dvd_pow 2 h1) (Nat.dvd_mul_left 8 sigS)
      have hDvdQ : 2 ^ (4 - expB).toNat ∣ qS := by
        rcases hDvdS8 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        dsimp only [qS]
        rw [hk, Nat.pow_add, Nat.mul_right_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos align)]
      have hDvdDiff : 2 ^ (4 - expB).toNat ∣ diff := by
        dsimp only [diff]; rw [hsHwQ]; exact Nat.dvd_sub hDvdB8 hDvdQ
      have hGePow : 2 ^ (4 - expB).toNat ≤ diff := Nat.le_of_dvd hDiffPos hDvdDiff
      have hLogGe : (4 - expB).toNat ≤ Nat.log2 diff := (Nat.le_log2 hDiffNe).mpr hGePow
      rw [Int.ofNat_eq_natCast]; omega
  · -- remS ≠ 0: shiftS + 4 ≤ align, so expB ≥ 2 and diff > 2^114 so sh ≤ 1
    have hAlignGe4 : shiftS + 4 ≤ align := by
      apply Classical.byContradiction; intro hlt
      have hLe : align ≤ shiftS + 3 := by omega
      have hDvd8 : 2 ^ (shiftS + 3) ∣ sigS * 8 := by
        rw [Nat.pow_add, show (2 : Nat) ^ 3 = 8 from rfl]
        exact Nat.mul_dvd_mul_right hDvdS 8
      exact hRem0 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hLe) hDvd8))
    have hExpBGe2 : 2 ≤ expB := by
      by_cases hS0' : (f128Exp small).toNat = 0
      · have hShS : shiftS = (1 - expS).toNat := by simp [shiftS, hS0']
        have := (hS0 hS0').1; dsimp only [align] at hAlignGe4; omega
      · have := (hSne hS0').1; dsimp only [align] at hAlignGe4; omega
    have hPow16 : 16 ≤ 2 ^ align := by
      rw [show (16 : Nat) = 2 ^ 4 from rfl]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hqSLt112 : qS < 2 ^ 112 := by
      refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos align)).mpr ?_
      have h2116 : (2 : Nat) ^ 116 = 2 ^ 113 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
      have h1 : sigS * 8 < 2 ^ 116 := by rw [h2116]; omega
      have h2 : 2 ^ 116 ≤ 2 ^ 112 * 2 ^ align := by
        rw [show (2 : Nat) ^ 116 = 2 ^ 112 * 16 from by rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]]
        exact Nat.mul_le_mul_left _ hPow16
      omega
    have hOrProps := nat_or_bit0_props qS true
    have hsHwLt112 : sHw < 2 ^ 112 := by
      have hEven : (2 : Nat) ^ 112 % 2 = 0 := by rw [Nat.pow_succ 2 111, Nat.mul_mod_left]
      dsimp only [sHw]; simp only [ne_eq, hRem0, not_false_eq_true, ↓reduceIte]
      have hp := hOrProps.2.2.2.2 rfl; simp only [↓reduceIte] at hp
      by_cases he : qS % 2 = 0
      · rw [hp.1 he]; omega
      · rw [hp.2 (by omega)]; exact hqSLt112
    have hDiffGt114 : 2 ^ 114 < diff := by
      have h2115 : (2 : Nat) ^ 115 = 2 ^ 112 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
      have hBGe : 2 ^ 115 ≤ sigB * 8 := by rw [h2115]; omega
      have h115 : (2 : Nat) ^ 115 = 2 ^ 114 + 2 ^ 114 := by rw [Nat.pow_succ, Nat.mul_two]
      have h114 : (2 : Nat) ^ 114 = 4 * 2 ^ 112 := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
      have hpos := Nat.two_pow_pos 112
      dsimp only [diff]; omega
    have hLogGe : 114 ≤ Nat.log2 diff := (Nat.le_log2 hDiffNe).mpr (Nat.le_of_lt hDiffGt114)
    rw [Int.ofNat_eq_natCast]; omega

private theorem bv64_sign_mask_eq (hi : BitVec 64) :
    hi &&& 0x8000000000000000#64 = if hi.msb then 0x8000000000000000#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  rw [BitVec.getLsbD_and]
  by_cases h63 : i = 63
  · subst h63
    have h1 : (0x8000000000000000#64 : BitVec 64).getLsbD 63 = true := by decide
    have h2 : hi.getLsbD 63 = hi.msb := by simp [BitVec.msb_eq_getLsbD_last]
    rw [h1, h2, Bool.and_true]
    cases hi.msb <;> decide
  · have h1 : (0x8000000000000000#64 : BitVec 64).getLsbD i = false := by
      have : (0x8000000000000000#64 : BitVec 64) = 1#64 <<< 63 := by decide
      rw [this, BitVec.getLsbD_shiftLeft]
      simp [show i < 63 by omega]
    rw [h1, Bool.and_false]
    cases hi.msb
    · simp
    · simp only [↓reduceIte]; exact h1.symm

private theorem bv64_sign_ne_zero_iff (x : BitVec 64) :
    (x &&& 0x8000000000000000#64 != 0#64) = true ↔ x.msb = true := by
  rw [bv64_sign_mask_eq x]
  cases x.msb <;> decide

private theorem bv64_sign_eq_zero_iff (x : BitVec 64) :
    (x &&& 0x8000000000000000#64 == 0#64) = true ↔ x.msb = false := by
  rw [bv64_sign_mask_eq x]
  cases x.msb <;> decide

private theorem wpBlk_b7 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b big small : BitVec 128)
    (hAddEq : f128Add a b = f128Add big small)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (hAlignLe : (normF128 big).2 - (normF128 small).2 ≤ 127)
    (exp64 bigHi signXor bigSigLo bigHiShl3 sLo sHi : BitVec 64)
    (hExpVal : exp64.extractLsb' 0 32 = BitVec.ofInt 32 (normF128 big).2)
    (hBigMsb : bigHi.msb = big.msb)
    (hXorMsb : signXor.msb = (big.msb != small.msb))
    (hBig116 : (bigHiShl3 ||| 0x8000000000000#64).toNat * 2 ^ 64 + (bigSigLo <<< 3).toNat = (normF128 big).1 * 8)
    (hSHw : let align := ((normF128 big).2 - (normF128 small).2).toNat
      let qS := ((normF128 small).1 * 8) / 2 ^ align
      let remS := ((normF128 small).1 * 8) % 2 ^ align
      sHi.toNat * 2 ^ 64 + sLo.toNat = (qS ||| (if remS ≠ 0 then 1 else 0))) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 7
        [.int .w64 exp64, .int .w64 bigHi, .int .w64 signXor, .int .w64 bigSigLo,
         .int .w64 bigHiShl3, .int .w64 (ab 0 + 128#64), .int .w64 sLo, .int .w64 sHi] := by
  dsimp only at hSHw
  rcases normF128_props big hbZ hbI hbN with ⟨hSigBLo, hSigBHi, hExpBLo, hExpBHi, _, _⟩
  rcases normF128_props small hsZ hsI hsN with ⟨_, hSigSHi, _, _, _, _⟩
  have h2115 : (2 : Nat) ^ 115 = 2 ^ 112 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
  have h2116 : (2 : Nat) ^ 116 = 2 ^ 113 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
  have hB115 : 2 ^ 115 ≤ (normF128 big).1 * 8 := by rw [h2115]; omega
  have hB116 : (normF128 big).1 * 8 < 2 ^ 116 := by rw [h2116]; omega
  have hSignMask : bigHi &&& 0x8000000000000000#64 = if big.msb then 0x8000000000000000#64 else 0#64 := by
    rw [bv64_sign_mask_eq, hBigMsb]
  let align := ((normF128 big).2 - (normF128 small).2).toNat
  let qS := ((normF128 small).1 * 8) / 2 ^ align
  let remS := ((normF128 small).1 * 8) % 2 ^ align
  let sHw := qS ||| (if remS ≠ 0 then 1 else 0)
  have hsHwLt116 : sHw < 2 ^ 116 := by
    have hqLt : qS < 2 ^ 116 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by rw [h2116]; omega)
    have hEven : (2 : Nat) ^ 116 % 2 = 0 := by rw [Nat.pow_succ 2 115, Nat.mul_mod_left]
    have hOr := nat_or_bit0_props qS true
    dsimp only [sHw]
    by_cases hr : remS ≠ 0
    · simp only [ne_eq, hr, not_false_eq_true, ↓reduceIte]
      have hp := hOr.2.2.2.2 rfl; simp only [↓reduceIte] at hp
      by_cases he : qS % 2 = 0
      · rw [hp.1 he]; omega
      · rw [hp.2 (by omega)]; exact hqLt
    · simp only [hr, ↓reduceIte, Nat.or_zero]; exact hqLt
  prog_steps_block
  split
  · case isTrue hCond =>
    -- Opposite sign -> b18
    have hOpp : big.msb ≠ small.msb := by
      have h1 := (bv64_sign_ne_zero_iff signXor).mp hCond
      rw [hXorMsb] at h1
      cases hm1 : big.msb <;> cases hm2 : small.msb <;> simp_all
    have hsHwLeB : sHw ≤ (normF128 big).1 * 8 := by
      rcases f128Add_finite_align_le_127 big small hbZ hbI hbN hsZ hsI hsN hle hAlignLe with ⟨_, _, _, hSigLe, _, _, _, _, _⟩
      by_cases ha0 : align = 0
      · have hPow1 : (2 : Nat) ^ align = 1 := by rw [ha0]
        have h1 : (normF128 small).1 ≤ (normF128 big).1 := by
          change (normF128 small).1 ≤ (normF128 big).1 * 2 ^ align at hSigLe
          rw [hPow1, Nat.mul_one] at hSigLe; exact hSigLe
        have hqEq : qS = (normF128 small).1 * 8 := by dsimp only [qS]; rw [hPow1, Nat.div_one]
        have hrEq : remS = 0 := by dsimp only [remS]; rw [hPow1, Nat.mod_one]
        dsimp only [sHw]; rw [hqEq, hrEq]; simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.or_zero]; omega
      · have h2 : 2 ≤ 2 ^ align := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ align by omega); simpa using this
        have hqLt : qS < 2 ^ 115 := by
          refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos align)).mpr ?_
          have h1 : (normF128 small).1 * 8 < 2 ^ 116 := by rw [h2116]; omega
          have h2' : 2 ^ 116 ≤ 2 ^ 115 * 2 ^ align := by
            rw [Nat.pow_succ 2 115]; exact Nat.mul_le_mul_left _ h2
          omega
        have hEven : (2 : Nat) ^ 115 % 2 = 0 := by rw [Nat.pow_succ 2 114, Nat.mul_mod_left]
        have hOr := nat_or_bit0_props qS true
        have hsLt : sHw < 2 ^ 115 := by
          dsimp only [sHw]
          by_cases hr : remS ≠ 0
          · simp only [ne_eq, hr, not_false_eq_true, ↓reduceIte]
            have hp := hOr.2.2.2.2 rfl; simp only [↓reduceIte] at hp
            by_cases he : qS % 2 = 0
            · rw [hp.1 he]; omega
            · rw [hp.2 (by omega)]; exact hqLt
          · simp only [hr, ↓reduceIte, Nat.or_zero]; exact hqLt
        omega
    refine wpBlk_b18 onExit pl ab a b big.msb ((normF128 big).1 * 8) sHw (normF128 big).2
      exp64 (bigHi &&& 0x8000000000000000#64) (bigSigLo <<< 3) (bigHiShl3 ||| 0x8000000000000#64) sLo sHi
      hExpBLo hExpBHi hExpVal hSignMask hBig116 hB115 hB116 hSHw hsHwLeB ?_ ?_
    · intro hEq
      have hCancel := f128Add_cancel_eq_posZero big small hbZ hbI hbN hsZ hsI hsN hle hOpp hAlignLe hEq
      exact f128ResultEq_of_eq (by rw [hAddEq, hCancel])
    · intro hLt
      refine ⟨expB_sub_sh_ge_neg111 big small hbZ hbI hbN hsZ hsI hsN hle hAlignLe hLt, ?_⟩
      have hEq := hwPackF128_align_le_127_opp big small hbZ hbI hbN hsZ hsI hsN hle hOpp hAlignLe (Nat.ne_of_gt hLt)
      exact f128ResultEq_of_eq (by rw [hAddEq]; exact hEq.symm)
  · case isFalse hCond =>
    -- Same sign -> b8
    have hSame : big.msb = small.msb := by
      have hF : (signXor &&& 0x8000000000000000#64 != 0#64) = false := by
        cases h : (signXor &&& 0x8000000000000000#64 != 0#64)
        · rfl
        · exact absurd h hCond
      have hMsbF : signXor.msb = false := by
        cases h : signXor.msb
        · rfl
        · have := (bv64_sign_ne_zero_iff signXor).mpr h; rw [this] at hF; cases hF
      rw [hXorMsb] at hMsbF
      cases hm1 : big.msb <;> cases hm2 : small.msb <;> simp_all
    have hEq := hwPackF128_align_le_127_same big small hbZ hbI hbN hsZ hsI hsN hle hSame hAlignLe
    refine wpBlk_b8 onExit pl ab a b big.msb ((normF128 big).1 * 8) sHw (normF128 big).2
      exp64 (bigHi &&& 0x8000000000000000#64) (bigSigLo <<< 3) (bigHiShl3 ||| 0x8000000000000#64) sLo sHi
      hExpBLo hExpBHi hExpVal hSignMask hBig116 hB115 hB116 hSHw hsHwLt116 ?_
    refine f128ResultEq_of_eq ?_
    rw [hAddEq, ← hEq]
    change (if (normF128 big).1 * 8 + sHw < 2 ^ 116 then
        hwPackF128 big.msb ((normF128 big).1 * 8 + sHw) (normF128 big).2
      else hwPackF128 big.msb (((normF128 big).1 * 8 + sHw) / 2 ||| ((normF128 big).1 * 8 + sHw) % 2) ((normF128 big).2 + 1)) =
      if 2 ^ 116 ≤ (normF128 big).1 * 8 + sHw then
        hwPackF128 big.msb (((normF128 big).1 * 8 + sHw) / 2 ||| sHw % 2) ((normF128 big).2 + 1)
      else hwPackF128 big.msb ((normF128 big).1 * 8 + sHw) (normF128 big).2
    by_cases hc : 2 ^ 116 ≤ (normF128 big).1 * 8 + sHw
    · have hNotLt : ¬ ((normF128 big).1 * 8 + sHw < 2 ^ 116) := by omega
      have hMod2 : ((normF128 big).1 * 8 + sHw) % 2 = sHw % 2 := by omega
      simp only [hc, hNotLt, ↓reduceIte, hMod2]
    · have hLt : (normF128 big).1 * 8 + sHw < 2 ^ 116 := by omega
      simp only [hc, hLt, ↓reduceIte]

private theorem b6_sticky_shr_pure (sHi116 sLo116 : BitVec 64) (align32 : BitVec 32)
    (sigS8 align : Nat)
    (hPair : sHi116.toNat * 2 ^ 64 + sLo116.toNat = sigS8)
    (hAlign1 : 1 ≤ align) (hAlign127 : align ≤ 127)
    (hAlign32 : align32 = BitVec.ofNat 32 align) :
    let align64 : BitVec 64 := BitVec.zeroExtend 64 align32
    let neg32 : BitVec 32 := (0#32 - align32) &&& 127#32
    let neg64 : BitVec 64 := BitVec.zeroExtend 64 neg32
    let qHi : BitVec 64 := if (align64 &&& 64#64 != 0#64) = true then 0#64 else sHi116 >>> (align64.toNat % 64)
    let qLo : BitVec 64 :=
      if (align64 &&& 64#64 != 0#64) = true then sHi116 >>> (align64.toNat % 64)
      else sHi116 <<< 1 <<< ((BitVec.zeroExtend 64 (~~~align32)).toNat % 64) ||| sLo116 >>> (align64.toNat % 64)
    let stLo : BitVec 64 := if (neg64 &&& 64#64 != 0#64) = true then 0#64 else sLo116 <<< (neg64.toNat % 64)
    let stHi : BitVec 64 :=
      if (neg64 &&& 64#64 != 0#64) = true then sLo116 <<< (neg64.toNat % 64)
      else sHi116 <<< (neg64.toNat % 64) ||| sLo116 >>> 1 >>> ((BitVec.zeroExtend 64 (align32 - 1#32)).toNat % 64)
    let sticky : BitVec 64 := BitVec.zeroExtend 64 (if ((stLo ||| stHi) == 0#64) = true then 0#32 else 1#32)
    qHi.toNat * 2 ^ 64 + (qLo ||| sticky).toNat =
      (sigS8 / 2 ^ align) ||| (if sigS8 % 2 ^ align ≠ 0 then 1 else 0) := by
  intro align64 neg32 neg64 qHi qLo stLo stHi sticky
  have hAl64 : align64 = BitVec.ofNat 64 align := by
    dsimp only [align64]; rw [hAlign32]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : align < 2 ^ 32), Nat.mod_eq_of_lt (by omega : align < 2 ^ 64)]
  have hAlMod : align64.toNat % 64 = align % 64 := by
    rw [hAl64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : align < 2 ^ 64)]
  have hAlBit6 : (align64 &&& 64#64 != 0#64) = decide (64 ≤ align) := by
    rw [hAl64]; exact bv64_bit6_ne_zero align (by omega)
  have hNotAl : (BitVec.zeroExtend 64 (~~~align32)).toNat % 64 = 63 - align % 64 := by
    rw [hAlign32, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : align < 2 ^ 32)]
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 1 - align < 2 ^ 64)]; omega
  have hNeg64 : neg64 = BitVec.ofNat 64 (128 - align) := by
    dsimp only [neg64, neg32]; rw [hAlign32]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_sub,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (127 : Nat) % 2 ^ 32 = 2 ^ 7 - 1 by decide, nat_and_pow2_sub1,
      Nat.mod_eq_of_lt (by omega : align < 2 ^ 32), show (0 : Nat) % 2 ^ 32 = 0 from rfl, Nat.add_zero]
    have h1 : (2 ^ 32 - align) % 2 ^ 32 = 2 ^ 32 - align := Nat.mod_eq_of_lt (by omega)
    have h2 : (2 ^ 32 - align) % 2 ^ 7 = 128 - align := by
      have : (2 : Nat) ^ 32 - align = (2 ^ 25 - 1) * 2 ^ 7 + (128 - align) := by omega
      rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2, Nat.mod_eq_of_lt (by omega : 128 - align < 2 ^ 64)]
  have hNegMod : neg64.toNat % 64 = (128 - align) % 64 := by
    rw [hNeg64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 128 - align < 2 ^ 64)]
  have hNegBit6 : (neg64 &&& 64#64 != 0#64) = decide (64 ≤ 128 - align) := by
    rw [hNeg64]; exact bv64_bit6_ne_zero (128 - align) (by omega)
  have hAlSub1 : (BitVec.zeroExtend 64 (align32 - 1#32)).toNat % 64 = (align - 1) % 64 := by
    rw [hAlign32, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : align < 2 ^ 32), show (1 : Nat) % 2 ^ 32 = 1 by decide]
    have h1 : (2 ^ 32 - 1 + align) % 2 ^ 32 = align - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega : align - 1 < 2 ^ 64)]
  have hShr := shr128_pair sHi116 sLo116 align hAlign1 (by omega)
  dsimp only at hShr; rw [hPair] at hShr
  have hQPair : qHi.toNat * 2 ^ 64 + qLo.toNat = sigS8 / 2 ^ align := by
    dsimp only [qHi, qLo]; rw [hAlBit6, hAlMod, hNotAl]
    by_cases h64 : 64 ≤ align <;> simp [h64] at hShr ⊢ <;> exact hShr
  have hStickyIff := sticky_shl_ne_zero_iff sHi116 sLo116 align hAlign1 hAlign127
  dsimp only at hStickyIff; rw [hPair] at hStickyIff
  have hStEq : (stLo ||| stHi ≠ 0#64) ↔ sigS8 % 2 ^ align ≠ 0 := by
    have h1 : stLo = if 64 ≤ 128 - align then 0#64 else sLo116 <<< ((128 - align) % 64) := by
      dsimp only [stLo]; rw [hNegBit6, hNegMod]; by_cases h : 64 ≤ 128 - align <;> simp [h]
    have h2 : stHi = if 64 ≤ 128 - align then sLo116 <<< ((128 - align) % 64)
        else sHi116 <<< ((128 - align) % 64) ||| (sLo116 >>> 1) >>> ((align - 1) % 64) := by
      dsimp only [stHi]; rw [hNegBit6, hNegMod, hAlSub1]; by_cases h : 64 ≤ 128 - align <;> simp [h]
    rw [h1, h2]; exact hStickyIff
  have hStickyNat : sticky.toNat = if sigS8 % 2 ^ align ≠ 0 then 1 else 0 := by
    dsimp only [sticky]
    by_cases hr : sigS8 % 2 ^ align ≠ 0
    · have hne : stLo ||| stHi ≠ 0#64 := hStEq.mpr hr
      have hbeq : ((stLo ||| stHi) == 0#64) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ne_eq, hr, not_false_eq_true]; decide
    · have heq : stLo ||| stHi = 0#64 := Classical.byContradiction fun h => hr (hStEq.mp h)
      have hbeq : ((stLo ||| stHi) == 0#64) = true := beq_iff_eq.mpr heq
      simp only [hbeq, ↓reduceIte, hr]; decide
  have hMod2 : qLo.toNat % 2 = (sigS8 / 2 ^ align) % 2 := by
    rw [← hQPair, show (2 : Nat) ^ 64 = 2 ^ 63 * 2 from Nat.pow_succ 2 63,
      ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
  have hOr1 := nat_or_bit0_props qLo.toNat true
  have hOr2 := nat_or_bit0_props (sigS8 / 2 ^ align) true
  rw [BitVec.toNat_or, hStickyNat]
  by_cases hr : sigS8 % 2 ^ align ≠ 0
  · simp only [ne_eq, hr, not_false_eq_true, ↓reduceIte]
    have hp1 := hOr1.2.2.2.2 rfl
    have hp2 := hOr2.2.2.2.2 rfl
    simp only [↓reduceIte] at hp1 hp2
    by_cases he : (sigS8 / 2 ^ align) % 2 = 0
    · rw [hp1.1 (by omega), hp2.1 he, ← Nat.add_assoc, hQPair]
    · rw [hp1.2 (by omega), hp2.2 (by omega), hQPair]
  · simp only [hr, ↓reduceIte, Nat.or_zero]; exact hQPair

private theorem wpBlk_b4 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b big small : BitVec 128)
    (hAddEq : f128Add a b = f128Add big small)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (bigExp64 bigHi aHi bHi bigSigLo bigSigHi smallSigLo smallExp64 smallSigHi : BitVec 64)
    (hBigExp : bigExp64.extractLsb' 0 32 = BitVec.ofInt 32 (normF128 big).2)
    (hSmallExp : smallExp64.extractLsb' 0 32 = BitVec.ofInt 32 (normF128 small).2)
    (hBigMsb : bigHi.msb = big.msb)
    (hXorMsb : (bHi ^^^ aHi).msb = (big.msb != small.msb))
    (hBig116 : ((bigSigLo >>> 61 ||| bigSigHi <<< 3) ||| 0x8000000000000#64).toNat * 2 ^ 64 +
      (bigSigLo <<< 3).toNat = (normF128 big).1 * 8)
    (hSmall116 : ((smallSigLo >>> 61 ||| smallSigHi <<< 3) ||| 0x8000000000000#64).toNat * 2 ^ 64 +
      (smallSigLo <<< 3).toNat = (normF128 small).1 * 8) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 4
        [.int .w64 bigExp64, .int .w64 bigHi, .int .w64 aHi, .int .w64 bHi,
         .int .w64 bigSigLo, .int .w64 bigSigHi, .int .w64 (ab 0 + 128#64),
         .int .w64 smallSigLo, .int .w64 smallExp64, .int .w64 smallSigHi] := by
  rcases normF128_props big hbZ hbI hbN with ⟨hSigBLo, hSigBHi, hExpBLo, hExpBHi, _, _⟩
  rcases normF128_props small hsZ hsI hsN with ⟨_, _, hExpSLo, hExpSHi, _, _⟩
  have hMono := normF128_mono hsZ hsI hsN hbZ hbI hbN hle
  have hExpLe : (normF128 small).2 ≤ (normF128 big).2 := hMono.1
  let align : Nat := ((normF128 big).2 - (normF128 small).2).toNat
  have hAlignLt : align < 40000 := by dsimp only [align]; omega
  have hSubAlign : BitVec.truncate 32 bigExp64 - BitVec.truncate 32 smallExp64 = BitVec.ofNat 32 align := by
    have h1 : BitVec.truncate 32 bigExp64 = BitVec.ofInt 32 (normF128 big).2 := hBigExp
    have h2 : BitVec.truncate 32 smallExp64 = BitVec.ofInt 32 (normF128 small).2 := hSmallExp
    rw [h1, h2, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
    have h3 : (normF128 big).2 + -(normF128 small).2 = (align : Int) := by dsimp only [align]; omega
    rw [h3]; rfl
  prog_steps_block
  split
  · case isTrue hEq0 =>
    have hAlign0 : align = 0 := by
      have hEqTrunc : BitVec.truncate 32 bigExp64 = BitVec.truncate 32 smallExp64 := by simpa using hEq0
      have h1 : BitVec.truncate 32 bigExp64 - BitVec.truncate 32 smallExp64 = 0#32 := by rw [hEqTrunc, BitVec.sub_self]
      rw [hSubAlign] at h1
      have h2 := congrArg BitVec.toNat h1
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h2
      rw [Nat.mod_eq_of_lt (by omega : align < 2 ^ 32)] at h2; exact h2
    have hPow1 : (2 : Nat) ^ align = 1 := by rw [hAlign0]
    have hSHw : ((smallSigLo >>> 61 ||| smallSigHi <<< 3) ||| 0x8000000000000#64).toNat * 2 ^ 64 +
        (smallSigLo <<< 3).toNat =
        ((normF128 small).1 * 8) / 2 ^ align ||| (if ((normF128 small).1 * 8) % 2 ^ align ≠ 0 then 1 else 0) := by
      rw [hPow1, Nat.div_one, Nat.mod_one]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.or_zero]
      exact hSmall116
    exact wpBlk_b7 onExit pl ab a b big small hAddEq hbZ hbI hbN hsZ hsI hsN hle
      (by dsimp only [align] at hAlign0; omega)
      bigExp64 bigHi (bHi ^^^ aHi) bigSigLo (bigSigLo >>> 61 ||| bigSigHi <<< 3)
      (smallSigLo <<< 3) ((smallSigLo >>> 61 ||| smallSigHi <<< 3) ||| 0x8000000000000#64)
      hBigExp hBigMsb hXorMsb hBig116 hSHw
  · case isFalse hNe0 =>
    have hAlignGe1 : 1 ≤ align := by
      by_cases h0 : align = 0
      · exfalso; apply hNe0
        have hSub0 : BitVec.truncate 32 bigExp64 - BitVec.truncate 32 smallExp64 = 0#32 := by
          rw [hSubAlign, h0]
        have hEqT : BitVec.truncate 32 bigExp64 = BitVec.truncate 32 smallExp64 := by
          have := congrArg (· + BitVec.truncate 32 smallExp64) hSub0
          rw [BitVec.sub_add_cancel, BitVec.zero_add] at this
          exact this
        simp [hEqT]
      · omega
    prog_steps_block
    split
    · case isTrue hGt127 =>
      have hAlignGe128 : (normF128 big).2 - (normF128 small).2 ≥ 128 := by
        have h1 : (127#32 : BitVec 32).ult (BitVec.ofNat 32 align) = true := by
          rw [← hSubAlign]; simpa using hGt127
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h1
        rw [Nat.mod_eq_of_lt (by omega : align < 2 ^ 32)] at h1
        dsimp only [align] at h1; omega
      have h2115 : (2 : Nat) ^ 115 = 2 ^ 112 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
      have h2116 : (2 : Nat) ^ 116 = 2 ^ 113 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
      have hB115 : 2 ^ 115 ≤ (normF128 big).1 * 8 := by rw [h2115]; omega
      have hB116 : (normF128 big).1 * 8 < 2 ^ 116 := by rw [h2116]; omega
      have hSignMask : bigHi &&& 0x8000000000000000#64 = if big.msb then 0x8000000000000000#64 else 0#64 := by
        rw [bv64_sign_mask_eq, hBigMsb]
      prog_steps_block
      split
      · case isTrue _ =>
        have hNoCarry : ¬ (2 ^ 116 ≤ (normF128 big).1 * 8 + 1) := by omega
        have hEq := hwPackF128_align_ge_128_same big small hbZ hbI hbN hsZ hsI hsN hAlignGe128
        refine wpBlk_b8 onExit pl ab a b big.msb ((normF128 big).1 * 8) 1 (normF128 big).2
          bigExp64 (bigHi &&& 0x8000000000000000#64) (bigSigLo <<< 3)
          ((bigSigLo >>> 61 ||| bigSigHi <<< 3) ||| 0x8000000000000#64) 1#64 0#64
          hExpBLo hExpBHi hBigExp hSignMask hBig116 hB115 hB116 (by decide) (by decide) ?_
        simp only [hNoCarry, ↓reduceIte]
        exact f128ResultEq_of_eq (by rw [hAddEq]; exact hEq.symm)
      · case isFalse _ =>
        have hEq := hwPackF128_align_ge_128_opp big small hbZ hbI hbN hsZ hsI hsN hAlignGe128
        have hDiffGe : 2 ^ 114 < (normF128 big).1 * 8 - 1 := by
          have h115 : (2 : Nat) ^ 115 = 2 ^ 114 + 2 ^ 114 := by rw [Nat.pow_succ, Nat.mul_two]
          have hpos : 1 < (2 : Nat) ^ 114 := by decide
          omega
        have hLogGe114 : 114 ≤ Nat.log2 ((normF128 big).1 * 8 - 1) :=
          (Nat.le_log2 (by omega)).mpr (Nat.le_of_lt hDiffGe)
        have hLogLe115 : Nat.log2 ((normF128 big).1 * 8 - 1) ≤ 115 :=
          Nat.lt_succ_iff.mp ((Nat.log2_lt (by omega)).mpr (by omega))
        refine wpBlk_b18 onExit pl ab a b big.msb ((normF128 big).1 * 8) 1 (normF128 big).2
          bigExp64 (bigHi &&& 0x8000000000000000#64) (bigSigLo <<< 3)
          ((bigSigLo >>> 61 ||| bigSigHi <<< 3) ||| 0x8000000000000#64) 1#64 0#64
          hExpBLo hExpBHi hBigExp hSignMask hBig116 hB115 hB116 (by decide) (by omega)
          (fun h => by omega) ?_
        intro _
        refine ⟨by rw [Int.ofNat_eq_natCast]; omega, ?_⟩
        by_cases h115 : Nat.log2 ((normF128 big).1 * 8 - 1) = 115
        · have hSh0 : 115 - Nat.log2 ((normF128 big).1 * 8 - 1) = 0 := by omega
          have hGt : 2 ^ 112 < (normF128 big).1 := by
            have hge := Nat.log2_self_le (n := (normF128 big).1 * 8 - 1) (by omega)
            rw [h115, h2115] at hge; omega
          have hNe : (normF128 big).1 ≠ 2 ^ 112 := by omega
          simp only [hNe, ↓reduceIte] at hEq
          rw [hSh0, Nat.pow_zero, Nat.mul_one, show Int.ofNat 0 = 0 from rfl, Int.sub_zero]
          exact f128ResultEq_of_eq (by rw [hAddEq]; exact hEq.symm)
        · have h114 : Nat.log2 ((normF128 big).1 * 8 - 1) = 114 := by omega
          have hSh1 : 115 - Nat.log2 ((normF128 big).1 * 8 - 1) = 1 := by omega
          have hEq2112 : (normF128 big).1 = 2 ^ 112 := by
            have hlt := Nat.lt_log2_self (n := (normF128 big).1 * 8 - 1)
            rw [h114, show (114 : Nat) + 1 = 115 from rfl, h2115] at hlt; omega
          simp only [hEq2112, ↓reduceIte] at hEq
          rw [hSh1, Nat.pow_one, show Int.ofNat 1 = 1 from rfl, hEq2112, ← h2115]
          have hMul2 : (2 ^ 115 - 1) * 2 = 2 ^ 116 - 2 := by
            rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_succ]
          rw [hMul2]
          exact f128ResultEq_of_eq (by rw [hAddEq]; exact hEq.symm)
    · case isFalse hLe127 =>
      have hAlignLe127 : (normF128 big).2 - (normF128 small).2 ≤ 127 := by
        have hF : (127#32 : BitVec 32).ult (BitVec.ofNat 32 align) = false := by
          cases h : (127#32 : BitVec 32).ult (BitVec.ofNat 32 align)
          · rfl
          · exfalso; apply hLe127; rw [hSubAlign]; simpa using h
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hF
        rw [Nat.mod_eq_of_lt (by omega : align < 2 ^ 32)] at hF
        dsimp only [align] at hF; omega
      prog_enter
      prog_pure_n 16
      prog_pure_n 16
      prog_pure_n 17
      prog_steps 2
      have hB6 := b6_sticky_shr_pure
        ((smallSigLo >>> 61 ||| smallSigHi <<< 3) ||| 0x8000000000000#64) (smallSigLo <<< 3)
        (BitVec.truncate 32 bigExp64 - BitVec.truncate 32 smallExp64)
        ((normF128 small).1 * 8) align hSmall116 hAlignGe1 (by dsimp only [align]; omega) hSubAlign
      exact wpBlk_b7 onExit pl ab a b big small hAddEq hbZ hbI hbN hsZ hsI hsN hle hAlignLe127
        bigExp64 bigHi (bHi ^^^ aHi) bigSigLo (bigSigLo >>> 61 ||| bigSigHi <<< 3) _ _
        hBigExp hBigMsb hXorMsb hBig116 hB6

private theorem evalSbbBorrow_special_iff (x : BitVec 128) :
    let lo := x.extractLsb' 0 64
    let absHi := x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64
    let c : BitVec 64 := 0x8001000000000000#64
    evalSbbBorrow .w64 (absHi + c) c (lo.ult 1#64) = true ↔
      (f128IsZero x = true ∨ f128IsInf x = true ∨ f128IsNaN x = true) := by
  have hSp := special_guard_iff x
  dsimp only at hSp ⊢
  rw [← hSp]
  unfold evalSbbBorrow
  simp only [decide_eq_true_eq]
  have hIte : (if (x.extractLsb' 0 64).ult 1#64 = true then (1 : Nat) else 0) =
      (if 1#64 ≤ x.extractLsb' 0 64 then 0 else 1) := by
    by_cases h : 1#64 ≤ x.extractLsb' 0 64
    · have hf : (x.extractLsb' 0 64).ult 1#64 = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not]; rw [BitVec.le_def] at h; omega
      simp [h, hf]
    · have ht : (x.extractLsb' 0 64).ult 1#64 = true := by
        simp only [BitVec.ult, decide_eq_true_eq]; rw [BitVec.le_def] at h; omega
      simp [h, ht]
  rw [hIte]

private theorem evalSbbBorrow_nan_iff (x : BitVec 128) :
    let lo := x.extractLsb' 0 64
    let absHi := x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64
    evalSbbBorrow .w64 absHi 0x7fff000000000000#64 (lo.ult 1#64) = true ↔
      f128IsNaN x = false := by
  have hNan := nan_guard_iff x
  dsimp only at hNan ⊢
  rw [← hNan]
  unfold evalSbbBorrow
  simp only [decide_eq_true_eq]
  have hIte : (if (x.extractLsb' 0 64).ult 1#64 = true then (1 : Nat) else 0) =
      (if 1#64 ≤ x.extractLsb' 0 64 then 0 else 1) := by
    by_cases h : 1#64 ≤ x.extractLsb' 0 64
    · have hf : (x.extractLsb' 0 64).ult 1#64 = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not]; rw [BitVec.le_def] at h; omega
      simp [h, hf]
    · have ht : (x.extractLsb' 0 64).ult 1#64 = true := by
        simp only [BitVec.ult, decide_eq_true_eq]; rw [BitVec.le_def] at h; omega
      simp [h, ht]
  rw [hIte]

private theorem evalSbbBorrow_mag_lt_iff (a b : BitVec 128) :
    let absHiA := a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64
    let absHiB := b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64
    let loA := a.extractLsb' 0 64
    let loB := b.extractLsb' 0 64
    evalSbbBorrow .w64 absHiA absHiB (loA.ult loB) = true ↔
      (f128Abs a).toNat < (f128Abs b).toNat := by
  have hMag := mag_lt_iff a b
  dsimp only at hMag ⊢
  rw [← hMag]
  unfold evalSbbBorrow
  simp only [decide_eq_true_eq]
  have hIte : (if (a.extractLsb' 0 64).ult (b.extractLsb' 0 64) = true then (1 : Nat) else 0) =
      (if b.extractLsb' 0 64 ≤ a.extractLsb' 0 64 then 0 else 1) := by
    by_cases h : b.extractLsb' 0 64 ≤ a.extractLsb' 0 64
    · have hf : (a.extractLsb' 0 64).ult (b.extractLsb' 0 64) = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not]; rw [BitVec.le_def] at h; omega
      simp [h, hf]
    · have ht : (a.extractLsb' 0 64).ult (b.extractLsb' 0 64) = true := by
        simp only [BitVec.ult, decide_eq_true_eq]; rw [BitVec.le_def] at h; omega
      simp [h, ht]
  rw [hIte]

private theorem ubfx_48_15_eq_exp (x : BitVec 128) :
    let hi := x.extractLsb' 64 64
    ((hi >>> 48) &&& 0x7fff#64) = BitVec.ofNat 64 (f128Exp x).toNat ∧
    BitVec.truncate 32 ((hi >>> 48) &&& 0x7fff#64) = BitVec.ofNat 32 (f128Exp x).toNat := by
  have hExp := (f128_decomp x).2.2.2.2.2.2.1
  have hExpNat : (x.extractLsb' 64 64).toNat / 2 ^ 48 % 2 ^ 15 = (f128Exp x).toNat := by
    have := congrArg BitVec.toNat hExp
    simpa [BitVec.extractLsb', Nat.shiftRight_eq_div_pow] using this
  have h1 : ((x.extractLsb' 64 64 >>> 48) &&& 0x7fff#64) = BitVec.ofNat 64 (f128Exp x).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (0x7fff : Nat) % 2 ^ 64 = 2 ^ 15 - 1 by decide, nat_and_pow2_sub1,
      Nat.mod_eq_of_lt (Nat.lt_trans (f128Exp x).isLt (by decide : 2 ^ 15 < 2 ^ 64)),
      Nat.shiftRight_eq_div_pow, hExpNat]
  refine ⟨h1, ?_⟩
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (f128Exp x).isLt (by decide : 2 ^ 15 < 2 ^ 64)),
    Nat.mod_eq_of_lt (Nat.lt_trans (f128Exp x).isLt (by decide : 2 ^ 15 < 2 ^ 32))]

private theorem ubfx_exp_eq_zero_of_beq (x : BitVec 128)
    (h : (BitVec.truncate 32 ((x.extractLsb' 64 64 >>> 48) &&& 0x7fff#64) == 0#32) = true) :
    (f128Exp x).toNat = 0 := by
  rw [(ubfx_48_15_eq_exp x).2] at h
  have h1 : BitVec.ofNat 32 (f128Exp x).toNat = 0#32 := beq_iff_eq.mp h
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h2
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (f128Exp x).isLt (by decide : 2 ^ 15 < 2 ^ 32))] at h2
  exact h2

private theorem ubfx_exp_ne_zero_of_not_beq (x : BitVec 128)
    (h : ¬ ((BitVec.truncate 32 ((x.extractLsb' 64 64 >>> 48) &&& 0x7fff#64) == 0#32) = true)) :
    (f128Exp x).toNat ≠ 0 := by
  intro h0; apply h; rw [(ubfx_48_15_eq_exp x).2, h0]; rfl

private theorem ubfx_exp_ne_zero_of_bne (x : BitVec 128)
    (h : (BitVec.truncate 32 ((x.extractLsb' 64 64 >>> 48) &&& 0x7fff#64) != 0#32) = true) :
    (f128Exp x).toNat ≠ 0 := by
  intro h0; rw [(ubfx_48_15_eq_exp x).2, h0] at h; cases h

private theorem ubfx_exp_eq_zero_of_not_bne (x : BitVec 128)
    (h : ¬ ((BitVec.truncate 32 ((x.extractLsb' 64 64 >>> 48) &&& 0x7fff#64) != 0#32) = true)) :
    (f128Exp x).toNat = 0 := by
  have hEq : BitVec.truncate 32 ((x.extractLsb' 64 64 >>> 48) &&& 0x7fff#64) = 0#32 :=
    Classical.byContradiction fun hne => h (bne_iff_ne.mpr hne)
  exact ubfx_exp_eq_zero_of_beq x (beq_iff_eq.mpr hEq)

private theorem norm_exp_sig116_of_ne_zero (x : BitVec 128)
    (hxZ : f128IsZero x = false) (hxI : f128IsInf x = false) (hxN : f128IsNaN x = false)
    (heNe0 : (f128Exp x).toNat ≠ 0) :
    ((x.extractLsb' 64 64 >>> 48) &&& 0x7fff#64).extractLsb' 0 32 = BitVec.ofInt 32 (normF128 x).2 ∧
    (((x.extractLsb' 0 64 >>> 61 ||| (x.extractLsb' 64 64 &&& 0xffffffffffff#64) <<< 3) |||
        0x8000000000000#64).toNat * 2 ^ 64 + (x.extractLsb' 0 64 <<< 3).toNat = (normF128 x).1 * 8) := by
  rcases normF128_props x hxZ hxI hxN with ⟨_, _, _, _, _, hNorm⟩
  rcases hNorm heNe0 with ⟨hExp, hSig⟩
  have hE : ((x.extractLsb' 64 64 >>> 48) &&& 0x7fff#64).extractLsb' 0 32 = BitVec.ofInt 32 (normF128 x).2 := by
    have hT := (ubfx_48_15_eq_exp x).2
    rw [hExp]; exact hT
  have hMantHiLt : (x.extractLsb' 64 64 &&& 0xffffffffffff#64).toNat < 2 ^ 48 := by
    rw [(f128_decomp x).2.2.2.2.2.1]
    have hlt : (f128Mant x).toNat < 2 ^ 48 * 2 ^ 64 := (f128Mant x).isLt
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr hlt
  have hSigEq : (2 ^ 48 + (x.extractLsb' 64 64 &&& 0xffffffffffff#64).toNat) * 2 ^ 64 +
      (x.extractLsb' 0 64).toNat = (normF128 x).1 := by
    rw [Nat.add_mul, (f128_decomp x).2.2.2.2.2.1, (f128_decomp x).2.2.2.2.1, hSig,
      show (2 : Nat) ^ 48 * 2 ^ 64 = 2 ^ 112 by decide, Nat.add_assoc]
    congr 1
    have := Nat.div_add_mod (f128Mant x).toNat (2 ^ 64); rw [Nat.mul_comm] at this; exact this
  exact ⟨hE, sig116_hi_lo_of_mant (x.extractLsb' 64 64 &&& 0xffffffffffff#64) (x.extractLsb' 0 64)
    (normF128 x).1 hMantHiLt hSigEq⟩

private theorem subnorm_norm_pure (x : BitVec 128)
    (hxZ : f128IsZero x = false) (hxI : f128IsInf x = false) (hxN : f128IsNaN x = false)
    (he0 : (f128Exp x).toNat = 0) :
    let lo := x.extractLsb' 0 64
    let mantHi := x.extractLsb' 64 64 &&& 0xffffffffffff#64
    let sh32 : BitVec 32 :=
      (if (mantHi != 0#64) = true then BitVec.truncate 32 (BitVec.ofNat 64 (bvClz mantHi))
       else BitVec.truncate 32 (BitVec.ofNat 64 (bvClz lo)) + 64#32) - 15#32
    let sh64 : BitVec 64 := BitVec.zeroExtend 64 sh32
    let outHi : BitVec 64 :=
      if ((sh64 &&& 255#64) &&& 64#64 != 0#64) = true then lo <<< (sh64.toNat % 64)
      else mantHi <<< (sh64.toNat % 64) ||| lo >>> 1 >>> ((BitVec.zeroExtend 64 (~~~sh32)).toNat % 64)
    let outLo : BitVec 64 :=
      if ((sh64 &&& 255#64) &&& 64#64 != 0#64) = true then 0#64 else lo <<< (sh64.toNat % 64)
    (BitVec.zeroExtend 64 (1#32 - BitVec.zeroExtend 32 (BitVec.truncate 8 sh32))).extractLsb' 0 32 =
      BitVec.ofInt 32 (normF128 x).2 ∧
    (BitVec.zeroExtend 64 (1#32 - (sh32 &&& 255#32))).extractLsb' 0 32 =
      BitVec.ofInt 32 (normF128 x).2 ∧
    outHi.toNat * 2 ^ 64 + outLo.toNat = (normF128 x).1 := by
  intro lo mantHi sh32 sh64 outHi outLo
  rcases f128_decomp x with ⟨_, _, _, _, hLoNat, hMantHiNat, _, _, _⟩
  rcases normF128_props x hxZ hxI hxN with ⟨hSigLo, hSigHi, _, _, hSub, _⟩
  have hMantPair : mantHi.toNat * 2 ^ 64 + lo.toNat = (f128Mant x).toNat := by
    dsimp only [mantHi, lo]; rw [hMantHiNat, hLoNat]
    have := Nat.div_add_mod (f128Mant x).toNat (2 ^ 64); rw [Nat.mul_comm] at this; exact this
  have hMantNe : (f128Mant x).toNat ≠ 0 := by
    intro h0
    have hZ : f128IsZero x = true := by
      have hdm : (f128Mant x).toNat = 0 := h0
      have hAbs0 := (f128_decomp x).2.2.2.2.2.2.2.2
      have hAbsHi := (f128_decomp x).2.2.2.1
      unfold f128IsZero; rw [beq_iff_eq, BitVec.toNat_eq, hAbs0, hAbsHi, hLoNat, he0, hdm]; rfl
    rw [hZ] at hxZ; cases hxZ
  have hMantLt : (f128Mant x).toNat < 2 ^ 112 := (f128Mant x).isLt
  have hLogLt : Nat.log2 (f128Mant x).toNat < 112 := (Nat.log2_lt hMantNe).mpr hMantLt
  let sh := 112 - Nat.log2 (f128Mant x).toNat
  have hSh1 : 1 ≤ sh := by dsimp only [sh]; omega
  have hSh112 : sh ≤ 112 := by dsimp only [sh]; omega
  have hNormEq : normF128 x = ((f128Mant x).toNat * 2 ^ sh, 1 - Int.ofNat sh) := by
    unfold normF128; simp only [he0, ↓reduceIte]; rfl
  have hClz := clz128_eq_sub_log2 mantHi lo (by rw [hMantPair]; exact hMantNe)
  rw [hMantPair] at hClz
  have hClzHiLe : bvClz mantHi ≤ 64 := by
    by_cases h0 : mantHi = 0#64
    · rw [h0]; decide
    · have := bvClz_eq_sub_log2 mantHi (fun h => h0 (BitVec.eq_of_toNat_eq h)); omega
  have hClzLoLe : bvClz lo ≤ 64 := by
    by_cases h0 : lo = 0#64
    · rw [h0]; decide
    · have := bvClz_eq_sub_log2 lo (fun h => h0 (BitVec.eq_of_toNat_eq h)); omega
  have hSh64Eq : sh64 = BitVec.ofNat 64 sh := by
    dsimp only [sh64, sh32]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)]
    by_cases hhi0 : mantHi = 0#64
    · simp only [hhi0, ne_eq, not_true_eq_false, ↓reduceIte] at hClz
      simp only [hhi0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have h1 : bvClz lo % 2 ^ 64 % 2 ^ 32 = bvClz lo := by
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1]; dsimp only [sh]; omega
    · simp only [hhi0, ne_eq, not_false_eq_true, ↓reduceIte] at hClz
      have hbne : (mantHi != 0#64) = true := bne_iff_ne.mpr hhi0
      simp only [hbne, ↓reduceIte]
      rw [BitVec.toNat_sub, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have h1 : bvClz mantHi % 2 ^ 64 % 2 ^ 32 = bvClz mantHi := by
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1]; dsimp only [sh]; omega
  have hSh32Eq : sh32 = BitVec.ofNat 32 sh := by
    have := congrArg (BitVec.extractLsb' 0 32) hSh64Eq
    rw [bv32_zext64_trunc] at this
    rw [this]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simp [hi, show i < 64 by omega]
  have hShMask64 : sh64 &&& 255#64 = BitVec.ofNat 64 sh := by
    rw [hSh64Eq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (255 : Nat) % 2 ^ 64 = 2 ^ 8 - 1 by decide, nat_and_pow2_sub1,
      Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt (by omega : sh < 2 ^ 8)]
  have hShUxtb : BitVec.zeroExtend 32 (BitVec.truncate 8 sh32) = BitVec.ofNat 32 sh := by
    rw [hSh32Eq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hShMask32 : sh32 &&& 255#32 = BitVec.ofNat 32 sh := by
    rw [hSh32Eq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (255 : Nat) % 2 ^ 32 = 2 ^ 8 - 1 by decide, nat_and_pow2_sub1,
      Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32), Nat.mod_eq_of_lt (by omega : sh < 2 ^ 8)]
  have hExpSub : (BitVec.zeroExtend 64 (1#32 - BitVec.ofNat 32 sh)).extractLsb' 0 32 =
      BitVec.ofInt 32 (normF128 x).2 := by
    rw [bv32_zext64_trunc, hNormEq]
    dsimp only
    rw [show (1#32 : BitVec 32) = BitVec.ofInt 32 1 from rfl,
      show BitVec.ofNat 32 sh = BitVec.ofInt 32 (Int.ofNat sh) from rfl,
      BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
    rfl
  have hShl := shl128_pair mantHi lo sh hSh1 (by omega)
  dsimp only at hShl
  have hProdLt : (f128Mant x).toNat * 2 ^ sh < 2 ^ 113 := by
    rw [hNormEq] at hSigHi; exact hSigHi
  rw [hMantPair, Nat.mod_eq_of_lt (Nat.lt_trans hProdLt (by decide : 2 ^ 113 < 2 ^ 128))] at hShl
  have hNotSh : (BitVec.zeroExtend 64 (~~~(BitVec.ofNat 32 sh))).toNat % 64 = 63 - sh % 64 := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32)]
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 1 - sh < 2 ^ 64)]; omega
  have hShMod : (BitVec.ofNat 64 sh).toNat % 64 = sh % 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)]
  have hBit6 := bv64_bit6_ne_zero sh (by omega)
  refine ⟨by rw [hShUxtb]; exact hExpSub, by rw [hShMask32]; exact hExpSub, ?_⟩
  dsimp only [outHi, outLo]
  rw [hShMask64, hSh64Eq, hSh32Eq, hBit6, hShMod, hNotSh, hNormEq]
  dsimp only
  by_cases h64 : 64 ≤ sh <;> simp [h64] at hShl ⊢ <;> exact hShl

private theorem wpBlk_b16 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b big small : BitVec 128)
    (hAddEq : f128Add a b = f128Add big small)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (hsExp0 : (f128Exp small).toNat = 0)
    (bigExp64 bigHi aHi bHi bigSigLo bigSigHi : BitVec 64)
    (hBigExp : bigExp64.extractLsb' 0 32 = BitVec.ofInt 32 (normF128 big).2)
    (hBigMsb : bigHi.msb = big.msb)
    (hXorMsb : (bHi ^^^ aHi).msb = (big.msb != small.msb))
    (hBig116 : ((bigSigLo >>> 61 ||| bigSigHi <<< 3) ||| 0x8000000000000#64).toNat * 2 ^ 64 +
      (bigSigLo <<< 3).toNat = (normF128 big).1 * 8) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 16
        [.int .w64 bigExp64, .int .w64 bigHi, .int .w64 aHi, .int .w64 bHi,
         .int .w64 bigSigLo, .int .w64 bigSigHi, .int .w64 (ab 0 + 128#64),
         .int .w64 (small.extractLsb' 0 64), .int .w64 (small.extractLsb' 64 64 &&& 0xffffffffffff#64)] := by
  prog_enter
  prog_pure_n 16
  prog_pure_n 16
  prog_pure_n 3
  prog_steps 2
  have hNorm := subnorm_norm_pure small hsZ hsI hsN hsExp0
  rcases normF128_props small hsZ hsI hsN with ⟨hSigLo, hSigHi, _, _, _, _⟩
  exact wpBlk_b4 onExit pl ab a b big small hAddEq hbZ hbI hbN hsZ hsI hsN hle
    bigExp64 bigHi aHi bHi bigSigLo bigSigHi _ _ _
    hBigExp hNorm.1 hBigMsb hXorMsb hBig116 (sig116_hi_lo_of_norm _ _ (normF128 small).1 hNorm.2.2 hSigLo hSigHi)

private theorem wpBlk_b15 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b big small : BitVec 128)
    (hAddEq : f128Add a b = f128Add big small)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (hbExp0 : (f128Exp big).toNat = 0)
    (aHi bHi : BitVec 64)
    (hXorMsb : (bHi ^^^ aHi).msb = (big.msb != small.msb)) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 15
        [.int .w64 (big.extractLsb' 64 64), .int .w64 aHi, .int .w64 bHi,
         .int .w64 (big.extractLsb' 0 64), .int .w64 (big.extractLsb' 64 64 &&& 0xffffffffffff#64),
         .int .w64 (ab 0 + 128#64), .int .w64 (small.extractLsb' 0 64),
         .int .w64 ((small.extractLsb' 64 64 >>> 48) &&& 0x7fff#64),
         .int .w64 (small.extractLsb' 64 64)] := by
  have hBigMsb : (big.extractLsb' 64 64).msb = big.msb := (f128_decomp big).2.2.1
  have hNormB := subnorm_norm_pure big hbZ hbI hbN hbExp0
  rcases normF128_props big hbZ hbI hbN with ⟨hSigBLo, hSigBHi, _, _, _, _⟩
  have hBig116 := sig116_hi_lo_of_norm _ _ (normF128 big).1 hNormB.2.2 hSigBLo hSigBHi
  prog_enter
  prog_pure_n 16
  prog_pure_n 16
  prog_pure_n 8
  prog_steps 2
  split
  · case isTrue hSmallNe0 =>
    have hS := norm_exp_sig116_of_ne_zero small hsZ hsI hsN (ubfx_exp_ne_zero_of_bne small hSmallNe0)
    exact wpBlk_b4 onExit pl ab a b big small hAddEq hbZ hbI hbN hsZ hsI hsN hle
      _ (big.extractLsb' 64 64) aHi bHi _ _
      (small.extractLsb' 0 64) _ (small.extractLsb' 64 64 &&& 0xffffffffffff#64)
      hNormB.1 hS.1 hBigMsb hXorMsb hBig116 hS.2
  · case isFalse hSmallEq0 =>
    exact wpBlk_b16 onExit pl ab a b big small hAddEq hbZ hbI hbN hsZ hsI hsN hle
      (ubfx_exp_eq_zero_of_not_bne small hSmallEq0)
      _ (big.extractLsb' 64 64) aHi bHi _ _ hNormB.1 hBigMsb hXorMsb hBig116

private theorem wpBlk_b3 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b big small : BitVec 128)
    (hAddEq : f128Add a b = f128Add big small)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (hbExpNe0 : (f128Exp big).toNat ≠ 0)
    (aHi bHi : BitVec 64)
    (hXorMsb : (bHi ^^^ aHi).msb = (big.msb != small.msb)) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 3
        [.int .w64 ((big.extractLsb' 64 64 >>> 48) &&& 0x7fff#64),
         .int .w64 (big.extractLsb' 64 64), .int .w64 aHi, .int .w64 bHi,
         .int .w64 (big.extractLsb' 0 64), .int .w64 (big.extractLsb' 64 64 &&& 0xffffffffffff#64),
         .int .w64 (ab 0 + 128#64), .int .w64 (small.extractLsb' 0 64),
         .int .w64 ((small.extractLsb' 64 64 >>> 48) &&& 0x7fff#64),
         .int .w64 (small.extractLsb' 64 64)] := by
  have hBigMsb : (big.extractLsb' 64 64).msb = big.msb := (f128_decomp big).2.2.1
  have hB := norm_exp_sig116_of_ne_zero big hbZ hbI hbN hbExpNe0
  prog_enter
  prog_pure_n 5
  prog_steps 2
  by_cases hSmallEq0 : (BitVec.truncate 32 (small.extractLsb' 64 64 >>> 48 &&& 0x7fff#64) == 0#32) = true
  · simp only [hSmallEq0, ↓reduceIte]
    exact wpBlk_b16 onExit pl ab a b big small hAddEq hbZ hbI hbN hsZ hsI hsN hle
      (ubfx_exp_eq_zero_of_beq small hSmallEq0)
      _ (big.extractLsb' 64 64) aHi bHi
      (big.extractLsb' 0 64) (big.extractLsb' 64 64 &&& 0xffffffffffff#64)
      hB.1 hBigMsb hXorMsb hB.2
  · simp only [hSmallEq0]
    have hS := norm_exp_sig116_of_ne_zero small hsZ hsI hsN (ubfx_exp_ne_zero_of_not_beq small hSmallEq0)
    exact wpBlk_b4 onExit pl ab a b big small hAddEq hbZ hbI hbN hsZ hsI hsN hle
      _ (big.extractLsb' 64 64) aHi bHi
      (big.extractLsb' 0 64) (big.extractLsb' 64 64 &&& 0xffffffffffff#64)
      (small.extractLsb' 0 64) _ (small.extractLsb' 64 64 &&& 0xffffffffffff#64)
      hB.1 hS.1 hBigMsb hXorMsb hB.2 hS.2

private theorem wpBlk_b2 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (haZ : f128IsZero a = false) (haI : f128IsInf a = false) (haN : f128IsNaN a = false)
    (hbZ : f128IsZero b = false) (hbI : f128IsInf b = false) (hbN : f128IsNaN b = false) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 2
        [.int .w64 (a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64),
         .int .w64 (b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64),
         .int .w64 (a.extractLsb' 64 64), .int .w64 (b.extractLsb' 64 64),
         .int .w64 (a.extractLsb' 0 64), .int .w64 (b.extractLsb' 0 64),
         .int .w64 (ab 0 + 128#64)] := by
  have hSwapIff := evalSbbBorrow_mag_lt_iff a b
  dsimp only at hSwapIff
  prog_enter
  prog_pure_n 16
  prog_pure_n 3
  prog_steps 2
  by_cases hLt : (f128Abs a).toNat < (f128Abs b).toNat
  · have hBor : evalSbbBorrow .w64 (a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
        (b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
        ((a.extractLsb' 0 64).ult (b.extractLsb' 0 64)) = true := hSwapIff.mpr hLt
    have hAddEq : f128Add a b = f128Add b a := f128Add_comm_finite a b haZ haI haN hbZ hbI hbN
    have hle : (f128Abs a).toNat ≤ (f128Abs b).toNat := Nat.le_of_lt hLt
    have hXorMsb : (b.extractLsb' 64 64 ^^^ a.extractLsb' 64 64).msb = (b.msb != a.msb) := by
      rw [BitVec.msb_xor, (f128_decomp b).2.2.1, (f128_decomp a).2.2.1]
    simp only [hBor, ↓reduceIte]
    split
    · case isTrue hBigExp0 =>
      exact wpBlk_b15 onExit pl ab a b b a hAddEq hbZ hbI hbN haZ haI haN hle
        (ubfx_exp_eq_zero_of_beq b hBigExp0) (a.extractLsb' 64 64) (b.extractLsb' 64 64) hXorMsb
    · case isFalse hBigNe0 =>
      exact wpBlk_b3 onExit pl ab a b b a hAddEq hbZ hbI hbN haZ haI haN hle
        (ubfx_exp_ne_zero_of_not_beq b hBigNe0) (a.extractLsb' 64 64) (b.extractLsb' 64 64) hXorMsb
  · have hBor : evalSbbBorrow .w64 (a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
        (b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
        ((a.extractLsb' 0 64).ult (b.extractLsb' 0 64)) = false := by
      cases h : evalSbbBorrow .w64 (a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
          (b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
          ((a.extractLsb' 0 64).ult (b.extractLsb' 0 64))
      · rfl
      · exact absurd (hSwapIff.mp h) hLt
    have hle : (f128Abs b).toNat ≤ (f128Abs a).toNat := by omega
    have hXorMsb : (b.extractLsb' 64 64 ^^^ a.extractLsb' 64 64).msb = (a.msb != b.msb) := by
      rw [BitVec.msb_xor, (f128_decomp b).2.2.1, (f128_decomp a).2.2.1]
      cases a.msb <;> cases b.msb <;> rfl
    simp only [hBor, Bool.false_eq_true, ↓reduceIte]
    split
    · case isTrue hBigExp0 =>
      exact wpBlk_b15 onExit pl ab a b a b rfl haZ haI haN hbZ hbI hbN hle
        (ubfx_exp_eq_zero_of_beq a hBigExp0) (a.extractLsb' 64 64) (b.extractLsb' 64 64) hXorMsb
    · case isFalse hBigNe0 =>
      exact wpBlk_b3 onExit pl ab a b a b rfl haZ haI haN hbZ hbI hbN hle
        (ubfx_exp_ne_zero_of_not_beq a hBigNe0) (a.extractLsb' 64 64) (b.extractLsb' 64 64) hXorMsb

private theorem qnan_hi_lo_eq (x : BitVec 128) :
    ((x.extractLsb' 64 64 ||| 0x800000000000#64) ++ x.extractLsb' 0 64) = x ||| (1#128 <<< 111) := by
  have hMask : (1#128 : BitVec 128) <<< 111 = (0x800000000000#64 : BitVec 64) ++ (0#64 : BitVec 64) := by decide
  rw [hMask]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_extractLsb']
  by_cases h64 : i < 64
  · simp [h64]
  · have h2 : i - 64 < 64 := by omega
    have h3 : 64 + (i - 64) = i := by omega
    simp [h64, h2, h3]

private theorem zero_and_hi_lo_eq (a b : BitVec 128) :
    ((b.extractLsb' 64 64 &&& a.extractLsb' 64 64) ++ (b.extractLsb' 0 64 &&& a.extractLsb' 0 64)) = b &&& a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb']
  by_cases h64 : i < 64
  · simp [h64]
  · have h2 : i - 64 < 64 := by omega
    have h3 : 64 + (i - 64) = i := by omega
    simp [h64, h2, h3]

private theorem inf_opp_eq_iff (a b : BitVec 128) (haI : f128IsInf a = true) :
    b = f128Neg a ↔ (f128IsInf b && (a.msb != b.msb)) = true := by
  unfold f128IsInf at haI ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at haI ⊢
  constructor
  · rintro rfl
    have hNegExp : f128Exp (f128Neg a) = f128Exp a := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      unfold f128Exp f128Neg
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_append]
      have h1 : ¬ (112 + i < 64) := by omega
      have h2 : 112 + i - 64 ≠ 63 := by omega
      have h3 : (0x8000000000000000#64 : BitVec 64).getLsbD (112 + i - 64) = false := by
        have : (0x8000000000000000#64 : BitVec 64) = 1#64 <<< 63 := by decide
        rw [this, BitVec.getLsbD_shiftLeft]; simp [show ¬ (63 ≤ 112 + i - 64) by omega]
      simp [hi, h1, h3]
    have hNegMant : f128Mant (f128Neg a) = f128Mant a := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      unfold f128Mant f128Neg
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_append]
      by_cases h64 : i < 64
      · simp [hi, h64]
      · have h3 : (0x8000000000000000#64 : BitVec 64).getLsbD (i - 64) = false := by
          have : (0x8000000000000000#64 : BitVec 64) = 1#64 <<< 63 := by decide
          rw [this, BitVec.getLsbD_shiftLeft]; simp [show ¬ (63 ≤ i - 64) by omega]
        simp [hi, h64, h3]
    have hNegMsb : (f128Neg a).msb = !a.msb := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
      unfold f128Neg
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]
      change (a.getLsbD 127 ^^ true) = !a.getLsbD 127
      cases a.getLsbD 127 <;> rfl
    rw [hNegExp, hNegMant, hNegMsb]
    refine ⟨haI, ?_⟩
    cases a.msb <;> rfl
  · rintro ⟨⟨hbE, hbM⟩, hOpp⟩
    have hMsb : b.msb = !a.msb := by cases h1 : a.msb <;> cases h2 : b.msb <;> simp_all
    have hNegExp : f128Exp (f128Neg a) = 0x7fff#15 := by
      rw [← haI.1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
      unfold f128Exp f128Neg
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_append]
      have h1 : ¬ (112 + i < 64) := by omega
      have h3 : (0x8000000000000000#64 : BitVec 64).getLsbD (112 + i - 64) = false := by
        have : (0x8000000000000000#64 : BitVec 64) = 1#64 <<< 63 := by decide
        rw [this, BitVec.getLsbD_shiftLeft]; simp [show ¬ (63 ≤ 112 + i - 64) by omega]
      simp [hi, h1, h3]
    have hNegMant : f128Mant (f128Neg a) = 0#112 := by
      rw [← haI.2]; apply BitVec.eq_of_getLsbD_eq; intro i hi
      unfold f128Mant f128Neg
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_append]
      by_cases h64 : i < 64
      · simp [hi, h64]
      · have h3 : (0x8000000000000000#64 : BitVec 64).getLsbD (i - 64) = false := by
          have : (0x8000000000000000#64 : BitVec 64) = 1#64 <<< 63 := by decide
          rw [this, BitVec.getLsbD_shiftLeft]; simp [show ¬ (63 ≤ i - 64) by omega]
        simp [hi, h64, h3]
    have hNegMsb : (f128Neg a).msb = !a.msb := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
      unfold f128Neg
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]
      change (a.getLsbD 127 ^^ true) = !a.getLsbD 127
      cases a.getLsbD 127 <;> rfl
    rw [← f128_packNat_self b, ← f128_packNat_self (f128Neg a), hbE, hbM, hMsb, hNegExp, hNegMant, hNegMsb]

private theorem wpBlk_b20 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (haN : f128IsNaN a = false) (hbN : f128IsNaN b = false) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 20
        [.v128 a, .v128 b,
         .int .w64 (a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64),
         .int .w64 (b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64),
         .int .w64 (a.extractLsb' 64 64), .int .w64 (b.extractLsb' 64 64),
         .int .w64 (a.extractLsb' 0 64), .int .w64 (b.extractLsb' 0 64),
         .int .w64 (ab 0 + 128#64)] := by
  prog_steps_block
  split
  · case isTrue hNotInfA =>
    have haI : f128IsInf a = false := by
      cases h : f128IsInf a
      · rfl
      · have h0 := (inf_guard_iff a).mpr h
        rw [h0] at hNotInfA; cases hNotInfA
    prog_steps_block
    split
    · case isTrue hInfB =>
      have hbI : f128IsInf b = true := (inf_guard_iff b).mp (beq_iff_eq.mp hInfB)
      exact wpBlk_b12 onExit pl ab a b b (addf128AfterB0Res pl ab a b)
        (addf128AfterB0Res_reclaim pl ab a b) (f128Add_inf_right a b haN hbN haI hbI)
    · case isFalse hNotInfB =>
      have hbI : f128IsInf b = false := by
        cases h : f128IsInf b
        · rfl
        · exfalso; apply hNotInfB; exact beq_iff_eq.mpr ((inf_guard_iff b).mpr h)
      prog_steps_block
      split
      · case isTrue hZeroA =>
        have haZ : f128IsZero a = true := (zero_guard_iff a).mp (beq_iff_eq.mp hZeroA)
        prog_steps_block
        split
        · case isTrue hNotZeroB =>
          have hbZ : f128IsZero b = false := by
            cases h : f128IsZero b
            · rfl
            · have h0 := (zero_guard_iff b).mpr h
              rw [h0] at hNotZeroB; cases hNotZeroB
          exact wpBlk_b12 onExit pl ab a b b (addf128AfterB0Res pl ab a b)
            (addf128AfterB0Res_reclaim pl ab a b) (f128Add_zero_left a b haZ hbZ hbI hbN)
        · case isFalse hZeroB =>
          have hbZ : f128IsZero b = true := by
            have h0 : (b.extractLsb' 0 64 ||| (b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)) = 0#64 :=
              Classical.byContradiction fun hne => hZeroB (bne_iff_ne.mpr hne)
            exact (zero_guard_iff b).mp h0
          unfold addf128AfterB0Res
          prog_alloca_split (ab 0) into [32, 8, 8, 48]
          prog_steps_block
          refine Entails.trans (ptsTo_encodeLE_u64_pair_to_u128 (by bv_omega)) ?_
          prog_steps_block
          rw [zero_and_hi_lo_eq a b, BitVec.or_self]
          refine addf128_finish_post_of_reclaim onExit pl ab a b (b &&& a) _ ?_
            (f128Add_zero_zero a b haZ hbZ)
          prog_reclaim
      · case isFalse hNotZeroA =>
        have haZ : f128IsZero a = false := by
          cases h : f128IsZero a
          · rfl
          · exfalso; apply hNotZeroA; exact beq_iff_eq.mpr ((zero_guard_iff a).mpr h)
        prog_steps_block
        split
        · case isTrue hNotZeroB =>
          have hbZ : f128IsZero b = false := by
            cases h : f128IsZero b
            · rfl
            · have h0 := (zero_guard_iff b).mpr h
              rw [h0] at hNotZeroB; cases hNotZeroB
          exact wpBlk_b2 onExit pl ab a b haZ haI haN hbZ hbI hbN
        · case isFalse hZeroB =>
          have hbZ : f128IsZero b = true := by
            have h0 : (b.extractLsb' 0 64 ||| (b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)) = 0#64 :=
              Classical.byContradiction fun hne => hZeroB (bne_iff_ne.mpr hne)
            exact (zero_guard_iff b).mp h0
          prog_steps_block
          rw [BitVec.or_self]
          exact wpBlk_b12 onExit pl ab a b a (addf128AfterB0Res pl ab a b)
            (addf128AfterB0Res_reclaim pl ab a b) (f128Add_zero_right a b haZ haI haN hbZ)
  · case isFalse hInfA =>
    have haI : f128IsInf a = true := by
      have h0 : (a.extractLsb' 0 64 ||| ((a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) ^^^ 0x7fff000000000000#64)) = 0#64 :=
        Classical.byContradiction fun hne => hInfA (bne_iff_ne.mpr hne)
      exact (inf_guard_iff a).mp h0
    have hInfL := f128Add_inf_left a b haN hbN haI
    prog_steps_block
    split
    · case isTrue hNotOpp =>
      have hNe : b ≠ f128Neg a := by
        intro heq; have h0 := (opp_eq_iff a b).mpr heq; rw [h0] at hNotOpp; cases hNotOpp
      have hCondF : (f128IsInf b && (a.msb != b.msb)) = false := by
        cases h : (f128IsInf b && (a.msb != b.msb))
        · rfl
        · exact absurd ((inf_opp_eq_iff a b haI).mpr h) hNe
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte] at hInfL
      exact wpBlk_b23 onExit pl ab a b a (addf128AfterB0Res pl ab a b)
        (addf128AfterB0Res_reclaim pl ab a b) hInfL
    · case isFalse hOpp =>
      have hEqNeg : b = f128Neg a := by
        have h0 : ((b.extractLsb' 0 64 ^^^ a.extractLsb' 0 64) |||
            ((b.extractLsb' 64 64 ^^^ a.extractLsb' 64 64) ^^^ 0x8000000000000000#64)) = 0#64 :=
          Classical.byContradiction fun hne => hOpp (bne_iff_ne.mpr hne)
        exact (opp_eq_iff a b).mp h0
      have hCondT : (f128IsInf b && (a.msb != b.msb)) = true := (inf_opp_eq_iff a b haI).mp hEqNeg
      simp only [hCondT, ↓reduceIte] at hInfL
      unfold addf128AfterB0Res addf128RoRes
      prog_steps_block
      exact wpBlk_b23 onExit pl ab a b f128DefaultQNaN _ (by
        have hRec := addf128AfterB0Res_reclaim pl ab a b
        unfold addf128AfterB0Res addf128RoRes at hRec
        exact Entails.trans (by sep_perm) hRec) hInfL

private theorem wpBlk_b10 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 10
        [.v128 a, .v128 b,
         .int .w64 (a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64),
         .int .w64 (b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64),
         .int .w64 (a.extractLsb' 64 64), .int .w64 (b.extractLsb' 64 64),
         .int .w64 (a.extractLsb' 0 64), .int .w64 (b.extractLsb' 0 64),
         .int .w64 (ab 0 + 128#64)] := by
  prog_steps_block
  split
  · case isTrue hNotNanA =>
    have haN : f128IsNaN a = false := (evalSbbBorrow_nan_iff a).mp hNotNanA
    prog_steps_block
    split
    · case isTrue hNotNanB =>
      have hbN : f128IsNaN b = false := (evalSbbBorrow_nan_iff b).mp hNotNanB
      exact wpBlk_b20 onExit pl ab a b haN hbN
    · case isFalse hNanB =>
      have hbN : f128IsNaN b = true := by
        cases h : f128IsNaN b
        · exact absurd ((evalSbbBorrow_nan_iff b).mpr h) hNanB
        · rfl
      unfold addf128AfterB0Res
      prog_alloca_split (ab 0) into [16, 8, 8, 64]
      prog_steps_block
      refine Entails.trans (ptsTo_encodeLE_u64_pair_to_u128 (by bv_omega)) ?_
      prog_steps_block
      rw [qnan_hi_lo_eq b, BitVec.or_self]
      refine addf128_finish_post_of_reclaim onExit pl ab a b (b ||| (1#128 <<< 111)) _ ?_
        (f128Add_nan_right a b hbN)
      prog_reclaim
  · case isFalse hNanA =>
    have haN : f128IsNaN a = true := by
      cases h : f128IsNaN a
      · exact absurd ((evalSbbBorrow_nan_iff a).mpr h) hNanA
      · rfl
    unfold addf128AfterB0Res
    prog_alloca_split (ab 0) into [8, 8, 80]
    prog_steps_block
    refine Entails.trans (ptsTo_encodeLE_u64_pair_to_u128 (by bv_omega)) ?_
    prog_steps_block
    rw [qnan_hi_lo_eq a]
    prog_steps_block
    rw [BitVec.or_self]
    refine addf128_finish_post_of_reclaim onExit pl ab a b (a ||| (1#128 <<< 111)) _ ?_
      (f128Add_nan_left a b haN)
    prog_reclaim

private theorem ptsTo_u128_split_pair {addr : BitVec 64} {v : BitVec 128} {R : SepProp} :
    (ptsTo addr .full (Val.encodeLE .w128 (.v128 v)) ∗ R) ⊢
    (ptsTo addr .full (AsmCore.leBytes64 (v.extractLsb' 0 64)) ∗
      ptsTo (addr + 8#64) .full (AsmCore.leBytes64 (v.extractLsb' 64 64)) ∗ R) := by
  have h1 : Val.encodeLE .w128 (.v128 v) = AsmCore.leBytes128 v := rfl
  rw [h1]
  exact Entails.trans (sepConj_mono (ptsTo_u128_to_u64_pair addr v) Entails.rfl) (by sep_perm)

private theorem ptsTo_u64_recombine_128 {addr : BitVec 64} {v : BitVec 128} {R : SepProp} :
    (ptsTo addr .full (AsmCore.leBytes64 (v.extractLsb' 0 64)) ∗
      ptsTo (addr + 8#64) .full (AsmCore.leBytes64 (v.extractLsb' 64 64)) ∗ R) ⊢
    (ptsTo addr .full (AsmCore.leBytes128 v) ∗ R) := by
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono (ptsTo_u64_pair_to_u128 addr (v.extractLsb' 0 64) (v.extractLsb' 64 64)) Entails.rfl) ?_)
  rw [(f128_decomp v).1]; exact Entails.rfl

private theorem wpFn_addf128 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) :
    addf128BaseRes pl ab ⊢ (addf128MidCtx onExit pl ab a b).wpFn [.v128 a, .v128 b] := by
  unfold addf128BaseRes
  prog_alloca_split (ab 0) into [96, 16, 16]
  prog_enter
  prog_steps 12
  refine Entails.trans (by sep_perm) (Entails.trans (ptsTo_u128_split_pair (addr := ab 0 + 112#64) (v := a)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (ptsTo_u128_split_pair (addr := ab 0 + 96#64) (v := b)) ?_)
  prog_steps 20
  refine Entails.trans (by sep_perm) (Entails.trans (ptsTo_u64_recombine_128 (addr := ab 0 + 112#64) (v := a)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (ptsTo_u64_recombine_128 (addr := ab 0 + 96#64) (v := b)) ?_)
  refine Entails.trans (by unfold addf128AfterB0Res; sep_perm : _ ⊢ addf128AfterB0Res pl ab a b) ?_
  split
  · case isTrue hSpecA =>
    exact wpBlk_b10 onExit pl ab a b
  · case isFalse hFinA =>
    have haNotSpec : ¬ (f128IsZero a = true ∨ f128IsInf a = true ∨ f128IsNaN a = true) :=
      fun h => hFinA ((evalSbbBorrow_special_iff a).mpr h)
    have haZ : f128IsZero a = false := Bool.eq_false_iff.mpr fun h => haNotSpec (Or.inl h)
    have haI : f128IsInf a = false := Bool.eq_false_iff.mpr fun h => haNotSpec (Or.inr (Or.inl h))
    have haN : f128IsNaN a = false := Bool.eq_false_iff.mpr fun h => haNotSpec (Or.inr (Or.inr h))
    prog_steps_block
    split
    · case isTrue hSpecB =>
      exact wpBlk_b10 onExit pl ab a b
    · case isFalse hFinB =>
      have hbNotSpec : ¬ (f128IsZero b = true ∨ f128IsInf b = true ∨ f128IsNaN b = true) :=
        fun h => hFinB ((evalSbbBorrow_special_iff b).mpr h)
      have hbZ : f128IsZero b = false := Bool.eq_false_iff.mpr fun h => hbNotSpec (Or.inl h)
      have hbI : f128IsInf b = false := Bool.eq_false_iff.mpr fun h => hbNotSpec (Or.inr (Or.inl h))
      have hbN : f128IsNaN b = false := Bool.eq_false_iff.mpr fun h => hbNotSpec (Or.inr (Or.inr h))
      exact wpBlk_b2 onExit pl ab a b haZ haI haN hbZ hbI hbN

private theorem addf128_canon_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded addf128CanonAtom pl)
    (hZero : ctx ⊢ RODataAtomLoaded cst16ZeroCanonAtom pl)
    (hQnan : ctx ⊢ RODataAtomLoaded cst16QnanCanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr addf128CanonId) ctx addf128Spec .sysv := by
  have hVen : ctx ⊢ AtomVeneersLoaded addf128CanonAtom pl :=
    Entails.trans (by sep_perm : ctx ⊢ ctx ∗ emp)
      (Entails.trans (sepConj_mono Entails.rfl (atomVeneersLoaded_of_noCallRelocs (atom := addf128CanonAtom) (by decide)))
        (sepConj_elim_right _ _))
  have hRo : ctx ⊢ addf128RoRes pl := by
    unfold addf128RoRes
    rw [pers_dup ctx]
    refine sepConj_mono ?_ ?_
    · refine Entails.trans hZero ?_
      rw [← cst16Zero_bytes_eq]
      exact roDataAtomLoaded_noRelocs rfl (by decide)
    · refine Entails.trans hQnan ?_
      rw [← cst16Qnan_bytes_eq]
      exact roDataAtomLoaded_noRelocs rfl (by decide)
  have hSig0 : callConvToCallSig? addf128_cc 144 .sysv =
      some (CallSig.mk [.v 0, .v 1] [.v 0] 144 .sysv) := rfl
  have hLk0 : (addf128EnvCtx pl).callConvs.lookup 0 = some addf128_cc := rfl
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = (addf128EnvCtx pl).symAddr →
      envCtx.callsInd = (addf128EnvCtx pl).callsInd →
      envCtx.callConvs = (addf128EnvCtx pl).callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        (addf128EnvCtx pl).callConvs.lookup cId = some c →
        callConvToCallSig? c ((fun _ => 144) s) .sysv = some sig' →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit ((addf128EnvCtx pl).symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit ((addf128EnvCtx pl).symAddr 2) ctx envCtx addf128_cc 144 .sysv addf128_l2 := by
    intro envCtx hSym _ _ _
    have hLow := addf128_lowerSound onExit pl ctx envCtx hCode hVen
      (by
        intro desc hd
        rw [hSym]
        simp only [addf128_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;>
          simp [addf128EnvCtx, LinkPlacement.resolveTarget])
    exact hLow
  have hRaw : AbiCallOk onExit ((addf128EnvCtx pl).symAddr 2) ctx
      (V4CallSpec.toAbiSpec addf128_cc 144 (addf128V4Spec 0)) .sysv :=
    abiCallOk_of_singleMidFn_noTpidr_ctx (ext := addf128EnvCtx pl) (stackOf := fun _ => 144)
      (sym := 2) (ccId := 0) (cc := addf128_cc) (fn := addf128_l2) (spec := addf128V4Spec 0)
      (fun _ _ _ _ _ hFalse _ _ => False.elim hFalse)
      hLk0 hSig0 hLower
      (fun args => by
        match args with
        | [.v128 a, .v128 b] =>
          simp only [addf128V4Spec]
          refine Entails.trans (sepConj_mono hRo Entails.rfl) ?_
          refine Entails.trans (by sep_perm : (addf128RoRes pl ∗ emp) ⊢ addf128RoRes pl) ?_
          prog_inline
          intro ab _
          exact wpFn_addf128 onExit pl ab a b
        | [] | [.int _ _] | [.bool _] | [.v128 _]
        | .int _ _ :: _ :: _ | .bool _ :: _ :: _
        | .v128 _ :: .int _ _ :: _ | .v128 _ :: .bool _ :: _
        | .v128 _ :: .v128 _ :: _ :: _ =>
          simp only [addf128V4Spec]
          exact Entails.trans (by sep_perm) (pure_elim False.elim))
  exact hRaw.conseq (Nat.le_refl 144) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)

/-! ## 7. Public `AtomTemplate`, Bundled, and Symbol-Address Exports -/

public section

/-- Two-atom `.rodata` constant bundle referenced by `compiler_rt.addf3.add_f128`:
    16-byte `+0.0` (`zeroAtom`) and 16-byte default quiet NaN (`qnanAtom`). -/
structure F128AddRodataBundle where
  zeroAtom : ObjDataAtom
  qnanAtom : ObjDataAtom

/-- Canonical `.rodata` constant bundle from `VerifiedLibraries.Musl.Proofs.F128.Atoms`. -/
@[expose] def F128AddRodataBundle.canon : F128AddRodataBundle where
  zeroAtom := cst16ZeroCanonAtom
  qnanAtom := cst16QnanCanonAtom

/-- Atom-ID map transporting `addf128CanonAtom` and its two `.rodata` atoms to caller atom IDs. -/
@[expose] def F128AddRodataBundle.idMap (b : F128AddRodataBundle) (addf128Id : AtomId)
    (id : AtomId) : AtomId :=
  if id == addf128CanonId then addf128Id
  else if id == cst16ZeroCanonId then b.zeroAtom.id
  else if id == cst16QnanCanonId then b.qnanAtom.id
  else id

/-- Atom-ID map transporting a wrapper atom (`__addtf3` or `__subtf3`) and its `add_f128` target. -/
@[expose] def f128AddWrapperIdMap (wrapCanonId wrapId addf128Id : AtomId) (id : AtomId) : AtomId :=
  if id == wrapCanonId then wrapId
  else if id == addf128CanonId then addf128Id
  else id

/-- Check that both `.rodata` constant atoms match their canonical templates under `idMap`. -/
@[expose] def F128AddRodataBundle.matchesRodata (b : F128AddRodataBundle)
    (idMap : AtomId → AtomId) : Bool :=
  matchesRODataAtomTemplate idMap cst16ZeroCanonAtom b.zeroAtom &&
  matchesRODataAtomTemplate idMap cst16QnanCanonAtom b.qnanAtom

/-- Check that `atom` and the bundle `b` match the canonical `add_f128` code and `.rodata` atoms. -/
@[expose] def F128AddRodataBundle.matchesAddf128 (b : F128AddRodataBundle)
    (atom : CodeAtom) : Bool :=
  let idMap := b.idMap atom.id
  matchesCodeAtomTemplate idMap addf128CanonAtom atom &&
  b.matchesRodata idMap

/-- Check that `wrapAtom` matches the canonical `__addtf3` wrapper targeting `addf128Id`. -/
@[expose] def matchesAddtf3Wrapper (wrapAtom : CodeAtom) (addf128Id : AtomId) : Bool :=
  matchesCodeAtomTemplate (f128AddWrapperIdMap addtf3CanonId wrapAtom.id addf128Id)
    addtf3CanonAtom wrapAtom

/-- Check that `wrapAtom` matches the canonical `__subtf3` wrapper targeting `addf128Id`. -/
@[expose] def matchesSubtf3Wrapper (wrapAtom : CodeAtom) (addf128Id : AtomId) : Bool :=
  matchesCodeAtomTemplate (f128AddWrapperIdMap subtf3CanonId wrapAtom.id addf128Id)
    subtf3CanonAtom wrapAtom

/-- Check that `wrapAtom`, `implAtom`, and `b` match the complete `__addtf3` bundle. -/
@[expose] def F128AddRodataBundle.matchesAddtf3Bundle (b : F128AddRodataBundle)
    (wrapAtom implAtom : CodeAtom) : Bool :=
  matchesAddtf3Wrapper wrapAtom implAtom.id && b.matchesAddf128 implAtom

/-- Check that `wrapAtom`, `implAtom`, and `b` match the complete `__subtf3` bundle. -/
@[expose] def F128AddRodataBundle.matchesSubtf3Bundle (b : F128AddRodataBundle)
    (wrapAtom implAtom : CodeAtom) : Bool :=
  matchesSubtf3Wrapper wrapAtom implAtom.id && b.matchesAddf128 implAtom

/-- Separation-logic resource asserting both `.rodata` constant atoms in `b` are loaded under `pl`. -/
@[expose] def F128AddRodataBundle.loaded (b : F128AddRodataBundle) (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded b.zeroAtom pl ∗ RODataAtomLoaded b.qnanAtom pl

instance instSepPersistentF128AddRodataBundleLoaded (b : F128AddRodataBundle) (pl : LinkPlacement) :
    SepPersistent (b.loaded pl) := by
  unfold F128AddRodataBundle.loaded
  infer_instance

/-- End-to-end AAPCS64 contract for any `CodeAtom` matching `compiler_rt.addf3.add_f128` together
    with its matching two-atom `F128AddRodataBundle`. -/
theorem addf128_codeAtom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (atom : CodeAtom) (b : F128AddRodataBundle)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hRo : ctx ⊢ b.loaded pl)
    (hMatch : b.matchesAddf128 atom = true) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx addf128Spec .sysv := by
  unfold F128AddRodataBundle.matchesAddf128 F128AddRodataBundle.matchesRodata at hMatch
  simp only [Bool.and_eq_true] at hMatch
  obtain ⟨hCodeMatch, hZeroMatch, hQnanMatch⟩ := hMatch
  let idMap := b.idMap atom.id
  let pl' := remapAtomPlacement idMap pl
  have hCode' : ctx ⊢ CodeAtomLoaded addf128CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hCodeMatch)
  have hZero' : ctx ⊢ RODataAtomLoaded cst16ZeroCanonAtom pl' :=
    Entails.trans hRo
      (Entails.trans (sepConj_elim_left _ _)
        (roDataAtomLoaded_of_matchesRODataAtomTemplate hZeroMatch))
  have hQnan' : ctx ⊢ RODataAtomLoaded cst16QnanCanonAtom pl' :=
    Entails.trans hRo
      (Entails.trans (sepConj_elim_right _ _)
        (roDataAtomLoaded_of_matchesRODataAtomTemplate hQnanMatch))
  have hOk := addf128_canon_ok onExit pl' ctx hCode' hZero' hQnan'
  have hAddr : pl'.atomAddr addf128CanonId = pl.atomAddr atom.id := by
    simp [pl', remapAtomPlacement, idMap, F128AddRodataBundle.idMap]
  rwa [hAddr] at hOk

/-- Symbol-address wrapper around `addf128_codeAtom_ok`. -/
theorem addf128_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {b : F128AddRodataBundle} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hRo : ctx ⊢ b.loaded pl)
    (hMatch : b.matchesAddf128 atom = true) :
    AbiCallOk onExit (pl.symAddr sym) ctx addf128Spec .sysv := by
  rw [hsym]
  exact addf128_codeAtom_ok onExit pl ctx atom b hCode hRo hMatch

/-- Parametric AAPCS64 contract for any `CodeAtom` matching `__addtf3`, given an `AbiCallOk`
    contract for its `add_f128` tail-call target `addf128Id`. -/
theorem addtf3_of_addf128_codeAtom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (wrapAtom : CodeAtom) (addf128Id : AtomId)
    (hCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hAddf128 : AbiCallOk onExit (pl.atomAddr addf128Id) ctx addf128Spec .sysv)
    (hMatch : matchesAddtf3Wrapper wrapAtom addf128Id = true) :
    AbiCallOk onExit (pl.atomAddr wrapAtom.id) ctx addtf3Spec .sysv := by
  unfold matchesAddtf3Wrapper at hMatch
  let idMap := f128AddWrapperIdMap addtf3CanonId wrapAtom.id addf128Id
  let pl' := remapAtomPlacement idMap pl
  have hCode' : ctx ⊢ CodeAtomLoaded addtf3CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded addtf3CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_matchesCodeAtomTemplate hMatch)
  have hAddf128' : AbiCallOk onExit (pl'.atomAddr addf128CanonId) ctx addf128Spec .sysv := by
    have hEq : pl'.atomAddr addf128CanonId = pl.atomAddr addf128Id := by
      have hNe : addf128CanonId ≠ addtf3CanonId := by decide
      simp [pl', remapAtomPlacement, idMap, f128AddWrapperIdMap, hNe]
    rwa [hEq]
  have hOk := addtf3_canon_of_addf128 onExit pl' ctx hCode' hVen' hAddf128'
  have hAddr : pl'.atomAddr addtf3CanonId = pl.atomAddr wrapAtom.id := by
    simp [pl', remapAtomPlacement, idMap, f128AddWrapperIdMap]
  rwa [hAddr] at hOk

/-- Symbol-address wrapper around `addtf3_of_addf128_codeAtom_ok`. -/
theorem addtf3_of_addf128_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {wrapAtom : CodeAtom} {addf128Id : AtomId} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr wrapAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hAddf128 : AbiCallOk onExit (pl.atomAddr addf128Id) ctx addf128Spec .sysv)
    (hMatch : matchesAddtf3Wrapper wrapAtom addf128Id = true) :
    AbiCallOk onExit (pl.symAddr sym) ctx addtf3Spec .sysv := by
  rw [hsym]
  exact addtf3_of_addf128_codeAtom_ok onExit pl ctx wrapAtom addf128Id hCode hVen hAddf128 hMatch

/-- Turnkey bundled AAPCS64 contract for `__addtf3` together with its `add_f128` implementation
    atom and two-atom `F128AddRodataBundle`. -/
theorem addtf3_codeAtom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (wrapAtom implAtom : CodeAtom) (b : F128AddRodataBundle)
    (hWrapCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hWrapVen : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hImplCode : ctx ⊢ CodeAtomLoaded implAtom pl)
    (hRo : ctx ⊢ b.loaded pl)
    (hMatch : b.matchesAddtf3Bundle wrapAtom implAtom = true) :
    AbiCallOk onExit (pl.atomAddr wrapAtom.id) ctx addtf3Spec .sysv := by
  unfold F128AddRodataBundle.matchesAddtf3Bundle at hMatch
  simp only [Bool.and_eq_true] at hMatch
  have hImpl := addf128_codeAtom_ok onExit pl ctx implAtom b hImplCode hRo hMatch.2
  exact addtf3_of_addf128_codeAtom_ok onExit pl ctx wrapAtom implAtom.id hWrapCode hWrapVen hImpl hMatch.1

/-- Turnkey symbol-address contract for `__addtf3`. -/
theorem addtf3_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {wrapAtom implAtom : CodeAtom}
    {b : F128AddRodataBundle} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr wrapAtom.id)
    (hWrapCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hWrapVen : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hImplCode : ctx ⊢ CodeAtomLoaded implAtom pl)
    (hRo : ctx ⊢ b.loaded pl)
    (hMatch : b.matchesAddtf3Bundle wrapAtom implAtom = true) :
    AbiCallOk onExit (pl.symAddr sym) ctx addtf3Spec .sysv := by
  rw [hsym]
  exact addtf3_codeAtom_ok onExit pl ctx wrapAtom implAtom b hWrapCode hWrapVen hImplCode hRo hMatch

/-- Parametric AAPCS64 contract for any `CodeAtom` matching `__subtf3`, given an `AbiCallOk`
    contract for its `add_f128` tail-call target `addf128Id`. -/
theorem subtf3_of_addf128_codeAtom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (wrapAtom : CodeAtom) (addf128Id : AtomId)
    (hCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hAddf128 : AbiCallOk onExit (pl.atomAddr addf128Id) ctx addf128Spec .sysv)
    (hMatch : matchesSubtf3Wrapper wrapAtom addf128Id = true) :
    AbiCallOk onExit (pl.atomAddr wrapAtom.id) ctx subtf3Spec .sysv := by
  unfold matchesSubtf3Wrapper at hMatch
  let idMap := f128AddWrapperIdMap subtf3CanonId wrapAtom.id addf128Id
  let pl' := remapAtomPlacement idMap pl
  have hCode' : ctx ⊢ CodeAtomLoaded subtf3CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded subtf3CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_matchesCodeAtomTemplate hMatch)
  have hAddf128' : AbiCallOk onExit (pl'.atomAddr addf128CanonId) ctx addf128Spec .sysv := by
    have hEq : pl'.atomAddr addf128CanonId = pl.atomAddr addf128Id := by
      have hNe : addf128CanonId ≠ subtf3CanonId := by decide
      simp [pl', remapAtomPlacement, idMap, f128AddWrapperIdMap, hNe]
    rwa [hEq]
  have hOk := subtf3_canon_of_addf128 onExit pl' ctx hCode' hVen' hAddf128'
  have hAddr : pl'.atomAddr subtf3CanonId = pl.atomAddr wrapAtom.id := by
    simp [pl', remapAtomPlacement, idMap, f128AddWrapperIdMap]
  rwa [hAddr] at hOk

/-- Symbol-address wrapper around `subtf3_of_addf128_codeAtom_ok`. -/
theorem subtf3_of_addf128_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {wrapAtom : CodeAtom} {addf128Id : AtomId} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr wrapAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hAddf128 : AbiCallOk onExit (pl.atomAddr addf128Id) ctx addf128Spec .sysv)
    (hMatch : matchesSubtf3Wrapper wrapAtom addf128Id = true) :
    AbiCallOk onExit (pl.symAddr sym) ctx subtf3Spec .sysv := by
  rw [hsym]
  exact subtf3_of_addf128_codeAtom_ok onExit pl ctx wrapAtom addf128Id hCode hVen hAddf128 hMatch

/-- Turnkey bundled AAPCS64 contract for `__subtf3` together with its `add_f128` implementation
    atom and two-atom `F128AddRodataBundle`. -/
theorem subtf3_codeAtom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (wrapAtom implAtom : CodeAtom) (b : F128AddRodataBundle)
    (hWrapCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hWrapVen : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hImplCode : ctx ⊢ CodeAtomLoaded implAtom pl)
    (hRo : ctx ⊢ b.loaded pl)
    (hMatch : b.matchesSubtf3Bundle wrapAtom implAtom = true) :
    AbiCallOk onExit (pl.atomAddr wrapAtom.id) ctx subtf3Spec .sysv := by
  unfold F128AddRodataBundle.matchesSubtf3Bundle at hMatch
  simp only [Bool.and_eq_true] at hMatch
  have hImpl := addf128_codeAtom_ok onExit pl ctx implAtom b hImplCode hRo hMatch.2
  exact subtf3_of_addf128_codeAtom_ok onExit pl ctx wrapAtom implAtom.id hWrapCode hWrapVen hImpl hMatch.1

/-- Turnkey symbol-address contract for `__subtf3`. -/
theorem subtf3_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {wrapAtom implAtom : CodeAtom}
    {b : F128AddRodataBundle} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr wrapAtom.id)
    (hWrapCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hWrapVen : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hImplCode : ctx ⊢ CodeAtomLoaded implAtom pl)
    (hRo : ctx ⊢ b.loaded pl)
    (hMatch : b.matchesSubtf3Bundle wrapAtom implAtom = true) :
    AbiCallOk onExit (pl.symAddr sym) ctx subtf3Spec .sysv := by
  rw [hsym]
  exact subtf3_codeAtom_ok onExit pl ctx wrapAtom implAtom b hWrapCode hWrapVen hImplCode hRo hMatch

end

end VerifiedLibraries.Musl.F128
