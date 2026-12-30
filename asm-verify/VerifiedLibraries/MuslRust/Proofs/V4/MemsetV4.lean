/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5.Arm64Bridge
public import VerifiedLibraries.MuslRust.Generated.MemsetV4
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
public import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import ProofLib.Core.V4.L2.Raise

/-!
# ProofLib V4 Lowering Wrapper for `memsetAtom`

Placement-generic cyclic lowering wrapper over the out-of-source synthesized certificates in
`VerifiedLibraries.MuslRust.Generated.MemsetV4` (`Proofs/Build/decompile.toml`, `v4_mode = "musl"`),
patching Block `16` (`MRS x5, DCZID_EL0; AND #0x1f; CMP #4; B.NE`) to a nondeterministic `.undef .bool`
branch so lowering is sound across both modeled `CacheLineSize` values (`.b64` and `.b128`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.V4

open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.MuslRust

private def memsetZvaBlocks : BlockId → Bool
  | 17 | 18 | 19 => true
  | _ => false

private theorem beqList_mapIdx_patch {α : Type} (eq : α → α → Bool) (f g : α → α) (bIdx : Nat) :
    ∀ (base : Nat) (xs ys : List α),
      beqList eq (xs.map f) ys = true →
      (∀ i x y, base + i = bIdx → xs[i]? = some x → ys[i]? = some y →
        eq (f (g x)) (g y) = true) →
      beqList eq ((xs.mapIdx fun i x => if base + i == bIdx then g x else x).map f)
        (ys.mapIdx fun i y => if base + i == bIdx then g y else y) = true
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, h, _ => by simp [beqList] at h
  | _, _ :: _, [], h, _ => by simp [beqList] at h
  | base, x :: xs, y :: ys, h, hAt => by
      simp only [List.map_cons, beqList, Bool.and_eq_true] at h
      simp only [List.mapIdx_cons, Nat.add_zero, List.map_cons, beqList, Bool.and_eq_true]
      constructor
      · by_cases hEq : base = bIdx
        · subst hEq
          simp only [beq_self_eq_true, ↓reduceIte]
          exact hAt 0 x y (by omega) rfl rfl
        · have hNe : (base == bIdx) = false := beq_false_of_ne hEq
          simp only [hNe, Bool.false_eq_true, ↓reduceIte]
          exact h.1
      · have hShift : ∀ (xs' : List α),
            List.mapIdx (fun i a => if base + (i + 1) == bIdx then g a else a) xs' =
            List.mapIdx (fun i a => if (base + 1) + i == bIdx then g a else a) xs' := by
          intro xs'
          congr 1; funext i a
          have : base + (i + 1) = (base + 1) + i := by omega
          rw [this]
        rw [hShift xs, hShift ys]
        exact beqList_mapIdx_patch eq f g bIdx (base + 1) xs ys h.2
          (fun i x' y' hi hx' hy' => hAt (i + 1) x' y' (by omega) hx' hy')

public section

/-- `memset_l2` with Block `16` (`DCZID_EL0` check) replaced by `.undef .bool` so both `.b64`
    (Block `17`, `DC ZVA` loop) and `.b128` (Block `20`, `STP Q0, Q0` loop) paths are verified. -/
@[expose] def memset_l2_zva : V4Fn := patchDczidGuardFn memset_l2 16

theorem memset_lower_l2 {onExit : Arm64.Process.ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded memsetAtom pl) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr memsetAtom.id) ctx envCtx cc3_1 0 .sysv
      memset_l2_zva := by
  have hEmp : ctx ⊢ (emp : SepProp) := by sep_cancel
  have hVen : ctx ⊢ AtomVeneersLoaded memsetAtom pl :=
    Entails.trans hEmp (atomVeneersLoaded_of_noRelocs rfl)
  have hZvaCfg : checkMuslAtomZvaConfig memsetAtom cc3_1 memset_hints memset_l1
      memsetZvaBlocks (some 16) = true := by decide +kernel
  have hL1 : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr memsetAtom.id) ctx envCtx
      cc3_1 0 .sysv (patchDczidGuardFn memset_l1 16) :=
    muslAtomBridge_abiLowerSoundTermTpidr_dczidGuard onExit memsetAtom pl ctx muslCcTable cc3_1
      memset_hints memset_l1 envCtx memsetZvaBlocks 16 rfl (fun _ h => h) hCode hVen memset_cert1
      hZvaCfg (fun _ _ _ _ h => nomatch h)
  have hCert2Patch : checkRaise .erased (patchDczidGuardFn memset_l1 16) L2Hints.default
      memset_l2_zva = true := by
    have hC2 := memset_cert2
    unfold checkRaise beqV4Fn at hC2
    rw [raiseFn_blocks_eq_map .erased memset_l1 L2Hints.default (Or.inl rfl)] at hC2
    simp only [Bool.and_eq_true] at hC2
    refine checkRaise_of_block_eq .erased (patchDczidGuardFn memset_l1 16) L2Hints.default
      memset_l2_zva (Or.inl rfl) (by decide) ?_
    have hBlk16Eq :
        beqV4Block
          (raiseBlock .erased L2Hints.default (patchDczidGuardBlock (memset_l1.blocks[16]'(by decide))))
          (patchDczidGuardBlock (memset_l2.blocks[16]'(by decide))) = true := by
      decide +kernel
    have hBlk16 : ∀ i x y, 0 + i = 16 → memset_l1.blocks[i]? = some x → memset_l2.blocks[i]? = some y →
        beqV4Block (raiseBlock .erased L2Hints.default (patchDczidGuardBlock x))
          (patchDczidGuardBlock y) = true := by
      intro i x y hi hx hy
      have hi16 : i = 16 := by omega
      subst hi16
      rw [List.getElem?_eq_getElem (by decide : 16 < memset_l1.blocks.length)] at hx
      rw [List.getElem?_eq_getElem (by decide : 16 < memset_l2.blocks.length)] at hy
      have hx' : x = memset_l1.blocks[16]'(by decide) := (Option.some.inj hx).symm
      have hy' : y = memset_l2.blocks[16]'(by decide) := (Option.some.inj hy).symm
      rw [hx', hy']
      exact hBlk16Eq
    simpa only [patchDczidGuardFn, memset_l2_zva, Nat.zero_add] using
      beqList_mapIdx_patch beqV4Block (raiseBlock .erased L2Hints.default) patchDczidGuardBlock
        16 0 memset_l1.blocks memset_l2.blocks hC2.2 hBlk16
  have hPersEmp : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (inferInstance : SepPersistent emp)
  have hRef : FnRefinesTerm arm64V4Arch .erased (emp : SepProp)
      hPersEmp memset_l2_zva (patchDczidGuardFn memset_l1 16) :=
    checkRaise_sound_term arm64V4Arch .erased emp hPersEmp
      (patchDczidGuardFn memset_l1 16) memset_l2_zva L2Hints.default
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) hCert2Patch
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := patchDczidGuardFn memset_l1 16)
    rfl hEmp hRef hL1

end -- public section

end VerifiedLibraries.MuslRust.V4
