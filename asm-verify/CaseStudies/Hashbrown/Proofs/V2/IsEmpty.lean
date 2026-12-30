/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs
import ProofLib.Arm64.V5
import CaseStudies.Hashbrown.Generated.IsEmptyDecomp

/-!
# Machine Verification of `hashbrown_is_empty` (`CaseStudies.Hashbrown.Proofs.V2.IsEmpty`)

Verifies the 4-instruction `hashbrown_is_empty(&map)` entry point
(`ldr x8, [x0, #0x18]; cmp x8, #0; cset w0, eq; ret`) against `hbIsEmptySpec` via ProofLib V5
(`ProofLib.Arm64.V5`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Generated.IsEmptyDecomp

private theorem items_beq_zero_eq_isEmpty {entries : List BucketEntry}
    {growthLeft : Nat} {items : BitVec 64} {m : CliMap}
    (hinv : SwissTableInv entries growthLeft items.toNat)
    (href : RefinesAssocMap entries m) :
    (items == 0#64) = m.isEmpty := by
  have hcnt : items.toNat = entries.countP BucketEntry.isFull := by
    rcases hinv with ⟨rfl, _, h0⟩ | ⟨_, _, _, _, hitems, _⟩
    · simp [h0]
    · exact hitems
  have hlen : items.toNat = m.length := hcnt.trans href.2.1
  cases m with
  | nil =>
    have h0 : items = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hlen)
    simp [h0]
  | cons kv rest =>
    have hne : items ≠ 0#64 := by
      intro heq
      rw [heq] at hlen
      simp at hlen
    simp [hne]

/-- Atom-level contract for `hbIsEmptyAtom` (`hashbrown_is_empty`). -/
theorem hb_is_empty_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbIsEmptyAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbIsEmptyAtom.id) ctx (hbIsEmptySpec block mapPtr entries m) :=
  abiCallOk_of_midFn_ext (ccTable := hbIsEmpty_ccTable) (flavor := .sysv)
    0 0 1 1 hbIsEmpty_l2 [] 0
    (fun xs => match xs with
      | [x0] => ⌜x0 = mapPtr⌝ ∗ U64MapOwn block mapPtr entries m
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = (if m.isEmpty then 1#64 else 0#64)⌝ ∗ U64MapOwn block mapPtr entries m
      | _ => ⌜False⌝)
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ _ =>
      hbIsEmpty_lowerSoundWith onExit pl ctx envCtx hcode
        (Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun xs hLen => by
      match xs, hLen with
      | [x0], _ =>
        prog_inline; intro ab _
        ipm enter as [_, [pure hx0, hmap]]
        subst hx0
        unfold U64MapOwn rawMapHdrOwn
        ipm have exists h, [pure hmeta, [hctrl, hmask, hgl, hitems], hback] from hyp hmap
        v5_ipm_do prog_steps
        dsimp only [matchGprList]
        ipm goal split left []
        · ipm goal pure
          have hbeq := items_beq_zero_eq_isEmpty hmeta.2.2.2.1 hmeta.2.2.2.2
          simp only [bne, hbeq]
          cases m.isEmpty <;> decide
        · ipm goal exists h
          ipm goal split left []
          · ipm goal pure; exact hmeta
          · ipm frame!)

/-- Symbol-level contract for `hashbrown_is_empty` matching `HashbrownMapOps.is_empty_ok`. -/
@[fn_spec "hashbrown_is_empty"]
theorem hb_is_empty_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbIsEmptyAtom pl) :
    AbiCallOk onExit (pl.symAddr "hashbrown_is_empty") ctx (hbIsEmptySpec block mapPtr entries m) := by
  rw [hpl.sym_hb_is_empty]
  exact hb_is_empty_atom_ok block mapPtr entries m hcode

end CaseStudies.Hashbrown.Proofs.V2

end
