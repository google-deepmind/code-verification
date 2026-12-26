/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs
import ProofLib.Arm64.V5
import CaseStudies.Hashbrown.Generated.LenDecomp

/-!
# Machine Verification of `hashbrown_len` (`CaseStudies.Hashbrown.Proofs.V2.Len`)

Verifies the 2-instruction `hashbrown_len(&map)` entry point (`ldr x0, [x0, #0x18]; ret`) against
`hbLenSpec` via ProofLib V5 (`ProofLib.Arm64.V5`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Generated.LenDecomp

private theorem items_eq_ofNat_map_length {entries : List BucketEntry}
    {growthLeft : Nat} {items : BitVec 64} {m : CliMap}
    (hinv : SwissTableInv entries growthLeft items.toNat)
    (href : RefinesAssocMap entries m) :
    items = BitVec.ofNat 64 m.length := by
  have hcnt : items.toNat = entries.countP BucketEntry.isFull := by
    rcases hinv with ⟨rfl, _, h0⟩ | ⟨_, _, _, _, hitems, _⟩
    · simp [h0]
    · exact hitems
  have hlen : items.toNat = m.length := hcnt.trans href.2.1
  rw [← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Atom-level contract for `hbLenAtom` (`hashbrown_len`). -/
theorem hb_len_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbLenAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbLenAtom.id) ctx (hbLenSpec block mapPtr entries m) :=
  abiCallOk_of_midFn_ext (ccTable := hbLen_ccTable) (flavor := .sysv)
    0 0 1 1 hbLen_l2 [] 0
    (fun xs => match xs with
      | [x0] => ⌜x0 = mapPtr⌝ ∗ U64MapOwn block mapPtr entries m
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = BitVec.ofNat 64 m.length⌝ ∗ U64MapOwn block mapPtr entries m
      | _ => ⌜False⌝)
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ _ =>
      hbLen_lowerSoundWith onExit pl ctx envCtx hcode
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
          exact items_eq_ofNat_map_length hmeta.2.2.2.1 hmeta.2.2.2.2
        · ipm goal exists h
          ipm goal split left []
          · ipm goal pure; exact hmeta
          · ipm frame!)

/-- Symbol-level contract for `hashbrown_len` matching `HashbrownMapOps.len_ok`. -/
@[fn_spec "hashbrown_len"]
theorem hb_len_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbLenAtom pl) :
    AbiCallOk onExit (pl.symAddr "hashbrown_len") ctx (hbLenSpec block mapPtr entries m) := by
  rw [hpl.sym_hb_len]
  exact hb_len_atom_ok block mapPtr entries m hcode

end CaseStudies.Hashbrown.Proofs.V2

end
