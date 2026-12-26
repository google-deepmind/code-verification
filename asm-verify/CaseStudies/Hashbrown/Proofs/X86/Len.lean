/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.MapSpecs

import CaseStudies.Hashbrown.Generated.X86.HbBasicCerts
import ProofLib.X86.Program.Tiers

/-!
# ProofLib V5 Proof of `hashbrown_len` (`CaseStudies.Hashbrown.Proofs.X86.Len`)

Verifies `hbLenAtom` (`mov rax, [rdi + 0x18]; ret`) directly from `hashbrown_lenLowerCert`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbBasicCerts
open scoped X86.SepNotation

public section

/-- Whole-atom ProofLib V5 proof of `hashbrown_len`. -/
theorem hbLen_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (block : BitVec 64 → Nat → X86.SepProp) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap)
    (hCode : ctx ⊢ CodeAtomLoaded hbLenAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.atomAddr hbLenAtom.id) ctx (hbLenFnSpec block mapPtr entries m tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun _ => pl.atomAddr hbLenAtom.id
      calls := fun _ _ _ => False, callsInd := fun _ _ _ => False
      ctx := ctx, ctxPers := inferInstance, stackOf := fun _ => 0, tls := tls }
  let P : MidProg := MidProg.empty.add 0 hashbrown_lenCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env :=
    x86ProgLinked_single (fun _ _ _ _ h _ => False.elim h) lookup_sysv6Cc
      (fun _ _ _ _ => hashbrown_lenLowerCert (calleeStack := env.stackOf)
        (X86AtomEnvOk.leaf hCode rfl rfl hNoExt))
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  dsimp only [hbLenV4Spec]; split
  · rename_i p a1 a2 a3 a4 a5
    refine X86.pure_sepConj_elim_left fun hp => ?_; subst hp
    refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    unfold U64MapOwn rawMapHdrOwn
    refine X86.sepExists_elim fun h => ?_
    refine X86.pure_sepConj_elim_left fun ⟨hNe, hAl, hBd, hInv, hRef⟩ => ?_
    have hItemsEq : h.items = BitVec.ofNat 64 m.length := by
      have hNat := SwissTableInv16_items_eq_length hInv hRef
      exact BitVec.eq_of_toNat_eq (by rw [hNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hNat ▸ h.items.isLt)])
    unfold X86.ptsToU64
    prog_steps
    refine X86.pure_sepConj_intro_left (by simp [hItemsEq]) ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ h)
    refine X86.pure_sepConj_intro_left ⟨hNe, hAl, hBd, hInv, hRef⟩ ?_
    sep_perm
  · exact X86.pure_elim False.elim

end

end CaseStudies.Hashbrown.X86
