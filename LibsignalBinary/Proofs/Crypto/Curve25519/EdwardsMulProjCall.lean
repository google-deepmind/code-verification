/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs

/-!
# Direct Call Wrappers for `ProjectiveNielsPoint` Addition & Subtraction (`EdwardsMulProjCall`)

Provides direct `step_atom_call26_frameX30` call wrappers (`step_edAddProjNiels` and
`step_edSubProjNiels`) for `LibsignalBinary`,
avoiding expensive
`MetaM` side-condition search over `ProjNiels51Valid` (`edD2` / `p25519`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulProjCall

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  regsOwn StackBelow ptsTo ptsToUninit
)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (EdPoint edAdd edSub)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid
  Completed51Point completed51Bytes Completed51Valid
  ProjNiels51 projNiels51Bytes ProjNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  edAddProjNielsSym edSubProjNielsSym
  edAddProjNielsSpec edAddProjNielsSpec_frameX30
  edSubProjNielsSpec edSubProjNielsSpec_frameX30
)

/-- Pulls the 6 spatial atoms of `edAddProjNielsSpec` / `edSubProjNielsSpec` to the front of a
`Reaches` precondition via `sep_rw`. -/
theorem pull_proj_call_atoms (ctx : SepProp) (rb : MachineRegs) (sp : BitVec 64) (cap : Nat)
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) :
    (ctx ∗ regsOwn rb ∗ StackBelow sp cap ∗
     ptsToUninit outPtr 160 ∗
     ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
     ptsTo otherPtr dqOther (projNiels51Bytes n)) =
    (ctx ∗ regsOwn rb ∗ StackBelow sp cap ∗
     ptsToUninit outPtr 160 ∗
     ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
     ptsTo otherPtr dqOther (projNiels51Bytes n)) :=
  rfl

private theorem norm_callee_saved_gprs {rb rb' : MachineRegs} (hcs : CalleeSavedPreserved rb rb') :
    rb' = { rb' with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
      x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
      x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } := by
  rcases hcs with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _⟩
  cases rb'
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rfl

/-- Direct `step_atom_call26_frameX30` wrapper for `<&EdwardsPoint as Add<&ProjectiveNielsPoint>>::add`. -/
theorem step_edAddProjNiels {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {nextPc : BitVec 64}
    {rb : MachineRegs} {cap : Nat} {post : BitVec 64 → SepProp}
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : Carbon.ObjLink.relocSiteAt atom.relocs off =
      some { offset := off, kind := .call26, target := .sym edAddProjNielsSym false, addend := 0 })
    (hw0 : (Arm64.word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hpc : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 = nextPc)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 576 ≤ cap)
    (hok : AbiCallOk onExit (pl.callTarget atom.id off (.sym edAddProjNielsSym false))
      ctx (edAddProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q))
    (hx8 : rb.x8 = outPtr) (hx0 : rb.x0 = selfPtr) (hx1 : rb.x1 = otherPtr)
    (hpt : Ed51Valid pt P) (hn : ProjNiels51Valid n Q)
    (hb_out : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hb_self : selfPtr.toNat + 160 ≤ 2 ^ 64)
    (hb_other : otherPtr.toNat + 160 ≤ 2 ^ 64)
    (hcont : ∀ (rb' : MachineRegs),
      CalleeSavedPreserved rb rb' →
      Reaches onExit nextPc
        (ctx ∗ regsOwn { rb' with
            x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
            x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
            x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗
         StackBelow rb.sp cap ∗
         (edAddProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q).post rb rb' ∗ R)
        post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
       ptsToUninit outPtr 160 ∗
       ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
       ptsTo otherPtr dqOther (projNiels51Bytes n) ∗ R)
      post := by
  have hpre :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
       ptsToUninit outPtr 160 ∗
       ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
       ptsTo otherPtr dqOther (projNiels51Bytes n) ∗ R) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
       (edAddProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q).pre rb ∗ R) := by
    dsimp only [edAddProjNielsSpec]
    refine Carbon.sepConj_mono_right ctx (Carbon.sepConj_mono_right (regsOwn rb)
      (Carbon.sepConj_mono_right (StackBelow rb.sp cap) ?_))
    have hlhs :
        (ptsToUninit outPtr 160 ∗
         ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
         ptsTo otherPtr dqOther (projNiels51Bytes n) ∗ R) =
        ((ptsToUninit outPtr 160 ∗
          ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
          ptsTo otherPtr dqOther (projNiels51Bytes n)) ∗ R) := by
      simp only [Carbon.sepConj_assoc]
    rw [hlhs]
    refine Carbon.sepConj_mono_left R ?_
    simpa only [Carbon.sepConj_assoc] using
      Carbon.pure_sepConj_intro_left ⟨hx8, hx0, hx1, hpt, hn, hb_out, hb_self, hb_other⟩
        Carbon.Entails.rfl
  refine Reaches.mono_pre hpre ?_
  refine Carbon.ObjLink.step_atom_call26_frameX30
    (edAddProjNielsSpec_frameX30 outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
    hctx hrel rfl rfl rfl hw0 halign_atom hsp hcap hok
    (fun rb' hcs => ?_)
  dsimp only [edAddProjNielsSpec]
  rw [hpc, norm_callee_saved_gprs hcs]
  exact hcont rb' hcs

/-- Direct `step_atom_call26_frameX30` wrapper for `<&EdwardsPoint as Sub<&ProjectiveNielsPoint>>::sub`. -/
theorem step_edSubProjNiels {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {nextPc : BitVec 64}
    {rb : MachineRegs} {cap : Nat} {post : BitVec 64 → SepProp}
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : Carbon.ObjLink.relocSiteAt atom.relocs off =
      some { offset := off, kind := .call26, target := .sym edSubProjNielsSym false, addend := 0 })
    (hw0 : (Arm64.word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hpc : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 = nextPc)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 576 ≤ cap)
    (hok : AbiCallOk onExit (pl.callTarget atom.id off (.sym edSubProjNielsSym false))
      ctx (edSubProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q))
    (hx8 : rb.x8 = outPtr) (hx0 : rb.x0 = selfPtr) (hx1 : rb.x1 = otherPtr)
    (hpt : Ed51Valid pt P) (hn : ProjNiels51Valid n Q)
    (hb_out : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hb_self : selfPtr.toNat + 160 ≤ 2 ^ 64)
    (hb_other : otherPtr.toNat + 160 ≤ 2 ^ 64)
    (hcont : ∀ (rb' : MachineRegs),
      CalleeSavedPreserved rb rb' →
      Reaches onExit nextPc
        (ctx ∗ regsOwn { rb' with
            x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
            x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
            x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗
         StackBelow rb.sp cap ∗
         (edSubProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q).post rb rb' ∗ R)
        post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
       ptsToUninit outPtr 160 ∗
       ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
       ptsTo otherPtr dqOther (projNiels51Bytes n) ∗ R)
      post := by
  have hpre :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
       ptsToUninit outPtr 160 ∗
       ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
       ptsTo otherPtr dqOther (projNiels51Bytes n) ∗ R) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
       (edSubProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q).pre rb ∗ R) := by
    dsimp only [edSubProjNielsSpec]
    refine Carbon.sepConj_mono_right ctx (Carbon.sepConj_mono_right (regsOwn rb)
      (Carbon.sepConj_mono_right (StackBelow rb.sp cap) ?_))
    have hlhs :
        (ptsToUninit outPtr 160 ∗
         ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
         ptsTo otherPtr dqOther (projNiels51Bytes n) ∗ R) =
        ((ptsToUninit outPtr 160 ∗
          ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
          ptsTo otherPtr dqOther (projNiels51Bytes n)) ∗ R) := by
      simp only [Carbon.sepConj_assoc]
    rw [hlhs]
    refine Carbon.sepConj_mono_left R ?_
    simpa only [Carbon.sepConj_assoc] using
      Carbon.pure_sepConj_intro_left ⟨hx8, hx0, hx1, hpt, hn, hb_out, hb_self, hb_other⟩
        Carbon.Entails.rfl
  refine Reaches.mono_pre hpre ?_
  refine Carbon.ObjLink.step_atom_call26_frameX30
    (edSubProjNielsSpec_frameX30 outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
    hctx hrel rfl rfl rfl hw0 halign_atom hsp hcap hok
    (fun rb' hcs => ?_)
  dsimp only [edSubProjNielsSpec]
  rw [hpc, norm_callee_saved_gprs hcs]
  exact hcont rb' hcs

theorem sp_sub2016_align16 {sp : BitVec 64} (hal : sp.toNat % 16 = 0) (hbnd : 2016 ≤ sp.toNat) :
    (sp - 2016#64).toNat % 16 = 0 := by
  have hsub : (sp - 2016#64).toNat = sp.toNat - 2016 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 2016 ≤ sp.toNat; omega)
  omega

theorem sp_sub2368_align16 {sp : BitVec 64} (hal : sp.toNat % 16 = 0) (hbnd : 2368 ≤ sp.toNat) :
    (sp - 2368#64).toNat % 16 = 0 := by
  have hsub : (sp - 2368#64).toNat = sp.toNat - 2368 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 2368 ≤ sp.toNat; omega)
  omega

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulProjCall
