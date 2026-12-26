/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import

/-!
# Sub-Atom Combinators & 32-Vector Polynomial Memory Tree (`FromSeedSubBase`)

Shared relocation-free `subAtom` entry/exit combinators, `call26` stepping wrapper, `kpSaveArea`,
and balanced depth-5 `poly32Bytes` representation (`512` B) for `generate_keypair_compressed`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase

open Arm64 (leBytes64 leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs SepProp SepPersistent Dfrac AbiSpec AbiCallOk CalleeSavedPreserved
  CalleeSavedAt StackBelow Entails Reaches regsOwn ptsTo ptsToUninit
  ptsTo_uninit_of_full sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_right bupd_frame_r pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (
  CodeAtom LinkPlacement RelocSite CodeAtomLoaded RODataAtomLoaded relocSiteAt
  step_atom_call26_frameX30
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  fromSeedAtom generateKeypairAtom zetaAtom zetaTreeBytes zetaTreeNttBytes
  roDataAtomLoaded_zetaTree roDataAtomLoaded_zetaTreeNtt
  vecs128Bytes poly16VecBytes poly16VecBytes_bytesToPoly16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly16 bytesToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 PolyVec128 vec128ToPoly16 vec128ToPoly16_size getD_vec128ToPoly16
  lane16_polyVec128 polyVec128_vec128ToPoly16
)

/-! ## 1. Cached Atom Lengths, `SubLink`, Sub-Atom Entry/Exit, & `call26` Combinators -/

theorem fromSeedAtom_len : fromSeedAtom.bytes.length = 96 := by decide +kernel

theorem generateKeypairAtom_len : generateKeypairAtom.bytes.length = 30864 := by decide +kernel

/-- The `160`-byte (`0xa0`) callee-saved register save area at `[sp + 0x7510 .. sp + 0x75b0)`. -/
@[expose] def kpSaveArea (sp : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  CalleeSavedAt (sp + 0x7510#64)
    [rb0.simd.v15.truncate 64, rb0.simd.v14.truncate 64,
     rb0.simd.v13.truncate 64, rb0.simd.v12.truncate 64,
     rb0.simd.v11.truncate 64, rb0.simd.v10.truncate 64,
     rb0.simd.v9.truncate 64, rb0.simd.v8.truncate 64,
     rb0.x29, rb0.x30, rb0.x28, rb0.x27,
     rb0.x26, rb0.x25, rb0.x24, rb0.x23,
     rb0.x22, rb0.x21, rb0.x20, rb0.x19]

theorem bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C : SepProp} {r : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = r → Reaches onExit pc (C ∗ regsOwn rb' ∗ Rest) post) :
    Reaches onExit pc (C ∗ regsOwn r ∗ Rest) post :=
  h r rfl

theorem stackBelow_sp_bound (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  unfold StackBelow
  refine pure_sepConj_elim_left fun h => ?_
  exact pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

/-- Framing-friendly `BL` (`call26`) step rule on large `CodeAtom`s. -/
theorem step_call26_fast {onExit : ProcessOutcome → Prop}
    {ctx P Frame : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    {entry : BitVec 64} {rb : MachineRegs} {cap : Nat} {spec : AbiSpec}
    {post : BitVec 64 → SepProp}
    (hx30 : spec.FrameX30)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hven : pl.veneerAt atom.id off = none)
    (hent : pl.targetBase r.target = entry)
    (hok : AbiCallOk onExit entry ctx spec)
    (hkind : r.kind = .call26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (hndef : pl.isUndefWeakTarget r.target = false := by decide)
    (hw0 : (word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hpre : P ⊢ StackBelow rb.sp cap ∗ spec.pre rb ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ Frame) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ P) post := by
  have hct : pl.callTarget atom.id off r.target = entry := by
    simp [LinkPlacement.callTarget, hven, hent]
  have hpre' : (ctx ∗ regsOwn rb ∗ P) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ Frame) :=
    sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) hpre)
  refine Reaches.mono_pre hpre' ?_
  refine step_atom_call26_frameX30 hx30 hctx hrel hkind hadd hndef hw0 halign_atom hsp hcap
    (hct.symm ▸ hok) fun rb' hcs => ?_
  rw [AtomSep.atomAddr_add_off_add4]
  exact hcont rb' hcs

/-- Non-`@[expose]` link relation keeping `pl'` abstract inside `subAtom` proofs. -/
def SubLink (atom : CodeAtom) (pl : LinkPlacement) (start : Nat) (pl' : LinkPlacement) : Prop :=
  pl' = shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)

theorem SubLink.pc_zero {atom : CodeAtom} {pl pl' : LinkPlacement}
    {brOff : Nat} (sub : CodeAtom) (h : SubLink atom pl brOff pl') :
    pl.atomAddr atom.id + BitVec.ofNat 64 brOff = pl'.atomAddr sub.id + 0#64 := by
  rcases h with rfl
  change _ = (pl.atomAddr atom.id + BitVec.ofNat 64 brOff) + 0#64; simp

theorem SubLink.pc_step {atom : CodeAtom} {pl pl' : LinkPlacement}
    {brOff : Nat} {delta target : BitVec 64} (sub : CodeAtom)
    (h : SubLink atom pl brOff pl')
    (heq : BitVec.ofNat 64 brOff + delta = target := by decide +kernel) :
    pl'.atomAddr sub.id + delta = pl.atomAddr atom.id + target := by
  rcases h with rfl
  change (pl.atomAddr atom.id + BitVec.ofNat 64 brOff) + delta = _
  rw [BitVec.add_assoc, heq]

/-- Enter a relocation-free `subAtom` without `zetaAtom` duplication. -/
theorem reaches_enter_subAtom {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement}
    {idx totalLen start len : Nat} {bs : List (BitVec 8)}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (halen : atom.bytes.length = totalLen)
    (hbs : bs = (atom.bytes.drop start).take len)
    (hlen4 : len % 4 = 0 := by decide +kernel)
    (hstart4 : start % 4 = 0 := by decide +kernel)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide +kernel)
    (hbnd : start + len ≤ totalLen := by decide +kernel)
    (hrel : atom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true :=
      by decide +kernel)
    (hbody : Reaches onExit
      ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id + 0#64)
      (CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗
       regsOwn rb ∗ CodeAtomLoaded atom pl ∗ P) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ P) post := by
  have hpc : pl.atomAddr atom.id + BitVec.ofNat 64 start =
      (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + 0#64 := by
    change _ = (pl.atomAddr atom.id + BitVec.ofNat 64 start) + 0#64; simp
  rw [hpc]
  refine Reaches.dupl_pers ?_
  have hsub := codeAtomLoaded_subslice_noRelocs (pl := pl) (idx := idx)
    hbs hlen4 hstart4 halign (halen.symm ▸ hbnd) hrel
  refine Reaches.mono_pre ?_ hbody
  rw [show (CodeAtomLoaded atom pl ∗ CodeAtomLoaded atom pl ∗ regsOwn rb ∗ P) =
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ CodeAtomLoaded atom pl ∗ P) by sep_perm]
  exact sepConj_mono_left _ hsub

/-- Drop temporary `subAtom` persistent fact at `stopOff`. -/
theorem reaches_exit_subAtom {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement}
    {idx start stopOff endOff : Nat} {bs : List (BitVec 8)}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (hend : start + stopOff = endOff)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 endOff)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ P) post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + BitVec.ofNat 64 stopOff)
      (CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗
       regsOwn rb ∗ CodeAtomLoaded atom pl ∗ P) post := by
  have hpc : (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr
      (subAtom idx bs).id + BitVec.ofNat 64 stopOff =
      pl.atomAddr atom.id + BitVec.ofNat 64 endOff := by
    change (pl.atomAddr atom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 stopOff = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc]
  refine Reaches.mono_pre ?_ hcont
  rw [show (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗
       regsOwn rb ∗ CodeAtomLoaded atom pl ∗ P) =
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗
       (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ P)) by sep_perm]
  exact sepConj_elim_right _ _

theorem reaches_enter_named_subAtom {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement}
    {idx totalLen start len : Nat} {bs : List (BitVec 8)}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (sub : CodeAtom) (hsub : sub = subAtom idx bs)
    (halen : atom.bytes.length = totalLen)
    (hbs : bs = (atom.bytes.drop start).take len)
    (hbody : ∀ pl' : LinkPlacement, SubLink atom pl start pl' →
      Reaches onExit (pl'.atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub pl' ∗ regsOwn rb ∗ CodeAtomLoaded atom pl ∗ P) post)
    (hlen4 : len % 4 = 0 := by decide +kernel)
    (hstart4 : start % 4 = 0 := by decide +kernel)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide +kernel)
    (hbnd : start + len ≤ totalLen := by decide +kernel)
    (hrel : atom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true :=
      by decide +kernel) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ P) post := by
  subst hsub
  exact reaches_enter_subAtom halen hbs hlen4 hstart4 halign hbnd hrel (hbody _ rfl)

theorem reaches_exit_named_subAtom {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl pl' : LinkPlacement}
    {idx start stopOff endOff : Nat} {bs : List (BitVec 8)}
    {Q P' : SepProp} {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (sub : CodeAtom) (hsub : sub = subAtom idx bs)
    (hlink : SubLink atom pl start pl')
    (hend : start + stopOff = endOff)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 endOff)
      (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ P') post)
    (hperm : Q = (CodeAtomLoaded atom pl ∗ P') := by sep_perm) :
    Reaches onExit (pl'.atomAddr sub.id + BitVec.ofNat 64 stopOff)
      (CodeAtomLoaded sub pl' ∗ regsOwn rb' ∗ Q) post := by
  rcases hlink with rfl; rw [hperm]; subst hsub
  exact reaches_exit_subAtom hend hcont

/-- Enter a relocation-free `subAtom` while duplicating persistent `CodeAtomLoaded` and
    `RODataAtomLoaded zetaAtom pl` into a chosen byte-tree `zt`. -/
theorem reaches_enter_subAtom_zeta_of {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement}
    {idx totalLen start len : Nat} {bs zt : List (BitVec 8)}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (hzeta : RODataAtomLoaded zetaAtom pl ⊢ ptsTo (pl.atomAddr zetaAtom.id) .discarded zt)
    (halen : atom.bytes.length = totalLen)
    (hbs : bs = (atom.bytes.drop start).take len)
    (hlen4 : len % 4 = 0 := by decide +kernel)
    (hstart4 : start % 4 = 0 := by decide +kernel)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide +kernel)
    (hbnd : start + len ≤ totalLen := by decide +kernel)
    (hrel : atom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true :=
      by decide +kernel)
    (hbody : Reaches onExit
      ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id + 0#64)
      (CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗
       regsOwn rb ∗ ptsTo (pl.atomAddr zetaAtom.id) .discarded zt ∗
       CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ P) post := by
  have hpc : pl.atomAddr atom.id + BitVec.ofNat 64 start =
      (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + 0#64 := by
    change _ = (pl.atomAddr atom.id + BitVec.ofNat 64 start) + 0#64; simp
  rw [hpc]
  refine Reaches.dupl_pers ?_
  rw [show (CodeAtomLoaded atom pl ∗ CodeAtomLoaded atom pl ∗
      RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ P) =
      (RODataAtomLoaded zetaAtom pl ∗ CodeAtomLoaded atom pl ∗
      CodeAtomLoaded atom pl ∗ regsOwn rb ∗ P) by sep_perm]
  refine Reaches.dupl_pers ?_
  have hsub := codeAtomLoaded_subslice_noRelocs (pl := pl) (idx := idx)
    hbs hlen4 hstart4 halign (halen.symm ▸ hbnd) hrel
  refine Reaches.mono_pre ?_ hbody
  rw [show (RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
      CodeAtomLoaded atom pl ∗ CodeAtomLoaded atom pl ∗ regsOwn rb ∗ P) =
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
      CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P) by sep_perm]
  exact sepConj_mono hsub (sepConj_mono_right _ (sepConj_mono_left _ hzeta))

theorem reaches_enter_subAtom_zeta {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement}
    {idx totalLen start len : Nat} {bs : List (BitVec 8)}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (halen : atom.bytes.length = totalLen)
    (hbs : bs = (atom.bytes.drop start).take len)
    (hlen4 : len % 4 = 0 := by decide +kernel)
    (hstart4 : start % 4 = 0 := by decide +kernel)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide +kernel)
    (hbnd : start + len ≤ totalLen := by decide +kernel)
    (hrel : atom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true :=
      by decide +kernel)
    (hbody : Reaches onExit
      ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id + 0#64)
      (CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗
       regsOwn rb ∗ ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeBytes ∗
       CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ P) post :=
  reaches_enter_subAtom_zeta_of (roDataAtomLoaded_zetaTree pl)
    halen hbs hlen4 hstart4 halign hbnd hrel hbody

theorem reaches_enter_subAtom_zetaNtt {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement}
    {idx totalLen start len : Nat} {bs : List (BitVec 8)}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (halen : atom.bytes.length = totalLen)
    (hbs : bs = (atom.bytes.drop start).take len)
    (hlen4 : len % 4 = 0 := by decide +kernel)
    (hstart4 : start % 4 = 0 := by decide +kernel)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide +kernel)
    (hbnd : start + len ≤ totalLen := by decide +kernel)
    (hrel : atom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true :=
      by decide +kernel)
    (hbody : Reaches onExit
      ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id + 0#64)
      (CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗
       regsOwn rb ∗ ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
       CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ P) post :=
  reaches_enter_subAtom_zeta_of (roDataAtomLoaded_zetaTreeNtt pl)
    halen hbs hlen4 hstart4 halign hbnd hrel hbody

theorem reaches_exit_subAtom_zeta {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement}
    {idx start stopOff endOff : Nat} {bs zt : List (BitVec 8)}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (hend : start + stopOff = endOff)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 endOff)
      (CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ P) post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + BitVec.ofNat 64 stopOff)
      (CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗
       regsOwn rb ∗ ptsTo (pl.atomAddr zetaAtom.id) .discarded zt ∗
       CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P) post := by
  have hpc : (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr
      (subAtom idx bs).id + BitVec.ofNat 64 stopOff =
      pl.atomAddr atom.id + BitVec.ofNat 64 endOff := by
    change (pl.atomAddr atom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 stopOff = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc]
  refine Reaches.mono_pre ?_ hcont
  rw [show (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗
       regsOwn rb ∗ ptsTo (pl.atomAddr zetaAtom.id) .discarded zt ∗
       CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P) =
      ((CodeAtomLoaded (subAtom idx bs)
          (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗
        ptsTo (pl.atomAddr zetaAtom.id) .discarded zt) ∗
       (CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ P)) by sep_perm]
  exact sepConj_elim_right _ _

theorem reaches_enter_named_subAtom_zetaNtt {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement}
    {idx totalLen start len : Nat} {bs : List (BitVec 8)}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (sub : CodeAtom) (hsub : sub = subAtom idx bs)
    (halen : atom.bytes.length = totalLen)
    (hbs : bs = (atom.bytes.drop start).take len)
    (hbody : ∀ pl' : LinkPlacement, SubLink atom pl start pl' →
      Reaches onExit (pl'.atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub pl' ∗ regsOwn rb ∗
         ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
         CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P) post)
    (hlen4 : len % 4 = 0 := by decide +kernel)
    (hstart4 : start % 4 = 0 := by decide +kernel)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide +kernel)
    (hbnd : start + len ≤ totalLen := by decide +kernel)
    (hrel : atom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true :=
      by decide +kernel) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ P) post := by
  subst hsub
  exact reaches_enter_subAtom_zetaNtt halen hbs hlen4 hstart4 halign hbnd hrel (hbody _ rfl)

theorem reaches_exit_named_subAtom_zeta {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl pl' : LinkPlacement}
    {idx start stopOff endOff : Nat} {bs : List (BitVec 8)}
    {Q P' : SepProp} {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (sub : CodeAtom) (hsub : sub = subAtom idx bs)
    (hlink : SubLink atom pl start pl') (zt : List (BitVec 8))
    (hend : start + stopOff = endOff)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 endOff)
      (CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗ P') post)
    (hperm : Q =
      (ptsTo (pl.atomAddr zetaAtom.id) .discarded zt ∗
       CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P') := by sep_perm) :
    Reaches onExit (pl'.atomAddr sub.id + BitVec.ofNat 64 stopOff)
      (CodeAtomLoaded sub pl' ∗ regsOwn rb' ∗ Q) post := by
  rcases hlink with rfl; rw [hperm]; subst hsub
  exact reaches_exit_subAtom_zeta (zt := zt) hend hcont

/-! ## 2. Balanced 32-Vector `poly32Bytes` Representation (`512` B) -/

theorem array_ext_getD {α : Type} {a b : Array α} (d : α)
    (ha_sz : a.size = 256) (hb_sz : b.size = 256)
    (h : ∀ idx < 256, a.getD idx d = b.getD idx d) : a = b := by
  apply Array.ext (ha_sz.trans hb_sz.symm)
  intro idx h1 h2
  have ha : a[idx] = a.getD idx d := by simp [Array.getD, h1]
  have hb : b[idx] = b.getD idx d := by simp [Array.getD, h2]
  rw [ha, hb]; exact h idx (ha_sz ▸ h1)

theorem list_ext_getD {α : Type} {a b : List α} (d : α)
    (ha_len : a.length = 512) (hb_len : b.length = 512)
    (h : ∀ idx < 512, a.getD idx d = b.getD idx d) : a = b := by
  apply List.ext_getElem (ha_len.trans hb_len.symm)
  intro idx h1 h2
  have ha : a[idx] = a.getD idx d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
  have hb : b[idx] = b.getD idx d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
  rw [ha, hb]; exact h idx (ha_len ▸ h1)

theorem getD_ofFn_256 {α : Type} (f : Fin 256 → α) (idx : Nat) (d : α) (h : idx < 256) :
    (Array.ofFn f).getD idx d = f ⟨idx, h⟩ := by
  simp [Array.getD, h]

/-- Balanced depth-5 binary `++` tree of 32 128-bit little-endian vectors (`512` bytes). -/
@[expose] def poly32Bytes (f : Fin 32 → BitVec 128) : List (BitVec 8) :=
  ((((leBytes128 (f 0) ++ leBytes128 (f 1)) ++ (leBytes128 (f 2) ++ leBytes128 (f 3))) ++
    ((leBytes128 (f 4) ++ leBytes128 (f 5)) ++ (leBytes128 (f 6) ++ leBytes128 (f 7)))) ++
   (((leBytes128 (f 8) ++ leBytes128 (f 9)) ++ (leBytes128 (f 10) ++ leBytes128 (f 11))) ++
    ((leBytes128 (f 12) ++ leBytes128 (f 13)) ++ (leBytes128 (f 14) ++ leBytes128 (f 15))))) ++
  ((((leBytes128 (f 16) ++ leBytes128 (f 17)) ++ (leBytes128 (f 18) ++ leBytes128 (f 19))) ++
    ((leBytes128 (f 20) ++ leBytes128 (f 21)) ++ (leBytes128 (f 22) ++ leBytes128 (f 23)))) ++
   (((leBytes128 (f 24) ++ leBytes128 (f 25)) ++ (leBytes128 (f 26) ++ leBytes128 (f 27))) ++
    ((leBytes128 (f 28) ++ leBytes128 (f 29)) ++ (leBytes128 (f 30) ++ leBytes128 (f 31)))))

private def buildPolyTree (f : Fin 32 → BitVec 128) : Nat → Nat → List (BitVec 8)
  | 0, base => leBytes128 (f ⟨base % 32, Nat.mod_lt _ (by decide)⟩)
  | d + 1, base => buildPolyTree f d base ++ buildPolyTree f d (base + 2 ^ d)

private theorem poly32Bytes_eq_tree (f : Fin 32 → BitVec 128) :
    poly32Bytes f = buildPolyTree f 5 0 := rfl

private theorem buildPolyTree_length (f : Fin 32 → BitVec 128) :
    ∀ (d base : Nat), (buildPolyTree f d base).length = 16 * 2 ^ d
  | 0, _ => by simp [buildPolyTree]
  | d + 1, _ => by
    simp only [buildPolyTree, List.length_append, buildPolyTree_length f d]
    rw [Nat.pow_succ]; omega

@[simp] theorem poly32Bytes_length (f : Fin 32 → BitVec 128) :
    (poly32Bytes f).length = 512 := by
  rw [poly32Bytes_eq_tree, buildPolyTree_length]; decide

theorem poly32Bytes_congr {f g : Fin 32 → BitVec 128} (h : ∀ i : Fin 32, f i = g i) :
    poly32Bytes f = poly32Bytes g := by rw [show f = g from funext h]

theorem poly32Bytes_zero : poly32Bytes (fun _ => 0#128) = List.replicate 512 0#8 := by
  decide +kernel

private theorem getD_append_left {α : Type} {xs ys : List α} {i : Nat} (d : α)
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type} {xs ys : List α} {i : Nat} (d : α)
    (hi : xs.length ≤ i) : (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem getD_buildPolyTree (f : Fin 32 → BitVec 128) :
    ∀ (d base b : Nat), base + 2 ^ d ≤ 32 → b < 16 * 2 ^ d →
      (buildPolyTree f d base).getD b 0#8 =
        (leBytes128 (f ⟨(base + b / 16) % 32, Nat.mod_lt _ (by decide)⟩)).getD (b % 16) 0#8
  | 0, base, b, _, hb => by
    simp only [buildPolyTree, Nat.pow_zero, Nat.mul_one] at hb ⊢
    have hdiv : b / 16 = 0 := by omega
    have hmod : b % 16 = b := by omega
    simp [hdiv, hmod]
  | d + 1, base, b, hbnd, hb => by
    simp only [buildPolyTree]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases hlo : b < 16 * 2 ^ d
    · rw [getD_append_left _ (by rw [buildPolyTree_length]; exact hlo)]
      exact getD_buildPolyTree f d base b (by omega) hlo
    · rw [getD_append_right _ (by rw [buildPolyTree_length]; omega), buildPolyTree_length]
      have hhi : b - 16 * 2 ^ d < 16 * 2 ^ d := by omega
      rw [getD_buildPolyTree f d (base + 2 ^ d) (b - 16 * 2 ^ d) (by omega) hhi]
      have hq : b / 16 = 2 ^ d + (b - 16 * 2 ^ d) / 16 := by
        have hb_eq : b = (b - 16 * 2 ^ d) + 16 * 2 ^ d := by omega
        conv_lhs => rw [hb_eq]
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 16)]; omega
      have hidx : (⟨(base + 2 ^ d + (b - 16 * 2 ^ d) / 16) % 32,
          Nat.mod_lt _ (by decide)⟩ : Fin 32) =
          ⟨(base + b / 16) % 32, Nat.mod_lt _ (by decide)⟩ := by ext; dsimp; omega
      have hrem : (b - 16 * 2 ^ d) % 16 = b % 16 := by
        have hb_eq : b = (b - 16 * 2 ^ d) + 16 * 2 ^ d := by omega
        conv_rhs => rw [hb_eq]
        rw [Nat.add_mul_mod_self_left]
      rw [hidx, hrem]

theorem getD_poly32Bytes (f : Fin 32 → BitVec 128) {b : Nat} (hb : b < 512) :
    (poly32Bytes f).getD b 0#8 = (leBytes128 (f ⟨b / 16, by omega⟩)).getD (b % 16) 0#8 := by
  rw [poly32Bytes_eq_tree, getD_buildPolyTree f 5 0 b (by decide) hb]
  have hz : (⟨(0 + b / 16) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨b / 16, by omega⟩ := by
    ext; dsimp; omega
  rw [hz]

private theorem getD_leBytes64_eq (x : BitVec 64) (m : Fin 8) :
    (leBytes64 x).getD m.val 0#8 = x.extractLsb' (8 * m.val) 8 := by
  rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hm⟩ <;> try omega
  all_goals (apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [leBytes64, hk])

private theorem getD_leBytes128_eq_lane8 (v : BitVec 128) (m : Fin 16) :
    (leBytes128 v).getD m.val 0#8 = lane8 v m := by
  unfold leBytes128 lane8
  by_cases hm8 : m.val < 8
  · rw [getD_append_left _ (by simp [hm8]), getD_leBytes64_eq _ ⟨m.val, hm8⟩]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h64 : 8 * m.val + k < 64 := by omega
    simp [hk, h64]
  · rw [getD_append_right _ (by simp; omega)]
    have hlen : (leBytes64 (v.extractLsb' 0 64)).length = 8 := by simp
    rw [hlen, getD_leBytes64_eq _ ⟨m.val - 8, by omega⟩]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h64 : 8 * (m.val - 8) + k < 64 := by omega
    have hsum : 64 + (8 * (m.val - 8) + k) = 8 * m.val + k := by omega
    simp [hk, h64, hsum]

private theorem pair_lane8_eq_lane16 (v : BitVec 128) (j : Fin 8) :
    (lane8 v ⟨2 * j.val, by omega⟩).zeroExtend 16 |||
      ((lane8 v ⟨2 * j.val + 1, by omega⟩).zeroExtend 16 <<< 8) = lane16 v j := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk8 : k < 8
  · have h0 : 8 * (2 * j.val) + k = 16 * j.val + k := by omega
    simp [lane8, lane16, hk, hk8, h0]
  · have hsub8 : k - 8 < 8 := by omega
    have hsub16 : k - 8 < 16 := by omega
    have hle8 : 8 ≤ k := by omega
    have h1 : 8 * (2 * j.val + 1) + (k - 8) = 16 * j.val + k := by omega
    rw [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ k hle8]
    simp [lane8, lane16, hk, hk8, hsub8, hsub16, h1]

private theorem toArray_getD_eq (xs : List (BitVec 8)) (k : Nat) :
    xs.toArray.getD k 0#8 = xs.getD k 0#8 := by
  by_cases hk : k < xs.length <;> simp [Array.getD, List.getD_eq_getElem?_getD, hk]

private theorem bytesToPoly16_getD (bs : List (BitVec 8)) {idx : Nat} (h : idx < 256) :
    (bytesToPoly16 bs).getD idx 0#16 =
      (bs.getD (2 * idx) 0#8).zeroExtend 16 |||
      ((bs.getD (2 * idx + 1) 0#8).zeroExtend 16 <<< 8) := by
  unfold bytesToPoly16
  rw [getD_ofFn_256 _ _ _ h]; dsimp only
  rw [toArray_getD_eq, toArray_getD_eq]

@[simp] theorem bytesToPoly16_poly32Bytes (f : Fin 32 → BitVec 128) :
    bytesToPoly16 (poly32Bytes f) = vec128ToPoly16 f := by
  apply array_ext_getD 0#16 (by simp [bytesToPoly16]) (vec128ToPoly16_size _)
  intro idx hidx
  rw [bytesToPoly16_getD _ hidx, getD_vec128ToPoly16 _ idx hidx,
    getD_poly32Bytes f (by omega), getD_poly32Bytes f (by omega)]
  have hd0 : (⟨(2 * idx) / 16, by omega⟩ : Fin 32) = ⟨idx / 8, by omega⟩ := by ext; dsimp; omega
  have hd1 : (⟨(2 * idx + 1) / 16, by omega⟩ : Fin 32) = ⟨idx / 8, by omega⟩ := by ext; dsimp; omega
  have hm0 : (2 * idx) % 16 = 2 * (idx % 8) := by omega
  have hm1 : (2 * idx + 1) % 16 = 2 * (idx % 8) + 1 := by omega
  rw [hd0, hd1, hm0, hm1,
    getD_leBytes128_eq_lane8 _ ⟨2 * (idx % 8), by omega⟩,
    getD_leBytes128_eq_lane8 _ ⟨2 * (idx % 8) + 1, by omega⟩]
  exact pair_lane8_eq_lane16 (f ⟨idx / 8, by omega⟩) ⟨idx % 8, by omega⟩

theorem poly32Bytes_polyVec128_bytesToPoly16 {bs : List (BitVec 8)} (hbs : bs.length = 512) :
    poly32Bytes (PolyVec128 (bytesToPoly16 bs)) = bs := by
  apply list_ext_getD 0#8 (poly32Bytes_length _) hbs
  intro b hb
  rw [getD_poly32Bytes _ hb, getD_leBytes128_eq_lane8 _ ⟨b % 16, by omega⟩]
  let vIdx : Fin 32 := ⟨b / 16, by omega⟩
  let j : Fin 8 := ⟨(b % 16) / 2, by omega⟩
  have hj_lt : 8 * vIdx.val + j.val < 256 := by dsimp [vIdx, j]; omega
  have hlane16 : lane16 (PolyVec128 (bytesToPoly16 bs) vIdx) j =
      (bs.getD (2 * (8 * vIdx.val + j.val)) 0#8).zeroExtend 16 |||
      ((bs.getD (2 * (8 * vIdx.val + j.val) + 1) 0#8).zeroExtend 16 <<< 8) := by
    rw [lane16_polyVec128, bytesToPoly16_getD bs hj_lt]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hl8 : (lane8 (PolyVec128 (bytesToPoly16 bs) vIdx) ⟨b % 16, by omega⟩).getLsbD k =
      (lane16 (PolyVec128 (bytesToPoly16 bs) vIdx) j).getLsbD (8 * (b % 2) + k) := by
    have h16 : 8 * (b % 2) + k < 16 := by omega
    simp only [lane8, lane16, BitVec.getLsbD_extractLsb', hk, h16, decide_true, Bool.true_and]
    congr 1; dsimp [j]; omega
  rw [hl8, hlane16]
  by_cases hb2 : b % 2 = 0
  · have hidx0 : 2 * (8 * vIdx.val + j.val) = b := by dsimp [vIdx, j]; omega
    have hk16 : k < 16 := by omega
    rw [hidx0]; simp [hb2, hk, hk16]
  · have hb2' : b % 2 = 1 := by omega
    have hidx1 : 2 * (8 * vIdx.val + j.val) + 1 = b := by dsimp [vIdx, j]; omega
    have hk16 : 8 + k < 16 := by omega
    have hk16' : k < 16 := by omega
    have hle8 : 8 ≤ 8 + k := by omega
    rw [hidx1, hb2', Nat.mul_one, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ (8 + k) hle8]
    simp [hk16, hk16']

theorem poly32Bytes_eq_vecs128Bytes (f : Fin 32 → BitVec 128) :
    poly32Bytes f = vecs128Bytes f := by
  have h := poly16VecBytes_bytesToPoly16 (poly32Bytes_length f)
  rw [bytesToPoly16_poly32Bytes] at h
  unfold poly16VecBytes at h
  rw [polyVec128_vec128ToPoly16] at h
  exact h.symm

theorem poly32Bytes_eq_poly16VecBytes (p : Poly16) :
    poly32Bytes (PolyVec128 p) = poly16VecBytes p :=
  poly32Bytes_eq_vecs128Bytes (PolyVec128 p)

theorem reaches_with_scratch512 {onExit : ProcessOutcome → Prop} {pc scratchPtr : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ sInit : Fin 32 → BitVec 128,
      Reaches onExit pc (ptsTo scratchPtr .full (poly32Bytes sInit) ∗ P) post) :
    Reaches onExit pc (ptsToUninit scratchPtr 512 ∗ P) post := by
  refine Reaches.materialize_uninit scratchPtr 512 fun bs hbs => ?_
  rw [← poly32Bytes_polyVec128_bytesToPoly16 hbs]
  exact h (PolyVec128 (bytesToPoly16 bs))

theorem reaches_restore_scratch512 {onExit : ProcessOutcome → Prop} {pc scratchPtr : BitVec 64}
    {f : Fin 32 → BitVec 128} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ptsToUninit scratchPtr 512 ∗ P) post) :
    Reaches onExit pc (ptsTo scratchPtr .full (poly32Bytes f) ∗ P) post := by
  refine Reaches.bupd_left ?_ h
  have hu := ptsTo_uninit_of_full scratchPtr (poly32Bytes f)
  rw [poly32Bytes_length] at hu
  exact Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _)

theorem poly32Bytes_of_pairs
    {v00 v01 v02 v03 v04 v05 v06 v07 v08 v09 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    (g : Fin 32 → BitVec 128)
    (h00 : (v00, v01) = (g 0, g 1)) (h01 : (v02, v03) = (g 2, g 3))
    (h02 : (v04, v05) = (g 4, g 5)) (h03 : (v06, v07) = (g 6, g 7))
    (h04 : (v08, v09) = (g 8, g 9)) (h05 : (v10, v11) = (g 10, g 11))
    (h06 : (v12, v13) = (g 12, g 13)) (h07 : (v14, v15) = (g 14, g 15))
    (h08 : (v16, v17) = (g 16, g 17)) (h09 : (v18, v19) = (g 18, g 19))
    (h10 : (v20, v21) = (g 20, g 21)) (h11 : (v22, v23) = (g 22, g 23))
    (h12 : (v24, v25) = (g 24, g 25)) (h13 : (v26, v27) = (g 26, g 27))
    (h14 : (v28, v29) = (g 28, g 29)) (h15 : (v30, v31) = (g 30, g 31)) :
    ((((leBytes128 v00 ++ leBytes128 v01) ++ (leBytes128 v02 ++ leBytes128 v03)) ++
      ((leBytes128 v04 ++ leBytes128 v05) ++ (leBytes128 v06 ++ leBytes128 v07))) ++
     (((leBytes128 v08 ++ leBytes128 v09) ++ (leBytes128 v10 ++ leBytes128 v11)) ++
      ((leBytes128 v12 ++ leBytes128 v13) ++ (leBytes128 v14 ++ leBytes128 v15)))) ++
    ((((leBytes128 v16 ++ leBytes128 v17) ++ (leBytes128 v18 ++ leBytes128 v19)) ++
      ((leBytes128 v20 ++ leBytes128 v21) ++ (leBytes128 v22 ++ leBytes128 v23))) ++
     (((leBytes128 v24 ++ leBytes128 v25) ++ (leBytes128 v26 ++ leBytes128 v27)) ++
      ((leBytes128 v28 ++ leBytes128 v29) ++ (leBytes128 v30 ++ leBytes128 v31)))) =
    poly32Bytes g := by
  cases h00; cases h01; cases h02; cases h03
  cases h04; cases h05; cases h06; cases h07
  cases h08; cases h09; cases h10; cases h11
  cases h12; cases h13; cases h14; cases h15
  rfl

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
