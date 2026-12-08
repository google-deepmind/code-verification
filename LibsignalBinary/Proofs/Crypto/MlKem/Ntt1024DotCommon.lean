/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 -- proof-setup: allow-public-import

/-!
# Shared Kyber-1024 NEON Dot-Product Algebra, Opaque Sub-Atom Links & Quarter Slicing (`Ntt1024DotCommon`)

Provides opaque `SubLink` sub-atom placement combinators (preventing `shiftPl.atomAddr` unfolding),
128-byte `polyQ0..3Bytes` and 32-byte `zetaQ0..3Bytes` quarter-slicing lemmas, closed zeta
evaluators, 4-iteration dot-product accumulation lemmas, and 13-slot spill + 19-SIMD hybrid
accumulator predicates for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon

open Arm64 (leBytes16 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp Entails Reaches regsOwn MachineRegs ptsTo ptsToUninit ptsTo_append
  sepConj_assoc sepConj_comm sepConj_left_comm sepConj_elim_right
  sepConj_mono sepConj_mono_left sepConj_mono_right bupd_frame_r ptsTo_uninit_of_full
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.MLKEM (Poly16 neonPolyNttMul16 bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  PolyVec128 vec128ToPoly16 polyVec128_vec128ToPoly16 vec128ToPoly16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdAdd8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetaTableAt_eq_zetasTimesMontgomeryR zetasTimesMontgomeryR_getD
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (polyAdd16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  zetaAtom subAtom shiftPl codeAtomLoaded_subslice_noRelocs simdIns16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (
  poly32Bytes poly32Bytes_congr poly32Bytes_zero
  bytesToPoly16_poly32Bytes polyVec128_polyAdd16 polyAdd16_comm polyAdd16_zero_right
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem (
  polySlot8 ptsTo_tree8_128 zetaSlot16 ptsTo_tree16_16 spillSlot13 ptsTo_tree13_128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 (
  zetaTreeBytes zetaTreeNttBytes roDataAtomLoaded_zetaTree
  reaches_enter_subAtom_zeta_of reaches_enter_subAtom_zetaNtt reaches_exit_subAtom_zeta
  reaches_enter_subAtom reaches_exit_subAtom
  neonPolyNttMul16_size nttMulNeonPairWithZ
  nttMulZLo nttMulZHi nttMulNeonPair_eq nttMulNeonPair_swap_eq
)

/-! ## 1. Opaque `SubLink` & Named `subAtom` Entry/Exit Combinators -/

/-- Non-`@[expose]` link relation keeping `pl'` abstract during `sym_ntt_seg` and `mlkem_step`. -/
def SubLink (atom : AtomSep.ObjLink.CodeAtom) (pl : LinkPlacement) (start : Nat)
    (pl' : LinkPlacement) : Prop :=
  pl' = shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)

theorem SubLink.pc_zero {atom : AtomSep.ObjLink.CodeAtom} {pl pl' : LinkPlacement}
    {brOff : Nat} (sub : AtomSep.ObjLink.CodeAtom) (h : SubLink atom pl brOff pl') :
    pl.atomAddr atom.id + BitVec.ofNat 64 brOff = pl'.atomAddr sub.id + 0#64 := by
  rcases h with rfl
  change _ = (pl.atomAddr atom.id + BitVec.ofNat 64 brOff) + 0#64; simp

theorem SubLink.pc_step {atom : AtomSep.ObjLink.CodeAtom} {pl pl' : LinkPlacement}
    {brOff : Nat} {delta target : BitVec 64} (sub : AtomSep.ObjLink.CodeAtom)
    (h : SubLink atom pl brOff pl')
    (heq : BitVec.ofNat 64 brOff + delta = target := by decide +kernel) :
    pl'.atomAddr sub.id + delta = pl.atomAddr atom.id + target := by
  rcases h with rfl
  change (pl.atomAddr atom.id + BitVec.ofNat 64 brOff) + delta = _
  rw [BitVec.add_assoc, heq]

theorem SubLink.pc_sub {atom : AtomSep.ObjLink.CodeAtom} {pl pl' : LinkPlacement}
    {brOff : Nat} {back target : BitVec 64} (sub : AtomSep.ObjLink.CodeAtom)
    (h : SubLink atom pl brOff pl')
    (heq : BitVec.ofNat 64 brOff - back = target := by decide +kernel) :
    pl'.atomAddr sub.id - back = pl.atomAddr atom.id + target := by
  rcases h with rfl
  subst heq
  change (pl.atomAddr atom.id + BitVec.ofNat 64 brOff) - back = _
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem reaches_dupl_br_subAtom {onExit : ProcessOutcome → Prop}
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    {idx totalLen brOff : Nat} {bs : List (BitVec 8)}
    {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (sub : AtomSep.ObjLink.CodeAtom) (hsub : sub = subAtom idx bs)
    (halen : atom.bytes.length = totalLen)
    (hbs : bs = (atom.bytes.drop brOff).take 4)
    (hbody : ∀ pl' : LinkPlacement, SubLink atom pl brOff pl' →
      Reaches onExit pc (CodeAtomLoaded sub pl' ∗ CodeAtomLoaded atom pl ∗ P) post)
    (hstart4 : brOff % 4 = 0 := by decide +kernel)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide +kernel)
    (hbnd : brOff + 4 ≤ totalLen := by decide +kernel)
    (hrel : atom.relocs.all (fun r => decide (r.offset < brOff ∨ brOff + 4 ≤ r.offset)) = true :=
      by decide +kernel) :
    Reaches onExit pc (CodeAtomLoaded atom pl ∗ P) post := by
  subst hsub
  refine Reaches.dupl_pers ?_
  have hslice := codeAtomLoaded_subslice_noRelocs (pl := pl) (idx := idx)
    halen hbs (by decide) hstart4 halign hbnd hrel
  exact Reaches.mono_pre (sepConj_mono_left _ hslice) (hbody _ rfl)

theorem reaches_enter_named_subAtom {onExit : ProcessOutcome → Prop}
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    {idx totalLen start len : Nat} {bs : List (BitVec 8)}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (sub : AtomSep.ObjLink.CodeAtom) (hsub : sub = subAtom idx bs)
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
    {atom : AtomSep.ObjLink.CodeAtom} {pl pl' : LinkPlacement}
    {idx start stopOff endOff : Nat} {bs : List (BitVec 8)}
    {Q P' : SepProp} {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (sub : AtomSep.ObjLink.CodeAtom) (hsub : sub = subAtom idx bs)
    (hlink : SubLink atom pl start pl')
    (hend : start + stopOff = endOff)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 endOff)
      (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ P') post)
    (hperm : Q = (CodeAtomLoaded atom pl ∗ P') := by sep_perm) :
    Reaches onExit (pl'.atomAddr sub.id + BitVec.ofNat 64 stopOff)
      (CodeAtomLoaded sub pl' ∗ regsOwn rb' ∗ Q) post := by
  rcases hlink with rfl; rw [hperm]; subst hsub
  exact reaches_exit_subAtom hend hcont

theorem reaches_enter_named_subAtom_zetaNtt {onExit : ProcessOutcome → Prop}
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    {idx totalLen start len : Nat} {bs : List (BitVec 8)}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (sub : AtomSep.ObjLink.CodeAtom) (hsub : sub = subAtom idx bs)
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
    {atom : AtomSep.ObjLink.CodeAtom} {pl pl' : LinkPlacement}
    {idx start stopOff endOff : Nat} {bs : List (BitVec 8)}
    {Q P' : SepProp} {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (sub : AtomSep.ObjLink.CodeAtom) (hsub : sub = subAtom idx bs)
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

/-! ## 2. 4-Quarter Slicing of `poly32Bytes` (`4 × 128`B) and `zetaTreeBytes` (`4 × 32`B) -/

@[expose] def polyQ0Bytes (f : Fin 32 → BitVec 128) : List (BitVec 8) :=
  (((leBytes128 (f 0) ++ leBytes128 (f 1)) ++ (leBytes128 (f 2) ++ leBytes128 (f 3))) ++
   ((leBytes128 (f 4) ++ leBytes128 (f 5)) ++ (leBytes128 (f 6) ++ leBytes128 (f 7))))

@[expose] def polyQ1Bytes (f : Fin 32 → BitVec 128) : List (BitVec 8) :=
  (((leBytes128 (f 8) ++ leBytes128 (f 9)) ++ (leBytes128 (f 10) ++ leBytes128 (f 11))) ++
   ((leBytes128 (f 12) ++ leBytes128 (f 13)) ++ (leBytes128 (f 14) ++ leBytes128 (f 15))))

@[expose] def polyQ2Bytes (f : Fin 32 → BitVec 128) : List (BitVec 8) :=
  (((leBytes128 (f 16) ++ leBytes128 (f 17)) ++ (leBytes128 (f 18) ++ leBytes128 (f 19))) ++
   ((leBytes128 (f 20) ++ leBytes128 (f 21)) ++ (leBytes128 (f 22) ++ leBytes128 (f 23))))

@[expose] def polyQ3Bytes (f : Fin 32 → BitVec 128) : List (BitVec 8) :=
  (((leBytes128 (f 24) ++ leBytes128 (f 25)) ++ (leBytes128 (f 26) ++ leBytes128 (f 27))) ++
   ((leBytes128 (f 28) ++ leBytes128 (f 29)) ++ (leBytes128 (f 30) ++ leBytes128 (f 31))))

theorem ptsTo_poly32Bytes_quarters (addr : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 128) :
    ptsTo addr dq (poly32Bytes f) =
      (ptsTo addr dq (polyQ0Bytes f) ∗
       ptsTo (addr + 0x80#64) dq (polyQ1Bytes f) ∗
       ptsTo (addr + 0x100#64) dq (polyQ2Bytes f) ∗
       ptsTo (addr + 0x180#64) dq (polyQ3Bytes f)) := by
  have h0 : (polyQ0Bytes f).length = 0x80 := by simp [polyQ0Bytes]
  have h1 : (polyQ1Bytes f).length = 0x80 := by simp [polyQ1Bytes]
  have h2 : (polyQ2Bytes f).length = 0x80 := by simp [polyQ2Bytes]
  have h3 : (polyQ3Bytes f).length = 0x80 := by simp [polyQ3Bytes]
  have h01 : (polyQ0Bytes f ++ polyQ1Bytes f).length = 0x100 := by simp [h0, h1]
  have h23 : (polyQ2Bytes f ++ polyQ3Bytes f).length = 0x100 := by simp [h2, h3]
  change ptsTo addr dq ((polyQ0Bytes f ++ polyQ1Bytes f) ++ (polyQ2Bytes f ++ polyQ3Bytes f)) = _
  rw [ptsTo_append (by rw [h01, h23]; decide), h01,
      ptsTo_append (by rw [h0, h1]; decide), h0,
      ptsTo_append (by rw [h2, h3]; decide), h2]
  have ha23 : (addr + 0x100#64) + 0x80#64 = addr + 0x180#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha23]; sep_perm

@[expose] def zetaQ0Bytes : List (BitVec 8) :=
  ((((leBytes16 0xfbb1#16 ++ leBytes16 0x01ae#16) ++
     (leBytes16 0x022b#16 ++ leBytes16 0x034b#16)) ++
    ((leBytes16 0xfb1d#16 ++ leBytes16 0x0367#16) ++
     (leBytes16 0x060e#16 ++ leBytes16 0x0069#16))) ++
   (((leBytes16 0x01a6#16 ++ leBytes16 0x024b#16) ++
     (leBytes16 0x00b1#16 ++ leBytes16 0xff15#16)) ++
    ((leBytes16 0xfedd#16 ++ leBytes16 0xfe34#16) ++
     (leBytes16 0x0626#16 ++ leBytes16 0x0675#16))))

@[expose] def zetaQ1Bytes : List (BitVec 8) :=
  ((((leBytes16 0xff0a#16 ++ leBytes16 0x030a#16) ++
     (leBytes16 0x0487#16 ++ leBytes16 0xff6d#16)) ++
    ((leBytes16 0xfcf7#16 ++ leBytes16 0x05cb#16) ++
     (leBytes16 0xfda6#16 ++ leBytes16 0x045f#16))) ++
   (((leBytes16 0xf9ca#16 ++ leBytes16 0x0284#16) ++
     (leBytes16 0xfc98#16 ++ leBytes16 0x015d#16)) ++
    ((leBytes16 0x01a2#16 ++ leBytes16 0x0149#16) ++
     (leBytes16 0xff64#16 ++ leBytes16 0xffb5#16))))

@[expose] def zetaQ2Bytes : List (BitVec 8) :=
  ((((leBytes16 0x0331#16 ++ leBytes16 0x0449#16) ++
     (leBytes16 0x025b#16 ++ leBytes16 0x0262#16)) ++
    ((leBytes16 0x052a#16 ++ leBytes16 0xfafb#16) ++
     (leBytes16 0xfa47#16 ++ leBytes16 0x0180#16))) ++
   (((leBytes16 0xfb41#16 ++ leBytes16 0xff78#16) ++
     (leBytes16 0x04c2#16 ++ leBytes16 0xfac9#16)) ++
    ((leBytes16 0xfc96#16 ++ leBytes16 0x00dc#16) ++
     (leBytes16 0xfb5d#16 ++ leBytes16 0xf985#16))))

@[expose] def zetaQ3Bytes : List (BitVec 8) :=
  ((((leBytes16 0xfb5f#16 ++ leBytes16 0xfa06#16) ++
     (leBytes16 0xfb02#16 ++ leBytes16 0x031a#16)) ++
    ((leBytes16 0xfa1a#16 ++ leBytes16 0xfcaa#16) ++
     (leBytes16 0xfc9a#16 ++ leBytes16 0x01de#16))) ++
   (((leBytes16 0xff94#16 ++ leBytes16 0xfecc#16) ++
     (leBytes16 0x03e4#16 ++ leBytes16 0x03df#16)) ++
    ((leBytes16 0x03be#16 ++ leBytes16 0xfa4c#16) ++
     (leBytes16 0x05f2#16 ++ leBytes16 0x065c#16))))

@[expose] def zetaQuartersSep (zetaBase : BitVec 64) : SepProp :=
  ptsTo (zetaBase + 0x80#64) .discarded zetaQ0Bytes ∗
  ptsTo (zetaBase + 0xa0#64) .discarded zetaQ1Bytes ∗
  ptsTo (zetaBase + 0xc0#64) .discarded zetaQ2Bytes ∗
  ptsTo (zetaBase + 0xe0#64) .discarded zetaQ3Bytes

theorem roDataAtomLoaded_zetaQuarters (pl : LinkPlacement) :
    RODataAtomLoaded zetaAtom pl ⊢ zetaQuartersSep (pl.atomAddr zetaAtom.id) := by
  apply Entails.trans (roDataAtomLoaded_zetaTree pl)
  let zLo := (((leBytes128 0x00ca011f058e05d5fa13fe99fd0afbec#128 ++
     leBytes128 0x05bcfa3efb4e03c200b60629026eff55#128) ++
    (leBytes128 0xff7ef9be05b2fcc3017f0108fad3023d#128 ++
     leBytes128 0xf9ddff33019bf9fa026002dc03f9fd57#128)) ++
   ((leBytes128 0xf9f8fee605d3faf303f7fdd8028c04c7#128 ++
     leBytes128 0x05bd007efb76f9aefd66fec0fff80204#128) ++
    (leBytes128 0xfc49ff09fa73006b033efef1ffa6fcab#128 ++
     leBytes128 0xfb0502a5fbd701c0fd2bfa1c03c1fe72#128)))
  have hzLo : zLo.length = 0x80 := by simp [zLo]
  have hq0 : zetaQ0Bytes.length = 0x20 := by decide
  have hq1 : zetaQ1Bytes.length = 0x20 := by decide
  have hq2 : zetaQ2Bytes.length = 0x20 := by decide
  have hq3 : zetaQ3Bytes.length = 0x20 := by decide
  have hq01 : (zetaQ0Bytes ++ zetaQ1Bytes).length = 0x40 := by simp [hq0, hq1]
  have hq23 : (zetaQ2Bytes ++ zetaQ3Bytes).length = 0x40 := by simp [hq2, hq3]
  have hqAll : ((zetaQ0Bytes ++ zetaQ1Bytes) ++ (zetaQ2Bytes ++ zetaQ3Bytes)).length = 0x80 := by
    rw [List.length_append, hq01, hq23]
  change ptsTo _ .discarded (zLo ++ ((zetaQ0Bytes ++ zetaQ1Bytes) ++ (zetaQ2Bytes ++ zetaQ3Bytes))) ⊢ _
  rw [ptsTo_append (by rw [hzLo, hqAll]; decide), hzLo]
  apply Entails.trans (sepConj_elim_right _ _)
  let zb := pl.atomAddr zetaAtom.id
  rw [ptsTo_append (by rw [hq01, hq23]; decide), hq01,
      ptsTo_append (by rw [hq0, hq1]; decide), hq0,
      ptsTo_append (by rw [hq2, hq3]; decide), hq2]
  have ha1 : (zb + 0x80#64) + 0x20#64 = zb + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : (zb + 0x80#64) + 0x40#64 = zb + 0xc0#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : (zb + 0xc0#64) + 0x20#64 = zb + 0xe0#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2, ha3]
  unfold zetaQuartersSep
  rw [show ((ptsTo (zb + 0x80#64) .discarded zetaQ0Bytes ∗
             ptsTo (zb + 0xa0#64) .discarded zetaQ1Bytes) ∗
            (ptsTo (zb + 0xc0#64) .discarded zetaQ2Bytes ∗
             ptsTo (zb + 0xe0#64) .discarded zetaQ3Bytes)) =
      (ptsTo (zb + 0x80#64) .discarded zetaQ0Bytes ∗
       ptsTo (zb + 0xa0#64) .discarded zetaQ1Bytes ∗
       ptsTo (zb + 0xc0#64) .discarded zetaQ2Bytes ∗
       ptsTo (zb + 0xe0#64) .discarded zetaQ3Bytes) by sep_perm]
  exact Entails.refl _

theorem reaches_enter_named_subAtom_zetaQ {onExit : ProcessOutcome → Prop}
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    {idx totalLen start len : Nat} {bs : List (BitVec 8)}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (sub : AtomSep.ObjLink.CodeAtom) (hsub : sub = subAtom idx bs)
    (halen : atom.bytes.length = totalLen)
    (hbs : bs = (atom.bytes.drop start).take len)
    (hbody : ∀ pl' : LinkPlacement, SubLink atom pl start pl' →
      Reaches onExit (pl'.atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub pl' ∗ regsOwn rb ∗ zetaQuartersSep (pl.atomAddr zetaAtom.id) ∗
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
  have hsub' := codeAtomLoaded_subslice_noRelocs (pl := pl) (idx := idx)
    halen hbs hlen4 hstart4 halign hbnd hrel
  refine Reaches.mono_pre ?_ (hbody _ rfl)
  rw [show (RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
      CodeAtomLoaded atom pl ∗ CodeAtomLoaded atom pl ∗ regsOwn rb ∗ P) =
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
      CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P) by sep_perm]
  exact sepConj_mono hsub'
    (sepConj_mono_right _ (sepConj_mono_left _ (roDataAtomLoaded_zetaQuarters pl)))

theorem reaches_exit_named_subAtom_zetaQ {onExit : ProcessOutcome → Prop}
    {atom : AtomSep.ObjLink.CodeAtom} {pl pl' : LinkPlacement}
    {idx start stopOff endOff : Nat} {bs : List (BitVec 8)}
    {Q P' : SepProp} {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (sub : AtomSep.ObjLink.CodeAtom) (hsub : sub = subAtom idx bs)
    (hlink : SubLink atom pl start pl')
    (hend : start + stopOff = endOff)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 endOff)
      (CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗ P') post)
    (hperm : Q =
      (zetaQuartersSep (pl.atomAddr zetaAtom.id) ∗
       CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P') := by sep_perm) :
    Reaches onExit (pl'.atomAddr sub.id + BitVec.ofNat 64 stopOff)
      (CodeAtomLoaded sub pl' ∗ regsOwn rb' ∗ Q) post := by
  rcases hlink with rfl; rw [hperm]; subst hsub
  have hpc : (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr
      (subAtom idx bs).id + BitVec.ofNat 64 stopOff =
      pl.atomAddr atom.id + BitVec.ofNat 64 endOff := by
    change (pl.atomAddr atom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 stopOff = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc]
  refine Reaches.mono_pre ?_ hcont
  let cSub := CodeAtomLoaded (subAtom idx bs)
    (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start))
  rw [show (cSub ∗ regsOwn rb' ∗ zetaQuartersSep (pl.atomAddr zetaAtom.id) ∗
       CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P') =
      ((cSub ∗ zetaQuartersSep (pl.atomAddr zetaAtom.id)) ∗
       (CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗ P')) by sep_perm]
  exact sepConj_elim_right _ _

/-! ## 3. Closed Zeta Evaluators, Quarter `polyQ*Bytes` Steps & Dot-Product Algebra -/

@[expose] def nttMulZLoLit (c : Nat) : BitVec 128 :=
  let z0 := montZetaAt (64 + 4 * c); let z2 := montZetaAt (64 + 4 * c + 2)
  simdIns16 (simdIns16 (simdIns16 ((z0.zeroExtend 32).zeroExtend 128) 1 z2) 2 (-z0)) 3 (-z2)

@[expose] def nttMulZHiLit (c : Nat) : BitVec 128 :=
  let z1 := montZetaAt (64 + 4 * c + 1); let z3 := montZetaAt (64 + 4 * c + 3)
  simdIns16 (simdIns16 (simdIns16 ((z1.zeroExtend 32).zeroExtend 128) 1 z3) 2 (-z1)) 3 (-z3)

theorem nttMulZLo_eq_lit {c : Nat} (hc : c < 16) : nttMulZLo c = nttMulZLoLit c := by
  unfold nttMulZLo nttMulZLoLit
  rw [zetaTableAt_eq_zetasTimesMontgomeryR (by omega : 64 + 4 * c < 128),
      zetasTimesMontgomeryR_getD (by omega : 64 + 4 * c < 128),
      zetaTableAt_eq_zetasTimesMontgomeryR (by omega : 64 + 4 * c + 2 < 128),
      zetasTimesMontgomeryR_getD (by omega : 64 + 4 * c + 2 < 128)]

theorem nttMulZHi_eq_lit {c : Nat} (hc : c < 16) : nttMulZHi c = nttMulZHiLit c := by
  unfold nttMulZHi nttMulZHiLit
  rw [zetaTableAt_eq_zetasTimesMontgomeryR (by omega : 64 + 4 * c + 1 < 128),
      zetasTimesMontgomeryR_getD (by omega : 64 + 4 * c + 1 < 128),
      zetaTableAt_eq_zetasTimesMontgomeryR (by omega : 64 + 4 * c + 3 < 128),
      zetasTimesMontgomeryR_getD (by omega : 64 + 4 * c + 3 < 128)]

theorem nttMulPair_step {c : Nat} (hc : c < 16) {zLo zHi : BitVec 128}
    (hzLo : zLo = nttMulZLoLit c) (hzHi : zHi = nttMulZHiLit c) (a b : Poly16) :
    nttMulNeonPairWithZ zLo zHi
      (PolyVec128 a ⟨2 * c, by omega⟩) (PolyVec128 a ⟨2 * c + 1, by omega⟩)
      (PolyVec128 b ⟨2 * c, by omega⟩) (PolyVec128 b ⟨2 * c + 1, by omega⟩) =
    (PolyVec128 (neonPolyNttMul16 a b) ⟨2 * c, by omega⟩,
     PolyVec128 (neonPolyNttMul16 a b) ⟨2 * c + 1, by omega⟩) :=
  nttMulNeonPair_eq hc (hzLo.trans (nttMulZLo_eq_lit hc).symm)
    (hzHi.trans (nttMulZHi_eq_lit hc).symm) a b

theorem nttMulPair_swap_step {c : Nat} (hc : c < 16) {zLo zHi : BitVec 128}
    (hzLo : zLo = nttMulZLoLit c) (hzHi : zHi = nttMulZHiLit c) (a b : Poly16) :
    nttMulNeonPairWithZ zLo zHi
      (PolyVec128 b ⟨2 * c, by omega⟩) (PolyVec128 b ⟨2 * c + 1, by omega⟩)
      (PolyVec128 a ⟨2 * c, by omega⟩) (PolyVec128 a ⟨2 * c + 1, by omega⟩) =
    (PolyVec128 (neonPolyNttMul16 a b) ⟨2 * c, by omega⟩,
     PolyVec128 (neonPolyNttMul16 a b) ⟨2 * c + 1, by omega⟩) :=
  nttMulNeonPair_swap_eq hc (hzLo.trans (nttMulZLo_eq_lit hc).symm)
    (hzHi.trans (nttMulZHi_eq_lit hc).symm) a b

theorem polyQ0Bytes_eq {v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128} (g : Fin 32 → BitVec 128)
    (h0 : (v0, v1) = (g 0, g 1)) (h1 : (v2, v3) = (g 2, g 3))
    (h2 : (v4, v5) = (g 4, g 5)) (h3 : (v6, v7) = (g 6, g 7)) :
    (((leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) ++
     ((leBytes128 v4 ++ leBytes128 v5) ++ (leBytes128 v6 ++ leBytes128 v7))) =
    polyQ0Bytes g := by
  cases h0; cases h1; cases h2; cases h3; rfl

theorem polyQ1Bytes_eq {v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128} (g : Fin 32 → BitVec 128)
    (h0 : (v0, v1) = (g 8, g 9)) (h1 : (v2, v3) = (g 10, g 11))
    (h2 : (v4, v5) = (g 12, g 13)) (h3 : (v6, v7) = (g 14, g 15)) :
    (((leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) ++
     ((leBytes128 v4 ++ leBytes128 v5) ++ (leBytes128 v6 ++ leBytes128 v7))) =
    polyQ1Bytes g := by
  cases h0; cases h1; cases h2; cases h3; rfl

theorem polyQ2Bytes_eq {v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128} (g : Fin 32 → BitVec 128)
    (h0 : (v0, v1) = (g 16, g 17)) (h1 : (v2, v3) = (g 18, g 19))
    (h2 : (v4, v5) = (g 20, g 21)) (h3 : (v6, v7) = (g 22, g 23)) :
    (((leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) ++
     ((leBytes128 v4 ++ leBytes128 v5) ++ (leBytes128 v6 ++ leBytes128 v7))) =
    polyQ2Bytes g := by
  cases h0; cases h1; cases h2; cases h3; rfl

theorem polyQ3Bytes_eq {v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128} (g : Fin 32 → BitVec 128)
    (h0 : (v0, v1) = (g 24, g 25)) (h1 : (v2, v3) = (g 26, g 27))
    (h2 : (v4, v5) = (g 28, g 29)) (h3 : (v6, v7) = (g 30, g 31)) :
    (((leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) ++
     ((leBytes128 v4 ++ leBytes128 v5) ++ (leBytes128 v6 ++ leBytes128 v7))) =
    polyQ3Bytes g := by
  cases h0; cases h1; cases h2; cases h3; rfl

theorem poly32Bytes_add_eq (prod acc : Poly16) :
    ((((leBytes128 (simdAdd8h (PolyVec128 prod 0) (PolyVec128 acc 0)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 1) (PolyVec128 acc 1))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 2) (PolyVec128 acc 2)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 3) (PolyVec128 acc 3)))) ++
      ((leBytes128 (simdAdd8h (PolyVec128 prod 4) (PolyVec128 acc 4)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 5) (PolyVec128 acc 5))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 6) (PolyVec128 acc 6)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 7) (PolyVec128 acc 7))))) ++
     (((leBytes128 (simdAdd8h (PolyVec128 prod 8) (PolyVec128 acc 8)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 9) (PolyVec128 acc 9))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 10) (PolyVec128 acc 10)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 11) (PolyVec128 acc 11)))) ++
      ((leBytes128 (simdAdd8h (PolyVec128 prod 12) (PolyVec128 acc 12)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 13) (PolyVec128 acc 13))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 14) (PolyVec128 acc 14)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 15) (PolyVec128 acc 15)))))) ++
    ((((leBytes128 (simdAdd8h (PolyVec128 prod 16) (PolyVec128 acc 16)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 17) (PolyVec128 acc 17))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 18) (PolyVec128 acc 18)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 19) (PolyVec128 acc 19)))) ++
      ((leBytes128 (simdAdd8h (PolyVec128 prod 20) (PolyVec128 acc 20)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 21) (PolyVec128 acc 21))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 22) (PolyVec128 acc 22)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 23) (PolyVec128 acc 23))))) ++
     (((leBytes128 (simdAdd8h (PolyVec128 prod 24) (PolyVec128 acc 24)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 25) (PolyVec128 acc 25))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 26) (PolyVec128 acc 26)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 27) (PolyVec128 acc 27)))) ++
      ((leBytes128 (simdAdd8h (PolyVec128 prod 28) (PolyVec128 acc 28)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 29) (PolyVec128 acc 29))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 30) (PolyVec128 acc 30)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 31) (PolyVec128 acc 31)))))) =
    poly32Bytes (PolyVec128 (polyAdd16 prod acc)) := by
  change poly32Bytes (fun k => simdAdd8h (PolyVec128 prod k) (PolyVec128 acc k)) = _
  exact poly32Bytes_congr fun k => (polyVec128_polyAdd16 prod acc k).symm

@[expose] def neonDot4Poly16 (a0 a1 a2 a3 b0 b1 b2 b3 : Poly16) : Poly16 :=
  polyAdd16
    (polyAdd16 (polyAdd16 (neonPolyNttMul16 a0 b0) (neonPolyNttMul16 a1 b1))
      (neonPolyNttMul16 a2 b2))
    (neonPolyNttMul16 a3 b3)

@[expose] def zeroPoly16 : Poly16 := vec128ToPoly16 (fun _ => 0#128)

theorem replicate512_eq_poly32Bytes_zeroPoly16 :
    List.replicate 512 0#8 = poly32Bytes (PolyVec128 zeroPoly16) := by
  unfold zeroPoly16; rw [polyVec128_vec128ToPoly16]; exact poly32Bytes_zero.symm

theorem dot4_accum_from_zero (a0 a1 a2 a3 b0 b1 b2 b3 : Poly16) :
    polyAdd16 (neonPolyNttMul16 a3 b3)
      (polyAdd16 (neonPolyNttMul16 a2 b2)
        (polyAdd16 (neonPolyNttMul16 a1 b1)
          (polyAdd16 (neonPolyNttMul16 a0 b0) zeroPoly16))) =
      neonDot4Poly16 a0 a1 a2 a3 b0 b1 b2 b3 := by
  unfold neonDot4Poly16 zeroPoly16
  rw [polyAdd16_zero_right (neonPolyNttMul16_size a0 b0),
      polyAdd16_comm (neonPolyNttMul16 a1 b1),
      polyAdd16_comm (neonPolyNttMul16 a2 b2),
      polyAdd16_comm (neonPolyNttMul16 a3 b3)]

theorem bytesToPoly16_poly32Bytes_dot4 (a0 a1 a2 a3 b0 b1 b2 b3 : Poly16) :
    bytesToPoly16 (poly32Bytes (PolyVec128 (neonDot4Poly16 a0 a1 a2 a3 b0 b1 b2 b3))) =
      neonDot4Poly16 a0 a1 a2 a3 b0 b1 b2 b3 := by
  rw [bytesToPoly16_poly32Bytes, vec128ToPoly16_polyVec128 (by simp [neonDot4Poly16, polyAdd16])]

/-! ## 4. Shared 13-Slot Spill Tree (`208` B) & 19-Register SIMD Accumulator -/

@[expose] def spill13Bytes (f : Fin 32 → BitVec 128) : List (BitVec 8) :=
  ((((leBytes128 (f 12) ++ leBytes128 (f 11)) ++ (leBytes128 (f 10) ++ leBytes128 (f 9))) ++
    ((leBytes128 (f 8) ++ leBytes128 (f 7)) ++ (leBytes128 (f 6) ++ leBytes128 (f 5)))) ++
   (((leBytes128 (f 4) ++ leBytes128 (f 3)) ++ (leBytes128 (f 2) ++ leBytes128 (f 1))) ++
    leBytes128 (f 0)))

theorem spill13Bytes_length (f : Fin 32 → BitVec 128) : (spill13Bytes f).length = 208 := by
  simp [spill13Bytes]

theorem spill13Bytes_congr {f g : Fin 32 → BitVec 128} (h : ∀ k : Fin 32, f k = g k) :
    spill13Bytes f = spill13Bytes g := by
  unfold spill13Bytes
  rw [h 12, h 11, h 10, h 9, h 8, h 7, h 6, h 5, h 4, h 3, h 2, h 1, h 0]

theorem replicate208_eq_spill13Bytes_zeroPoly16 :
    List.replicate 208 0#8 = spill13Bytes (PolyVec128 zeroPoly16) := by
  unfold zeroPoly16; rw [polyVec128_vec128ToPoly16]; decide +kernel

theorem spill13Bytes_add_eq (prod acc : Poly16) :
    ((((leBytes128 (simdAdd8h (PolyVec128 prod 12) (PolyVec128 acc 12)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 11) (PolyVec128 acc 11))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 10) (PolyVec128 acc 10)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 9) (PolyVec128 acc 9)))) ++
      ((leBytes128 (simdAdd8h (PolyVec128 prod 8) (PolyVec128 acc 8)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 7) (PolyVec128 acc 7))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 6) (PolyVec128 acc 6)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 5) (PolyVec128 acc 5))))) ++
     (((leBytes128 (simdAdd8h (PolyVec128 prod 4) (PolyVec128 acc 4)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 3) (PolyVec128 acc 3))) ++
       (leBytes128 (simdAdd8h (PolyVec128 prod 2) (PolyVec128 acc 2)) ++
        leBytes128 (simdAdd8h (PolyVec128 prod 1) (PolyVec128 acc 1)))) ++
      leBytes128 (simdAdd8h (PolyVec128 prod 0) (PolyVec128 acc 0)))) =
    spill13Bytes (PolyVec128 (polyAdd16 prod acc)) := by
  change spill13Bytes (fun k => simdAdd8h (PolyVec128 prod k) (PolyVec128 acc k)) = _
  exact spill13Bytes_congr fun k => (polyVec128_polyAdd16 prod acc k).symm

theorem reaches_restore_spill208 {onExit : ProcessOutcome → Prop} {pc spillPtr : BitVec 64}
    {f : Fin 32 → BitVec 128} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ptsToUninit spillPtr 208 ∗ P) post) :
    Reaches onExit pc (ptsTo spillPtr .full (spill13Bytes f) ∗ P) post := by
  refine Reaches.bupd_left ?_ h
  have hu := ptsTo_uninit_of_full spillPtr (spill13Bytes f)
  rw [spill13Bytes_length] at hu
  exact Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _)

@[expose] def HybridAccRegs (acc : Poly16) (rb : MachineRegs) : Prop :=
  rb.simd.v22 = PolyVec128 acc 13 ∧ rb.simd.v23 = PolyVec128 acc 14 ∧
  rb.simd.v24 = PolyVec128 acc 15 ∧ rb.simd.v25 = PolyVec128 acc 16 ∧
  rb.simd.v26 = PolyVec128 acc 17 ∧ rb.simd.v27 = PolyVec128 acc 18 ∧
  rb.simd.v28 = PolyVec128 acc 19 ∧ rb.simd.v29 = PolyVec128 acc 20 ∧
  rb.simd.v30 = PolyVec128 acc 21 ∧ rb.simd.v31 = PolyVec128 acc 22 ∧
  rb.simd.v8 = PolyVec128 acc 23 ∧ rb.simd.v9 = PolyVec128 acc 24 ∧
  rb.simd.v10 = PolyVec128 acc 25 ∧ rb.simd.v11 = PolyVec128 acc 26 ∧
  rb.simd.v12 = PolyVec128 acc 27 ∧ rb.simd.v13 = PolyVec128 acc 28 ∧
  rb.simd.v14 = PolyVec128 acc 29 ∧ rb.simd.v15 = PolyVec128 acc 30 ∧
  rb.simd.v1 = PolyVec128 acc 31

@[expose] def HybridZeroRegs (rb : MachineRegs) : Prop :=
  rb.simd.v22 = 0#128 ∧ rb.simd.v23 = 0#128 ∧ rb.simd.v24 = 0#128 ∧ rb.simd.v25 = 0#128 ∧
  rb.simd.v26 = 0#128 ∧ rb.simd.v27 = 0#128 ∧ rb.simd.v28 = 0#128 ∧ rb.simd.v29 = 0#128 ∧
  rb.simd.v30 = 0#128 ∧ rb.simd.v31 = 0#128 ∧ rb.simd.v8 = 0#128 ∧ rb.simd.v9 = 0#128 ∧
  rb.simd.v10 = 0#128 ∧ rb.simd.v11 = 0#128 ∧ rb.simd.v12 = 0#128 ∧ rb.simd.v13 = 0#128 ∧
  rb.simd.v14 = 0#128 ∧ rb.simd.v15 = 0#128 ∧ rb.simd.v1 = 0#128

theorem hybridAccRegs_of_zero {rb : MachineRegs} (hz : HybridZeroRegs rb) :
    HybridAccRegs zeroPoly16 rb := by
  unfold HybridAccRegs zeroPoly16; rw [polyVec128_vec128ToPoly16]; exact hz

@[expose] def HybridSimdPres (rb rb' : MachineRegs) : Prop :=
  rb'.simd.v22 = rb.simd.v22 ∧ rb'.simd.v23 = rb.simd.v23 ∧
  rb'.simd.v24 = rb.simd.v24 ∧ rb'.simd.v25 = rb.simd.v25 ∧
  rb'.simd.v26 = rb.simd.v26 ∧ rb'.simd.v27 = rb.simd.v27 ∧
  rb'.simd.v28 = rb.simd.v28 ∧ rb'.simd.v29 = rb.simd.v29 ∧
  rb'.simd.v30 = rb.simd.v30 ∧ rb'.simd.v31 = rb.simd.v31 ∧
  rb'.simd.v8 = rb.simd.v8 ∧ rb'.simd.v9 = rb.simd.v9 ∧
  rb'.simd.v10 = rb.simd.v10 ∧ rb'.simd.v11 = rb.simd.v11 ∧
  rb'.simd.v12 = rb.simd.v12 ∧ rb'.simd.v13 = rb.simd.v13 ∧
  rb'.simd.v14 = rb.simd.v14 ∧ rb'.simd.v15 = rb.simd.v15 ∧
  rb'.simd.v1 = rb.simd.v1

theorem HybridAccRegs.mono {acc : Poly16} {rb rb' : MachineRegs}
    (hacc : HybridAccRegs acc rb) (hp : HybridSimdPres rb rb') : HybridAccRegs acc rb' := by
  unfold HybridAccRegs HybridSimdPres at *
  rcases hacc with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩
  rcases hp with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18⟩
  exact ⟨b0.trans a0, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5,
    b6.trans a6, b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11,
    b12.trans a12, b13.trans a13, b14.trans a14, b15.trans a15, b16.trans a16, b17.trans a17,
    b18.trans a18⟩

/-! ## 5. 16-Byte / 2-Byte Slot Decompositions for O(1) `sym_ntt_seg` Stepping -/

theorem ptsTo_polyQ0_slots (addr : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 128) :
    ptsTo addr dq (polyQ0Bytes f) =
      polySlot8 addr dq (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) :=
  ptsTo_tree8_128 addr dq (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)

theorem ptsTo_polyQ1_slots (addr : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 128) :
    ptsTo addr dq (polyQ1Bytes f) =
      polySlot8 addr dq (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) :=
  ptsTo_tree8_128 addr dq (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15)

theorem ptsTo_polyQ2_slots (addr : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 128) :
    ptsTo addr dq (polyQ2Bytes f) =
      polySlot8 addr dq (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) :=
  ptsTo_tree8_128 addr dq (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23)

theorem ptsTo_polyQ3_slots (addr : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 128) :
    ptsTo addr dq (polyQ3Bytes f) =
      polySlot8 addr dq (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) :=
  ptsTo_tree8_128 addr dq (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31)

theorem ptsTo_poly32_slots (addr : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 128) :
    ptsTo addr dq (poly32Bytes f) =
      (polySlot8 addr dq (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ∗
       polySlot8 (addr + 0x80#64) dq (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) ∗
       polySlot8 (addr + 0x100#64) dq (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) ∗
       polySlot8 (addr + 0x180#64) dq (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31)) := by
  rw [ptsTo_poly32Bytes_quarters, ptsTo_polyQ0_slots, ptsTo_polyQ1_slots,
      ptsTo_polyQ2_slots, ptsTo_polyQ3_slots]

theorem ptsTo_fold_poly32_slots (addr : BitVec 64) (dq : Dfrac)
    (v00 v01 v02 v03 v04 v05 v06 v07 v08 v09 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128) :
    (polySlot8 addr dq v00 v01 v02 v03 v04 v05 v06 v07 ∗
     polySlot8 (addr + 0x80#64) dq v08 v09 v10 v11 v12 v13 v14 v15 ∗
     polySlot8 (addr + 0x100#64) dq v16 v17 v18 v19 v20 v21 v22 v23 ∗
     polySlot8 (addr + 0x180#64) dq v24 v25 v26 v27 v28 v29 v30 v31) =
    ptsTo addr dq
      (((((leBytes128 v00 ++ leBytes128 v01) ++ (leBytes128 v02 ++ leBytes128 v03)) ++
         ((leBytes128 v04 ++ leBytes128 v05) ++ (leBytes128 v06 ++ leBytes128 v07))) ++
        (((leBytes128 v08 ++ leBytes128 v09) ++ (leBytes128 v10 ++ leBytes128 v11)) ++
         ((leBytes128 v12 ++ leBytes128 v13) ++ (leBytes128 v14 ++ leBytes128 v15)))) ++
       ((((leBytes128 v16 ++ leBytes128 v17) ++ (leBytes128 v18 ++ leBytes128 v19)) ++
         ((leBytes128 v20 ++ leBytes128 v21) ++ (leBytes128 v22 ++ leBytes128 v23))) ++
        (((leBytes128 v24 ++ leBytes128 v25) ++ (leBytes128 v26 ++ leBytes128 v27)) ++
         ((leBytes128 v28 ++ leBytes128 v29) ++ (leBytes128 v30 ++ leBytes128 v31))))) := by
  let f : Fin 32 → BitVec 128 := fun i =>
    match i.val with
    | 0 => v00 | 1 => v01 | 2 => v02 | 3 => v03 | 4 => v04 | 5 => v05 | 6 => v06 | 7 => v07
    | 8 => v08 | 9 => v09 | 10 => v10 | 11 => v11 | 12 => v12 | 13 => v13 | 14 => v14 | 15 => v15
    | 16 => v16 | 17 => v17 | 18 => v18 | 19 => v19 | 20 => v20 | 21 => v21 | 22 => v22 | 23 => v23
    | 24 => v24 | 25 => v25 | 26 => v26 | 27 => v27 | 28 => v28 | 29 => v29 | 30 => v30 | _ => v31
  exact (ptsTo_poly32_slots addr dq f).symm

theorem ptsTo_poly32_slots_tail (addr : BitVec 64) (dq : Dfrac)
    (f : Fin 32 → BitVec 128) (R : SepProp) :
    (polySlot8 addr dq (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ∗
     polySlot8 (addr + 0x80#64) dq (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) ∗
     polySlot8 (addr + 0x100#64) dq (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) ∗
     polySlot8 (addr + 0x180#64) dq (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) ∗ R) =
    (ptsTo addr dq (poly32Bytes f) ∗ R) := by
  rw [ptsTo_poly32_slots]; sep_perm

theorem ptsTo_fold_poly32_tail (addr : BitVec 64) (dq : Dfrac)
    (v00 v01 v02 v03 v04 v05 v06 v07 v08 v09 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128)
    (R : SepProp) :
    (polySlot8 addr dq v00 v01 v02 v03 v04 v05 v06 v07 ∗
     polySlot8 (addr + 0x80#64) dq v08 v09 v10 v11 v12 v13 v14 v15 ∗
     polySlot8 (addr + 0x100#64) dq v16 v17 v18 v19 v20 v21 v22 v23 ∗
     polySlot8 (addr + 0x180#64) dq v24 v25 v26 v27 v28 v29 v30 v31 ∗ R) =
    (ptsTo addr dq
      (((((leBytes128 v00 ++ leBytes128 v01) ++ (leBytes128 v02 ++ leBytes128 v03)) ++
         ((leBytes128 v04 ++ leBytes128 v05) ++ (leBytes128 v06 ++ leBytes128 v07))) ++
        (((leBytes128 v08 ++ leBytes128 v09) ++ (leBytes128 v10 ++ leBytes128 v11)) ++
         ((leBytes128 v12 ++ leBytes128 v13) ++ (leBytes128 v14 ++ leBytes128 v15)))) ++
       ((((leBytes128 v16 ++ leBytes128 v17) ++ (leBytes128 v18 ++ leBytes128 v19)) ++
         ((leBytes128 v20 ++ leBytes128 v21) ++ (leBytes128 v22 ++ leBytes128 v23))) ++
        (((leBytes128 v24 ++ leBytes128 v25) ++ (leBytes128 v26 ++ leBytes128 v27)) ++
         ((leBytes128 v28 ++ leBytes128 v29) ++ (leBytes128 v30 ++ leBytes128 v31))))) ∗ R) := by
  rw [← ptsTo_fold_poly32_slots]; sep_perm

theorem ptsTo_spill13_slots (addr : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 128) :
    ptsTo addr dq (spill13Bytes f) =
      spillSlot13 addr dq (f 12) (f 11) (f 10) (f 9) (f 8) (f 7) (f 6) (f 5)
        (f 4) (f 3) (f 2) (f 1) (f 0) :=
  ptsTo_tree13_128 addr dq (f 12) (f 11) (f 10) (f 9) (f 8) (f 7) (f 6) (f 5)
    (f 4) (f 3) (f 2) (f 1) (f 0)

theorem ptsTo_fold_spill13_slots (addr : BitVec 64) (dq : Dfrac)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 : BitVec 128) :
    spillSlot13 addr dq w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 =
    ptsTo addr dq
      ((((leBytes128 w0 ++ leBytes128 w1) ++ (leBytes128 w2 ++ leBytes128 w3)) ++
        ((leBytes128 w4 ++ leBytes128 w5) ++ (leBytes128 w6 ++ leBytes128 w7))) ++
       (((leBytes128 w8 ++ leBytes128 w9) ++ (leBytes128 w10 ++ leBytes128 w11)) ++
        leBytes128 w12)) :=
  (ptsTo_tree13_128 addr dq w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12).symm

theorem ptsTo_zetaQ0_slots (addr : BitVec 64) :
    ptsTo addr .discarded zetaQ0Bytes =
      zetaSlot16 addr .discarded
        0xfbb1#16 0x01ae#16 0x022b#16 0x034b#16 0xfb1d#16 0x0367#16 0x060e#16 0x0069#16
        0x01a6#16 0x024b#16 0x00b1#16 0xff15#16 0xfedd#16 0xfe34#16 0x0626#16 0x0675#16 :=
  ptsTo_tree16_16 addr .discarded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem ptsTo_zetaQ1_slots (addr : BitVec 64) :
    ptsTo addr .discarded zetaQ1Bytes =
      zetaSlot16 addr .discarded
        0xff0a#16 0x030a#16 0x0487#16 0xff6d#16 0xfcf7#16 0x05cb#16 0xfda6#16 0x045f#16
        0xf9ca#16 0x0284#16 0xfc98#16 0x015d#16 0x01a2#16 0x0149#16 0xff64#16 0xffb5#16 :=
  ptsTo_tree16_16 addr .discarded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem ptsTo_zetaQ2_slots (addr : BitVec 64) :
    ptsTo addr .discarded zetaQ2Bytes =
      zetaSlot16 addr .discarded
        0x0331#16 0x0449#16 0x025b#16 0x0262#16 0x052a#16 0xfafb#16 0xfa47#16 0x0180#16
        0xfb41#16 0xff78#16 0x04c2#16 0xfac9#16 0xfc96#16 0x00dc#16 0xfb5d#16 0xf985#16 :=
  ptsTo_tree16_16 addr .discarded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem ptsTo_zetaQ3_slots (addr : BitVec 64) :
    ptsTo addr .discarded zetaQ3Bytes =
      zetaSlot16 addr .discarded
        0xfb5f#16 0xfa06#16 0xfb02#16 0x031a#16 0xfa1a#16 0xfcaa#16 0xfc9a#16 0x01de#16
        0xff94#16 0xfecc#16 0x03e4#16 0x03df#16 0x03be#16 0xfa4c#16 0x05f2#16 0x065c#16 :=
  ptsTo_tree16_16 addr .discarded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem finish_mul_q {onExit : ProcessOutcome → Prop} {pc zAddr aAddr bAddr sAddr : BitVec 64}
    {dA dB : Dfrac} {zBs aBs bBs qBs : List (BitVec 8)}
    {v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128}
    {cSub reg R : SepProp} {post : BitVec 64 → SepProp}
    (hq : (((leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) ++
           ((leBytes128 v4 ++ leBytes128 v5) ++ (leBytes128 v6 ++ leBytes128 v7))) = qBs)
    (hcont : Reaches onExit pc
      (cSub ∗ reg ∗ ptsTo zAddr .discarded zBs ∗ ptsTo aAddr dA aBs ∗ ptsTo bAddr dB bBs ∗
       ptsTo sAddr .full qBs ∗ R) post) :
    Reaches onExit pc
      (cSub ∗ reg ∗ ptsTo zAddr .discarded zBs ∗ ptsTo aAddr dA aBs ∗ ptsTo bAddr dB bBs ∗
       polySlot8 sAddr .full v0 v1 v2 v3 v4 v5 v6 v7 ∗ R) post := by
  rw [← ptsTo_tree8_128, hq]; exact hcont

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon
