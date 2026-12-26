/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step

/-!
# Kyber-1024 NEON `ntt_multiply` Bridge & Memory-Accumulator Dot Products (`Ntt1024Dot0`)

Provides:
1. `zetaTreeBytes`: a balanced depth-4 `leBytes128` tree for `zetaAtom.bytes` (`256` B) enabling
   `O(log 16)` `withDeepSliceMode` `.rodata` loads, plus reusable `subAtom` + `zetaTreeBytes`
   `Reaches` framing combinators.
2. Exact symmetry (`neonPolyNttMul16_comm`) and 2-vector NEON `ntt_multiply` equivalence
   (`nttMulNeonPair_eq`, `nttMulNeonPair_swap_eq`) reducing both operand orders to
   `PolyVec128 (neonPolyNttMul16 lhs rhs)`.
3. 32-vector assembly helper (`poly32Bytes_of_pairs`) and 512-byte scratch materialization/restoration
   combinators (`reaches_with_scratch512`, `reaches_restore_scratch512`) consumed by `Ntt1024Dot1`
   and `Ntt1024Dot` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0

open Arm64 (leBytes16 leBytes32 leBytes64 leBytes128 ConditionHolds)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp SepPersistent Entails Reaches regsOwn MachineRegs ptsTo ptsToUninit subPState
  sepConj_assoc sepConj_comm sepConj_left_comm sepConj_elim_left sepConj_elim_right
  sepConj_mono sepConj_mono_left sepConj_mono_right bupd_frame_l bupd_frame_r
  ptsTo_uninit_of_full bv64_aligned16_iff_mod16
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
open CryptoGames.MLKEM (
  Poly Poly16 zeroPoly zetasTimesMontgomeryR sqdmulh16
  neonMontgomeryReduce16 neonMontgomeryMul16 neonPolyNttMul16 vecDotNtt bytesToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 pack8x16 dup8x16
  PolyVec128 vec128ToPoly16 ext_lane16
  lane16_pack8x16 lane16_dup8x16 lane16_polyVec128 polyVec128_vec128ToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdSub8h simdMul8h simdSqdmulh8h simdSshr8h simdExt16b
  simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s
  simdSmull4s simdSmlal4s
  lane16_simdSub8h lane16_simdMul8h lane16_simdSqdmulh8h lane16_simdSshr8h
  lane16_simdTrn1_8h lane16_simdTrn2_8h
  lane32_simdTrn1_4s lane32_simdTrn2_4s lane32_simdSmull4s lane32_simdSmlal4s
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  zetaTableAt zetaTableAt_eq_zetasTimesMontgomeryR
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  simdMontMul8h lane16_simdMontMul8h
  lane16_simdTrn1_4s lane16_simdTrn2_4s extract16_lane32_lo extract16_lane32_hi lane16_of_lane32
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv
  polyAdd16 neonPolyNttMul16_spec neonVecDotNtt4_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberDecapsNeonAtom zetaAtom
  kyberEncapsNeonAtom_bytes_len kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  simdIns16 simdRev64_4s simdUzp1_4s
  lane16_simdIns16 lane32_simdRev64_4s lane32_simdUzp1_4s
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (
  poly32Bytes poly32Bytes_length poly32Bytes_congr poly32Bytes_zero
  bytesToPoly16_poly32Bytes poly32Bytes_polyVec128_bytesToPoly16
  polyVec128_polyAdd16 polyAdd16_comm polyAdd16_zero_right simdMontMulQinv_eq
)

/-! ## 1. Balanced 16-Vector `zetaTreeBytes` (`256` B) & Sub-Atom Framing Combinators -/

/-- Balanced `++` tree of `zetaAtom.bytes` (`256` bytes) with `64` `leBytes16` leaves in `[128..256)`
    so every `ldurh`/`ldrh` load in `ntt_multiply` hits an exact 2-byte leaf. -/
@[expose] def zetaTreeBytes : List (BitVec 8) :=
  (((leBytes128 0x00ca011f058e05d5fa13fe99fd0afbec#128 ++
     leBytes128 0x05bcfa3efb4e03c200b60629026eff55#128) ++
    (leBytes128 0xff7ef9be05b2fcc3017f0108fad3023d#128 ++
     leBytes128 0xf9ddff33019bf9fa026002dc03f9fd57#128)) ++
   ((leBytes128 0xf9f8fee605d3faf303f7fdd8028c04c7#128 ++
     leBytes128 0x05bd007efb76f9aefd66fec0fff80204#128) ++
    (leBytes128 0xfc49ff09fa73006b033efef1ffa6fcab#128 ++
     leBytes128 0xfb0502a5fbd701c0fd2bfa1c03c1fe72#128))) ++
  ((((((leBytes16 0xfbb1#16 ++ leBytes16 0x01ae#16) ++
       (leBytes16 0x022b#16 ++ leBytes16 0x034b#16)) ++
      ((leBytes16 0xfb1d#16 ++ leBytes16 0x0367#16) ++
       (leBytes16 0x060e#16 ++ leBytes16 0x0069#16))) ++
     (((leBytes16 0x01a6#16 ++ leBytes16 0x024b#16) ++
       (leBytes16 0x00b1#16 ++ leBytes16 0xff15#16)) ++
      ((leBytes16 0xfedd#16 ++ leBytes16 0xfe34#16) ++
       (leBytes16 0x0626#16 ++ leBytes16 0x0675#16)))) ++
    ((((leBytes16 0xff0a#16 ++ leBytes16 0x030a#16) ++
       (leBytes16 0x0487#16 ++ leBytes16 0xff6d#16)) ++
      ((leBytes16 0xfcf7#16 ++ leBytes16 0x05cb#16) ++
       (leBytes16 0xfda6#16 ++ leBytes16 0x045f#16))) ++
     (((leBytes16 0xf9ca#16 ++ leBytes16 0x0284#16) ++
       (leBytes16 0xfc98#16 ++ leBytes16 0x015d#16)) ++
      ((leBytes16 0x01a2#16 ++ leBytes16 0x0149#16) ++
       (leBytes16 0xff64#16 ++ leBytes16 0xffb5#16))))) ++
   (((((leBytes16 0x0331#16 ++ leBytes16 0x0449#16) ++
       (leBytes16 0x025b#16 ++ leBytes16 0x0262#16)) ++
      ((leBytes16 0x052a#16 ++ leBytes16 0xfafb#16) ++
       (leBytes16 0xfa47#16 ++ leBytes16 0x0180#16))) ++
     (((leBytes16 0xfb41#16 ++ leBytes16 0xff78#16) ++
       (leBytes16 0x04c2#16 ++ leBytes16 0xfac9#16)) ++
      ((leBytes16 0xfc96#16 ++ leBytes16 0x00dc#16) ++
       (leBytes16 0xfb5d#16 ++ leBytes16 0xf985#16)))) ++
    ((((leBytes16 0xfb5f#16 ++ leBytes16 0xfa06#16) ++
       (leBytes16 0xfb02#16 ++ leBytes16 0x031a#16)) ++
      ((leBytes16 0xfa1a#16 ++ leBytes16 0xfcaa#16) ++
       (leBytes16 0xfc9a#16 ++ leBytes16 0x01de#16))) ++
     (((leBytes16 0xff94#16 ++ leBytes16 0xfecc#16) ++
       (leBytes16 0x03e4#16 ++ leBytes16 0x03df#16)) ++
      ((leBytes16 0x03be#16 ++ leBytes16 0xfa4c#16) ++
       (leBytes16 0x05f2#16 ++ leBytes16 0x065c#16))))))

/-- Balanced `++` tree of `zetaAtom.bytes` (`256` bytes) with `16` `leBytes32` leaves in `[64..128)`
    and `16` `leBytes64` leaves in `[128..256)` for `ldr s` (`len=4`) and `ldr d` (`len=2`). -/
@[expose] def zetaTreeNttBytes : List (BitVec 8) :=
  (((leBytes128 0x00ca011f058e05d5fa13fe99fd0afbec#128 ++
     leBytes128 0x05bcfa3efb4e03c200b60629026eff55#128) ++
    (leBytes128 0xff7ef9be05b2fcc3017f0108fad3023d#128 ++
     leBytes128 0xf9ddff33019bf9fa026002dc03f9fd57#128)) ++
   ((((leBytes32 0x028c04c7#32 ++ leBytes32 0x03f7fdd8#32) ++
      (leBytes32 0x05d3faf3#32 ++ leBytes32 0xf9f8fee6#32)) ++
     ((leBytes32 0xfff80204#32 ++ leBytes32 0xfd66fec0#32) ++
      (leBytes32 0xfb76f9ae#32 ++ leBytes32 0x05bd007e#32))) ++
    (((leBytes32 0xffa6fcab#32 ++ leBytes32 0x033efef1#32) ++
      (leBytes32 0xfa73006b#32 ++ leBytes32 0xfc49ff09#32)) ++
     ((leBytes32 0x03c1fe72#32 ++ leBytes32 0xfd2bfa1c#32) ++
      (leBytes32 0xfbd701c0#32 ++ leBytes32 0xfb0502a5#32))))) ++
  ((((leBytes64 0x034b022b01aefbb1#64 ++ leBytes64 0x0069060e0367fb1d#64) ++
     (leBytes64 0xff1500b1024b01a6#64 ++ leBytes64 0x06750626fe34fedd#64)) ++
    ((leBytes64 0xff6d0487030aff0a#64 ++ leBytes64 0x045ffda605cbfcf7#64) ++
     (leBytes64 0x015dfc980284f9ca#64 ++ leBytes64 0xffb5ff64014901a2#64))) ++
   (((leBytes64 0x0262025b04490331#64 ++ leBytes64 0x0180fa47fafb052a#64) ++
     (leBytes64 0xfac904c2ff78fb41#64 ++ leBytes64 0xf985fb5d00dcfc96#64)) ++
    ((leBytes64 0x031afb02fa06fb5f#64 ++ leBytes64 0x01defc9afcaafa1a#64) ++
     (leBytes64 0x03df03e4feccff94#64 ++ leBytes64 0x065c05f2fa4c03be#64))))

theorem zetaAtom_bytes_eq_tree : zetaAtom.bytes = zetaTreeBytes := by decide +kernel

theorem zetaAtom_bytes_eq_treeNtt : zetaAtom.bytes = zetaTreeNttBytes := by decide +kernel

theorem roDataAtomLoaded_zetaTree (pl : LinkPlacement) :
    RODataAtomLoaded zetaAtom pl ⊢ ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeBytes := by
  rw [← zetaAtom_bytes_eq_tree]
  exact roDataAtomLoaded_noRelocs (by rfl) (by decide +kernel)

theorem roDataAtomLoaded_zetaTreeNtt (pl : LinkPlacement) :
    RODataAtomLoaded zetaAtom pl ⊢ ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeNttBytes := by
  rw [← zetaAtom_bytes_eq_treeNtt]
  exact roDataAtomLoaded_noRelocs (by rfl) (by decide +kernel)

/-- Enter a relocation-free `subAtom` while duplicating persistent `CodeAtomLoaded` and
    `RODataAtomLoaded zetaAtom pl` into a chosen byte-tree `zt`. -/
theorem reaches_enter_subAtom_zeta_of {onExit : ProcessOutcome → Prop}
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    {idx totalLen start len : Nat} {bs zt : List (BitVec 8)}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (hzeta : RODataAtomLoaded zetaAtom pl ⊢ ptsTo (pl.atomAddr zetaAtom.id) .discarded zt)
    (halen : atom.bytes.length = totalLen)
    (hbs : bs = (atom.bytes.drop start).take len)
    (hlen4 : len % 4 = 0 := by decide)
    (hstart4 : start % 4 = 0 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hbnd : start + len ≤ totalLen := by decide)
    (hrel : atom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true :=
      by decide)
    (hbody : Reaches onExit
      ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id + 0#64)
      (CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗
       regsOwn rb ∗
       ptsTo (pl.atomAddr zetaAtom.id) .discarded zt ∗
       CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P)
      post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ P)
      post := by
  have hpc : pl.atomAddr atom.id + BitVec.ofNat 64 start =
      (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + 0#64 := by
    change pl.atomAddr atom.id + BitVec.ofNat 64 start =
      (pl.atomAddr atom.id + BitVec.ofNat 64 start) + 0#64
    simp
  rw [hpc]
  refine Reaches.dupl_pers ?_
  rw [show (CodeAtomLoaded atom pl ∗ CodeAtomLoaded atom pl ∗
      RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ P) =
      (RODataAtomLoaded zetaAtom pl ∗ CodeAtomLoaded atom pl ∗
      CodeAtomLoaded atom pl ∗ regsOwn rb ∗ P) by sep_perm]
  refine Reaches.dupl_pers ?_
  have hsub := codeAtomLoaded_subslice_noRelocs (pl := pl) (idx := idx)
    halen hbs hlen4 hstart4 halign hbnd hrel
  refine Reaches.mono_pre ?_ hbody
  rw [show (RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
      CodeAtomLoaded atom pl ∗ CodeAtomLoaded atom pl ∗ regsOwn rb ∗ P) =
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
      CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P) by sep_perm]
  exact sepConj_mono hsub (sepConj_mono_right _ (sepConj_mono_left _ hzeta))

theorem reaches_enter_subAtom_zeta {onExit : ProcessOutcome → Prop}
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    {idx totalLen start len : Nat} {bs : List (BitVec 8)}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (halen : atom.bytes.length = totalLen)
    (hbs : bs = (atom.bytes.drop start).take len)
    (hlen4 : len % 4 = 0 := by decide)
    (hstart4 : start % 4 = 0 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hbnd : start + len ≤ totalLen := by decide)
    (hrel : atom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true :=
      by decide)
    (hbody : Reaches onExit
      ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id + 0#64)
      (CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗
       regsOwn rb ∗
       ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeBytes ∗
       CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P)
      post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ P)
      post :=
  reaches_enter_subAtom_zeta_of (roDataAtomLoaded_zetaTree pl)
    halen hbs hlen4 hstart4 halign hbnd hrel hbody

theorem reaches_enter_subAtom_zetaNtt {onExit : ProcessOutcome → Prop}
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    {idx totalLen start len : Nat} {bs : List (BitVec 8)}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (halen : atom.bytes.length = totalLen)
    (hbs : bs = (atom.bytes.drop start).take len)
    (hlen4 : len % 4 = 0 := by decide)
    (hstart4 : start % 4 = 0 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hbnd : start + len ≤ totalLen := by decide)
    (hrel : atom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true :=
      by decide)
    (hbody : Reaches onExit
      ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id + 0#64)
      (CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗
       regsOwn rb ∗
       ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
       CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P)
      post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ P)
      post :=
  reaches_enter_subAtom_zeta_of (roDataAtomLoaded_zetaTreeNtt pl)
    halen hbs hlen4 hstart4 halign hbnd hrel hbody

/-- Drop temporary `subAtom` and `zetaAtom` byte-tree persistent facts at `stopOff`. -/
theorem reaches_exit_subAtom_zeta {onExit : ProcessOutcome → Prop}
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    {idx start stopOff endOff : Nat} {bs zt : List (BitVec 8)}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (hend : start + stopOff = endOff)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 endOff)
      (CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ P) post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + BitVec.ofNat 64 stopOff)
      (CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗
       regsOwn rb ∗
       ptsTo (pl.atomAddr zetaAtom.id) .discarded zt ∗
       CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P)
      post := by
  have hpc : (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr
      (subAtom idx bs).id + BitVec.ofNat 64 stopOff =
      pl.atomAddr atom.id + BitVec.ofNat 64 endOff := by
    change (pl.atomAddr atom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 stopOff = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc]
  refine Reaches.mono_pre ?_ hcont
  rw [show (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗
       regsOwn rb ∗
       ptsTo (pl.atomAddr zetaAtom.id) .discarded zt ∗
       CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ P) =
      ((CodeAtomLoaded (subAtom idx bs)
          (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗
        ptsTo (pl.atomAddr zetaAtom.id) .discarded zt) ∗
       (CodeAtomLoaded atom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ P)) by sep_perm]
  exact sepConj_elim_right _ _

/-- Wrap an uninitialized 512-byte scratch buffer around a `poly32Bytes` `Reaches` computation. -/
theorem reaches_with_scratch512 {onExit : ProcessOutcome → Prop} {pc scratchPtr : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ sInit : Fin 32 → BitVec 128,
      Reaches onExit pc (ptsTo scratchPtr .full (poly32Bytes sInit) ∗ P) post) :
    Reaches onExit pc (ptsToUninit scratchPtr 512 ∗ P) post := by
  refine Reaches.materialize_uninit scratchPtr 512 fun bs hbs => ?_
  rw [← poly32Bytes_polyVec128_bytesToPoly16 hbs]
  exact h (PolyVec128 (bytesToPoly16 bs))

/-- Convert `ptsTo scratchPtr .full (poly32Bytes f)` back to `ptsToUninit scratchPtr 512`. -/
theorem reaches_restore_scratch512 {onExit : ProcessOutcome → Prop} {pc scratchPtr : BitVec 64}
    {f : Fin 32 → BitVec 128} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ptsToUninit scratchPtr 512 ∗ P) post) :
    Reaches onExit pc (ptsTo scratchPtr .full (poly32Bytes f) ∗ P) post := by
  refine Reaches.bupd_left ?_ h
  have hu := ptsTo_uninit_of_full scratchPtr (poly32Bytes f)
  rw [poly32Bytes_length] at hu
  exact Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _)

/-! ## 2. `neonPolyNttMul16` Symmetry & 2-Vector NEON `ntt_multiply` Equivalence -/

@[simp] theorem neonPolyNttMul16_size (lhs rhs : Poly16) :
    (neonPolyNttMul16 lhs rhs).size = 256 := by simp [neonPolyNttMul16]

private theorem sqdmulh16_comm (a b : BitVec 16) : sqdmulh16 a b = sqdmulh16 b a := by
  unfold sqdmulh16
  rw [Bool.and_comm, BitVec.mul_comm]

theorem neonMontgomeryMul16_comm (a b : BitVec 16) :
    neonMontgomeryMul16 a b = neonMontgomeryMul16 b a := by
  unfold neonMontgomeryMul16
  rw [BitVec.mul_comm, sqdmulh16_comm]

theorem neonPolyNttMul16_comm (lhs rhs : Poly16) :
    neonPolyNttMul16 lhs rhs = neonPolyNttMul16 rhs lhs := by
  unfold neonPolyNttMul16
  apply Array.ext (by simp)
  intro idx _ _
  simp only [Array.getElem_ofFn]
  by_cases he : idx % 2 == 0
  · simp only [he, ↓reduceIte, neonMontgomeryMul16_comm (lhs.getD _ _) (rhs.getD _ _),
      BitVec.mul_comm ((lhs.getD (2 * (idx / 2)) 0#16).signExtend 32)]
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    have hadd :
        (lhs.getD (2 * (idx / 2)) 0#16).signExtend 32 *
            (rhs.getD (2 * (idx / 2) + 1) 0#16).signExtend 32 +
          (lhs.getD (2 * (idx / 2) + 1) 0#16).signExtend 32 *
            (rhs.getD (2 * (idx / 2)) 0#16).signExtend 32 =
        (rhs.getD (2 * (idx / 2)) 0#16).signExtend 32 *
            (lhs.getD (2 * (idx / 2) + 1) 0#16).signExtend 32 +
          (rhs.getD (2 * (idx / 2) + 1) 0#16).signExtend 32 *
            (lhs.getD (2 * (idx / 2)) 0#16).signExtend 32 := by
      rw [BitVec.mul_comm ((lhs.getD (2 * (idx / 2)) 0#16).signExtend 32),
          BitVec.mul_comm ((lhs.getD (2 * (idx / 2) + 1) 0#16).signExtend 32),
          BitVec.add_comm]
    rw [hadd]

/-- Exact AdvSIMD 2-vector `ntt_multiply` body produced by `sym_kyber_seg`. -/
@[expose] def nttMulNeonPairWithZ (zLo zHi vA0 vA1 vB0 vB1 : BitVec 128) :
    BitVec 128 × BitVec 128 :=
  let aOdd := simdTrn2_8h vA0 vA1
  let bOdd := simdTrn2_8h vB0 vB1
  let aEven := simdTrn1_8h vA0 vA1
  let bEven := simdTrn1_8h vB0 vB1
  let tOdd := simdSub8h (simdSshr8h (simdSqdmulh8h bOdd aOdd) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bOdd aOdd) (dup8x16 0xf301#16))
      (dup8x16 0x0d01#16)) 1)
  let c1Lo := simdSmlal4s false (simdSmull4s false aEven bOdd) aOdd bEven
  let c1Hi := simdSmlal4s true (simdSmull4s true aEven bOdd) aOdd bEven
  let tOddHi := simdExt16b tOdd tOdd 8
  let c0Lo := simdSmlal4s false (simdSmull4s false tOdd zLo) aEven bEven
  let c0Hi := simdSmlal4s true (simdSmull4s false tOddHi zHi) aEven bEven
  let c1Low16 := simdTrn1_8h c1Lo c1Hi
  let c1High16 := simdTrn2_8h c1Lo c1Hi
  let c0Low16 := simdTrn1_8h c0Lo c0Hi
  let c0High16 := simdTrn2_8h c0Lo c0Hi
  let r1 := simdSub8h c1High16
    (simdSshr8h (simdSqdmulh8h (simdMul8h c1Low16 (dup8x16 0xf301#16)) (dup8x16 0x0d01#16)) 1)
  let r0 := simdSub8h c0High16
    (simdSshr8h (simdSqdmulh8h (simdMul8h c0Low16 (dup8x16 0xf301#16)) (dup8x16 0x0d01#16)) 1)
  let u0 := simdTrn1_8h r0 r1
  let u1 := simdTrn2_8h r0 r1
  let s0 := simdTrn1_4s u0 u1
  let s1 := simdTrn2_4s u0 u1
  (simdUzp1_4s s0 (simdRev64_4s s0), simdUzp1_4s s1 (simdRev64_4s s1))

@[expose] def nttMulScalarLane (zA zB : BitVec 16) (vA vB : BitVec 128) (i : Fin 8) : BitVec 16 :=
  let m := i.val / 2
  let a0 := lane16 vA ⟨2 * m, by omega⟩
  let a1 := lane16 vA ⟨2 * m + 1, by omega⟩
  let b0 := lane16 vB ⟨2 * m, by omega⟩
  let b1 := lane16 vB ⟨2 * m + 1, by omega⟩
  let baseZ := if m < 2 then zA else zB
  let z := if m % 2 = 0 then baseZ else -baseZ
  if i.val % 2 = 0 then
    let a1b1 := neonMontgomeryMul16 a1 b1
    let prod32 : BitVec 32 :=
      a1b1.signExtend 32 * z.signExtend 32 + a0.signExtend 32 * b0.signExtend 32
    neonMontgomeryReduce16 (prod32.truncate 16) ((prod32 >>> 16).truncate 16)
  else
    let prod32 : BitVec 32 :=
      a0.signExtend 32 * b1.signExtend 32 + a1.signExtend 32 * b0.signExtend 32
    neonMontgomeryReduce16 (prod32.truncate 16) ((prod32 >>> 16).truncate 16)

private theorem simdMontMulQinv_pair_eq (u w : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h u w) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h u w) (dup8x16 0xf301#16))
        (dup8x16 0x0d01#16)) 1) =
    simdMontMul8h u w := by
  apply ext_lane16; intro i
  simp [neonMontgomeryMul16, neonMontgomeryReduce16]

private theorem lane16_montReduce8h (loV hiV : BitVec 128) (i : Fin 8) :
    lane16 (simdSub8h hiV
      (simdSshr8h (simdSqdmulh8h (simdMul8h loV (dup8x16 0xf301#16)) (dup8x16 0x0d01#16)) 1)) i =
    neonMontgomeryReduce16 (lane16 loV i) (lane16 hiV i) := by
  simp [neonMontgomeryReduce16]

private theorem extract16_0_eq_truncate (x : BitVec 32) :
    x.extractLsb' 0 16 = x.truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]

private theorem extract16_16_eq_shr_truncate (x : BitVec 32) :
    x.extractLsb' 16 16 = (x >>> 16).truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]

private theorem getLsbD_append8_succ {m : Nat} (x : BitVec m) (a : BitVec 8) (n k : Nat) :
    (x ++ a).getLsbD (8 * (n + 1) + k) = x.getLsbD (8 * n + k) := by
  simp [BitVec.getLsbD_append, show ¬ (8 * (n + 1) + k < 8) by omega,
    show 8 * (n + 1) + k - 8 = 8 * n + k by omega]

private theorem getLsbD_append8_zero {m : Nat} (x : BitVec m) (a : BitVec 8) {k : Nat} (hk : k < 8) :
    (x ++ a).getLsbD k = a.getLsbD k := by
  simp [BitVec.getLsbD_append, hk]

set_option linter.unusedSimpArgs false in
private theorem lane8_pack16x8 (f : Fin 16 → BitVec 8) (j : Fin 16) :
    lane8 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack16x8 f) j = f j := by
  rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hj⟩ <;> try omega
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    unfold LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack16x8 lane8
    rw [BitVec.getLsbD_extractLsb']
    simp only [hk, decide_true, Bool.true_and, getLsbD_append8_succ, Nat.mul_zero, Nat.zero_add]
    try rw [getLsbD_append8_zero _ _ hk]
    exact congrArg (fun v => v.getLsbD k) (congrArg f (Fin.ext rfl))

private theorem lane8_simdExt16b_8_lt8 (v : BitVec 128) {j : Nat} (hj : j < 8) :
    lane8 (simdExt16b v v 8) ⟨j, by omega⟩ = lane8 v ⟨j + 8, by omega⟩ := by
  simp only [simdExt16b, lane8_pack16x8, show j + 8 < 16 by omega, ↓reduceDIte]

private theorem lane16_simdExt16b_self_8 (v : BitVec 128) {m : Nat} (hm : m < 4) :
    lane16 (simdExt16b v v 8) ⟨m, by omega⟩ = lane16 v ⟨m + 4, by omega⟩ := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk8 : k < 8
  · have hl := congrArg (fun x => x.getLsbD k)
      (lane8_simdExt16b_8_lt8 v (j := 2 * m) (by omega))
    simp only [lane8, lane16, BitVec.getLsbD_extractLsb', hk, hk8, decide_true, Bool.true_and] at hl ⊢
    exact (congrArg (BitVec.getLsbD _) (by omega)).trans
      (hl.trans (congrArg v.getLsbD (by omega)))
  · have hsub : k - 8 < 8 := by omega
    have hl := congrArg (fun x => x.getLsbD (k - 8))
      (lane8_simdExt16b_8_lt8 v (j := 2 * m + 1) (by omega))
    simp only [lane8, lane16, BitVec.getLsbD_extractLsb', hk, hsub, decide_true, Bool.true_and] at hl ⊢
    exact (congrArg (BitVec.getLsbD _) (by omega)).trans
      (hl.trans (congrArg v.getLsbD (by omega)))

private theorem lane16_uzp1_rev64_4s (s : BitVec 128) {k : Nat} (hk : k < 8) :
    lane16 (simdUzp1_4s s (simdRev64_4s s)) ⟨k, hk⟩ =
      lane16 s ⟨4 * ((k / 2) % 2) + 2 * (k / 4) + k % 2, by omega⟩ := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | n <;> try omega
  all_goals
    rw [lane16_of_lane32]
    dsimp only
    simp [lane32_simdUzp1_4s, lane32_simdRev64_4s, extract16_lane32_lo, extract16_lane32_hi]

private theorem lane16_trn1_8h_32 (u w : BitVec 128) (i : Fin 8) :
    lane16 (simdTrn1_8h u w) i =
      if i.val % 2 = 0 then (lane32 u ⟨i.val / 2, by omega⟩).truncate 16
      else (lane32 w ⟨i.val / 2, by omega⟩).truncate 16 := by
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hi⟩ <;> try omega
  all_goals simp [lane16_simdTrn1_8h, ← extract16_0_eq_truncate, extract16_lane32_lo]

private theorem lane16_trn2_8h_32 (u w : BitVec 128) (i : Fin 8) :
    lane16 (simdTrn2_8h u w) i =
      if i.val % 2 = 0 then (lane32 u ⟨i.val / 2, by omega⟩ >>> 16).truncate 16
      else (lane32 w ⟨i.val / 2, by omega⟩ >>> 16).truncate 16 := by
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hi⟩ <;> try omega
  all_goals simp [lane16_simdTrn2_8h, ← extract16_16_eq_shr_truncate, extract16_lane32_hi]

private def f8 (n : Nat) : Fin 8 := ⟨n % 8, Nat.mod_lt n (by decide)⟩
private def f4 (n : Nat) : Fin 4 := ⟨n % 4, Nat.mod_lt n (by decide)⟩
private theorem mk8_eq_f8 (n : Nat) (h : n < 8) : (⟨n, h⟩ : Fin 8) = f8 n :=
  Fin.ext (Nat.mod_eq_of_lt h).symm
private theorem mk4_eq_f4 (n : Nat) (h : n < 4) : (⟨n, h⟩ : Fin 4) = f4 n :=
  Fin.ext (Nat.mod_eq_of_lt h).symm
private theorem f8_val (n : Nat) : (f8 n).val = n % 8 := rfl
private theorem f4_val (n : Nat) : (f4 n).val = n % 4 := rfl
private theorem f8_0 : f8 0 = 0 := rfl
private theorem f8_1 : f8 1 = 1 := rfl
private theorem f8_2 : f8 2 = 2 := rfl
private theorem f8_3 : f8 3 = 3 := rfl
private theorem f8_4 : f8 4 = 4 := rfl
private theorem f8_5 : f8 5 = 5 := rfl
private theorem f8_6 : f8 6 = 6 := rfl
private theorem f8_7 : f8 7 = 7 := rfl
private theorem val8_2 : (2 : Fin 8).val = 2 := rfl
private theorem val8_3 : (3 : Fin 8).val = 3 := rfl
private theorem val8_4 : (4 : Fin 8).val = 4 := rfl
private theorem val8_5 : (5 : Fin 8).val = 5 := rfl
private theorem val8_6 : (6 : Fin 8).val = 6 := rfl
private theorem val8_7 : (7 : Fin 8).val = 7 := rfl

set_option linter.unusedSimpArgs false in
private theorem nttMulNeonPairWithZ_eq {zLo zHi : BitVec 128}
    {z0 z1 z2 z3 : BitVec 16}
    (hzLo : lane16 zLo 0 = z0 ∧ lane16 zLo 1 = z2 ∧ lane16 zLo 2 = -z0 ∧ lane16 zLo 3 = -z2)
    (hzHi : lane16 zHi 0 = z1 ∧ lane16 zHi 1 = z3 ∧ lane16 zHi 2 = -z1 ∧ lane16 zHi 3 = -z3)
    (vA0 vA1 vB0 vB1 : BitVec 128) :
    nttMulNeonPairWithZ zLo zHi vA0 vA1 vB0 vB1 =
      (pack8x16 (nttMulScalarLane z0 z1 vA0 vB0),
       pack8x16 (nttMulScalarLane z2 z3 vA1 vB1)) := by
  rcases hzLo with ⟨hzLo0, hzLo1, hzLo2, hzLo3⟩
  rcases hzHi with ⟨hzHi0, hzHi1, hzHi2, hzHi3⟩
  unfold nttMulNeonPairWithZ
  dsimp only
  rw [simdMontMulQinv_pair_eq]
  generalize haOdd : simdTrn2_8h vA0 vA1 = aOdd
  generalize hbOdd : simdTrn2_8h vB0 vB1 = bOdd
  generalize haEven : simdTrn1_8h vA0 vA1 = aEven
  generalize hbEven : simdTrn1_8h vB0 vB1 = bEven
  generalize htOdd : simdMontMul8h bOdd aOdd = tOdd
  generalize hc1Lo : simdSmlal4s false (simdSmull4s false aEven bOdd) aOdd bEven = c1Lo
  generalize hc1Hi : simdSmlal4s true (simdSmull4s true aEven bOdd) aOdd bEven = c1Hi
  generalize hc0Lo : simdSmlal4s false (simdSmull4s false tOdd zLo) aEven bEven = c0Lo
  generalize hc0Hi :
    simdSmlal4s true (simdSmull4s false (simdExt16b tOdd tOdd 8) zHi) aEven bEven = c0Hi
  generalize hr1_def : simdSub8h (simdTrn2_8h c1Lo c1Hi)
    (simdSshr8h (simdSqdmulh8h (simdMul8h (simdTrn1_8h c1Lo c1Hi) (dup8x16 0xf301#16))
      (dup8x16 0x0d01#16)) 1) = r1
  generalize hr0_def : simdSub8h (simdTrn2_8h c0Lo c0Hi)
    (simdSshr8h (simdSqdmulh8h (simdMul8h (simdTrn1_8h c0Lo c0Hi) (dup8x16 0xf301#16))
      (dup8x16 0x0d01#16)) 1) = r0
  have hr1 : ∀ j : Fin 8,
      lane16 r1 j =
        if j.val % 2 = 0 then
          neonMontgomeryReduce16 ((lane32 c1Lo ⟨j.val / 2, by omega⟩).truncate 16)
            ((lane32 c1Lo ⟨j.val / 2, by omega⟩ >>> 16).truncate 16)
        else
          neonMontgomeryReduce16 ((lane32 c1Hi ⟨j.val / 2, by omega⟩).truncate 16)
            ((lane32 c1Hi ⟨j.val / 2, by omega⟩ >>> 16).truncate 16) := by
    subst hr1_def; intro j
    rw [lane16_montReduce8h, lane16_trn1_8h_32, lane16_trn2_8h_32]
    by_cases hjm : j.val % 2 = 0 <;> simp [hjm]
  have hr0 : ∀ j : Fin 8,
      lane16 r0 j =
        if j.val % 2 = 0 then
          neonMontgomeryReduce16 ((lane32 c0Lo ⟨j.val / 2, by omega⟩).truncate 16)
            ((lane32 c0Lo ⟨j.val / 2, by omega⟩ >>> 16).truncate 16)
        else
          neonMontgomeryReduce16 ((lane32 c0Hi ⟨j.val / 2, by omega⟩).truncate 16)
            ((lane32 c0Hi ⟨j.val / 2, by omega⟩ >>> 16).truncate 16) := by
    subst hr0_def; intro j
    rw [lane16_montReduce8h, lane16_trn1_8h_32, lane16_trn2_8h_32]
    by_cases hjm : j.val % 2 = 0 <;> simp [hjm]
  have hext0 : ∀ v, lane16 (simdExt16b v v 8) 0 = lane16 v 4 :=
    fun v => lane16_simdExt16b_self_8 v (m := 0) (by decide)
  have hext1 : ∀ v, lane16 (simdExt16b v v 8) 1 = lane16 v 5 :=
    fun v => lane16_simdExt16b_self_8 v (m := 1) (by decide)
  have hext2 : ∀ v, lane16 (simdExt16b v v 8) 2 = lane16 v 6 :=
    fun v => lane16_simdExt16b_self_8 v (m := 2) (by decide)
  have hext3 : ∀ v, lane16 (simdExt16b v v 8) 3 = lane16 v 7 :=
    fun v => lane16_simdExt16b_self_8 v (m := 3) (by decide)
  refine Prod.ext ?_ ?_ <;> (
    apply ext_lane16; intro i
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hi⟩ <;> try omega
    all_goals
      rw [lane16_uzp1_rev64_4s, lane16_pack8x16]
      dsimp only [nttMulScalarLane]
      simp (config := { decide := true }) only [
        lane16_simdTrn1_4s, lane16_simdTrn2_4s, lane16_simdTrn1_8h, lane16_simdTrn2_8h,
        mk8_eq_f8, mk4_eq_f4, f8_val, f4_val,
        Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd,
        ↓reduceDIte, ↓reduceIte, hr0, hr1]
      simp (config := { decide := true }) only [
        ← hc0Lo, ← hc0Hi, ← hc1Lo, ← hc1Hi, lane32_simdSmlal4s, lane32_simdSmull4s,
        mk8_eq_f8, mk4_eq_f4, f8_val, f4_val,
        f8_0, f8_1, f8_2, f8_3, f8_4, f8_5, f8_6, f8_7,
        ↓reduceIte, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd,
        hext0, hext1, hext2, hext3, ← htOdd, lane16_simdMontMul8h,
        hzLo0, hzLo1, hzLo2, hzLo3, hzHi0, hzHi1, hzHi2, hzHi3]
      simp (config := { decide := true }) only [
        ← haOdd, ← hbOdd, ← haEven, ← hbEven, lane16_simdTrn1_8h, lane16_simdTrn2_8h,
        mk8_eq_f8, f8_val, f8_0, f8_1, f8_2, f8_3, f8_4, f8_5, f8_6, f8_7,
        Fin.val_zero, Fin.val_one, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7,
        Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd,
        ↓reduceIte, neonMontgomeryMul16_comm]
      rfl
  )

@[expose] def nttMulZLo (c : Nat) : BitVec 128 :=
  let z0 := zetaTableAt (64 + 4 * c)
  let z2 := zetaTableAt (64 + 4 * c + 2)
  simdIns16 (simdIns16 (simdIns16 ((z0.zeroExtend 32).zeroExtend 128) 1 z2) 2 (-z0)) 3 (-z2)

@[expose] def nttMulZHi (c : Nat) : BitVec 128 :=
  let z1 := zetaTableAt (64 + 4 * c + 1)
  let z3 := zetaTableAt (64 + 4 * c + 3)
  simdIns16 (simdIns16 (simdIns16 ((z1.zeroExtend 32).zeroExtend 128) 1 z3) 2 (-z1)) 3 (-z3)

private theorem lane16_setWidth128_zero (x : BitVec 16) :
    lane16 (x.setWidth 128) 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [lane16, hk, show k < 128 by omega]

theorem nttMulNeonPair_eq {c : Nat} (hc : c < 16) {zLo zHi : BitVec 128}
    (hzLo : zLo = nttMulZLo c) (hzHi : zHi = nttMulZHi c)
    (lhs rhs : Poly16) :
    nttMulNeonPairWithZ zLo zHi
      (PolyVec128 lhs ⟨2 * c, by omega⟩) (PolyVec128 lhs ⟨2 * c + 1, by omega⟩)
      (PolyVec128 rhs ⟨2 * c, by omega⟩) (PolyVec128 rhs ⟨2 * c + 1, by omega⟩) =
    (PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * c, by omega⟩,
     PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * c + 1, by omega⟩) := by
  subst hzLo; subst hzHi
  rw [nttMulNeonPairWithZ_eq
    (z0 := zetaTableAt (64 + 4 * c)) (z1 := zetaTableAt (64 + 4 * c + 1))
    (z2 := zetaTableAt (64 + 4 * c + 2)) (z3 := zetaTableAt (64 + 4 * c + 3))
    (by simp [nttMulZLo, lane16_setWidth128_zero])
    (by simp [nttMulZHi, lane16_setWidth128_zero])]
  have hz0 := zetaTableAt_eq_zetasTimesMontgomeryR (by omega : 64 + 4 * c < 128)
  have hz1 := zetaTableAt_eq_zetasTimesMontgomeryR (by omega : 64 + 4 * c + 1 < 128)
  have hz2 := zetaTableAt_eq_zetasTimesMontgomeryR (by omega : 64 + 4 * c + 2 < 128)
  have hz3 := zetaTableAt_eq_zetasTimesMontgomeryR (by omega : 64 + 4 * c + 3 < 128)
  have hget : ∀ idx (h : idx < 256),
      (neonPolyNttMul16 lhs rhs).getD idx 0#16 =
        (let p := idx / 2
         let a0 := lhs.getD (2 * p) 0#16
         let a1 := lhs.getD (2 * p + 1) 0#16
         let b0 := rhs.getD (2 * p) 0#16
         let b1 := rhs.getD (2 * p + 1) 0#16
         let baseZ := zetasTimesMontgomeryR.getD (64 + p / 2) 0#16
         let z := if p % 2 == 0 then baseZ else -baseZ
         if idx % 2 == 0 then
           let a1b1 := neonMontgomeryMul16 a1 b1
           let prod32 : BitVec 32 :=
             a1b1.signExtend 32 * z.signExtend 32 + a0.signExtend 32 * b0.signExtend 32
           neonMontgomeryReduce16 (prod32.truncate 16) ((prod32 >>> 16).truncate 16)
         else
           let prod32 : BitVec 32 :=
             a0.signExtend 32 * b1.signExtend 32 + a1.signExtend 32 * b0.signExtend 32
           neonMontgomeryReduce16 (prod32.truncate 16) ((prod32 >>> 16).truncate 16)) := by
    intro idx h; unfold neonPolyNttMul16; simp [Array.getD, h]
  refine Prod.ext ?_ ?_ <;> (
    apply ext_lane16; intro i
    rw [lane16_pack8x16, lane16_polyVec128, hget _ (by omega)]
    rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c' <;> try omega
    all_goals
      rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hi⟩ <;> try omega
      all_goals simp [nttMulScalarLane, hz0, hz1, hz2, hz3]
  )

/-- Swapped-operand `nttMulNeonPairWithZ` (used in `enc_v`, `dec_stu`, `dec_v`). -/
theorem nttMulNeonPair_swap_eq {c : Nat} (hc : c < 16) {zLo zHi : BitVec 128}
    (hzLo : zLo = nttMulZLo c) (hzHi : zHi = nttMulZHi c)
    (lhs rhs : Poly16) :
    nttMulNeonPairWithZ zLo zHi
      (PolyVec128 rhs ⟨2 * c, by omega⟩) (PolyVec128 rhs ⟨2 * c + 1, by omega⟩)
      (PolyVec128 lhs ⟨2 * c, by omega⟩) (PolyVec128 lhs ⟨2 * c + 1, by omega⟩) =
    (PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * c, by omega⟩,
     PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * c + 1, by omega⟩) := by
  rw [nttMulNeonPair_eq hc hzLo hzHi rhs lhs, neonPolyNttMul16_comm rhs lhs]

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

/-- Enter a relocation-free `subAtom` without `zetaAtom` duplication. -/
theorem reaches_enter_subAtom {onExit : ProcessOutcome → Prop}
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    {idx totalLen start len : Nat} {bs : List (BitVec 8)}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (halen : atom.bytes.length = totalLen)
    (hbs : bs = (atom.bytes.drop start).take len)
    (hlen4 : len % 4 = 0 := by decide)
    (hstart4 : start % 4 = 0 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hbnd : start + len ≤ totalLen := by decide)
    (hrel : atom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true :=
      by decide)
    (hbody : Reaches onExit
      ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id + 0#64)
      (CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗
       regsOwn rb ∗
       CodeAtomLoaded atom pl ∗ P)
      post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ P)
      post := by
  have hpc : pl.atomAddr atom.id + BitVec.ofNat 64 start =
      (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + 0#64 := by
    change pl.atomAddr atom.id + BitVec.ofNat 64 start =
      (pl.atomAddr atom.id + BitVec.ofNat 64 start) + 0#64
    simp
  rw [hpc]
  refine Reaches.dupl_pers ?_
  have hsub := codeAtomLoaded_subslice_noRelocs (pl := pl) (idx := idx)
    halen hbs hlen4 hstart4 halign hbnd hrel
  refine Reaches.mono_pre ?_ hbody
  rw [show (CodeAtomLoaded atom pl ∗ CodeAtomLoaded atom pl ∗ regsOwn rb ∗ P) =
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ CodeAtomLoaded atom pl ∗ P) by sep_perm]
  exact sepConj_mono_left _ hsub

/-- Drop temporary `subAtom` persistent fact at `stopOff`. -/
theorem reaches_exit_subAtom {onExit : ProcessOutcome → Prop}
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    {idx start stopOff endOff : Nat} {bs : List (BitVec 8)}
    {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (hend : start + stopOff = endOff)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 endOff)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ P) post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + BitVec.ofNat 64 stopOff)
      (CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗
       regsOwn rb ∗
       CodeAtomLoaded atom pl ∗ P)
      post := by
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

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0
