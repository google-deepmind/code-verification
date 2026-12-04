/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DotBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Enc
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base

/-!
# ML-KEM-768 `decapsulate_compressed_key` CPA-Dec Part A (`Decaps768CpaDecA`)

Proves shared chunk/zero-slot/16-iteration helpers, `indCpaDecrypt_3_10_4_eq`, `step_cpaSub`
(`+0x37e4 -> +0x388c`: `v - w` subtraction and Barrett reduction), and the three 16-iteration
`t_hat[0..2]` mod-`3329` `deserialize_12` loops (`+0x3d14..+0x3d74`, `+0x3e30..+0x3e90`,
`+0x3f4c..+0x3fac`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecA

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac SepProp Entails MachineRegs Reaches StackBelow emp regsOwn ptsTo ptsToUninit)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 polyNtt polyInvNtt polySub vecDotNtt
  byteDecodeMod bytesToPoly16 decodeAndDecompress compressAndEncode indCpaDecrypt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdAdd8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (compressAndEncode_length)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom decapsulateNeonAtom_len Decaps768Placement Decaps768LoadedCtx
  reaches_with_subCtx reaches_forget_ptsTo poly16ToBytes poly16ToBytes_length
  poly16ToBytes_bytesToPoly16 vec16PairsFrom ptsTo_vec32ToBytes_eq_pairs32
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure (decapsCtx_neonCode)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (decapsNeon_len with_decaps_subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DotBase (
  bind_regs_after_ctx vec16PairsFrom_zero vec16PairsFrom_succ vec16PairsFrom_append1
  vec16PairsFrom_split_at bv64_32_mul_succ bne_0x200_true_of_lt
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure (
  hwBarrettMla8h hwNegMont1441_8h cpaDecDiff16 hwCpaSubVecL_eq hwCpaSubVecR_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (step_decaps_memcpy_uninit)

/-! ## 1. Pure `indCpaDecrypt 3 10 4` Bridge & Shared Combinators -/

@[expose] def chunkPrefixBytes (chunks : Nat → List (BitVec 8)) : Nat → List (BitVec 8)
  | 0 => []
  | c + 1 => chunkPrefixBytes chunks c ++ chunks c

theorem chunkPrefixBytes_zero (chunks : Nat → List (BitVec 8)) :
    chunkPrefixBytes chunks 0 = [] := rfl

theorem chunkPrefixBytes_length {stride : Nat} (chunks : Nat → List (BitVec 8))
    (hstride : ∀ j, (chunks j).length = stride) (c : Nat) :
    (chunkPrefixBytes chunks c).length = stride * c := by
  induction c with
  | zero => simp [chunkPrefixBytes]
  | succ k ih => simp [chunkPrefixBytes, ih, hstride k, Nat.mul_succ]

theorem chunkPrefixBytes_eq_flatten_range (chunks : Nat → List (BitVec 8)) (n : Nat) :
    chunkPrefixBytes chunks n = ((List.range n).map chunks).flatten := by
  induction n with
  | zero => rfl
  | succ k ih => simp [chunkPrefixBytes, ih, List.range_succ]

theorem ptsTo_chunkPrefixBytes_snoc {stride : Nat} (base : BitVec 64)
    (chunks : Nat → List (BitVec 8)) (hstride : ∀ j, (chunks j).length = stride)
    (c : Nat) (hc : stride * (c + 1) ≤ 2 ^ 64) :
    (ptsTo base .full (chunkPrefixBytes chunks c) ∗
      ptsTo (base + BitVec.ofNat 64 (stride * c)) .full (chunks c)) =
    ptsTo base .full (chunkPrefixBytes chunks (c + 1)) := by
  dsimp only [chunkPrefixBytes]
  have hl1 := chunkPrefixBytes_length chunks hstride c
  have hl2 := hstride c
  rw [Carbon.ptsTo_append (by rw [hl1, hl2, ← Nat.mul_succ]; exact hc), hl1]

theorem iter16_down {P : Nat → Prop}
    (hStep : ∀ c < 16, (c < 15 → P (c + 1)) → (c = 15 → P 16) → P c)
    (hDone : P 16) : P 0 := by
  suffices h : ∀ m < 16, P (15 - m) from h 15 (by decide)
  intro m hm; induction m with
  | zero => exact hStep 15 (by decide) (by omega) (fun _ => hDone)
  | succ k ih =>
    exact hStep (15 - (k + 1)) (by omega)
      (fun _ => by rw [show 15 - (k + 1) + 1 = 15 - k by omega]; exact ih (by omega)) (by omega)

theorem indCpaDecrypt_3_10_4_eq {dkBs ct1Bs ct2Bs : List (BitVec 8)}
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128) :
    let sHat : Array Poly :=
      #[byteDecodeMod 12 ((dkBs.drop (384 * 0)).take 384),
        byteDecodeMod 12 ((dkBs.drop (384 * 1)).take 384),
        byteDecodeMod 12 ((dkBs.drop (384 * 2)).take 384)]
    let uHat : Array Poly :=
      #[polyNtt (decodeAndDecompress 10 ((ct1Bs.drop (320 * 0)).take 320)),
        polyNtt (decodeAndDecompress 10 ((ct1Bs.drop (320 * 1)).take 320)),
        polyNtt (decodeAndDecompress 10 ((ct1Bs.drop (320 * 2)).take 320))]
    compressAndEncode 1 (polySub (decodeAndDecompress 4 ct2Bs) (polyInvNtt (vecDotNtt 3 sHat uHat))) =
      indCpaDecrypt 3 10 4 (dkBs.take 1152) (ct1Bs ++ ct2Bs) := by
  dsimp only; unfold indCpaDecrypt; dsimp only
  have hofFn3 : ∀ (α : Type) (f : Fin 3 → α),
      Array.ofFn f = #[f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩] := fun _ _ => rfl
  have hsk : ∀ i < 3, (((dkBs.take 1152).drop (384 * i)).take 384) =
      (dkBs.drop (384 * i)).take 384 := fun _ _ => by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hct_u : ∀ i < 3, (((ct1Bs ++ ct2Bs).drop (i * 320)).take 320) =
      (ct1Bs.drop (320 * i)).take 320 := fun i _ => by
    rw [Nat.mul_comm i 320, List.drop_append_of_le_length (by rw [hct1]; omega),
        List.take_append_of_le_length (by rw [List.length_drop, hct1]; omega)]
  have hct_v : (((ct1Bs ++ ct2Bs).drop 960).take 128) = ct2Bs := by
    rw [List.drop_left' hct1, List.take_of_length_le (by rw [hct2])]
  rw [hofFn3, hofFn3, hsk 0 (by decide), hsk 1 (by decide), hsk 2 (by decide),
      hct_u 0 (by decide), hct_u 1 (by decide), hct_u 2 (by decide), hct_v]

theorem indCpaDecrypt_3_10_4_length (sk ct : List (BitVec 8)) :
    (indCpaDecrypt 3 10 4 sk ct).length = 32 := by
  unfold indCpaDecrypt; exact compressAndEncode_length 1 _

@[expose] def zeroSlots16 (base : BitVec 64) (startOff : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 0#128) ∗
      zeroSlots16 base (startOff + 16) n

theorem zeroSlots16_to_uninitSlots (base : BitVec 64) (startOff n : Nat) :
    zeroSlots16 base startOff n ⊢ |==> uninitSlots base startOff 16 n := by
  induction n generalizing startOff with
  | zero => exact Carbon.bupd_intro emp
  | succ k ih =>
    dsimp only [zeroSlots16, uninitSlots]
    have hd : ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 0#128) ⊢
        |==> ptsToUninit (base + BitVec.ofNat 64 startOff) 16 := by
      rw [← Carbon.length_leBytes128 0#128]; exact Carbon.ptsTo_uninit_of_full _ _
    exact Entails.trans (Carbon.sepConj_mono hd (ih (startOff + 16))) (Carbon.bupd_sepConj _ _)

theorem sp_off_bound {sp : BitVec 64} (hbnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (off len : Nat) (h : off + len ≤ 0x6560) :
    (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem exit_subAtom_clean {onExit : ProcessOutcome → Prop} {pl plSub : LinkPlacement}
    {atom : CodeAtom} {endOff len : Nat} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (exitSub : ∀ (P' Q' : SepProp),
      (P' ⊢ CodeAtomLoaded atom plSub ∗ Decaps768SubReloc.keepLoadedCtx pl ∗ Q') →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff)
        (Decaps768LoadedCtx pl ∗ Q') post →
      Reaches onExit (plSub.atomAddr atom.id + BitVec.ofNat 64 len) P' post)
    (hPQ : P ⊢ Decaps768SubReloc.keepLoadedCtx pl ∗ Q)
    (hcont : Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff)
      (Decaps768LoadedCtx pl ∗ Q) post) :
    Reaches onExit (plSub.atomAddr atom.id + BitVec.ofNat 64 len)
      (CodeAtomLoaded atom plSub ∗ P) post :=
  exitSub _ Q (Carbon.sepConj_mono_right _ hPQ) hcont

theorem word32OfBytesLE_of_slice4 {bs s4 : List (BitVec 8)} {off : Nat}
    (hs : s4 = (bs.drop off).take 4) :
    Arm64.word32OfBytesLE bs off = Arm64.word32OfBytesLE s4 0 := by
  subst hs; rw [Arm64.word32OfBytesLE.eq_1, Arm64.word32OfBytesLE.eq_1]
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-! ## 2. `v - w` Subtraction & Barrett Loop (`+0x37e4 -> +0x388c`) -/

section CpaSub
attribute [local irreducible] Decaps768LoadedCtx PolyVec128 cpaDecDiff16

private def cpaSubSetupBytes : List (BitVec 8) := kyber_slice_bytes% decapsulateNeonAtom 0x37e8 0x24
private def cpaSubLoopBytes : List (BitVec 8) := kyber_slice_bytes% decapsulateNeonAtom 0x380c 0x80

private theorem hw_call_37e4 :
    Arm64.word32OfBytesLE decapsulateNeonAtom.bytes 0x37e4 &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [word32OfBytesLE_of_slice4 (s4 := kyber_slice_bytes% decapsulateNeonAtom 0x37e4 4) rfl]; decide

private theorem cpaSubSetup_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 420 cpaSubSetupBytes)
      (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x37e8)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x24) rfl (by decide) (by decide) (by decide) (by rw [decapsNeon_len]; omega) (by decide)

private theorem cpaSubLoop_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢ CodeAtomLoaded (subAtom 421 cpaSubLoopBytes)
      (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x380c)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x80) rfl (by decide) (by decide) (by decide) (by rw [decapsNeon_len]; omega) (by decide)

private theorem cmp_0x200_eq15 : (BitVec.ofNat 64 (32 * 15) + 32#64 != 0x200#64) = false := by decide

private abbrev CpaCalleeEq (rb0 rb : MachineRegs) : Prop :=
  rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧
  rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧
  rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29

private theorem cpaCalleeEq_trans {a b c : MachineRegs}
    (h1 : CpaCalleeEq a b) (h2 : CpaCalleeEq b c) : CpaCalleeEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2⟩

private theorem step_cpaSub_iter {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {dqV : Dfrac} (vPoly16 invW16 : Poly16)
    {c : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16)
    (hx8 : rb0.x8 = BitVec.ofNat 64 (32 * c))
    (hx9 : rb0.x9 = 1441#64) (hx10 : rb0.x10 = 55457#64)
    (hx11 : rb0.x11 = sp + 0x4b60#64) (hx19 : rb0.x19 = sp + 0x2ed0#64)
    (hv5 : rb0.simd.v5 = dup8x16 3329#16) (hv6 : rb0.simd.v6 = dup8x16 20159#16)
    (hv7 : rb0.simd.v7 = dup8x16 1024#16) (hv16 : rb0.simd.v16 = dup8x16 62207#16)
    (hTaken : c < 15 → ∀ rb' : MachineRegs,
      rb'.sp = rb0.sp → rb'.x8 = BitVec.ofNat 64 (32 * (c + 1)) →
      rb'.x9 = 1441#64 → rb'.x10 = 55457#64 →
      rb'.x11 = sp + 0x4b60#64 → rb'.x19 = sp + 0x2ed0#64 →
      rb'.simd.v5 = dup8x16 3329#16 → rb'.simd.v6 = dup8x16 20159#16 →
      rb'.simd.v7 = dup8x16 1024#16 → rb'.simd.v16 = dup8x16 62207#16 →
      CpaCalleeEq rb0 rb' →
      Reaches onExit (plSub.atomAddr (subAtom 421 cpaSubLoopBytes).id + 0#64)
        (CodeAtomLoaded (subAtom 421 cpaSubLoopBytes) plSub ∗ regsOwn rb' ∗
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (cpaDecDiff16 vPoly16 invW16)) 0 (c + 1) ∗
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 invW16) (c + 1) (16 - (c + 1)) ∗
          vec16PairsFrom (sp + 0x4b60#64) dqV (PolyVec128 vPoly16) 0 16 ∗ R) post)
    (hDone : c = 15 → ∀ rb' : MachineRegs,
      rb'.sp = rb0.sp → CpaCalleeEq rb0 rb' →
      Reaches onExit (plSub.atomAddr (subAtom 421 cpaSubLoopBytes).id + 0x80#64)
        (CodeAtomLoaded (subAtom 421 cpaSubLoopBytes) plSub ∗ regsOwn rb' ∗
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (cpaDecDiff16 vPoly16 invW16)) 0 16 ∗
          vec16PairsFrom (sp + 0x4b60#64) dqV (PolyVec128 vPoly16) 0 16 ∗ R) post) :
    Reaches onExit (plSub.atomAddr (subAtom 421 cpaSubLoopBytes).id + 0#64)
      (CodeAtomLoaded (subAtom 421 cpaSubLoopBytes) plSub ∗ regsOwn rb0 ∗
        vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (cpaDecDiff16 vPoly16 invW16)) 0 c ∗
        vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 invW16) c (16 - c) ∗
        vec16PairsFrom (sp + 0x4b60#64) dqV (PolyVec128 vPoly16) 0 16 ∗ R) post := by
  have hrem : 16 - c = (16 - (c + 1)) + 1 := by omega
  have hm0 : (2 * c) % 32 = 2 * c := Nat.mod_eq_of_lt (by omega)
  have hm1 : (2 * c + 1) % 32 = 2 * c + 1 := Nat.mod_eq_of_lt (by omega)
  have hv_split := vec16PairsFrom_split_at (sp + 0x4b60#64) dqV (PolyVec128 vPoly16) hc
  rw [hrem, vec16PairsFrom_succ (sp + 0x2ed0#64) .full (PolyVec128 invW16) c (16 - (c + 1)), hv_split]
  have hrb0 : rb0 = { rb0 with
      x8 := BitVec.ofNat 64 (32 * c), x9 := 1441#64, x10 := 55457#64,
      x11 := sp + 0x4b60#64, x19 := sp + 0x2ed0#64,
      simd := { rb0.simd with
        v5 := dup8x16 3329#16, v6 := dup8x16 20159#16,
        v7 := dup8x16 1024#16, v16 := dup8x16 62207#16 } } := by
    cases rb0 with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd =>
    cases simd; dsimp only at hx8 hx9 hx10 hx11 hx19 hv5 hv6 hv7 hv16
    subst hx8 hx9 hx10 hx11 hx19 hv5 hv6 hv7 hv16; rfl
  rw [hrb0]
  decaps_fast_steps to 0x7c
  have hsubL : hwBarrettMla8h
      (simdAdd8h (PolyVec128 vPoly16 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
        (hwNegMont1441_8h (PolyVec128 invW16 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩))) =
      PolyVec128 (cpaDecDiff16 vPoly16 invW16) ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩ := by
    simp only [hm0]; exact hwCpaSubVecL_eq vPoly16 invW16 hc
  have hsubR : hwBarrettMla8h
      (simdAdd8h (hwNegMont1441_8h (PolyVec128 invW16 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩))
        (PolyVec128 vPoly16 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)) =
      PolyVec128 (cpaDecDiff16 vPoly16 invW16) ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩ := by
    simp only [hm1]; exact hwCpaSubVecR_eq vPoly16 invW16 hc
  conv in ptsTo ((sp + 0x2ed0#64) + BitVec.ofNat 64 (32 * c)) .full _ =>
    change ptsTo ((sp + 0x2ed0#64) + BitVec.ofNat 64 (32 * c)) .full
      (leBytes128 (hwBarrettMla8h
        (simdAdd8h (PolyVec128 vPoly16 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
          (hwNegMont1441_8h (PolyVec128 invW16 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)))) ++
       leBytes128 (hwBarrettMla8h
        (simdAdd8h (hwNegMont1441_8h (PolyVec128 invW16 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩))
          (PolyVec128 vPoly16 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩))))
    rw [hsubL, hsubR]
  have hfold_out := vec16PairsFrom_append1 (sp + 0x2ed0#64) .full
    (PolyVec128 (cpaDecDiff16 vPoly16 invW16)) 0 c
  simp only [Nat.zero_add] at hfold_out
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have heq : c = 15 := by omega
      subst heq; exact Bool.false_ne_true (cmp_0x200_eq15.symm.trans hbr)
    apply bind_regs_after_ctx; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hTaken hc15 rb1 (by subst hrb1; rfl) (by subst hrb1; exact bv64_32_mul_succ c)
        (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
    rw [hv_split]
    refine Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢
      (vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (cpaDecDiff16 vPoly16 invW16)) 0 c ∗
        ptsTo ((sp + 0x2ed0#64) + BitVec.ofNat 64 (32 * c)) .full
          (leBytes128 (PolyVec128 (cpaDecDiff16 vPoly16 invW16) ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩) ++
           leBytes128 (PolyVec128 (cpaDecDiff16 vPoly16 invW16) ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩))) ∗ _) ?_
    rw [hfold_out]; sep_perm
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (bne_0x200_true_of_lt (by omega)))
    apply bind_regs_after_ctx; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hDone hc15 rb1 (by subst hrb1; rfl)
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
    rw [hv_split]; subst hc15
    rw [show vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 invW16) (15 + 1) (16 - (15 + 1)) = emp from rfl]
    refine Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢
      (vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (cpaDecDiff16 vPoly16 invW16)) 0 15 ∗
        ptsTo ((sp + 0x2ed0#64) + BitVec.ofNat 64 (32 * 15)) .full
          (leBytes128 (PolyVec128 (cpaDecDiff16 vPoly16 invW16) ⟨(2 * 15) % 32, Nat.mod_lt _ (by decide)⟩) ++
           leBytes128 (PolyVec128 (cpaDecDiff16 vPoly16 invW16) ⟨(2 * 15 + 1) % 32, Nat.mod_lt _ (by decide)⟩))) ∗ _) ?_
    rw [hfold_out]; sep_perm

private theorem merge_uninit_880 (sp : BitVec 64) :
    ptsToUninit (sp + 0x880#64) 96 ∗ ptsToUninit (sp + 0x8e0#64) 16 ∗
      ptsToUninit (sp + 0x8f0#64) 64 ∗ ptsToUninit (sp + 0x930#64) 16 ∗
      ptsToUninit (sp + 0x940#64) 16 = ptsToUninit (sp + 0x880#64) 208 := by
  have ha1 : (sp + 0x880#64) + BitVec.ofNat 64 96 = sp + 0x8e0#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : (sp + 0x880#64) + BitVec.ofNat 64 112 = sp + 0x8f0#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : (sp + 0x880#64) + BitVec.ofNat 64 176 = sp + 0x930#64 := by rw [BitVec.add_assoc]; rfl
  have ha4 : (sp + 0x880#64) + BitVec.ofNat 64 192 = sp + 0x940#64 := by rw [BitVec.add_assoc]; rfl
  rw [show (208 : Nat) = 192 + 16 from rfl, Carbon.ptsToUninit_add (by decide), ha4,
      show (192 : Nat) = 176 + 16 from rfl, Carbon.ptsToUninit_add (by decide), ha3,
      show (176 : Nat) = 112 + 64 from rfl, Carbon.ptsToUninit_add (by decide), ha2,
      show (112 : Nat) = 96 + 16 from rfl, Carbon.ptsToUninit_add (by decide), ha1]
  simp only [Carbon.sepConj_assoc]

theorem step_cpaSub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rb0 : MachineRegs) {sp : BitVec 64} {cap : Nat}
    {dqV : Dfrac} (vPoly16 invW16 : Poly16) {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0) (hbnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hx0 : rb0.x0 = sp + 0x2ed0#64) (hx1 : rb0.x1 = sp + 0x5160#64)
    (hx2 : rb0.x2 = 0x200#64) (hx19 : rb0.x19 = sp + 0x2ed0#64)
    (hNext : ∀ rb1 : MachineRegs,
      rb1.sp = sp →
      rb1.x20 = rb0.x20 ∧ rb1.x21 = rb0.x21 ∧ rb1.x22 = rb0.x22 ∧ rb1.x23 = rb0.x23 ∧
        rb1.x24 = rb0.x24 ∧ rb1.x25 = rb0.x25 ∧ rb1.x26 = rb0.x26 ∧ rb1.x27 = rb0.x27 ∧
        rb1.x28 = rb0.x28 ∧ rb1.x29 = rb0.x29 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x388c#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow sp cap ∗
          ptsToUninit (sp + 0x880#64) 208 ∗
          ptsTo (sp + 0x2ed0#64) .full (poly16ToBytes (cpaDecDiff16 vPoly16 invW16)) ∗
          ptsTo (sp + 0x4b60#64) dqV (poly16ToBytes vPoly16) ∗
          ptsTo (sp + 0x5160#64) .full (poly16ToBytes invW16) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x37e4#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow sp cap ∗
        ptsToUninit (sp + 0x880#64) 96 ∗
        ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
        ptsToUninit (sp + 0x8f0#64) 64 ∗
        ptsTo (sp + 0x930#64) .full (leBytes128 (dup8x16 3329#16)) ∗
        ptsToUninit (sp + 0x940#64) 16 ∗
        ptsToUninit (sp + 0x2ed0#64) 512 ∗
        ptsTo (sp + 0x4b60#64) dqV (poly16ToBytes vPoly16) ∗
        ptsTo (sp + 0x5160#64) .full (poly16ToBytes invW16) ∗ R) post := by
  have hx2_nat : rb0.x2.toNat = 512 := by rw [hx2]; rfl
  refine Reaches.mono_pre
    (by rw [hrbSp, hx0, hx1, hx2_nat]; sep_perm :
      _ ⊢ Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsToUninit rb0.x0 rb0.x2.toNat ∗ ptsTo rb0.x1 .full (poly16ToBytes invW16) ∗
        (ptsToUninit (sp + 0x880#64) 96 ∗
          ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsToUninit (sp + 0x8f0#64) 64 ∗
          ptsTo (sp + 0x930#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsToUninit (sp + 0x940#64) 16 ∗
          ptsTo (sp + 0x4b60#64) dqV (poly16ToBytes vPoly16) ∗ R)) ?_
  refine step_decaps_memcpy_uninit hpl .full (poly16ToBytes invW16) (off := 0x37e4) (nextOff := 0x37e8)
    (hrel := rfl) (hw := hw_call_37e4) (hsp := by rw [hrbSp]; exact hsp)
    (hlen := by rw [hx2_nat]; exact poly16ToBytes_length invW16)
    (hdst_bnd := by rw [hx0, hx2_nat]; exact sp_off_bound hbnd 0x2ed0 512 (by decide))
    (hsrc_bnd := by rw [hx1, hx2_nat]; exact sp_off_bound hbnd 0x5160 512 (by decide))
    (hcont := fun rbM hcsM _ => ?_)
  rw [hrbSp, hx0, hx1]
  have hspM : rbM.sp = sp := hcsM.sp_eq.trans hrbSp
  have hx19M : rbM.x19 = sp + 0x2ed0#64 := hcsM.x19_eq.trans hx19
  refine with_decaps_subAtom (len := 0x24) (endOff := 0x380c) cpaSubSetup_sub rfl fun plSubS exitS => ?_
  rw [show rbM = { rbM with sp := sp, x19 := sp + 0x2ed0#64 } by cases rbM; dsimp only at hspM hx19M; subst hspM hx19M; rfl]
  decaps_fast_steps to 0x24
  apply bind_regs_after_ctx; intro rbS hrbS
  refine exit_subAtom_clean exitS (by sep_cancel; exact Entails.refl _) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x8e0#64) (bs := leBytes128 (dup8x16 20159#16)) (by sep_cancel; exact Entails.refl _) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x930#64) (bs := leBytes128 (dup8x16 3329#16)) (by sep_cancel; exact Entails.refl _) ?_
  rw [Carbon.length_leBytes128, Carbon.length_leBytes128]
  refine Reaches.mono_pre
    (by rw [← merge_uninit_880 sp]; sep_perm : _ ⊢ Decaps768LoadedCtx pl ∗
      (regsOwn rbS ∗ StackBelow sp cap ∗ ptsToUninit (sp + 0x880#64) 208 ∗
        ptsTo (sp + 0x2ed0#64) .full (poly16ToBytes invW16) ∗
        ptsTo (sp + 0x4b60#64) dqV (poly16ToBytes vPoly16) ∗
        ptsTo (sp + 0x5160#64) .full (poly16ToBytes invW16) ∗ R)) ?_
  refine with_decaps_subAtom (len := 0x80) (endOff := 0x388c) cpaSubLoop_sub rfl fun plSubL exitL => ?_
  let Rloop := Decaps768SubReloc.keepLoadedCtx pl ∗ StackBelow sp cap ∗
    ptsToUninit (sp + 0x880#64) 208 ∗ ptsTo (sp + 0x5160#64) .full (poly16ToBytes invW16) ∗ R
  have hloop : ∀ rb : MachineRegs,
      rb.sp = rbS.sp → rb.x8 = BitVec.ofNat 64 (32 * 0) → rb.x9 = 1441#64 → rb.x10 = 55457#64 →
      rb.x11 = sp + 0x4b60#64 → rb.x19 = sp + 0x2ed0#64 →
      rb.simd.v5 = dup8x16 3329#16 → rb.simd.v6 = dup8x16 20159#16 →
      rb.simd.v7 = dup8x16 1024#16 → rb.simd.v16 = dup8x16 62207#16 →
      CpaCalleeEq rbS rb →
      Reaches onExit (plSubL.atomAddr (subAtom 421 cpaSubLoopBytes).id + 0#64)
        (CodeAtomLoaded (subAtom 421 cpaSubLoopBytes) plSubL ∗ regsOwn rb ∗
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (cpaDecDiff16 vPoly16 invW16)) 0 0 ∗
          vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 invW16) 0 (16 - 0) ∗
          vec16PairsFrom (sp + 0x4b60#64) dqV (PolyVec128 vPoly16) 0 16 ∗ Rloop) post := by
    refine iter16_down (P := fun c => if c < 16 then
        ∀ rb : MachineRegs, rb.sp = rbS.sp → rb.x8 = BitVec.ofNat 64 (32 * c) →
          rb.x9 = 1441#64 → rb.x10 = 55457#64 → rb.x11 = sp + 0x4b60#64 → rb.x19 = sp + 0x2ed0#64 →
          rb.simd.v5 = dup8x16 3329#16 → rb.simd.v6 = dup8x16 20159#16 →
          rb.simd.v7 = dup8x16 1024#16 → rb.simd.v16 = dup8x16 62207#16 → CpaCalleeEq rbS rb →
          Reaches onExit (plSubL.atomAddr (subAtom 421 cpaSubLoopBytes).id + 0#64)
            (CodeAtomLoaded (subAtom 421 cpaSubLoopBytes) plSubL ∗ regsOwn rb ∗
              vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (cpaDecDiff16 vPoly16 invW16)) 0 c ∗
              vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 invW16) c (16 - c) ∗
              vec16PairsFrom (sp + 0x4b60#64) dqV (PolyVec128 vPoly16) 0 16 ∗ Rloop) post
      else
        ∀ rbL : MachineRegs, rbL.sp = rbS.sp → CpaCalleeEq rbS rbL →
          Reaches onExit (plSubL.atomAddr (subAtom 421 cpaSubLoopBytes).id + 0x80#64)
            (CodeAtomLoaded (subAtom 421 cpaSubLoopBytes) plSubL ∗ regsOwn rbL ∗
              vec16PairsFrom (sp + 0x2ed0#64) .full (PolyVec128 (cpaDecDiff16 vPoly16 invW16)) 0 16 ∗
              vec16PairsFrom (sp + 0x4b60#64) dqV (PolyVec128 vPoly16) 0 16 ∗ Rloop) post) ?_ ?_
    · intro c hc hT hD
      simp only [hc, ↓reduceIte]
      intro rb hsp1 hx8 hx9 hx10 hx11 hx19 hv5 hv6 hv7 hv16 hpres1
      exact step_cpaSub_iter rb vPoly16 invW16 hc hx8 hx9 hx10 hx11 hx19 hv5 hv6 hv7 hv16
        (fun hc15 rb' hsp2 hx8' hx9' hx10' hx11' hx19' hv5' hv6' hv7' hv16' hpres2 => by
          have hT' := hT hc15; simp only [show c + 1 < 16 by omega, ↓reduceIte] at hT'
          exact hT' rb' (hsp2.trans hsp1) hx8' hx9' hx10' hx11' hx19' hv5' hv6' hv7' hv16'
            (cpaCalleeEq_trans hpres1 hpres2))
        (fun hc15 rb' hsp2 hpres2 => by
          have hD' := hD hc15; simp only [Nat.lt_irrefl, ↓reduceIte] at hD'
          exact hD' rb' (hsp2.trans hsp1) (cpaCalleeEq_trans hpres1 hpres2))
    · simp only [Nat.lt_irrefl, ↓reduceIte]; intro rbL hspL hpresL
      refine exit_subAtom_clean exitL (by dsimp only [Rloop]; sep_cancel; exact Entails.refl _) ?_
      refine Reaches.mono_pre ?_
        (hNext rbL (hspL.trans (by rw [hrbS]))
          ⟨hpresL.1.trans ((by rw [hrbS] : rbS.x20 = rbM.x20).trans hcsM.x20_eq),
           hpresL.2.1.trans ((by rw [hrbS] : rbS.x21 = rbM.x21).trans hcsM.x21_eq),
           hpresL.2.2.1.trans ((by rw [hrbS] : rbS.x22 = rbM.x22).trans hcsM.x22_eq),
           hpresL.2.2.2.1.trans ((by rw [hrbS] : rbS.x23 = rbM.x23).trans hcsM.x23_eq),
           hpresL.2.2.2.2.1.trans ((by rw [hrbS] : rbS.x24 = rbM.x24).trans hcsM.x24_eq),
           hpresL.2.2.2.2.2.1.trans ((by rw [hrbS] : rbS.x25 = rbM.x25).trans hcsM.x25_eq),
           hpresL.2.2.2.2.2.2.1.trans ((by rw [hrbS] : rbS.x26 = rbM.x26).trans hcsM.x26_eq),
           hpresL.2.2.2.2.2.2.2.1.trans ((by rw [hrbS] : rbS.x27 = rbM.x27).trans hcsM.x27_eq),
           hpresL.2.2.2.2.2.2.2.2.1.trans ((by rw [hrbS] : rbS.x28 = rbM.x28).trans hcsM.x28_eq),
           hpresL.2.2.2.2.2.2.2.2.2.trans ((by rw [hrbS] : rbS.x29 = rbM.x29).trans hcsM.x29_eq)⟩)
      simp only [poly16ToBytes, ptsTo_vec32ToBytes_eq_pairs32]
      sep_perm
  have hx11S : rbS.x11 = sp + 0x4b60#64 := by
    rw [hrbS]; change (sp + 0x4000#64) + 0xb60#64 = sp + 0x4b60#64; rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre ?_
    (hloop rbS rfl (by rw [hrbS]) (by rw [hrbS]) (by rw [hrbS]) hx11S (by rw [hrbS])
      (by rw [hrbS]) (by rw [hrbS]) (by rw [hrbS]; dsimp only; decide) (by rw [hrbS]; dsimp only; decide)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  dsimp only [Rloop]
  simp only [poly16ToBytes, ptsTo_vec32ToBytes_eq_pairs32, Nat.sub_zero, vec16PairsFrom_zero, Carbon.emp_sepConj]
  sep_perm

end CpaSub

/-! ## 3. `t_hat[0..2]` Mod-`3329` `deserialize_12` Loops (`+0x3d14`, `+0x3e30`, `+0x3f4c`) -/

section THatLoops
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base (
  polyPairPrefixBytes polyPairPrefixBytes_length deser12RawPairAt deser12ModPairAt deser12ModPoly_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw (
  ptsTo_focus_slice24_4 slice24_sublengths uninitSlots_step32
  ptsTo_polyPairPrefixBytes_snoc32 ptsToUninit512_init_pairs
  cmp512_bne_lt15 cmp512_bne_eq15 carbon_tbl1_eq carbon_ushl8h_eq mask_0x0fff_128_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Enc (
  carbon_cmhs8h_eq mask_0xf2ff_128_eq carbon_add8h_eq
)

attribute [local irreducible] Decaps768LoadedCtx

private def tHatLoop0Atom : CodeAtom := Ntt1024Base.subAtom 430 (kyber_slice_bytes% decapsulateNeonAtom 0x3d14 0x60)
private theorem tHatLoop0_len : tHatLoop0Atom.bytes.length = 0x60 := rfl
private theorem tHatLoop0_norel : tHatLoop0Atom.relocs = [] := rfl
private theorem tHatLoop0_al : Nat.max tHatLoop0Atom.align 4 % 4 = 0 := rfl

private def tHatLoop1Atom : CodeAtom := Ntt1024Base.subAtom 431 (kyber_slice_bytes% decapsulateNeonAtom 0x3e30 0x60)
private theorem tHatLoop1_len : tHatLoop1Atom.bytes.length = 0x60 := rfl
private theorem tHatLoop1_norel : tHatLoop1Atom.relocs = [] := rfl
private theorem tHatLoop1_al : Nat.max tHatLoop1Atom.align 4 % 4 = 0 := rfl

private theorem sh_const_eq :
    (0xfffc0000fffc0000fffc0000fffc0000#128 : BitVec 128) = Ntt1024Base.dup4x32 0xfffc0000#32 := by decide

private abbrev Loop0Regs (rb0 rb : MachineRegs) (c : Nat) (srcPtr dstPtr : BitVec 64) : Prop :=
  ∃ t0 nz v2 v3 v4 v5, rb = { rb0 with
    x8 := BitVec.ofNat 64 (32 * c), x19 := dstPtr, x9 := srcPtr + BitVec.ofNat 64 (24 * c + 12),
    x10 := t0, pstate := nz, simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }

private abbrev Loop1Regs (rb0 rb : MachineRegs) (c : Nat) (srcPtr dstPtr : BitVec 64) : Prop :=
  ∃ t0 t1 nz v2 v3 v4 v5, rb = { rb0 with
    x8 := BitVec.ofNat 64 (32 * c), x21 := dstPtr, x20 := srcPtr + BitVec.ofNat 64 (24 * c),
    x9 := t0, x10 := t1, pstate := nz, simd := { rb0.simd with v2 := v2, v3 := v3, v4 := v4, v5 := v5 } }

private theorem tHatLoop0_step {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {R : SepProp} {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (c : Nat) (hc : c < 16) (hbs : bs.length = 384)
    (hv0 : rb0.simd.v0 = Ntt1024Base.dup4x32 0xfffc0000#32)
    (hv1 : rb0.simd.v1 = dup8x16 3329#16)
    (hv6 : rb0.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hrb : Loop0Regs rb0 rb c srcPtr dstPtr)
    (htaken : c < 15 → ∀ rb' : MachineRegs, Loop0Regs rb0 rb' (c + 1) srcPtr dstPtr →
      Reaches onExit (plSub.atomAddr tHatLoop0Atom.id + 0#64)
        (CodeAtomLoaded tHatLoop0Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) (c + 1)) ∗
          Ntt1024Base.uninitSlots dstPtr (32 * (c + 1)) 32 (16 - (c + 1)) ∗ R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs, Loop0Regs rb0 rb' 16 srcPtr dstPtr →
      Reaches onExit (plSub.atomAddr tHatLoop0Atom.id + 0x60#64)
        (CodeAtomLoaded tHatLoop0Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) 16) ∗ R) post) :
    Reaches onExit (plSub.atomAddr tHatLoop0Atom.id + 0#64)
      (CodeAtomLoaded tHatLoop0Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
        ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) c) ∗
        Ntt1024Base.uninitSlots dstPtr (32 * c) 32 (16 - c) ∗ R) post := by
  rcases hrb with ⟨t0, nz, v2, v3, v4, v5, rfl⟩
  rcases slice24_sublengths hbs c hc with ⟨hl0, hl1, hl2, hl3⟩
  have hfocus4 := ptsTo_focus_slice24_4 srcPtr dq bs hbs c hc
  have hoff0 : srcPtr + BitVec.ofNat 64 (24 * c) =
      srcPtr + BitVec.ofNat 64 (24 * c + 12 + 18446744073709551604) := by
    have hall : ∀ j : Fin 16,
        BitVec.ofNat 64 (24 * j.val) = BitVec.ofNat 64 (24 * j.val + 12 + 18446744073709551604) := by
      decide
    exact congrArg (srcPtr + ·) (hall ⟨c, hc⟩)
  have hoff8 : srcPtr + BitVec.ofNat 64 (24 * c + 8) =
      srcPtr + BitVec.ofNat 64 (24 * c + 12) - 4#64 := by
    have hall : ∀ j : Fin 16,
        BitVec.ofNat 64 (24 * j.val + 8) = BitVec.ofNat 64 (24 * j.val + 12) - 4#64 := by decide
    rw [hall ⟨c, hc⟩, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [hoff0, hoff8] at hfocus4
  have huninit := uninitSlots_step32 dstPtr c hc
  conv in regsOwn _ => dsimp only; rw [hv0, hv1, hv6]
  conv in ptsTo srcPtr dq bs => rw [hfocus4]
  conv in Ntt1024Base.uninitSlots _ _ _ _ => rw [huninit]
  sym_kyber_seg tHatLoop0Atom tHatLoop0_len tHatLoop0_norel tHatLoop0_al to 0x5c
  have hmerge_in := hfocus4.symm
  have hmerge_out := ptsTo_polyPairPrefixBytes_snoc32 dstPtr (deser12ModPairAt bs) c hc
  dsimp only [deser12ModPairAt, deser12RawPairAt,
    Ntt1024Deser12Base.deser12ModVec, Ntt1024Deser12Base.deser12RawVec] at hmerge_out
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have h15 : c = 15 := by omega
      subst h15; exact Bool.false_ne_true (cmp512_bne_eq15.symm.trans hbr)
    apply bind_regs_after_ctx; intro rbNext hrbNext
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq,
        mask_0x0fff_128_eq, carbon_cmhs8h_eq, mask_0xf2ff_128_eq, carbon_add8h_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]
    refine Reaches.mono_pre (by sep_perm)
      (htaken hc15 rbNext ⟨rbNext.x10, rbNext.pstate,
        rbNext.simd.v2, rbNext.simd.v3, rbNext.simd.v4, rbNext.simd.v5, by
        subst hrbNext; dsimp only
        rw [hv0, hv1, hv6, ← BitVec.ofNat_add (32 * c) 32,
            show 32 * c + 32 = 32 * (c + 1) by omega,
            show 24 * c + 12 + 24 = 24 * (c + 1) + 12 by omega]⟩)
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp512_bne_lt15 (by omega)))
    apply bind_regs_after_ctx; intro rbNext hrbNext
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq,
        mask_0x0fff_128_eq, carbon_cmhs8h_eq, mask_0xf2ff_128_eq, carbon_add8h_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]; subst hc15
    sep_rw [show Ntt1024Base.uninitSlots dstPtr (32 * (15 + 1)) 32 (16 - (15 + 1)) = emp from rfl]
    refine Reaches.mono_pre (by sep_perm)
      (hdone rfl rbNext ⟨rbNext.x10, rbNext.pstate,
        rbNext.simd.v2, rbNext.simd.v3, rbNext.simd.v4, rbNext.simd.v5, by
        subst hrbNext; dsimp only; rw [hv0, hv1, hv6]; rfl⟩)

theorem step_tHat_loop0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx19 : rb.x19 = dstPtr) (hx9 : rb.x9 = srcPtr + 12#64)
    (hv0 : rb.simd.v0 = 0xfffc0000fffc0000fffc0000fffc0000#128)
    (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv6 : rb.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (tHat : Poly16) (rb' : MachineRegs),
      PolyBounded16 3328 tHat → PolyRepresents tHat (byteDecodeMod 12 bs) →
      rb'.sp = rb.sp → rb'.x19 = dstPtr →
      rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧
        rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧
        rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x3d74#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (poly16ToBytes tHat) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x3d14#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
        ptsToUninit dstPtr 512 ∗ R) post := by
  let plSub := Ntt1024Base.shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x3d14#64)
  have hSub : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded tHatLoop0Atom plSub :=
    Entails.trans (decapsCtx_neonCode pl)
      (Ntt1024Base.codeAtomLoaded_subslice_noRelocs decapsulateNeonAtom_len (start := 0x3d14) (len := 0x60)
        rfl (by decide) (by decide) (by decide) (by decide) (by decide))
  refine reaches_with_subCtx hSub ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x3d14#64 = plSub.atomAddr tHatLoop0Atom.id + 0#64 by
    change _ = (pl.atomAddr decapsulateNeonAtom.id + 0x3d14#64) + 0#64; rw [BitVec.add_zero]]
  sep_rw [ptsToUninit512_init_pairs dstPtr (deser12ModPairAt bs)]
  have hloop : ∀ rbi : MachineRegs, Loop0Regs rb rbi 0 srcPtr dstPtr →
      Reaches onExit (plSub.atomAddr tHatLoop0Atom.id + 0#64)
        (CodeAtomLoaded tHatLoop0Atom plSub ∗ regsOwn rbi ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) 0) ∗
          Ntt1024Base.uninitSlots dstPtr (32 * 0) 32 (16 - 0) ∗ (Decaps768LoadedCtx pl ∗ R)) post := by
    refine iter16_down (P := fun c => if c < 16 then
        ∀ rbi : MachineRegs, Loop0Regs rb rbi c srcPtr dstPtr →
          Reaches onExit (plSub.atomAddr tHatLoop0Atom.id + 0#64)
            (CodeAtomLoaded tHatLoop0Atom plSub ∗ regsOwn rbi ∗ ptsTo srcPtr dq bs ∗
              ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) c) ∗
              Ntt1024Base.uninitSlots dstPtr (32 * c) 32 (16 - c) ∗ (Decaps768LoadedCtx pl ∗ R)) post
      else
        ∀ rb' : MachineRegs, Loop0Regs rb rb' 16 srcPtr dstPtr →
          Reaches onExit (plSub.atomAddr tHatLoop0Atom.id + 0x60#64)
            (CodeAtomLoaded tHatLoop0Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
              ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) 16) ∗
              (Decaps768LoadedCtx pl ∗ R)) post) ?_ ?_
    · intro c hc hT hD; simp only [hc, ↓reduceIte]; intro rbi hrbi
      exact tHatLoop0_step c hc hbs (hv0.trans sh_const_eq) hv1 hv6 hrbi
        (fun hc15 => by have h := hT hc15; simp only [show c + 1 < 16 by omega, ↓reduceIte] at h; exact h)
        (fun hc15 => by have h := hD hc15; simp only [Nat.lt_irrefl, ↓reduceIte] at h; exact h)
    · simp only [Nat.lt_irrefl, ↓reduceIte]; intro rb' ⟨_, _, _, _, _, _, hrb'⟩
      rw [show plSub.atomAddr tHatLoop0Atom.id + 0x60#64 =
          pl.atomAddr decapsulateNeonAtom.id + 0x3d74#64 by
        change (pl.atomAddr decapsulateNeonAtom.id + 0x3d14#64) + 0x60#64 = _
        rw [BitVec.add_assoc]; rfl]
      obtain ⟨_, hbnd, hrep⟩ := deser12ModPoly_spec (bs := bs) (by omega)
      let outBs := polyPairPrefixBytes (deser12ModPairAt bs) 16
      refine Reaches.mono_pre ?_
        (hcont (bytesToPoly16 outBs) rb' hbnd hrep (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
      rw [poly16ToBytes_bytesToPoly16 (polyPairPrefixBytes_length _ 16)]
      exact Entails.trans (Carbon.sepConj_elim_right _ _) (by sep_perm)
  refine Reaches.mono_pre (by simp only [Nat.mul_zero, Nat.sub_zero]; sep_perm)
    (hloop rb ⟨rb.x10, rb.pstate, rb.simd.v2, rb.simd.v3, rb.simd.v4, rb.simd.v5, by
      dsimp only; rw [Nat.mul_zero, Nat.zero_add, ← hx8, ← hx19, ← hx9]⟩)

private theorem tHatLoop1_step {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {R : SepProp} {rb0 rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (c : Nat) (hc : c < 16) (hbs : bs.length = 384)
    (hv0 : rb0.simd.v0 = dup8x16 3329#16)
    (hv1 : rb0.simd.v1 = Ntt1024Base.dup4x32 0xfffc0000#32)
    (hv6 : rb0.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hrb : Loop1Regs rb0 rb c srcPtr dstPtr)
    (htaken : c < 15 → ∀ rb' : MachineRegs, Loop1Regs rb0 rb' (c + 1) srcPtr dstPtr →
      Reaches onExit (plSub.atomAddr tHatLoop1Atom.id + 0#64)
        (CodeAtomLoaded tHatLoop1Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) (c + 1)) ∗
          Ntt1024Base.uninitSlots dstPtr (32 * (c + 1)) 32 (16 - (c + 1)) ∗ R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs, Loop1Regs rb0 rb' 16 srcPtr dstPtr →
      Reaches onExit (plSub.atomAddr tHatLoop1Atom.id + 0x60#64)
        (CodeAtomLoaded tHatLoop1Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) 16) ∗ R) post) :
    Reaches onExit (plSub.atomAddr tHatLoop1Atom.id + 0#64)
      (CodeAtomLoaded tHatLoop1Atom plSub ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
        ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) c) ∗
        Ntt1024Base.uninitSlots dstPtr (32 * c) 32 (16 - c) ∗ R) post := by
  rcases hrb with ⟨t0, t1, nz, v2, v3, v4, v5, rfl⟩
  rcases slice24_sublengths hbs c hc with ⟨hl0, hl1, hl2, hl3⟩
  have hfocus4 := ptsTo_focus_slice24_4 srcPtr dq bs hbs c hc
  have huninit := uninitSlots_step32 dstPtr c hc
  conv in regsOwn _ => dsimp only; rw [hv0, hv1, hv6]
  conv in ptsTo srcPtr dq bs => rw [hfocus4]
  conv in Ntt1024Base.uninitSlots _ _ _ _ => rw [huninit]
  sym_kyber_seg tHatLoop1Atom tHatLoop1_len tHatLoop1_norel tHatLoop1_al to 0x5c
  have hmerge_in := hfocus4.symm
  have hmerge_out := ptsTo_polyPairPrefixBytes_snoc32 dstPtr (deser12ModPairAt bs) c hc
  dsimp only [deser12ModPairAt, deser12RawPairAt,
    Ntt1024Deser12Base.deser12ModVec, Ntt1024Deser12Base.deser12RawVec] at hmerge_out
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have h15 : c = 15 := by omega
      subst h15; exact Bool.false_ne_true (cmp512_bne_eq15.symm.trans hbr)
    apply bind_regs_after_ctx; intro rbNext hrbNext
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq,
        mask_0x0fff_128_eq, carbon_cmhs8h_eq, mask_0xf2ff_128_eq, carbon_add8h_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]
    refine Reaches.mono_pre (by sep_perm)
      (htaken hc15 rbNext ⟨rbNext.x9, rbNext.x10, rbNext.pstate,
        rbNext.simd.v2, rbNext.simd.v3, rbNext.simd.v4, rbNext.simd.v5, by
        subst hrbNext; dsimp only
        rw [hv0, hv1, hv6, ← BitVec.ofNat_add (32 * c) 32,
            show 32 * c + 32 = 32 * (c + 1) by omega,
            show 24 * c + 24 = 24 * (c + 1) by omega]⟩)
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp512_bne_lt15 (by omega)))
    apply bind_regs_after_ctx; intro rbNext hrbNext
    conv in ptsTo (dstPtr + _) .full _ =>
      simp (config := { zetaDelta := true }) only [carbon_tbl1_eq, carbon_ushl8h_eq,
        mask_0x0fff_128_eq, carbon_cmhs8h_eq, mask_0xf2ff_128_eq, carbon_add8h_eq]
    sep_rw [hmerge_in]; sep_rw [hmerge_out]; subst hc15
    sep_rw [show Ntt1024Base.uninitSlots dstPtr (32 * (15 + 1)) 32 (16 - (15 + 1)) = emp from rfl]
    refine Reaches.mono_pre (by sep_perm)
      (hdone rfl rbNext ⟨rbNext.x9, rbNext.x10, rbNext.pstate,
        rbNext.simd.v2, rbNext.simd.v3, rbNext.simd.v4, rbNext.simd.v5, by
        subst hrbNext; dsimp only; rw [hv0, hv1, hv6]; rfl⟩)

theorem step_tHat_loop1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {srcPtr dstPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hbs : bs.length = 384)
    (hx8 : rb.x8 = 0#64) (hx20 : rb.x20 = srcPtr) (hx21 : rb.x21 = dstPtr)
    (hv0 : rb.simd.v0 = dup8x16 3329#16)
    (hv1 : rb.simd.v1 = 0xfffc0000fffc0000fffc0000fffc0000#128)
    (hv6 : rb.simd.v6 = 0x0b0a0a09080707060504040302010100#128)
    (hcont : ∀ (tHat : Poly16) (rb' : MachineRegs),
      PolyBounded16 3328 tHat → PolyRepresents tHat (byteDecodeMod 12 bs) →
      rb'.sp = rb.sp → rb'.x19 = rb.x19 → rb'.x21 = dstPtr →
      rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧
        rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x3e90#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (poly16ToBytes tHat) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x3e30#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ ptsTo srcPtr dq bs ∗
        ptsToUninit dstPtr 512 ∗ R) post := by
  let plSub := Ntt1024Base.shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x3e30#64)
  have hSub : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded tHatLoop1Atom plSub :=
    Entails.trans (decapsCtx_neonCode pl)
      (Ntt1024Base.codeAtomLoaded_subslice_noRelocs decapsulateNeonAtom_len (start := 0x3e30) (len := 0x60)
        rfl (by decide) (by decide) (by decide) (by decide) (by decide))
  refine reaches_with_subCtx hSub ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x3e30#64 = plSub.atomAddr tHatLoop1Atom.id + 0#64 by
    change _ = (pl.atomAddr decapsulateNeonAtom.id + 0x3e30#64) + 0#64; rw [BitVec.add_zero]]
  sep_rw [ptsToUninit512_init_pairs dstPtr (deser12ModPairAt bs)]
  have hloop : ∀ rbi : MachineRegs, Loop1Regs rb rbi 0 srcPtr dstPtr →
      Reaches onExit (plSub.atomAddr tHatLoop1Atom.id + 0#64)
        (CodeAtomLoaded tHatLoop1Atom plSub ∗ regsOwn rbi ∗ ptsTo srcPtr dq bs ∗
          ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) 0) ∗
          Ntt1024Base.uninitSlots dstPtr (32 * 0) 32 (16 - 0) ∗ (Decaps768LoadedCtx pl ∗ R)) post := by
    refine iter16_down (P := fun c => if c < 16 then
        ∀ rbi : MachineRegs, Loop1Regs rb rbi c srcPtr dstPtr →
          Reaches onExit (plSub.atomAddr tHatLoop1Atom.id + 0#64)
            (CodeAtomLoaded tHatLoop1Atom plSub ∗ regsOwn rbi ∗ ptsTo srcPtr dq bs ∗
              ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) c) ∗
              Ntt1024Base.uninitSlots dstPtr (32 * c) 32 (16 - c) ∗ (Decaps768LoadedCtx pl ∗ R)) post
      else
        ∀ rb' : MachineRegs, Loop1Regs rb rb' 16 srcPtr dstPtr →
          Reaches onExit (plSub.atomAddr tHatLoop1Atom.id + 0x60#64)
            (CodeAtomLoaded tHatLoop1Atom plSub ∗ regsOwn rb' ∗ ptsTo srcPtr dq bs ∗
              ptsTo dstPtr .full (polyPairPrefixBytes (deser12ModPairAt bs) 16) ∗
              (Decaps768LoadedCtx pl ∗ R)) post) ?_ ?_
    · intro c hc hT hD; simp only [hc, ↓reduceIte]; intro rbi hrbi
      exact tHatLoop1_step c hc hbs hv0 (hv1.trans sh_const_eq) hv6 hrbi
        (fun hc15 => by have h := hT hc15; simp only [show c + 1 < 16 by omega, ↓reduceIte] at h; exact h)
        (fun hc15 => by have h := hD hc15; simp only [Nat.lt_irrefl, ↓reduceIte] at h; exact h)
    · simp only [Nat.lt_irrefl, ↓reduceIte]; intro rb' ⟨_, _, _, _, _, _, _, hrb'⟩
      rw [show plSub.atomAddr tHatLoop1Atom.id + 0x60#64 =
          pl.atomAddr decapsulateNeonAtom.id + 0x3e90#64 by
        change (pl.atomAddr decapsulateNeonAtom.id + 0x3e30#64) + 0x60#64 = _
        rw [BitVec.add_assoc]; rfl]
      obtain ⟨_, hbnd, hrep⟩ := deser12ModPoly_spec (bs := bs) (by omega)
      let outBs := polyPairPrefixBytes (deser12ModPairAt bs) 16
      refine Reaches.mono_pre ?_
        (hcont (bytesToPoly16 outBs) rb' hbnd hrep
          (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
          (by subst hrb'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
      rw [poly16ToBytes_bytesToPoly16 (polyPairPrefixBytes_length _ 16)]
      exact Entails.trans (Carbon.sepConj_elim_right _ _) (by sep_perm)
  refine Reaches.mono_pre (by simp only [Nat.mul_zero, Nat.sub_zero]; sep_perm)
    (hloop rb ⟨rb.x9, rb.x10, rb.pstate, rb.simd.v2, rb.simd.v3, rb.simd.v4, rb.simd.v5, by
      dsimp only; rw [Nat.mul_zero, BitVec.add_zero, ← hx8, ← hx21, ← hx20]⟩)

end THatLoops
end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecA
