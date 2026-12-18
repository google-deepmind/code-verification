/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Mid
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR1Base
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18h
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttMid
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttMid
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

/-!
# `encapsulate1_serialized` Phase 2 `rHat` Assembly (`+0x3280 .. +0x4bfc`) (`Encaps1NoiseR1`)

Proves the 16-iteration Stage 4 (`+0x4898 .. +0x48f8`) and Stage 2 (`+0x4904 .. +0x495c`) loops,
the 32-vector Barrett reduction + outer back-edge (`+0x495c .. +0x4bfc`), and the complete 3-row
Phase 2 theorem `step_ser_phase2_rhat` (`+0x3280 .. +0x4bfc`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR1

open Arm64 (PState leBytes128 word32OfBytesLE word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac Entails SepProp MachineRegs SimdRegs Reaches StackBelow ptsTo regsOwn subPState ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  libcrux_ml_kem_cst16_off190Atom libcrux_ml_kem_cst16_off1a0Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly Poly16 zeroPoly polyNtt samplePolyCbd2 sampleVecCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 lane64 PolyVec128 polyVec128_vec128ToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonPolyNttBinomial16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h simdTbl16b simdTrn1_4s simdTrn2_4s)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs simdZip1_2d simdZip2_2d simdIns64)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (vecStage4 vecStage2 vecBarrett vecBinomAfter8 vecPolyNttBinom vecPolyNttBinom_eq simdBarrett_mla_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure (vecStage4_pair_eq vecStage2_pair_eq simdBarrett_mla_lit_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure (sampleVecCbd2_sHat_getD binomNtt_cbd2_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom zetaAtom Encaps1Placement Encaps1LoadedCtx
  ctx_ser dup_ctx_roData cbd2CstSlots polySlots128 vecSlotsFrom)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base (p2OuterRegs forget_ptsTo_at rw_sep_at sp_uninit_split)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Mid (step_ser_p2_cbd2)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0 (step_ser_p2_setup)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR1Base (cst1a0_bytes_eq ctx_zeta_slice nttLayer4_neon_eq nttLayer2_neon_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18h (step_p2_ntt8h)

/-! ## 1. Pure Butterfly / Slot Helpers & Relocation-Free Sub-Atoms -/
private theorem bind_regs_head {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {r : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb', rb' = r → Reaches onExit pc (regsOwn rb' ∗ R) post) :
    Reaches onExit pc (regsOwn r ∗ R) post := h r rfl
private theorem bv64_add_def (a b : BitVec 64) : Add.add a b = a + b := rfl
private theorem hzr0 (r : MachineRegs) : r.readReg64 (Arm64.Reg.gpr 0#5) = r.x0 := rfl
private theorem hzr9 (r : MachineRegs) : r.readReg64 (Arm64.Reg.gpr 9#5) = r.x9 := rfl
private theorem hzr15 (r : MachineRegs) : r.readReg64 (Arm64.Reg.fromZRBits 15#5) = r.x15 := rfl
@[expose] def poly16SplitPairs (base : BitVec 64) (u : Fin 32 → BitVec 128) : Nat → Nat → SepProp
  | _, 0 => AtomSep.emp
  | b, rem + 1 =>
    ptsTo (base + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
    ptsTo (base + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
    poly16SplitPairs base u (b + 1) rem

private theorem poly16SplitPairs_succ (base : BitVec 64) (u : Fin 32 → BitVec 128) (b rem : Nat) :
    poly16SplitPairs base u b (rem + 1) =
      ptsTo (base + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
      ptsTo (base + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
      poly16SplitPairs base u (b + 1) rem := rfl

private theorem poly16SplitPairs_eq_polySlots128 (base : BitVec 64) (u : Fin 32 → BitVec 128) :
    poly16SplitPairs base u 0 16 = polySlots128 base .full u := by
  have haux : ∀ b rem, poly16SplitPairs base u b rem = vecSlotsFrom base .full u (32 * b) (2 * b) (2 * rem) := by
    intro b rem; induction rem generalizing b with
    | zero => rfl
    | succ r ih =>
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega]; dsimp only [poly16SplitPairs, vecSlotsFrom]
      rw [ih (b + 1), show 32 * b + 16 + 16 = 32 * (b + 1) by omega, show 2 * b + 1 + 1 = 2 * (b + 1) by omega]
  exact haux 0 16

private theorem simdZip1_2d_eq_ins64 (x y : BitVec 128) : simdZip1_2d x y = simdIns64 x 1 (lane64 y 0) := by
  unfold simdZip1_2d simdIns64; congr 1; funext ⟨c, hc⟩; rcases c with _ | _ | _ <;> first | rfl | omega

private theorem stage4_step_pair_eq (u : Fin 32 → BitVec 128) {b : Nat} (hb : b < 16)
    {v15 v19 : BitVec 128} (hv15 : v15 = 0x03020302030203020100010001000100#128) (hv19 : v19 = dup8x16 0x0d01#16) :
    let vLo := u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩
    let vHi := u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩
    let zVec := simdTbl16b ((word32OfBytesLE ((zetaAtom.bytes.drop (64 + 4 * b)).take 4) 0).zeroExtend 128) v15
    let a := simdZip1_2d vLo vHi; let bVec := simdZip2_2d vLo vHi
    let t := simdSub8h (simdSshr8h (simdSqdmulh8h bVec zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bVec (dup8x16 0xf301#16)) zVec) v19) 1)
    simdZip1_2d (simdAdd8h t a) (simdSub8h a t) = vecStage4 u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩ ∧
    simdZip2_2d (simdAdd8h t a) (simdSub8h a t) = vecStage4 u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩ := by
  subst hv15 hv19
  have hf0 : (⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b, by omega⟩ := by ext; dsimp only; omega
  have hf1 : (⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b + 1, by omega⟩ := by ext; dsimp only; omega
  have hp := (nttLayer4_neon_eq hb (u ⟨2 * b, by omega⟩) (u ⟨2 * b + 1, by omega⟩)).trans (vecStage4_pair_eq u hb)
  dsimp only; rw [hf0, hf1, simdZip1_2d_eq_ins64]
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

private theorem stage2_step_pair_eq (u : Fin 32 → BitVec 128) {b : Nat} (hb : b < 16)
    {v2 v6 v19 : BitVec 128} (hv2 : v2 = dup8x16 0xf301#16)
    (hv6 : v6 = 0x07060706030203020504050401000100#128) (hv19 : v19 = dup8x16 0x0d01#16) :
    let vLo := u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩
    let vHi := u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩
    let zVec := simdTbl16b ((word64OfBytesLE ((zetaAtom.bytes.drop (128 + 8 * b)).take 8) 0).zeroExtend 128) v6
    let a := simdTrn1_4s vLo vHi; let bVec := simdTrn2_4s vLo vHi
    let t := simdSub8h (simdSshr8h (simdSqdmulh8h bVec zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h bVec v2) zVec) v19) 1)
    simdTrn1_4s (simdAdd8h t a) (simdSub8h a t) = vecStage2 u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩ ∧
    simdTrn2_4s (simdAdd8h t a) (simdSub8h a t) = vecStage2 u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩ := by
  subst hv2 hv6 hv19
  have hf0 : (⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b, by omega⟩ := by ext; dsimp only; omega
  have hf1 : (⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * b + 1, by omega⟩ := by ext; dsimp only; omega
  have hp := (nttLayer2_neon_eq hb (u ⟨2 * b, by omega⟩) (u ⟨2 * b + 1, by omega⟩)).trans (vecStage2_pair_eq u hb)
  dsimp only; rw [hf0, hf1]
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

private theorem vecPolyNttBinom_cbd2_eq (bs : List (BitVec 8)) :
    vecBarrett (vecStage2 (vecStage4 (vecBinomAfter8 (PolyVec128 (neonCbd2Poly16 bs))))) =
      PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 bs)) := by
  have hsize : (neonCbd2Poly16 bs).size = 256 := by simp [neonCbd2Poly16]
  change vecPolyNttBinom (PolyVec128 (neonCbd2Poly16 bs)) = _
  rw [← polyVec128_vec128ToPoly16 (vecPolyNttBinom (PolyVec128 (neonCbd2Poly16 bs))), vecPolyNttBinom_eq hsize]

private theorem zeta_bytes_len : zetaAtom.bytes.length = 256 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private theorem len_zeta_slice4 {b : Nat} (hb : b < 16) : ((zetaAtom.bytes.drop (64 + 4 * b)).take 4).length = 4 := by
  simp [zeta_bytes_len]; omega

private theorem len_zeta_slice2 {b : Nat} (hb : b < 16) : ((zetaAtom.bytes.drop (128 + 8 * b)).take 8).length = 8 := by
  simp [zeta_bytes_len]; omega

private theorem dup_zeta4 (pl : LinkPlacement) {b : Nat} (hb : b < 16) :
    Encaps1LoadedCtx pl ⊢ Encaps1LoadedCtx pl ∗
      ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (64 + 4 * b)) .discarded ((zetaAtom.bytes.drop (64 + 4 * b)).take 4) :=
  dup_ctx_roData (ctx_zeta_slice pl (64 + 4 * b) 4 (by omega))

private theorem dup_zeta2 (pl : LinkPlacement) {b : Nat} (hb : b < 16) :
    Encaps1LoadedCtx pl ⊢ Encaps1LoadedCtx pl ∗
      ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * b)) .discarded ((zetaAtom.bytes.drop (128 + 8 * b)).take 8) :=
  dup_ctx_roData (ctx_zeta_slice pl (128 + 8 * b) 8 (by omega))

private theorem parent_len_ser : encapsulate1SerializedAtom.bytes.length = 31732 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private inductive VerifyBsR1 where
  | err
  | ok (bs : List (BitVec 8))

private noncomputable def fastVerifyNoRelR1 :
    AtomSep.ObjLink.CodeWordTree → Nat → List (BitVec 8) → VerifyBsR1 :=
  @AtomSep.ObjLink.CodeWordTree.rec (fun _ => Nat → List (BitVec 8) → VerifyBsR1)
    (fun span bs => @Bool.rec (fun _ => VerifyBsR1) .err (.ok bs) (Nat.beq span 0))
    (fun w? span bs =>
      @Bool.rec (fun _ => VerifyBsR1) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsR1) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsR1) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsR1) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsR1) .err
                (fun b3 bs' _ =>
                  @Option.rec (BitVec 32) (fun _ => VerifyBsR1) .err
                    (fun w =>
                      @Bool.rec (fun _ => VerifyBsR1) .err (.ok bs')
                        (Nat.beq
                          (Nat.add b0.toFin.val
                            (Nat.mul 256 (Nat.add b1.toFin.val
                              (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
                          w.toFin.val))
                    w?) bs3) bs2) bs1) bs)
        (Nat.beq span 1))
    (fun w span bs =>
      @Bool.rec (fun _ => VerifyBsR1) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsR1) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsR1) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsR1) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsR1) .err
                (fun b3 bs' _ =>
                  @Bool.rec (fun _ => VerifyBsR1) .err (.ok bs')
                    (Nat.beq
                      (Nat.add b0.toFin.val
                        (Nat.mul 256 (Nat.add b1.toFin.val
                          (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
                      w.toFin.val)) bs3) bs2) bs1) bs)
        (Nat.beq span 1))
    (fun half _ _ ihl ihr span bs =>
      @Bool.rec (fun _ => VerifyBsR1) .err
        (@VerifyBsR1.rec (fun _ => VerifyBsR1) .err (fun bs1 => ihr (Nat.sub span half) bs1) (ihl half bs))
        (Nat.ble half span))

private theorem shift8_or_eq_add_r1 (a b : Nat) (hb : b < 256) :
    a <<< 8 ||| b = a * 256 + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show a * 256 + b = 2 ^ 8 * a + b by omega,
      Nat.testBit_two_pow_mul_add a (show b < 2 ^ 8 by omega) i]
  by_cases hi : i < 8
  · simp [hi, show ¬(i ≥ 8) by omega]
  · have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega)
    simp [hi, show i ≥ 8 by omega, hb0]

private theorem fastWordEq_r1 (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add_r1 _ _ b2.isLt, shift8_or_eq_add_r1 _ _ b1.isLt, shift8_or_eq_add_r1 _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private theorem fastVerifyNoRelR1_sound :
    ∀ (t : AtomSep.ObjLink.CodeWordTree) (span off : Nat) (bs bs' : List (BitVec 8)),
      fastVerifyNoRelR1 t span bs = .ok bs' →
      AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch t span off bs [] = some (bs', [])
  | .empty, 0, _, _, _, h => by cases h; rfl
  | .empty, _ + 1, _, _, _, h => by cases h
  | .leaf _, 0, _, _, _, h => by cases h
  | .leaf _, _ + 2, _, _, _, h => by cases h
  | .leaf w?, 1, off, bs, bs', h => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> try (cases h)
    cases w? with
    | none => cases h
    | some w =>
      change @Bool.rec (fun _ => VerifyBsR1) .err (.ok rest) (Nat.beq _ w.toFin.val) = .ok bs' at h
      rw [fastWordEq_r1] at h
      cases hq : ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [hq] at h
      subst h
      unfold AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.dropRelocsLtFor AtomSep.ObjLink.noRelocAtHeadFor
      simp [hq]
  | .relocLeaf _, 0, _, _, _, h => by cases h
  | .relocLeaf _, _ + 2, _, _, _, h => by cases h
  | .relocLeaf w, 1, _, bs, bs', h => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> try (cases h)
    change @Bool.rec (fun _ => VerifyBsR1) .err (.ok rest) (Nat.beq _ w.toFin.val) = .ok bs' at h
    rw [fastWordEq_r1] at h
    cases hq : ((b3 ++ b2 ++ b1 ++ b0) == w) <;> simp [hq] at h
    subst h
    unfold AtomSep.ObjLink.verifyCodeWordTreeFor
    simp [hq]
  | .branch half l r, span, off, bs, bs', h => by
    change @Bool.rec (fun _ => VerifyBsR1) .err
      (@VerifyBsR1.rec (fun _ => VerifyBsR1) .err (fun bs1 => fastVerifyNoRelR1 r (Nat.sub span half) bs1)
        (fastVerifyNoRelR1 l half bs)) (Nat.ble half span) = .ok bs' at h
    cases hle : Nat.ble half span
    · rw [hle] at h; cases h
    · rw [hle] at h
      have hle' : half ≤ span := Nat.ble_eq.mp hle
      cases hl : fastVerifyNoRelR1 l half bs with
      | err => rw [hl] at h; cases h
      | ok bs1 =>
        rw [hl] at h
        unfold AtomSep.ObjLink.verifyCodeWordTreeFor
        simp only [hle', ↓reduceIte, fastVerifyNoRelR1_sound l half off bs bs1 hl]
        exact fastVerifyNoRelR1_sound r (span - half) (off + 4 * half) bs1 bs' h

private theorem fastVerifyNoRelR1Valid_sound
    (tree : AtomSep.ObjLink.CodeWordTree) (atom : AtomSep.ObjLink.CodeAtom) (nWords : Nat)
    (halign : (Nat.max atom.align 4 % 4 == 0) = true)
    (hnorel : atom.relocs = [])
    (h : (@VerifyBsR1.rec (fun _ => Bool) false (fun _ => true)
           (fastVerifyNoRelR1 tree nWords atom.bytes)) = true) :
    tree.Valid atom nWords = true := by
  unfold AtomSep.ObjLink.CodeWordTree.Valid AtomSep.ObjLink.CodeWordTree.ValidFor
  change ((Nat.max atom.align 4 % 4 == 0 &&
      AtomSep.ObjLink.relocsSortedFromFor AtomSep.ObjLink.arm64RelocArch 0 atom.relocs &&
      (AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch tree nWords 0
        atom.bytes atom.relocs).isSome) = true)
  cases hv : fastVerifyNoRelR1 tree nWords atom.bytes with
  | err => rw [hv] at h; cases h
  | ok bs' =>
    rw [hnorel, fastVerifyNoRelR1_sound tree nWords 0 atom.bytes bs' hv]
    simp_all [AtomSep.ObjLink.relocsSortedFromFor]

local elab "#derive_wtree_norel_r1" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let (words, rawWords, tExpr, nWords) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do
      Lean.Meta.MetaM.run' do
        let some res ← AtomSep.SymExecImpl.computeAtomWordTreeFromAtom? atomExpr (minWords := 1)
          | throwError "failed to compute CodeWordTree for `{atomDeclName}`"
        return res
  let env ← Lean.getEnv
  let curNs ← Lean.getCurrNamespace
  let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
  let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
  let defName := Lean.mkPrivateName env (baseFull.appendAfter "_wtree")
  let okName := Lean.mkPrivateName env (baseFull.appendAfter "_wtree_ok")
  let validCall := Lean.mkApp3 (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree.Valid)
    (Lean.mkConst defName) atomExpr (Lean.mkNatLit nWords)
  let okTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one])
    (Lean.mkConst ``Bool) validCall (Lean.mkConst ``Bool.true)
  let okPrf := Lean.mkAppN (Lean.mkConst ``fastVerifyNoRelR1Valid_sound)
    #[Lean.mkConst defName, atomExpr, Lean.mkNatLit nWords,
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true),
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
        (Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``AtomSep.ObjLink.RelocSite))
        (Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) (Lean.mkConst ``AtomSep.ObjLink.RelocSite)),
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
  Lean.Elab.Command.liftCoreM do
    Lean.withExporting (isExporting := false) do
      Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx defName []
        (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree) tExpr (.regular 0) .safe [defName]))
      Lean.enableRealizationsForConst defName
      Lean.Meta.MetaM.run' (Lean.Meta.check okTy)
      Lean.addDecl (.thmDecl { name := okName, levelParams := [], type := okTy, value := okPrf })
      Lean.enableRealizationsForConst okName
      AtomSep.registerCodeWordTreeDecl {
        atomName := atomDeclName
        treeDef := defName
        treeOk := okName
        nWords := nWords
        isPublic := false
      }
    AtomSep.atomWordTreeDataCache.modify fun m => m.insert atomDeclName (some (words, tExpr, nWords))
    AtomSep.SymExecImpl.atomRawWordsCache.modify fun m => m.insert atomDeclName (some rawWords)

private def subStage4R1 : CodeAtom := subAtom 291
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4898 0x060)
private def subStage2SetupR1 : CodeAtom := subAtom 292
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x48f8 0x00c)
private def subStage2R1 : CodeAtom := subAtom 293
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4904 0x058)
private def subBarrettR1 : CodeAtom := subAtom 294
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x495c 0x29c)
private def subOuterBrR1 : CodeAtom := subAtom 295
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4bf8 0x004)

#derive_wtree_norel_r1 subStage4R1
#derive_wtree_norel_r1 subStage2SetupR1
#derive_wtree_norel_r1 subStage2R1
#derive_wtree_norel_r1 subBarrettR1
#derive_wtree_norel_r1 subOuterBrR1

private noncomputable def fastMatchAllR1 : List (List (BitVec 8)) → List (BitVec 8) → Bool
  | [], _ => true
  | s :: ss, rest =>
    match AtomSep.Process.fastMatchBytes s rest with
    | none => false
    | some rem => fastMatchAllR1 ss rem

private theorem fastMatchAllR1_sound :
    ∀ (ss : List (List (BitVec 8))) (rest : List (BitVec 8)),
      fastMatchAllR1 ss rest = true → ∃ tail, rest = ss.flatten ++ tail
  | [], rest, _ => ⟨rest, rfl⟩
  | s :: ss, rest, h => by
    unfold fastMatchAllR1 at h
    cases hm : AtomSep.Process.fastMatchBytes s rest with
    | none => rw [hm] at h; cases h
    | some rem =>
      rw [hm] at h
      have hs := AtomSep.Process.fastMatchBytes_sound s hm
      rcases fastMatchAllR1_sound ss rem h with ⟨tail, ht⟩
      exact ⟨tail, by rw [hs, ht, List.flatten_cons, List.append_assoc]⟩

private theorem r1_all_slices :
    subStage4R1.bytes = (encapsulate1SerializedAtom.bytes.drop 0x4898).take 0x060 ∧
    subStage2SetupR1.bytes = (encapsulate1SerializedAtom.bytes.drop 0x48f8).take 0x00c ∧
    subStage2R1.bytes = (encapsulate1SerializedAtom.bytes.drop 0x4904).take 0x058 ∧
    subBarrettR1.bytes = (encapsulate1SerializedAtom.bytes.drop 0x495c).take 0x29c ∧
    subOuterBrR1.bytes = (encapsulate1SerializedAtom.bytes.drop 0x4bf8).take 0x004 := by
  have hm : fastMatchAllR1
      [subStage4R1.bytes, subStage2SetupR1.bytes, subStage2R1.bytes, subBarrettR1.bytes, subOuterBrR1.bytes]
      (AtomSep.Process.fastDropBytes 0x4898 encapsulate1SerializedAtom.bytes) = true := rfl
  rcases fastMatchAllR1_sound _ _ hm with ⟨tail, htail⟩
  rw [AtomSep.Process.fastDropBytes_eq_drop] at htail
  have step : ∀ {s rest : List (BitVec 8)} {off len : Nat},
      encapsulate1SerializedAtom.bytes.drop off = s ++ rest →
      AtomSep.Process.fastLenBytes s = len →
      s = (encapsulate1SerializedAtom.bytes.drop off).take len ∧
      encapsulate1SerializedAtom.bytes.drop (off + len) = rest := by
    intro s rest off len h hlen
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    refine ⟨by rw [h, ← hlen, List.take_left], ?_⟩
    rw [← List.drop_drop, h, ← hlen, List.drop_left]
  simp only [List.flatten_cons, List.flatten_nil, List.nil_append, List.append_assoc] at htail
  obtain ⟨h0, r0⟩ := step htail (len := 0x060) rfl
  obtain ⟨h1, r1⟩ := step r0 (len := 0x00c) rfl
  obtain ⟨h2, r2⟩ := step r1 (len := 0x058) rfl
  obtain ⟨h3, r3⟩ := step r2 (len := 0x29c) rfl
  obtain ⟨h4, _⟩ := step r3 (len := 0x004) rfl
  exact ⟨h0, h1, h2, h3, h4⟩

private theorem r1_norel_win :
    encapsulate1SerializedAtom.relocs.all (fun r => decide (r.offset < 0x4898 ∨ 0x4bfc ≤ r.offset)) = true := by
  decide

private theorem r1_norel {start len : Nat}
    (hge : 0x4898 ≤ start := by decide) (hle : start + len ≤ 0x4bfc := by decide) :
    encapsulate1SerializedAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp r1_norel_win
  rw [List.all_eq_true]
  intro r hr
  have h := of_decide_eq_true (hwin r hr)
  exact decide_eq_true (by omega)

private theorem cal_stage4R1 (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded subStage4R1 (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x4898#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 291) (start := 0x4898) (len := 0x060) r1_all_slices.1 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) r1_norel)
private theorem cal_stage2SetupR1 (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded subStage2SetupR1 (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x48f8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 292) (start := 0x48f8) (len := 0x00c) r1_all_slices.2.1 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) r1_norel)
private theorem cal_stage2R1 (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded subStage2R1 (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x4904#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 293) (start := 0x4904) (len := 0x058) r1_all_slices.2.2.1 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) r1_norel)
private theorem cal_barrettR1 (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded subBarrettR1 (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x495c#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 294) (start := 0x495c) (len := 0x29c) r1_all_slices.2.2.2.1 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) r1_norel)
private theorem cal_outerBrR1 (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded subOuterBrR1 (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bf8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 295) (start := 0x4bf8) (len := 0x004) r1_all_slices.2.2.2.2 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) r1_norel)

@[expose] def r1Regs (sp zetaAddr outBase x1v x8v x0v x2v x9v x18v : BitVec 64)
    (pst : PState) (fp : BitVec 32) (sr : SimdRegs) : MachineRegs :=
  ⟨x0v, x1v, x2v, 0xfbb2#64, 0xf9be#64, 0x53be#64, 0x997e#64, 0xfd57#64,
   x8v, x9v, 0x19b#64, 0x229b#64, 0x6833#64, 0xf9dd#64, 0xc0dd#64, 0xf301#64,
   0x4ebf#64, outBase, x18v, 0x47fa#64, sp + 0x10d0#64, 0x9257#64,
   0x3f9#64, 0x5ef9#64, 0x2dc#64, 0xd6dc#64, zetaAddr, 0x260#64,
   0x2260#64, sp + 0x4240#64, 0xf9fa#64, sp, pst, fp, sr⟩

private theorem hzr16 (r : MachineRegs) : r.readReg64 (Arm64.Reg.fromZRBits 16#5) = r.x16 := rfl
private theorem hzr18 (r : MachineRegs) : r.readReg64 (Arm64.Reg.gpr 18#5) = r.x18 := rfl
/-! ## 2. Stage 4 (`+0x4898 .. +0x48f8`), Stage 2 (`+0x48f8 .. +0x495c`), & Barrett (`+0x495c .. +0x4bfc`) -/
section LoopsIrred
attribute [local irreducible] Encaps1LoadedCtx cbd2CstSlots vecBinomAfter8 vecStage4 vecStage2 vecBarrett

private theorem step_stage4R1_body {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp outBase x1v x8v x2v x18v : BitVec 64} {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (u : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hv15 : sr0.v15 = 0x03020302030203020100010001000100#128) (hv19 : sr0.v19 = dup8x16 0x0d01#16)
    (hcont : ∀ (x2' : BitVec 64) (pst1 : PState) (fp1 : BitVec 32) (sr1 : SimdRegs),
      sr1.v2 = dup8x16 0xf301#16 → sr1.v15 = sr0.v15 → sr1.v19 = sr0.v19 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + (if b = 15 then 0x48f8#64 else 0x4898#64))
        (Encaps1LoadedCtx pl ∗
          regsOwn (r1Regs sp (pl.atomAddr zetaAtom.id) outBase x1v x8v (BitVec.ofNat 64 (4 * (b + 1))) x2'
            ((outBase + BitVec.ofNat 64 (32 * (b + 1))) + 16#64) x18v pst1 fp1 sr1) ∗
          ptsTo (outBase + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (vecStage4 u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
          ptsTo (outBase + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (vecStage4 u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4898#64)
      (Encaps1LoadedCtx pl ∗
        regsOwn (r1Regs sp (pl.atomAddr zetaAtom.id) outBase x1v x8v (BitVec.ofNat 64 (4 * b)) x2v
          ((outBase + BitVec.ofNat 64 (32 * b)) + 16#64) x18v pst0 fp0 sr0) ∗
        ptsTo (outBase + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
        ptsTo (outBase + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  have hzAddr : pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (64 + 4 * b) =
      (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (4 * b)) + 64#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hp16 : outBase + BitVec.ofNat 64 (32 * b + 16) = (outBase + BitVec.ofNat 64 (32 * b)) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hx0_next : BitVec.ofNat 64 (4 * b) + 4#64 = BitVec.ofNat 64 (4 * (b + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx9_step : ((outBase + BitVec.ofNat 64 (32 * b)) + 16#64) + 32#64 =
      (outBase + BitVec.ofNat 64 (32 * (b + 1))) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hza_bnd : ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (4 * b)) + 64#64).toNat + 4 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega),
        BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  have hzLen := len_zeta_slice4 hb
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_zeta4 pl hb)) ?_
  rw [AtomSep.sepConj_assoc (Encaps1LoadedCtx pl), hzAddr, hp16]
  sponge_with_sub (cal_stage4R1 pl)
  generalize hpa_def : outBase + BitVec.ofNat 64 (32 * b) = pairAddr
  generalize hzOff_def : BitVec.ofNat 64 (4 * b) = zOff at hza_bnd ⊢
  rw [show ptsTo pairAddr .full (leBytes128 (u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) =
        ptsTo (pairAddr + 0#64) .full (leBytes128 (u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) by rw [BitVec.add_zero]]
  rcases sr0 with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, rv15,
    v16, v17, v18, rv19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only [r1Regs] at hv15 hv19 ⊢
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x4898#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x4898#64)).atomAddr subStage4R1.id from rfl]
  invntt_chunk_steps (latch := false) to 0x05c
  simp only [hzr15, show BitVec.truncate 16 0xf301#64 = 0xf301#16 from rfl]
  have ⟨hLo, hHi⟩ := stage4_step_pair_eq u hb hv15 hv19
  rw [hLo, hHi, BitVec.add_zero pairAddr]
  sym_branch hbr <;> (subst hpa_def hzOff_def; simp only [hzr0] at hbr)
  · by_cases hb15 : b = 15
    · subst hb15; exfalso; exact absurd hbr (by decide)
    · simp only [hb15, ↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      conv => arg 2; rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x4898#64)).atomAddr subStage4R1.id + 0#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x4898#64 by change (pl.atomAddr encapsulate1SerializedAtom.id + 0x4898#64) + 0#64 = _; rw [BitVec.add_zero]]
      apply bind_regs_head; intro rbCur hrbCur
      have hrb : rbCur = r1Regs sp (pl.atomAddr zetaAtom.id) outBase x1v x8v (BitVec.ofNat 64 (4 * (b + 1))) rbCur.x2
          ((outBase + BitVec.ofNat 64 (32 * (b + 1))) + 16#64) x18v rbCur.pstate rbCur.fpsr rbCur.simd := by
        rw [hrbCur]; dsimp only [r1Regs]; simp only [bv64_add_def, hx0_next, hx9_step]
      refine Reaches.mono_pre ?_ (hcont rbCur.x2 rbCur.pstate rbCur.fpsr rbCur.simd (by rw [hrbCur]) (by rw [hrbCur]) (by rw [hrbCur]))
      rw [hrb, ← hp16]
      exact Entails.trans (by sep_perm) (AtomSep.sepConj_elim_right (ptsTo ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (4 * b)) + 64#64) .discarded ((zetaAtom.bytes.drop (64 + 4 * b)).take 4)) _)
  · by_cases hb15 : b = 15
    · subst hb15; simp only [↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      conv => arg 2; rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x4898#64)).atomAddr subStage4R1.id + 0x60#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x48f8#64 by change (pl.atomAddr encapsulate1SerializedAtom.id + 0x4898#64) + 0x60#64 = _; rw [BitVec.add_assoc]; rfl]
      apply bind_regs_head; intro rbCur hrbCur
      have hrb : rbCur = r1Regs sp (pl.atomAddr zetaAtom.id) outBase x1v x8v (BitVec.ofNat 64 (4 * (15 + 1))) rbCur.x2
          ((outBase + BitVec.ofNat 64 (32 * (15 + 1))) + 16#64) x18v rbCur.pstate rbCur.fpsr rbCur.simd := by
        rw [hrbCur]; dsimp only [r1Regs]; simp only [bv64_add_def, hx0_next, hx9_step]
      refine Reaches.mono_pre ?_ (hcont rbCur.x2 rbCur.pstate rbCur.fpsr rbCur.simd (by rw [hrbCur]) (by rw [hrbCur]) (by rw [hrbCur]))
      rw [hrb, ← hp16]
      exact Entails.trans (by sep_perm) (AtomSep.sepConj_elim_right (ptsTo ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (4 * 15)) + 64#64) .discarded ((zetaAtom.bytes.drop (64 + 4 * 15)).take 4)) _)
    · exfalso
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hbr (by decide)

private theorem step_stage4R1_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp outBase x1v x8v x18v : BitVec 64} (u : Fin 32 → BitVec 128)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64) :
    ∀ (rem b : Nat) {x2v : BitVec 64} {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
      {R : SepProp} {post : BitVec 64 → SepProp},
      b + rem = 16 → rem > 0 →
      sr0.v15 = 0x03020302030203020100010001000100#128 → sr0.v19 = dup8x16 0x0d01#16 →
      (∀ (x2' : BitVec 64) (pst1 : PState) (fp1 : BitVec 32) (sr1 : SimdRegs),
        sr1.v2 = dup8x16 0xf301#16 → sr1.v19 = dup8x16 0x0d01#16 →
        Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x48f8#64)
          (Encaps1LoadedCtx pl ∗
            regsOwn (r1Regs sp (pl.atomAddr zetaAtom.id) outBase x1v x8v 0x40#64 x2'
              ((outBase + 512#64) + 16#64) x18v pst1 fp1 sr1) ∗
            poly16SplitPairs outBase (vecStage4 u) b rem ∗ R) post) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4898#64)
        (Encaps1LoadedCtx pl ∗
          regsOwn (r1Regs sp (pl.atomAddr zetaAtom.id) outBase x1v x8v (BitVec.ofNat 64 (4 * b)) x2v
            ((outBase + BitVec.ofNat 64 (32 * b)) + 16#64) x18v pst0 fp0 sr0) ∗
          poly16SplitPairs outBase u b rem ∗ R) post := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ _ hgt; omega
  | succ rem ih =>
    intro b x2v pst0 fp0 sr0 R post hsum _ hv15 hv19 hDone
    cases rem with
    | zero =>
      have hb15 : b = 15 := by omega
      subst hb15; dsimp only [poly16SplitPairs]; simp only [AtomSep.sepConj_emp]
      refine Reaches.mono_pre (by sep_perm)
        (step_stage4R1_body (sp := sp) (outBase := outBase) (x1v := x1v) (x8v := x8v) (x18v := x18v)
          (b := 15) (x2v := x2v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := R) u (by decide) hz_bnd hv15 hv19 fun x2' pst1 fp1 sr1 hv2 _ hv19' => ?_)
      simp only [↓reduceIte]
      refine Reaches.mono_pre ?_ (hDone x2' pst1 fp1 sr1 hv2 (hv19'.trans hv19))
      dsimp only [poly16SplitPairs, Nat.reduceMul, Nat.reduceAdd]; simp only [AtomSep.sepConj_emp]; sep_perm
    | succ rem' =>
      have hb : b < 16 := by omega
      have hb_ne15 : b ≠ 15 := by omega
      rw [poly16SplitPairs_succ]
      refine Reaches.mono_pre (by sep_perm)
        (step_stage4R1_body (sp := sp) (outBase := outBase) (x1v := x1v) (x8v := x8v) (x18v := x18v)
          (b := b) (x2v := x2v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := poly16SplitPairs outBase u (b + 1) (rem' + 1) ∗ R)
          u hb hz_bnd hv15 hv19 fun x2' pst1 fp1 sr1 _ hv15' hv19' => ?_)
      simp only [hb_ne15, ↓reduceIte]
      refine Reaches.mono_pre ?_
        (ih (b + 1) (x2v := x2') (pst0 := pst1) (fp0 := fp1) (sr0 := sr1)
          (R := ptsTo (outBase + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (vecStage4 u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
            ptsTo (outBase + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (vecStage4 u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R)
          (by omega) (by omega) (hv15'.trans hv15) (hv19'.trans hv19)
          fun x2'' pst2 fp2 sr2 hv2_2 hv19_2 => ?_)
      · sep_perm
      refine Reaches.mono_pre ?_ (hDone x2'' pst2 fp2 sr2 hv2_2 hv19_2)
      rw [poly16SplitPairs_succ outBase _ b (rem' + 1)]; sep_perm

private theorem step_stage2SetupR1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp outBase x1v x8v x0v x2v x9v x18v : BitVec 64}
    {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : sp.toNat % 16 = 0)
    (hcont : Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4904#64)
      (Encaps1LoadedCtx pl ∗
        regsOwn (r1Regs sp (pl.atomAddr zetaAtom.id) outBase x1v x8v x8v x2v 0#64 x18v pst0 fp0
          { sr0 with v6 := 0x07060706030203020504050401000100#128 }) ∗
        ptsTo (sp + 0x5a0#64) .full libcrux_ml_kem_cst16_off1a0Atom.bytes ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x48f8#64)
      (Encaps1LoadedCtx pl ∗
        regsOwn (r1Regs sp (pl.atomAddr zetaAtom.id) outBase x1v x8v x0v x2v x9v x18v pst0 fp0 sr0) ∗
        ptsTo (sp + 0x5a0#64) .full libcrux_ml_kem_cst16_off1a0Atom.bytes ∗ R) post := by
  rw [cst1a0_bytes_eq]
  sponge_with_sub (cal_stage2SetupR1 pl)
  rcases sr0 with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only [r1Regs]
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x48f8#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x48f8#64)).atomAddr subStage2SetupR1.id from rfl]
  invntt_chunk_steps (latch := false) to 0x00c
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  conv => arg 2; rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x48f8#64)).atomAddr subStage2SetupR1.id + 0x00c#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x4904#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x48f8#64) + 0x00c#64 = _; rw [BitVec.add_assoc]; rfl]
  rw [← cst1a0_bytes_eq]
  refine Reaches.mono_pre (by dsimp only [r1Regs]; sep_perm) hcont

private theorem step_stage2R1_body {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp outBase x1v x8v x2v x18v : BitVec 64} {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (v : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hv2 : sr0.v2 = dup8x16 0xf301#16)
    (hv6 : sr0.v6 = 0x07060706030203020504050401000100#128) (hv19 : sr0.v19 = dup8x16 0x0d01#16)
    (hcont : ∀ (x2' : BitVec 64) (pst1 : PState) (fp1 : BitVec 32) (sr1 : SimdRegs),
      sr1.v2 = sr0.v2 → sr1.v6 = sr0.v6 → sr1.v19 = sr0.v19 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + (if b = 15 then 0x495c#64 else 0x4904#64))
        (Encaps1LoadedCtx pl ∗
          regsOwn (r1Regs sp (pl.atomAddr zetaAtom.id) outBase x1v x8v
            ((outBase + BitVec.ofNat 64 (32 * (b + 1))) + 16#64) x2' (BitVec.ofNat 64 (8 * (b + 1))) x18v pst1 fp1 sr1) ∗
          ptsTo (outBase + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (vecStage2 v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
          ptsTo (outBase + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (vecStage2 v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4904#64)
      (Encaps1LoadedCtx pl ∗
        regsOwn (r1Regs sp (pl.atomAddr zetaAtom.id) outBase x1v x8v
          ((outBase + BitVec.ofNat 64 (32 * b)) + 16#64) x2v (BitVec.ofNat 64 (8 * b)) x18v pst0 fp0 sr0) ∗
        ptsTo (outBase + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
        ptsTo (outBase + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  have hzAddr : pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * b) =
      (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (8 * b)) + 128#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hp16 : outBase + BitVec.ofNat 64 (32 * b + 16) = (outBase + BitVec.ofNat 64 (32 * b)) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hx9_next : BitVec.ofNat 64 (8 * b) + 8#64 = BitVec.ofNat 64 (8 * (b + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx0_step : ((outBase + BitVec.ofNat 64 (32 * b)) + 16#64) + 32#64 =
      (outBase + BitVec.ofNat 64 (32 * (b + 1))) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hza_bnd : ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (8 * b)) + 128#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega),
        BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  have hzLen := len_zeta_slice2 hb
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_zeta2 pl hb)) ?_
  rw [AtomSep.sepConj_assoc (Encaps1LoadedCtx pl), hzAddr, hp16]
  sponge_with_sub (cal_stage2R1 pl)
  generalize hpa_def : outBase + BitVec.ofNat 64 (32 * b) = pairAddr
  generalize hzOff_def : BitVec.ofNat 64 (8 * b) = zOff at hza_bnd ⊢
  rw [show ptsTo pairAddr .full (leBytes128 (v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) =
        ptsTo (pairAddr + 0#64) .full (leBytes128 (v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) by rw [BitVec.add_zero]]
  rcases sr0 with ⟨v0, v1, rv2, v3, v4, v5, rv6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, rv19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only [r1Regs] at hv2 hv6 hv19 ⊢
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x4904#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x4904#64)).atomAddr subStage2R1.id from rfl]
  invntt_chunk_steps (latch := false) to 0x054
  have ⟨hLo, hHi⟩ := stage2_step_pair_eq v hb hv2 hv6 hv19
  rw [hLo, hHi, BitVec.add_zero pairAddr]
  sym_branch hbr <;> (subst hpa_def hzOff_def; simp only [hzr9] at hbr)
  · by_cases hb15 : b = 15
    · subst hb15; exfalso; exact absurd hbr (by decide)
    · simp only [hb15, ↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      conv => arg 2; rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x4904#64)).atomAddr subStage2R1.id + 0#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x4904#64 by change (pl.atomAddr encapsulate1SerializedAtom.id + 0x4904#64) + 0#64 = _; rw [BitVec.add_zero]]
      apply bind_regs_head; intro rbCur hrbCur
      have hrb : rbCur = r1Regs sp (pl.atomAddr zetaAtom.id) outBase x1v x8v ((outBase + BitVec.ofNat 64 (32 * (b + 1))) + 16#64) rbCur.x2
          (BitVec.ofNat 64 (8 * (b + 1))) x18v rbCur.pstate rbCur.fpsr rbCur.simd := by
        rw [hrbCur]; dsimp only [r1Regs]; simp only [bv64_add_def, hx0_step, hx9_next]
      refine Reaches.mono_pre ?_ (hcont rbCur.x2 rbCur.pstate rbCur.fpsr rbCur.simd (by rw [hrbCur]) (by rw [hrbCur]) (by rw [hrbCur]))
      rw [hrb, ← hp16]
      exact Entails.trans (by sep_perm) (AtomSep.sepConj_elim_right (ptsTo ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (8 * b)) + 128#64) .discarded ((zetaAtom.bytes.drop (128 + 8 * b)).take 8)) _)
  · by_cases hb15 : b = 15
    · subst hb15; simp only [↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      conv => arg 2; rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x4904#64)).atomAddr subStage2R1.id + 0x58#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x495c#64 by change (pl.atomAddr encapsulate1SerializedAtom.id + 0x4904#64) + 0x58#64 = _; rw [BitVec.add_assoc]; rfl]
      apply bind_regs_head; intro rbCur hrbCur
      have hrb : rbCur = r1Regs sp (pl.atomAddr zetaAtom.id) outBase x1v x8v ((outBase + BitVec.ofNat 64 (32 * (15 + 1))) + 16#64) rbCur.x2
          (BitVec.ofNat 64 (8 * (15 + 1))) x18v rbCur.pstate rbCur.fpsr rbCur.simd := by
        rw [hrbCur]; dsimp only [r1Regs]; simp only [bv64_add_def, hx0_step, hx9_next]
      refine Reaches.mono_pre ?_ (hcont rbCur.x2 rbCur.pstate rbCur.fpsr rbCur.simd (by rw [hrbCur]) (by rw [hrbCur]) (by rw [hrbCur]))
      rw [hrb, ← hp16]
      exact Entails.trans (by sep_perm) (AtomSep.sepConj_elim_right (ptsTo ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (8 * 15)) + 128#64) .discarded ((zetaAtom.bytes.drop (128 + 8 * 15)).take 8)) _)
    · exfalso
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hbr (by decide)

private theorem step_stage2R1_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp outBase x1v x8v x18v : BitVec 64} (v : Fin 32 → BitVec 128)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64) :
    ∀ (rem b : Nat) {x2v : BitVec 64} {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
      {R : SepProp} {post : BitVec 64 → SepProp},
      b + rem = 16 → rem > 0 →
      sr0.v2 = dup8x16 0xf301#16 → sr0.v6 = 0x07060706030203020504050401000100#128 → sr0.v19 = dup8x16 0x0d01#16 →
      (∀ (x2' : BitVec 64) (pst1 : PState) (fp1 : BitVec 32) (sr1 : SimdRegs),
        Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x495c#64)
          (Encaps1LoadedCtx pl ∗
            regsOwn (r1Regs sp (pl.atomAddr zetaAtom.id) outBase x1v x8v
              ((outBase + 512#64) + 16#64) x2' 0x80#64 x18v pst1 fp1 sr1) ∗
            poly16SplitPairs outBase (vecStage2 v) b rem ∗ R) post) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4904#64)
        (Encaps1LoadedCtx pl ∗
          regsOwn (r1Regs sp (pl.atomAddr zetaAtom.id) outBase x1v x8v
            ((outBase + BitVec.ofNat 64 (32 * b)) + 16#64) x2v (BitVec.ofNat 64 (8 * b)) x18v pst0 fp0 sr0) ∗
          poly16SplitPairs outBase v b rem ∗ R) post := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ _ hgt; omega
  | succ rem ih =>
    intro b x2v pst0 fp0 sr0 R post hsum _ hv2 hv6 hv19 hDone
    cases rem with
    | zero =>
      have hb15 : b = 15 := by omega
      subst hb15; dsimp only [poly16SplitPairs]; simp only [AtomSep.sepConj_emp]
      refine Reaches.mono_pre (by sep_perm)
        (step_stage2R1_body (sp := sp) (outBase := outBase) (x1v := x1v) (x8v := x8v) (x18v := x18v)
          (b := 15) (x2v := x2v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := R) v (by decide) hz_bnd hv2 hv6 hv19 fun x2' pst1 fp1 sr1 _ _ _ => ?_)
      simp only [↓reduceIte]
      refine Reaches.mono_pre ?_ (hDone x2' pst1 fp1 sr1)
      dsimp only [poly16SplitPairs, Nat.reduceMul, Nat.reduceAdd]; simp only [AtomSep.sepConj_emp]; sep_perm
    | succ rem' =>
      have hb : b < 16 := by omega
      have hb_ne15 : b ≠ 15 := by omega
      rw [poly16SplitPairs_succ]
      refine Reaches.mono_pre (by sep_perm)
        (step_stage2R1_body (sp := sp) (outBase := outBase) (x1v := x1v) (x8v := x8v) (x18v := x18v)
          (b := b) (x2v := x2v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := poly16SplitPairs outBase v (b + 1) (rem' + 1) ∗ R)
          v hb hz_bnd hv2 hv6 hv19 fun x2' pst1 fp1 sr1 hv2' hv6' hv19' => ?_)
      simp only [hb_ne15, ↓reduceIte]
      refine Reaches.mono_pre ?_
        (ih (b + 1) (x2v := x2') (pst0 := pst1) (fp0 := fp1) (sr0 := sr1)
          (R := ptsTo (outBase + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (vecStage2 v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
            ptsTo (outBase + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (vecStage2 v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R)
          (by omega) (by omega) (hv2'.trans hv2) (hv6'.trans hv6) (hv19'.trans hv19)
          fun x2'' pst2 fp2 sr2 => ?_)
      · sep_perm
      refine Reaches.mono_pre ?_ (hDone x2'' pst2 fp2 sr2)
      rw [poly16SplitPairs_succ outBase _ b (rem' + 1)]; sep_perm

private theorem step_barrettR1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp outBase x1v x8v x0v x2v x9v x18v : BitVec 64}
    {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (w : Fin 32 → BitVec 128) {R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : ∀ (fp1 : BitVec 32) (sr1 : SimdRegs),
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bf8#64)
        (Encaps1LoadedCtx pl ∗
          regsOwn (r1Regs sp (pl.atomAddr zetaAtom.id) x18v (x1v + 128#64) (x8v + 512#64)
            x0v x2v x9v x18v (subPState x18v 3#64) fp1 sr1) ∗
          polySlots128 outBase .full (vecBarrett w) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x495c#64)
      (Encaps1LoadedCtx pl ∗
        regsOwn (r1Regs sp (pl.atomAddr zetaAtom.id) outBase x1v x8v x0v x2v x9v x18v pst0 fp0 sr0) ∗
        polySlots128 outBase .full w ∗ R) post := by
  sponge_with_sub (cal_barrettR1 pl)
  rcases sr0 with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only [r1Regs, polySlots128, vecSlotsFrom, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_emp]
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x495c#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x495c#64)).atomAddr subBarrettR1.id from rfl]
  invntt_chunk_steps (latch := false) to 0x24
  simp only [hzr16, hzr18, show BitVec.truncate 16 0x4ebf#64 = 0x4ebf#16 from rfl,
    show (0x04000400040004000400040004000400#128 : BitVec 128) = dup8x16 0x0400#16 from rfl,
    show (0xf2fff2fff2fff2fff2fff2fff2fff2ff#128 : BitVec 128) = dup8x16 0xf2ff#16 from rfl]
  fast_raw_steps to 0x29c
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  conv => arg 2; rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x495c#64)).atomAddr subBarrettR1.id + 0x29c#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x4bf8#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x495c#64) + 0x29c#64 = _; rw [BitVec.add_assoc]; rfl]
  apply bind_regs_head; intro rb1 hrb1
  have hrb1_eq : rb1 = r1Regs sp (pl.atomAddr zetaAtom.id) x18v (x1v + 128#64) (x8v + 512#64)
      x0v x2v x9v x18v (subPState x18v 3#64) rb1.fpsr rb1.simd := by rw [hrb1]; dsimp only [r1Regs]
  rw [hrb1_eq]; have hc := hcont rb1.fpsr rb1.simd
  unfold vecBarrett at hc; dsimp only [polySlots128, vecSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hc
  simp only [AtomSep.sepConj_emp, Nat.reduceMod] at hc; refine Reaches.mono_pre ?_ hc
  simp only [simdBarrett_mla_eq, Nat.reduceMod]
  rw [show (0 : Fin 32) = ⟨0, by decide⟩ from rfl, show (1 : Fin 32) = ⟨1, by decide⟩ from rfl,
      show (2 : Fin 32) = ⟨2, by decide⟩ from rfl, show (3 : Fin 32) = ⟨3, by decide⟩ from rfl,
      show (4 : Fin 32) = ⟨4, by decide⟩ from rfl, show (5 : Fin 32) = ⟨5, by decide⟩ from rfl]
  invntt_frame

private theorem step_outer_brR1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp x1v x8v x0v x2v x9v : BitVec 64} {i : Nat} {fp0 : BitVec 32} {sr0 : SimdRegs}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hi : i < 3)
    (hx1 : x1v = (sp + 0x8b0#64) + BitVec.ofNat 64 (128 * (i + 1)))
    (hx8 : x8v = (sp + 0x30d0#64) + BitVec.ofNat 64 (512 * (i + 1)))
    (hcont : ∀ rbEnd : MachineRegs,
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + (if i = 2 then 0x4bfc#64 else 0x3638#64))
        (Encaps1LoadedCtx pl ∗ regsOwn (p2OuterRegs rbEnd pl sp (i + 1)) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bf8#64)
      (Encaps1LoadedCtx pl ∗
        regsOwn (r1Regs sp (pl.atomAddr zetaAtom.id) (BitVec.ofNat 64 (i + 1)) x1v x8v
          x0v x2v x9v (BitVec.ofNat 64 (i + 1)) (subPState (BitVec.ofNat 64 (i + 1)) 3#64) fp0 sr0) ∗ R) post := by
  sponge_with_sub (cal_outerBrR1 pl)
  generalize hx18_def : BitVec.ofNat 64 (i + 1) = x18g
  dsimp only [r1Regs]
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x4bf8#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bf8#64)).atomAddr subOuterBrR1.id from rfl]
  sym_branch hbr <;> subst hx18_def
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [Nat.reduceEqDiff, ↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      conv => arg 2; rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bf8#64)).atomAddr subOuterBrR1.id - 5568#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x3638#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bf8#64) - 5568#64 = _; bv_omega]
      apply bind_regs_head; intro rbEnd hrbEnd
      have hrb : rbEnd = p2OuterRegs rbEnd pl sp 1 := by rw [hrbEnd, hx1, hx8]; rfl
      rw [hrb]; exact Reaches.mono_pre (by sep_perm) (hcont rbEnd)
    · simp only [Nat.reduceEqDiff, ↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      conv => arg 2; rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bf8#64)).atomAddr subOuterBrR1.id - 5568#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x3638#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bf8#64) - 5568#64 = _; bv_omega]
      apply bind_regs_head; intro rbEnd hrbEnd
      have hrb : rbEnd = p2OuterRegs rbEnd pl sp 2 := by rw [hrbEnd, hx1, hx8]; rfl
      rw [hrb]; exact Reaches.mono_pre (by sep_perm) (hcont rbEnd)
    · exfalso; exact absurd hbr (by decide)
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exfalso; exact absurd hbr (by decide)
    · exfalso; exact absurd hbr (by decide)
    · simp only [↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      conv => arg 2; rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bf8#64)).atomAddr subOuterBrR1.id + 4#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x4bfc#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bf8#64) + 4#64 = _; rw [BitVec.add_assoc]; rfl]
      apply bind_regs_head; intro rbEnd hrbEnd
      have hrb : rbEnd = p2OuterRegs rbEnd pl sp 3 := by rw [hrbEnd, hx1, hx8]; rfl
      rw [hrb]; exact Reaches.mono_pre (by sep_perm) (hcont rbEnd)

end LoopsIrred

/-! ## 3. Single Outer Iteration (`+0x3638 -> +0x3638 / +0x4bfc`) & Full Phase 2 (`+0x3280 .. +0x4bfc`) -/

section OuterPhase2

attribute [local irreducible] Encaps1LoadedCtx cbd2CstSlots polySlots128

private theorem step_p2_outer_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (rb : MachineRegs) {sp outBase : BitVec 64}
    {i : Nat} {dqPrf : Dfrac} {prfBs : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (hi : i < 3) (hprf : prfBs.length = 128)
    (hout : outBase = (sp + 0x30c0#64) + BitVec.ofNat 64 (512 * i))
    (hcont : ∀ (rbEnd : MachineRegs) (rOut : Poly16),
      PolyBounded16 1664 rOut → PolyRepresents rOut (polyNtt (samplePolyCbd2 prfBs)) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + (if i = 2 then 0x4bfc#64 else 0x3638#64))
        (Encaps1LoadedCtx pl ∗ regsOwn (p2OuterRegs rbEnd pl sp (i + 1)) ∗
          ptsTo (sp + 0x5a0#64) .full libcrux_ml_kem_cst16_off1a0Atom.bytes ∗
          ptsTo (sp + 0x5b0#64) .full libcrux_ml_kem_cst16_off190Atom.bytes ∗
          ptsToUninit (sp + 0x5c0#64) 0x190 ∗ cbd2CstSlots sp ∗
          ptsTo ((sp + 0x8b0#64) + BitVec.ofNat 64 (128 * i)) dqPrf prfBs ∗
          ptsToUninit (sp + 0x10d0#64) 0x200 ∗
          polySlots128 outBase .full (PolyVec128 rOut) ∗
          ptsToUninit (sp + 0x41f8#64) 8 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x3638#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (p2OuterRegs rb pl sp i) ∗
        ptsTo (sp + 0x5a0#64) .full libcrux_ml_kem_cst16_off1a0Atom.bytes ∗
        ptsTo (sp + 0x5b0#64) .full libcrux_ml_kem_cst16_off190Atom.bytes ∗
        ptsToUninit (sp + 0x5c0#64) 0x190 ∗ cbd2CstSlots sp ∗
        ptsTo ((sp + 0x8b0#64) + BitVec.ofNat 64 (128 * i)) dqPrf prfBs ∗
        ptsToUninit (sp + 0x10d0#64) 0x200 ∗
        ptsToUninit outBase 0x200 ∗ ptsToUninit (sp + 0x41f8#64) 8 ∗ R) post := by
  have hout_shl : ((sp + 12288#64) + 192#64) + (BitVec.ofNat 64 i <<< 9) = outBase := by
    subst hout; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> bv_omega
  have hx8_out : (sp + 0x30d0#64) + BitVec.ofNat 64 (512 * i) = outBase + 16#64 := by
    subst hout; bv_omega
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_ser_p2_cbd2 rb hsp_align hsp_bnd hi hprf fun rbC hrbC => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_p2_ntt8h hsp_align hrbC hout_shl fun rb1 hpres hx0_1 hx9_1 hx17_1 hv15_1 hv19_1 => ?_)
  have hrb1_eq : rb1 = r1Regs sp (pl.atomAddr zetaAtom.id) outBase
      ((sp + 0x8b0#64) + BitVec.ofNat 64 (128 * i)) (outBase + 16#64)
      (BitVec.ofNat 64 (4 * 0)) rb1.x2 ((outBase + BitVec.ofNat 64 (32 * 0)) + 16#64)
      (BitVec.ofNat 64 (i + 1)) rb1.pstate rb1.fpsr rb1.simd := by
    rcases hpres with ⟨hsp1, hx1_1, _, hx3_1, hx4_1, hx5_1, hx6_1, hx7_1, hx8_1, hx10_1,
      hx11_1, hx12_1, hx13_1, hx14_1, hx15_1, hx16_1, hx18_1, hx19_1, hx20_1, hx21_1, hx22_1,
      hx23_1, hx24_1, hx25_1, hx26_1, hx27_1, hx28_1, hx29_1, hx30_1⟩
    rw [hrbC] at *
    dsimp only [p2OuterRegs] at *
    cases rb1; dsimp only [r1Regs, Nat.mul_zero] at *
    simp_all [BitVec.add_zero]
  rw [hrb1_eq, ← poly16SplitPairs_eq_polySlots128 outBase (vecBinomAfter8 (PolyVec128 (neonCbd2Poly16 prfBs)))]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_stage4R1_loop (vecBinomAfter8 (PolyVec128 (neonCbd2Poly16 prfBs))) hpl.zeta_bound
      16 0 rfl (by decide) hv15_1 hv19_1 fun x2_2 pst_2 fp_2 sr_2 hv2_2 hv19_2 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_stage2SetupR1 hsp_align ?_)
  let sr_s2 : SimdRegs := { sr_2 with v6 := 0x07060706030203020504050401000100#128 }
  have hreg_s2 : r1Regs sp (pl.atomAddr zetaAtom.id) outBase ((sp + 0x8b0#64) + BitVec.ofNat 64 (128 * i))
      (outBase + 16#64) (outBase + 16#64) x2_2 0#64 (BitVec.ofNat 64 (i + 1)) pst_2 fp_2 sr_s2 =
    r1Regs sp (pl.atomAddr zetaAtom.id) outBase ((sp + 0x8b0#64) + BitVec.ofNat 64 (128 * i))
      (outBase + 16#64) ((outBase + BitVec.ofNat 64 (32 * 0)) + 16#64) x2_2 (BitVec.ofNat 64 (8 * 0))
      (BitVec.ofNat 64 (i + 1)) pst_2 fp_2 sr_s2 := by
    dsimp only [Nat.mul_zero]; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  change Reaches _ _ (Encaps1LoadedCtx pl ∗ regsOwn (r1Regs sp (pl.atomAddr zetaAtom.id) outBase
    ((sp + 0x8b0#64) + BitVec.ofNat 64 (128 * i)) (outBase + 16#64) (outBase + 16#64) x2_2 0#64
    (BitVec.ofNat 64 (i + 1)) pst_2 fp_2 sr_s2) ∗ _) _
  rw [hreg_s2]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_stage2R1_loop (sr0 := sr_s2) (vecStage4 (vecBinomAfter8 (PolyVec128 (neonCbd2Poly16 prfBs)))) hpl.zeta_bound
      16 0 rfl (by decide) hv2_2 rfl hv19_2 fun x2_3 pst_3 fp_3 sr_3 => ?_)
  rw [poly16SplitPairs_eq_polySlots128 outBase
        (vecStage2 (vecStage4 (vecBinomAfter8 (PolyVec128 (neonCbd2Poly16 prfBs)))))]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_barrettR1 (vecStage2 (vecStage4 (vecBinomAfter8 (PolyVec128 (neonCbd2Poly16 prfBs)))))
      fun fp_4 sr_4 => ?_)
  rw [vecPolyNttBinom_cbd2_eq prfBs]
  have hx1_adv : ((sp + 0x8b0#64) + BitVec.ofNat 64 (128 * i)) + 128#64 =
      (sp + 0x8b0#64) + BitVec.ofNat 64 (128 * (i + 1)) := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> bv_omega
  have hx8_adv : (outBase + 16#64) + 512#64 = (sp + 0x30d0#64) + BitVec.ofNat 64 (512 * (i + 1)) := by
    subst hout; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> bv_omega
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_outer_brR1 hi hx1_adv hx8_adv fun rbEnd => ?_)
  obtain ⟨hbndOut, hrepOut⟩ := binomNtt_cbd2_spec hprf
  exact Reaches.mono_pre (by sep_perm)
    (hcont rbEnd (neonPolyNttBinomial16 (neonCbd2Poly16 prfBs)) hbndOut hrepOut)

/-- Combined Phase 2 (`+0x3280 .. +0x4bfc`): zeroes `ct1` and `rHat`, generates `SHAKE-256` PRF
blocks for nonces `0..2`, samples `r[0..2]` via NEON `cbd2`, transforms them via binomial NEON
`NTT` into `r0, r1, r2` (`PolyBounded16 1664`), and leaves the stack layout ready for Phase 3. -/
theorem step_ser_phase2_rhat {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat} {dqCoins : Dfrac}
    {coins : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64) (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x4240#64) (hcoins : coins.length = 32)
    (hcont : ∀ (rb' : MachineRegs) (r0 r1 r2 : Poly16),
      let rHat := (sampleVecCbd2 3 coins 0).map polyNtt
      rb'.sp = sp → rb'.x26 = pl.atomAddr zetaAtom.id → rb'.x29 = sp + 0x4240#64 →
      (PolyBounded16 1664 r0 ∧ PolyBounded16 1664 r1 ∧ PolyBounded16 1664 r2) →
      (PolyRepresents r0 (rHat.getD 0 zeroPoly) ∧
       PolyRepresents r1 (rHat.getD 1 zeroPoly) ∧
       PolyRepresents r2 (rHat.getD 2 zeroPoly)) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bfc#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp remCap ∗
          ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
          ptsToUninit (sp + 0x8b0#64) 0xa20 ∗
          ptsTo (sp + 0x1ab0#64) dqCoins coins ∗
          ptsToUninit (sp + 0x2cd0#64) 0x3c0 ∗
          ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
          polySlots128 (sp + 0x30c0#64) .full (PolyVec128 r0) ∗
          polySlots128 (sp + 0x32c0#64) .full (PolyVec128 r1) ∗
          polySlots128 (sp + 0x34c0#64) .full (PolyVec128 r2) ∗
          ptsToUninit (sp + 0x36c0#64) 0xb40 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x3280#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x500#64) 0xdd0 ∗ ptsTo (sp + 0x1ab0#64) dqCoins coins ∗
        ptsToUninit (sp + 0x2cd0#64) 0x1530 ∗ R) post := by
  have hprf0_len : (shake256List 128 (coins ++ [0#8])).length = 128 := shake256List_length 128 _
  have hprf1_len : (shake256List 128 (coins ++ [1#8])).length = 128 := shake256List_length 128 _
  have hprf2_len : (shake256List 128 (coins ++ [2#8])).length = 128 := shake256List_length 128 _
  have ⟨hs0, hs1, hs2⟩ := sampleVecCbd2_sHat_getD hcoins
  rw [show (0xdd0 : Nat) = 0xa0 + 0xd30 from rfl, sp_uninit_split sp 0x500 0xa0 0xd30]
  simp only [Nat.reduceAdd]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_ser_p2_setup hpl hk rb hsp_align hsp_bnd hcap hrb_sp hrb_x29 hcoins fun rbS0 => ?_)
  have hp0_addr : sp + 0x8b0#64 = (sp + 0x8b0#64) + BitVec.ofNat 64 (128 * 0) := by simp [BitVec.add_zero]
  rw [hp0_addr]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_p2_outer_iter hpl rbS0 (outBase := sp + 0x30c0#64) (i := 0) (dqPrf := .full)
      hsp_align hsp_bnd (by decide) hprf0_len (by simp [BitVec.add_zero])
      fun rbS1 r0 hr0_b hr0_r => ?_)
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  rw [← hp0_addr]
  have hp1_addr : sp + 0x930#64 = (sp + 0x8b0#64) + BitVec.ofNat 64 (128 * 1) := by bv_omega
  rw [hp1_addr]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_p2_outer_iter hpl rbS1 (outBase := sp + 0x32c0#64) (i := 1) (dqPrf := .full)
      hsp_align hsp_bnd (by decide) hprf1_len (by bv_omega)
      fun rbS2 r1 hr1_b hr1_r => ?_)
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  rw [← hp1_addr]
  have hp2_addr : sp + 0x9b0#64 = (sp + 0x8b0#64) + BitVec.ofNat 64 (128 * 2) := by bv_omega
  rw [hp2_addr]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_p2_outer_iter hpl rbS2 (outBase := sp + 0x34c0#64) (i := 2) (dqPrf := .full)
      hsp_align hsp_bnd (by decide) hprf2_len (by bv_omega)
      fun rbS3 r2 hr2_b hr2_r => ?_)
  simp only [↓reduceIte]
  rw [← hp2_addr]
  have hc1a0_len : libcrux_ml_kem_cst16_off1a0Atom.bytes.length = 16 := rfl
  have hc190_len : libcrux_ml_kem_cst16_off190Atom.bytes.length = 16 := rfl
  refine forget_ptsTo_at (addr := sp + 0x5a0#64) (bs := libcrux_ml_kem_cst16_off1a0Atom.bytes) ?_
  refine forget_ptsTo_at (addr := sp + 0x5b0#64) (bs := libcrux_ml_kem_cst16_off190Atom.bytes) ?_
  refine forget_ptsTo_at (addr := sp + 0x8b0#64) (bs := shake256List 128 (coins ++ [0#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x930#64) (bs := shake256List 128 (coins ++ [1#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x9b0#64) (bs := shake256List 128 (coins ++ [2#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x2cd0#64) (bs := List.replicate 960 0#8) ?_
  rw [hc1a0_len, hc190_len, hprf0_len, hprf1_len, hprf2_len, List.length_replicate]
  refine rw_sep_at (sp_uninit_split sp 0x500 0xa0 16).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x500 0xb0 16).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x500 0xc0 0x190).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x8b0 128 128).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x8b0 256 128).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x8b0 384 0x6a0).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x8b0 0x820 0x200).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x36c0 0xb38 8).symm ?_
  have hr0_r' : PolyRepresents r0 (((sampleVecCbd2 3 coins 0).map polyNtt).getD 0 zeroPoly) := by rw [hs0]; exact hr0_r
  have hr1_r' : PolyRepresents r1 (((sampleVecCbd2 3 coins 0).map polyNtt).getD 1 zeroPoly) := by rw [hs1]; exact hr1_r
  have hr2_r' : PolyRepresents r2 (((sampleVecCbd2 3 coins 0).map polyNtt).getD 2 zeroPoly) := by rw [hs2]; exact hr2_r
  exact Reaches.mono_pre (by sep_cancel)
    (hcont (p2OuterRegs rbS3 pl sp 3) r0 r1 r2 rfl rfl rfl ⟨hr0_b, hr1_b, hr2_b⟩ ⟨hr0_r', hr1_r', hr2_r'⟩)

end OuterPhase2

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR1
