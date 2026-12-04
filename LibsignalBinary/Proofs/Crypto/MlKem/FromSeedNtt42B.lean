/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42BS -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps

/-!
# `eHat` Forward Binomial NTT Stage 4, Stage 2, & Barrett (`FromSeedNtt42B`)

Proves `step_ntt42BE` (`+0x626c .. +0x65cc`) for `eHat` in `generate_keypair_compressed` and
exports both `step_ntt42BS` (`FromSeedNtt42BS`) and `step_ntt42BE` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42B

open Arm64 (PState leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (Entails SepProp MachineRegs SimdRegs Reaches ptsTo regsOwn subPState)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (generateKeypairAtom zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  generateKeypairAtom_len bind_regs
  reaches_enter_named_subAtom reaches_exit_named_subAtom
  poly32Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (
  vecStage4 vecStage2 vecBarrett simdBarrett_mla_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase (cbdCstNtt)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase (ELoopInv rzr15)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42BS (
  poly16SplitPairs poly16SplitPairs_eq_poly32 ptsTo_pair128_eq dup_zeta_slice
  len_zeta_slice4 len_zeta_slice2 bne_0x40_true_of_lt bne_0x80_true_of_lt
  pair_align_bnd stage4_step_pair_eq stage2_step_pair_eq bv64_add_def
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsTac)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttStep (
  outPoly32Slots outPoly32Slots_eq_poly32 fromseedNttStepsTac
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)

/-! ## 1. `eHat` Sub-Atoms (`+0x626c .. +0x65cc`) -/

def subStage4E : CodeAtom :=
  subAtom 99241
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
      0x626c 0x060)

def subStage2SetupE : CodeAtom :=
  subAtom 99242
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
      0x62cc 0x00c)

def subStage2E : CodeAtom :=
  subAtom 99243
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
      0x62d8 0x058)

def subBarrettE : CodeAtom :=
  subAtom 99244
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
      0x6330 0x29c)

@[expose] def eRegs (rb0 : MachineRegs) (sp zetaAddr x2v x9v x18v : BitVec 64)
    (pst : PState) (fp : BitVec 32) (sr : SimdRegs) : MachineRegs :=
  ⟨rb0.x0, rb0.x1, x2v, 0xfbb2#64, 0xf9be#64, 0x53be#64, 0x997e#64, 0xfd57#64,
   rb0.x8, x9v, 0x019b#64, 0x229b#64, 0x6833#64, 0xf9dd#64, 0xc0dd#64, 0xf301#64,
   0x4ebf#64, rb0.x17, x18v, 0x47fa#64, sp + 0x2730#64, 0x9257#64, zetaAddr,
   0x03f9#64, 0x5ef9#64, 0x02dc#64, 0xd6dc#64, 0x0260#64, 0x2260#64, sp + 0x7550#64,
   0xf9fa#64, sp, pst, fp, sr⟩

private theorem readReg64_gpr_9 (rb : MachineRegs) : rb.readReg64 (Arm64.Reg.gpr 9#5) = rb.x9 := rfl
private theorem readReg64_gpr_18 (rb : MachineRegs) : rb.readReg64 (Arm64.Reg.gpr 18#5) = rb.x18 := rfl

/-! ## 2. `eHat` Stage 4 (`+0x626c .. +0x62cc`) -/

private theorem step_stage4E_body {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr x2v : BitVec 64}
    {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (u : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (_hsp16 : sp.toNat % 16 = 0) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hv6 : sr0.v6 = 0x03020302030203020100010001000100#128)
    (hv17 : sr0.v17 = dup8x16 0x0d01#16)
    (hNext : ∀ (x2' : BitVec 64) (fp1 : BitVec 32) (sr1 : SimdRegs),
      sr1.v0 = dup8x16 0xf301#16 → sr1.v6 = sr0.v6 → sr1.v17 = sr0.v17 →
      Reaches onExit (pl'.atomAddr subStage4E.id + 0x05c#64)
        (CodeAtomLoaded subStage4E pl' ∗
         regsOwn (eRegs rb0 sp (pl.atomAddr zetaAtom.id) x2'
           ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
           (BitVec.ofNat 64 (4 * (b + 1)))
           (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) fp1 sr1) ∗
         RODataAtomLoaded zetaAtom pl ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
           (leBytes128 (vecStage4 u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
           (leBytes128 (vecStage4 u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subStage4E.id + 0#64)
      (CodeAtomLoaded subStage4E pl' ∗
       regsOwn (eRegs rb0 sp (pl.atomAddr zetaAtom.id) x2v
         ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64)
         (BitVec.ofNat 64 (4 * b)) pst0 fp0 sr0) ∗
       RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
         (leBytes128 (u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
         (leBytes128 (u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  have hzSub : (64 + 4 * b) + 4 ≤ 256 := by omega
  have hzAddr : pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (64 + 4 * b) =
      (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (4 * b)) + 64#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hp16 : outPtr + BitVec.ofNat 64 (32 * b + 16) = (outPtr + BitVec.ofNat 64 (32 * b)) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hx18_next : BitVec.ofNat 64 (4 * b) + 4#64 = BitVec.ofNat 64 (4 * (b + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx9_step : ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) + 32#64 =
      (outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hzLen := len_zeta_slice4 hb
  refine Reaches.mono_pre
    (Carbon.sepConj_mono_right (CodeAtomLoaded subStage4E pl')
      (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_left _ (dup_zeta_slice hzSub)))) ?_
  rw [Carbon.sepConj_assoc (RODataAtomLoaded zetaAtom pl),
      hzAddr, hp16, ← Carbon.sepConj_assoc (ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) _ _),
      ptsTo_pair128_eq]
  have ⟨hpa_align, hpa_bnd⟩ := pair_align_bnd hb hout16 hout_bnd
  have hza_bnd : ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (4 * b)) + 64#64).toNat + 4 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by
          rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
          simp [BitVec.toNat_ofNat]; omega)]
    rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  generalize hpa_def : outPtr + BitVec.ofNat 64 (32 * b) = pairAddr at hpa_align hpa_bnd ⊢
  generalize hzOff_def : BitVec.ofNat 64 (4 * b) = zOff at hza_bnd ⊢
  rcases sr0 with ⟨v0, v1, v2, v3, v4, v5, rv6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, rv17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only [eRegs] at hv6 hv17 ⊢
  rw [show ∀ a d : BitVec 64, (a + d) + 64#64 = Add.add a d + 64#64 from fun _ _ => rfl]
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x05c
  rw [show ∀ a d : BitVec 64, Add.add a d + 64#64 = (a + d) + 64#64 from fun _ _ => rfl]
  subst hpa_def hzOff_def
  simp only [rzr15, readReg64_gpr_18, show BitVec.truncate 16 0xf301#64 = 0xf301#16 from rfl]
  have ⟨hLo, hHi⟩ := stage4_step_pair_eq u hb hv6 hv17
  apply bind_regs; intro rbCur hrbCur
  have hrb : rbCur = eRegs rb0 sp (pl.atomAddr zetaAtom.id) rbCur.x2
      ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
      (BitVec.ofNat 64 (4 * (b + 1)))
      (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) rbCur.fpsr rbCur.simd := by
    rw [hrbCur]; dsimp only [eRegs]; simp only [bv64_add_def, hx18_next, hx9_step]
  have hv0' : rbCur.simd.v0 = dup8x16 0xf301#16 := by rw [hrbCur]
  have hv6' : rbCur.simd.v6 = rv6 := by rw [hrbCur]
  have hv17' : rbCur.simd.v17 = rv17 := by rw [hrbCur]
  refine Reaches.mono_pre ?_ (hNext rbCur.x2 rbCur.fpsr rbCur.simd hv0' hv6' hv17')
  rw [hrb, hLo, hHi, ← ptsTo_pair128_eq, ← hp16]
  refine Entails.trans ?_ (Carbon.sepConj_elim_right
    (ptsTo ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (4 * b)) + 64#64) .discarded
      ((zetaAtom.bytes.drop (64 + 4 * b)).take 4)) _)
  sep_perm

private theorem step_stage4E_loop {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr : BitVec 64} (u : Fin 32 → BitVec 128)
    (hsp16 : sp.toNat % 16 = 0) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64) :
    ∀ (rem b : Nat) {x2v : BitVec 64} {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
      {R : SepProp} {post : BitVec 64 → SepProp},
      b + rem = 16 → rem > 0 →
      sr0.v6 = 0x03020302030203020100010001000100#128 →
      sr0.v17 = dup8x16 0x0d01#16 →
      (∀ (x2' : BitVec 64) (pst' : PState) (fp1 : BitVec 32) (sr1 : SimdRegs),
        sr1.v0 = dup8x16 0xf301#16 → sr1.v17 = dup8x16 0x0d01#16 →
        Reaches onExit (pl'.atomAddr subStage4E.id + 0x060#64)
          (CodeAtomLoaded subStage4E pl' ∗
           regsOwn (eRegs rb0 sp (pl.atomAddr zetaAtom.id) x2'
             ((outPtr + 512#64) + 16#64) 0x40#64 pst' fp1 sr1) ∗
           RODataAtomLoaded zetaAtom pl ∗
           poly16SplitPairs outPtr (vecStage4 u) b rem ∗ R) post) →
      Reaches onExit (pl'.atomAddr subStage4E.id + 0#64)
        (CodeAtomLoaded subStage4E pl' ∗
         regsOwn (eRegs rb0 sp (pl.atomAddr zetaAtom.id) x2v
           ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64)
           (BitVec.ofNat 64 (4 * b)) pst0 fp0 sr0) ∗
         RODataAtomLoaded zetaAtom pl ∗
         poly16SplitPairs outPtr u b rem ∗ R) post := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ _ hgt; omega
  | succ rem ih =>
    intro b x2v pst0 fp0 sr0 R post hsum _ hv6 hv17 hDone
    cases rem with
    | zero =>
      have hb15 : b = 15 := by omega
      subst hb15; dsimp only [poly16SplitPairs]; simp only [Carbon.sepConj_emp]
      refine Reaches.mono_pre (by sep_perm)
        (step_stage4E_body rb0 u (b := 15) (x2v := x2v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := R) (by decide) hsp16 hout16 hz_bnd hout_bnd hv6 hv17 fun x2' fp1 sr1 hv0 _ hv17' => ?_)
      dsimp only [eRegs]; sym_branch _hbr
      refine Reaches.mono_pre ?_ (hDone x2' (subPState 0x40#64 0x40#64) fp1 sr1 hv0 (hv17'.trans hv17))
      dsimp only [eRegs, poly16SplitPairs]; simp only [Carbon.sepConj_emp]; sep_perm
    | succ rem' =>
      have hb : b < 16 := by omega
      have hlt16 : b + 1 < 16 := by omega
      refine Reaches.mono_pre ?_
        (step_stage4E_body rb0 u (b := b) (x2v := x2v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := poly16SplitPairs outPtr u (b + 1) (rem' + 1) ∗ R)
          hb hsp16 hout16 hz_bnd hout_bnd hv6 hv17 fun x2' fp1 sr1 _ hv6' hv17' => ?_)
      · dsimp only [poly16SplitPairs]; sep_perm
      cases sr1; dsimp only [eRegs]; sym_branch hbr
      · refine Reaches.mono_pre ?_
          (ih (b + 1) (x2v := x2') (pst0 := subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64)
            (fp0 := fp1)
            (R := ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
                (leBytes128 (vecStage4 u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
              ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
                (leBytes128 (vecStage4 u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R)
            (by omega) (by omega) (hv6'.trans hv6) (hv17'.trans hv17) fun x2'' pst'' fp2 sr2 hv0_2 hv17_2 => ?_)
        · dsimp only [eRegs]; sep_perm
        refine Reaches.mono_pre ?_ (hDone x2'' pst'' fp2 sr2 hv0_2 hv17_2)
        dsimp only [poly16SplitPairs]; sep_perm
      · rw [bne_0x40_true_of_lt hlt16] at hbr; cases hbr

/-! ## 3. `eHat` Stage 2 Setup (`+0x62cc .. +0x62d8`) & Loop (`+0x62d8 .. +0x6330`) -/

private theorem step_stage2SetupE {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp zetaAddr x2v x9v x18v : BitVec 64}
    {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0)
    (hNext : Reaches onExit (pl'.atomAddr subStage2SetupE.id + 0x00c#64)
      (CodeAtomLoaded subStage2SetupE pl' ∗
       regsOwn (eRegs rb0 sp zetaAddr x2v 0#64 rb0.x8 pst0 fp0
         { sr0 with v6 := 0x07060706030203020504050401000100#128 }) ∗
       cbdCstNtt sp ∗ R) post) :
    Reaches onExit (pl'.atomAddr subStage2SetupE.id + 0#64)
      (CodeAtomLoaded subStage2SetupE pl' ∗
       regsOwn (eRegs rb0 sp zetaAddr x2v x9v x18v pst0 fp0 sr0) ∗
       cbdCstNtt sp ∗ R) post := by
  rcases sr0 with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  unfold cbdCstNtt eRegs
  fromseed_ntt_steps to 0x00c
  unfold cbdCstNtt eRegs at hNext
  refine Reaches.mono_pre (by sep_perm) hNext

private theorem step_stage2E_body {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr x2v : BitVec 64}
    {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (v : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (_hsp16 : sp.toNat % 16 = 0) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hv0 : sr0.v0 = dup8x16 0xf301#16)
    (hv6 : sr0.v6 = 0x07060706030203020504050401000100#128)
    (hv17 : sr0.v17 = dup8x16 0x0d01#16)
    (hNext : ∀ (x2' : BitVec 64) (fp1 : BitVec 32) (sr1 : SimdRegs),
      sr1.v0 = sr0.v0 → sr1.v6 = sr0.v6 → sr1.v17 = sr0.v17 →
      Reaches onExit (pl'.atomAddr subStage2E.id + 0x054#64)
        (CodeAtomLoaded subStage2E pl' ∗
         regsOwn (eRegs rb0 sp (pl.atomAddr zetaAtom.id) x2'
           (BitVec.ofNat 64 (8 * (b + 1)))
           ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
           (subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64) fp1 sr1) ∗
         RODataAtomLoaded zetaAtom pl ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
           (leBytes128 (vecStage2 v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
           (leBytes128 (vecStage2 v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subStage2E.id + 0#64)
      (CodeAtomLoaded subStage2E pl' ∗
       regsOwn (eRegs rb0 sp (pl.atomAddr zetaAtom.id) x2v
         (BitVec.ofNat 64 (8 * b))
         ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) pst0 fp0 sr0) ∗
       RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
         (leBytes128 (v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
         (leBytes128 (v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  have hzSub : (128 + 8 * b) + 8 ≤ 256 := by omega
  have hzAddr : pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * b) =
      (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (8 * b)) + 128#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hp16 : outPtr + BitVec.ofNat 64 (32 * b + 16) = (outPtr + BitVec.ofNat 64 (32 * b)) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hx9_next : BitVec.ofNat 64 (8 * b) + 8#64 = BitVec.ofNat 64 (8 * (b + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx18_step : ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) + 32#64 =
      (outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hzLen := len_zeta_slice2 hb
  refine Reaches.mono_pre
    (Carbon.sepConj_mono_right (CodeAtomLoaded subStage2E pl')
      (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_left _ (dup_zeta_slice hzSub)))) ?_
  rw [Carbon.sepConj_assoc (RODataAtomLoaded zetaAtom pl),
      hzAddr, hp16, ← Carbon.sepConj_assoc (ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) _ _),
      ptsTo_pair128_eq]
  have ⟨hpa_align, hpa_bnd⟩ := pair_align_bnd hb hout16 hout_bnd
  have hza_bnd : ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (8 * b)) + 128#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by
          rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
          simp [BitVec.toNat_ofNat]; omega)]
    rw [BitVec.toNat_add_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  generalize hpa_def : outPtr + BitVec.ofNat 64 (32 * b) = pairAddr at hpa_align hpa_bnd ⊢
  generalize hzOff_def : BitVec.ofNat 64 (8 * b) = zOff at hza_bnd ⊢
  rcases sr0 with ⟨rv0, v1, v2, v3, v4, v5, rv6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, rv17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only [eRegs] at hv0 hv6 hv17 ⊢
  rw [show ∀ a d : BitVec 64, (a + d) + 128#64 = Add.add a d + 128#64 from fun _ _ => rfl]
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x054
  rw [show ∀ a d : BitVec 64, Add.add a d + 128#64 = (a + d) + 128#64 from fun _ _ => rfl]
  subst hpa_def hzOff_def
  simp only [readReg64_gpr_9]
  have ⟨hLo, hHi⟩ := stage2_step_pair_eq v hb hv0 hv6 hv17
  apply bind_regs; intro rbCur hrbCur
  have hrb : rbCur = eRegs rb0 sp (pl.atomAddr zetaAtom.id) rbCur.x2
      (BitVec.ofNat 64 (8 * (b + 1)))
      ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
      (subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64) rbCur.fpsr rbCur.simd := by
    rw [hrbCur]; dsimp only [eRegs]; simp only [bv64_add_def, hx9_next, hx18_step]
  have hv0' : rbCur.simd.v0 = rv0 := by rw [hrbCur]
  have hv6' : rbCur.simd.v6 = rv6 := by rw [hrbCur]
  have hv17' : rbCur.simd.v17 = rv17 := by rw [hrbCur]
  refine Reaches.mono_pre ?_ (hNext rbCur.x2 rbCur.fpsr rbCur.simd hv0' hv6' hv17')
  rw [hrb, hLo, hHi, ← ptsTo_pair128_eq, ← hp16]
  refine Entails.trans ?_ (Carbon.sepConj_elim_right
    (ptsTo ((pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (8 * b)) + 128#64) .discarded
      ((zetaAtom.bytes.drop (128 + 8 * b)).take 8)) _)
  sep_perm

private theorem step_stage2E_loop {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr : BitVec 64} (v : Fin 32 → BitVec 128)
    (hsp16 : sp.toNat % 16 = 0) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64) :
    ∀ (rem b : Nat) {x2v : BitVec 64} {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
      {R : SepProp} {post : BitVec 64 → SepProp},
      b + rem = 16 → rem > 0 →
      sr0.v0 = dup8x16 0xf301#16 →
      sr0.v6 = 0x07060706030203020504050401000100#128 →
      sr0.v17 = dup8x16 0x0d01#16 →
      (∀ (x2' : BitVec 64) (pst' : PState) (fp1 : BitVec 32) (sr1 : SimdRegs),
        Reaches onExit (pl'.atomAddr subStage2E.id + 0x058#64)
          (CodeAtomLoaded subStage2E pl' ∗
           regsOwn (eRegs rb0 sp (pl.atomAddr zetaAtom.id) x2' 0x80#64
             ((outPtr + 512#64) + 16#64) pst' fp1 sr1) ∗
           RODataAtomLoaded zetaAtom pl ∗
           poly16SplitPairs outPtr (vecStage2 v) b rem ∗ R) post) →
      Reaches onExit (pl'.atomAddr subStage2E.id + 0#64)
        (CodeAtomLoaded subStage2E pl' ∗
         regsOwn (eRegs rb0 sp (pl.atomAddr zetaAtom.id) x2v
           (BitVec.ofNat 64 (8 * b))
           ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) pst0 fp0 sr0) ∗
         RODataAtomLoaded zetaAtom pl ∗
         poly16SplitPairs outPtr v b rem ∗ R) post := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ _ hgt; omega
  | succ rem ih =>
    intro b x2v pst0 fp0 sr0 R post hsum _ hv0 hv6 hv17 hDone
    cases rem with
    | zero =>
      have hb15 : b = 15 := by omega
      subst hb15; dsimp only [poly16SplitPairs]; simp only [Carbon.sepConj_emp]
      refine Reaches.mono_pre (by sep_perm)
        (step_stage2E_body rb0 v (b := 15) (x2v := x2v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := R) (by decide) hsp16 hout16 hz_bnd hout_bnd hv0 hv6 hv17 fun x2' fp1 sr1 _ _ _ => ?_)
      dsimp only [eRegs]; sym_branch _hbr
      refine Reaches.mono_pre ?_ (hDone x2' (subPState 0x80#64 0x80#64) fp1 sr1)
      dsimp only [eRegs, poly16SplitPairs]; simp only [Carbon.sepConj_emp]; sep_perm
    | succ rem' =>
      have hb : b < 16 := by omega
      have hlt16 : b + 1 < 16 := by omega
      refine Reaches.mono_pre ?_
        (step_stage2E_body rb0 v (b := b) (x2v := x2v) (pst0 := pst0) (fp0 := fp0) (sr0 := sr0)
          (R := poly16SplitPairs outPtr v (b + 1) (rem' + 1) ∗ R)
          hb hsp16 hout16 hz_bnd hout_bnd hv0 hv6 hv17 fun x2' fp1 sr1 hv0' hv6' hv17' => ?_)
      · dsimp only [poly16SplitPairs]; sep_perm
      cases sr1; dsimp only [eRegs]; sym_branch hbr
      · refine Reaches.mono_pre ?_
          (ih (b + 1) (x2v := x2') (pst0 := subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64)
            (fp0 := fp1)
            (R := ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full
                (leBytes128 (vecStage2 v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
              ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full
                (leBytes128 (vecStage2 v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R)
            (by omega) (by omega) (hv0'.trans hv0) (hv6'.trans hv6) (hv17'.trans hv17) fun x2'' pst'' fp2 sr2 => ?_)
        · dsimp only [eRegs]; sep_perm
        refine Reaches.mono_pre ?_ (hDone x2'' pst'' fp2 sr2)
        dsimp only [poly16SplitPairs]; sep_perm
      · rw [bne_0x80_true_of_lt hlt16] at hbr; cases hbr

/-! ## 4. `eHat` Barrett (`+0x6330 .. +0x65cc`) & Combined `step_ntt42BE` -/

private theorem step_barrettE {onExit : ProcessOutcome → Prop} {pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp zetaAddr outPtr x2v x9v x18v : BitVec 64}
    {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (w : Fin 32 → BitVec 128) {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0) (hx17 : rb0.x17 = outPtr)
    (hNext : ∀ (fp1 : BitVec 32) (sr1 : SimdRegs),
      Reaches onExit (pl'.atomAddr subBarrettE.id + 0x29c#64)
        (CodeAtomLoaded subBarrettE pl' ∗
         regsOwn { eRegs rb0 sp zetaAddr x2v x9v x18v pst0 fp0 sr0 with
           x1 := rb0.x1 + 128#64, x8 := rb0.x8 + 512#64, x17 := rb0.x0,
           pstate := subPState rb0.x0 3#64, fpsr := fp1, simd := sr1 } ∗
         outPoly32Slots outPtr (vecBarrett w) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subBarrettE.id + 0#64)
      (CodeAtomLoaded subBarrettE pl' ∗
       regsOwn (eRegs rb0 sp zetaAddr x2v x9v x18v pst0 fp0 sr0) ∗
       outPoly32Slots outPtr w ∗ R) post := by
  rcases sr0 with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  unfold eRegs outPoly32Slots
  rw [hx17]
  fromseed_ntt_steps to 0x29c
  apply bind_regs; intro rb1 hrb1
  have hregs : rb1 = { eRegs rb0 sp zetaAddr x2v x9v x18v pst0 fp0
        ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
         v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩ with
      x1 := rb0.x1 + 128#64, x8 := rb0.x8 + 512#64, x17 := rb0.x0,
      pstate := subPState rb0.x0 3#64, fpsr := rb1.fpsr, simd := rb1.simd } := by
    rw [hrb1]; dsimp only [eRegs]
  rw [hregs]
  have hc := hNext rb1.fpsr rb1.simd
  unfold outPoly32Slots vecBarrett at hc
  refine Reaches.mono_pre ?_ hc
  simp only [simdBarrett_mla_eq]
  sep_cancel

/-- Combined `eHat` Stage 4 + Stage 2 + Barrett (`+0x626c .. +0x65cc`). -/
theorem step_ntt42BE {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp outPtr : BitVec 64}
    {u : Fin 32 → BitVec 128} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hinv : ELoopInv sp (pl.atomAddr zetaAtom.id) rb)
    (hx17 : rb.x17 = outPtr)
    (hx18 : rb.x18 = 0#64)
    (hx8 : rb.x8 = outPtr + 16#64)
    (hx9 : rb.x9 = outPtr + 16#64)
    (hv6 : rb.simd.v6 = 0x03020302030203020100010001000100#128)
    (hv17 : rb.simd.v17 = dup8x16 0x0d01#16)
    (hcont : ∀ (x2End x18End : BitVec 64) (fpEnd : BitVec 32) (simdEnd : SimdRegs),
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x65cc#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
         regsOwn { rb with x1 := rb.x1 + 128#64, x2 := x2End, x8 := rb.x8 + 512#64,
                           x9 := 0x80#64, x17 := rb.x0, x18 := x18End,
                           pstate := subPState rb.x0 3#64, fpsr := fpEnd, simd := simdEnd } ∗
         cbdCstNtt sp ∗
         ptsTo outPtr .full (poly32Bytes (vecBarrett (vecStage2 (vecStage4 u)))) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x626c#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       cbdCstNtt sp ∗ ptsTo outPtr .full (poly32Bytes u) ∗ Frame) post := by
  have hrbE : rb = eRegs rb sp (pl.atomAddr zetaAtom.id) rb.x2
      ((outPtr + BitVec.ofNat 64 (32 * 0)) + 16#64) (BitVec.ofNat 64 (4 * 0))
      rb.pstate rb.fpsr rb.simd := by
    rcases hinv with ⟨hsp, hx29, hx3, hx4, hx5, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
      hx16, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
    cases rb; dsimp only [eRegs] at *; simp_all [BitVec.add_zero]
  rw [hrbE, ← poly16SplitPairs_eq_poly32 outPtr u]
  rw [show (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
        regsOwn (eRegs rb sp (pl.atomAddr zetaAtom.id) rb.x2
          ((outPtr + BitVec.ofNat 64 (32 * 0)) + 16#64) (BitVec.ofNat 64 (4 * 0))
          rb.pstate rb.fpsr rb.simd) ∗
        cbdCstNtt sp ∗ poly16SplitPairs outPtr u 0 16 ∗ Frame) =
      (CodeAtomLoaded generateKeypairAtom pl ∗
        regsOwn (eRegs rb sp (pl.atomAddr zetaAtom.id) rb.x2
          ((outPtr + BitVec.ofNat 64 (32 * 0)) + 16#64) (BitVec.ofNat 64 (4 * 0))
          rb.pstate rb.fpsr rb.simd) ∗
        (RODataAtomLoaded zetaAtom pl ∗ cbdCstNtt sp ∗ poly16SplitPairs outPtr u 0 16 ∗ Frame))
      by sep_perm]
  refine reaches_enter_named_subAtom (len := 0x060) subStage4E rfl generateKeypairAtom_len
    (by decide +kernel) fun pl1 hlink1 => ?_
  refine Reaches.mono_pre ?_
    (step_stage4E_loop rb u hsp16 hout16 hz_bnd hout_bnd 16 0 (x2v := rb.x2) (pst0 := rb.pstate)
      (fp0 := rb.fpsr) (sr0 := rb.simd)
      (R := CodeAtomLoaded generateKeypairAtom pl ∗ cbdCstNtt sp ∗ Frame)
      rfl (by decide) hv6 hv17 fun x2_1 pst_1 fp_1 sr_1 hv0_1 hv17_1 => ?_)
  · sep_perm
  refine reaches_exit_named_subAtom subStage4E rfl hlink1 (endOff := 0x62cc) (by decide) ?_
  refine reaches_enter_named_subAtom (len := 0x00c) subStage2SetupE rfl generateKeypairAtom_len
    (by decide +kernel) fun pl2 hlink2 => ?_
  refine Reaches.mono_pre ?_
    (step_stage2SetupE rb (zetaAddr := pl.atomAddr zetaAtom.id) (x2v := x2_1)
      (x9v := (outPtr + 512#64) + 16#64) (x18v := 0x40#64) (pst0 := pst_1) (fp0 := fp_1) (sr0 := sr_1)
      (R := CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
        poly16SplitPairs outPtr (vecStage4 u) 0 16 ∗ Frame) hsp16 ?_)
  · sep_perm
  refine reaches_exit_named_subAtom subStage2SetupE rfl hlink2 (endOff := 0x62d8) (by decide) ?_
  refine reaches_enter_named_subAtom (len := 0x058) subStage2E rfl generateKeypairAtom_len
    (by decide +kernel) fun pl3 hlink3 => ?_
  have hx8Eq : rb.x8 = (outPtr + BitVec.ofNat 64 (32 * 0)) + 16#64 := by
    rw [hx8]; simp
  rw [hx8Eq]
  refine Reaches.mono_pre ?_
    (step_stage2E_loop rb (vecStage4 u) hsp16 hout16 hz_bnd hout_bnd 16 0 (x2v := x2_1)
      (pst0 := pst_1) (fp0 := fp_1)
      (sr0 := { sr_1 with v6 := 0x07060706030203020504050401000100#128 })
      (R := CodeAtomLoaded generateKeypairAtom pl ∗ cbdCstNtt sp ∗ Frame)
      rfl (by decide) hv0_1 rfl hv17_1 fun x2_2 pst_2 fp_2 sr_2 => ?_)
  · sep_perm
  refine reaches_exit_named_subAtom subStage2E rfl hlink3 (endOff := 0x6330) (by decide) ?_
  rw [poly16SplitPairs_eq_poly32 outPtr (vecStage2 (vecStage4 u)),
      ← outPoly32Slots_eq_poly32 outPtr (vecStage2 (vecStage4 u))]
  refine reaches_enter_named_subAtom (len := 0x29c) subBarrettE rfl generateKeypairAtom_len
    (by decide +kernel) fun pl4 hlink4 => ?_
  refine Reaches.mono_pre ?_
    (step_barrettE rb (zetaAddr := pl.atomAddr zetaAtom.id) (outPtr := outPtr) (x2v := x2_2)
      (x9v := 0x80#64) (x18v := (outPtr + 512#64) + 16#64) (pst0 := pst_2) (fp0 := fp_2) (sr0 := sr_2)
      (vecStage2 (vecStage4 u))
      (R := CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ cbdCstNtt sp ∗ Frame)
      hsp16 hx17 fun fp_3 sr_3 => ?_)
  · sep_perm
  rw [outPoly32Slots_eq_poly32 outPtr (vecBarrett (vecStage2 (vecStage4 u)))]
  refine reaches_exit_named_subAtom subBarrettE rfl hlink4 (endOff := 0x65cc) (by decide) ?_
  have hrbEnd : { eRegs rb sp (pl.atomAddr zetaAtom.id) x2_2 0x80#64
      ((outPtr + 512#64) + 16#64) pst_2 fp_2 sr_2 with
      x1 := rb.x1 + 128#64, x8 := rb.x8 + 512#64, x17 := rb.x0,
      pstate := subPState rb.x0 3#64, fpsr := fp_3, simd := sr_3 } =
      { rb with x1 := rb.x1 + 128#64, x2 := x2_2, x8 := rb.x8 + 512#64,
                x9 := 0x80#64, x17 := rb.x0, x18 := (outPtr + 512#64) + 16#64,
                pstate := subPState rb.x0 3#64, fpsr := fp_3, simd := sr_3 } := by
    rcases hinv with ⟨hsp, hx29, hx3, hx4, hx5, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
      hx16, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
    cases rb; dsimp only [eRegs] at *; simp_all
  rw [hrbEnd]
  refine Reaches.mono_pre (by sep_perm) (hcont x2_2 ((outPtr + 512#64) + 16#64) fp_3 sr_3)

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42B
