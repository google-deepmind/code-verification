/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs

/-!
# `sHat` `SHAKE-256` PRF Expansion & `.rodata` Spill Setup (`FromSeedNttSSetup`)

Proves `step_nttS_setup` (`+0x349c .. +0x37f8` of `generateKeypairAtom`), copying `sigma`,
expanding `SHAKE-256(sigma || [0..2], 128)` via `keccak2_136_1f`, spilling the `24` `cbd2`/NTT
`.rodata` shuffle constants to `cbd2CstSlots sp`, and establishing `SLoopInv` for the 3-iteration
`sHat` loop (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttSSetup

open Arm64 (leBytes64 leBytes128 word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails MachineRegs Reaches SepProp StackBelow AbiCallOk CalleeSavedPreserved
  bupd_frame_r ptsTo ptsTo_append ptsTo_uninit_of_full ptsToUninit ptsToUninit_add regsOwn
)
open AtomSep.ObjLink (
  AtomId CodeAtom CodeAtomLoaded LinkPlacement ObjDataAtom RelocSite RODataAtomLoaded relocSiteAt
)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
  cst16_offc20Atom cst16_offc30Atom cst16_offc40Atom cst16_offc50Atom
  cst16_offc60Atom cst16_offc70Atom cst16_offc80Atom cst16_offc90Atom
  cst16_offca0Atom cst16_offcb0Atom cst16_offcc0Atom cst16_offcd0Atom
  cst16_offce0Atom cst16_offcf0Atom cst16_offd00Atom cst16_offd10Atom
  cst16_offd20Atom cst16_offd30Atom cst16_offd40Atom cst16_offd50Atom
  cst16_offd60Atom cst16_offd70Atom cst16_offd80Atom cst16_offd90Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes keccakSlicePairBytes_length
  keccak2_136_1fSpec keccak2_136_1fSpec_frameX30
  keccak2_136_1fSingleSpec keccak2_136_1fSingleSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom zetaAtom FromSeedPlacement FromSeedLoadedCtx
  FromSeedCbdRoCtxA FromSeedCbdRoCtxB
  ctx_genKp ctx_keccak ctx_cbdRoA ctx_cbdRoB
  uninitSlots16 ptsToUninit_eq_uninitSlots16 cbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  generateKeypairAtom_len step_call26_fast
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase (SLoopInv)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules (csRegs csRegs_eq_of_preserved)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (
  subRelId subAtomRel shiftPlSub codeAtomLoaded_subslice
  shiftPlSub_atomAddr_ne shiftPlSub_resolve_atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)

/-! ## 1. Stack Splitting, Byte-Slice, Reclamation, & `call26` Helpers -/

theorem sp_uninit_split (sp : BitVec 64) (m n k : Nat) (hnk : n + k ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 m) (n + k) =
      (ptsToUninit (sp + BitVec.ofNat 64 m) n ∗ ptsToUninit (sp + BitVec.ofNat 64 (m + n)) k) := by
  rw [ptsToUninit_add hnk, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem sp_off_bnd {sp : BitVec 64} {off len : Nat}
    (hsp_hi : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hlen : 0 < len := by decide) (hle : off + len ≤ 0x75b0 := by decide) :
    (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hlt : sp.toNat + (BitVec.ofNat 64 off).toNat < 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_add_of_lt hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem leBytes128_pair_32 {bs : List (BitVec 8)} (hbs : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      List.drop_zero,
      show (bs.drop 16).take 16 = bs.drop 16 by apply List.take_of_length_le; simp [hbs],
      List.take_append_drop]

theorem sigma_pair_sp (sp : BitVec 64) (off : Nat) (dq : Dfrac)
    {sigma : List (BitVec 8)} (hsig : sigma.length = 32) :
    ptsTo (sp + BitVec.ofNat 64 off) dq sigma =
      (ptsTo (sp + BitVec.ofNat 64 off) dq (leBytes128 (word128OfBytesLE sigma 0)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 16)) dq (leBytes128 (word128OfBytesLE sigma 16))) := by
  conv => lhs; rw [← leBytes128_pair_32 hsig, ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem sigma_msg33_sp (sp : BitVec 64) (off : Nat) {sigma : List (BitVec 8)}
    (b : BitVec 8) (hsig : sigma.length = 32) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE sigma 0)) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes128 (word128OfBytesLE sigma 16)) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 32)) .full [b]) =
    ptsTo (sp + BitVec.ofNat 64 off) .full (sigma ++ [b]) := by
  conv => rhs; rw [ptsTo_append (by simp [hsig])]
  rw [hsig, BitVec.add_assoc, ← BitVec.ofNat_add, sigma_pair_sp sp off .full hsig]
  sep_perm

theorem slicePair_sp (sp : BitVec 64) (off : Nat) (p0 p1 : BitVec 64)
    {sigma : List (BitVec 8)} (hsig : sigma.length = 32) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes64 p0) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 8)) .full (leBytes64 33#64) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes64 p1) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 24)) .full (leBytes64 33#64)) =
    ptsTo (sp + BitVec.ofNat 64 off) .full
      (keccakSlicePairBytes p0 (sigma ++ [0#8]).length p1 (sigma ++ [0#8]).length) := by
  simp only [List.length_append, List.length_singleton, hsig, Nat.reduceAdd]
  unfold keccakSlicePairBytes
  have h64_len : ∀ x : BitVec 64, (leBytes64 x).length = 8 := fun _ => AtomSep.length_leBytes64 _
  rw [ptsTo_append (by simp [h64_len]), ptsTo_append (by simp [h64_len]),
      ptsTo_append (by simp [h64_len])]
  simp only [List.length_append, h64_len, BitVec.add_assoc, ← BitVec.ofNat_add]
  sep_perm

private theorem oct_128_bytes {bs : List (BitVec 8)} (hbs : bs.length = 128) :
    leBytes128 (word128OfBytesLE bs 0) ++ (leBytes128 (word128OfBytesLE bs 16) ++
    (leBytes128 (word128OfBytesLE bs 32) ++ (leBytes128 (word128OfBytesLE bs 48) ++
    (leBytes128 (word128OfBytesLE bs 64) ++ (leBytes128 (word128OfBytesLE bs 80) ++
    (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112))))))) = bs := by
  have hstep : ∀ k, (bs.drop k).take 16 ++ bs.drop (k + 16) = bs.drop k := by
    intro k; rw [← List.drop_drop, List.take_append_drop]
  repeat rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  rw [show (bs.drop 112).take 16 = bs.drop 112 from List.take_of_length_le (by rw [List.length_drop, hbs]),
      hstep 96, hstep 80, hstep 64, hstep 48, hstep 32, hstep 16, hstep 0, List.drop_zero]

theorem oct_128_ptsTo (sp : BitVec 64) (off : Nat) (dq : Dfrac)
    {bs : List (BitVec 8)} (hbs : bs.length = 128) :
    ptsTo (sp + BitVec.ofNat 64 off) dq bs =
      (ptsTo (sp + BitVec.ofNat 64 off) dq (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 16)) dq (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 32)) dq (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 48)) dq (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 64)) dq (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 80)) dq (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 96)) dq (leBytes128 (word128OfBytesLE bs 96)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 112)) dq (leBytes128 (word128OfBytesLE bs 112))) := by
  conv => lhs; rw [← oct_128_bytes hbs]
  repeat rw [ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem rw_sep_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (heq : A = B) (hcont : Reaches onExit pc (B ∗ R) post)
    (hp : P ⊢ A ∗ R := by sep_cancel; exact Entails.refl _) : Reaches onExit pc P post :=
  Reaches.mono_pre (hp.trans (by rw [heq]; exact Entails.refl _)) hcont

theorem bind_regs_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hp : P ⊢ regsOwn rb ∗ R)
    (hcont : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (regsOwn rb' ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hp (hcont rb rfl)

theorem forget_ptsTo_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {addr : BitVec 64} {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit addr bs.length ∗ R) post)
    (hp : P ⊢ ptsTo addr .full bs ∗ R := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (hp.trans (Entails.trans (AtomSep.sepConj_mono_left _ (ptsTo_uninit_of_full addr bs))
      (bupd_frame_r _ _))) hcont

private theorem word128OfBytesLE_replicate_zero (n k : Nat) :
    word128OfBytesLE (List.replicate n (0#8 : BitVec 8)) k = 0#128 := by
  have hget : ∀ i, (List.replicate n (0#8 : BitVec 8)).getD i 0#8 = 0#8 := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  unfold word128OfBytesLE AsmCore.word64OfBytesLE AsmCore.word32OfBytesLE; simp only [hget]; rfl

theorem forget_zero8_sp {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (sp : BitVec 64) (off : Nat) {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit (sp + BitVec.ofNat 64 off) 128 ∗ R) post)
    (hp : P ⊢
      (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 32)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 48)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 64)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 80)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 96)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 112)) .full (leBytes128 0#128)) ∗ R := by
      sep_cancel; exact Entails.refl _) : Reaches onExit pc P post := by
  have ho := (oct_128_ptsTo sp off .full (bs := List.replicate 128 0#8) (by simp)).symm
  simp only [word128OfBytesLE_replicate_zero] at ho
  refine rw_sep_at ho ?_ hp
  refine forget_ptsTo_at (addr := sp + BitVec.ofNat 64 off) (bs := List.replicate 128 0#8) ?_
  simpa using hcont

theorem forget_zero4_pair_sp {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (sp : BitVec 64) (off : Nat) {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit (sp + BitVec.ofNat 64 off) 128 ∗ R) post)
    (hp : P ⊢
      (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 32)) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 64)) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 96)) .full (leBytes128 0#128 ++ leBytes128 0#128)) ∗ R := by
      sep_cancel; exact Entails.refl _) : Reaches onExit pc P post := by
  have hp32 (o : Nat) :
      ptsTo (sp + BitVec.ofNat 64 o) .full (leBytes128 0#128 ++ leBytes128 0#128) =
        (ptsTo (sp + BitVec.ofNat 64 o) .full (leBytes128 0#128) ∗
         ptsTo (sp + BitVec.ofNat 64 (o + 16)) .full (leBytes128 0#128)) := by
    rw [ptsTo_append (by simp), AtomSep.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine Reaches.mono_pre hp ?_
  rw [hp32 off, hp32 (off + 32), hp32 (off + 64), hp32 (off + 96)]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  exact forget_zero8_sp sp off hcont (by sep_cancel)

def keepFromSeedCtx (pl : LinkPlacement) : SepProp :=
  FromSeedLoadedCtx pl

section OpaqueCtx
attribute [local irreducible] keepFromSeedCtx

theorem with_kp_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {idx start len endOff : Nat} {bs : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hSub : CodeAtomLoaded generateKeypairAtom pl ⊢
      CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 start)))
    (hend : start + len = endOff := by decide)
    (hstep : ∀ plSub : LinkPlacement,
      (∀ (P Q : SepProp),
        (P ⊢ CodeAtomLoaded (subAtom idx bs) plSub ∗ keepFromSeedCtx pl ∗ Q) →
        Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 endOff)
          (FromSeedLoadedCtx pl ∗ Q) post →
        Reaches onExit (plSub.atomAddr (subAtom idx bs).id + BitVec.ofNat 64 len) P post) →
      Reaches onExit (plSub.atomAddr (subAtom idx bs).id + 0#64)
        (CodeAtomLoaded (subAtom idx bs) plSub ∗ keepFromSeedCtx pl ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 start)
      (FromSeedLoadedCtx pl ∗ R) post := by
  let plSub := shiftPl pl (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 start)
  have hdup : (FromSeedLoadedCtx pl ∗ R) ⊢
      CodeAtomLoaded (subAtom idx bs) plSub ∗ keepFromSeedCtx pl ∗ R := by
    unfold keepFromSeedCtx
    conv => lhs; rw [AtomSep.pers_dup (FromSeedLoadedCtx pl), AtomSep.sepConj_assoc]
    exact AtomSep.sepConj_mono (Entails.trans (ctx_genKp pl) hSub) (Entails.refl _)
  refine Reaches.mono_pre hdup ?_
  have h0 : plSub.atomAddr (subAtom idx bs).id + 0#64 =
      pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 start := by
    change (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 start) + 0#64 = _
    exact BitVec.add_zero _
  rw [← h0]
  refine hstep plSub fun P Q hPQ hcont => ?_
  have hpc : plSub.atomAddr (subAtom idx bs).id + BitVec.ofNat 64 len =
      pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 endOff := by
    change (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc]
  refine Reaches.mono_pre (Entails.trans hPQ ?_) hcont
  unfold keepFromSeedCtx
  exact AtomSep.sepConj_elim_right _ _

private theorem with_kp_subAtomRel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {idx start len endOff : Nat} {bs : List (BitVec 8)} {rels : List RelocSite}
    {subCtx R : SepProp} {post : BitVec 64 → SepProp}
    (hSub : CodeAtomLoaded generateKeypairAtom pl ⊢
      CodeAtomLoaded (subAtomRel idx bs rels)
        (shiftPlSub pl (subRelId idx) generateKeypairAtom.id start))
    (hCtx : FromSeedLoadedCtx pl ⊢ subCtx)
    (hend : start + len = endOff := by decide)
    (hstep :
      let plSub := shiftPlSub pl (subRelId idx) generateKeypairAtom.id start
      (∀ (P Q : SepProp),
        (P ⊢ CodeAtomLoaded (subAtomRel idx bs rels) plSub ∗ keepFromSeedCtx pl ∗ Q) →
        Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 endOff)
          (FromSeedLoadedCtx pl ∗ Q) post →
        Reaches onExit (plSub.atomAddr (subAtomRel idx bs rels).id + BitVec.ofNat 64 len) P post) →
      Reaches onExit
        ((shiftPlSub pl (subRelId idx) generateKeypairAtom.id start).atomAddr
          (subAtomRel idx bs rels).id + 0#64)
        (CodeAtomLoaded (subAtomRel idx bs rels)
          (shiftPlSub pl (subRelId idx) generateKeypairAtom.id start) ∗
          subCtx ∗ keepFromSeedCtx pl ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 start)
      (FromSeedLoadedCtx pl ∗ R) post := by
  let plSub := shiftPlSub pl (subRelId idx) generateKeypairAtom.id start
  have hdup : (FromSeedLoadedCtx pl ∗ R) ⊢
      CodeAtomLoaded (subAtomRel idx bs rels) plSub ∗ subCtx ∗ keepFromSeedCtx pl ∗ R := by
    unfold keepFromSeedCtx
    conv => lhs; rw [AtomSep.pers_dup (FromSeedLoadedCtx pl), AtomSep.pers_dup (FromSeedLoadedCtx pl)]
    have h1 := Entails.trans (ctx_genKp pl) hSub
    refine Entails.trans
      (AtomSep.sepConj_mono (AtomSep.sepConj_mono (AtomSep.sepConj_mono h1 hCtx) (Entails.refl _)) (Entails.refl _)) ?_
    sep_perm
  refine Reaches.mono_pre hdup ?_
  have ha : plSub.atomAddr (subAtomRel idx bs rels).id =
      pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 start := by
    simp only [plSub, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte]
  rw [show pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 start =
      plSub.atomAddr (subAtomRel idx bs rels).id + 0#64 by rw [ha, BitVec.add_zero]]
  refine hstep fun P Q hPQ hcont => ?_
  rw [show plSub.atomAddr (subAtomRel idx bs rels).id + BitVec.ofNat 64 len =
      pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 endOff by
        rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add, hend]]
  refine Reaches.mono_pre (Entails.trans hPQ ?_) hcont
  unfold keepFromSeedCtx; exact AtomSep.sepConj_elim_right _ _

end OpaqueCtx

theorem step_kp_keccak2_1f {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) {off : Nat} {r : RelocSite}
    {P Frame : SepProp} {rb : MachineRegs} {sp : BitVec 64} {cap : Nat}
    {descPtr p0 p1 out1 out2 : BitVec 64} {msg0 msg1 : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hrel : relocSiteAt generateKeypairAtom.relocs off = some r)
    (hven : pl.veneerAt generateKeypairAtom.id off = none)
    (hrb_sp : rb.sp = sp) (hsp : sp.toNat % 16 = 0) (hcap : 1136 ≤ cap)
    (hx0 : rb.x0 = descPtr) (hx1 : rb.x1 = out1) (hx2 : rb.x2 = 128#64)
    (hx3 : rb.x3 = out2) (hx4 : rb.x4 = 128#64)
    (hlen_eq : msg0.length = msg1.length) (hlen_lt : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64) (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hkind : r.kind = .call26 := by decide +kernel) (hadd : r.addend = 0 := by decide +kernel)
    (htgt : r.target = .atom keccak2_136_1fAtom.id 0 := by decide +kernel)
    (hw0 : (word32OfBytesLE generateKeypairAtom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (hp : P ⊢ (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗
      ptsTo descPtr .full (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
      ptsTo p0 .full msg0 ∗ ptsTo p1 .full msg1 ∗
      ptsToUninit out1 128 ∗ ptsToUninit out2 128) ∗ Frame)
    (hcont : ∀ rb' : MachineRegs,
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 (off + 4))
        (FromSeedLoadedCtx pl ∗ regsOwn (csRegs rb rb') ∗ StackBelow sp cap ∗
         (ptsTo descPtr .full (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
          ptsTo p0 .full msg0 ∗ ptsTo p1 .full msg1 ∗
          ptsTo out1 .full (shake256List 128 msg0) ∗
          ptsTo out2 .full (shake256List 128 msg1)) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 off) P post := by
  refine Reaches.mono_pre hp ?_
  rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]; subst hrb_sp
  refine step_call26_fast (Frame := Frame) (keccak2_136_1fSpec_frameX30 128 .full .full .full p0 p1 msg0 msg1)
    (ctx_genKp pl) hrel hven (by rw [htgt]; simp [LinkPlacement.targetBase])
    (AbiCallOk.mono_ctx (ctx_keccak pl) (hk.keccak2_136_1f_ok onExit 128 .full .full .full p0 p1 msg0 msg1))
    hkind hadd (by rw [htgt]; rfl) hw0 (by decide +kernel) hsp hcap ?_ (fun rb' hcs => ?_)
  · dsimp only [keccak2_136_1fSpec]; rw [hx0, hx1, hx3, AtomSep.sepConj_assoc]
    exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _
      (AtomSep.pure_sepConj_intro_left ⟨Or.inr rfl, hx2, hx4, hlen_eq, hlen_lt, hp0_bnd, hp1_bnd⟩ Entails.rfl))
  · dsimp only [keccak2_136_1fSpec]; rw [hx0, hx1, hx3, csRegs_eq_of_preserved hcs]
    exact Reaches.mono_pre (by sep_frame) (hcont rb')

theorem step_kp_keccak2_1f_single {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) {off : Nat} {r : RelocSite}
    {P Frame : SepProp} {rb : MachineRegs} {sp : BitVec 64} {cap : Nat}
    {descPtr p out1 out2 : BitVec 64} {msg : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hrel : relocSiteAt generateKeypairAtom.relocs off = some r)
    (hven : pl.veneerAt generateKeypairAtom.id off = none)
    (hrb_sp : rb.sp = sp) (hsp : sp.toNat % 16 = 0) (hcap : 1136 ≤ cap)
    (hx0 : rb.x0 = descPtr) (hx1 : rb.x1 = out1) (hx2 : rb.x2 = 128#64)
    (hx3 : rb.x3 = out2) (hx4 : rb.x4 = 128#64)
    (hlen_lt : msg.length < 2 ^ 32) (hp_bnd : p.toNat + msg.length ≤ 2 ^ 64)
    (hkind : r.kind = .call26 := by decide +kernel) (hadd : r.addend = 0 := by decide +kernel)
    (htgt : r.target = .atom keccak2_136_1fAtom.id 0 := by decide +kernel)
    (hw0 : (word32OfBytesLE generateKeypairAtom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (hp : P ⊢ (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗
      ptsTo descPtr .full (keccakSlicePairBytes p msg.length p msg.length) ∗
      ptsTo p .full msg ∗ ptsToUninit out1 128 ∗ ptsToUninit out2 128) ∗ Frame)
    (hcont : ∀ rb' : MachineRegs,
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 (off + 4))
        (FromSeedLoadedCtx pl ∗ regsOwn (csRegs rb rb') ∗ StackBelow sp cap ∗
         (ptsTo descPtr .full (keccakSlicePairBytes p msg.length p msg.length) ∗
          ptsTo p .full msg ∗ ptsTo out1 .full (shake256List 128 msg) ∗
          ptsTo out2 .full (shake256List 128 msg)) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 off) P post := by
  refine Reaches.mono_pre hp ?_
  rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]; subst hrb_sp
  refine step_call26_fast (Frame := Frame) (keccak2_136_1fSingleSpec_frameX30 128 .full .full p msg)
    (ctx_genKp pl) hrel hven (by rw [htgt]; simp [LinkPlacement.targetBase])
    (AbiCallOk.mono_ctx (ctx_keccak pl) (hk.keccak2_136_1f_single_ok onExit 128 .full .full p msg))
    hkind hadd (by rw [htgt]; rfl) hw0 (by decide +kernel) hsp hcap ?_ (fun rb' hcs => ?_)
  · dsimp only [keccak2_136_1fSingleSpec]; rw [hx0, hx1, hx3, AtomSep.sepConj_assoc]
    exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _
      (AtomSep.pure_sepConj_intro_left ⟨Or.inr rfl, hx2, hx4, hlen_lt, hp_bnd⟩ Entails.rfl))
  · dsimp only [keccak2_136_1fSingleSpec]; rw [hx0, hx1, hx3, csRegs_eq_of_preserved hcs]
    exact Reaches.mono_pre (by sep_frame) (hcont rb')

/-! ## 2. Sub-Atom Slices (`+0x349c..+0x357c`, `+0x3580..+0x35b0`, `+0x35b4..+0x37f8`) -/

private theorem dataBytes_congr_pl {atom : ObjDataAtom} (pl pl' : LinkPlacement)
    {base : BitVec 64} (hnorel : atom.relocs = []) :
    ∀ (fuel off : Nat) (a s : List (BitVec 8)),
      AtomSep.ObjLink.dataAtomRealizesBytes atom pl base fuel off a s =
        AtomSep.ObjLink.dataAtomRealizesBytes atom pl' base fuel off a s := by
  intro fuel; induction fuel with
  | zero => intros; rfl
  | succ _ ih =>
    intro off a s; unfold AtomSep.ObjLink.dataAtomRealizesBytes
    split_ifs <;> simp only [relocSiteAt, hnorel, List.find?_nil, ih (off + 1)]

private theorem roData_shiftPlSub {atom : ObjDataAtom} {pl : LinkPlacement}
    {idx : Nat} {parentId : AtomId} {start : Nat}
    (hnorel : atom.relocs = [] := by rfl) (hne : (atom.id == subRelId idx) = false := by rfl) :
    RODataAtomLoaded atom pl =
      RODataAtomLoaded atom (shiftPlSub pl (subRelId idx) parentId start) := by
  have haddr : (shiftPlSub pl (subRelId idx) parentId start).atomAddr atom.id = pl.atomAddr atom.id := by
    simp [shiftPlSub, beq_eq_false_iff_ne.mp hne]
  unfold RODataAtomLoaded AtomSep.ObjLink.dataAtomRealizesSlice; simp only [haddr]
  congr 1; funext slice
  rw [dataBytes_congr_pl pl (shiftPlSub pl (subRelId idx) parentId start) hnorel]

private def cbdRo1 (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst16_offc20Atom pl ∗
  RODataAtomLoaded cst16_offc30Atom pl ∗
  RODataAtomLoaded cst16_offc40Atom pl ∗
  RODataAtomLoaded cst16_offc50Atom pl ∗
  RODataAtomLoaded cst16_offc60Atom pl ∗
  RODataAtomLoaded cst16_offc70Atom pl ∗
  RODataAtomLoaded cst16_offc80Atom pl ∗
  RODataAtomLoaded cst16_offc90Atom pl

private def cbdRo2 (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst16_offca0Atom pl ∗
  RODataAtomLoaded cst16_offcb0Atom pl ∗
  RODataAtomLoaded cst16_offcc0Atom pl ∗
  RODataAtomLoaded cst16_offcd0Atom pl ∗
  FromSeedCbdRoCtxB pl

private theorem cbdRoAB_shiftPlSub (pl : LinkPlacement) :
    FromSeedLoadedCtx pl ⊢
      cbdRo1 (shiftPlSub pl (subRelId 710) generateKeypairAtom.id 0x35b4) ∗
      cbdRo2 (shiftPlSub pl (subRelId 710) generateKeypairAtom.id 0x35b4) := by
  conv => lhs; rw [AtomSep.pers_dup (FromSeedLoadedCtx pl)]
  have hA := ctx_cbdRoA pl
  have hB := ctx_cbdRoB pl
  unfold FromSeedCbdRoCtxA at hA
  unfold FromSeedCbdRoCtxB at hB
  unfold cbdRo1 cbdRo2 FromSeedCbdRoCtxB
  repeat rw [← roData_shiftPlSub (pl := pl) (idx := 710) (parentId := generateKeypairAtom.id) (start := 0x35b4)]
  refine Entails.trans (AtomSep.sepConj_mono hA hB) ?_
  sep_perm

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true := by rfl) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private def winNttS : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x349c 0x035c

private theorem winNttS_eq :
    winNttS = (generateKeypairAtom.bytes.drop 0x349c).take 0x035c :=
  fast_slice_eq rfl rfl

private theorem nttS_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0x349c ≤ start := by decide)
    (hbnd : start - 0x349c + len ≤ 0x035c := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0x349c) winNttS)).isSome = true := by rfl) :
    sub = (generateKeypairAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := winNttS) (start := start - 0x349c) (len := len) hlen hm
  rw [winNttS_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0x349c + (start - 0x349c) = start by omega] at hsub
  exact hsub

private theorem fast_call26_word {off : Nat}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off generateKeypairAtom.bytes) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    word32OfBytesLE generateKeypairAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

private def sPrf01Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x349c 0x00e0
private def sPrf01Atom : CodeAtom := subAtom 708 sPrf01Bytes
#derive_code_word_tree sPrf01Atom

private theorem sPrf01_sub (pl : LinkPlacement) :
    CodeAtomLoaded generateKeypairAtom pl ⊢
      CodeAtomLoaded (subAtom 708 sPrf01Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x349c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x00e0) nttS_slice_eq (by decide) (by decide) (by decide)
    (by rw [generateKeypairAtom_len]; omega) (by decide)

private def sPrf2Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x3580 0x0030
private def sPrf2Atom : CodeAtom := subAtom 709 sPrf2Bytes
#derive_code_word_tree sPrf2Atom

private theorem sPrf2_sub (pl : LinkPlacement) :
    CodeAtomLoaded generateKeypairAtom pl ⊢
      CodeAtomLoaded (subAtom 709 sPrf2Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x3580#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0030) nttS_slice_eq (by decide) (by decide) (by decide)
    (by rw [generateKeypairAtom_len]; omega) (by decide)

private def sRoBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x35b4 0x0244

private def sRoRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x35b4 0x0244
private def sRoAtom : CodeAtom := subAtomRel 710 sRoBytes sRoRelocs
#derive_code_word_tree sRoAtom

private theorem sRo_sub (pl : LinkPlacement) :
    CodeAtomLoaded generateKeypairAtom pl ⊢
      CodeAtomLoaded (subAtomRel 710 sRoBytes sRoRelocs)
        (shiftPlSub pl (subRelId 710) generateKeypairAtom.id 0x35b4) :=
  codeAtomLoaded_subslice (idx := 710) (start := 0x35b4) (len := 0x0244)
    nttS_slice_eq rfl (by decide) (by decide) (by decide) (by rw [generateKeypairAtom_len]; omega)
    (by decide) (by decide) (by decide) (by decide)

private theorem hw_0x357c : word32OfBytesLE generateKeypairAtom.bytes 0x357c &&& 0xfc000000#32 = 0x94000000#32 :=
  fast_call26_word
private theorem hw_0x35b0 : word32OfBytesLE generateKeypairAtom.bytes 0x35b0 &&& 0xfc000000#32 = 0x94000000#32 :=
  fast_call26_word

private theorem cst16_w128_eq :
    word128OfBytesLE cst16_offd90Atom.bytes 0 = 0x07060706030203020504050401000100#128 ∧
    word128OfBytesLE cst16_offd80Atom.bytes 0 = 0x03020302030203020100010001000100#128 ∧
    word128OfBytesLE cst16_offd70Atom.bytes 0 = 0xfffefffe1f1e0f0efffefffefffefffe#128 ∧
    word128OfBytesLE cst16_offd60Atom.bytes 0 = 0xfffefffefffefffefffefffe1f1e0f0e#128 ∧
    word128OfBytesLE cst16_offd50Atom.bytes 0 = 0xfffefffefffefffe1f1e0f0efffefffe#128 ∧
    word128OfBytesLE cst16_offd40Atom.bytes 0 = 0xfffefffefffefffefffefffe1d1c0d0c#128 ∧
    word128OfBytesLE cst16_offd30Atom.bytes 0 = 0xfffefffefffefffe1d1c0d0cfffefffe#128 ∧
    word128OfBytesLE cst16_offd20Atom.bytes 0 = 0x1b1a0b0afffefffefffefffefffefffe#128 ∧
    word128OfBytesLE cst16_offd10Atom.bytes 0 = 0xfffefffefffefffefffefffe1b1a0b0a#128 ∧
    word128OfBytesLE cst16_offd00Atom.bytes 0 = 0x19180908fffefffefffefffefffefffe#128 ∧
    word128OfBytesLE cst16_offcf0Atom.bytes 0 = 0xfffefffefffefffe19180908fffefffe#128 ∧
    word128OfBytesLE cst16_offce0Atom.bytes 0 = 0xfffefffe17160706fffefffefffefffe#128 ∧
    word128OfBytesLE cst16_offcd0Atom.bytes 0 = 0xfffefffefffefffefffefffe17160706#128 ∧
    word128OfBytesLE cst16_offcc0Atom.bytes 0 = 0x15140504fffefffefffefffefffefffe#128 ∧
    word128OfBytesLE cst16_offcb0Atom.bytes 0 = 0xfffefffefffefffefffefffe15140504#128 ∧
    word128OfBytesLE cst16_offc90Atom.bytes 0 = 0x13120302fffefffefffefffefffefffe#128 ∧
    word128OfBytesLE cst16_offc60Atom.bytes 0 = 0xfffefffefffefffe11100100fffefffe#128 ∧
    word128OfBytesLE cst16_offc50Atom.bytes 0 = 0xffffff03ffffff02ffffff01ffffff00#128 ∧
    word128OfBytesLE cst16_offc40Atom.bytes 0 = 0xffffff07ffffff06ffffff05ffffff04#128 ∧
    word128OfBytesLE cst16_offc30Atom.bytes 0 = 0xffffff0bffffff0affffff09ffffff08#128 ∧
    word128OfBytesLE cst16_offc20Atom.bytes 0 = 0xffffff0fffffff0effffff0dffffff0c#128 ∧
    word128OfBytesLE cst16_offca0Atom.bytes 0 = 0xfffefffe13120302fffefffefffefffe#128 ∧
    word128OfBytesLE cst16_offc80Atom.bytes 0 = 0xfffefffe11100100fffefffefffefffe#128 ∧
    word128OfBytesLE cst16_offc70Atom.bytes 0 = 0x11100100fffefffefffefffefffefffe#128 := by
  decide +kernel

/-! ## 3. `sHat` Setup Proof (`+0x349c .. +0x37f8`) -/

section SetupProof
attribute [local irreducible] FromSeedLoadedCtx shake256List

local macro "reg_eq" h:ident : tactic =>
  `(tactic| (rw [$h:ident]; try simp only [
    show ∀ a b : BitVec 64, Add.add a b = a + b from fun _ _ => rfl,
    show ∀ a b : BitVec 64, Sub.sub a b = a - b from fun _ _ => rfl,
    BitVec.ofNat_eq_ofNat, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd]; try rfl))

private theorem step_s_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) (hk : KeccakNeonContracts pl) (rb : MachineRegs)
    {sp : BitVec 64} {cap : Nat} {sigma : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x75b0 ≤ 2 ^ 64) (hcap : 1136 ≤ cap)
    (hrsp : rb.sp = sp) (hr26 : rb.x26 = sp + 0x2110#64) (hr29 : rb.x29 = sp + 0x7550#64)
    (hsig : sigma.length = 32)
    (hNext : ∀ rbK : MachineRegs,
      rbK.sp = sp → rbK.x19 = sp + 0x4410#64 → rbK.x26 = sp + 0x2110#64 →
      rbK.x29 = sp + 0x7550#64 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x35b4#64)
        (FromSeedLoadedCtx pl ∗ regsOwn rbK ∗ StackBelow sp cap ∗
         ptsToUninit (sp + 0x2730#64) 0x0180 ∗ ptsToUninit (sp + 0x4410#64) 0x0080 ∗
         ptsTo (sp + 0x6cf0#64) .full (shake256List 128 (sigma ++ [2#8])) ∗
         ptsTo (sp + 0x7190#64) .full (shake256List 128 (sigma ++ [1#8])) ∗
         ptsTo (sp + 0x7310#64) .full sigma ∗ ptsTo (sp + 0x7330#64) .full sigma ∗
         ptsToUninit (sp + 0x73e0#64) 0x0080 ∗
         ptsTo (sp + 0x7460#64) .full (shake256List 128 (sigma ++ [0#8])) ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x349c#64)
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗
       ptsToUninit (sp + 0x2730#64) 0x0180 ∗ ptsToUninit (sp + 0x4410#64) 0x0080 ∗
       ptsToUninit (sp + 0x6cf0#64) 0x0080 ∗ ptsToUninit (sp + 0x7190#64) 0x0080 ∗
       ptsTo (sp + 0x7310#64) .full sigma ∗ ptsToUninit (sp + 0x7330#64) 0x0020 ∗
       ptsToUninit (sp + 0x73e0#64) 0x0100 ∗ R) post := by
  rw [show rb =
      { rb with sp := sp, x26 := sp + 0x2110#64, x29 := sp + 0x7550#64 } by cases rb; simp_all]
  have hu_73e0 : ptsToUninit (sp + 0x73e0#64) 128 =
      (ptsToUninit (sp + 0x73e0#64) 16 ∗ ptsToUninit (sp + 0x73f0#64) 16 ∗
       ptsToUninit (sp + 0x7400#64) 1 ∗ ptsToUninit (sp + 0x7401#64) 16 ∗
       ptsToUninit (sp + 0x7411#64) 16 ∗ ptsToUninit (sp + 0x7421#64) 1 ∗
       ptsToUninit (sp + 0x7422#64) 16 ∗ ptsToUninit (sp + 0x7432#64) 16 ∗
       ptsToUninit (sp + 0x7442#64) 1 ∗ ptsToUninit (sp + 0x7443#64) 29) := by
    rw [show (128 : Nat) = 16 + (16 + (1 + (16 + (16 + (1 + (16 + (16 + (1 + 29)))))))) from rfl,
        sp_uninit_split sp 0x73e0 16 112, sp_uninit_split sp 0x73f0 16 96,
        sp_uninit_split sp 0x7400 1 95, sp_uninit_split sp 0x7401 16 79,
        sp_uninit_split sp 0x7411 16 63, sp_uninit_split sp 0x7421 1 62,
        sp_uninit_split sp 0x7422 16 46, sp_uninit_split sp 0x7432 16 30,
        sp_uninit_split sp 0x7442 1 29]
  have hu_7460 : ptsToUninit (sp + 0x7460#64) 128 =
      (ptsToUninit (sp + 0x7460#64) 32 ∗ ptsToUninit (sp + 0x7480#64) 32 ∗
       ptsToUninit (sp + 0x74a0#64) 32 ∗ ptsToUninit (sp + 0x74c0#64) 32) := by
    rw [show (128 : Nat) = 32 + (32 + (32 + 32)) from rfl,
        sp_uninit_split sp 0x7460 32 96, sp_uninit_split sp 0x7480 32 64,
        sp_uninit_split sp 0x74a0 32 32]
  rw [sigma_pair_sp sp 0x7310 .full hsig,
      show (0x0020 : Nat) = 16 + 16 from rfl, sp_uninit_split sp 0x7330 16 16,
      show (0x0080 : Nat) = 8 + (8 + (8 + (8 + 96))) from rfl,
      sp_uninit_split sp 0x4410 8 120, sp_uninit_split sp 0x4418 8 112,
      sp_uninit_split sp 0x4420 8 104, sp_uninit_split sp 0x4428 8 96,
      ptsToUninit_eq_uninitSlots16 sp 0x6cf0 8 (by decide),
      ptsToUninit_eq_uninitSlots16 sp 0x7190 8 (by decide),
      show (0x0100 : Nat) = 128 + 128 from rfl, sp_uninit_split sp 0x73e0 128 128,
      hu_73e0, hu_7460]
  dsimp only [uninitSlots16]
  refine with_kp_subAtom (start := 0x349c) (len := 0x00e0) (endOff := 0x357c)
    (sPrf01_sub pl) (by decide) fun plSub1 exitSub1 => ?_
  change Reaches _ (plSub1.atomAddr sPrf01Atom.id + 0#64) (CodeAtomLoaded sPrf01Atom plSub1 ∗ _) _
  sym_block to 0x00e0
  refine exitSub1 _ _ (by sep_cancel; exact Entails.refl _) ?_
  simp only [
    BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 33#64) = 33#64 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 128#64) = 128#64 from rfl,
    show (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).truncate 8 = 1#8 from rfl,
    show (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)).truncate 8 = 2#8 from rfl]
  refine forget_zero4_pair_sp sp 0x7460 ?_
  refine forget_zero8_sp sp 0x7190 ?_
  refine forget_zero8_sp sp 0x6cf0 ?_
  refine rw_sep_at (sigma_pair_sp sp 0x7310 .full hsig).symm ?_
  refine rw_sep_at (sigma_pair_sp sp 0x7330 .full hsig).symm ?_
  refine rw_sep_at (sigma_msg33_sp sp 0x73e0 0#8 hsig) ?_
  refine rw_sep_at (sigma_msg33_sp sp 0x7401 1#8 hsig) ?_
  refine rw_sep_at (sigma_msg33_sp sp 0x7422 2#8 hsig) ?_
  refine rw_sep_at (slicePair_sp sp 0x4410 (sp + 0x73e0#64) (sp + 0x7401#64) hsig) ?_
  refine bind_regs_at (by sep_cancel; exact Entails.refl _) fun rb1 hr1 => ?_
  have hm0 : (sigma ++ [0#8]).length = 33 := by simp [hsig]
  have hm1 : (sigma ++ [1#8]).length = 33 := by simp [hsig]
  have hm2 : (sigma ++ [2#8]).length = 33 := by simp [hsig]
  have hx0_1 : rb1.x0 = sp + 0x4410#64 := by reg_eq hr1
  have hx1_1 : rb1.x1 = sp + 0x7460#64 := by reg_eq hr1
  have hx2_1 : rb1.x2 = 128#64 := by reg_eq hr1
  have hx3_1 : rb1.x3 = sp + 0x7190#64 := by reg_eq hr1
  have hx4_1 : rb1.x4 = 128#64 := by reg_eq hr1
  have hsp_1 : rb1.sp = sp := by reg_eq hr1
  have hlen01 : (sigma ++ [0#8]).length = (sigma ++ [1#8]).length := by simp
  rw [show (keccakSlicePairBytes (sp + 0x73e0#64) (sigma ++ [0#8]).length
        (sp + 0x7401#64) (sigma ++ [0#8]).length) =
      keccakSlicePairBytes (sp + 0x73e0#64) (sigma ++ [0#8]).length
        (sp + 0x7401#64) (sigma ++ [1#8]).length by rw [hlen01]]
  refine step_kp_keccak2_1f hk (off := 0x357c)
    (descPtr := sp + 0x4410#64) (p0 := sp + 0x73e0#64) (p1 := sp + 0x7401#64)
    (out1 := sp + 0x7460#64) (out2 := sp + 0x7190#64)
    (msg0 := sigma ++ [0#8]) (msg1 := sigma ++ [1#8])
    rfl hpl.ven_357c hsp_1 hsp hcap
    hx0_1 hx1_1 hx2_1 hx3_1 hx4_1 hlen01 (by simp [hsig])
    (by rw [hm0]; exact sp_off_bnd (off := 0x73e0) (len := 33) hsp_hi)
    (by rw [hm1]; exact sp_off_bnd (off := 0x7401) (len := 33) hsp_hi)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hw_0x357c
    (by sep_cancel; exact Entails.refl _) fun rbK1 => ?_
  refine forget_ptsTo_at
    (addr := sp + 0x4410#64)
    (bs := keccakSlicePairBytes (sp + 0x73e0#64) (sigma ++ [0#8]).length
      (sp + 0x7401#64) (sigma ++ [1#8]).length) ?_
  rw [keccakSlicePairBytes_length]
  refine rw_sep_at (sp_uninit_split sp 0x4410 32 96).symm ?_
  have hK1_sp : (csRegs rb1 rbK1).sp = sp := by dsimp [csRegs]; exact hsp_1
  have hK1_19 : (csRegs rb1 rbK1).x19 = sp + 0x4410#64 := by dsimp [csRegs]; reg_eq hr1
  have hK1_20 : (csRegs rb1 rbK1).x20 = 33#64 := by dsimp [csRegs]; reg_eq hr1
  have hK1_21 : (csRegs rb1 rbK1).x21 = sp + 0x7422#64 := by dsimp [csRegs]; reg_eq hr1
  have hK1_26 : (csRegs rb1 rbK1).x26 = sp + 0x2110#64 := by dsimp [csRegs]; reg_eq hr1
  have hK1_29 : (csRegs rb1 rbK1).x29 = sp + 0x7550#64 := by dsimp [csRegs]; reg_eq hr1
  generalize hrbM : csRegs rb1 rbK1 = rbM at hK1_sp hK1_19 hK1_20 hK1_21 hK1_26 hK1_29 ⊢
  rw [show rbM =
      { rbM with sp := sp, x19 := sp + 0x4410#64, x20 := 33#64,
                 x21 := sp + 0x7422#64, x26 := sp + 0x2110#64, x29 := sp + 0x7550#64 } by
      cases rbM; simp_all]
  rw [show (0x0180 : Nat) = 8 + (8 + (8 + (8 + 352))) from rfl,
      sp_uninit_split sp 0x2730 8 376, sp_uninit_split sp 0x2738 8 368,
      sp_uninit_split sp 0x2740 8 360, sp_uninit_split sp 0x2748 8 352]
  rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm _ (FromSeedLoadedCtx pl), AtomSep.sepConj_assoc]
  refine with_kp_subAtom (start := 0x3580) (len := 0x0030) (endOff := 0x35b0)
    (sPrf2_sub pl) (by decide) fun plSub2 exitSub2 => ?_
  change Reaches _ (plSub2.atomAddr sPrf2Atom.id + 0#64) (CodeAtomLoaded sPrf2Atom plSub2 ∗ _) _
  sym_block to 0x0030
  refine exitSub2 _ _ (by sep_cancel; exact Entails.refl _) ?_
  simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 128#64) = 128#64 from rfl]
  refine rw_sep_at (slicePair_sp sp 0x2730 (sp + 0x7422#64) (sp + 0x7422#64) hsig) ?_
  refine bind_regs_at (by sep_cancel; exact Entails.refl _) fun rb2 hr2 => ?_
  have hx0_2 : rb2.x0 = sp + 0x2730#64 := by reg_eq hr2
  have hx1_2 : rb2.x1 = sp + 0x6cf0#64 := by reg_eq hr2
  have hx2_2 : rb2.x2 = 128#64 := by reg_eq hr2
  have hx3_2 : rb2.x3 = sp + 0x4410#64 := by reg_eq hr2
  have hx4_2 : rb2.x4 = 128#64 := by reg_eq hr2
  have hsp_2 : rb2.sp = sp := by reg_eq hr2
  have hlen02 : (sigma ++ [0#8]).length = (sigma ++ [2#8]).length := by simp
  rw [show keccakSlicePairBytes (sp + 0x7422#64) (sigma ++ [0#8]).length
        (sp + 0x7422#64) (sigma ++ [0#8]).length =
      keccakSlicePairBytes (sp + 0x7422#64) (sigma ++ [2#8]).length
        (sp + 0x7422#64) (sigma ++ [2#8]).length by rw [hlen02]]
  refine step_kp_keccak2_1f_single hk (off := 0x35b0)
    (descPtr := sp + 0x2730#64) (p := sp + 0x7422#64)
    (out1 := sp + 0x6cf0#64) (out2 := sp + 0x4410#64) (msg := sigma ++ [2#8])
    rfl hpl.ven_35b0 hsp_2 hsp hcap
    hx0_2 hx1_2 hx2_2 hx3_2 hx4_2 (by simp [hsig])
    (by rw [hm2]; exact sp_off_bnd (off := 0x7422) (len := 33) hsp_hi)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hw_0x35b0
    (by sep_cancel; exact Entails.refl _) fun rbK2 => ?_
  refine forget_ptsTo_at
    (addr := sp + 0x2730#64)
    (bs := keccakSlicePairBytes (sp + 0x7422#64) (sigma ++ [2#8]).length
      (sp + 0x7422#64) (sigma ++ [2#8]).length) ?_
  refine forget_ptsTo_at (addr := sp + 0x4410#64) (bs := shake256List 128 (sigma ++ [2#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x73e0#64) (bs := sigma ++ [0#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x7401#64) (bs := sigma ++ [1#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x7422#64) (bs := sigma ++ [2#8]) ?_
  rw [keccakSlicePairBytes_length, shake256List_length, hm0, hm1, hm2]
  refine rw_sep_at (sp_uninit_split sp 0x2730 32 352).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x7422 33 29).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x7401 33 62).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x73e0 33 95).symm ?_
  refine Reaches.mono_pre ?_
    (hNext (csRegs rb2 rbK2)
      (by dsimp [csRegs]; exact hsp_2)
      (by dsimp [csRegs]; reg_eq hr2)
      (by dsimp [csRegs]; reg_eq hr2)
      (by dsimp [csRegs]; reg_eq hr2))
  sep_cancel

private theorem step_s_rodata {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {prf0 prf1 prf2 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp : sp.toNat % 16 = 0)
    (hrsp : rb.sp = sp) (hr19 : rb.x19 = sp + 0x4410#64)
    (hr26 : rb.x26 = sp + 0x2110#64) (hr29 : rb.x29 = sp + 0x7550#64)
    (hp0 : prf0.length = 128) (hp1 : prf1.length = 128) (hp2 : prf2.length = 128)
    (hNext : ∀ rbS : MachineRegs,
      SLoopInv sp (pl.atomAddr zetaAtom.id) rbS →
      rbS.x1 = 0#64 → rbS.x4 = sp + 0x2730#64 →
      rbS.x8 = (sp + 0x2110#64) + 16#64 → rbS.x26 = sp + 0x2110#64 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x37f8#64)
        (FromSeedLoadedCtx pl ∗ regsOwn rbS ∗ cbd2CstSlots sp ∗
         ptsTo (sp + 0x2730#64) .full prf0 ∗ ptsTo (sp + 0x27b0#64) .full prf1 ∗
         ptsTo (sp + 0x2830#64) .full prf2 ∗ ptsToUninit (sp + 0x6cf0#64) 0x0080 ∗
         ptsToUninit (sp + 0x7190#64) 0x0080 ∗ ptsToUninit (sp + 0x7460#64) 0x0080 ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x35b4#64)
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗
       ptsToUninit (sp + 0x05e0#64) 0x0020 ∗ ptsToUninit (sp + 0x0770#64) 0x0160 ∗
       ptsToUninit (sp + 0x2730#64) 0x0180 ∗ ptsTo (sp + 0x6cf0#64) .full prf2 ∗
       ptsTo (sp + 0x7190#64) .full prf1 ∗ ptsTo (sp + 0x7460#64) .full prf0 ∗ R) post := by
  rw [show rb =
      { rb with sp := sp, x19 := sp + 0x4410#64,
                x26 := sp + 0x2110#64, x29 := sp + 0x7550#64 } by
      cases rb; simp_all]
  refine with_kp_subAtomRel (idx := 710) (start := 0x35b4) (len := 0x0244) (endOff := 0x37f8)
    (sRo_sub pl) (cbdRoAB_shiftPlSub pl) (by decide) fun exitSub => ?_
  let plSub := shiftPlSub pl (subRelId 710) generateKeypairAtom.id 0x35b4
  rw [show (0x0180 : Nat) = 0x0150 + 0x0030 from rfl,
      sp_uninit_split sp 0x2730 0x0150 0x0030]
  refine Reaches.mono_pre (P' :=
    CodeAtomLoaded sRoAtom plSub ∗
    regsOwn { rb with sp := sp, x19 := sp + 0x4410#64, x26 := sp + 0x2110#64, x29 := sp + 0x7550#64 } ∗
    cbdRo1 plSub ∗
    ptsToUninit (sp + 0x2730#64) 0x0150 ∗
    ptsTo (sp + 0x6cf0#64) .full prf2 ∗
    ptsTo (sp + 0x7190#64) .full prf1 ∗
    ptsTo (sp + 0x7460#64) .full prf0 ∗
    (cbdRo2 plSub ∗ keepFromSeedCtx pl ∗
     ptsToUninit (sp + 0x05e0#64) 0x0020 ∗ ptsToUninit (sp + 0x0770#64) 0x0160 ∗
     ptsToUninit (sp + 0x2880#64) 0x0030 ∗ R))
    (by sep_perm) ?_
  change Reaches _ (plSub.atomAddr sRoAtom.id + 0#64) _ _
  generalize hF1 : (cbdRo2 plSub ∗ keepFromSeedCtx pl ∗
     ptsToUninit (sp + 0x05e0#64) 0x0020 ∗ ptsToUninit (sp + 0x0770#64) 0x0160 ∗
     ptsToUninit (sp + 0x2880#64) 0x0030 ∗ R) = F1
  rw [ptsToUninit_eq_uninitSlots16 sp 0x2730 21 (by decide),
      oct_128_ptsTo sp 0x6cf0 .full hp2,
      oct_128_ptsTo sp 0x7190 .full hp1,
      oct_128_ptsTo sp 0x7460 .full hp0]
  dsimp only [uninitSlots16, cbdRo1]
  sym_block to 0x0134
  refine rw_sep_at (oct_128_ptsTo sp 0x2730 .full hp0).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x6cf0 .full hp2).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x7190 .full hp1).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x7460 .full hp0).symm ?_
  refine forget_ptsTo_at (addr := sp + 0x6cf0#64) (bs := prf2) ?_
  refine forget_ptsTo_at (addr := sp + 0x7190#64) (bs := prf1) ?_
  refine forget_ptsTo_at (addr := sp + 0x7460#64) (bs := prf0) ?_
  rw [hp0, hp1, hp2, ← hF1]
  refine Reaches.mono_pre (P' :=
    CodeAtomLoaded sRoAtom plSub ∗
    regsOwn _ ∗
    cbdRo2 plSub ∗
    ptsToUninit (sp + 0x05e0#64) 0x0020 ∗ ptsToUninit (sp + 0x0770#64) 0x0160 ∗
    ptsToUninit (sp + 0x27b0#64) 16 ∗ ptsToUninit (sp + 0x2880#64) 0x0030 ∗
    (keepFromSeedCtx pl ∗ ptsTo (sp + 0x2730#64) .full prf0 ∗
     ptsTo (sp + 0x27c0#64) .full (leBytes128 (word128OfBytesLE prf1 16)) ∗
     ptsTo (sp + 0x27d0#64) .full (leBytes128 (word128OfBytesLE prf1 32)) ∗
     ptsTo (sp + 0x27e0#64) .full (leBytes128 (word128OfBytesLE prf1 48)) ∗
     ptsTo (sp + 0x27f0#64) .full (leBytes128 (word128OfBytesLE prf1 64)) ∗
     ptsTo (sp + 0x2800#64) .full (leBytes128 (word128OfBytesLE prf1 80)) ∗
     ptsTo (sp + 0x2810#64) .full (leBytes128 (word128OfBytesLE prf1 96)) ∗
     ptsTo (sp + 0x2820#64) .full (leBytes128 (word128OfBytesLE prf1 112)) ∗
     ptsTo (sp + 0x2830#64) .full (leBytes128 (word128OfBytesLE prf2 0)) ∗
     ptsTo (sp + 0x2840#64) .full (leBytes128 (word128OfBytesLE prf2 16)) ∗
     ptsTo (sp + 0x2850#64) .full (leBytes128 (word128OfBytesLE prf2 32)) ∗
     ptsTo (sp + 0x2860#64) .full (leBytes128 (word128OfBytesLE prf2 48)) ∗
     ptsTo (sp + 0x2870#64) .full (leBytes128 (word128OfBytesLE prf2 64)) ∗
     ptsToUninit (sp + 0x6cf0#64) 0x0080 ∗ ptsToUninit (sp + 0x7190#64) 0x0080 ∗
     ptsToUninit (sp + 0x7460#64) 0x0080 ∗ R))
    (by sep_cancel) ?_
  generalize hF2 :
    (keepFromSeedCtx pl ∗ ptsTo (sp + 0x2730#64) .full prf0 ∗
     ptsTo (sp + 0x27c0#64) .full (leBytes128 (word128OfBytesLE prf1 16)) ∗
     ptsTo (sp + 0x27d0#64) .full (leBytes128 (word128OfBytesLE prf1 32)) ∗
     ptsTo (sp + 0x27e0#64) .full (leBytes128 (word128OfBytesLE prf1 48)) ∗
     ptsTo (sp + 0x27f0#64) .full (leBytes128 (word128OfBytesLE prf1 64)) ∗
     ptsTo (sp + 0x2800#64) .full (leBytes128 (word128OfBytesLE prf1 80)) ∗
     ptsTo (sp + 0x2810#64) .full (leBytes128 (word128OfBytesLE prf1 96)) ∗
     ptsTo (sp + 0x2820#64) .full (leBytes128 (word128OfBytesLE prf1 112)) ∗
     ptsTo (sp + 0x2830#64) .full (leBytes128 (word128OfBytesLE prf2 0)) ∗
     ptsTo (sp + 0x2840#64) .full (leBytes128 (word128OfBytesLE prf2 16)) ∗
     ptsTo (sp + 0x2850#64) .full (leBytes128 (word128OfBytesLE prf2 32)) ∗
     ptsTo (sp + 0x2860#64) .full (leBytes128 (word128OfBytesLE prf2 48)) ∗
     ptsTo (sp + 0x2870#64) .full (leBytes128 (word128OfBytesLE prf2 64)) ∗
     ptsToUninit (sp + 0x6cf0#64) 0x0080 ∗ ptsToUninit (sp + 0x7190#64) 0x0080 ∗
     ptsToUninit (sp + 0x7460#64) 0x0080 ∗ R) = F2
  rw [ptsToUninit_eq_uninitSlots16 sp 0x05e0 2 (by decide),
      ptsToUninit_eq_uninitSlots16 sp 0x0770 22 (by decide),
      ptsToUninit_eq_uninitSlots16 sp 0x2880 3 (by decide)]
  dsimp only [uninitSlots16, cbdRo2, FromSeedCbdRoCtxB]
  sym_block to 0x0244
  rw [← hF2]
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  obtain ⟨hd90, hd80, hd70, hd60, hd50, hd40, hd30, hd20, hd10, hd00, hcf0, hce0,
    hcd0, hcc0, hcb0, hca0, hc90, hc80, hc70, hc60, hc50, hc40, hc30, hc20⟩ := cst16_w128_eq
  simp only [hd90, hd80, hd70, hd60, hd50, hd40, hd30, hd20, hd10, hd00, hcf0, hce0,
    hcd0, hcc0, hcb0, hca0, hc90, hc80, hc70, hc60, hc50, hc40, hc30, hc20]
  refine rw_sep_at (oct_128_ptsTo sp 0x27b0 .full hp1).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x2830 .full hp2).symm ?_
  refine bind_regs_at (by sep_cancel; exact Entails.refl _) fun rbEnd hrEnd => ?_
  have hz0 := shiftPlSub_atomAddr_ne pl (subRelId 710) generateKeypairAtom.id zetaAtom.id 0x35b4 (by decide)
  have hz128 := shiftPlSub_resolve_atom pl (subRelId 710) generateKeypairAtom.id zetaAtom.id 0x35b4 128 (by decide)
  have hinv : SLoopInv sp (pl.atomAddr zetaAtom.id) rbEnd := by
    rw [hrEnd]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hz128,
      rfl, rfl, rfl, hz0, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx1 : rbEnd.x1 = 0#64 := by rw [hrEnd]
  have hx4 : rbEnd.x4 = sp + 0x2730#64 := by reg_eq hrEnd
  have hx8 : rbEnd.x8 = (sp + 0x2110#64) + 16#64 := by reg_eq hrEnd
  have hx26 : rbEnd.x26 = sp + 0x2110#64 := by rw [hrEnd]
  refine Reaches.mono_pre ?_ (hNext rbEnd hinv hx1 hx4 hx8 hx26)
  dsimp only [cbd2CstSlots]; sep_cancel

/-- Complete `sHat` setup (`+0x349c .. +0x37f8`). -/
theorem step_nttS_setup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) (hk : KeccakNeonContracts pl) (rb : MachineRegs)
    {sp : BitVec 64} {cap : Nat} {sigma : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x75b0 ≤ 2 ^ 64) (hcap : 1136 ≤ cap)
    (hrsp : rb.sp = sp) (hr26 : rb.x26 = sp + 0x2110#64) (hr29 : rb.x29 = sp + 0x7550#64)
    (hsig : sigma.length = 32)
    (hNext : ∀ rbS : MachineRegs,
      SLoopInv sp (pl.atomAddr zetaAtom.id) rbS →
      rbS.x1 = 0#64 → rbS.x4 = sp + 0x2730#64 →
      rbS.x8 = (sp + 0x2110#64) + 16#64 → rbS.x26 = sp + 0x2110#64 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x37f8#64)
        (FromSeedLoadedCtx pl ∗ regsOwn rbS ∗ StackBelow sp cap ∗ cbd2CstSlots sp ∗
         ptsTo (sp + 0x2730#64) .full (shake256List 128 (sigma ++ [0#8])) ∗
         ptsTo (sp + 0x27b0#64) .full (shake256List 128 (sigma ++ [1#8])) ∗
         ptsTo (sp + 0x2830#64) .full (shake256List 128 (sigma ++ [2#8])) ∗
         ptsToUninit (sp + 0x4410#64) 0x0080 ∗ ptsToUninit (sp + 0x6cf0#64) 0x0080 ∗
         ptsToUninit (sp + 0x7190#64) 0x0080 ∗ ptsTo (sp + 0x7310#64) .full sigma ∗
         ptsTo (sp + 0x7330#64) .full sigma ∗ ptsToUninit (sp + 0x73e0#64) 0x0100 ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x349c#64)
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗
       ptsToUninit (sp + 0x05e0#64) 0x0020 ∗ ptsToUninit (sp + 0x0770#64) 0x0160 ∗
       ptsToUninit (sp + 0x2730#64) 0x0180 ∗ ptsToUninit (sp + 0x4410#64) 0x0080 ∗
       ptsToUninit (sp + 0x6cf0#64) 0x0080 ∗ ptsToUninit (sp + 0x7190#64) 0x0080 ∗
       ptsTo (sp + 0x7310#64) .full sigma ∗ ptsToUninit (sp + 0x7330#64) 0x0020 ∗
       ptsToUninit (sp + 0x73e0#64) 0x0100 ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_s_prf hpl hk rb hsp hsp_hi hcap hrsp hr26 hr29 hsig
      (R := ptsToUninit (sp + 0x05e0#64) 0x0020 ∗ ptsToUninit (sp + 0x0770#64) 0x0160 ∗ R)
      fun rbK hspK h19K h26K h29K => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (step_s_rodata rbK hsp hspK h19K h26K h29K
      (shake256List_length 128 (sigma ++ [0#8]))
      (shake256List_length 128 (sigma ++ [1#8]))
      (shake256List_length 128 (sigma ++ [2#8]))
      (R := StackBelow sp cap ∗ ptsToUninit (sp + 0x4410#64) 0x0080 ∗
        ptsTo (sp + 0x7310#64) .full sigma ∗ ptsTo (sp + 0x7330#64) .full sigma ∗
        ptsToUninit (sp + 0x73e0#64) 0x0080 ∗ R)
      fun rbS hinv hx1 hx4 hx8 hx26 => ?_)
  refine rw_sep_at (sp_uninit_split sp 0x73e0 0x0080 0x0080).symm ?_
  refine Reaches.mono_pre ?_ (hNext rbS hinv hx1 hx4 hx8 hx26)
  sep_perm

end SetupProof

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttSSetup
