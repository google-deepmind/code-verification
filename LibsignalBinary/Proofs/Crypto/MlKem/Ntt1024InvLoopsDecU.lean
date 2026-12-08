/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvSlice

/-!
# Kyber-1024 `dec u'` `InvNTT` Loops (`len = 2`, `len = 4`) (`Ntt1024InvLoopsDecU`)

Proves the 16-iteration `len = 2` (`subAtom 4004`, `+0xa538..+0xa5a0`) and `len = 4` (`subAtom 4005`,
`+0xa5ac..+0xa604`) `invert_ntt_montgomery` NEON loops for `u'` in `kyber_decapsulate` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsDecU

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Reaches MachineRegs regsOwn sepConj)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.MLKEM (Poly16 neonInvNttStage16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  polyVecSlots loopPairInv polyPairRange_uncons
  tbl_zetaAtom_layer2 tbl_zetaAtom_layer4
  invNttLayer2VecPair_eq_asm invNttLayer4VecPair_eq_asm
  polyVec128_neonInvNttStage16_len2 polyVec128_neonInvNttStage16_len4
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV (
  zetaAtom_ptsToU64 zetaAtom_ptsToU32 lift_invLoop_subslice step_invLoop16
  inv_addr16 inv_neg16 inv_step32_16a inv_step32_16b inv_sub8a inv_sub8b inv_sub4a inv_sub4b
  inv_bne_120_eq inv_bne_60_eq inv_mem_u64 inv_mem_u32
)

/-! ## 1. `dec u'` `len = 2` (`subAtom 4004`, `+0xa538..+0xa5a0`) -/

@[expose] def decUL2Atom : AtomSep.ObjLink.CodeAtom :=
  subAtom 4004 (lit_slice_bytes% kyberDecapsNeonAtom 0xa538 0x68)
theorem decUL2Atom_len : decUL2Atom.bytes.length = 0x68 := by decide +kernel
theorem decUL2Atom_norel : decUL2Atom.relocs = [] := rfl
theorem decUL2Atom_align : Nat.max decUL2Atom.align 4 % 4 = 0 := rfl

@[expose] def InvDecUL2RegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧
  rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧ rb.x8 = rb0.x8 ∧ rb.x10 = rb0.x10 ∧ rb.x11 = rb0.x11 ∧ rb.x12 = rb0.x12 ∧
  rb.x13 = rb0.x13 ∧ rb.x14 = rb0.x14 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧ rb.x19 = rb0.x19 ∧
  rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧
  rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp ∧
  rb.simd.v0 = rb0.simd.v0 ∧ rb.simd.v2 = rb0.simd.v2 ∧ rb.simd.v7 = rb0.simd.v7 ∧ rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧ rb.simd.v10 = rb0.simd.v10 ∧
  rb.simd.v11 = rb0.simd.v11 ∧ rb.simd.v12 = rb0.simd.v12 ∧ rb.simd.v13 = rb0.simd.v13 ∧ rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15 ∧ rb.simd.v16 = rb0.simd.v16 ∧
  rb.simd.v18 = rb0.simd.v18 ∧ rb.simd.v19 = rb0.simd.v19 ∧ rb.simd.v20 = rb0.simd.v20 ∧ rb.simd.v21 = rb0.simd.v21 ∧ rb.simd.v22 = rb0.simd.v22 ∧ rb.simd.v23 = rb0.simd.v23 ∧
  rb.simd.v24 = rb0.simd.v24 ∧ rb.simd.v25 = rb0.simd.v25 ∧ rb.simd.v26 = rb0.simd.v26 ∧ rb.simd.v27 = rb0.simd.v27 ∧ rb.simd.v28 = rb0.simd.v28 ∧ rb.simd.v29 = rb0.simd.v29 ∧
  rb.simd.v30 = rb0.simd.v30 ∧ rb.simd.v31 = rb0.simd.v31
theorem InvDecUL2RegsPreserved_refl (rb : MachineRegs) : InvDecUL2RegsPreserved rb rb := by simp [InvDecUL2RegsPreserved]
theorem InvDecUL2RegsPreserved_trans {a b c : MachineRegs} (h1 : InvDecUL2RegsPreserved a b) (h2 : InvDecUL2RegsPreserved b c) :
    InvDecUL2RegsPreserved a c := by simp only [InvDecUL2RegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

theorem decUL2_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (uBase : BitVec 64)
    (dot : Poly16) (hdot : dot.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hw0 : rb.x0.truncate 16 = 20159#16) (hx1 : rb.x1 = pl.atomAddr zetaAtom.id)
    (hx9 : rb.x9 = uBase + 16#64) (hx15 : rb.x15 = 248#64)
    (hv11 : rb.simd.v11 = dup8x16 1024#16) (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv18 : rb.simd.v18 = dup8x16 62209#16)
    (hv22 : rb.simd.v22 = 0x01000100050405040302030207060706#128)
    (hv23 : rb.simd.v23 = dup8x16 0xf2ff#16)
    (hnext : ∀ rb', InvDecUL2RegsPreserved rb rb' →
      rb'.x9 = uBase + 528#64 → rb'.x15 = 120#64 → rb'.simd.v17 = dup8x16 20159#16 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa5a0#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots uBase .full (neonInvNttStage16 2 127 true dot).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa538#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots uBase .full dot ∗ R) post := by
  refine lift_invLoop_subslice kyberDecapsNeonAtom_bytes_len (bs := decUL2Atom.bytes)
    (idx := 4004) (start := 0xa538) (len := 0x68) (endOff := 0xa5a0) (hrun := fun plCode hback => ?_)
  have hsub : subAtom 4004 decUL2Atom.bytes = decUL2Atom := rfl
  rw [hsub] at hback ⊢
  refine step_invLoop16 InvDecUL2RegsPreserved_refl (fun _ _ _ => InvDecUL2RegsPreserved_trans)
    (Const := fun r => r.x0.truncate 16 = 20159#16 ∧ r.x1 = pl.atomAddr zetaAtom.id ∧
      r.simd.v11 = dup8x16 1024#16 ∧ r.simd.v16 = dup8x16 3329#16 ∧ r.simd.v18 = dup8x16 62209#16 ∧
      r.simd.v22 = 0x01000100050405040302030207060706#128 ∧ r.simd.v23 = dup8x16 0xf2ff#16)
    (Var := fun i r => r.x9 = uBase + BitVec.ofNat 64 (32 * i + 16) ∧
      r.x15 = BitVec.ofNat 64 (248 - 8 * i))
    (Extra := fun _ r => r.simd.v17 = dup8x16 20159#16)
    (fun _ _ hp hc => by simp only [InvDecUL2RegsPreserved] at hp; simp [hp, hc])
    (fun iter hiter rb ⟨hw0, hx1, hv11, hv16, hv18, hv22, hv23⟩ ⟨hx9, hx15⟩ hstep => ?_)
    ⟨hw0, hx1, hv11, hv16, hv18, hv22, hv23⟩ ⟨hx9, hx15⟩
    (fun rb' hp ⟨hx9', hx15'⟩ hv17' => hback _ _ _ (hnext rb' hp hx9' hx15' hv17'))
  rw [(BitVec.add_zero (plCode.atomAddr decUL2Atom.id)).symm]
  dsimp only [loopPairInv]
  rw [polyPairRange_uncons hiter, inv_addr16 uBase iter, ← inv_neg16 iter hiter,
      AtomSep.extract_pers_eq (zetaAtom_ptsToU64 pl hiter)]
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩
  cases sv
  dsimp only at hw0 hx1 hx9 hx15 hv11 hv16 hv18 hv22 hv23 ⊢
  subst hx1; subst hx9; subst hx15; subst hv11; subst hv16; subst hv18; subst hv22; subst hv23
  sym_inv_seg decUL2Atom decUL2Atom_len decUL2Atom_norel decUL2Atom_align to 0x64
  have hasm := invNttLayer2VecPair_eq_asm
    (PolyVec128 dot ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩)
    (PolyVec128 dot ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) (127 - 4 * iter)
  have hfst := congrArg Prod.fst hasm; have hsnd := congrArg Prod.snd hasm
  dsimp only at hfst hsnd
  have hpv := polyVec128_neonInvNttStage16_len2 hdot hiter; dsimp only at hpv
  simp only [hw0, tbl_zetaAtom_layer2 hiter]
  try rw [inv_step32_16a uBase iter]
  try rw [inv_step32_16b iter]
  try rw [inv_sub8a iter hiter]
  try rw [inv_sub8b iter hiter]
  rw [hfst, hsnd, ← hpv.1, ← hpv.2, inv_neg16 iter hiter, ← inv_addr16 uBase iter,
      inv_mem_u64 pl uBase dot _ hiter _]
  sym_branch hbne
  · rw [inv_bne_120_eq hiter, decide_eq_true_eq] at hbne
    simp only [hbne, ↓reduceIte] at hstep; rw [BitVec.add_zero]
    exact hstep _ (by simp [InvDecUL2RegsPreserved]) ⟨rfl, rfl⟩ rfl
  · rw [inv_bne_120_eq hiter, decide_eq_false_iff_not] at hbne
    simp only [hbne, ↓reduceIte] at hstep
    exact hstep _ (by simp [InvDecUL2RegsPreserved]) ⟨rfl, rfl⟩ rfl

/-! ## 2. `dec u'` `len = 4` (`subAtom 4005`, `+0xa5ac..+0xa604`) -/

@[expose] def decUL4Atom : AtomSep.ObjLink.CodeAtom :=
  subAtom 4005 (lit_slice_bytes% kyberDecapsNeonAtom 0xa5ac 0x58)
theorem decUL4Atom_len : decUL4Atom.bytes.length = 0x58 := by decide +kernel
theorem decUL4Atom_norel : decUL4Atom.relocs = [] := rfl
theorem decUL4Atom_align : Nat.max decUL4Atom.align 4 % 4 = 0 := rfl

@[expose] def InvDecUL4RegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧
  rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧ rb.x8 = rb0.x8 ∧ rb.x10 = rb0.x10 ∧ rb.x11 = rb0.x11 ∧ rb.x12 = rb0.x12 ∧
  rb.x13 = rb0.x13 ∧ rb.x14 = rb0.x14 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧ rb.x19 = rb0.x19 ∧
  rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧
  rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp ∧
  rb.simd.v0 = rb0.simd.v0 ∧ rb.simd.v2 = rb0.simd.v2 ∧ rb.simd.v7 = rb0.simd.v7 ∧ rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧ rb.simd.v10 = rb0.simd.v10 ∧
  rb.simd.v11 = rb0.simd.v11 ∧ rb.simd.v12 = rb0.simd.v12 ∧ rb.simd.v13 = rb0.simd.v13 ∧ rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15 ∧ rb.simd.v16 = rb0.simd.v16 ∧
  rb.simd.v17 = rb0.simd.v17 ∧ rb.simd.v18 = rb0.simd.v18 ∧ rb.simd.v19 = rb0.simd.v19 ∧ rb.simd.v20 = rb0.simd.v20 ∧ rb.simd.v21 = rb0.simd.v21 ∧ rb.simd.v22 = rb0.simd.v22 ∧
  rb.simd.v23 = rb0.simd.v23 ∧ rb.simd.v24 = rb0.simd.v24 ∧ rb.simd.v25 = rb0.simd.v25 ∧ rb.simd.v26 = rb0.simd.v26 ∧ rb.simd.v27 = rb0.simd.v27 ∧ rb.simd.v28 = rb0.simd.v28 ∧
  rb.simd.v29 = rb0.simd.v29 ∧ rb.simd.v30 = rb0.simd.v30 ∧ rb.simd.v31 = rb0.simd.v31
theorem InvDecUL4RegsPreserved_refl (rb : MachineRegs) : InvDecUL4RegsPreserved rb rb := by simp [InvDecUL4RegsPreserved]
theorem InvDecUL4RegsPreserved_trans {a b c : MachineRegs} (h1 : InvDecUL4RegsPreserved a b) (h2 : InvDecUL4RegsPreserved b c) :
    InvDecUL4RegsPreserved a c := by simp only [InvDecUL4RegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

theorem decUL4_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (uBase : BitVec 64)
    (p1 : Poly16) (hp1 : p1.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx1 : rb.x1 = pl.atomAddr zetaAtom.id) (hx9 : rb.x9 = uBase + 16#64) (hx15 : rb.x15 = 124#64)
    (hv2 : rb.simd.v2 = 0x01000100010001000302030203020302#128)
    (hv16 : rb.simd.v16 = dup8x16 3329#16) (hv18 : rb.simd.v18 = dup8x16 62209#16)
    (hnext : ∀ rb', InvDecUL4RegsPreserved rb rb' → rb'.x9 = uBase + 528#64 → rb'.x15 = 60#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa604#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗ RODataAtomLoaded zetaAtom pl ∗
          polyVecSlots uBase .full (neonInvNttStage16 4 63 false p1).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa5ac#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗ RODataAtomLoaded zetaAtom pl ∗
        polyVecSlots uBase .full p1 ∗ R) post := by
  refine lift_invLoop_subslice kyberDecapsNeonAtom_bytes_len (bs := decUL4Atom.bytes)
    (idx := 4005) (start := 0xa5ac) (len := 0x58) (endOff := 0xa604) (hrun := fun plCode hback => ?_)
  have hsub : subAtom 4005 decUL4Atom.bytes = decUL4Atom := rfl
  rw [hsub] at hback ⊢
  refine step_invLoop16 InvDecUL4RegsPreserved_refl (fun _ _ _ => InvDecUL4RegsPreserved_trans)
    (Const := fun r => r.x1 = pl.atomAddr zetaAtom.id ∧
      r.simd.v2 = 0x01000100010001000302030203020302#128 ∧
      r.simd.v16 = dup8x16 3329#16 ∧ r.simd.v18 = dup8x16 62209#16)
    (Var := fun i r => r.x9 = uBase + BitVec.ofNat 64 (32 * i + 16) ∧
      r.x15 = BitVec.ofNat 64 (124 - 4 * i))
    (Extra := fun _ _ => True)
    (fun _ _ hp hc => by simp only [InvDecUL4RegsPreserved] at hp; simp [hp, hc])
    (fun iter hiter rb ⟨hx1, hv2, hv16, hv18⟩ ⟨hx9, hx15⟩ hstep => ?_)
    ⟨hx1, hv2, hv16, hv18⟩ ⟨hx9, hx15⟩
    (fun rb' hp ⟨hx9', hx15'⟩ _ => hback _ _ _ (hnext rb' hp hx9' hx15'))
  rw [(BitVec.add_zero (plCode.atomAddr decUL4Atom.id)).symm]
  dsimp only [loopPairInv]
  rw [polyPairRange_uncons hiter, inv_addr16 uBase iter, ← inv_neg16 iter hiter,
      AtomSep.extract_pers_eq (zetaAtom_ptsToU32 pl hiter)]
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩
  cases sv
  dsimp only at hx1 hx9 hx15 hv2 hv16 hv18 ⊢
  subst hx1; subst hx9; subst hx15; subst hv2; subst hv16; subst hv18
  sym_inv_seg decUL4Atom decUL4Atom_len decUL4Atom_norel decUL4Atom_align to 0x54
  have hasm := invNttLayer4VecPair_eq_asm
    (PolyVec128 p1 ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩)
    (PolyVec128 p1 ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) (63 - 2 * iter)
  have hfst := congrArg Prod.fst hasm; have hsnd := congrArg Prod.snd hasm
  dsimp only at hfst hsnd
  have hpv := polyVec128_neonInvNttStage16_len4 hp1 hiter; dsimp only at hpv
  simp only [tbl_zetaAtom_layer4 hiter]
  try rw [inv_step32_16a uBase iter]
  try rw [inv_step32_16b iter]
  try rw [inv_sub4a iter hiter]
  try rw [inv_sub4b iter hiter]
  rw [hfst, hsnd, ← hpv.1, ← hpv.2, inv_neg16 iter hiter, ← inv_addr16 uBase iter,
      inv_mem_u32 pl uBase p1 _ hiter _]
  sym_branch hbne
  · rw [inv_bne_60_eq hiter, decide_eq_true_eq] at hbne
    simp only [hbne, ↓reduceIte] at hstep; rw [BitVec.add_zero]
    exact hstep _ (by simp [InvDecUL4RegsPreserved]) ⟨rfl, rfl⟩ trivial
  · rw [inv_bne_60_eq hiter, decide_eq_false_iff_not] at hbne
    simp only [hbne, ↓reduceIte] at hstep
    exact hstep _ (by simp [InvDecUL4RegsPreserved]) ⟨rfl, rfl⟩ trivial

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsDecU
