/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalarLoop -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalar
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath

/-!
# Verification of `EdwardsPoint::is_torsion_free` (`EdwardsMulTorsion`)

Proves `0-sorry` `AbiCallOk` contract (`LibsignalBinary`)
for
`EdwardsPoint::is_torsion_free` (`edwards_is_torsion_free_atom_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulTorsion

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 ptsToU128 sepExists
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edZero edOrderL edSmul)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  fe51Zero fe51One fe51MulSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid fe51EdZero fe51EdZero_valid
  edwardsCtEqSpec edwardsCtEqSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSpec edAddProjNielsSpec projLookupSelectSpec projLookupFromSpec
  edwardsMulScalarSpec edwardsIsTorsionFreeSpec
  projDoubleSym edAddProjNielsSym projLookupFromSym edwardsMulScalarSym edwardsCtEqSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  ptsTo_ed51_fields fe51Bytes_ptsToU128_eq with_roData_ptsTo
  lanon_0Atom_bytes_eq cst32Atom_props
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalarLoop (
  mulScalarCallOffsets csp_simd_iff reaches_bind_regs
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalar (
  edwards_mul_scalar_atom_ok
)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
  rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtomId
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
  cst32Atom
)

private theorem tf_atom_id_eq :
    rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom.id =
    rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtomId :=
  rfl

private theorem norm_callee_saved_gprs {rb rb' : MachineRegs}
    (hcs : CalleeSavedPreserved rb rb') :
    rb' = { rb' with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
      x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
      x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } := by
  rcases hcs with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _⟩
  cases rb'
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rfl

private theorem step_edwardsCtEq {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {nextPc : BitVec 64}
    {rb : MachineRegs} {cap : Nat} {post : BitVec 64 → SepProp}
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac)
    (ptA ptB : Ed51Point) (P Q : EdPoint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : AtomSep.ObjLink.relocSiteAt atom.relocs off =
      some { offset := off, kind := .call26, target := .sym edwardsCtEqSym false, addend := 0 })
    (hw0 : (Arm64.word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hpc : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 = nextPc)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 512 ≤ cap)
    (hok : AbiCallOk onExit (pl.callTarget atom.id off (.sym edwardsCtEqSym false))
      ctx (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q))
    (hx0 : rb.x0 = ptrA) (hx1 : rb.x1 = ptrB)
    (hptA : Ed51Valid ptA P) (hptB : Ed51Valid ptB Q)
    (hb_A : ptrA.toNat + 160 ≤ 2 ^ 64)
    (hb_B : ptrB.toNat + 160 ≤ 2 ^ 64)
    (hcont : ∀ (rb' : MachineRegs),
      CalleeSavedPreserved rb rb' →
      Reaches onExit nextPc
        (ctx ∗ regsOwn { rb' with
            x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
            x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
            x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗
         StackBelow rb.sp cap ∗
         (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q).post rb rb' ∗ R)
        post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
       ptsTo ptrA dqA (ed51Bytes ptA) ∗
       ptsTo ptrB dqB (ed51Bytes ptB) ∗ R)
      post := by
  have hpre :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
       ptsTo ptrA dqA (ed51Bytes ptA) ∗
       ptsTo ptrB dqB (ed51Bytes ptB) ∗ R) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
       (edwardsCtEqSpec ptrA ptrB dqA dqB ptA ptB P Q).pre rb ∗ R) := by
    dsimp only [edwardsCtEqSpec]
    refine AtomSep.sepConj_mono_right ctx (AtomSep.sepConj_mono_right (regsOwn rb)
      (AtomSep.sepConj_mono_right (StackBelow rb.sp cap) ?_))
    have hlhs :
        (ptsTo ptrA dqA (ed51Bytes ptA) ∗
         ptsTo ptrB dqB (ed51Bytes ptB) ∗ R) =
        ((ptsTo ptrA dqA (ed51Bytes ptA) ∗
          ptsTo ptrB dqB (ed51Bytes ptB)) ∗ R) := by
      simp only [AtomSep.sepConj_assoc]
    rw [hlhs]
    refine AtomSep.sepConj_mono_left R ?_
    simpa only [AtomSep.sepConj_assoc] using
      AtomSep.pure_sepConj_intro_left ⟨hx0, hx1, hptA, hptB, hb_A, hb_B⟩
        AtomSep.Entails.rfl
  refine Reaches.mono_pre hpre ?_
  refine AtomSep.ObjLink.step_atom_call26_frameX30
    (edwardsCtEqSpec_frameX30 ptrA ptrB dqA dqB ptA ptB P Q)
    hctx hrel rfl rfl rfl hw0 halign_atom hsp hcap hok
    (fun rb' hcs => ?_)
  dsimp only [edwardsCtEqSpec]
  rw [hpc, norm_callee_saved_gprs hcs]
  exact hcont rb' hcs

/-- Call-site byte offsets in `EdwardsPoint::is_torsion_free`. -/
@[expose] def isTorsionFreeCallOffsets : List Nat := [0x20, 0x64]

private def TorsionCalleeSaved (a b : MachineRegs) : Prop :=
  b.x20 = a.x20 ∧ b.x21 = a.x21 ∧ b.x22 = a.x22 ∧ b.x23 = a.x23 ∧
  b.x24 = a.x24 ∧ b.x25 = a.x25 ∧ b.x26 = a.x26 ∧ b.x27 = a.x27 ∧
  b.simd.v8.truncate 64 = a.simd.v8.truncate 64 ∧
  b.simd.v9.truncate 64 = a.simd.v9.truncate 64 ∧
  b.simd.v10.truncate 64 = a.simd.v10.truncate 64 ∧
  b.simd.v11.truncate 64 = a.simd.v11.truncate 64 ∧
  b.simd.v12.truncate 64 = a.simd.v12.truncate 64 ∧
  b.simd.v13.truncate 64 = a.simd.v13.truncate 64 ∧
  b.simd.v14.truncate 64 = a.simd.v14.truncate 64 ∧
  b.simd.v15.truncate 64 = a.simd.v15.truncate 64

private theorem ptsTo_pair128_eq (ptr : BitVec 64) (dq : Dfrac) (q0 q1 : BitVec 128) :
    ptsTo ptr dq (Arm64.leBytes128 q0 ++ Arm64.leBytes128 q1) =
      (ptsToU128 ptr dq q0 ∗ ptsToU128 (ptr + 16#64) dq q1) := by
  have hl : ∀ v : BitVec 128, (Arm64.leBytes128 v).length = 16 := fun _ => by simp [Arm64.leBytes128]
  dsimp only [ptsToU128]
  rw [AtomSep.ptsTo_append (by simp [hl]), hl]

private theorem ptsToUninit_352_prologue_split (b : BitVec 64) :
    ptsToUninit b 352 =
      (ptsToUninit b 160 ∗ ptsToUninit (b + 160#64) 32 ∗ ptsToUninit (b + 192#64) 8 ∗
       ptsToUninit (b + 200#64) 16 ∗ ptsToUninit (b + 216#64) 16 ∗ ptsToUninit (b + 232#64) 8 ∗
       ptsToUninit (b + 240#64) 32 ∗ ptsToUninit (b + 272#64) 8 ∗ ptsToUninit (b + 280#64) 16 ∗
       ptsToUninit (b + 296#64) 16 ∗ ptsToUninit (b + 312#64) 8 ∗
       ptsToUninit (b + 320#64) 16 ∗ ptsToUninit (b + 336#64) 16) := by
  rw [AtomSep.ptsToUninit_add (addr := b) (m := 336) (n := 16) (by decide),
      AtomSep.ptsToUninit_add (addr := b) (m := 320) (n := 16) (by decide),
      AtomSep.ptsToUninit_add (addr := b) (m := 312) (n := 8) (by decide),
      AtomSep.ptsToUninit_add (addr := b) (m := 296) (n := 16) (by decide),
      AtomSep.ptsToUninit_add (addr := b) (m := 280) (n := 16) (by decide),
      AtomSep.ptsToUninit_add (addr := b) (m := 272) (n := 8) (by decide),
      AtomSep.ptsToUninit_add (addr := b) (m := 240) (n := 32) (by decide),
      AtomSep.ptsToUninit_add (addr := b) (m := 232) (n := 8) (by decide),
      AtomSep.ptsToUninit_add (addr := b) (m := 216) (n := 16) (by decide),
      AtomSep.ptsToUninit_add (addr := b) (m := 200) (n := 16) (by decide),
      AtomSep.ptsToUninit_add (addr := b) (m := 192) (n := 8) (by decide),
      AtomSep.ptsToUninit_add (addr := b) (m := 160) (n := 32) (by decide)]
  simp only [AtomSep.sepConj_assoc]

private theorem ptsToUninit_352_frame (b : BitVec 64) :
    ptsToUninit b 352 =
      (ptsToUninit b 160 ∗ ptsToUninit (b + 160#64) 160 ∗
       ptsToUninit (b + 320#64) 16 ∗ ptsToUninit (b + 336#64) 16) := by
  rw [AtomSep.ptsToUninit_add (addr := b) (m := 336) (n := 16) (by decide),
      AtomSep.ptsToUninit_add (addr := b) (m := 320) (n := 16) (by decide),
      AtomSep.ptsToUninit_add (addr := b) (m := 160) (n := 160) (by decide)]
  simp only [AtomSep.sepConj_assoc]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 16384 in
/-- `AbiCallOk` contract for `EdwardsPoint::is_torsion_free`. -/
theorem edwards_is_torsion_free_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom pl)
    (hcode_mul : ctx ⊢ CodeAtomLoaded rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom pl)
    (hcode_radix16 : ctx ⊢ CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Atom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hven : ∀ off ∈ isTorsionFreeCallOffsets,
      pl.veneerAt rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom.id off = none := by
      decide)
    (hven_mul : ∀ off ∈ mulScalarCallOffsets,
      pl.veneerAt rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id off = none := by
      decide)
    (hsym_mul :
      pl.symAddr edwardsMulScalarSym =
        pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id := by
      decide)
    (hct_eq : ∀ ptrA ptrB dA dB ptA ptB Q R,
      AbiCallOk onExit (pl.symAddr edwardsCtEqSym) ctx (edwardsCtEqSpec ptrA ptrB dA dB ptA ptB Q R))
    (hproj_from : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projLookupFromSym) ctx (projLookupFromSpec dst src dIn p Q))
    (hproj_sel : ∀ dst tPtr dTab tab Q d,
      AbiCallOk onExit
        (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id)
        ctx (projLookupSelectSpec dst tPtr dTab tab Q d))
    (hadd_proj : ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctx (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom.id)
      ctx
      (edwardsIsTorsionFreeSpec selfPtr dqSelf pt P) := by
  have hmul_scalar_site : ∀ dst ptPtr scPtr dPt dSc p Q bs,
      AbiCallOk onExit
        (pl.callTarget rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom.id
          0x20 (.sym "_RNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mul" false))
        ctx (edwardsMulScalarSpec dst ptPtr scPtr dPt dSc p Q bs) := by
    intro dst ptPtr scPtr dPt dSc p Q bs
    have hs : pl.symAddr "_RNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mul" =
        pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id := by
      simpa [edwardsMulScalarSym] using hsym_mul
    simpa [LinkPlacement.callTarget, hven 0x20 (by decide), LinkPlacement.targetBase, hs] using
      edwards_mul_scalar_atom_ok dst ptPtr scPtr dPt dSc p Q bs
        hcode_mul hcode_radix16 hro_one hven_mul hproj_from hproj_sel hadd_proj hdouble hmul
  have hct_eq_site : ∀ ptrA ptrB dA dB ptA ptB Q R,
      AbiCallOk onExit
        (pl.callTarget rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom.id
          0x64 (.sym "_RNvXsd_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtCs7kxhSvIOAtE_6subtle14ConstantTimeEq5ct_eq" false))
        ctx (edwardsCtEqSpec ptrA ptrB dA dB ptA ptB Q R) := by
    intro ptrA ptrB dA dB ptA ptB Q R
    simpa [LinkPlacement.callTarget, hven 0x64 (by decide), LinkPlacement.targetBase, edwardsCtEqSym] using
      hct_eq ptrA ptrB dA dB ptA ptB Q R
  obtain ⟨hcst_len, hcst_eval, hcst_lt⟩ := cst32Atom_props
  apply AbiCallOk.of_exact_stack
  intro rb hsp_al
  dsimp only [edwardsIsTorsionFreeSpec]
  sym_open_inv as ⟨hx0, hpt_val, hself_bnd⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx0 hsp_al
  subst x0
  refine with_roData_ptsTo cst32Atom hro_cst32 rfl (by decide) fun _hal_cst hcst_bnd => ?_
  sym_stack_alloc 352
  dsimp only at hsp_bound ⊢
  rw [ptsToUninit_352_prologue_split (sp - 352#64)]
  sym_block
  have hsub_sp : (sp - 352#64).toNat = sp.toNat - 352 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 352 ≤ sp.toNat; omega)
  have hb_sp0 : (sp - 352#64).toNat + 160 ≤ 2 ^ 64 := by
    have := sp.isLt; rw [hsub_sp]; omega
  have hb_sp160 : (sp - 352#64 + 160#64).toNat + 160 ≤ 2 ^ 64 := by
    have := sp.isLt; rw [BitVec.toNat_add, hsub_sp, BitVec.toNat_ofNat]
    have hm : (sp.toNat - 352 + 160 % 2 ^ 64) % 2 ^ 64 = sp.toNat - 352 + 160 :=
      Nat.mod_eq_of_lt (by omega)
    omega
  have hcst_bnd64 : (pl.atomAddr cst32Atom.id).toNat + 32 ≤ 2 ^ 64 := by
    dsimp only [cst32Atom] at hcst_bnd ⊢; omega
  have hctx_cst : (ctx ∗ ptsTo (pl.atomAddr cst32Atom.id) .discarded cst32Atom.bytes) ⊢ ctx :=
    AtomSep.sepConj_elim_left _ _
  have hcode_cst := AtomSep.Entails.trans hctx_cst hcode
  sym_call (AbiCallOk.mono_ctx hctx_cst
    (hmul_scalar_site (sp - 352#64) selfPtr (pl.atomAddr cst32Atom.id) dqSelf .discarded pt P cst32Atom.bytes))
  clear hcode_cst hctx_cst
  sym_open_inv as ⟨mulOut, hmulOut_raw⟩
  refine Reaches.mono_pre (AtomSep.sepConj_mono_right ctx (AtomSep.sepConj_elim_right _ _)) ?_
  have hmulOut : Ed51Valid mulOut (edSmul edOrderL P) := by rwa [hcst_eval] at hmulOut_raw
  refine with_roData_ptsTo lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom hro_one rfl (by decide) fun _hal_one _hone_bnd => ?_
  conv =>
    arg 3
    rw [lanon_0Atom_bytes_eq,
        fe51Bytes_ptsToU128_eq (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id) .discarded fe51One]
  sym_block
  rw [ptsTo_pair128_eq (sp - 352#64 + 160#64) .full,
      ptsTo_pair128_eq (sp - 352#64 + 240#64) .full]
  simp only [BitVec.add_assoc]
  have hjoin_zero :
      (ptsToU128 (sp - 352#64 + 160#64) .full (fe51Zero.l1 ++ fe51Zero.l0) ∗
       ptsToU128 (sp - 352#64 + 176#64) .full (fe51Zero.l3 ++ fe51Zero.l2) ∗
       ptsToU64 (sp - 352#64 + 192#64) .full fe51Zero.l4 ∗
       ptsToU128 (sp - 352#64 + 200#64) .full (fe51One.l1 ++ fe51One.l0) ∗
       ptsToU128 (sp - 352#64 + 216#64) .full (fe51One.l3 ++ fe51One.l2) ∗
       ptsToU64 (sp - 352#64 + 232#64) .full fe51One.l4 ∗
       ptsToU128 (sp - 352#64 + 240#64) .full (fe51One.l1 ++ fe51One.l0) ∗
       ptsToU128 (sp - 352#64 + 256#64) .full (fe51One.l3 ++ fe51One.l2) ∗
       ptsToU64 (sp - 352#64 + 272#64) .full fe51One.l4 ∗
       ptsToU128 (sp - 352#64 + 280#64) .full (fe51Zero.l1 ++ fe51Zero.l0) ∗
       ptsToU128 (sp - 352#64 + 296#64) .full (fe51Zero.l3 ++ fe51Zero.l2) ∗
       ptsToU64 (sp - 352#64 + 312#64) .full fe51Zero.l4) =
      ptsTo (sp - 352#64 + 160#64) .full (ed51Bytes fe51EdZero) := by
    rw [ptsTo_ed51_fields (sp - 352#64 + 160#64) .full fe51EdZero]
    dsimp only [fe51EdZero]
    rw [fe51Bytes_ptsToU128_eq (sp - 352#64 + 160#64) .full fe51Zero,
        fe51Bytes_ptsToU128_eq (sp - 352#64 + 160#64 + 40#64) .full fe51One,
        fe51Bytes_ptsToU128_eq (sp - 352#64 + 160#64 + 80#64) .full fe51One,
        fe51Bytes_ptsToU128_eq (sp - 352#64 + 160#64 + 120#64) .full fe51Zero]
    simp only [BitVec.add_assoc, AtomSep.sepConj_assoc]; rfl
  have hjoin_ro1 :=
    (fe51Bytes_ptsToU128_eq (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id) .discarded fe51One).symm
  sep_rw [hjoin_ro1]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  apply reaches_bind_regs; intro rbCt hrbCt
  sep_rw [hjoin_zero]
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rbCt ∗ StackBelow (sp - 352#64) 4496 ∗
          ptsTo (sp - 352#64) .full (ed51Bytes mulOut) ∗
          ptsTo (sp - 352#64 + 160#64) .full (ed51Bytes fe51EdZero) ∗
          ptsTo (sp - 352#64 + 320#64) .full (Arm64.leBytes64 x29 ++ Arm64.leBytes64 x30) ∗
          ptsTo (sp - 352#64 + 336#64) .full (Arm64.leBytes64 x28 ++ Arm64.leBytes64 x19) ∗
          ptsTo selfPtr dqSelf (ed51Bytes pt))
    (by sep_perm) ?_
  rw [hrbCt]; clear hrbCt rbCt
  have hsp_sub_al : (sp - 352#64).toNat % 16 = 0 := by rw [hsub_sp]; omega
  try rw [← tf_atom_id_eq]
  refine step_edwardsCtEq
    (sp - 352#64) (sp - 352#64 + 160#64) .full .full mulOut fe51EdZero (edSmul edOrderL P) edZero
    hcode (by decide) (by decide) (by decide)
    (nextPc := pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom.id + 0x68#64)
    (by rw [BitVec.add_assoc]; exact congrArg _ rfl)
    hsp_sub_al (by decide)
    (hct_eq_site (sp - 352#64) (sp - 352#64 + 160#64) .full .full mulOut fe51EdZero (edSmul edOrderL P) edZero)
    rfl rfl hmulOut fe51EdZero_valid hb_sp0 hb_sp160
    (fun rb68 hcs68 => ?_)
  dsimp only [edwardsCtEqSpec]
  sym_open_inv as ⟨hx0_ret⟩
  sym_block
  apply reaches_bind_regs; intro rbExit hrbExit
  have hsimd_exit : TorsionCalleeSaved
      { x0 := selfPtr, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7,
        x8 := x8, x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14,
        x15 := x15, x16 := x16, x17 := x17, x18 := x18, x19 := x19, x20 := x20, x21 := x21,
        x22 := x22, x23 := x23, x24 := x24, x25 := x25, x26 := x26, x27 := x27, x28 := x28,
        x29 := x29, x30 := x30, sp := sp, pstate := pstate, fpsr := fpsr, simd := simd }
      rbExit := by
    rw [hrbExit]; clear hrbExit
    simp only [csp_simd_iff, TorsionCalleeSaved] at *
    simp only [*, and_self]
  obtain ⟨hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hsimd_exit
  have hx0_exit : rbExit.x0 = if edSmul edOrderL P == edZero then 1#64 else 0#64 := by
    rw [hrbExit]; dsimp only; rw [hx0_ret]
    cases hbeq : (edSmul edOrderL P == edZero)
    · have hne : edSmul edOrderL P ≠ edZero := beq_eq_false_iff_ne.mp hbeq
      simp only [decide_eq_false hne]; decide
    · have heq : edSmul edOrderL P = edZero := beq_iff_eq.mp hbeq
      simp only [decide_eq_true heq]; decide
  refine Reaches.bupd_left
    (Q := StackBelow (sp - 352#64) 4496 ∗
          ptsToUninit (sp - 352#64) 352 ∗
          ctx ∗ regsOwn rbExit ∗
          ptsTo selfPtr dqSelf (ed51Bytes pt))
    (by
      rw [ptsToUninit_352_frame (sp - 352#64)]
      sep_frame <;> simp [EdwardsDefs.length_ed51Bytes, Arm64.leBytes64])
    (AtomSep.Reaches.free_stack_frame_uninit_eq hsp_bound (by rfl : 4496 + 352 = 4848) ?_)
  rw [hrbExit] at hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15 ⊢
  refine Reaches.mono_post
    (post' := fun pc' =>
      ⌜pc' = x30⌝ ∗
      sepExists fun rb' =>
        ⌜CalleeSavedPreserved
          { x0 := selfPtr, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7,
            x8 := x8, x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14,
            x15 := x15, x16 := x16, x17 := x17, x18 := x18, x19 := x19, x20 := x20, x21 := x21,
            x22 := x22, x23 := x23, x24 := x24, x25 := x25, x26 := x26, x27 := x27, x28 := x28,
            x29 := x29, x30 := x30, sp := sp, pstate := pstate, fpsr := fpsr, simd := simd } rb'⌝ ∗
        regsOwn rb' ∗ StackBelow sp 4848 ∗
        ⌜rb'.x0 = rbExit.x0⌝ ∗
        ptsTo selfPtr dqSelf (ed51Bytes pt))
    ?hpost ?hreach
  case hreach =>
    rw [hrbExit]
    sym_ret
  case hpost =>
    intro pc'
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_))
    refine AtomSep.sepConj_mono_left _ ?_
    rw [hx0_exit]
    exact AtomSep.Entails.rfl

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulTorsion
