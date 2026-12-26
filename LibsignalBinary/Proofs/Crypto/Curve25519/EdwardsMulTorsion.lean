/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalar -- proof-setup: allow-public-import
import GeneratedLean.VDec.C25519V5EdIsTorsionFreeDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import ProofLib.Arm64.V5

/-!
# Verification of `EdwardsPoint::is_torsion_free` (`EdwardsMulTorsion`)

Proves `0-sorry` `AbiCallOk` contract `edwards_is_torsion_free_atom_ok` (`LibsignalBinary`)
via ProofLib V5 (`MidProg` / `wpProgCall`) over `GeneratedLean.VDec.C25519V5EdIsTorsionFreeDecomp`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulTorsion

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails emp
  ptsTo ptsToUninit sepExists sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edZero edOrderL edSmul leBytesToNat)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (fe51One fe51Bytes fe51MulSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid fe51EdZero fe51EdZero_valid edwardsCtEqSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSpec edAddProjNielsSpec projLookupSelectSpec projLookupFromSpec
  edwardsMulScalarSpec edwardsIsTorsionFreeSpec
  projDoubleSym edAddProjNielsSym projLookupFromSym edwardsMulScalarSym edwardsCtEqSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  fe51Bytes_ptsTo16_eq ptsTo_ed51_fe51EdZero_16 roDataAtomLoaded_ptsTo_bounds
  lanon_0Atom_bytes_eq cst32Atom_props slot_bnd_of_le bupd_uninit
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalar (
  mulScalarCallOffsets edwards_mul_scalar_atom_ok
)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
  rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
  cst32Atom
)
open GeneratedLean.VDec.C25519V5EdIsTorsionFreeDecomp (
  c25519EdIsTorsionFree_cc c25519EdIsTorsionFree_ccTable c25519EdIsTorsionFree_hints
  c25519EdIsTorsionFree_l1 c25519EdIsTorsionFree_l2 c25519EdIsTorsionFree_lowerSoundWith
)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5

/-- Call-site byte offsets in `EdwardsPoint::is_torsion_free`. -/
@[expose] def isTorsionFreeCallOffsets : List Nat := [0x20, 0x64]

private abbrev tfAtom :=
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom

private abbrev oneAtom := lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom

private theorem tf_relocs_mem :
    ∀ r ∈ tfAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ isTorsionFreeCallOffsets := by decide

private def tfStackOf : SymId → Nat | 1 => 4496 | 3 => 512 | _ => 4848

private def tfSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr cst32Atom.id | 1 => pl.symAddr edwardsMulScalarSym
  | 2 => pl.atomAddr oneAtom.id   | 3 => pl.symAddr edwardsCtEqSym
  | _ => pl.atomAddr tfAtom.id

private def mulScalarV4Spec (dst ptPtr scPtr : BitVec 64) (dPt dSc : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (sBytes : List (BitVec 8)) : V4CallSpec SepProp :=
  v4SpecExact 1 [.int .w64 ptPtr, .int .w64 scPtr, .int .w64 dst]
    (⌜Ed51Valid pt P ∧ sBytes.length = 32 ∧ leBytesToNat sBytes < 2 ^ 255 ∧
      dst.toNat + 160 ≤ 2 ^ 64 ∧ ptPtr.toNat + 160 ≤ 2 ^ 64 ∧ scPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst 160 ∗ ptsTo ptPtr dPt (ed51Bytes pt) ∗ ptsTo scPtr dSc sBytes)
    (fun rets => ⌜rets = []⌝ ∗
      (sepExists fun out : Ed51Point =>
        ⌜Ed51Valid out (edSmul (leBytesToNat sBytes) P)⌝ ∗ ptsTo dst .full (ed51Bytes out)) ∗
      ptsTo ptPtr dPt (ed51Bytes pt) ∗ ptsTo scPtr dSc sBytes)

private def ctEqV4Spec (ptrA ptrB : BitVec 64) (dA dB : Dfrac)
    (ptA ptB : Ed51Point) (P Q : EdPoint) : V4CallSpec SepProp :=
  v4SpecExact 2 [.int .w64 ptrA, .int .w64 ptrB]
    (⌜Ed51Valid ptA P ∧ Ed51Valid ptB Q ∧ ptrA.toNat + 160 ≤ 2 ^ 64 ∧ ptrB.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsTo ptrA dA (ed51Bytes ptA) ∗ ptsTo ptrB dB (ed51Bytes ptB))
    (fun rets => ⌜rets = [.int .w64 (if decide (P = Q) then 1#64 else 0#64)]⌝ ∗
      ptsTo ptrA dA (ed51Bytes ptA) ∗ ptsTo ptrB dB (ed51Bytes ptB))

private def tfExt (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := tfSymAddr pl
  calls := fun sym cc sp =>
    (sym = 1 ∧ cc = 1 ∧ ∃ dst ptPtr scPtr dPt dSc pt P sBytes,
      sp = mulScalarV4Spec dst ptPtr scPtr dPt dSc pt P sBytes) ∨
    (sym = 3 ∧ cc = 2 ∧ ∃ ptrA ptrB dA dB ptA ptB P Q,
      sp = ctEqV4Spec ptrA ptrB dA dB ptA ptB P Q)
  callsInd := fun _ _ _ => False
  callConvs := c25519EdIsTorsionFree_ccTable

private def tfProg : MidProg :=
  MidProg.add MidProg.empty 4 {
    fn := c25519EdIsTorsionFree_l2, cc := 0
    abPred := FrameChunksAbLayout c25519EdIsTorsionFree_hints.frameSize c25519EdIsTorsionFree_hints.chunks
  }

private def tfV4Spec (selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 selfPtr] ∧ Ed51Valid pt P ∧ selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt)
  post := fun _ rets =>
    ⌜rets = [.int .w64 (if edSmul edOrderL P == edZero then 1#64 else 0#64)]⌝ ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt)

private theorem tf_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded tfAtom pl)
    (hven : ∀ off ∈ isTorsionFreeCallOffsets, pl.veneerAt tfAtom.id off = none)
    (hmul_scalar : ∀ dst ptPtr scPtr dPt dSc pt P sBytes,
      AbiCallOk onExit (pl.symAddr edwardsMulScalarSym) ctx
        (edwardsMulScalarSpec dst ptPtr scPtr dPt dSc pt P sBytes))
    (hct_eq : ∀ ptrA ptrB dA dB ptA ptB Q R,
      AbiCallOk onExit (pl.symAddr edwardsCtEqSym) ctx (edwardsCtEqSpec ptrA ptrB dA dB ptA ptB Q R)) :
    Arm64ProgLinked onExit ctx tfProg (tfExt pl) tfStackOf .sysv := by
  have hExt : Arm64ExtSound onExit ctx (tfExt pl) tfStackOf .sysv := by
    intro sym ccId cc sig sp hCall hCc hSig
    rcases hCall with ⟨rfl, rfl, dst, ptPtr, scPtr, dPt, dSc, pt, P, sBytes, rfl⟩ |
                      ⟨rfl, rfl, ptrA, ptrB, dA, dB, ptA, ptB, P, Q, rfl⟩
    · injection hCc with hccEq; subst hccEq
      exact fnSpecAt_v4SpecExact_of_abiCallOk hSig (Nat.le_refl _)
        (hmul_scalar dst ptPtr scPtr dPt dSc pt P sBytes)
        (fun rb hargs => by
          simp only [readCallConvArgs, List.map, List.cons.injEq, and_true] at hargs
          dsimp only [edwardsMulScalarSpec]; apply AtomSep.pure_sepConj_elim_left; rintro ⟨hpt, hlen, hlt, hd, hp, hsc⟩
          exact AtomSep.pure_sepConj_intro_left
            ⟨by injection hargs.2.2, by injection hargs.1, by injection hargs.2.1,
             hpt, hlen, hlt, hd, hp, hsc⟩ (Entails.refl _))
        (fun _ _ => AtomSep.pure_sepConj_intro_left rfl (Entails.refl _))
    · injection hCc with hccEq; subst hccEq
      exact fnSpecAt_v4SpecExact_of_abiCallOk hSig (Nat.le_refl _) (hct_eq ptrA ptrB dA dB ptA ptB P Q)
        (fun rb hargs => by
          simp only [readCallConvArgs, List.map, List.cons.injEq, and_true] at hargs
          dsimp only [edwardsCtEqSpec]; apply AtomSep.pure_sepConj_elim_left; rintro ⟨hp, hq, ha, hb⟩
          exact AtomSep.pure_sepConj_intro_left
            ⟨by injection hargs.1, by injection hargs.2, hp, hq, ha, hb⟩ (Entails.refl _))
        (fun _ rb' => by
          dsimp only [edwardsCtEqSpec]; apply AtomSep.pure_sepConj_elim_left; intro hx0
          exact AtomSep.pure_sepConj_intro_left (by change [Val.int W.w64 rb'.x0] = _; rw [hx0]) (Entails.refl _))
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSymAddr _ _ hCalls' => ?_
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded tfAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hk => hven r.offset (tf_relocs_mem r hr hk))
  refine c25519EdIsTorsionFree_lowerSoundWith onExit pl ctx envCtx 4496 (fun d => tfStackOf d.sym)
    hcode hVen (by decide) ?_ ?_
  · intro desc calleeCc sig spec hMem hCc hSig hCall
    rcases List.mem_cons.mp hMem with rfl | hMem
    · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, edwardsMulScalarSym,
        hSymAddr, tfExt, tfSymAddr] using hCalls' 1 1 calleeCc sig spec hCc hSig hCall⟩
    · rcases List.mem_singleton.mp hMem with rfl
      exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, edwardsCtEqSym,
        hSymAddr, tfExt, tfSymAddr] using hCalls' 3 2 calleeCc sig spec hCc hSig hCall⟩
  · intro desc hMem
    rcases List.mem_cons.mp hMem with rfl | hMem
    · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSymAddr, tfExt, tfSymAddr]
      change pl.atomAddr cst32Atom.id = pl.atomAddr cst32Atom.id + 0#64 + 0#64; simp
    · rcases List.mem_singleton.mp hMem with rfl
      simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSymAddr, tfExt, tfSymAddr]
      change pl.atomAddr oneAtom.id = pl.atomAddr oneAtom.id + 0#64 + 0#64; simp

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
      ctx (edwardsIsTorsionFreeSpec selfPtr dqSelf pt P) := by
  have hmul_scalar : ∀ dst ptPtr scPtr dPt dSc pt' Q bs,
      AbiCallOk onExit (pl.symAddr edwardsMulScalarSym) ctx
        (edwardsMulScalarSpec dst ptPtr scPtr dPt dSc pt' Q bs) := fun dst ptPtr scPtr dPt dSc pt' Q bs => by
    rw [hsym_mul]
    exact edwards_mul_scalar_atom_ok dst ptPtr scPtr dPt dSc pt' Q bs
      hcode_mul hcode_radix16 hro_one hven_mul hproj_from hproj_sel hadd_proj hdouble hmul
  have hlinked := tf_linked hcode hven hmul_scalar hct_eq
  refine AbiCallOk.conseq
    (spec := V4CallSpec.toAbiSpec c25519EdIsTorsionFree_cc 4848 (tfV4Spec selfPtr dqSelf pt P))
    (Nat.le_refl _) ?_ ?_
    (abiCallOk_of_wpProgCall_ctx hlinked (tp := 0#64) (ccId := 0) (cc := c25519EdIsTorsionFree_cc)
      (sym := 4) (spec := tfV4Spec selfPtr dqSelf pt P) rfl rfl ?_)
  · intro rb
    dsimp only [edwardsIsTorsionFreeSpec, V4CallSpec.toAbiSpec, tfV4Spec]
    apply AtomSep.pure_sepConj_elim_left; rintro ⟨hx0, hpt, hbnd⟩
    apply AtomSep.pure_sepConj_intro_left
    · refine ⟨?_, hpt, hbnd⟩
      change [Val.int W.w64 rb.x0] = _; rw [hx0]
    · exact Entails.refl _
  · intro _ rb'
    dsimp only [edwardsIsTorsionFreeSpec, V4CallSpec.toAbiSpec, tfV4Spec]
    apply AtomSep.pure_sepConj_elim_left; intro hret
    change [Val.int W.w64 rb'.x0] = _ at hret
    exact AtomSep.pure_sepConj_intro_left (by injection hret with h; injection h) (Entails.refl _)
  · intro args
    dsimp only [tfV4Spec]
    obtain ⟨hcst_len, hcst_eval, hcst_lt⟩ := cst32Atom_props
    have hRoBoth : ctx ⊢
        (⌜(pl.atomAddr cst32Atom.id).toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsTo (pl.atomAddr cst32Atom.id) .discarded cst32Atom.bytes) ∗
        ptsTo (pl.atomAddr oneAtom.id) .discarded (fe51Bytes fe51One) := by
      have h1 : ctx ⊢ ⌜(pl.atomAddr cst32Atom.id).toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsTo (pl.atomAddr cst32Atom.id) .discarded cst32Atom.bytes :=
        Entails.trans (Entails.trans hro_cst32 (roDataAtomLoaded_ptsTo_bounds rfl (by decide)))
          (AtomSep.pure_sepConj_elim_left fun h =>
            AtomSep.pure_sepConj_intro_left (by have : cst32Atom.size = 32 := rfl; omega) (Entails.refl _))
      have h2 : ctx ⊢ ptsTo (pl.atomAddr oneAtom.id) .discarded (fe51Bytes fe51One) := by
        rw [← lanon_0Atom_bytes_eq]
        exact Entails.trans (Entails.trans hro_one (roDataAtomLoaded_ptsTo_bounds rfl (by decide)))
          (AtomSep.pure_sepConj_elim_left fun _ => Entails.refl _)
      exact Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (AtomSep.sepConj_mono h1 h2)
    refine Entails.trans (sepConj_mono_left _ hRoBoth) ?_
    simp only [AtomSep.sepConj_assoc]
    apply AtomSep.pure_sepConj_elim_left; intro hcst_bnd
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜args = [.int .w64 selfPtr] ∧ Ed51Valid pt P ∧ selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr cst32Atom.id) .discarded cst32Atom.bytes ∗
      ptsTo (pl.atomAddr oneAtom.id) .discarded (fe51Bytes fe51One) ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt)) ?_
    apply AtomSep.pure_sepConj_elim_left; rintro ⟨rfl, hpt_val, hself_bnd⟩
    prog_inline; intro ab _habPred
    prog_alloca_split (ab 0) into [160, 160]
    rw [AtomSep.sepConj_comm (ptsTo (pl.atomAddr cst32Atom.id) .discarded cst32Atom.bytes ∗ _)]
    simp only [AtomSep.sepConj_assoc]
    apply AtomSep.pure_sepConj_elim_left; intro hab
    change (ab 0).toNat + 320 ≤ 2 ^ 64 at hab
    prog_enter; prog_steps_block
    refine arm64WpProgOps_call_ext
      (F := ptsToUninit (ab 0 + 160#64) 160 ∗ ptsTo (pl.atomAddr oneAtom.id) .discarded (fe51Bytes fe51One))
      (spec := mulScalarV4Spec (ab 0) selfPtr (pl.atomAddr cst32Atom.id) dqSelf .discarded pt P cst32Atom.bytes)
      rfl (Or.inl ⟨rfl, rfl, ab 0, selfPtr, pl.atomAddr cst32Atom.id, dqSelf, .discarded, pt, P, cst32Atom.bytes, rfl⟩) ?_ ?_
    · dsimp only [mulScalarV4Spec, v4SpecExact, envGetList, envGet, tfExt, tfSymAddr]
      refine Entails.trans ?_ (sepConj_mono_left _
        (AtomSep.pure_sepConj_intro_left rfl (AtomSep.pure_sepConj_intro_left
          ⟨hpt_val, hcst_len, hcst_lt, by simpa using slot_bnd_of_le hab (off := 0) (sz := 160), hself_bnd, hcst_bnd⟩
          (Entails.refl _))))
      sep_cancel
    · intro rets
      dsimp only [mulScalarV4Spec, v4SpecExact]; simp only [AtomSep.sepConj_assoc]
      apply AtomSep.pure_sepConj_elim_left; rintro rfl
      rw [AtomSep.sepExists_sepConj_left]; apply AtomSep.sepExists_elim; intro mulOut
      simp only [AtomSep.sepConj_assoc]; apply AtomSep.pure_sepConj_elim_left; intro hmulOut_raw
      have hmulOut : Ed51Valid mulOut (edSmul edOrderL P) := by rwa [hcst_eval] at hmulOut_raw
      prog_alloca_split (ab 0 + 160#64) into [16, 16, 8, 16, 16, 8, 16, 16, 8, 16, 16, 8]
      conv =>
        arg 1
        rw [fe51Bytes_ptsTo16_eq (pl.atomAddr oneAtom.id) .discarded fe51One]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]
      prog_steps_block 15; prog_steps_block 15
      simp only [Val.encodeLE]
      refine Entails.trans (by
          have hz := ptsTo_ed51_fe51EdZero_16 (ab 0 + 160#64) .full
          simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.ptsToU64] at hz
          rw [← hz]; sep_cancel : _ ⊢
          ptsTo (ab 0) .full (ed51Bytes mulOut) ∗ ptsTo (ab 0 + 160#64) .full (ed51Bytes fe51EdZero) ∗
          ptsTo selfPtr dqSelf (ed51Bytes pt)) ?_
      refine arm64WpProgOps_call_ext
        (F := ptsTo selfPtr dqSelf (ed51Bytes pt))
        (spec := ctEqV4Spec (ab 0) (ab 0 + 160#64) .full .full mulOut fe51EdZero (edSmul edOrderL P) edZero)
        rfl (Or.inr ⟨rfl, rfl, ab 0, ab 0 + 160#64, .full, .full, mulOut, fe51EdZero, edSmul edOrderL P, edZero, rfl⟩)
        ?_ ?_
      · dsimp only [ctEqV4Spec, v4SpecExact, envGetList, envGet]
        refine Entails.trans ?_ (sepConj_mono_left _
          (AtomSep.pure_sepConj_intro_left rfl
            (AtomSep.pure_sepConj_intro_left
              ⟨hmulOut, fe51EdZero_valid,
               by simpa using slot_bnd_of_le hab (off := 0) (sz := 160),
               slot_bnd_of_le hab (off := 160) (sz := 160)⟩
              (Entails.refl _))))
        sep_perm
      · intro rets2
        dsimp only [ctEqV4Spec, v4SpecExact]
        simp only [AtomSep.sepConj_assoc]
        apply AtomSep.pure_sepConj_elim_left; rintro rfl
        prog_steps_block
        have hAllocJoin : ptsToUninit (ab 0) 320 =
            (ptsToUninit (ab 0) 160 ∗ ptsToUninit (ab 0 + 160#64) 160) := by
          simpa using @AtomSep.ptsToUninit_add (ab 0) 160 160 (by decide)
        rw [← AtomSep.sepConj_assoc]
        refine Entails.trans (AtomSep.sepConj_mono_left _
          (AtomSep.bupd_sep_pair
            (bupd_uninit (ab 0) (ed51Bytes mulOut) 160 (by simp [ed51Bytes]))
            (bupd_uninit (ab 0 + 160#64) (ed51Bytes fe51EdZero) 160 (by simp [ed51Bytes])))) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
        change _ ⊢ (allocaRes c25519EdIsTorsionFree_l2.allocas ab ∗ _)
        simp only [allocaRes, c25519EdIsTorsionFree_l2, ProofLib.V4.L2.raiseFn, c25519EdIsTorsionFree_l1]
        have hretEq :
            BitVec.zeroExtend 64
              (if (BitVec.truncate 32 (if decide (edSmul edOrderL P = edZero) then 1#64 else 0#64) &&& 255#32) == 0#32
               then 0#32 else 1#32) =
            if edSmul edOrderL P == edZero then 1#64 else 0#64 := by
          cases hbeq : (edSmul edOrderL P == edZero)
          · simp only [decide_eq_false (beq_eq_false_iff_ne.mp hbeq)]; decide
          · simp only [decide_eq_true (beq_iff_eq.mp hbeq)]; decide
        refine Entails.trans ?_ (sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hab (Entails.refl _)))
        refine Entails.trans ?_ (sepConj_mono_right _ (AtomSep.pure_sepConj_intro_left
          (by rw [hretEq]) (Entails.refl _)))
        rw [hAllocJoin]; sep_cancel; exact Entails.refl _

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulTorsion
