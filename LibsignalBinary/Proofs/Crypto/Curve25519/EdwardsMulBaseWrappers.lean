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
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBase -- proof-setup: allow-public-import
import GeneratedLean.VDec.C25519V5EdMulBaseClampedDecomp
import GeneratedLean.VDec.C25519V5EdMulBaseTableDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import ProofLib.Arm64.V5

/-!
# Verification of `mul_base_clamped` & `Scalar * BasepointTable` (`EdwardsMulBaseWrappers`)

Proves `0-sorry` `AbiCallOk` contracts (`LibsignalBinary`) via ProofLib V5 (`MidProg` / `wpProgCall`):
1. `EdwardsPoint::mul_base_clamped` (`edwards_mul_base_clamped_atom_ok`)
2. `<&Scalar as Mul<&EdwardsBasepointTable>>::mul` (`edwards_scalar_mul_basepoint_table_atom_ok`)
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBaseWrappers

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiCallOk Entails emp ptsTo ptsToUninit sepExists)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edBasepoint edSmul leBytesToNat clampScalar clampScalarBytes)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (Fe51 fe51MulSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point Proj51Point AffineNiels51 ed51Bytes Ed51Valid edwardsMulBaseClampedSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSpec edAddAffineNielsSpec affineLookupSelectSpec
  edwardsBasepointTableMulBaseSpec edwardsScalarMulBasepointTableSpec
  basepointRadix16TableBytes BasepointRadix16Table32
  projDoubleSym edAddAffineNielsSym edwardsMulByPow2Sym
  edwardsBasepointTableMulBaseSym ed25519BasepointTableInnerSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  bv8_forall_256 clampScalarBytes_props
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulPow2 (mulByPow2CallOffsets)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBase (
  mulBaseCallOffsets edwards_basepoint_table_mul_base_atom_ok
)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom
  rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom
  rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom
  rNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mulAtom
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
)
open GeneratedLean.VDec.C25519V5EdMulBaseClampedDecomp (
  c25519EdMulBaseClamped_cc c25519EdMulBaseClamped_ccTable c25519EdMulBaseClamped_hints
  c25519EdMulBaseClamped_l2 c25519EdMulBaseClamped_lowerSoundWith
)
open GeneratedLean.VDec.C25519V5EdMulBaseTableDecomp (
  c25519EdMulBaseTable_cc c25519EdMulBaseTable_ccTable c25519EdMulBaseTable_hints
  c25519EdMulBaseTable_l2 c25519EdMulBaseTable_lowerSoundWith
)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5

private abbrev clampedAtom :=
  rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom

private abbrev tableShimAtom :=
  rNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mulAtom

private abbrev bpInnerAtom :=
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom

private theorem clamped_relocs_mem :
    ∀ r ∈ clampedAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x28 := by decide

private theorem tableShim_relocs_mem :
    ∀ r ∈ tableShimAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x0c := by decide

private theorem ptsTo_32_ends (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 32) :
    ptsTo ptr dq bs =
      (ptsTo ptr dq [bs.getD 0 0#8] ∗
       ptsTo (ptr + 1#64) dq ((bs.drop 1).take 30) ∗
       ptsTo (ptr + 31#64) dq [bs.getD 31 0#8]) := by
  have hdecomp : bs = [bs.getD 0 0#8] ++ (((bs.drop 1).take 30) ++ [bs.getD 31 0#8]) := by
    rcases EdwardsMulMath.list_len32_expand hlen with
      ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
    rfl
  have hm_len : ((bs.drop 1).take 30).length = 30 := by simp [hlen]
  conv => lhs; rw [hdecomp]
  rw [AtomSep.ptsTo_append (by simp [hlen]), AtomSep.ptsTo_append (by simp [hlen]), hm_len]
  simp only [List.length_singleton, BitVec.add_assoc]; rfl

private theorem ptsTo_clampScalarBytes_ends (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 32) :
    ptsTo ptr dq (clampScalarBytes bs) =
      (ptsTo ptr dq [bs.getD 0 0#8 &&& 0xf8#8] ∗
       ptsTo (ptr + 1#64) dq ((bs.drop 1).take 30) ∗
       ptsTo (ptr + 31#64) dq [((bs.getD 31 0#8) &&& 0x7f#8) ||| 0x40#8]) := by
  unfold clampScalarBytes
  have hm_len : ((bs.drop 1).take 30).length = 30 := by simp [hlen]
  rw [List.append_assoc, AtomSep.ptsTo_append (by simp [hlen]),
      AtomSep.ptsTo_append (by simp [hlen]), hm_len]
  simp only [List.length_singleton, BitVec.add_assoc]; rfl

private def mulBaseV4Spec (tableAddr outPtr scalarPtr : BitVec 64)
    (dqScalar : Dfrac) (sBytes : List (BitVec 8)) : V4CallSpec SepProp :=
  v4SpecExact 1 [.int .w64 tableAddr, .int .w64 scalarPtr, .int .w64 outPtr]
    (⌜sBytes.length = 32 ∧ leBytesToNat sBytes < 2 ^ 255 ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧ scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 160 ∗ ptsTo scalarPtr dqScalar sBytes)
    (fun rets => ⌜rets = []⌝ ∗
      (sepExists fun out : Ed51Point =>
        ⌜Ed51Valid out (edSmul (leBytesToNat sBytes) edBasepoint)⌝ ∗
        ptsTo outPtr .full (ed51Bytes out)) ∗
      ptsTo scalarPtr dqScalar sBytes)

private theorem mulBaseV4_spec_fnSpecAt {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {sig : AtomSep.ABI.V2.CallSig}
    {tableAddr outPtr scalarPtr : BitVec 64} {dqScalar : Dfrac} {sBytes : List (BitVec 8)}
    (hSig : callConvToCallSig? {
        argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x8], retLocs := [],
        preservedLocs := Arm64Loc.aapcs64Preserved,
        argTys := [(.int .w64), (.int .w64), (.int .w64)], retTys := [],
        stackAlign := 16, callerReturnSlot := false } 1696 .sysv = some sig)
    (hok : AbiCallOk onExit entry ctx
      (edwardsBasepointTableMulBaseSpec tableAddr outPtr scalarPtr dqScalar sBytes)) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit entry
      (V4CallSpec.toCallSpec sig (mulBaseV4Spec tableAddr outPtr scalarPtr dqScalar sBytes)) :=
  fnSpecAt_v4SpecExact_of_abiCallOk hSig (Nat.le_refl _) hok
    (fun rb hargs => by
      simp only [readCallConvArgs, List.map, List.cons.injEq, and_true] at hargs
      dsimp only [edwardsBasepointTableMulBaseSpec]
      apply AtomSep.pure_sepConj_elim_left; rintro ⟨hlen, hlt, ho, hs⟩
      exact AtomSep.pure_sepConj_intro_left
        ⟨by injection hargs.2.2, by injection hargs.1, by injection hargs.2.1, hlen, hlt, ho, hs⟩
        (Entails.refl _))
    (fun _ _ => AtomSep.pure_sepConj_intro_left rfl (Entails.refl _))

private def clampedSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr ed25519BasepointTableInnerSym
  | 1 => pl.symAddr edwardsBasepointTableMulBaseSym
  | _ => pl.atomAddr clampedAtom.id

private def clampedExt (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := clampedSymAddr pl
  calls := fun sym cc sp =>
    sym = 1 ∧ cc = 1 ∧ ∃ outPtr scalarPtr dqScalar sBytes,
      sp = mulBaseV4Spec (pl.atomAddr bpInnerAtom.id) outPtr scalarPtr dqScalar sBytes
  callsInd := fun _ _ _ => False
  callConvs := c25519EdMulBaseClamped_ccTable

private def clampedProg : MidProg :=
  MidProg.add MidProg.empty 2 {
    fn := c25519EdMulBaseClamped_l2, cc := 0
    abPred := FrameChunksAbLayout c25519EdMulBaseClamped_hints.frameSize c25519EdMulBaseClamped_hints.chunks
  }

private def clampedV4Spec (outPtr scalarPtr : BitVec 64) (bs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 outPtr, .int .w64 scalarPtr] ∧ bs.length = 32 ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧ scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 160 ∗ ptsTo scalarPtr .full bs
  post := fun _ _ =>
    (sepExists fun pt : Ed51Point =>
      ⌜Ed51Valid pt (edSmul (clampScalar bs) edBasepoint)⌝ ∗ ptsTo outPtr .full (ed51Bytes pt)) ∗
    ptsTo scalarPtr .full (clampScalarBytes bs)

private def tableShimSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr edwardsBasepointTableMulBaseSym
  | _ => pl.atomAddr tableShimAtom.id

private def tableShimExt (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := tableShimSymAddr pl
  calls := fun sym cc sp =>
    sym = 0 ∧ cc = 1 ∧ ∃ outPtr scalarPtr dqScalar sBytes,
      sp = mulBaseV4Spec (pl.atomAddr bpInnerAtom.id) outPtr scalarPtr dqScalar sBytes
  callsInd := fun _ _ _ => False
  callConvs := c25519EdMulBaseTable_ccTable

private def tableShimProg : MidProg :=
  MidProg.add MidProg.empty 1 {
    fn := c25519EdMulBaseTable_l2, cc := 0
    abPred := FrameChunksAbLayout c25519EdMulBaseTable_hints.frameSize c25519EdMulBaseTable_hints.chunks
  }

private def tableShimV4Spec (tableAddr outPtr scalarPtr : BitVec 64)
    (dqScalar : Dfrac) (sBytes : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 outPtr, .int .w64 scalarPtr, .int .w64 tableAddr] ∧
      sBytes.length = 32 ∧ leBytesToNat sBytes < 2 ^ 255 ∧
      outPtr.toNat + 160 ≤ 2 ^ 64 ∧ scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 160 ∗ ptsTo scalarPtr dqScalar sBytes
  post := fun _ _ =>
    (sepExists fun out : Ed51Point =>
      ⌜Ed51Valid out (edSmul (leBytesToNat sBytes) edBasepoint)⌝ ∗ ptsTo outPtr .full (ed51Bytes out)) ∗
    ptsTo scalarPtr dqScalar sBytes

private theorem clamp_b0_v5 : ∀ (b : BitVec 8),
    BitVec.truncate 8 (BitVec.zeroExtend 32 b &&& 248#32) = b &&& 0xf8#8 :=
  bv8_forall_256 _ (by decide)

private theorem clamp_b31_v5 : ∀ (b : BitVec 8),
    BitVec.truncate 8 (bvInsertBits 0 6 64#32 (BitVec.zeroExtend 32 b)) =
    ((b &&& 0x7f#8) ||| 0x40#8) :=
  bv8_forall_256 _ (by decide)

/-- `AbiCallOk` contract for `EdwardsPoint::mul_base_clamped`. -/
theorem edwards_mul_base_clamped_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr scalarPtr : BitVec 64) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom pl)
    (hcode_mul_base : ctx ⊢ CodeAtomLoaded rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom pl)
    (hcode_radix16 : ctx ⊢ CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl)
    (hcode_pow2 : ctx ⊢ CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom pl)
    (hro_bp : ctx ⊢ RODataAtomLoaded rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hBpTab : ∃ tabs,
      basepointRadix16TableBytes tabs =
        rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.bytes ∧
      BasepointRadix16Table32 tabs)
    (hven_clamped :
      pl.veneerAt rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id 0x28 = none := by
      decide)
    (hven_mul_base : ∀ off ∈ mulBaseCallOffsets,
      pl.veneerAt rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id off = none := by
      decide)
    (hven_pow2 : ∀ off ∈ mulByPow2CallOffsets,
      pl.veneerAt rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id off = none := by
      decide)
    (hsym_bp :
      pl.symAddr ed25519BasepointTableInnerSym =
        pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id := by
      decide)
    (hsym_mul_base :
      pl.symAddr edwardsBasepointTableMulBaseSym =
        pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id := by
      decide)
    (hsym_pow2 :
      pl.symAddr edwardsMulByPow2Sym =
        pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id := by
      decide)
    (haff_sel : ∀ dst tPtr dTab ns P d,
      AbiCallOk onExit
        (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id)
        ctx (affineLookupSelectSpec dst tPtr dTab ns P d))
    (hadd_aff : ∀ dst sPtr oPtr dS dO p n P Q,
      AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q))
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id)
      ctx (edwardsMulBaseClampedSpec outPtr scalarPtr bs) := by
  have hmul_base_ok : ∀ oPtr sPtr dq sBytes,
      AbiCallOk onExit (pl.symAddr edwardsBasepointTableMulBaseSym) ctx
        (edwardsBasepointTableMulBaseSpec (pl.atomAddr bpInnerAtom.id) oPtr sPtr dq sBytes) := fun oPtr sPtr dq sBytes => by
    rw [hsym_mul_base]
    exact edwards_basepoint_table_mul_base_atom_ok oPtr sPtr dq sBytes
      hcode_mul_base hcode_radix16 hcode_pow2 hro_bp hro_one hBpTab
      hven_mul_base hven_pow2 hsym_pow2 haff_sel hadd_aff hdouble hmul
  have hlinked : Arm64ProgLinked onExit ctx clampedProg (clampedExt pl) (fun _ => 1696) .sysv := by
    have hExt : Arm64ExtSound onExit ctx (clampedExt pl) (fun _ => 1696) .sysv := by
      rintro sym ccId cc sig sp ⟨rfl, rfl, oPtr, sPtr, dq, sBytes, rfl⟩ hCc hSig
      injection hCc with hccEq; subst hccEq
      exact mulBaseV4_spec_fnSpecAt hSig (hmul_base_ok oPtr sPtr dq sBytes)
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSymAddr _ _ hCalls' => ?_
    have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded clampedAtom pl :=
      Entails.trans (by sep_cancel : ctx ⊢ emp)
        (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hk => by rw [clamped_relocs_mem r hr hk]; exact hven_clamped)
    refine c25519EdMulBaseClamped_lowerSoundWith onExit pl ctx envCtx 1696 (fun _ => 1696) hcode hVen (by decide) ?_ ?_
    · intro desc calleeCc sig spec hMem hCc hSig hCall
      rcases List.mem_singleton.mp hMem with rfl
      exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, edwardsBasepointTableMulBaseSym,
        hSymAddr, clampedExt, clampedSymAddr] using hCalls' 1 1 calleeCc sig spec hCc hSig hCall⟩
    · intro desc hMem; rcases List.mem_singleton.mp hMem with rfl
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ed25519BasepointTableInnerSym,
        hSymAddr, clampedExt, clampedSymAddr]
  refine AbiCallOk.conseq
    (spec := V4CallSpec.toAbiSpec c25519EdMulBaseClamped_cc 1696 (clampedV4Spec outPtr scalarPtr bs))
    (Nat.le_refl _) ?_ (fun _ _ => Entails.refl _)
    (abiCallOk_of_wpProgCall_noTpidr hlinked (tp := 0#64) (ccId := 0) (cc := c25519EdMulBaseClamped_cc)
      (sym := 2) (spec := clampedV4Spec outPtr scalarPtr bs) rfl rfl ?_)
  · intro rb; dsimp only [edwardsMulBaseClampedSpec, V4CallSpec.toAbiSpec, clampedV4Spec]
    apply AtomSep.pure_sepConj_elim_left; rintro ⟨hx8, hx0, hlen, ho, hs⟩
    exact AtomSep.pure_sepConj_intro_left
      ⟨by change [Val.int W.w64 rb.x8, Val.int W.w64 rb.x0] = _; rw [hx8, hx0], hlen, ho, hs⟩ (Entails.refl _)
  · intro args; dsimp only [clampedV4Spec]
    apply AtomSep.pure_sepConj_elim_left; rintro ⟨rfl, hlen, hout_bnd, hscalar_bnd⟩
    obtain ⟨hcl_len, hcl_eq, hcl_lt⟩ := clampScalarBytes_props hlen
    refine wpProgCall_enter_noAllocas (A := arm64V4Arch) rfl rfl rfl fun ab _ => ?_
    conv => arg 1; rw [ptsTo_32_ends scalarPtr .full bs hlen]; simp only [AtomSep.sepConj_assoc]
    prog_enter; prog_steps_block
    refine arm64WpProgTerm_tailCall_ext (F := emp)
      (spec := mulBaseV4Spec (pl.atomAddr bpInnerAtom.id) outPtr scalarPtr .full (clampScalarBytes bs))
      rfl ⟨rfl, rfl, outPtr, scalarPtr, .full, clampScalarBytes bs, rfl⟩ ?_ ?_
    · dsimp only [mulBaseV4Spec, v4SpecExact]
      refine Entails.trans ?_ (AtomSep.sepConj_mono_left _
        (AtomSep.pure_sepConj_intro_left ?_
          (AtomSep.pure_sepConj_intro_left ⟨hcl_len, hcl_lt, hout_bnd, hscalar_bnd⟩ (Entails.refl _))))
      · rw [ptsTo_clampScalarBytes_ends scalarPtr .full bs hlen]
        simp only [Val.encodeLE, clamp_b0_v5, clamp_b31_v5]; sep_cancel
      · change [Val.int W.w64 (clampedSymAddr pl 0), Val.int W.w64 scalarPtr, Val.int W.w64 outPtr] = _
        simp [clampedSymAddr, hsym_bp]
    · intro rets; dsimp only [mulBaseV4Spec, v4SpecExact]; simp only [AtomSep.sepConj_assoc]
      apply AtomSep.pure_sepConj_elim_left; rintro rfl; rw [hcl_eq]; sep_cancel

/-- `AbiCallOk` contract for `<&Scalar as Mul<&EdwardsBasepointTable>>::mul`. -/
theorem edwards_scalar_mul_basepoint_table_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr scalarPtr : BitVec 64) (dqScalar : Dfrac) (sBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mulAtom pl)
    (hcode_mul_base : ctx ⊢ CodeAtomLoaded rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom pl)
    (hcode_radix16 : ctx ⊢ CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl)
    (hcode_pow2 : ctx ⊢ CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom pl)
    (hro_bp : ctx ⊢ RODataAtomLoaded rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hBpTab : ∃ tabs,
      basepointRadix16TableBytes tabs =
        rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.bytes ∧
      BasepointRadix16Table32 tabs)
    (hven_shim :
      pl.veneerAt rNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mulAtom.id 0x0c = none := by
      decide)
    (hven_mul_base : ∀ off ∈ mulBaseCallOffsets,
      pl.veneerAt rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id off = none := by
      decide)
    (hven_pow2 : ∀ off ∈ mulByPow2CallOffsets,
      pl.veneerAt rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id off = none := by
      decide)
    (hsym_mul_base :
      pl.symAddr edwardsBasepointTableMulBaseSym =
        pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id := by
      decide)
    (hsym_pow2 :
      pl.symAddr edwardsMulByPow2Sym =
        pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id := by
      decide)
    (haff_sel : ∀ dst tPtr dTab ns P d,
      AbiCallOk onExit
        (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id)
        ctx (affineLookupSelectSpec dst tPtr dTab ns P d))
    (hadd_aff : ∀ dst sPtr oPtr dS dO p n P Q,
      AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q))
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mulAtom.id)
      ctx
      (edwardsScalarMulBasepointTableSpec
        (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
        outPtr scalarPtr dqScalar sBytes) := by
  let tableAddr := pl.atomAddr bpInnerAtom.id
  have hmul_base_ok : ∀ oPtr sPtr dq bs',
      AbiCallOk onExit (pl.symAddr edwardsBasepointTableMulBaseSym) ctx
        (edwardsBasepointTableMulBaseSpec tableAddr oPtr sPtr dq bs') := fun oPtr sPtr dq bs' => by
    rw [hsym_mul_base]
    exact edwards_basepoint_table_mul_base_atom_ok oPtr sPtr dq bs'
      hcode_mul_base hcode_radix16 hcode_pow2 hro_bp hro_one hBpTab
      hven_mul_base hven_pow2 hsym_pow2 haff_sel hadd_aff hdouble hmul
  have hlinked : Arm64ProgLinked onExit ctx tableShimProg (tableShimExt pl) (fun _ => 1696) .sysv := by
    have hExt : Arm64ExtSound onExit ctx (tableShimExt pl) (fun _ => 1696) .sysv := by
      rintro sym ccId cc sig sp ⟨rfl, rfl, oPtr, sPtr, dq, bs', rfl⟩ hCc hSig
      injection hCc with hccEq; subst hccEq
      exact mulBaseV4_spec_fnSpecAt hSig (hmul_base_ok oPtr sPtr dq bs')
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSymAddr _ _ hCalls' => ?_
    have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded tableShimAtom pl :=
      Entails.trans (by sep_cancel : ctx ⊢ emp)
        (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hk => by rw [tableShim_relocs_mem r hr hk]; exact hven_shim)
    refine c25519EdMulBaseTable_lowerSoundWith onExit pl ctx envCtx 1696 (fun _ => 1696) hcode hVen (by decide) ?_
    intro desc calleeCc sig spec hMem hCc hSig hCall
    rcases List.mem_singleton.mp hMem with rfl
    exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, edwardsBasepointTableMulBaseSym,
      hSymAddr, tableShimExt, tableShimSymAddr] using hCalls' 0 1 calleeCc sig spec hCc hSig hCall⟩
  refine AbiCallOk.conseq
    (spec := V4CallSpec.toAbiSpec c25519EdMulBaseTable_cc 1696 (tableShimV4Spec tableAddr outPtr scalarPtr dqScalar sBytes))
    (Nat.le_refl _) ?_ (fun _ _ => Entails.refl _)
    (abiCallOk_of_wpProgCall_noTpidr hlinked (tp := 0#64) (ccId := 0) (cc := c25519EdMulBaseTable_cc)
      (sym := 1) (spec := tableShimV4Spec tableAddr outPtr scalarPtr dqScalar sBytes) rfl rfl ?_)
  · intro rb; dsimp only [edwardsScalarMulBasepointTableSpec, V4CallSpec.toAbiSpec, tableShimV4Spec]
    apply AtomSep.pure_sepConj_elim_left; rintro ⟨hx8, hx0, hx1, hlen, hlt, ho, hs⟩
    exact AtomSep.pure_sepConj_intro_left
      ⟨by change [Val.int W.w64 rb.x8, Val.int W.w64 rb.x0, Val.int W.w64 rb.x1] = _; rw [hx8, hx0, hx1],
       hlen, hlt, ho, hs⟩ (Entails.refl _)
  · intro args; dsimp only [tableShimV4Spec]
    apply AtomSep.pure_sepConj_elim_left; rintro ⟨rfl, hlen, hlt, hout_bnd, hscalar_bnd⟩
    refine wpProgCall_enter_noAllocas (A := arm64V4Arch) rfl rfl rfl fun ab _ => ?_
    prog_enter; prog_steps_block
    refine arm64WpProgTerm_tailCall_ext (F := emp)
      (spec := mulBaseV4Spec tableAddr outPtr scalarPtr dqScalar sBytes)
      rfl ⟨rfl, rfl, outPtr, scalarPtr, dqScalar, sBytes, rfl⟩ ?_ ?_
    · dsimp only [mulBaseV4Spec, v4SpecExact, envGetList, envGet]
      refine Entails.trans ?_ (AtomSep.sepConj_mono_left _
        (AtomSep.pure_sepConj_intro_left rfl
          (AtomSep.pure_sepConj_intro_left ⟨hlen, hlt, hout_bnd, hscalar_bnd⟩ (Entails.refl _))))
      sep_cancel
    · intro rets; dsimp only [mulBaseV4Spec, v4SpecExact]; simp only [AtomSep.sepConj_assoc]
      apply AtomSep.pure_sepConj_elim_left; rintro rfl; sep_cancel

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBaseWrappers
