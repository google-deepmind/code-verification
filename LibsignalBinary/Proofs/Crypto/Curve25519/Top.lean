/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Object.StaticTypes
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.Edwards -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryX25519 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarAdd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow
import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Pow
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mul

/-!
# Top-Level `curve25519-dalek` & `x25519-dalek` Subsystem Bundle (`Curve25519.Top`)

Consolidates static placement (`Curve25519Placement`), primary-entry loaded context
(`Curve25519LoadedCtx`, `SepPersistent`), `DalekPrims` / `DalekPrimsSound` bridges, and all
`Field51`, `SubtleCtEq`, `Scalar`, `Montgomery`, and `Edwards` `AbiCallOk` contracts
(`Curve25519Contracts`, `curve25519_holds`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Top

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec AbiCallOk Reaches Entails ptsTo ptsToU64 ptsToUninit
  ptsTo_uninit_of_full pers_dup sepConj_mono sepConj_mono_left sepConj_mono_right sepExists
  sepExists_intro sepExists_elim sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_frame_l bupd_frame_r bupd_sepExists)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (p25519 edOrderL leBytesToNat natToLeBytes EdPoint edZero edBasepoint
  edAdd edNeg edSmul encodeEd fpAdd fpSub fpMul fpInv fpNeg recoverXEven)
open VerifiedLibraries.MuslRust (MuslRustLeavesPlacement MuslRustLeavesCtx memcpyUninitSpec)
open CryptoGames.RFC7748 (MontProjPoint decodeU255 montDiffAddAndDouble montLadderLoop)
open LibsignalBinary.Generated.Crypto (
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom
  rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom
  cst16_off400Atom cst16_off410Atom cst16_off420Atom cst16_off430Atom cst16_off440Atom cst16_off450Atom
  cst16_off460Atom cst16_off470Atom cst16_off480Atom cst16_off490Atom cst16_off4a0Atom cst16_off4b0Atom cst16_off4c0Atom
  cst16_off5f0Atom cst16_off600Atom cst16_off610Atom cst16_off620Atom cst16_off630Atom cst16_off640Atom
  cst16_off650Atom cst16_off660Atom cst16_off670Atom cst16_off680Atom cst16_off690Atom cst16_off6a0Atom cst16_off6b0Atom
  cst16_off6e0Atom cst16_off6f0Atom cst16_off700Atom cst16_off710Atom cst16_off720Atom cst16_off730Atom
  cst16_off740Atom cst16_off750Atom cst16_off760Atom cst16_off770Atom cst16_off780Atom cst16_off790Atom cst16_off7a0Atom
  curve25519_dalek_cst16_off0Atom curve25519_dalek_cst16_off10Atom curve25519_dalek_cst16_off20Atom curve25519_dalek_cst16_off30Atom
  curve25519_dalek_cst16_off40Atom curve25519_dalek_cst16_off50Atom curve25519_dalek_cst16_off60Atom curve25519_dalek_cst16_off70Atom
  curve25519_dalek_cst16_off80Atom curve25519_dalek_cst16_off90Atom curve25519_dalek_cst16_offa0Atom curve25519_dalek_cst16_offb0Atom
  curve25519_dalek_cst16_offc0Atom)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (Fe51 Field51LoadedCtx
  subtleBlackBoxU8Sym fe51MulSym fe51Pow2kSym fe51ToBytesSym subtleBlackBoxU8Spec subtleCtEq32Spec fe51ToBytesSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow (fe51_mul_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Pow (fe51_pow2k_atom_ok fe51_pow22501_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok subtle_ct_eq_32_atom_ok fe51_to_bytes_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (Ed51Point ed51Bytes length_ed51Bytes Ed51Valid optEd51PtsTo edwardsCompressSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec
  edwardsCompressSym edwardsNegSym edwardsIsTorsionFreeSym edwardsVartimeDoubleScalarMulSym
  edwardsNegSpec edwardsIsTorsionFreeSpec edwardsVartimeDoubleScalarMulSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreePlacement
  EdwardsTorsionFreeCtx EdwardsPlacement EdwardsLoadedCtx EdwardsContracts
  roDataAtomLoaded_of_eq_addr edwards_memcpy_of_leaves edwards_holds)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (MontgomeryPlacement MontgomeryLoadedCtx
  montLadderLoopPure x25519LadderPure x25519Pure montToEdwardsPure montgomeryToEdwardsSym
  x25519DiffieHellmanSym x25519SharedSecretDropSym x25519StaticSecretDropSym
  x25519Drop32CallSpec x25519DhCallSpec montgomeryToEdwardsSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryX25519 (MontgomeryContracts drop32_of_zeroize32 montgomery_contracts_holds)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWide (scalarFromBytesModOrderWideSym ScalarWideLoadedCtx scalarFromBytesModOrderWideStackSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduce (scalarFromBytesModOrderSym
  ScalarReduceLoadedCtx scalarFromBytesModOrderSpec scalarFromBytesModOrderUninitSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar (ScalarPlacement ScalarLoadedCtx
  scalar_from_bytes_mod_order_ok scalar_from_bytes_mod_order_uninit_sym_ok scalar_from_bytes_mod_order_wide_stack_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (Scalar52)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase (
  scalar52MulSym scalar52MulAtom Scalar52MulPlacement Scalar52MulLoadedCtx scalar52MulSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mul (scalar52_mul_sym_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarAdd (
  scalarRefAddSym scalarValAddSym scalarRefAddAtom scalarValAddAtom scalarAddRoMergePairs
  ScalarAddPlacement ScalarAddLoadedCtx scalarAddSpec scalar_ref_add_sym_ok scalar_val_add_sym_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarMul (
  scalarRefMulSym scalarValMulSym scalarRefMulAtom scalarValMulAtom scalarMulRoMergePairs
  ScalarMulPlacement ScalarMulLoadedCtx scalarMulSpec scalar_ref_mul_sym_ok scalar_val_mul_sym_ok)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge (DalekPrims dalekPrimsRef DalekPrimsSound dalekPrimsRef_sound)
export LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge (DalekPrims dalekPrimsRef DalekPrimsSound dalekPrimsRef_sound)
export LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (x25519Drop32CallSpec)
export LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (
  EdwardsTorsionFreePlacement EdwardsTorsionFreeCtx
)

/-! ## 1. Static Placement (`Curve25519Placement`) & Primary Loaded Context (`Curve25519LoadedCtx`) -/

/-- Complete static placement invariants for `Curve25519` / `X25519` (`{}` elaborates directly). -/
structure Curve25519Placement (pl : LinkPlacement) : Prop where
  edwards : EdwardsPlacement pl := by exact {}
  montgomery : MontgomeryPlacement pl := by exact {}
  scalar : ScalarPlacement pl := by exact {}
  scalar52Mul : Scalar52MulPlacement pl := by exact {}
  scalarAdd : ScalarAddPlacement pl := by exact {}
  scalarMul : ScalarMulPlacement pl := by exact {}
  scalar_add_ro_merge : (scalarAddRoMergePairs.all fun p => pl.atomAddr p.1 == pl.atomAddr p.2) = true := by decide
  scalar_mul_ro_merge : (scalarMulRoMergePairs.all fun p => pl.atomAddr p.1 == pl.atomAddr p.2) = true := by decide
  cst16_400_eq : pl.atomAddr cst16_off400Atom.id = pl.atomAddr curve25519_dalek_cst16_off0Atom.id := by decide
  cst16_410_eq : pl.atomAddr cst16_off410Atom.id = pl.atomAddr curve25519_dalek_cst16_off20Atom.id := by decide
  cst16_420_eq : pl.atomAddr cst16_off420Atom.id = pl.atomAddr curve25519_dalek_cst16_off10Atom.id := by decide
  cst16_430_eq : pl.atomAddr cst16_off430Atom.id = pl.atomAddr curve25519_dalek_cst16_off30Atom.id := by decide
  cst16_440_eq : pl.atomAddr cst16_off440Atom.id = pl.atomAddr curve25519_dalek_cst16_off40Atom.id := by decide
  cst16_450_eq : pl.atomAddr cst16_off450Atom.id = pl.atomAddr curve25519_dalek_cst16_off50Atom.id := by decide
  cst16_460_eq : pl.atomAddr cst16_off460Atom.id = pl.atomAddr curve25519_dalek_cst16_off60Atom.id := by decide
  cst16_470_eq : pl.atomAddr cst16_off470Atom.id = pl.atomAddr curve25519_dalek_cst16_off70Atom.id := by decide
  cst16_480_eq : pl.atomAddr cst16_off480Atom.id = pl.atomAddr curve25519_dalek_cst16_off80Atom.id := by decide
  cst16_490_eq : pl.atomAddr cst16_off490Atom.id = pl.atomAddr curve25519_dalek_cst16_off90Atom.id := by decide
  cst16_4a0_eq : pl.atomAddr cst16_off4a0Atom.id = pl.atomAddr curve25519_dalek_cst16_offa0Atom.id := by decide
  cst16_4b0_eq : pl.atomAddr cst16_off4b0Atom.id = pl.atomAddr curve25519_dalek_cst16_offb0Atom.id := by decide
  cst16_4c0_eq : pl.atomAddr cst16_off4c0Atom.id = pl.atomAddr curve25519_dalek_cst16_offc0Atom.id := by decide

/-- Primary `Scalar` code atoms not already present in `EdwardsLoadedCtx` or `ScalarWideLoadedCtx`. -/
@[expose] def ScalarReducePrimarySubCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom pl ∗
  CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
  CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom pl
instance instSepPersistentScalarReducePrimarySubCtx (pl : LinkPlacement) :
    SepPersistent (ScalarReducePrimarySubCtx pl) := by unfold ScalarReducePrimarySubCtx; infer_instance

/-- Primary `Scalar` arithmetic code atoms (`Scalar52::mul`, `<&Scalar as Add>`, `<Scalar as Add>`,
`<&Scalar as Mul>`, `<Scalar as Mul>`) disjoint from `EdwardsLoadedCtx`, `ScalarWideLoadedCtx`, and
`ScalarReducePrimarySubCtx`. -/
@[expose] def ScalarArithPrimarySubCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded scalar52MulAtom pl ∗
  CodeAtomLoaded scalarRefAddAtom pl ∗
  CodeAtomLoaded scalarValAddAtom pl ∗
  CodeAtomLoaded scalarRefMulAtom pl ∗
  CodeAtomLoaded scalarValMulAtom pl

instance instSepPersistentScalarArithPrimarySubCtx (pl : LinkPlacement) :
    SepPersistent (ScalarArithPrimarySubCtx pl) := by
  unfold ScalarArithPrimarySubCtx; infer_instance

/-- Persistent loaded `.text` and `.rodata` context using strictly primary atoms in
`libsignalCliBinStaticConfig.entries` (compatible with `CliElfCarve`'s `extract_loaded_ctx`). -/
@[expose] def Curve25519LoadedCtx (pl : LinkPlacement) : SepProp :=
  EdwardsLoadedCtx pl ∗ MontgomeryLoadedCtx pl ∗ ScalarWideLoadedCtx pl ∗
  ScalarReducePrimarySubCtx pl ∗ ScalarArithPrimarySubCtx pl
instance instSepPersistentCurve25519LoadedCtx (pl : LinkPlacement) :
    SepPersistent (Curve25519LoadedCtx pl) := by unfold Curve25519LoadedCtx; infer_instance
private theorem sep_dup2 {ctx A B : SepProp} [SepPersistent ctx] (hA : ctx ⊢ A) (hB : ctx ⊢ B) :
    ctx ⊢ A ∗ B := Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)
theorem curve25519LoadedCtx_edwards (pl : LinkPlacement) :
    Curve25519LoadedCtx pl ⊢ EdwardsLoadedCtx pl := by unfold Curve25519LoadedCtx; sep_cancel
theorem curve25519LoadedCtx_montgomery (pl : LinkPlacement) :
    Curve25519LoadedCtx pl ⊢ MontgomeryLoadedCtx pl := by unfold Curve25519LoadedCtx; sep_cancel
theorem curve25519LoadedCtx_field51 (pl : LinkPlacement) :
    Curve25519LoadedCtx pl ⊢ Field51LoadedCtx pl := by unfold Curve25519LoadedCtx EdwardsLoadedCtx; sep_cancel

private theorem pWideRo {pl : LinkPlacement} (sec prim : ObjDataAtom)
    (hw : Curve25519LoadedCtx pl ⊢ ScalarWideLoadedCtx pl) (heq : pl.atomAddr sec.id = pl.atomAddr prim.id)
    (hp : ScalarWideLoadedCtx pl ⊢ RODataAtomLoaded prim pl := by unfold ScalarWideLoadedCtx; sep_cancel)
    (hal : sec.align = prim.align := by rfl) (hsz : sec.size = prim.size := by rfl)
    (hbs : sec.bytes = prim.bytes := by rfl) (hr1 : prim.relocs = [] := by rfl) (hr2 : sec.relocs = [] := by rfl) :
    Curve25519LoadedCtx pl ⊢ RODataAtomLoaded sec pl :=
  Entails.trans hw (Entails.trans hp (roDataAtomLoaded_of_eq_addr heq hal hsz hbs hr1 hr2))

theorem curve25519LoadedCtx_scalar {pl : LinkPlacement} (hpl : Curve25519Placement pl) :
    Curve25519LoadedCtx pl ⊢ ScalarLoadedCtx pl := by
  have hrad : Curve25519LoadedCtx pl ⊢ CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl := by
    unfold Curve25519LoadedCtx EdwardsLoadedCtx Edwards.EdwardsMulSubCtx; sep_cancel
  have hnth : Curve25519LoadedCtx pl ⊢ CodeAtomLoaded rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom pl := by
    unfold Curve25519LoadedCtx ScalarReducePrimarySubCtx; sep_cancel
  have hwide : Curve25519LoadedCtx pl ⊢ ScalarWideLoadedCtx pl := by unfold Curve25519LoadedCtx; sep_cancel
  have hsub : Curve25519LoadedCtx pl ⊢ ScalarReducePrimarySubCtx pl := by unfold Curve25519LoadedCtx; sep_cancel
  have hred : Curve25519LoadedCtx pl ⊢ ScalarReduceLoadedCtx pl := by
    unfold ScalarReduceLoadedCtx
    refine sep_dup2 (Entails.trans hsub (by unfold ScalarReducePrimarySubCtx; sep_cancel)) (sep_dup2 (Entails.trans hsub (by unfold ScalarReducePrimarySubCtx; sep_cancel))
      (sep_dup2 (Entails.trans hwide (by unfold ScalarWideLoadedCtx; sep_cancel)) (sep_dup2 (pWideRo cst16_off400Atom curve25519_dalek_cst16_off0Atom hwide hpl.cst16_400_eq)
      (sep_dup2 (pWideRo cst16_off410Atom curve25519_dalek_cst16_off20Atom hwide hpl.cst16_410_eq) (sep_dup2 (pWideRo cst16_off420Atom curve25519_dalek_cst16_off10Atom hwide hpl.cst16_420_eq)
      (sep_dup2 (pWideRo cst16_off430Atom curve25519_dalek_cst16_off30Atom hwide hpl.cst16_430_eq) (sep_dup2 (pWideRo cst16_off440Atom curve25519_dalek_cst16_off40Atom hwide hpl.cst16_440_eq)
      (sep_dup2 (pWideRo cst16_off450Atom curve25519_dalek_cst16_off50Atom hwide hpl.cst16_450_eq) (sep_dup2 (pWideRo cst16_off460Atom curve25519_dalek_cst16_off60Atom hwide hpl.cst16_460_eq)
      (sep_dup2 (pWideRo cst16_off470Atom curve25519_dalek_cst16_off70Atom hwide hpl.cst16_470_eq) (sep_dup2 (pWideRo cst16_off480Atom curve25519_dalek_cst16_off80Atom hwide hpl.cst16_480_eq)
      (sep_dup2 (pWideRo cst16_off490Atom curve25519_dalek_cst16_off90Atom hwide hpl.cst16_490_eq) (sep_dup2 (pWideRo cst16_off4a0Atom curve25519_dalek_cst16_offa0Atom hwide hpl.cst16_4a0_eq)
      (sep_dup2 (pWideRo cst16_off4b0Atom curve25519_dalek_cst16_offb0Atom hwide hpl.cst16_4b0_eq) (pWideRo cst16_off4c0Atom curve25519_dalek_cst16_offc0Atom hwide hpl.cst16_4c0_eq)))))))))))))))
  unfold ScalarLoadedCtx; exact sep_dup2 hrad (sep_dup2 hnth (sep_dup2 hwide hred))

theorem curve25519LoadedCtx_scalar52Mul (pl : LinkPlacement) :
    Curve25519LoadedCtx pl ⊢ Scalar52MulLoadedCtx pl := by
  have hmul : Curve25519LoadedCtx pl ⊢ CodeAtomLoaded scalar52MulAtom pl := by
    unfold Curve25519LoadedCtx ScalarArithPrimarySubCtx; sep_cancel
  have hbb : Curve25519LoadedCtx pl ⊢
      CodeAtomLoaded LibsignalBinary.Generated.Crypto.rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl := by
    unfold Curve25519LoadedCtx ScalarWideLoadedCtx; sep_cancel
  unfold Scalar52MulLoadedCtx; exact sep_dup2 hmul hbb

private theorem pAddRo {pl : LinkPlacement} (hpl : Curve25519Placement pl) (sec prim : ObjDataAtom)
    (hw : Curve25519LoadedCtx pl ⊢ ScalarWideLoadedCtx pl)
    (hmem : (sec.id, prim.id) ∈ scalarAddRoMergePairs := by decide)
    (hp : ScalarWideLoadedCtx pl ⊢ RODataAtomLoaded prim pl := by unfold ScalarWideLoadedCtx; sep_cancel)
    (hal : sec.align = prim.align := by rfl) (hsz : sec.size = prim.size := by rfl)
    (hbs : sec.bytes = prim.bytes := by rfl) (hr1 : prim.relocs = [] := by rfl) (hr2 : sec.relocs = [] := by rfl) :
    Curve25519LoadedCtx pl ⊢ RODataAtomLoaded sec pl :=
  pWideRo sec prim hw (eq_of_beq (List.all_eq_true.mp hpl.scalar_add_ro_merge (sec.id, prim.id) hmem)) hp hal hsz hbs hr1 hr2

private theorem pMulRo {pl : LinkPlacement} (hpl : Curve25519Placement pl) (sec prim : ObjDataAtom)
    (hw : Curve25519LoadedCtx pl ⊢ ScalarWideLoadedCtx pl)
    (hmem : (sec.id, prim.id) ∈ scalarMulRoMergePairs := by decide)
    (hp : ScalarWideLoadedCtx pl ⊢ RODataAtomLoaded prim pl := by unfold ScalarWideLoadedCtx; sep_cancel)
    (hal : sec.align = prim.align := by rfl) (hsz : sec.size = prim.size := by rfl)
    (hbs : sec.bytes = prim.bytes := by rfl) (hr1 : prim.relocs = [] := by rfl) (hr2 : sec.relocs = [] := by rfl) :
    Curve25519LoadedCtx pl ⊢ RODataAtomLoaded sec pl :=
  pWideRo sec prim hw (eq_of_beq (List.all_eq_true.mp hpl.scalar_mul_ro_merge (sec.id, prim.id) hmem)) hp hal hsz hbs hr1 hr2

theorem curve25519LoadedCtx_scalarAdd {pl : LinkPlacement} (hpl : Curve25519Placement pl) :
    Curve25519LoadedCtx pl ⊢ ScalarAddLoadedCtx pl := by
  have hw : Curve25519LoadedCtx pl ⊢ ScalarWideLoadedCtx pl := by unfold Curve25519LoadedCtx; sep_cancel
  have ha : Curve25519LoadedCtx pl ⊢ ScalarArithPrimarySubCtx pl := by unfold Curve25519LoadedCtx; sep_cancel
  unfold ScalarAddLoadedCtx
  exact sep_dup2 (Entails.trans ha (by unfold ScalarArithPrimarySubCtx; sep_cancel))
    (sep_dup2 (Entails.trans ha (by unfold ScalarArithPrimarySubCtx; sep_cancel))
    (sep_dup2 (Entails.trans hw (by unfold ScalarWideLoadedCtx; sep_cancel))
    (sep_dup2 (pAddRo hpl cst16_off6e0Atom curve25519_dalek_cst16_off0Atom hw)
    (sep_dup2 (pAddRo hpl cst16_off6f0Atom curve25519_dalek_cst16_off10Atom hw)
    (sep_dup2 (pAddRo hpl cst16_off700Atom curve25519_dalek_cst16_off20Atom hw)
    (sep_dup2 (pAddRo hpl cst16_off710Atom curve25519_dalek_cst16_off30Atom hw)
    (sep_dup2 (pAddRo hpl cst16_off720Atom curve25519_dalek_cst16_off40Atom hw)
    (sep_dup2 (pAddRo hpl cst16_off730Atom curve25519_dalek_cst16_off50Atom hw)
    (sep_dup2 (pAddRo hpl cst16_off740Atom curve25519_dalek_cst16_off60Atom hw)
    (sep_dup2 (pAddRo hpl cst16_off750Atom curve25519_dalek_cst16_off70Atom hw)
    (sep_dup2 (pAddRo hpl cst16_off760Atom curve25519_dalek_cst16_off80Atom hw)
    (sep_dup2 (pAddRo hpl cst16_off770Atom curve25519_dalek_cst16_off90Atom hw)
    (sep_dup2 (pAddRo hpl cst16_off780Atom curve25519_dalek_cst16_offa0Atom hw)
    (sep_dup2 (pAddRo hpl cst16_off790Atom curve25519_dalek_cst16_offb0Atom hw)
      (pAddRo hpl cst16_off7a0Atom curve25519_dalek_cst16_offc0Atom hw)))))))))))))))

theorem curve25519LoadedCtx_scalarMul {pl : LinkPlacement} (hpl : Curve25519Placement pl) :
    Curve25519LoadedCtx pl ⊢ ScalarMulLoadedCtx pl := by
  have hw : Curve25519LoadedCtx pl ⊢ ScalarWideLoadedCtx pl := by unfold Curve25519LoadedCtx; sep_cancel
  have ha : Curve25519LoadedCtx pl ⊢ ScalarArithPrimarySubCtx pl := by unfold Curve25519LoadedCtx; sep_cancel
  unfold ScalarMulLoadedCtx
  exact sep_dup2 (Entails.trans ha (by unfold ScalarArithPrimarySubCtx; sep_cancel))
    (sep_dup2 (Entails.trans ha (by unfold ScalarArithPrimarySubCtx; sep_cancel))
    (sep_dup2 (curve25519LoadedCtx_scalar52Mul pl)
    (sep_dup2 (pMulRo hpl cst16_off5f0Atom curve25519_dalek_cst16_off50Atom hw)
    (sep_dup2 (pMulRo hpl cst16_off600Atom curve25519_dalek_cst16_off60Atom hw)
    (sep_dup2 (pMulRo hpl cst16_off610Atom curve25519_dalek_cst16_off0Atom hw)
    (sep_dup2 (pMulRo hpl cst16_off620Atom curve25519_dalek_cst16_off70Atom hw)
    (sep_dup2 (pMulRo hpl cst16_off630Atom curve25519_dalek_cst16_off10Atom hw)
    (sep_dup2 (pMulRo hpl cst16_off640Atom curve25519_dalek_cst16_off20Atom hw)
    (sep_dup2 (pMulRo hpl cst16_off650Atom curve25519_dalek_cst16_off30Atom hw)
    (sep_dup2 (pMulRo hpl cst16_off660Atom curve25519_dalek_cst16_off40Atom hw)
    (sep_dup2 (pMulRo hpl cst16_off670Atom curve25519_dalek_cst16_off80Atom hw)
    (sep_dup2 (pMulRo hpl cst16_off680Atom curve25519_dalek_cst16_off90Atom hw)
    (sep_dup2 (pMulRo hpl cst16_off690Atom curve25519_dalek_cst16_offa0Atom hw)
    (sep_dup2 (pMulRo hpl cst16_off6a0Atom curve25519_dalek_cst16_offb0Atom hw)
      (pMulRo hpl cst16_off6b0Atom curve25519_dalek_cst16_offc0Atom hw)))))))))))))))

/-! ## 2. Pure Bridges (`RFC7748.x25519`, `montLiftEd`, `Ed51Rep`) & Protocol Call Specs -/

private theorem iterFpSq_ed_eq : ∀ k x, Field51MulPow.iterFpSq k x = EdwardsModelsDefs.iterFpSq k x
  | 0, _ => rfl | k + 1, _ => iterFpSq_ed_eq k _
private theorem iterFpSq_mont_eq : ∀ k x, EdwardsModelsDefs.iterFpSq k x = MontgomeryDefs.iterFpSq k x
  | 0, _ => rfl | k + 1, _ => iterFpSq_mont_eq k _
private theorem pow2kSpec_ed_eq (dst src : BitVec 64) (dIn : Dfrac) (fe : Fe51) (k : Nat) :
    Field51MulPow.fe51Pow2kSpec dst src dIn fe k = fe51Pow2kSpec dst src dIn fe k := by
  unfold Field51MulPow.fe51Pow2kSpec fe51Pow2kSpec; simp only [iterFpSq_ed_eq]
private theorem pow2kSpec_mont_eq (dst src : BitVec 64) (dIn : Dfrac) (fe : Fe51) (k : Nat) :
    fe51Pow2kSpec dst src dIn fe k = MontgomeryDefs.fe51Pow2kSpec dst src dIn fe k := by
  unfold fe51Pow2kSpec MontgomeryDefs.fe51Pow2kSpec; simp only [iterFpSq_mont_eq]

private theorem montLadderLoopPure_eq : ∀ (fuel k u1 : Nat) (x0 x1 : MontProjPoint),
    montLadderLoopPure fuel k u1 (x0.U, x0.W) (x1.U, x1.W) =
      ((montLadderLoop fuel k u1 x0 x1).U, (montLadderLoop fuel k u1 x0 x1).W)
  | 0, _, _, _, _ => rfl
  | fuel + 1, k, u1, x0, x1 => by
    unfold montLadderLoopPure montLadderLoop; dsimp only []
    cases ((k / 2 ^ fuel) % 2 == 1)
    · exact montLadderLoopPure_eq fuel k u1 (montDiffAddAndDouble u1 x0 x1).1 (montDiffAddAndDouble u1 x0 x1).2
    · exact montLadderLoopPure_eq fuel k u1 (montDiffAddAndDouble u1 x1 x0).2 (montDiffAddAndDouble u1 x1 x0).1

private theorem ladder_at_eq (n k u1 : Nat) :
    fpMul (montLadderLoopPure n k u1 (1, 0) (u1, 1)).1 (fpInv (montLadderLoopPure n k u1 (1, 0) (u1, 1)).2) =
      fpMul (montLadderLoop n k u1 ⟨1, 0⟩ ⟨u1, 1⟩).U (fpInv (montLadderLoop n k u1 ⟨1, 0⟩ ⟨u1, 1⟩).W) := by
  rw [montLadderLoopPure_eq n k u1 ⟨1, 0⟩ ⟨u1, 1⟩]

theorem x25519Pure_eq_x25519 (sk pk : List (BitVec 8)) :
    x25519Pure sk pk = CryptoGames.RFC7748.x25519 sk pk :=
  congrArg (natToLeBytes 32) (ladder_at_eq 255 _ (decodeU255 pk % p25519))

/-- `rfl`-identical to `Protocol.DefsSpecsCrypto.x25519DhCallSpec`. -/
@[expose] def x25519Rfc7748DhCallSpec (stackNeed : Nat)
    (skPtr pkPtr sretPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk pk : List (BitVec 8)) : AbiSpec :=
  { stackNeed := stackNeed
    pre := fun rb => ⌜rb.x0 = skPtr ∧ rb.x1 = pkPtr ∧ rb.x8 = sretPtr ∧ sk.length = 32 ∧ pk.length = 32 ∧
        skPtr.toNat + 32 ≤ 2 ^ 64 ∧ pkPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsTo skPtr dqSk sk ∗ ptsTo pkPtr dqPk pk ∗ ptsToUninit sretPtr 32
    post := fun _ _ => ptsTo skPtr dqSk sk ∗ ptsTo pkPtr dqPk pk ∗ ptsTo sretPtr .full (CryptoGames.RFC7748.x25519 sk pk) }

/-- `rfl`-identical to `Protocol.DefsSpecsCrypto.montLiftEd` and `Phase4RefBridge.montLiftEd`. -/
@[expose] def montLiftEd (uBytes : List.Vector (BitVec 8) 32) (sign : BitVec 8) : Option EdPoint :=
  let u := (leBytesToNat uBytes.toList % (2 ^ 255)) % p25519
  if u == p25519 - 1 then none
  else let y := fpMul (fpSub u 1) (fpInv (fpAdd u 1)); (recoverXEven y).map fun xEven =>
    ⟨if (sign &&& 1#8) == 1#8 then fpNeg xEven else xEven, y⟩

private theorem sign_bit_eq (sign : BitVec 8) : ((sign.toNat &&& 1) % 2 == 1) = ((sign &&& 1#8) == 1#8) := by
  have h1 : sign.toNat &&& 1 = sign.toNat % 2 := Nat.and_two_pow_sub_one_eq_mod sign.toNat 1
  have h2 : (sign &&& 1#8).toNat = sign.toNat % 2 := (BitVec.toNat_and sign 1#8).trans h1
  rcases Nat.mod_two_eq_zero_or_one sign.toNat with h0 | h1'
  · rw [h1, h0, BitVec.eq_of_toNat_eq (y := 0#8) (h2.trans h0)]; rfl
  · rw [h1, h1', BitVec.eq_of_toNat_eq (y := 1#8) (h2.trans h1')]; rfl
set_option linter.auxLemma false in
private theorem montWith_eq (invFn : Nat → Nat) (recFn : Nat → Option Nat)
    (u : List.Vector (BitVec 8) 32) (sign : BitVec 8) :
    (let u0 := MontgomeryDefs.decodeU255 u.toList % p25519
     if u0 == p25519 - 1 then none
     else let y := fpMul (fpSub u0 1) (invFn (fpAdd u0 1))
       montToEdwardsPure.match_1 (fun _ => Option EdPoint) (recFn y) (fun _ => none)
         (fun xEven => let x := if (sign.toNat &&& 1) % 2 == 1 then fpNeg xEven else xEven; some ⟨x, y⟩)) =
    (let u0 := (leBytesToNat u.toList % (2 ^ 255)) % p25519
     if u0 == p25519 - 1 then none
     else let y := fpMul (fpSub u0 1) (invFn (fpAdd u0 1))
       (recFn y).map fun xEven => ⟨if (sign &&& 1#8) == 1#8 then fpNeg xEven else xEven, y⟩) := by
  have htake : u.toList.take 32 = u.toList := List.take_of_length_le (by simp)
  dsimp only [MontgomeryDefs.decodeU255]; rw [htake, sign_bit_eq]
  split
  · rfl
  · cases recFn _ <;> rfl
theorem montToEdwardsPure_eq_montLiftEd (u : List.Vector (BitVec 8) 32) (sign : BitVec 8) :
    montToEdwardsPure u.toList (sign.toNat &&& 1) = montLiftEd u sign :=
  montWith_eq fpInv recoverXEven u sign
theorem edOrderL_lt_two_pow_255 : edOrderL < 2 ^ 255 := by unfold edOrderL; omega
/-- Concrete 160-byte `EdwardsPoint` representation relation for `ProtocolExtCrypto`. -/
@[expose] def Ed51Rep (v : List.Vector (BitVec 8) 160) (P : EdPoint) : Prop :=
  ∃ pt : Ed51Point, v.toList = ed51Bytes pt ∧ Ed51Valid pt P
@[expose] def MontToEdRelOutOwn (sretPtr : BitVec 64) : Option EdPoint → SepProp
  | some P => ptsToU64 sretPtr .full 1#64 ∗
      sepExists fun v : List.Vector (BitVec 8) 160 => ⌜Ed51Rep v P⌝ ∗ ptsTo (sretPtr + 8#64) .full v.toList
  | none => ptsToU64 sretPtr .full 0#64 ∗ ptsToUninit (sretPtr + 8#64) 160

@[expose] def montToEdRelCallSpec (stackNeed : Nat) (uPtr sretPtr : BitVec 64) (dq : Dfrac)
    (u : List.Vector (BitVec 8) 32) (sign : BitVec 8) : AbiSpec :=
  { stackNeed := stackNeed
    pre := fun rb => ⌜rb.x0 = uPtr ∧ rb.x1.truncate 8 = sign ∧ sign.toNat ≤ 1 ∧ rb.x8 = sretPtr ∧
        uPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 168 ≤ 2 ^ 64⌝ ∗
      ptsTo uPtr dq u.toList ∗ ptsToUninit sretPtr 168
    post := fun _ _ => ptsTo uPtr dq u.toList ∗ MontToEdRelOutOwn sretPtr (montLiftEd u sign) }
@[expose] def edIsTorsionFreeRelCallSpec (stackNeed : Nat)
    (ptPtr : BitVec 64) (dq : Dfrac) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) : AbiSpec :=
  { stackNeed := stackNeed
    pre := fun rb => ⌜rb.x0 = ptPtr ∧ Ed51Rep pt P ∧ ptPtr.toNat % 8 = 0 ∧ ptPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗ ptsTo ptPtr dq pt.toList
    post := fun _ rb' => ⌜rb'.x0.truncate 32 = (if edSmul edOrderL P == edZero then 1#32 else 0#32)⌝ ∗ ptsTo ptPtr dq pt.toList }
@[expose] def edCompressRelCallSpec (stackNeed : Nat)
    (ptPtr sretPtr : BitVec 64) (dq : Dfrac) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) : AbiSpec :=
  { stackNeed := stackNeed
    pre := fun rb => ⌜rb.x0 = ptPtr ∧ rb.x8 = sretPtr ∧ Ed51Rep pt P ∧
        ptPtr.toNat % 8 = 0 ∧ ptPtr.toNat + 160 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsTo ptPtr dq pt.toList ∗ ptsToUninit sretPtr 32
    post := fun _ _ => ptsTo ptPtr dq pt.toList ∗ ptsTo sretPtr .full (encodeEd P) }
@[expose] def edNegRelCallSpec (stackNeed : Nat)
    (ptPtr sretPtr : BitVec 64) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) : AbiSpec :=
  { stackNeed := stackNeed
    pre := fun rb => ⌜rb.x0 = ptPtr ∧ rb.x8 = sretPtr ∧ Ed51Rep pt P ∧
        ptPtr.toNat % 8 = 0 ∧ ptPtr.toNat + 160 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsTo ptPtr .full pt.toList ∗ ptsToUninit sretPtr 160
    post := fun _ _ => ptsToUninit ptPtr 160 ∗
      sepExists fun out : List.Vector (BitVec 8) 160 => ⌜Ed51Rep out (edNeg P)⌝ ∗ ptsTo sretPtr .full out.toList }
@[expose] def edDsmbRelCallSpec (stackNeed : Nat)
    (aPtr ptPtr bPtr sretPtr : BitVec 64) (dqA dqPt dqB : Dfrac)
    (a : List.Vector (BitVec 8) 32) (pt : List.Vector (BitVec 8) 160) (P : EdPoint)
    (b : List.Vector (BitVec 8) 32) : AbiSpec :=
  { stackNeed := stackNeed
    pre := fun rb => ⌜rb.x0 = aPtr ∧ rb.x1 = ptPtr ∧ rb.x2 = bPtr ∧ rb.x8 = sretPtr ∧
        Ed51Rep pt P ∧ leBytesToNat a.toList < 2 ^ 255 ∧ leBytesToNat b.toList < 2 ^ 255 ∧
        aPtr.toNat + 32 ≤ 2 ^ 64 ∧ ptPtr.toNat % 8 = 0 ∧ ptPtr.toNat + 160 ≤ 2 ^ 64 ∧
        bPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsTo aPtr dqA a.toList ∗ ptsTo ptPtr dqPt pt.toList ∗ ptsTo bPtr dqB b.toList ∗ ptsToUninit sretPtr 160
    post := fun _ _ => ptsTo aPtr dqA a.toList ∗ ptsTo ptPtr dqPt pt.toList ∗ ptsTo bPtr dqB b.toList ∗
      sepExists fun out : List.Vector (BitVec 8) 160 =>
        ⌜Ed51Rep out (edAdd (edSmul (leBytesToNat a.toList) P) (edSmul (leBytesToNat b.toList) edBasepoint))⌝ ∗
        ptsTo sretPtr .full out.toList }
@[expose] def scalarModVecCallSpec (stackNeed : Nat) (inPtr sretPtr : BitVec 64) (a : List.Vector (BitVec 8) 32) : AbiSpec :=
  scalarFromBytesModOrderUninitSpec stackNeed inPtr sretPtr a.toList
@[expose] def scalarWideVecCallSpec (stackNeed : Nat) (inPtr sretPtr : BitVec 64) (dq : Dfrac) (a : List.Vector (BitVec 8) 64) : AbiSpec :=
  { stackNeed := stackNeed
    pre := fun rb => ⌜rb.x0 = inPtr ∧ rb.x8 = sretPtr ∧ inPtr.toNat + 64 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsTo inPtr dq a.toList ∗ ptsToUninit sretPtr 32
    post := fun _ _ => ptsTo inPtr dq a.toList ∗ ptsTo sretPtr .full (natToLeBytes 32 (leBytesToNat a.toList % edOrderL)) }

private theorem pure_entails_of {P : SepProp} {φ : Prop} (h : φ) : P ⊢ ⌜φ⌝ :=
  Entails.trans (pure_sepConj_intro_left h Entails.rfl) (by sep_cancel)

private theorem abiCallOk_of_rep {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {pt : List.Vector (BitVec 8) 160} {P : EdPoint}
    (hpre_rep : ∀ rb, spec.pre rb ⊢ ⌜Ed51Rep pt P⌝)
    (hok : ∀ p : Ed51Point, pt.toList = ed51Bytes p → Ed51Valid p P → AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx spec := by
  intro rb cap hsp hle
  refine Reaches.assert_pure (φ := Ed51Rep pt P) ?_ fun ⟨p, hbytes, hval⟩ => hok p hbytes hval rb cap hsp hle
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre_rep rb)))) (by sep_cancel)

private theorem pack_ed51Rep_out (ptr : BitVec 64) (Q : EdPoint) :
    (sepExists fun out : Ed51Point => ⌜Ed51Valid out Q⌝ ∗ ptsTo ptr .full (ed51Bytes out)) ⊢
      (sepExists fun v : List.Vector (BitVec 8) 160 => ⌜Ed51Rep v Q⌝ ∗ ptsTo ptr .full v.toList) := by
  apply sepExists_elim; intro out; apply pure_sepConj_elim_left; intro hval
  let v : List.Vector (BitVec 8) 160 := ⟨ed51Bytes out, length_ed51Bytes out⟩
  exact Entails.trans (pure_sepConj_intro_left (⟨out, rfl, hval⟩ : Ed51Rep v Q) Entails.rfl)
    (sepExists_intro (fun w => ⌜Ed51Rep w Q⌝ ∗ ptsTo ptr .full w.toList) v)

/-! ## 3. Complete `Curve25519Contracts` Bundle & `curve25519_holds` -/

structure Curve25519Contracts (pl : LinkPlacement) : Prop where
  placement : Curve25519Placement pl
  edwards : EdwardsContracts pl
  montgomery : ∀ {onExit ctx} [SepPersistent ctx], (ctx ⊢ Curve25519LoadedCtx pl) → MontgomeryContracts onExit pl ctx
  subtle_black_box_u8_ok : ∀ {onExit ctx} [SepPersistent ctx], (ctx ⊢ Curve25519LoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec
  subtle_ct_eq_32_atom_ok : ∀ {onExit ctx} [SepPersistent ctx] (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (bsA bsB : List (BitVec 8)),
    (ctx ⊢ Curve25519LoadedCtx pl) → AbiCallOk onExit (pl.atomAddr rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id) ctx (subtleCtEq32Spec ptrA ptrB dqA dqB bsA bsB)
  fe51_to_bytes_ok : ∀ {onExit ctx} [SepPersistent ctx] (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51),
    (ctx ⊢ Curve25519LoadedCtx pl) → AbiCallOk onExit (pl.symAddr fe51ToBytesSym) ctx (fe51ToBytesSpec outPtr inPtr dqIn fe)
  fe51_mul_ok : ∀ {onExit ctx} [SepPersistent ctx] (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51),
    (ctx ⊢ Curve25519LoadedCtx pl) → AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec outPtr ptrA ptrB dqA dqB a b)
  fe51_pow2k_ok : ∀ {onExit ctx} [SepPersistent ctx] (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat),
    (ctx ⊢ Curve25519LoadedCtx pl) → AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec outPtr inPtr dqIn fe k)
  fe51_pow22501_atom_ok : ∀ {onExit ctx} [SepPersistent ctx] (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51),
    (ctx ⊢ Curve25519LoadedCtx pl) → AbiCallOk onExit (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id) ctx (fe51Pow22501Spec outPtr inPtr dqIn fe)
  scalar_from_bytes_mod_order_ok : ∀ {onExit ctx} [SepPersistent ctx] (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)),
    (ctx ⊢ Curve25519LoadedCtx pl) → AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx (scalarFromBytesModOrderSpec inPtr sretPtr dq bs)
  x25519_dh_ok : ∀ {onExit ctx} [SepPersistent ctx] {stackNeed : Nat} (_hstack : 1808 ≤ stackNeed := by decide)
    (skPtr pkPtr sretPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk pk : List (BitVec 8)), (ctx ⊢ Curve25519LoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr x25519DiffieHellmanSym) ctx (x25519Rfc7748DhCallSpec stackNeed skPtr pkPtr sretPtr dqSk dqPk sk pk)
  x25519_shared_drop_ok : ∀ {onExit ctx} [SepPersistent ctx] (stackNeed : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)),
    (ctx ⊢ Curve25519LoadedCtx pl) → AbiCallOk onExit (pl.symAddr x25519SharedSecretDropSym) ctx (x25519Drop32CallSpec stackNeed ptr bs)
  x25519_static_drop_ok : ∀ {onExit ctx} [SepPersistent ctx] (stackNeed : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)),
    (ctx ⊢ Curve25519LoadedCtx pl) → AbiCallOk onExit (pl.symAddr x25519StaticSecretDropSym) ctx (x25519Drop32CallSpec stackNeed ptr bs)
  mont_to_ed_ok : ∀ {onExit ctx} [SepPersistent ctx] {stackNeed : Nat} (_hstack : 2640 ≤ stackNeed := by decide)
    (uPtr sretPtr : BitVec 64) (dq : Dfrac) (u : List.Vector (BitVec 8) 32) (sign : BitVec 8), (ctx ⊢ Curve25519LoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx (montToEdRelCallSpec stackNeed uPtr sretPtr dq u sign)
  ed_torsion_free_ok : ∀ {onExit ctx} [SepPersistent ctx] {stackNeed : Nat} (_hstack : 4848 ≤ stackNeed := by decide)
    (ptPtr : BitVec 64) (dq : Dfrac) (pt : List.Vector (BitVec 8) 160) (P : EdPoint),
    EdwardsTorsionFreePlacement pl → (ctx ⊢ Curve25519LoadedCtx pl) → (ctx ⊢ EdwardsTorsionFreeCtx pl) →
    (∀ dqM srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqM srcBs)) →
    AbiCallOk onExit (pl.symAddr edwardsIsTorsionFreeSym) ctx (edIsTorsionFreeRelCallSpec stackNeed ptPtr dq pt P)
  ed_compress_ok : ∀ {onExit ctx} [SepPersistent ctx] {stackNeed : Nat} (_hstack : 1552 ≤ stackNeed := by decide)
    (ptPtr sretPtr : BitVec 64) (dq : Dfrac) (pt : List.Vector (BitVec 8) 160) (P : EdPoint), (ctx ⊢ Curve25519LoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx (edCompressRelCallSpec stackNeed ptPtr sretPtr dq pt P)
  ed_neg_ok : ∀ {onExit ctx} [SepPersistent ctx] (stackNeed : Nat) (ptPtr sretPtr : BitVec 64)
    (pt : List.Vector (BitVec 8) 160) (P : EdPoint), (ctx ⊢ Curve25519LoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx (edNegRelCallSpec stackNeed ptPtr sretPtr pt P)
  ed_dsmb_ok : ∀ {onExit ctx} [SepPersistent ctx] {stackNeed : Nat} (_hstack : 5008 ≤ stackNeed := by decide)
    (aPtr ptPtr bPtr sretPtr : BitVec 64) (dqA dqPt dqB : Dfrac)
    (a : List.Vector (BitVec 8) 32) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) (b : List.Vector (BitVec 8) 32),
    (ctx ⊢ Curve25519LoadedCtx pl) → (∀ dqM srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqM srcBs)) →
    AbiCallOk onExit (pl.symAddr edwardsVartimeDoubleScalarMulSym) ctx (edDsmbRelCallSpec stackNeed aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b)
  scalar_mod_ok : ∀ {onExit ctx} [SepPersistent ctx] {stackNeed : Nat} (_hstack : 192 ≤ stackNeed := by decide)
    (inPtr sretPtr : BitVec 64) (a : List.Vector (BitVec 8) 32), (ctx ⊢ Curve25519LoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx (scalarModVecCallSpec stackNeed inPtr sretPtr a)
  scalar_wide_ok : ∀ {onExit ctx} [SepPersistent ctx] {stackNeed : Nat} (_hstack : 448 ≤ stackNeed := by decide)
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (a : List.Vector (BitVec 8) 64), (ctx ⊢ Curve25519LoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx (scalarWideVecCallSpec stackNeed inPtr sretPtr dq a)
  scalar52_mul_ok : ∀ {onExit ctx} [SepPersistent ctx]
    (outPtr aPtr bPtr : BitVec 64) (dqA dqB : Dfrac) (a b : Scalar52), (ctx ⊢ Curve25519LoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr scalar52MulSym) ctx (scalar52MulSpec outPtr aPtr bPtr dqA dqB a b)
  scalar_ref_add_ok : ∀ {onExit ctx} [SepPersistent ctx]
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)), (ctx ⊢ Curve25519LoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr scalarRefAddSym) ctx (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b)
  scalar_val_add_ok : ∀ {onExit ctx} [SepPersistent ctx]
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)), (ctx ⊢ Curve25519LoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr scalarValAddSym) ctx (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b)
  scalar_ref_mul_ok : ∀ {onExit ctx} [SepPersistent ctx]
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)), (ctx ⊢ Curve25519LoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr scalarRefMulSym) ctx (scalarMulSpec aPtr bPtr sretPtr dqA dqB a b)
  scalar_val_mul_ok : ∀ {onExit ctx} [SepPersistent ctx]
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)), (ctx ⊢ Curve25519LoadedCtx pl) →
    AbiCallOk onExit (pl.symAddr scalarValMulSym) ctx (scalarMulSpec aPtr bPtr sretPtr dqA dqB a b)

/-- Discharges `Curve25519Contracts pl` (`0-sorry`) from `Curve25519Placement pl`. -/
theorem curve25519_holds {pl : LinkPlacement} (hpl : Curve25519Placement pl) : Curve25519Contracts pl := by
  have hed : EdwardsContracts pl := edwards_holds hpl.edwards
    (fun {onExit} outPtr ptrA ptrB dqA dqB a b => fe51_mul_atom_ok onExit pl outPtr ptrA ptrB dqA dqB a b)
    (fun {onExit} outPtr inPtr dqIn fe k => pow2kSpec_ed_eq outPtr inPtr dqIn fe k ▸ fe51_pow2k_atom_ok onExit pl outPtr inPtr dqIn fe k)
    (fun {onExit} outPtr inPtr dqIn fe => fe51_pow22501_atom_ok onExit pl outPtr inPtr dqIn fe
      hpl.edwards.field51.ven_pow22501 hpl.edwards.field51.sym_mul hpl.edwards.field51.sym_pow2k)
  have hf51_mul_atom {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ Curve25519LoadedCtx pl) (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51) :=
    AbiCallOk.mono_ctx (Entails.trans hctx (Entails.trans (curve25519LoadedCtx_field51 pl) (by unfold Field51LoadedCtx; sep_cancel))) (fe51_mul_atom_ok onExit pl dst pA pB dA dB a b)
  have hf51_pow2k_atom {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ Curve25519LoadedCtx pl) (dst src : BitVec 64) (dIn : Dfrac) (fe : Fe51) (k : Nat) :=
    pow2kSpec_ed_eq dst src dIn fe k ▸ AbiCallOk.mono_ctx (Entails.trans hctx (Entails.trans (curve25519LoadedCtx_field51 pl) (by unfold Field51LoadedCtx; sep_cancel))) (fe51_pow2k_atom_ok onExit pl dst src dIn fe k)
  have hf51_pow22501_atom {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ Curve25519LoadedCtx pl) (dst src : BitVec 64) (dIn : Dfrac) (fe : Fe51) := by
    have hf : ctx ⊢ Field51LoadedCtx pl := Entails.trans hctx (curve25519LoadedCtx_field51 pl)
    exact AbiCallOk.mono_ctx (sep_dup2 (Entails.trans hf (by unfold Field51LoadedCtx; sep_cancel)) (sep_dup2 (Entails.trans hf (by unfold Field51LoadedCtx; sep_cancel)) (Entails.trans hf (by unfold Field51LoadedCtx; sep_cancel))))
      (fe51_pow22501_atom_ok onExit pl dst src dIn fe hpl.edwards.field51.ven_pow22501 hpl.edwards.field51.sym_mul hpl.edwards.field51.sym_pow2k)
  have hmont {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ Curve25519LoadedCtx pl) : MontgomeryContracts onExit pl ctx :=
    montgomery_contracts_holds hpl.montgomery hpl.edwards.field51
      (Entails.trans hctx (curve25519LoadedCtx_montgomery pl)) (Entails.trans hctx (curve25519LoadedCtx_field51 pl))
      (Entails.trans hctx (by unfold Curve25519LoadedCtx ScalarReducePrimarySubCtx; sep_cancel))
      (hf51_mul_atom hctx) (fun dst src dIn fe k => pow2kSpec_mont_eq dst src dIn fe k ▸ hf51_pow2k_atom hctx dst src dIn fe k) (hf51_pow22501_atom hctx)
      (fun dst src dIn yBs => hpl.edwards.sym_decompress ▸ hed.decompress_ok dst src dIn yBs (Entails.trans hctx (curve25519LoadedCtx_edwards pl)))
      (fun outPtr scPtr bs => hed.mul_base_clamped_atom_ok outPtr scPtr bs (Entails.trans hctx (curve25519LoadedCtx_edwards pl)))
      (fun outPtr selfPtr dqSelf pt P => hed.to_montgomery_atom_ok outPtr selfPtr dqSelf pt P (Entails.trans hctx (curve25519LoadedCtx_edwards pl)))
  refine {
    placement := hpl, edwards := hed, montgomery := fun hctx => hmont hctx
    subtle_black_box_u8_ok := fun {onExit ctx _} hctx => by
      rw [hpl.edwards.field51.sym_black_box]
      exact AbiCallOk.mono_ctx (Entails.trans hctx (Entails.trans (curve25519LoadedCtx_field51 pl) (by unfold Field51LoadedCtx; sep_cancel))) (subtle_black_box_u8_atom_ok onExit pl)
    subtle_ct_eq_32_atom_ok := fun {onExit ctx _} pA pB dA dB bsA bsB hctx => by
      have hf : ctx ⊢ Field51LoadedCtx pl := Entails.trans hctx (curve25519LoadedCtx_field51 pl)
      exact AbiCallOk.mono_ctx (sep_dup2 (Entails.trans hf (by unfold Field51LoadedCtx; sep_cancel)) (Entails.trans hf (by unfold Field51LoadedCtx; sep_cancel)))
        (subtle_ct_eq_32_atom_ok onExit pl pA pB dA dB bsA bsB hpl.edwards.field51.ven_ct_eq hpl.edwards.field51.sym_black_box)
    fe51_to_bytes_ok := fun {onExit ctx _} dst src dqIn fe hctx => by
      rw [hpl.edwards.field51.sym_to_bytes]
      exact AbiCallOk.mono_ctx (Entails.trans hctx (Entails.trans (curve25519LoadedCtx_field51 pl) (by unfold Field51LoadedCtx; sep_cancel))) (fe51_to_bytes_atom_ok onExit pl dst src dqIn fe)
    fe51_mul_ok := fun dst pA pB dA dB a b hctx => hpl.edwards.field51.sym_mul.symm ▸ hf51_mul_atom hctx dst pA pB dA dB a b
    fe51_pow2k_ok := fun dst src dIn fe k hctx => hpl.edwards.field51.sym_pow2k.symm ▸ hf51_pow2k_atom hctx dst src dIn fe k
    fe51_pow22501_atom_ok := fun dst src dIn fe hctx => hf51_pow22501_atom hctx dst src dIn fe
    scalar_from_bytes_mod_order_ok := fun inP sretP dq bs hctx =>
      scalar_from_bytes_mod_order_ok hpl.scalar (Entails.trans hctx (curve25519LoadedCtx_scalar hpl)) inP sretP dq bs
    x25519_dh_ok := fun hstack skPtr pkPtr sretPtr dqSk dqPk sk pk hctx => by
      rw [hpl.montgomery.sym_x25519_dh]
      exact AbiCallOk.conseq (spec := x25519DhCallSpec 1808 skPtr pkPtr sretPtr dqSk dqPk sk pk) hstack (fun _ => Entails.rfl)
        (fun _ _ => by dsimp only [x25519DhCallSpec, x25519Rfc7748DhCallSpec]; rw [x25519Pure_eq_x25519]; exact Entails.rfl)
        ((hmont hctx).x25519_diffie_hellman_ok skPtr pkPtr sretPtr dqSk dqPk sk pk)
    x25519_shared_drop_ok := fun stackNeed ptr bs hctx => by
      rw [hpl.montgomery.sym_x25519_shared_drop]; exact drop32_of_zeroize32 stackNeed ptr bs ((hmont hctx).x25519_public_key_zeroize_ok ptr bs)
    x25519_static_drop_ok := fun stackNeed ptr bs hctx => by
      rw [hpl.montgomery.sym_x25519_static_drop]; exact drop32_of_zeroize32 stackNeed ptr bs ((hmont hctx).x25519_ephemeral_secret_drop_ok ptr bs)
    mont_to_ed_ok := fun hstack uPtr sretPtr dq u sign hctx => by
      refine ((hmont hctx).sym_montgomery_to_edwards_ok sretPtr uPtr dq u.toList sign).conseq hstack ?_ ?_
      · intro rb; dsimp only [montToEdRelCallSpec, montgomeryToEdwardsSpec]
        apply pure_sepConj_elim_left; rintro ⟨hx0, hx1, _, hx8, huB, hsAl, hsB⟩
        exact pure_sepConj_intro_left ⟨hx8, hx0, hx1, u.property, hsAl, hsB, huB⟩ (by sep_cancel)
      · intro _ _; dsimp only [montToEdRelCallSpec, montgomeryToEdwardsSpec]; rw [montToEdwardsPure_eq_montLiftEd]
        cases montLiftEd u sign with
        | none => dsimp only [optEd51PtsTo, MontToEdRelOutOwn]; sep_cancel
        | some P =>
          dsimp only [optEd51PtsTo, MontToEdRelOutOwn]
          exact Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (pack_ed51Rep_out (sretPtr + 8#64) P))) (by sep_cancel)
    ed_torsion_free_ok := fun hstack ptPtr dq pt P hplTf hctx hctxTf hmc =>
      abiCallOk_of_rep (fun rb => by dsimp only [edIsTorsionFreeRelCallSpec]; apply pure_sepConj_elim_left; intro hp; exact pure_entails_of hp.2.1)
        fun p hbytes hval => (hed.is_torsion_free_ok ptPtr dq p P hplTf (Entails.trans hctx (curve25519LoadedCtx_edwards pl)) hctxTf hmc).conseq hstack
          (fun rb => by dsimp only [edIsTorsionFreeRelCallSpec, edwardsIsTorsionFreeSpec]; rw [hbytes]
                        apply pure_sepConj_elim_left; rintro ⟨hx0, _, _, hbnd⟩; exact pure_sepConj_intro_left ⟨hx0, hval, hbnd⟩ Entails.rfl)
          (fun _ rb' => by dsimp only [edIsTorsionFreeRelCallSpec, edwardsIsTorsionFreeSpec]; rw [hbytes]
                           apply pure_sepConj_elim_left; intro hx0; refine pure_sepConj_intro_left ?_ Entails.rfl
                           rw [hx0]; cases (edSmul edOrderL P == edZero) <;> rfl)
    ed_compress_ok := fun hstack ptPtr sretPtr dq pt P hctx =>
      abiCallOk_of_rep (fun rb => by dsimp only [edCompressRelCallSpec]; apply pure_sepConj_elim_left; intro hp; exact pure_entails_of hp.2.2.1)
        fun p hbytes hval => (hed.compress_ok sretPtr ptPtr dq p P (Entails.trans hctx (curve25519LoadedCtx_edwards pl))).conseq hstack
          (fun rb => by dsimp only [edCompressRelCallSpec, edwardsCompressSpec]; rw [hbytes]
                        apply pure_sepConj_elim_left; rintro ⟨hx0, hx8, _, _, hptB, hsB⟩
                        exact pure_sepConj_intro_left ⟨hx8, hx0, hval, hsB, hptB⟩ (by sep_cancel))
          (fun _ _ => by dsimp only [edCompressRelCallSpec, edwardsCompressSpec]; rw [hbytes]; sep_cancel)
    ed_neg_ok := fun stackNeed ptPtr sretPtr pt P hctx => by
      refine abiCallOk_of_rep (fun rb => by dsimp only [edNegRelCallSpec]; apply pure_sepConj_elim_left; intro hp; exact pure_entails_of hp.2.2.1)
        fun p hbytes hval rb cap hsp _hle => ?_
      apply Reaches.bupd_post
      refine Reaches.mono_pre ?_ (Reaches.mono_post ?_
        (hed.neg_ok sretPtr ptPtr .full p P (Entails.trans hctx (curve25519LoadedCtx_edwards pl)) rb cap hsp (Nat.zero_le cap)))
      · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        dsimp only [edNegRelCallSpec, edwardsNegSpec]; rw [hbytes]
        apply pure_sepConj_elim_left; rintro ⟨hx0, hx8, _, _, hptB, _, hsB⟩
        exact pure_sepConj_intro_left ⟨hx8, hx0, hval, hsB, hptB⟩ (by sep_cancel)
      · intro _; dsimp only [edNegRelCallSpec, edwardsNegSpec]
        have huninit : ptsTo ptPtr .full (ed51Bytes p) ⊢ |==> ptsToUninit ptPtr 160 := by
          simpa [length_ed51Bytes] using ptsTo_uninit_of_full ptPtr (ed51Bytes p)
        refine Entails.trans ?_ (bupd_frame_l _ _)
        refine sepConj_mono_right _ (Entails.trans ?_ (bupd_sepExists _))
        refine sepExists_mono fun _ => Entails.trans ?_ (bupd_frame_l _ _)
        refine sepConj_mono_right _ (Entails.trans ?_ (bupd_frame_l _ _))
        refine sepConj_mono_right _ (Entails.trans ?_ (bupd_frame_l _ _))
        exact sepConj_mono_right _ (Entails.trans
          (Entails.trans (by sep_cancel) (sepConj_mono huninit (pack_ed51Rep_out sretPtr (edNeg P)))) (bupd_frame_r _ _))
    ed_dsmb_ok := fun hstack aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b hctx hmc =>
      abiCallOk_of_rep (fun rb => by dsimp only [edDsmbRelCallSpec]; apply pure_sepConj_elim_left; intro hp; exact pure_entails_of hp.2.2.2.2.1)
        fun p hbytes hval => (hed.vartime_double_scalar_mul_ok sretPtr aPtr ptPtr bPtr dqA dqPt dqB a.toList p P b.toList
            (Entails.trans hctx (curve25519LoadedCtx_edwards pl)) hmc).conseq hstack
          (fun rb => by dsimp only [edDsmbRelCallSpec, edwardsVartimeDoubleScalarMulSpec]; rw [hbytes]
                        apply pure_sepConj_elim_left; rintro ⟨hx0, hx1, hx2, hx8, _, haLt, hbLt, haB, _, hptB, hbB, _, hsB⟩
                        exact pure_sepConj_intro_left ⟨hx8, hx0, hx1, hx2, hval, a.property, b.property, haLt, hbLt, hsB, haB, hptB, hbB⟩ (by sep_cancel))
          (fun _ _ => by dsimp only [edDsmbRelCallSpec, edwardsVartimeDoubleScalarMulSpec]; rw [hbytes]
                         exact Entails.trans (sepConj_mono_left _ (pack_ed51Rep_out sretPtr _)) (by sep_cancel))
    scalar_mod_ok := fun hstack inPtr sretPtr a hctx =>
      scalar_from_bytes_mod_order_uninit_sym_ok hpl.scalar (Entails.trans hctx (curve25519LoadedCtx_scalar hpl)) _ inPtr sretPtr a.toList a.property hstack
    scalar_wide_ok := fun hstack inPtr sretPtr dq a hctx =>
      AbiCallOk.conseq (spec := scalarFromBytesModOrderWideStackSpec _ inPtr sretPtr dq a.toList) (Nat.le_refl _)
        (fun rb => by dsimp only [scalarWideVecCallSpec, scalarFromBytesModOrderWideStackSpec]
                      apply pure_sepConj_elim_left; rintro ⟨hx0, hx8, hinB, hsB⟩
                      exact pure_sepConj_intro_left ⟨hx0, hx8, a.property, hinB, hsB⟩ Entails.rfl)
        (fun _ _ => Entails.rfl)
        (scalar_from_bytes_mod_order_wide_stack_ok hpl.scalar (Entails.trans hctx (curve25519LoadedCtx_scalar hpl)) hstack inPtr sretPtr dq a.toList)
    scalar52_mul_ok := fun outPtr aPtr bPtr dqA dqB a b hctx =>
      AbiCallOk.mono_ctx (Entails.trans hctx (curve25519LoadedCtx_scalar52Mul pl))
        (scalar52_mul_sym_ok hpl.scalar52Mul outPtr aPtr bPtr dqA dqB a b)
    scalar_ref_add_ok := fun aPtr bPtr sretPtr dqA dqB a b hctx =>
      AbiCallOk.mono_ctx (Entails.trans hctx (curve25519LoadedCtx_scalarAdd hpl))
        (scalar_ref_add_sym_ok hpl.scalarAdd aPtr bPtr sretPtr dqA dqB a b)
    scalar_val_add_ok := fun aPtr bPtr sretPtr dqA dqB a b hctx =>
      AbiCallOk.mono_ctx (Entails.trans hctx (curve25519LoadedCtx_scalarAdd hpl))
        (scalar_val_add_sym_ok hpl.scalarAdd aPtr bPtr sretPtr dqA dqB a b)
    scalar_ref_mul_ok := fun aPtr bPtr sretPtr dqA dqB a b hctx =>
      AbiCallOk.mono_ctx (Entails.trans hctx (curve25519LoadedCtx_scalarMul hpl))
        (scalar_ref_mul_sym_ok hpl.scalarMul aPtr bPtr sretPtr dqA dqB a b)
    scalar_val_mul_ok := fun aPtr bPtr sretPtr dqA dqB a b hctx =>
      AbiCallOk.mono_ctx (Entails.trans hctx (curve25519LoadedCtx_scalarMul hpl))
        (scalar_val_mul_sym_ok hpl.scalarMul aPtr bPtr sretPtr dqA dqB a b)
  }

theorem Curve25519Contracts.ed_torsion_free_leaves_ok {pl : LinkPlacement} (c : Curve25519Contracts pl)
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx] {stackNeed : Nat} (hstack : 4848 ≤ stackNeed := by decide)
    (hmusl : MuslRustLeavesPlacement pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl)
    (ptPtr : BitVec 64) (dq : Dfrac) (pt : List.Vector (BitVec 8) 160) (P : EdPoint)
    (hplTf : EdwardsTorsionFreePlacement pl)
    (hctx : ctx ⊢ Curve25519LoadedCtx pl) (hctxTf : ctx ⊢ EdwardsTorsionFreeCtx pl) :
    AbiCallOk onExit (pl.symAddr edwardsIsTorsionFreeSym) ctx (edIsTorsionFreeRelCallSpec stackNeed ptPtr dq pt P) :=
  c.ed_torsion_free_ok hstack ptPtr dq pt P hplTf hctx hctxTf (edwards_memcpy_of_leaves hmusl hleaves)

theorem Curve25519Contracts.ed_dsmb_leaves_ok {pl : LinkPlacement} (c : Curve25519Contracts pl)
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx] {stackNeed : Nat} (hstack : 5008 ≤ stackNeed := by decide)
    (hmusl : MuslRustLeavesPlacement pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl)
    (aPtr ptPtr bPtr sretPtr : BitVec 64) (dqA dqPt dqB : Dfrac)
    (a : List.Vector (BitVec 8) 32) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) (b : List.Vector (BitVec 8) 32)
    (hctx : ctx ⊢ Curve25519LoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr edwardsVartimeDoubleScalarMulSym) ctx (edDsmbRelCallSpec stackNeed aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b) :=
  c.ed_dsmb_ok hstack aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b hctx (edwards_memcpy_of_leaves hmusl hleaves)

end LibsignalBinary.Proofs.Crypto.Curve25519.Top
