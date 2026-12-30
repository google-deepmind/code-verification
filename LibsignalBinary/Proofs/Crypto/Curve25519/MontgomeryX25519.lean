/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryStep
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryLadder
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryToEdwards
import ProofLib.Arm64.V5
import GeneratedLean.VDec.C25519V5MontZeroizeDecomp
import GeneratedLean.VDec.C25519V5EphemeralSecretDropDecomp
import GeneratedLean.VDec.C25519V5X25519PkZeroizeDecomp
import GeneratedLean.VDec.C25519V5X25519DhDecomp
import GeneratedLean.VDec.C25519V5X25519PkFromEphDecomp

/-!
# Verification of `x25519-dalek` Entrypoints, Zeroization, & `MontgomeryContracts` (`MontgomeryX25519`)

Proves `0-sorry` `AbiCallOk` contracts via **ProofLib V5** (Tier-1 `BufReaches` for zeroize leaves
and Tier-0 `MidProg` `wpProgCall` for call wrappers) for:
- `<MontgomeryPoint as Zeroize>::zeroize` (`montgomery_zeroize_atom_ok`)
- `<EphemeralSecret as Drop>::drop` / `<StaticSecret as Drop>::drop`
  (`x25519_ephemeral_secret_drop_atom_ok`)
- `<PublicKey as Zeroize>::zeroize` / `<SharedSecret as Drop>::drop`
  (`x25519_public_key_zeroize_atom_ok`)
- `StaticSecret::diffie_hellman` (`x25519_diffie_hellman_atom_ok`)
- `<PublicKey as From<&EphemeralSecret>>::from` / `<PublicKey as From<&StaticSecret>>::from`
  (`x25519_public_key_from_secret_atom_ok`)

and bundles all 10 `curve25519_dalek::montgomery` + `x25519_dalek` `AbiCallOk` contracts into
`MontgomeryContracts` (`montgomery_contracts_holds`) for
[LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryX25519

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk AbiFlavor Reaches Entails emp
  ptsTo ptsToUninit sepConj_emp sepConj_elim_right sepConj_mono_right sepExists_mono
  pure_sepConj_elim_left pure_sepConj_intro_left bupd_frame_l bupd_sepExists
  ptsTo_uninit_of_full ptsTo_split_at
)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_relocs fnSpecAt_iff_abiCallOk)
open ProofLib.V4 (Val CallConv SymId CallConvId AllocaId V4CallSpec)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64AbiLowerSoundTermNoTpidr arm64V4Arch
  aapcs64Sret aapcs64CallConv readCallConvArgs readCallConvRets
  callConvToCallSig? FrameChunksAbLayout
)
open ProofLib.Arm64.V4.V4CallSpec (toCallSpec toAbiSpec toCallSpec_toAbiSpec_eq)
open ProofLib.Core.V5 (
  MidProg MidFn wpProgCall wpProgCall_enter wpProgCall_enter_noAllocas
  Mem2RegPlan checkMem2Reg_empty promoteFn initRegs BufReaches BufCell
)
open ProofLib.Arm64.V5 (
  Arm64ExtSound arm64ExtSound_empty arm64ExtSound_withCall
  Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add arm64NoTpidr_to_with
  abiCallOk_of_wpProgCall abiCallOk_of_funcIR_buf_noTpidr_conseq
  bufWitness_intro v4SpecExact mkV4SretSpec allocaRes_extract_bounds
)
open VerifiedLibraries.Common (EdPoint edBasepoint edSmul clampScalarBytes clampScalar natToLeBytes)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (Field51Placement Field51LoadedCtx)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  list_len32_expand fe51_to_bytes_atom_ok subtle_ct_eq_32_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point Ed51Valid ed51Bytes length_ed51Bytes edToMontU decompressSpec
  edwardsToMontgomerySpec edwardsMulBaseClampedSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (
  fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec
  montgomeryZeroizeSym montgomeryMulSym montgomeryMulClampedSym montgomeryToEdwardsSym
  x25519DiffieHellmanSym x25519SharedSecretDropSym x25519StaticSecretDropSym
  x25519PublicKeyFromStaticSym edwardsMulBaseClampedSym edwardsToMontgomerySym
  publicKeyFromSecretCallOffsets MontgomeryPlacement MontgomeryLoadedCtx
  instSepPersistentMontgomeryLoadedCtx zeroize32Spec x25519Drop32CallSpec
  montProjectiveAsAffineSpec montDiffAddAndDoubleSpec montgomeryMulSpec
  montgomeryMulClampedSpec montgomeryToEdwardsSpec x25519DhCallSpec
  x25519PublicKeyFromSecretSpec x25519Pure
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryStep (
  mont_projective_as_affine_atom_ok mont_diff_add_and_double_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryLadder (
  montgomery_mul_atom_ok montgomery_mul_clamped_atom_ok clampScalarBytes_len32
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryToEdwards (montgomery_to_edwards_atom_ok)
open GeneratedLean.VDec.C25519V5MontZeroizeDecomp (
  c25519MontZeroize_cc c25519MontZeroize_ccTable c25519MontZeroize_l2 c25519MontZeroize_lowerSound
)
open GeneratedLean.VDec.C25519V5EphemeralSecretDropDecomp (
  c25519EphemeralSecretDrop_ccTable c25519EphemeralSecretDrop_lowerSound
)
open GeneratedLean.VDec.C25519V5X25519PkZeroizeDecomp (
  c25519X25519PkZeroize_cc c25519X25519PkZeroize_ccTable c25519X25519PkZeroize_hints
  c25519X25519PkZeroize_l2 c25519X25519PkZeroize_lowerSound
)
open GeneratedLean.VDec.C25519V5X25519DhDecomp (
  c25519X25519Dh_cc c25519X25519Dh_ccTable c25519X25519Dh_hints c25519X25519Dh_l2
  c25519X25519Dh_lowerSoundWith
)
open GeneratedLean.VDec.C25519V5X25519PkFromEphDecomp (
  c25519X25519PkFromEph_cc c25519X25519PkFromEph_ccTable c25519X25519PkFromEph_hints
  c25519X25519PkFromEph_l2 c25519X25519PkFromEph_lowerSoundWith
)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom
  rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom
  rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom
  rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom
  rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom
  rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom
  rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom
  rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom
  rNvXs4_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_15EphemeralSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4dropAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom
  rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom cst16_off880Atom
)

export LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (
  MontgomeryPlacement MontgomeryLoadedCtx instSepPersistentMontgomeryLoadedCtx
)

/-! ## 1. Internal Atom Aliases, V5 Seam Helpers, & `Drop` Weakening -/

private abbrev mzAtom := rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom
private abbrev affAtom := rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom
private abbrev dadAtom := rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom
private abbrev mulAtom := rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
private abbrev mcAtom := rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom
private abbrev teAtom := rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom
private abbrev dhAtom := rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom
private abbrev pkzAtom := rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom
private abbrev pkfAtom := rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom
private abbrev epdAtom := rNvXs4_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_15EphemeralSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4dropAtom
private abbrev bbAtom := rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
private abbrev ctAtom := rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
private abbrev tbAtom := rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom

private theorem resolveTarget_sym0 (pl : LinkPlacement) (s : String) :
    pl.resolveTarget (.sym s false) 0 = pl.symAddr s := by
  simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]

private theorem ctx_atomVeneersLoaded {ctx : SepProp} {atom : CodeAtom} {pl : LinkPlacement}
    (h : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      pl.veneerAt atom.id r.offset = none) : ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (sepConj_emp ctx ▸ sepConj_elim_right ctx emp) (atomVeneersLoaded_of_relocs h)

private theorem ab_slot_bnd {base : BitVec 64} {total off sz : Nat}
    (hBase : base.toNat + total ≤ 2 ^ 64) (hle : off + sz ≤ total) (hsz : 0 < sz := by decide) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega

private theorem ptsTo_32_of_w128_copy {dst dst2 : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length = 32) (hdst2 : dst + 16#64 = dst2 := by bv_solve) :
    ptsTo dst .full (Val.encodeLE .w128 (Val.decodeLE .w128
      (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 bs)))) ∗
    ptsTo dst2 .full (Val.encodeLE .w128 (Val.decodeLE .w128
      (List.take ProofLib.V4.MemW.w128.bytes (List.drop 16 bs)))) =
    ptsTo dst .full bs := by
  have h0 : Val.encodeLE .w128 (Val.decodeLE .w128
      (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 bs))) = bs.take 16 := by
    simpa [ProofLib.V4.MemW.bytes] using Val.encodeLE_decodeLE .w128 (bs := bs.take 16) (by simp [hlen])
  have h1 : Val.encodeLE .w128 (Val.decodeLE .w128
      (List.take ProofLib.V4.MemW.w128.bytes (List.drop 16 bs))) = bs.drop 16 := by
    have hEq : List.take 16 (List.drop 16 bs) = bs.drop 16 := List.take_of_length_le (by simp [hlen])
    simpa [ProofLib.V4.MemW.bytes, hEq] using Val.encodeLE_decodeLE .w128 (bs := bs.drop 16) (by simp [hlen])
  rw [h0, h1, ← hdst2]
  exact (ptsTo_split_at (addr := dst) (n := 16) (by omega) (by omega)).symm

private theorem reaches_post_bupd_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {rb : MachineRegs} {cap : Nat} {Q₁ Q₂ : MachineRegs → SepProp} {fl : AbiFlavor}
    (h : ∀ rb', Q₁ rb' ⊢ |==> Q₂ rb')
    (hr : Reaches onExit pc P (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜AtomSep.CalleeSavedPreservedFor fl rb rb'⌝ ∗ AtomSep.regsOwn rb' ∗
      AtomSep.StackBelow rb.sp cap ∗ Q₁ rb')) :
    Reaches onExit pc P (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜AtomSep.CalleeSavedPreservedFor fl rb rb'⌝ ∗ AtomSep.regsOwn rb' ∗
      AtomSep.StackBelow rb.sp cap ∗ Q₂ rb') := by
  apply Reaches.bupd_post
  refine Reaches.mono_post (fun pc' => Entails.trans ?_ (bupd_frame_l _ _)) hr
  refine sepConj_mono_right _ (Entails.trans ?_ (bupd_sepExists _))
  refine sepExists_mono fun rb' => Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ (Entails.trans ?_ (bupd_frame_l _ _))
  refine sepConj_mono_right _ (Entails.trans ?_ (bupd_frame_l _ _))
  exact sepConj_mono_right _ (h rb')

private theorem fnSpecAt_of_forall_abiCallOk
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig) (hFlav : sig.flavor = .sysv := by rfl)
    (hCall : ∀ rb : MachineRegs, ∃ abi : AbiSpec,
      abi.stackNeed ≤ stackNeed ∧ (v4Spec.pre (readCallConvArgs cc rb) ⊢ abi.pre rb) ∧
      (∀ rb', abi.post rb rb' ⊢ |==> v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb')) ∧
      AbiCallOk onExit entry ctx abi .sysv) :
    ctx ⊢ FnSpecAt onExit entry (toCallSpec sig v4Spec) := by
  rw [fnSpecAt_iff_abiCallOk, toCallSpec_toAbiSpec_eq hSig]
  change AbiCallOk onExit entry ctx (toAbiSpec cc stackNeed v4Spec) sig.flavor
  rw [hFlav, AbiCallOk.def_iff]
  intro rb cap hsp hcap
  obtain ⟨abi, hst, hpre, hpost, hok⟩ := hCall rb
  exact reaches_post_bupd_frame hpost
    (Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre)))
      (hok rb cap hsp (Nat.le_trans hst hcap)))

private theorem abiCallOk_of_wpProgCall_exact
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {abiSpec : AbiSpec} (args : List Val) (Pre : SepProp) (post : List Val → SepProp)
    (hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) .sysv = some sig)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ ⌜readCallConvArgs cc rb = args⌝ ∗ Pre)
    (hPost : ∀ rb rb' : MachineRegs, post (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hWp : Pre ⊢ wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 }
      (fun o _ => onExit o) sym ccId args post)
    (hStack : stackOf sym ≤ abiSpec.stackNeed := by exact Nat.le_refl _) :
    AbiCallOk onExit (ext.symAddr sym) ctx abiSpec := by
  let vSpec := v4SpecExact ccId args Pre post
  have hAbi := abiCallOk_of_wpProgCall hLinked (tp := 0#64) (sym := sym) (ccId := ccId)
    (spec := vSpec) hLookup hSig fun _ => by
      dsimp only [vSpec, v4SpecExact]; exact pure_sepConj_elim_left fun h => h ▸ hWp
  change AbiCallOk onExit (ext.symAddr sym) ctx (toAbiSpec cc (stackOf sym) vSpec) at hAbi
  exact AbiCallOk.conseq (spec := toAbiSpec cc (stackOf sym) vSpec) hStack hPre hPost hAbi

private theorem wpProgCall_enter_slot0
    {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx}
    {sym : SymId} {cc : CallConvId} {mf : MidFn} {sz al : Nat}
    {args : List Val} {Pre : SepProp} {post : List Val → SepProp}
    (hLook : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hSlot : mf.fn.allocas[0]? = some { size := sz, align := al })
    (hBody : ∀ ab : AllocaId → BitVec 64, mf.abPred ab → (ab 0).toNat + sz ≤ 2 ^ 64 →
      Pre ∗ ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic mf.fn.allocas ab ⊢
        ProofLib.V4.wpFnTerm
          (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased ext { tlsBase := 0#64 } mf.fn ab
          (fun rets => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic mf.fn.allocas ab ∗ post rets))
          (fun rets => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic mf.fn.allocas ab ∗ post rets))
          (fun o _ => onExit o) args) :
    Pre ⊢ wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) sym cc args post := by
  refine wpProgCall_enter (A := arm64V4Arch) hLook hCc fun ab hab => ?_
  refine Entails.trans (sepConj_mono_right _ (by
    rw [ProofLib.Arm64.V5.midAllocaRes_arm64_eq]
    exact allocaRes_extract_bounds mf.fn.allocas ab)) ?_
  rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm Pre, AtomSep.sepConj_assoc]
  exact pure_sepConj_elim_left fun hBnd => by
    rw [← ProofLib.Arm64.V5.midAllocaRes_arm64_eq]
    exact hBody ab hab (hBnd 0 { size := sz, align := al } hSlot)

/-- Weaken an exact 32-byte zeroization contract (`zeroize32Spec`) to `x25519Drop32CallSpec`. -/
theorem drop32_of_zeroize32 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} (stackNeed : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (hok : AbiCallOk onExit entry ctx (zeroize32Spec ptr bs)) :
    AbiCallOk onExit entry ctx (x25519Drop32CallSpec stackNeed ptr bs) := by
  refine AbiCallOk.elim_post_bupd (spec := x25519Drop32CallSpec stackNeed ptr bs) ?_
  refine AbiCallOk.conseq (spec := zeroize32Spec ptr bs) (Nat.zero_le stackNeed)
    (fun _ => Entails.refl _) (fun _ _ => ?_) hok
  simpa [zeroize32Spec, x25519Drop32CallSpec] using ptsTo_uninit_of_full ptr (List.replicate 32 0#8)

/-! ## 2. 32-Byte Volatile Zeroization & `Drop::drop` Contracts (Tier 1 `BufReaches` + Tier 0 `MidProg`) -/

private theorem zeroize32_buf_reaches (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (ptr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 32) :
    BufReaches (promoteFn c25519MontZeroize_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 (ptr + 31#64)] nrs) ∧
                     m' = [.init ptr .full (List.replicate 32 0#8)])
      c25519MontZeroize_l2.entry [.int .w64 ptr] (initRegs Mem2RegPlan.empty)
      [.init ptr .full bs] := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩ :=
    list_len32_expand hlen
  buf_enter
  buf_pure 4
  buf_store 0
  · exact BufCell.write_init_w8_zero _ _ _ (by simp) (by simp)
  dsimp only [List.set]
  repeat (
    buf_pure 8
    buf_store 0
    · exact BufCell.write_init_w8 _ _ _ _ (by simp) (by simp)
    dsimp only [List.set])
  buf_ret
  exact ⟨⟨_, rfl⟩, rfl⟩

private theorem zeroize32_of_lowerSound
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : ProofLib.V4.CallConvTable Arm64Loc} {ptr : BitVec 64} {bs : List (BitVec 8)}
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx
      (Arm64EnvCtx.empty (fun _ => 0#64) ccTable) c25519MontZeroize_cc 0 .sysv c25519MontZeroize_l2) :
    AbiCallOk onExit entry ctx (zeroize32Spec ptr bs) := by
  let vSpec := v4SpecExact 0 [.int .w64 ptr]
    (⌜bs.length = 32⌝ ∗ ptsTo ptr .full bs)
    (fun _ => ptsTo ptr .full (List.replicate 32 0#8))
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq
    (plan := Mem2RegPlan.empty) (checkMem2Reg_empty _) rfl (Nat.le_refl 0) hLower vSpec
    (fun rb => by
      dsimp only [zeroize32Spec, vSpec, v4SpecExact, readCallConvArgs, c25519MontZeroize_cc]
      refine pure_sepConj_elim_left fun ⟨hx0, hlen, _⟩ => ?_
      exact pure_sepConj_intro_left (by rw [← hx0]; rfl)
        (pure_sepConj_intro_left hlen (Entails.refl _)))
    (fun _ _ => Entails.refl _)
    (fun args ab => by
      dsimp only [vSpec, v4SpecExact]
      refine pure_sepConj_elim_left fun hargs => pure_sepConj_elim_left fun hlen => ?_
      subst hargs
      exact bufWitness_intro (m₀ := [.init ptr .full bs])
        (m₁ := [.init ptr .full (List.replicate 32 0#8)]) (F := emp)
        (zeroize32_buf_reaches _ ab ptr bs hlen)
        (by simp [ProofLib.Arm64.V5.interpBufMem_arm64_init, ProofLib.Arm64.V5.interpBufMem_arm64_nil]; exact Entails.refl _)
        (by simp [ProofLib.Arm64.V5.interpBufMem_arm64_init, ProofLib.Arm64.V5.interpBufMem_arm64_nil]; exact Entails.refl _)
        (hLe := ProofLib.Core.V5.instBufRawLeEmpty _))

/-- `<MontgomeryPoint as Zeroize>::zeroize` writes 32 zero bytes to `[ptr, ptr + 32)`. -/
theorem montgomery_zeroize_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom.id)
      (CodeAtomLoaded
        rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom pl)
      (zeroize32Spec ptr bs) :=
  zeroize32_of_lowerSound (c25519MontZeroize_lowerSound onExit pl (CodeAtomLoaded mzAtom pl)
    (Arm64EnvCtx.empty (fun _ => 0#64) c25519MontZeroize_ccTable)
    (Entails.refl _) (ctx_atomVeneersLoaded (by intro r hr; cases hr)))

/-- `<EphemeralSecret as Drop>::drop` / `<StaticSecret as Drop>::drop` writes 32 zero bytes
    to `[ptr, ptr + 32)`. -/
theorem x25519_ephemeral_secret_drop_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs4_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_15EphemeralSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4dropAtom.id)
      (CodeAtomLoaded
        rNvXs4_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_15EphemeralSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4dropAtom pl)
      (zeroize32Spec ptr bs) :=
  zeroize32_of_lowerSound (c25519EphemeralSecretDrop_lowerSound onExit pl (CodeAtomLoaded epdAtom pl)
    (Arm64EnvCtx.empty (fun _ => 0#64) c25519EphemeralSecretDrop_ccTable)
    (Entails.refl _) (ctx_atomVeneersLoaded (by intro r hr; cases hr)))

/-- `<PublicKey as Zeroize>::zeroize` / `<SharedSecret as Drop>::drop` tail-jumps (`b`) to
    `<MontgomeryPoint as Zeroize>::zeroize`. -/
theorem x25519_public_key_zeroize_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hcode_pk :
      ctx ⊢ CodeAtomLoaded
        rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom pl)
    (hcode_mont :
      ctx ⊢ CodeAtomLoaded
        rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom pl)
    (hven :
      pl.veneerAt
        rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom.id
        0x0 = none)
    (hsym :
      pl.symAddr montgomeryZeroizeSym =
        pl.atomAddr
          rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom.id)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom.id)
      ctx (zeroize32Spec ptr bs) := by
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr montgomeryZeroizeSym else pl.atomAddr pkzAtom.id
  let zSpec := v4SpecExact 1 [.int .w64 ptr]
    (⌜bs.length = 32 ∧ ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ptr .full bs)
    (fun _ => ptsTo ptr .full (List.replicate 32 0#8))
  let ext := ProofLib.Arm64.V5.Arm64EnvCtx.withCall
    (Arm64EnvCtx.empty symAddr c25519X25519PkZeroize_ccTable) 0 1 zSpec
  let stackOf : SymId → Nat := fun _ => 0
  let P := MidProg.add MidProg.empty 1 { fn := c25519X25519PkZeroize_l2, cc := 0 }
  have hSig1 : callConvToCallSig? c25519X25519PkZeroize_cc 0 .sysv = some (CallSig.c 1 1 0 .sysv) := rfl
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall (arm64ExtSound_empty symAddr c25519X25519PkZeroize_ccTable stackOf) rfl hSig1
      (fnSpecAt_of_forall_abiCallOk hSig1 rfl fun rb =>
        ⟨zeroize32Spec ptr bs, Nat.le_refl 0,
          by dsimp only [zSpec, v4SpecExact, zeroize32Spec, readCallConvArgs, c25519X25519PkZeroize_cc]
             refine pure_sepConj_elim_left fun hargs => pure_sepConj_elim_left fun ⟨hlen, hbnd⟩ => ?_
             exact pure_sepConj_intro_left ⟨by cases hargs; rfl, hlen, hbnd⟩ (Entails.refl _),
          fun _ => AtomSep.bupd_intro _,
          by dsimp only [symAddr]; rw [hsym]
             exact AbiCallOk.mono_ctx hcode_mont (montgomery_zeroize_atom_ok onExit pl ptr bs)⟩)
  have hVenPk : ctx ⊢ AtomVeneersLoaded pkzAtom pl := ctx_atomVeneersLoaded fun r hr hk =>
    (by decide : ∀ r ∈ pkzAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x0) r hr hk ▸ hven
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) (mf := { fn := c25519X25519PkZeroize_l2, cc := 0 }) rfl
      fun envCtx _ _ _ hEnvCalls =>
        arm64NoTpidr_to_with <| c25519X25519PkZeroize_lowerSound onExit pl ctx envCtx hcode_pk hVenPk
          fun desc calleeCc sig spec hMem hLook hSig hCall => by
            have hEq : desc = { sym := 0, target := .sym montgomeryZeroizeSym false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv } := by
              simpa [c25519X25519PkZeroize_hints, montgomeryZeroizeSym] using hMem
            subst hEq; refine ⟨rfl, ?_⟩
            rw [resolveTarget_sym0]
            exact hEnvCalls 0 1 calleeCc sig spec hLook hSig hCall
  refine abiCallOk_of_wpProgCall_exact [.int .w64 ptr]
    (⌜bs.length = 32 ∧ ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ptr .full bs)
    (fun _ => ptsTo ptr .full (List.replicate 32 0#8)) hLinked (sym := 1) (ccId := 0) rfl hSig1
    (fun rb => by
      dsimp only [zeroize32Spec, readCallConvArgs, c25519X25519PkZeroize_cc]
      refine pure_sepConj_elim_left fun ⟨hx0, hlen, hbnd⟩ => ?_
      exact pure_sepConj_intro_left (by rw [← hx0]; rfl) (pure_sepConj_intro_left ⟨hlen, hbnd⟩ (Entails.refl _)))
    (fun _ _ => Entails.refl _)
    (by
      refine wpProgCall_enter_noAllocas (A := arm64V4Arch)
        (mf := { fn := c25519X25519PkZeroize_l2, cc := 0 })
        (MidProg.lookup_add_eq MidProg.empty 1 _) rfl rfl fun _ _ => ?_
      prog_enter; prog_steps
      apply ProofLib.Arm64.V5.arm64WpProgTerm_tailCall_ext (F := emp)
        (MidProg.lookup_add_ne MidProg.empty _ (by decide))
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ..)
      · rw [sepConj_emp]; exact pure_sepConj_intro_left rfl (Entails.refl _)
      · intro _; rw [sepConj_emp]; exact Entails.refl _)

/-! ## 3. `StaticSecret::diffie_hellman` & `PublicKey::from` (Tier 0 `MidProg`) -/

/-- `StaticSecret::diffie_hellman(sret_x8, sk_x0, pk_x1)` copies `pk` and `sk` onto its 80-byte
    stack frame and calls `MontgomeryPoint::mul_clamped`, leaving `[skPtr]` and `[pkPtr]` intact. -/
theorem x25519_diffie_hellman_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom pl)
    (hven :
      pl.veneerAt
        rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom.id
        0x24 = none)
    (hsym_mul_clamped :
      pl.symAddr montgomeryMulClampedSym =
        pl.atomAddr
          rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id)
    (hmul_clamped : ∀ outPtr uPtr scPtr dqU uBytes scBytes,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id)
        ctx (montgomeryMulClampedSpec outPtr uPtr scPtr dqU uBytes scBytes))
    (skPtr pkPtr sretPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk pk : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom.id)
      ctx (x25519DhCallSpec 1808 skPtr pkPtr sretPtr dqSk dqPk sk pk) := by
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr montgomeryMulClampedSym else pl.atomAddr dhAtom.id
  let mcV4Spec := mkV4SretSpec 1 2
    (fun outPtr xs => match xs with
      | [uPtr, scPtr] =>
        ⌜pk.length = 32 ∧ sk.length = 32 ∧
          outPtr.toNat + 32 ≤ 2 ^ 64 ∧ uPtr.toNat + 32 ≤ 2 ^ 64 ∧ scPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsToUninit outPtr 32 ∗ ptsTo uPtr .full pk ∗ ptsTo scPtr .full sk
      | _ => ⌜False⌝)
    (fun outPtr xs => match xs with
      | [uPtr, scPtr] =>
        ptsTo outPtr .full (x25519Pure sk pk) ∗ ptsTo uPtr .full pk ∗ ptsTo scPtr .full (clampScalarBytes sk)
      | _ => ⌜False⌝)
  let ext := ProofLib.Arm64.V5.Arm64EnvCtx.withCall
    (Arm64EnvCtx.empty symAddr c25519X25519Dh_ccTable) 0 1 mcV4Spec
  let stackOf : SymId → Nat := fun s => if s == 0 then 1728 else 1808
  let mfDh : MidFn := {
    fn := c25519X25519Dh_l2, cc := 0,
    abPred := FrameChunksAbLayout c25519X25519Dh_hints.frameSize c25519X25519Dh_hints.chunks
  }
  let P := MidProg.add MidProg.empty 1 mfDh
  have hSig0 : callConvToCallSig? c25519X25519Dh_cc 1808 .sysv = some (CallSig.sret 2 1808 .sysv) := rfl
  have hSig1 : callConvToCallSig? (aapcs64Sret 2) 1728 .sysv =
      some { argLocs := [.x ⟨0, by decide⟩, .x ⟨1, by decide⟩, .sret], retLocs := [], stackNeed := 1728, flavor := .sysv } := rfl
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall (arm64ExtSound_empty symAddr c25519X25519Dh_ccTable stackOf) rfl hSig1
      (fnSpecAt_of_forall_abiCallOk hSig1 rfl fun rb =>
        ⟨montgomeryMulClampedSpec rb.x8 rb.x0 rb.x1 .full pk sk, Nat.le_refl 1728,
          by dsimp only [mcV4Spec, mkV4SretSpec, montgomeryMulClampedSpec, readCallConvArgs,
               aapcs64Sret, aapcs64CallConv, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs]
             refine pure_sepConj_elim_left fun ⟨hpk, hsk, ho, hu, hsc⟩ => ?_
             exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, hpk, hsk, ho, hu, hsc⟩ (Entails.refl _),
          fun _ => AtomSep.bupd_intro _,
          by dsimp only [symAddr]; rw [hsym_mul_clamped]; exact hmul_clamped rb.x8 rb.x0 rb.x1 .full pk sk⟩)
  have hVenDh : ctx ⊢ AtomVeneersLoaded dhAtom pl := ctx_atomVeneersLoaded fun r hr hk =>
    (by decide : ∀ r ∈ dhAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x24) r hr hk ▸ hven
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) (mf := mfDh) rfl
      fun envCtx _ _ _ hEnvCalls =>
        c25519X25519Dh_lowerSoundWith onExit pl ctx envCtx 1728 (fun _ => 1728) hcode hVenDh
          (fun _ _ => Nat.le_refl _) fun desc calleeCc sig spec hMem hLook hSig hCall => by
            have hEq : desc = { sym := 0, target := .sym montgomeryMulClampedSym false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv } := by
              simpa [c25519X25519Dh_hints, montgomeryMulClampedSym] using hMem
            subst hEq; refine ⟨rfl, ?_⟩
            rw [resolveTarget_sym0]
            exact hEnvCalls 0 1 calleeCc sig spec hLook hSig hCall
  refine abiCallOk_of_wpProgCall_exact [.int .w64 sretPtr, .int .w64 skPtr, .int .w64 pkPtr]
    (⌜sk.length = 32 ∧ pk.length = 32 ∧
      skPtr.toNat + 32 ≤ 2 ^ 64 ∧ pkPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
     ptsTo skPtr dqSk sk ∗ ptsTo pkPtr dqPk pk ∗ ptsToUninit sretPtr 32)
    (fun _ => ptsTo skPtr dqSk sk ∗ ptsTo pkPtr dqPk pk ∗ ptsTo sretPtr .full (x25519Pure sk pk))
    hLinked (sym := 1) (ccId := 0) rfl hSig0
    (fun rb => by
      dsimp only [x25519DhCallSpec, readCallConvArgs, c25519X25519Dh_cc]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx8, hsk, hpk, hb0, hb1, hb8⟩ => ?_
      exact pure_sepConj_intro_left (by rw [← hx0, ← hx1, ← hx8]; rfl)
        (pure_sepConj_intro_left ⟨hsk, hpk, hb0, hb1, hb8⟩ (Entails.refl _)))
    (fun _ _ => Entails.refl _)
    (by
      refine pure_sepConj_elim_left fun ⟨hsk_len, hpk_len, _, _, hsret_bnd⟩ => ?_
      refine wpProgCall_enter_slot0 (mf := mfDh) (sz := 64) (al := 16)
        (MidProg.lookup_add_eq MidProg.empty 1 mfDh) rfl rfl fun ab _ hab0 => ?_
      prog_alloca_split (ab 0) into [16, 16, 16, 16]
      prog_enter; prog_steps
      have hbnd0 : (ab 0).toNat + 32 ≤ 2 ^ 64 := by omega
      have hbnd32 : (ab 0 + 32#64).toNat + 32 ≤ 2 ^ 64 := ab_slot_bnd hab0 (by decide)
      refine Entails.trans (show _ ⊢
          (ptsToUninit sretPtr 32 ∗ ptsTo (ab 0) .full pk ∗ ptsTo (ab 0 + 32#64) .full sk) ∗
          (ptsTo skPtr dqSk sk ∗ ptsTo pkPtr dqPk pk ∗
            ⌜(ab 0).toNat + ({ size := 64, align := 16 } : ProofLib.V4.AllocaSlot).size ≤ 2 ^ 64⌝) by
        rw [← ptsTo_32_of_w128_copy hpk_len, ← ptsTo_32_of_w128_copy hsk_len]; sep_perm) ?_
      prog_ext_call! => _
      prog_steps
      have hcl : (clampScalarBytes sk).length = 32 := clampScalarBytes_len32 hsk_len
      prog_reclaim; sep_perm)

/-- `<PublicKey as From<&EphemeralSecret>>::from` / `<PublicKey as From<&StaticSecret>>::from`
    copies `sk` onto its 224-byte stack frame, calls `EdwardsPoint::mul_base_clamped`, and
    converts the resulting `EdwardsPoint` to Montgomery $u$-bytes via `EdwardsPoint::to_montgomery`. -/
theorem x25519_public_key_from_secret_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom pl)
    (hven : ∀ off ∈ publicKeyFromSecretCallOffsets,
      pl.veneerAt
        rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom.id
        off = none)
    (hsym_mul_base :
      pl.symAddr edwardsMulBaseClampedSym =
        pl.atomAddr
          rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id)
    (hsym_to_mont :
      pl.symAddr edwardsToMontgomerySym =
        pl.atomAddr
          rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id)
    (hmul_base : ∀ outPtr scPtr bs,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id)
        ctx (edwardsMulBaseClampedSpec outPtr scPtr bs))
    (hto_mont : ∀ outPtr selfPtr dqSelf pt P,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id)
        ctx (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P))
    (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom.id)
      ctx (x25519PublicKeyFromSecretSpec sretPtr skPtr dqSk sk) := by
  let P_ed : EdPoint := edSmul (clampScalar sk) edBasepoint
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr edwardsMulBaseClampedSym
    else if s == 1 then pl.symAddr edwardsToMontgomerySym else pl.atomAddr pkfAtom.id
  let mbV4Spec := mkV4SretSpec 1 1
    (fun outPtr xs => match xs with
      | [scPtr] => ⌜sk.length = 32 ∧ outPtr.toNat + 160 ≤ 2 ^ 64 ∧ scPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsToUninit outPtr 160 ∗ ptsTo scPtr .full sk
      | _ => ⌜False⌝)
    (fun outPtr xs => match xs with
      | [scPtr] => (∃ₛ pt : Ed51Point, ⌜Ed51Valid pt P_ed⌝ ∗ ptsTo outPtr .full (ed51Bytes pt)) ∗
          ptsTo scPtr .full (clampScalarBytes sk)
      | _ => ⌜False⌝)
  let tmV4Spec := mkV4SretSpec 1 1
    (fun outPtr xs => match xs with
      | [selfPtr] => ⌜outPtr.toNat + 32 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
          ptsToUninit outPtr 32 ∗ (∃ₛ pt : Ed51Point, ⌜Ed51Valid pt P_ed⌝ ∗ ptsTo selfPtr .full (ed51Bytes pt))
      | _ => ⌜False⌝)
    (fun outPtr xs => match xs with
      | [selfPtr] => ptsTo outPtr .full (natToLeBytes 32 (edToMontU P_ed)) ∗ ptsToUninit selfPtr 160
      | _ => ⌜False⌝)
  let ext := ProofLib.Arm64.V5.Arm64EnvCtx.withCall
    (ProofLib.Arm64.V5.Arm64EnvCtx.withCall
      (Arm64EnvCtx.empty symAddr c25519X25519PkFromEph_ccTable) 0 1 mbV4Spec) 1 1 tmV4Spec
  let stackOf : SymId → Nat := fun s => if s == 2 then 1920 else 1696
  let mfPkf : MidFn := {
    fn := c25519X25519PkFromEph_l2, cc := 0,
    abPred := FrameChunksAbLayout c25519X25519PkFromEph_hints.frameSize c25519X25519PkFromEph_hints.chunks
  }
  let P := MidProg.add MidProg.empty 2 mfPkf
  let sig1 : CallSig := { argLocs := [.x ⟨0, by decide⟩, .sret], retLocs := [], stackNeed := 1696, flavor := .sysv }
  have hSig0 : callConvToCallSig? c25519X25519PkFromEph_cc 1920 .sysv = some (CallSig.sret 1 1920 .sysv) := rfl
  have hSig1 : callConvToCallSig? (aapcs64Sret 1) 1696 .sysv = some sig1 := rfl
  have hFnMb : ctx ⊢ FnSpecAt onExit (ext.symAddr 0) (toCallSpec sig1 mbV4Spec) :=
    fnSpecAt_of_forall_abiCallOk hSig1 rfl fun rb =>
      ⟨edwardsMulBaseClampedSpec rb.x8 rb.x0 sk, Nat.le_refl 1696,
        by dsimp only [mbV4Spec, mkV4SretSpec, edwardsMulBaseClampedSpec, readCallConvArgs,
             aapcs64Sret, aapcs64CallConv, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs]
           refine pure_sepConj_elim_left fun ⟨hsk, ho, hsc⟩ => ?_
           exact pure_sepConj_intro_left ⟨rfl, rfl, hsk, ho, hsc⟩ (Entails.refl _),
        fun _ => AtomSep.bupd_intro _,
        by dsimp only [ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr]
           rw [hsym_mul_base]; exact hmul_base rb.x8 rb.x0 sk⟩
  have hFnTm : ctx ⊢ FnSpecAt onExit (ext.symAddr 1) (toCallSpec sig1 tmV4Spec) := by
    rw [fnSpecAt_iff_abiCallOk, toCallSpec_toAbiSpec_eq hSig1]
    change AbiCallOk onExit (ext.symAddr 1) ctx (toAbiSpec _ 1696 tmV4Spec) .sysv
    rw [AbiCallOk.def_iff]; intro rb cap hsp hcap
    change Reaches onExit (ext.symAddr 1)
      (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
        (⌜rb.x8.toNat + 32 ≤ 2 ^ 64 ∧ rb.x0.toNat + 160 ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x8 32 ∗
          ∃ₛ pt : Ed51Point, ⌜Ed51Valid pt P_ed⌝ ∗ ptsTo rb.x0 .full (ed51Bytes pt)))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜AtomSep.CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
        AtomSep.regsOwn rb' ∗ AtomSep.StackBelow rb.sp cap ∗
        (ptsTo rb.x8 .full (natToLeBytes 32 (edToMontU P_ed)) ∗ ptsToUninit rb.x0 160))
    conv => arg 3; simp only [AtomSep.sepExists_sepConj_right]
    refine Reaches.exists_left fun pt => ?_
    dsimp only [ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr]
    rw [hsym_to_mont]
    exact reaches_post_bupd_frame
      (fun _ => Entails.trans (sepConj_mono_right _ (by simpa [length_ed51Bytes pt] using ptsTo_uninit_of_full rb.x0 (ed51Bytes pt))) (bupd_frame_l _ _))
      (Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_elim_left fun ⟨ho, hs⟩ =>
          Entails.trans (sepConj_mono_right _ (pure_sepConj_elim_left fun hv => pure_sepConj_intro_left hv (Entails.refl _)))
          (by rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (ptsToUninit rb.x8 32), AtomSep.sepConj_assoc]
              exact pure_sepConj_elim_left fun hv => pure_sepConj_intro_left ⟨rfl, rfl, hv, ho, hs⟩ (Entails.refl _))))))
        (hto_mont rb.x8 rb.x0 .full pt P_ed rb cap hsp (Nat.le_trans (show 1392 ≤ 1696 by decide) hcap)))
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall
      (arm64ExtSound_withCall (arm64ExtSound_empty symAddr c25519X25519PkFromEph_ccTable stackOf) rfl hSig1 hFnMb)
      rfl hSig1 hFnTm
  have hVenPkf : ctx ⊢ AtomVeneersLoaded pkfAtom pl := ctx_atomVeneersLoaded fun r hr hk =>
    hven r.offset ((by decide : ∀ r ∈ pkfAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ publicKeyFromSecretCallOffsets) r hr hk)
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) (mf := mfPkf) rfl
      fun envCtx _ _ _ hEnvCalls =>
        c25519X25519PkFromEph_lowerSoundWith onExit pl ctx envCtx 1696 (fun _ => 1696) hcode hVenPkf
          (fun _ _ => Nat.le_refl _) fun desc calleeCc sig spec hMem hLook hSig hCall => by
            simp only [c25519X25519PkFromEph_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl
            · refine ⟨rfl, ?_⟩; dsimp only; rw [resolveTarget_sym0]
              exact hEnvCalls 0 1 calleeCc sig spec hLook hSig hCall
            · refine ⟨rfl, ?_⟩; dsimp only; rw [resolveTarget_sym0]
              exact hEnvCalls 1 1 calleeCc sig spec hLook hSig hCall
  refine abiCallOk_of_wpProgCall_exact [.int .w64 sretPtr, .int .w64 skPtr]
    (⌜sk.length = 32 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ skPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
     ptsToUninit sretPtr 32 ∗ ptsTo skPtr dqSk sk)
    (fun _ => ptsTo sretPtr .full (natToLeBytes 32 (edToMontU P_ed)) ∗ ptsTo skPtr dqSk sk)
    hLinked (sym := 2) (ccId := 0) rfl hSig0
    (fun rb => by
      dsimp only [x25519PublicKeyFromSecretSpec, readCallConvArgs, c25519X25519PkFromEph_cc]
      refine pure_sepConj_elim_left fun ⟨hx8, hx0, hsk, hb8, hb0⟩ => ?_
      exact pure_sepConj_intro_left (by rw [← hx8, ← hx0]; rfl)
        (pure_sepConj_intro_left ⟨hsk, hb8, hb0⟩ (Entails.refl _)))
    (fun _ _ => Entails.refl _)
    (by
      refine pure_sepConj_elim_left fun ⟨hsk_len, hsret_bnd, _⟩ => ?_
      refine wpProgCall_enter_slot0 (mf := mfPkf) (sz := 192) (al := 16)
        (MidProg.lookup_add_eq MidProg.empty 2 mfPkf) rfl rfl fun ab _ hab0 => ?_
      prog_alloca_split (ab 0) into [160, 16, 16]
      prog_enter; prog_steps
      have hbnd0 : (ab 0).toNat + 160 ≤ 2 ^ 64 := by omega
      have hbnd160 : (ab 0 + 160#64).toNat + 32 ≤ 2 ^ 64 := ab_slot_bnd hab0 (by decide)
      refine Entails.trans (show _ ⊢
          (ptsToUninit (ab 0) 160 ∗ ptsTo (ab 0 + 160#64) .full sk) ∗
          (ptsToUninit sretPtr 32 ∗ ptsTo skPtr dqSk sk ∗
            ⌜(ab 0).toNat + ({ size := 192, align := 16 } : ProofLib.V4.AllocaSlot).size ≤ 2 ^ 64⌝) by
        rw [← ptsTo_32_of_w128_copy hsk_len]; sep_perm) ?_
      prog_ext_call! => _
      prog_steps
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret (xs := [ab 0]) (sretPtr := sretPtr)
        rfl (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl
        (F := ptsTo (ab 0 + 160#64) .full (clampScalarBytes sk) ∗ ptsTo skPtr dqSk sk ∗
          ⌜(ab 0).toNat + ({ size := 192, align := 16 } : ProofLib.V4.AllocaSlot).size ≤ 2 ^ 64⌝)
        (by
          refine Entails.trans (show _ ⊢
              (ptsToUninit sretPtr 32 ∗
                (∃ₛ pt : Ed51Point, ⌜Ed51Valid pt P_ed⌝ ∗ ptsTo (ab 0) .full (ed51Bytes pt))) ∗
              (ptsTo (ab 0 + 160#64) .full (clampScalarBytes sk) ∗ ptsTo skPtr dqSk sk ∗
                ⌜(ab 0).toNat + ({ size := 192, align := 16 } : ProofLib.V4.AllocaSlot).size ≤ 2 ^ 64⌝) by
            sep_perm) ?_
          exact AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hsret_bnd, hbnd0⟩ (Entails.refl _)) (Entails.refl _)) ?_
      dsimp only; prog_steps
      have hcl : (clampScalarBytes sk).length = 32 := clampScalarBytes_len32 hsk_len
      prog_reclaim)

/-! ## 4. Assembled `MontgomeryContracts` Bundle (`montgomery_contracts_holds`) -/

/-- Complete `AbiCallOk` contract bundle covering all 10 `curve25519_dalek::montgomery` and
    `x25519_dalek` `CodeAtom`s in `GeneratedLean.CryptoAtoms`, plus exported-symbol entrypoints
    (`pl.symAddr`) for `Curve25519/Top.lean` and `ProtocolExtCrypto`. -/
structure MontgomeryContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) : Prop where
  montgomery_zeroize_ok : ∀ ptr bs,
    AbiCallOk onExit
      (pl.atomAddr rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom.id)
      ctx (zeroize32Spec ptr bs)
  x25519_public_key_zeroize_ok : ∀ ptr bs,
    AbiCallOk onExit
      (pl.atomAddr rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom.id)
      ctx (zeroize32Spec ptr bs)
  x25519_ephemeral_secret_drop_ok : ∀ ptr bs,
    AbiCallOk onExit
      (pl.atomAddr rNvXs4_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_15EphemeralSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4dropAtom.id)
      ctx (zeroize32Spec ptr bs)
  mont_projective_as_affine_ok : ∀ outPtr selfPtr dqSelf pt,
    AbiCallOk onExit
      (pl.atomAddr rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom.id)
      ctx (montProjectiveAsAffineSpec outPtr selfPtr dqSelf pt)
  mont_diff_add_and_double_ok : ∀ pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1,
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom.id)
      ctx (montDiffAddAndDoubleSpec pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1)
  montgomery_mul_ok : ∀ outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes,
    AbiCallOk onExit
      (pl.atomAddr rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id)
      ctx (montgomeryMulSpec outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes)
  montgomery_mul_clamped_ok : ∀ outPtr uPtr scalarPtr dqU uBytes scalarBytes,
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id)
      ctx (montgomeryMulClampedSpec outPtr uPtr scalarPtr dqU uBytes scalarBytes)
  montgomery_to_edwards_ok : ∀ outPtr uPtr dqU uBytes sign,
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id)
      ctx (montgomeryToEdwardsSpec outPtr uPtr dqU uBytes sign)
  x25519_diffie_hellman_ok : ∀ skPtr pkPtr sretPtr dqSk dqPk sk pk,
    AbiCallOk onExit
      (pl.atomAddr rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom.id)
      ctx (x25519DhCallSpec 1808 skPtr pkPtr sretPtr dqSk dqPk sk pk)
  x25519_public_key_from_secret_ok : ∀ sretPtr skPtr dqSk sk,
    AbiCallOk onExit
      (pl.atomAddr rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom.id)
      ctx (x25519PublicKeyFromSecretSpec sretPtr skPtr dqSk sk)
  sym_montgomery_mul_ok : ∀ outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes,
    AbiCallOk onExit (pl.symAddr montgomeryMulSym) ctx
      (montgomeryMulSpec outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes)
  sym_montgomery_mul_clamped_ok : ∀ outPtr uPtr scalarPtr dqU uBytes scalarBytes,
    AbiCallOk onExit (pl.symAddr montgomeryMulClampedSym) ctx
      (montgomeryMulClampedSpec outPtr uPtr scalarPtr dqU uBytes scalarBytes)
  sym_montgomery_to_edwards_ok : ∀ outPtr uPtr dqU uBytes sign,
    AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
      (montgomeryToEdwardsSpec outPtr uPtr dqU uBytes sign)
  sym_x25519_dh_ok : ∀ skPtr pkPtr sretPtr dqSk dqPk sk pk,
    AbiCallOk onExit (pl.symAddr x25519DiffieHellmanSym) ctx
      (x25519DhCallSpec 4096 skPtr pkPtr sretPtr dqSk dqPk sk pk)
  sym_x25519_shared_drop_ok : ∀ ptr bs,
    AbiCallOk onExit (pl.symAddr x25519SharedSecretDropSym) ctx
      (x25519Drop32CallSpec 512 ptr bs)
  sym_x25519_static_drop_ok : ∀ ptr bs,
    AbiCallOk onExit (pl.symAddr x25519StaticSecretDropSym) ctx
      (x25519Drop32CallSpec 512 ptr bs)
  sym_x25519_pk_from_static_ok : ∀ sretPtr skPtr dqSk sk,
    AbiCallOk onExit (pl.symAddr x25519PublicKeyFromStaticSym) ctx
      (x25519PublicKeyFromSecretSpec sretPtr skPtr dqSk sk)

/-- Discharges `MontgomeryContracts onExit pl ctx` (`0-sorry`) from `MontgomeryPlacement`,
    `Field51Placement`, loaded persistent contexts, and upstream `FieldElement51` / `EdwardsPoint`
    `AbiCallOk` contracts ([LibsignalBinary](../../../../README.md)). -/
theorem montgomery_contracts_holds
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : MontgomeryPlacement pl)
    (hpl_f51 : Field51Placement pl)
    (hctx_mont : ctx ⊢ MontgomeryLoadedCtx pl)
    (hctx_f51 : ctx ⊢ Field51LoadedCtx pl)
    (hctx_nth :
      ctx ⊢ CodeAtomLoaded
        rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom pl)
    (hmul_f51 : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.atomAddr rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom.id)
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_f51 : ∀ dst src dIn fe k,
      AbiCallOk onExit
        (pl.atomAddr rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom.id)
        ctx (fe51Pow2kSpec dst src dIn fe k))
    (hpow22501_f51 : ∀ dst src dIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dIn fe))
    (hdecomp_ed : ∀ dst src dIn yBs,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom.id)
        ctx (decompressSpec dst src dIn yBs))
    (hmul_base_ed : ∀ outPtr scPtr bs,
      AbiCallOk onExit
        (pl.atomAddr rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id)
        ctx (edwardsMulBaseClampedSpec outPtr scPtr bs))
    (hto_mont_ed : ∀ outPtr selfPtr dqSelf pt P,
      AbiCallOk onExit
        (pl.atomAddr rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id)
        ctx (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P)) :
    MontgomeryContracts onExit pl ctx := by
  have fromM {P : SepProp} (h : MontgomeryLoadedCtx pl ⊢ P := by unfold MontgomeryLoadedCtx; sep_cancel) : ctx ⊢ P :=
    Entails.trans hctx_mont h
  have fromF {P : SepProp} (h : Field51LoadedCtx pl ⊢ P := by unfold Field51LoadedCtx; sep_cancel) : ctx ⊢ P :=
    Entails.trans hctx_f51 h
  let hmul_sym dst pA pB dA dB a b := hpl_f51.sym_mul.symm ▸ hmul_f51 dst pA pB dA dB a b
  let hpow2k_sym dst src dIn fe k := hpl_f51.sym_pow2k.symm ▸ hpow2k_f51 dst src dIn fe k
  let htb_sym dst src dIn fe :=
    hpl_f51.sym_to_bytes.symm ▸ AbiCallOk.mono_ctx (fromF (P := CodeAtomLoaded tbAtom pl)) (fe51_to_bytes_atom_ok onExit pl dst src dIn fe)
  let hct_ok pA pB dA dB bsA bsB :=
    AbiCallOk.mono_ctx (fromF (P := CodeAtomLoaded ctAtom pl ∗ CodeAtomLoaded bbAtom pl))
      (subtle_ct_eq_32_atom_ok onExit pl pA pB dA dB bsA bsB hpl_f51.ven_ct_eq hpl_f51.sym_black_box)
  let haff_ok outPtr selfPtr dqSelf pt :=
    mont_projective_as_affine_atom_ok outPtr selfPtr dqSelf pt (fromM (P := CodeAtomLoaded affAtom pl))
      hpl.ven_as_affine hmul_sym hpow2k_sym hpow22501_f51
  let hdad_ok pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1 :=
    mont_diff_add_and_double_atom_ok pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1
      (fromM (P := CodeAtomLoaded dadAtom pl)) (fromM (P := RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom pl))
      hpl.ven_diff_add_double hmul_sym hpow2k_sym
  let hmmul_ok outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes :=
    montgomery_mul_atom_ok outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes
      (fromM (P := CodeAtomLoaded mulAtom pl)) (fromF (P := CodeAtomLoaded bbAtom pl)) hctx_nth
      (fromM (P := RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl))
      (fromM (P := RODataAtomLoaded cst16_off880Atom pl)) hpl.ven_mont_mul hpl_f51.sym_black_box
      (fun pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1 => hpl.sym_diff_add_double.symm ▸ hdad_ok pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1)
      (fun dst self dSelf pt => hpl.sym_as_affine.symm ▸ haff_ok dst self dSelf pt)
  let hmmul_sym dst uP scP dU dSc uBs scBs := hpl.sym_mont_mul.symm ▸ hmmul_ok dst uP scP dU dSc uBs scBs
  let hmc_ok outPtr uPtr scalarPtr dqU uBytes scalarBytes :=
    montgomery_mul_clamped_atom_ok outPtr uPtr scalarPtr dqU uBytes scalarBytes
      (fromM (P := CodeAtomLoaded mcAtom pl)) hpl.ven_mont_mul_clamped hmmul_sym
  let hmte_ok outPtr uPtr dqU uBytes sign :=
    montgomery_to_edwards_atom_ok outPtr uPtr dqU uBytes sign
      (fromM (P := CodeAtomLoaded teAtom pl)) (fromM (P := RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom pl))
      hpl.ven_mont_to_edwards htb_sym hct_ok hpow22501_f51 hpow2k_sym hmul_sym
      (fun dst src dIn yBs => hpl.sym_ed_decompress.symm ▸ hdecomp_ed dst src dIn yBs)
  let hpkz_ok ptr bs :=
    x25519_public_key_zeroize_atom_ok onExit pl ctx (fromM (P := CodeAtomLoaded pkzAtom pl))
      (fromM (P := CodeAtomLoaded mzAtom pl)) hpl.ven_x25519_pk_zeroize hpl.sym_mont_zeroize ptr bs
  let hepd_ok ptr bs := AbiCallOk.mono_ctx (fromM (P := CodeAtomLoaded epdAtom pl)) (x25519_ephemeral_secret_drop_atom_ok onExit pl ptr bs)
  let hdh_ok skPtr pkPtr sretPtr dqSk dqPk sk pk :=
    x25519_diffie_hellman_atom_ok onExit pl ctx (fromM (P := CodeAtomLoaded dhAtom pl)) hpl.ven_x25519_dh
      hpl.sym_mont_mul_clamped hmc_ok skPtr pkPtr sretPtr dqSk dqPk sk pk
  let hpkf_ok sretPtr skPtr dqSk sk :=
    x25519_public_key_from_secret_atom_ok onExit pl ctx (fromM (P := CodeAtomLoaded pkfAtom pl)) hpl.ven_x25519_pk_from_secret
      hpl.sym_ed_mul_base_clamped hpl.sym_ed_to_montgomery hmul_base_ed hto_mont_ed sretPtr skPtr dqSk sk
  exact {
    montgomery_zeroize_ok := fun ptr bs =>
      AbiCallOk.mono_ctx (fromM (P := CodeAtomLoaded mzAtom pl)) (montgomery_zeroize_atom_ok onExit pl ptr bs)
    x25519_public_key_zeroize_ok := hpkz_ok
    x25519_ephemeral_secret_drop_ok := hepd_ok
    mont_projective_as_affine_ok := haff_ok
    mont_diff_add_and_double_ok := hdad_ok
    montgomery_mul_ok := hmmul_ok
    montgomery_mul_clamped_ok := hmc_ok
    montgomery_to_edwards_ok := hmte_ok
    x25519_diffie_hellman_ok := hdh_ok
    x25519_public_key_from_secret_ok := hpkf_ok
    sym_montgomery_mul_ok := hmmul_sym
    sym_montgomery_mul_clamped_ok := fun dst uP scP dU uBs scBs =>
      hpl.sym_mont_mul_clamped.symm ▸ hmc_ok dst uP scP dU uBs scBs
    sym_montgomery_to_edwards_ok := fun dst uP dU uBs sign =>
      hpl.sym_mont_to_edwards.symm ▸ hmte_ok dst uP dU uBs sign
    sym_x25519_dh_ok := fun skPtr pkPtr sretPtr dqSk dqPk sk pk =>
      hpl.sym_x25519_dh.symm ▸ fun rb cap hsp hle =>
        hdh_ok skPtr pkPtr sretPtr dqSk dqPk sk pk rb cap hsp (Nat.le_trans (by decide : 1808 ≤ 4096) hle)
    sym_x25519_shared_drop_ok := fun ptr bs =>
      hpl.sym_x25519_shared_drop.symm ▸ drop32_of_zeroize32 512 ptr bs (hpkz_ok ptr bs)
    sym_x25519_static_drop_ok := fun ptr bs =>
      hpl.sym_x25519_static_drop.symm ▸ drop32_of_zeroize32 512 ptr bs (hepd_ok ptr bs)
    sym_x25519_pk_from_static_ok := fun sretPtr skPtr dqSk sk =>
      hpl.sym_x25519_pk_from_static.symm ▸ hpkf_ok sretPtr skPtr dqSk sk
  }

end LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryX25519
