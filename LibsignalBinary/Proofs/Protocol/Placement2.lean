/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import GeneratedLean.RuntimeAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PlacementExtra -- proof-setup: allow-public-import

/-!
# Supplemental Primary-Carved `Protocol` Placement & Context (`Protocol.Placement2`)

Completes the static symbol bindings, primary-carved `.rodata` / `Display::fmt` / hardware-AES
contexts, cross-unit `SHF_MERGE` `.rodata.cst*` projection lemmas, and `SampleNttExcuseCtx`
helpers for [LibsignalBinary](../../../README.md)
while keeping
`Protocol.Placement` byte-identical for downstream `.olean` reuse.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Placement2

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs Entails ExecAt Reaches
  CodeAtomLoaded RODataAtomLoaded emp regsOwn ptsTo
  sepConj_emp sepConj_mono sepConj_mono_right sepExists_intro sepExists_elim
  pure_sepConj_intro_left pure_sepConj_elim_left pers_dup
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom dataAtomRealizesSlice dataAtomRealizesBytes)
open CryptoGames.MLKEM (
  Kyber1024EncapsTerminates Kyber1024DecapsTerminates
  Mlkem768FromSeedTerminates Mlkem768Encaps1Terminates Mlkem768DecapsTerminates
)
open LibsignalBinary.Proofs.Crypto.Spec (
  kyberEncapsSym kyberDecapsSym mlkemFromSeedSym mlkemEncaps1Sym mlkemDecapsSym
  CryptoSampleNttPlacement
)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (AesCbcPlacement AesCbcHwCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolMergedRoCtx roDataAtomLoaded_of_eq_addr
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (
  ProtocolPlacementExtra ProtocolExtraCtx
)
open LibsignalBinary.Generated.Protocol (
  cst32Atom cst16_off0Atom cst16_off120Atom cst16_off150Atom cst16_off180Atom cst8_off0Atom
  rNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom
  rNvXsj_NtCsam87zzszM7h_14libsignal_core7addressNtB5_8DeviceIdNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom
  rNvXst_NtNtCs2kXltWtc1W_4core3num7nonzeroINtB5_7NonZerohENtNtB9_3fmt7Display3fmtCsam87zzszM7h_14libsignal_coreAtom
  libsignal_core_rNvXsq_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom
  rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_273Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom
  str1_1_off10eAtom
  str1_1_off62Atom
)

/-! ## 1. `Display::fmt` & Formatting Callee Symbols -/

/-- Mangled symbol of `<libsignal_core::address::ProtocolAddress as Display>::fmt` (`P018`). -/
@[expose] def protocolAddressFmtSym : String :=
  "_RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt"

/-- Mangled symbol of `<libsignal_core::address::DeviceId as Display>::fmt` (`P019`). -/
@[expose] def deviceIdFmtSym : String :=
  "_RNvXsj_NtCsam87zzszM7h_14libsignal_core7addressNtB5_8DeviceIdNtNtCs2kXltWtc1W_4core3fmt7Display3fmt"

/-- Mangled symbol of `<state::session::InvalidSessionError as Display>::fmt` (ICF-folded onto `P098`). -/
@[expose] def sessionInvalidSessionErrorFmtSym : String :=
  "_RNvXNtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt"

/-- Mangled symbol of `<sender_keys::InvalidSessionError as Display>::fmt` (`P098`). -/
@[expose] def senderKeysInvalidSessionErrorFmtSym : String :=
  "_RNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt"

/-- Mangled symbol of `core::fmt::write`. -/
@[expose] def coreFmtWriteSym : String :=
  "_RNvNtCs2kXltWtc1W_4core3fmt5write"

/-- Mangled symbol of `<str as core::fmt::Display>::fmt`. -/
@[expose] def displayStrSym : String :=
  "_RNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmt"

/-- Mangled symbol of `<u8 as core::fmt::Display>::fmt`. -/
@[expose] def displayU8Sym : String :=
  "_RNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmt"

abbrev protocolAddressFmtAtom :=
  rNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom

abbrev deviceIdFmtAtom :=
  rNvXsj_NtCsam87zzszM7h_14libsignal_core7addressNtB5_8DeviceIdNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom

abbrev nonZeroU8FmtAtom :=
  rNvXst_NtNtCs2kXltWtc1W_4core3num7nonzeroINtB5_7NonZerohENtNtB9_3fmt7Display3fmtCsam87zzszM7h_14libsignal_coreAtom

abbrev coreStringFmtAtom :=
  libsignal_core_rNvXsq_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom

abbrev invalidSessionErrorFmtAtom :=
  rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom

/-! ## 2. Supplemental Placement & Primary-Carved Context -/

/-- Supplemental symbol-to-atom and cross-unit `SHF_MERGE` placement equalities (all fields
default to `:= by exact {}` or `:= by decide`). -/
structure ProtocolPlacement2 (pl : LinkPlacement) : Prop where
  extra : ProtocolPlacementExtra pl := by exact {}
  aes : AesCbcPlacement pl := by exact {}
  sampleNtt : CryptoSampleNttPlacement pl := by exact {}
  sym_proto_addr_fmt :
    pl.symAddr protocolAddressFmtSym = pl.atomAddr protocolAddressFmtAtom.id := by decide
  sym_device_id_fmt :
    pl.symAddr deviceIdFmtSym = pl.atomAddr deviceIdFmtAtom.id := by decide
  sym_sess_invalid_session_err_fmt :
    pl.symAddr sessionInvalidSessionErrorFmtSym =
      pl.atomAddr invalidSessionErrorFmtAtom.id := by decide
  sym_sender_invalid_session_err_fmt :
    pl.symAddr senderKeysInvalidSessionErrorFmtSym =
      pl.atomAddr invalidSessionErrorFmtAtom.id := by decide
  ro_cst32 :
    pl.atomAddr cst32Atom.id =
      pl.atomAddr LibsignalBinary.Generated.Cli.cst32_off0Atom.id := by decide
  ro_cst16_off0 :
    pl.atomAddr cst16_off0Atom.id =
      pl.atomAddr LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom.id := by
    decide
  ro_cst16_off120 :
    pl.atomAddr cst16_off120Atom.id =
      pl.atomAddr LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off60Atom.id := by
    decide
  ro_cst16_off150 :
    pl.atomAddr cst16_off150Atom.id =
      pl.atomAddr LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off40Atom.id := by
    decide
  ro_cst16_off180 :
    pl.atomAddr cst16_off180Atom.id =
      pl.atomAddr LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off50Atom.id := by
    decide
  ro_cst8_off0 :
    pl.atomAddr cst8_off0Atom.id =
      pl.atomAddr LibsignalBinary.Generated.Cli.cst8_off10Atom.id := by decide
  ro_str_off62 :
    pl.atomAddr str1_1_off62Atom.id =
      pl.atomAddr LibsignalBinary.Generated.Runtime.str1_1_off271Atom.id := by decide
  ven_system_time_add_expect :
    pl.veneerAt LibsignalBinary.Generated.Runtime.rNvXs6_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTimeINtNtNtCs2kXltWtc1W_4core3ops5arith3AddNtNtBS_4time8DurationE3addAtom.id 0x5c = none := by decide

/-- Duplicate-free 10-atom primary `GeneratedLean.ProtocolAtoms` context for `Display::fmt` and
`InvalidSessionError` strings (omitting `Runtime.str1_1_off271Atom`, which belongs to `Runtime`). -/
@[expose] def ProtocolFmtPrimaryRoCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded protocolAddressFmtAtom pl ∗
  CodeAtomLoaded deviceIdFmtAtom pl ∗
  CodeAtomLoaded nonZeroU8FmtAtom pl ∗
  CodeAtomLoaded coreStringFmtAtom pl ∗
  CodeAtomLoaded invalidSessionErrorFmtAtom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_273Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom pl ∗
  RODataAtomLoaded str1_1_off10eAtom pl

instance instSepPersistentProtocolFmtPrimaryRoCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolFmtPrimaryRoCtx pl) := by
  unfold ProtocolFmtPrimaryRoCtx; infer_instance

/-- Persistent `Display::fmt` + `InvalidSessionError` string context (`ProtocolFmtPrimaryRoCtx` +
secondary `str1_1_off62Atom`). -/
@[expose] def ProtocolFmtAndErrRoCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded protocolAddressFmtAtom pl ∗
  CodeAtomLoaded deviceIdFmtAtom pl ∗
  CodeAtomLoaded nonZeroU8FmtAtom pl ∗
  CodeAtomLoaded coreStringFmtAtom pl ∗
  CodeAtomLoaded invalidSessionErrorFmtAtom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_273Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom pl ∗
  RODataAtomLoaded str1_1_off10eAtom pl ∗
  RODataAtomLoaded str1_1_off62Atom pl

instance instSepPersistentProtocolFmtAndErrRoCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolFmtAndErrRoCtx pl) := by
  unfold ProtocolFmtAndErrRoCtx; infer_instance

/-- Merged `SHF_MERGE` `.rodata` slices (`str1_1_off62Atom` + `ProtocolMergedRoCtx`) realized by
`Runtime` and `Cli` primary atoms at link time. -/
@[expose] def ProtocolExtRoCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded str1_1_off62Atom pl ∗
  ProtocolMergedRoCtx pl

instance instSepPersistentProtocolExtRoCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolExtRoCtx pl) := by
  unfold ProtocolExtRoCtx; infer_instance

/-- Primary-carved `.rodata.cst*` entries in `libsignalCliBinStaticConfig` backing
`ProtocolMergedRoCtx` so `extract_loaded_ctx` discharges `ProtocolLoadedCtx` automatically. -/
@[expose] def ProtocolPrimaryMergedRoCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst32_off0Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off60Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off40Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_off50Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off10Atom pl

instance instSepPersistentProtocolPrimaryMergedRoCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolPrimaryMergedRoCtx pl) := by
  unfold ProtocolPrimaryMergedRoCtx; infer_instance

/-- Combined supplemental primary-carved context (`derive_public_key_bytes`, hardware AES-256-CBC,
`Display::fmt` atoms, `InvalidSessionError` strings, and primary `SHF_MERGE` `.rodata` slices). -/
@[expose] def ProtocolExtraLoadedCtx (pl : LinkPlacement) : SepProp :=
  ProtocolExtraCtx pl ∗
  AesCbcHwCtx pl ∗
  ProtocolFmtAndErrRoCtx pl ∗
  ProtocolPrimaryMergedRoCtx pl

instance instSepPersistentProtocolExtraLoadedCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolExtraLoadedCtx pl) := by
  unfold ProtocolExtraLoadedCtx; infer_instance

private theorem dataAtomRealizesBytes_congr2 {a1 a2 : ObjDataAtom} (pl : LinkPlacement)
    (base : BitVec 64) (hsz : a2.size = a1.size) (hrel : a2.relocs = a1.relocs) :
    ∀ fuel off ar sr,
      dataAtomRealizesBytes a2 pl base fuel off ar sr =
        dataAtomRealizesBytes a1 pl base fuel off ar sr
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, off, ar, sr => by
    simp only [dataAtomRealizesBytes, hsz, hrel]
    split
    · rfl
    · split
      · split <;> simp [dataAtomRealizesBytes_congr2 pl base hsz hrel fuel]
      · simp [dataAtomRealizesBytes_congr2 pl base hsz hrel fuel]

private theorem roDataAtomLoaded_of_align1 {primary secondary : ObjDataAtom} {pl : LinkPlacement}
    (haddr : pl.atomAddr secondary.id = pl.atomAddr primary.id)
    (hal2 : secondary.align = 1 := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hr1 : primary.relocs = [] := by rfl)
    (hr2 : secondary.relocs = [] := by rfl) :
    RODataAtomLoaded primary pl ⊢ RODataAtomLoaded secondary pl := by
  unfold RODataAtomLoaded
  apply sepExists_elim
  intro slice
  apply pure_sepConj_elim_left
  intro hreal
  have hreal2 : dataAtomRealizesSlice secondary pl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    rw [haddr, hal2, hsz, hbs]
    dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_congr2 pl (pl.atomAddr primary.id) hsz (hr2.trans hr1.symm)]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
    exact ⟨⟨⟨hreal.1.1.1, Nat.mod_one _⟩, hreal.1.2⟩, hreal.2⟩
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice secondary pl s = true⌝ ∗
      ptsTo (pl.atomAddr secondary.id) .discarded s) slice)

/-- Derives `ProtocolMergedRoCtx pl` from primary-carved `ProtocolPrimaryMergedRoCtx pl`. -/
theorem protocolPrimaryMergedRo_to_mergedRo {pl : LinkPlacement}
    (hpl : ProtocolPlacement2 pl) :
    ProtocolPrimaryMergedRoCtx pl ⊢ ProtocolMergedRoCtx pl := by
  unfold ProtocolPrimaryMergedRoCtx ProtocolMergedRoCtx
  exact sepConj_mono (roDataAtomLoaded_of_align1 hpl.ro_cst32)
    (sepConj_mono (roDataAtomLoaded_of_eq_addr hpl.ro_cst16_off0)
      (sepConj_mono (roDataAtomLoaded_of_eq_addr hpl.ro_cst16_off120)
        (sepConj_mono (roDataAtomLoaded_of_eq_addr hpl.ro_cst16_off150)
          (sepConj_mono (roDataAtomLoaded_of_eq_addr hpl.ro_cst16_off180)
            (roDataAtomLoaded_of_eq_addr hpl.ro_cst8_off0)))))

/-- Derives `RODataAtomLoaded str1_1_off62Atom pl` from `ProtocolFmtAndErrRoCtx pl`. -/
theorem protocolFmtRo_to_str_off62 {pl : LinkPlacement} (_hpl : ProtocolPlacement2 pl) :
    ProtocolFmtAndErrRoCtx pl ⊢ RODataAtomLoaded str1_1_off62Atom pl := by
  unfold ProtocolFmtAndErrRoCtx; sep_cancel

/-- Derives `ProtocolExtRoCtx pl` from `Runtime.str1_1_off271Atom` and `ProtocolPrimaryMergedRoCtx pl`. -/
theorem protocolExtRoCtx_of_siblings {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : ProtocolPlacement2 pl)
    (hstr : ctx ⊢ RODataAtomLoaded LibsignalBinary.Generated.Runtime.str1_1_off271Atom pl)
    (hmerged : ctx ⊢ ProtocolPrimaryMergedRoCtx pl) :
    ctx ⊢ ProtocolExtRoCtx pl := by
  unfold ProtocolExtRoCtx
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono (Entails.trans hstr (roDataAtomLoaded_of_eq_addr hpl.ro_str_off62))
      (Entails.trans hmerged (protocolPrimaryMergedRo_to_mergedRo hpl)))

/-- Combines primary `ProtocolFmtPrimaryRoCtx pl` and external `ProtocolExtRoCtx pl` into
`ProtocolFmtAndErrRoCtx pl`. -/
theorem protocolFmtAndErrRoCtx_of_primary_ext {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (hfmt : ctx ⊢ ProtocolFmtPrimaryRoCtx pl)
    (hext : ctx ⊢ ProtocolExtRoCtx pl) :
    ctx ⊢ ProtocolFmtAndErrRoCtx pl := by
  have hstr : ctx ⊢ RODataAtomLoaded str1_1_off62Atom pl :=
    Entails.trans hext (by unfold ProtocolExtRoCtx; sep_cancel)
  have hboth : ctx ⊢ ProtocolFmtPrimaryRoCtx pl ∗ RODataAtomLoaded str1_1_off62Atom pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hfmt hstr)
  exact Entails.trans hboth (by unfold ProtocolFmtPrimaryRoCtx ProtocolFmtAndErrRoCtx; sep_perm)

/-! ## 3. `SampleNTT` Stuckness Excuse (`rfl`-identical to `Cli.ExtDepsPlacement`) -/

/-- Separation-logic witness at `pc'` that execution has arrived at one of the 5 `libcrux_ml_kem`
`SampleNTT` entry points on a non-terminating input (`rfl`-identical to `Cli.ExtDepsPlacement`). -/
@[expose] def SampleNttStuckPost (pl : LinkPlacement) (pc' : BitVec 64) : SepProp :=
  ∃ₛ (rb : MachineRegs) (dq : Dfrac) (bs : List (BitVec 8)) (R : SepProp),
    ⌜(pc' = pl.symAddr kyberEncapsSym ∧
        bs.length = 1568 ∧ ¬ Kyber1024EncapsTerminates bs) ∨
      (pc' = pl.symAddr kyberDecapsSym ∧
        bs.length = 3168 ∧ ¬ Kyber1024DecapsTerminates bs) ∨
      (pc' = pl.symAddr mlkemFromSeedSym ∧
        ∃ h : bs.length = 64, ¬ Mlkem768FromSeedTerminates ⟨bs, h⟩) ∨
      (pc' = pl.symAddr mlkemEncaps1Sym ∧
        bs.length = rb.x1.toNat ∧ ¬ Mlkem768Encaps1Terminates bs) ∨
      (pc' = pl.symAddr mlkemDecapsSym ∧
        ∃ h : bs.length = 2400, ¬ Mlkem768DecapsTerminates ⟨bs, h⟩)⌝ ∗
    regsOwn rb ∗
    ptsTo rb.x0 dq bs ∗
    R

/-- Persistent continuation token discharging any `¬ *Terminates` branch at a `SampleNTT` entry. -/
@[expose] def SampleNttExcuseCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) : SepProp :=
  AtomSep.pers (∀ₛ pc', SampleNttStuckPost pl pc' -∗ ExecAt onExit pc')

instance instSepPersistentSampleNttExcuseCtx (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) : SepPersistent (SampleNttExcuseCtx onExit pl) := by
  unfold SampleNttExcuseCtx; infer_instance

/-- Discharges `Reaches onExit pc P post` when `P` splits into `SampleNttExcuseCtx ∗ SampleNttStuckPost ∗ R`. -/
theorem reaches_of_sampleNttStuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hsplit : P ⊢ (SampleNttExcuseCtx onExit pl ∗ SampleNttStuckPost pl pc) ∗ R) :
    Reaches onExit pc P post := by
  refine Reaches.of_execAt post (Entails.trans hsplit (ExecAt.frame_drop R ?_))
  unfold SampleNttExcuseCtx
  exact AtomSep.sepImp_elim
    (Entails.trans (AtomSep.pers_elim _)
      (AtomSep.sepForall_elim (fun pc' => SampleNttStuckPost pl pc' -∗ ExecAt onExit pc') pc))

/-- Direct `SampleNttStuckPost` divergence proof at `kyberDecapsSym` when
`¬ Kyber1024DecapsTerminates dkBs`. -/
theorem kyber1024_decapsulate_reaches_stuck
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {dqDk : Dfrac} {dkBs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hlen : dkBs.length = 3168)
    (hdiv : ¬ Kyber1024DecapsTerminates dkBs) :
    Reaches onExit (pl.symAddr kyberDecapsSym)
      (SampleNttExcuseCtx onExit pl ∗ regsOwn rb ∗ ptsTo rb.x0 dqDk dkBs ∗ R) post := by
  refine reaches_of_sampleNttStuck (pl := pl) (R := emp) ?_
  rw [sepConj_emp]
  refine sepConj_mono_right _ ?_
  unfold SampleNttStuckPost
  refine Entails.trans ?_ (sepExists_intro _ rb)
  refine Entails.trans ?_ (sepExists_intro _ dqDk)
  refine Entails.trans ?_ (sepExists_intro _ dkBs)
  refine Entails.trans ?_ (sepExists_intro _ R)
  exact pure_sepConj_intro_left (Or.inr (Or.inl ⟨rfl, hlen, hdiv⟩)) Entails.rfl

end LibsignalBinary.Proofs.Protocol.Placement2
