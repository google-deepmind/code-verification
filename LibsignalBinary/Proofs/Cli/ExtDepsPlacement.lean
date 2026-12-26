/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoBase -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import

/-!
# CLI `Handshake` + `Ratchet` + `Main` Placement, Loaded Context, & `SampleNTT` Excuse (`Cli.ExtDepsPlacement`)

Static symbol/SHF_MERGE placement (`CliHrmPlacement`), persistent carved code/`.rodata` bundles
(`CliHrmLoadedCtx`), and persistent `SampleNTT` stuckness excuse (`SampleNttStuckPost`,
`SampleNttExcuseCtx`, `SampleNttStuckAdequacy`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ExtDepsPlacement

open Arm64
open Arm64.Process (ElfImage ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs ExecAt Reaches
  CodeAtomLoaded RODataAtomLoaded
  fullStateWorldAt regsOwn ptsTo roDataAtomLoaded_noRelocs pers_dup sepConj_mono
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom)
open VerifiedLibraries.MuslRust (memcpyAtom memmoveAtom)
open CryptoGames.MLKEM (
  Kyber1024EncapsTerminates Kyber1024DecapsTerminates
  Mlkem768FromSeedTerminates Mlkem768Encaps1Terminates Mlkem768DecapsTerminates
)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess OutcomeOrExcusedAbort CliReachesSampleNttStuck
  cliProcessInputs cliRun
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement)
open LibsignalBinary.Proofs.Crypto.Spec (
  CryptoSampleNttPlacement CryptoSampleNttSymtab
)
open LibsignalBinary.Proofs.Cli.Base (CliPlacement CliIoCodeCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsPlacement CoinsCodeCtx)
open LibsignalBinary.Proofs.Cli.IoBase (IoPlacement IoLoadedCtx)
open LibsignalBinary.Generated.Cli (
  cst16_off100Atom cst16_off110Atom cst16_off120Atom cst16_off140Atom cst16_off150Atom
  cst16_off160Atom cst16_off40Atom cst16_off50Atom cst16_off60Atom cst16_off70Atom
  cst16_off80Atom cst16_off90Atom cst16_offa0Atom cst16_offc0Atom cst16_offd0Atom
  cst16_offe0Atom cst16_offf0Atom cst4Atom cst4_offcAtom cst8Atom cst8_off0Atom cst8_off10Atom
  cst8_off18Atom cst8_off20Atom cst8_off28Atom cst8_off30Atom cst8_off38Atom cst8_off40Atom
  cst8_off48Atom cst8_off50Atom cst8_off58Atom cst8_off60Atom cst8_off68Atom cst8_off70Atom
  cst8_off78Atom cst8_off80Atom cst8_off8Atom lanon_003f00a79e91920624d59726495b7b90_13Atom
  lanon_003f00a79e91920624d59726495b7b90_17Atom lanon_003f00a79e91920624d59726495b7b90_34Atom
  lanon_003f00a79e91920624d59726495b7b90_35Atom lanon_003f00a79e91920624d59726495b7b90_36Atom
  lanon_003f00a79e91920624d59726495b7b90_37Atom lanon_003f00a79e91920624d59726495b7b90_38Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_50Atom lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom lanon_003f00a79e91920624d59726495b7b90_54Atom
  lanon_003f00a79e91920624d59726495b7b90_61Atom lanon_003f00a79e91920624d59726495b7b90_62Atom
  lanon_003f00a79e91920624d59726495b7b90_65Atom lanon_003f00a79e91920624d59726495b7b90_67Atom
  lanon_003f00a79e91920624d59726495b7b90_97Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_107Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_108Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_111Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_112Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_113Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_114Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_115Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_116Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_117Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_118Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_122Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_126Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_26Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_39Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_58Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_59Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_60Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_61Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_62Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_66Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_67Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_68Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_69Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_71Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_72Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_73Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_74Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_75Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_76Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_78Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_79Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_86Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_87Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_88Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_90Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_92Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_94Atom lanon_f338034f43cf1bed19add95adef97012_100Atom
  lanon_f338034f43cf1bed19add95adef97012_10Atom lanon_f338034f43cf1bed19add95adef97012_115Atom
  lanon_f338034f43cf1bed19add95adef97012_16Atom lanon_f338034f43cf1bed19add95adef97012_17Atom
  lanon_f338034f43cf1bed19add95adef97012_19Atom lanon_f338034f43cf1bed19add95adef97012_1Atom
  lanon_f338034f43cf1bed19add95adef97012_20Atom lanon_f338034f43cf1bed19add95adef97012_2Atom
  lanon_f338034f43cf1bed19add95adef97012_31Atom lanon_f338034f43cf1bed19add95adef97012_32Atom
  lanon_f338034f43cf1bed19add95adef97012_33Atom lanon_f338034f43cf1bed19add95adef97012_34Atom
  lanon_f338034f43cf1bed19add95adef97012_35Atom lanon_f338034f43cf1bed19add95adef97012_39Atom
  lanon_f338034f43cf1bed19add95adef97012_40Atom lanon_f338034f43cf1bed19add95adef97012_41Atom
  lanon_f338034f43cf1bed19add95adef97012_42Atom lanon_f338034f43cf1bed19add95adef97012_44Atom
  lanon_f338034f43cf1bed19add95adef97012_45Atom lanon_f338034f43cf1bed19add95adef97012_46Atom
  lanon_f338034f43cf1bed19add95adef97012_47Atom lanon_f338034f43cf1bed19add95adef97012_48Atom
  lanon_f338034f43cf1bed19add95adef97012_49Atom lanon_f338034f43cf1bed19add95adef97012_51Atom
  lanon_f338034f43cf1bed19add95adef97012_52Atom lanon_f338034f43cf1bed19add95adef97012_54Atom
  lanon_f338034f43cf1bed19add95adef97012_56Atom lanon_f338034f43cf1bed19add95adef97012_57Atom
  lanon_f338034f43cf1bed19add95adef97012_5Atom
  lanon_f338034f43cf1bed19add95adef97012_65Atom lanon_f338034f43cf1bed19add95adef97012_67Atom
  lanon_f338034f43cf1bed19add95adef97012_68Atom lanon_f338034f43cf1bed19add95adef97012_71Atom
  lanon_f338034f43cf1bed19add95adef97012_72Atom lanon_f338034f43cf1bed19add95adef97012_73Atom
  lanon_f338034f43cf1bed19add95adef97012_74Atom lanon_f338034f43cf1bed19add95adef97012_75Atom
  lanon_f338034f43cf1bed19add95adef97012_76Atom lanon_f338034f43cf1bed19add95adef97012_77Atom
  lanon_f338034f43cf1bed19add95adef97012_78Atom lanon_f338034f43cf1bed19add95adef97012_81Atom
  lanon_f338034f43cf1bed19add95adef97012_83Atom lanon_f338034f43cf1bed19add95adef97012_86Atom
  lanon_f338034f43cf1bed19add95adef97012_88Atom lanon_f338034f43cf1bed19add95adef97012_89Atom
  lanon_f338034f43cf1bed19add95adef97012_8Atom lanon_f338034f43cf1bed19add95adef97012_91Atom
  lanon_f338034f43cf1bed19add95adef97012_93Atom lanon_f338034f43cf1bed19add95adef97012_9Atom
  libsignal_cli_handshake_cst16_off0Atom libsignal_cli_handshake_cst16_off10Atom
  libsignal_cli_handshake_cst16_off20Atom libsignal_cli_handshake_cst16_off30Atom
  libsignal_cli_handshake_cst16_off40Atom libsignal_cli_handshake_cst16_off50Atom
  libsignal_cli_handshake_cst16_off60Atom libsignal_cli_handshake_cst16_off70Atom
  libsignal_cli_handshake_cst16_off80Atom libsignal_cli_handshake_cst16_off90Atom
  libsignal_cli_handshake_cst16_offa0Atom
  libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom
  libsignal_cli_ratchet_cst16_off70Atom libsignal_cli_ratchet_cst16_off80Atom
  libsignal_cli_ratchet_cst16_off90Atom libsignal_cli_ratchet_cst16_offa0Atom
  libsignal_cli_ratchet_cst16_offb0Atom libsignal_cli_ratchet_cst16_offc0Atom
  libsignal_cli_ratchet_cst16_offd0Atom libsignal_cli_ratchet_cst16_offe0Atom
  libsignal_cli_ratchet_cst4Atom libsignal_cli_ratchet_cst8_off18Atom
  libsignal_cli_ratchet_cst8_off20Atom libsignal_cli_ratchet_cst8_off28Atom
  libsignal_cli_ratchet_cst8_off30Atom libsignal_cli_ratchet_cst8_off38Atom
  libsignal_cli_ratchet_cst8_off40Atom libsignal_cli_ratchet_cst8_off48Atom
  libsignal_cli_ratchet_cst8_off50Atom libsignal_cli_ratchet_cst8_off58Atom
  libsignal_cli_ratchet_cst8_off60Atom libsignal_cli_ratchet_cst8_off68Atom
  libsignal_cli_ratchet_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom
  libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
  rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey8PreKeyIdE11map_or_elseNtNtCshlmZ2E5RoO1_5alloc6string6StringNCNCINvNtBN_18session_management15message_encryptNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0s1_0NCB2z_s2_0EB3mAtom
  rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionTNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey13KyberPreKeyIdRShEE3mapNtNtBO_8protocol12KyberPayloadNCNCINvNtBO_18session_management15message_encryptNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0s0_0EB3nAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol17CiphertextMessageECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom
  rINvNtCsgkHwHkA7nyL_3log13_private_api3loguNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rINvNtCsgkHwHkA7nyL_3log13_private_api3loguNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom
  rNvCs1I412x8Eqqt_13libsignal_cli3runAtom
  rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom
  rNvCsc0EQJte0mPO_21libsignal_cli_ratchet7encryptAtom
  rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom
  rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom str1_1_off121Atom
  str1_1_off169Atom str1_1_off1c8Atom str1_1_off1fbAtom str1_1_off226Atom str1_1_off24fAtom
  str1_1_off2beAtom str1_1_off2faAtom str1_1_off319Atom str1_1_off33eAtom str1_1_off35Atom
  str1_1_off3c8Atom str1_1_off3d5Atom str1_1_off43eAtom str1_1_off445Atom str1_1_off47bAtom
  str1_1_off49dAtom str1_1_off5a8Atom str1_1_off5c7Atom str1_1_off618Atom str1_1_off64dAtom
  str1_1_off682Atom str1_1_off731Atom str1_1_off794Atom str1_1_off89Atom str1_1_off9fAtom
  str1_1_offd8Atom
)

/-! ## 1. Mangled Entry-Point Symbols -/

/-- Mangled symbol for `libsignal_cli_handshake::initiate`. -/
@[expose] def handshakeInitiateSym : String :=
  "_RNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiate"

/-- Mangled symbol for `libsignal_cli_handshake::decrypt_prekey`. -/
@[expose] def handshakeDecryptPrekeySym : String :=
  "_RNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekey"

/-- Mangled symbol for `libsignal_cli_ratchet::encrypt`. -/
@[expose] def ratchetEncryptSym : String :=
  "_RNvCsc0EQJte0mPO_21libsignal_cli_ratchet7encrypt"

/-- Mangled symbol for `libsignal_cli_ratchet::decrypt_signal`. -/
@[expose] def ratchetDecryptSignalSym : String :=
  "_RNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signal"

/-! ## 2. Static Placement & `SHF_MERGE` Alias Invariants (`CliHrmPlacement`) -/

/-- Static symbol-to-atom, veneer-absence, and `SHF_MERGE` `.rodata` deduplication invariants for
`Cli/Handshake*`, `Cli/Ratchet*`, and `Cli/Main*`. Every field defaults to `by decide` / `by exact {}` /
`by intro _ _; rfl`. -/
structure CliHrmPlacement (pl : LinkPlacement) : Prop where
  cli : CliPlacement pl := by exact {}
  io : IoPlacement pl := by exact {}
  coins : CoinsPlacement pl := by exact {}
  runtime : RuntimePlacement pl := by exact {}
  crypto : CryptoSampleNttPlacement pl := by exact {}
  no_veneers : ∀ id off, pl.veneerAt id off = none := by intro _ _; rfl
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  sym_memmove : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id := by decide
  sym_initiate :
    pl.symAddr handshakeInitiateSym =
      pl.atomAddr rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom.id := by decide
  sym_decrypt_prekey :
    pl.symAddr handshakeDecryptPrekeySym =
      pl.atomAddr rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom.id := by decide
  sym_encrypt :
    pl.symAddr ratchetEncryptSym =
      pl.atomAddr rNvCsc0EQJte0mPO_21libsignal_cli_ratchet7encryptAtom.id := by decide
  sym_decrypt_signal :
    pl.symAddr ratchetDecryptSignalSym =
      pl.atomAddr rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom.id := by decide
  shf_cst16_off100 :
    pl.atomAddr cst16_off100Atom.id = pl.atomAddr libsignal_cli_handshake_cst16_off80Atom.id := by decide
  shf_cst16_off110 :
    pl.atomAddr cst16_off110Atom.id = pl.atomAddr libsignal_cli_handshake_cst16_off0Atom.id := by decide
  shf_cst16_off120 :
    pl.atomAddr cst16_off120Atom.id = pl.atomAddr libsignal_cli_handshake_cst16_off80Atom.id := by decide
  shf_cst16_off140 : pl.atomAddr cst16_off140Atom.id = pl.atomAddr cst16_offc0Atom.id := by decide
  shf_cst16_off150 : pl.atomAddr cst16_off150Atom.id = pl.atomAddr cst16_offd0Atom.id := by decide
  shf_cst16_off160 : pl.atomAddr cst16_off160Atom.id = pl.atomAddr cst16_offe0Atom.id := by decide
  shf_cst16_offf0 :
    pl.atomAddr cst16_offf0Atom.id = pl.atomAddr libsignal_cli_handshake_cst16_off10Atom.id := by decide
  shf_cst8_off70 : pl.atomAddr cst8_off70Atom.id = pl.atomAddr cst8_off58Atom.id := by decide
  shf_cst8_off78 : pl.atomAddr cst8_off78Atom.id = pl.atomAddr cst8_off60Atom.id := by decide
  shf_cst8_off80 : pl.atomAddr cst8_off80Atom.id = pl.atomAddr cst8_off68Atom.id := by decide
  shf_libsignal_cli_handshake_cst16_off50 :
    pl.atomAddr libsignal_cli_handshake_cst16_off50Atom.id = pl.atomAddr libsignal_cli_handshake_cst16_off0Atom.id := by decide
  shf_libsignal_cli_handshake_cst16_off70 :
    pl.atomAddr libsignal_cli_handshake_cst16_off70Atom.id = pl.atomAddr libsignal_cli_handshake_cst16_off10Atom.id := by decide
  shf_libsignal_cli_handshake_cst16_off90 :
    pl.atomAddr libsignal_cli_handshake_cst16_off90Atom.id = pl.atomAddr libsignal_cli_handshake_cst16_off0Atom.id := by decide
  shf_libsignal_cli_handshake_cst16_offa0 :
    pl.atomAddr libsignal_cli_handshake_cst16_offa0Atom.id = pl.atomAddr libsignal_cli_handshake_cst16_off10Atom.id := by decide
  shf_libsignal_cli_ratchet_cst16_off70 :
    pl.atomAddr libsignal_cli_ratchet_cst16_off70Atom.id = pl.atomAddr libsignal_cli_handshake_cst16_off0Atom.id := by decide
  shf_libsignal_cli_ratchet_cst16_off80 :
    pl.atomAddr libsignal_cli_ratchet_cst16_off80Atom.id = pl.atomAddr libsignal_cli_handshake_cst16_off10Atom.id := by decide
  shf_libsignal_cli_ratchet_cst16_off90 :
    pl.atomAddr libsignal_cli_ratchet_cst16_off90Atom.id = pl.atomAddr libsignal_cli_handshake_cst16_off0Atom.id := by decide
  shf_libsignal_cli_ratchet_cst16_offa0 :
    pl.atomAddr libsignal_cli_ratchet_cst16_offa0Atom.id = pl.atomAddr libsignal_cli_handshake_cst16_off10Atom.id := by decide
  shf_libsignal_cli_ratchet_cst16_offb0 :
    pl.atomAddr libsignal_cli_ratchet_cst16_offb0Atom.id = pl.atomAddr libsignal_cli_handshake_cst16_off40Atom.id := by decide
  shf_libsignal_cli_ratchet_cst16_offc0 :
    pl.atomAddr libsignal_cli_ratchet_cst16_offc0Atom.id = pl.atomAddr libsignal_cli_handshake_cst16_off0Atom.id := by decide
  shf_libsignal_cli_ratchet_cst16_offd0 :
    pl.atomAddr libsignal_cli_ratchet_cst16_offd0Atom.id = pl.atomAddr libsignal_cli_handshake_cst16_off60Atom.id := by decide
  shf_libsignal_cli_ratchet_cst16_offe0 :
    pl.atomAddr libsignal_cli_ratchet_cst16_offe0Atom.id = pl.atomAddr libsignal_cli_handshake_cst16_off20Atom.id := by decide
  shf_libsignal_cli_ratchet_cst4 :
    pl.atomAddr libsignal_cli_ratchet_cst4Atom.id = pl.atomAddr cst4Atom.id := by decide
  shf_libsignal_cli_ratchet_cst8_off18 :
    pl.atomAddr libsignal_cli_ratchet_cst8_off18Atom.id = pl.atomAddr cst8_off0Atom.id := by decide
  shf_libsignal_cli_ratchet_cst8_off20 :
    pl.atomAddr libsignal_cli_ratchet_cst8_off20Atom.id = pl.atomAddr cst8_off40Atom.id := by decide
  shf_libsignal_cli_ratchet_cst8_off28 :
    pl.atomAddr libsignal_cli_ratchet_cst8_off28Atom.id = pl.atomAddr cst8_off8Atom.id := by decide
  shf_libsignal_cli_ratchet_cst8_off30 :
    pl.atomAddr libsignal_cli_ratchet_cst8_off30Atom.id = pl.atomAddr cst8_off10Atom.id := by decide
  shf_libsignal_cli_ratchet_cst8_off38 :
    pl.atomAddr libsignal_cli_ratchet_cst8_off38Atom.id = pl.atomAddr cst8_off18Atom.id := by decide
  shf_libsignal_cli_ratchet_cst8_off40 :
    pl.atomAddr libsignal_cli_ratchet_cst8_off40Atom.id = pl.atomAddr cst8_off20Atom.id := by decide
  shf_libsignal_cli_ratchet_cst8_off48 :
    pl.atomAddr libsignal_cli_ratchet_cst8_off48Atom.id = pl.atomAddr cst8_off28Atom.id := by decide
  shf_libsignal_cli_ratchet_cst8_off50 :
    pl.atomAddr libsignal_cli_ratchet_cst8_off50Atom.id = pl.atomAddr cst8_off30Atom.id := by decide
  shf_libsignal_cli_ratchet_cst8_off58 :
    pl.atomAddr libsignal_cli_ratchet_cst8_off58Atom.id = pl.atomAddr cst8_off38Atom.id := by decide
  shf_libsignal_cli_ratchet_cst8_off68 :
    pl.atomAddr libsignal_cli_ratchet_cst8_off68Atom.id = pl.atomAddr cst8_off50Atom.id := by decide
  shf_str1_1_off1fb :
    pl.atomAddr str1_1_off1fbAtom.id = pl.atomAddr str1_1_off35Atom.id := by decide
  shf_str1_1_off24f :
    pl.atomAddr str1_1_off24fAtom.id = pl.atomAddr str1_1_off89Atom.id := by decide
  shf_str1_1_off2be :
    pl.atomAddr str1_1_off2beAtom.id = pl.atomAddr str1_1_off9fAtom.id := by decide
  shf_str1_1_off445 :
    pl.atomAddr str1_1_off445Atom.id = pl.atomAddr str1_1_off226Atom.id := by decide
  shf_str1_1_off5a8 :
    pl.atomAddr str1_1_off5a8Atom.id = pl.atomAddr str1_1_off2faAtom.id := by decide
  shf_str1_1_off682 :
    pl.atomAddr str1_1_off682Atom.id = pl.atomAddr str1_1_off319Atom.id := by decide
  shf_str1_1_off731 :
    pl.atomAddr str1_1_off731Atom.id = pl.atomAddr str1_1_off3c8Atom.id := by decide

/-- Transfers immutable bytes from a carved `SHF_MERGE` primary `.rodata` atom to a deduplicated
secondary `.rodata` atom sharing the same merged address and byte payload. -/
theorem roDataAtomLoaded_shf_bytes {prim sec : ObjDataAtom} {pl : LinkPlacement}
    (haddr : pl.atomAddr sec.id = pl.atomAddr prim.id)
    (hbytes : sec.bytes = prim.bytes := by decide)
    (hnorel : prim.relocs = [] := by rfl)
    (hlen : prim.bytes.length = prim.size := by decide) :
    RODataAtomLoaded prim pl ⊢ ptsTo (pl.atomAddr sec.id) .discarded sec.bytes := by
  rw [haddr, hbytes]
  exact roDataAtomLoaded_noRelocs hnorel hlen

/-! ## 3. Persistent Carved Code & `.rodata` Bundles (`CliHrmLoadedCtx`) -/

@[expose] def CliMainCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvCs1I412x8Eqqt_13libsignal_cli3runAtom pl

instance instSepPersistentCliMainCodeCtx (pl : LinkPlacement) : SepPersistent (CliMainCodeCtx pl) := by
  unfold CliMainCodeCtx; infer_instance

@[expose] def CliMainDataCtxPart1 (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst16_off40Atom pl ∗
  RODataAtomLoaded cst16_off50Atom pl ∗
  RODataAtomLoaded cst16_off60Atom pl ∗
  RODataAtomLoaded cst16_off70Atom pl ∗
  RODataAtomLoaded cst16_off80Atom pl ∗
  RODataAtomLoaded cst16_off90Atom pl ∗
  RODataAtomLoaded cst16_offa0Atom pl ∗
  RODataAtomLoaded cst4_offcAtom pl ∗
  RODataAtomLoaded cst8Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_13Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_17Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_34Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_35Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_36Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_37Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_38Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_46Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_47Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_48Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_49Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_50Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_51Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_53Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_54Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_61Atom pl

instance instSepPersistentCliMainDataCtxPart1 (pl : LinkPlacement) : SepPersistent (CliMainDataCtxPart1 pl) := by
  unfold CliMainDataCtxPart1; infer_instance

@[expose] def CliMainDataCtxPart2 (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_62Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_65Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_67Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_97Atom pl

instance instSepPersistentCliMainDataCtxPart2 (pl : LinkPlacement) : SepPersistent (CliMainDataCtxPart2 pl) := by
  unfold CliMainDataCtxPart2; infer_instance

@[expose] def CliMainDataCtx (pl : LinkPlacement) : SepProp :=
  CliMainDataCtxPart1 pl ∗
  CliMainDataCtxPart2 pl

instance instSepPersistentCliMainDataCtx (pl : LinkPlacement) : SepPersistent (CliMainDataCtx pl) := by
  unfold CliMainDataCtx; infer_instance

@[expose] def CliHandshakeInitCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom pl

instance instSepPersistentCliHandshakeInitCodeCtx (pl : LinkPlacement) :
    SepPersistent (CliHandshakeInitCodeCtx pl) := by
  unfold CliHandshakeInitCodeCtx; infer_instance

@[expose] def CliTryDecryptCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom pl ∗
  CodeAtomLoaded rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_8Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25Atom pl

instance instSepPersistentCliTryDecryptCodeCtx (pl : LinkPlacement) :
    SepPersistent (CliTryDecryptCodeCtx pl) := by
  unfold CliTryDecryptCodeCtx; infer_instance

@[expose] def CliHandshakeCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom pl ∗
  CodeAtomLoaded rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded rINvNtCsgkHwHkA7nyL_3log13_private_api3loguNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom pl ∗
  CodeAtomLoaded rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom pl ∗
  CodeAtomLoaded rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom pl ∗
  CodeAtomLoaded rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl

instance instSepPersistentCliHandshakeCodeCtx (pl : LinkPlacement) : SepPersistent (CliHandshakeCodeCtx pl) := by
  unfold CliHandshakeCodeCtx; infer_instance

@[expose] def CliHandshakeDataCtxPart1 (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst16_offc0Atom pl ∗
  RODataAtomLoaded cst16_offd0Atom pl ∗
  RODataAtomLoaded cst16_offe0Atom pl ∗
  RODataAtomLoaded cst4Atom pl ∗
  RODataAtomLoaded cst8_off0Atom pl ∗
  RODataAtomLoaded cst8_off10Atom pl ∗
  RODataAtomLoaded cst8_off18Atom pl ∗
  RODataAtomLoaded cst8_off20Atom pl ∗
  RODataAtomLoaded cst8_off28Atom pl ∗
  RODataAtomLoaded cst8_off30Atom pl ∗
  RODataAtomLoaded cst8_off38Atom pl ∗
  RODataAtomLoaded cst8_off40Atom pl ∗
  RODataAtomLoaded cst8_off48Atom pl ∗
  RODataAtomLoaded cst8_off50Atom pl ∗
  RODataAtomLoaded cst8_off58Atom pl ∗
  RODataAtomLoaded cst8_off60Atom pl ∗
  RODataAtomLoaded cst8_off68Atom pl ∗
  RODataAtomLoaded cst8_off8Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_100Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_10Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_115Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_16Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_17Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_19Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_1Atom pl

instance instSepPersistentCliHandshakeDataCtxPart1 (pl : LinkPlacement) : SepPersistent (CliHandshakeDataCtxPart1 pl) := by
  unfold CliHandshakeDataCtxPart1; infer_instance

@[expose] def CliHandshakeDataCtxPart2 (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_20Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_2Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_31Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_32Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_33Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_34Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_35Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_39Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_40Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_41Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_42Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_44Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_45Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_46Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_47Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_48Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_49Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_51Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_52Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_54Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_56Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_57Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_5Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_65Atom pl

instance instSepPersistentCliHandshakeDataCtxPart2 (pl : LinkPlacement) : SepPersistent (CliHandshakeDataCtxPart2 pl) := by
  unfold CliHandshakeDataCtxPart2; infer_instance

@[expose] def CliHandshakeDataCtxPart3 (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_67Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_68Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_71Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_72Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_73Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_74Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_75Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_76Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_77Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_78Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_81Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_83Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_86Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_88Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_89Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_91Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_93Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_9Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off0Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off10Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off20Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off30Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off40Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off60Atom pl

instance instSepPersistentCliHandshakeDataCtxPart3 (pl : LinkPlacement) : SepPersistent (CliHandshakeDataCtxPart3 pl) := by
  unfold CliHandshakeDataCtxPart3; infer_instance

@[expose] def CliHandshakeDataCtxPart4 (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded libsignal_cli_handshake_cst16_off80Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom pl ∗
  RODataAtomLoaded str1_1_off121Atom pl ∗
  RODataAtomLoaded str1_1_off169Atom pl ∗
  RODataAtomLoaded str1_1_off1c8Atom pl ∗
  RODataAtomLoaded str1_1_off226Atom pl ∗
  RODataAtomLoaded str1_1_off2faAtom pl ∗
  RODataAtomLoaded str1_1_off319Atom pl ∗
  RODataAtomLoaded str1_1_off33eAtom pl ∗
  RODataAtomLoaded str1_1_off35Atom pl ∗
  RODataAtomLoaded str1_1_off3c8Atom pl ∗
  RODataAtomLoaded str1_1_off3d5Atom pl ∗
  RODataAtomLoaded str1_1_off43eAtom pl ∗
  RODataAtomLoaded str1_1_off47bAtom pl ∗
  RODataAtomLoaded str1_1_off49dAtom pl ∗
  RODataAtomLoaded str1_1_off89Atom pl ∗
  RODataAtomLoaded str1_1_off9fAtom pl ∗
  RODataAtomLoaded str1_1_offd8Atom pl

instance instSepPersistentCliHandshakeDataCtxPart4 (pl : LinkPlacement) : SepPersistent (CliHandshakeDataCtxPart4 pl) := by
  unfold CliHandshakeDataCtxPart4; infer_instance

@[expose] def CliHandshakeDataCtx (pl : LinkPlacement) : SepProp :=
  CliHandshakeDataCtxPart1 pl ∗
  CliHandshakeDataCtxPart2 pl ∗
  CliHandshakeDataCtxPart3 pl ∗
  CliHandshakeDataCtxPart4 pl

instance instSepPersistentCliHandshakeDataCtx (pl : LinkPlacement) : SepPersistent (CliHandshakeDataCtx pl) := by
  unfold CliHandshakeDataCtx; infer_instance

@[expose] def CliRatchetCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvCsc0EQJte0mPO_21libsignal_cli_ratchet7encryptAtom pl ∗
  CodeAtomLoaded rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom pl ∗
  CodeAtomLoaded rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtom pl ∗
  CodeAtomLoaded rINvNtCsgkHwHkA7nyL_3log13_private_api3loguNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom pl ∗
  CodeAtomLoaded rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionNtNtNtCsaH01afIOROt_18libsignal_protocol5state6prekey8PreKeyIdE11map_or_elseNtNtCshlmZ2E5RoO1_5alloc6string6StringNCNCINvNtBN_18session_management15message_encryptNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0s1_0NCB2z_s2_0EB3mAtom pl ∗
  CodeAtomLoaded rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionTNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey13KyberPreKeyIdRShEE3mapNtNtBO_8protocol12KyberPayloadNCNCINvNtBO_18session_management15message_encryptNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0s0_0EB3nAtom pl ∗
  CodeAtomLoaded rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol17CiphertextMessageECsc0EQJte0mPO_21libsignal_cli_ratchetAtom pl ∗
  CodeAtomLoaded libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom pl ∗
  CodeAtomLoaded rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom pl ∗
  CodeAtomLoaded rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsc0EQJte0mPO_21libsignal_cli_ratchetAtom pl ∗
  CodeAtomLoaded rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsc0EQJte0mPO_21libsignal_cli_ratchetAtom pl ∗
  CodeAtomLoaded rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtom pl ∗
  CodeAtomLoaded rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsc0EQJte0mPO_21libsignal_cli_ratchetAtom pl ∗
  CodeAtomLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsc0EQJte0mPO_21libsignal_cli_ratchetAtom pl ∗
  CodeAtomLoaded rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom pl

instance instSepPersistentCliRatchetCodeCtx (pl : LinkPlacement) : SepPersistent (CliRatchetCodeCtx pl) := by
  unfold CliRatchetCodeCtx; infer_instance

@[expose] def CliRatchetDataCtxPart1 (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst16_offc0Atom pl ∗
  RODataAtomLoaded cst16_offd0Atom pl ∗
  RODataAtomLoaded cst16_offe0Atom pl ∗
  RODataAtomLoaded cst4Atom pl ∗
  RODataAtomLoaded cst8_off0Atom pl ∗
  RODataAtomLoaded cst8_off10Atom pl ∗
  RODataAtomLoaded cst8_off18Atom pl ∗
  RODataAtomLoaded cst8_off20Atom pl ∗
  RODataAtomLoaded cst8_off28Atom pl ∗
  RODataAtomLoaded cst8_off30Atom pl ∗
  RODataAtomLoaded cst8_off38Atom pl ∗
  RODataAtomLoaded cst8_off40Atom pl ∗
  RODataAtomLoaded cst8_off50Atom pl ∗
  RODataAtomLoaded cst8_off58Atom pl ∗
  RODataAtomLoaded cst8_off60Atom pl ∗
  RODataAtomLoaded cst8_off68Atom pl ∗
  RODataAtomLoaded cst8_off8Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_100Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_107Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_108Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_111Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_112Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_113Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_114Atom pl

instance instSepPersistentCliRatchetDataCtxPart1 (pl : LinkPlacement) : SepPersistent (CliRatchetDataCtxPart1 pl) := by
  unfold CliRatchetDataCtxPart1; infer_instance

@[expose] def CliRatchetDataCtxPart2 (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_115Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_116Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_117Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_118Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_122Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_126Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_26Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_39Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_40Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_42Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_58Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_59Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_60Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_61Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_62Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_66Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_67Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_68Atom pl

instance instSepPersistentCliRatchetDataCtxPart2 (pl : LinkPlacement) : SepPersistent (CliRatchetDataCtxPart2 pl) := by
  unfold CliRatchetDataCtxPart2; infer_instance

@[expose] def CliRatchetDataCtxPart3 (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_69Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_71Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_72Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_73Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_74Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_75Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_76Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_78Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_79Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_86Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_87Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_88Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_90Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_92Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_94Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off0Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off10Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off20Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off40Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off60Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off80Atom pl ∗
  RODataAtomLoaded libsignal_cli_ratchet_cst8_off60Atom pl ∗
  RODataAtomLoaded libsignal_cli_ratchet_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom pl

instance instSepPersistentCliRatchetDataCtxPart3 (pl : LinkPlacement) : SepPersistent (CliRatchetDataCtxPart3 pl) := by
  unfold CliRatchetDataCtxPart3; infer_instance

@[expose] def CliRatchetDataCtxPart4 (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded str1_1_off226Atom pl ∗
  RODataAtomLoaded str1_1_off2faAtom pl ∗
  RODataAtomLoaded str1_1_off319Atom pl ∗
  RODataAtomLoaded str1_1_off35Atom pl ∗
  RODataAtomLoaded str1_1_off3c8Atom pl ∗
  RODataAtomLoaded str1_1_off5c7Atom pl ∗
  RODataAtomLoaded str1_1_off618Atom pl ∗
  RODataAtomLoaded str1_1_off64dAtom pl ∗
  RODataAtomLoaded str1_1_off794Atom pl ∗
  RODataAtomLoaded str1_1_off89Atom pl ∗
  RODataAtomLoaded str1_1_off9fAtom pl

instance instSepPersistentCliRatchetDataCtxPart4 (pl : LinkPlacement) : SepPersistent (CliRatchetDataCtxPart4 pl) := by
  unfold CliRatchetDataCtxPart4; infer_instance

@[expose] def CliRatchetDataCtx (pl : LinkPlacement) : SepProp :=
  CliRatchetDataCtxPart1 pl ∗
  CliRatchetDataCtxPart2 pl ∗
  CliRatchetDataCtxPart3 pl ∗
  CliRatchetDataCtxPart4 pl

instance instSepPersistentCliRatchetDataCtx (pl : LinkPlacement) : SepPersistent (CliRatchetDataCtx pl) := by
  unfold CliRatchetDataCtx; infer_instance

/-- Core persistent carved code and `.rodata` bundle for `Cli/Main*`, `Cli/Io*`, and `Cli/Coins`
(excludes `Handshake*` and `Ratchet*` atoms so CLI-mutating disproofs can reuse `MainExec*`/`MainRun*`). -/
@[expose] def CliMainCoreLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded memmoveAtom pl ∗
  CliIoCodeCtx pl ∗
  IoLoadedCtx pl ∗
  CoinsCodeCtx pl ∗
  CliMainCodeCtx pl ∗
  CliMainDataCtx pl

instance instSepPersistentCliMainCoreLoadedCtx (pl : LinkPlacement) :
    SepPersistent (CliMainCoreLoadedCtx pl) := by
  unfold CliMainCoreLoadedCtx; infer_instance

/-- The 11 unchanged `fmt`/`RawVec` helper code and `.rodata` atoms shared by
`Cli/LinkExtProtocol2.lean` and `Cli/LinkExtProtocol2a.lean`. -/
@[expose] def CliHrmFmtHelpersCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsc0EQJte0mPO_21libsignal_cli_ratchetAtom pl ∗
  CodeAtomLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsc0EQJte0mPO_21libsignal_cli_ratchetAtom pl ∗
  CodeAtomLoaded rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom pl ∗
  RODataAtomLoaded str1_1_off89Atom pl ∗
  RODataAtomLoaded str1_1_off3d5Atom pl ∗
  RODataAtomLoaded str1_1_off2faAtom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_115Atom pl

instance instSepPersistentCliHrmFmtHelpersCtx (pl : LinkPlacement) :
    SepPersistent (CliHrmFmtHelpersCtx pl) := by
  unfold CliHrmFmtHelpersCtx; infer_instance

/-- Persistent carved code and `.rodata` bundle for `RatchetDecrypt*`, `RatchetDrop*`,
`RatchetClone*`, and `SmallClonePool*` (`CliMainCoreLoadedCtx` plus 7 code and 4 `.rodata` atoms). -/
@[expose] def CliRatchetDecryptLoadedCtx (pl : LinkPlacement) : SepProp :=
  CliMainCoreLoadedCtx pl ∗
  CodeAtomLoaded rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom pl ∗
  CodeAtomLoaded rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsc0EQJte0mPO_21libsignal_cli_ratchetAtom pl ∗
  CodeAtomLoaded libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom pl ∗
  CodeAtomLoaded rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0B1pAtom pl ∗
  CodeAtomLoaded rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsc0EQJte0mPO_21libsignal_cli_ratchetAtom pl ∗
  CodeAtomLoaded rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol17CiphertextMessageECsc0EQJte0mPO_21libsignal_cli_ratchetAtom pl ∗
  CodeAtomLoaded rINvMNtCs2kXltWtc1W_4core6optionINtB3_6OptionTNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey13KyberPreKeyIdRShEE3mapNtNtBO_8protocol12KyberPayloadNCNCINvNtBO_18session_management15message_encryptNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsE0s0_0EB3nAtom pl ∗
  RODataAtomLoaded libsignal_cli_ratchet_rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_43Atom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_cst16_off40Atom pl ∗
  RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom pl

instance instSepPersistentCliRatchetDecryptLoadedCtx (pl : LinkPlacement) :
    SepPersistent (CliRatchetDecryptLoadedCtx pl) := by
  unfold CliRatchetDecryptLoadedCtx; infer_instance

/-- Combined persistent carved code and `.rodata` context for `Cli/Handshake*`, `Cli/Ratchet*`,
`Cli/Main*`, `Cli/Io*`, and `Cli/Coins`. -/
@[expose] def CliHrmLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded memmoveAtom pl ∗
  CliIoCodeCtx pl ∗
  IoLoadedCtx pl ∗
  CoinsCodeCtx pl ∗
  CliMainCodeCtx pl ∗
  CliMainDataCtx pl ∗
  CliHandshakeCodeCtx pl ∗
  CliHandshakeDataCtx pl ∗
  CliRatchetCodeCtx pl ∗
  CliRatchetDataCtx pl

instance instSepPersistentCliHrmLoadedCtx (pl : LinkPlacement) :
    SepPersistent (CliHrmLoadedCtx pl) := by
  unfold CliHrmLoadedCtx; infer_instance

private theorem persPair {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)

theorem cliHrmLoadedCtx_to_mainCore {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliHrmLoadedCtx pl) : ctx ⊢ CliMainCoreLoadedCtx pl :=
  Entails.trans h (by unfold CliHrmLoadedCtx CliMainCoreLoadedCtx; sep_cancel)

theorem cliRatchetDecryptLoadedCtx_to_mainCore {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliRatchetDecryptLoadedCtx pl) : ctx ⊢ CliMainCoreLoadedCtx pl :=
  Entails.trans h (by unfold CliRatchetDecryptLoadedCtx; sep_cancel)

theorem cliHrmLoadedCtx_to_fmtHelpers {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ CliHrmLoadedCtx pl) : ctx ⊢ CliHrmFmtHelpersCtx pl := by
  have hrc : ctx ⊢ CliRatchetCodeCtx pl := Entails.trans h (by unfold CliHrmLoadedCtx; sep_cancel)
  have hhc : ctx ⊢ CliHandshakeCodeCtx pl := Entails.trans h (by unfold CliHrmLoadedCtx; sep_cancel)
  have hhd1 : ctx ⊢ CliHandshakeDataCtxPart1 pl :=
    Entails.trans h (by unfold CliHrmLoadedCtx CliHandshakeDataCtx; sep_cancel)
  have hhd4 : ctx ⊢ CliHandshakeDataCtxPart4 pl :=
    Entails.trans h (by unfold CliHrmLoadedCtx CliHandshakeDataCtx; sep_cancel)
  have hrd2 : ctx ⊢ CliRatchetDataCtxPart2 pl :=
    Entails.trans h (by unfold CliHrmLoadedCtx CliRatchetDataCtx; sep_cancel)
  unfold CliHrmFmtHelpersCtx
  exact persPair (Entails.trans hrc (by unfold CliRatchetCodeCtx; sep_cancel))
    (persPair (Entails.trans hrc (by unfold CliRatchetCodeCtx; sep_cancel))
    (persPair (Entails.trans hhc (by unfold CliHandshakeCodeCtx; sep_cancel))
    (persPair (Entails.trans hhc (by unfold CliHandshakeCodeCtx; sep_cancel))
    (persPair (Entails.trans hhc (by unfold CliHandshakeCodeCtx; sep_cancel))
    (persPair (Entails.trans hrc (by unfold CliRatchetCodeCtx; sep_cancel))
    (persPair (Entails.trans hhd4 (by unfold CliHandshakeDataCtxPart4; sep_cancel))
    (persPair (Entails.trans hhd4 (by unfold CliHandshakeDataCtxPart4; sep_cancel))
    (persPair (Entails.trans hhd4 (by unfold CliHandshakeDataCtxPart4; sep_cancel))
    (persPair (Entails.trans hrd2 (by unfold CliRatchetDataCtxPart2; sep_cancel))
      (Entails.trans hhd1 (by unfold CliHandshakeDataCtxPart1; sep_cancel)))))))))))

theorem cliHrmLoadedCtx_to_ratchetDecrypt {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ CliHrmLoadedCtx pl) : ctx ⊢ CliRatchetDecryptLoadedCtx pl := by
  have hrc : ctx ⊢ CliRatchetCodeCtx pl := Entails.trans h (by unfold CliHrmLoadedCtx; sep_cancel)
  have hrd2 : ctx ⊢ CliRatchetDataCtxPart2 pl :=
    Entails.trans h (by unfold CliHrmLoadedCtx CliRatchetDataCtx; sep_cancel)
  have hrd3 : ctx ⊢ CliRatchetDataCtxPart3 pl :=
    Entails.trans h (by unfold CliHrmLoadedCtx CliRatchetDataCtx; sep_cancel)
  unfold CliRatchetDecryptLoadedCtx
  exact persPair (cliHrmLoadedCtx_to_mainCore h)
    (persPair (Entails.trans hrc (by unfold CliRatchetCodeCtx; sep_cancel))
    (persPair (Entails.trans hrc (by unfold CliRatchetCodeCtx; sep_cancel))
    (persPair (Entails.trans hrc (by unfold CliRatchetCodeCtx; sep_cancel))
    (persPair (Entails.trans hrc (by unfold CliRatchetCodeCtx; sep_cancel))
    (persPair (Entails.trans hrc (by unfold CliRatchetCodeCtx; sep_cancel))
    (persPair (Entails.trans hrc (by unfold CliRatchetCodeCtx; sep_cancel))
    (persPair (Entails.trans hrc (by unfold CliRatchetCodeCtx; sep_cancel))
    (persPair (Entails.trans hrd3 (by unfold CliRatchetDataCtxPart3; sep_cancel))
    (persPair (Entails.trans hrd2 (by unfold CliRatchetDataCtxPart2; sep_cancel))
    (persPair (Entails.trans hrd3 (by unfold CliRatchetDataCtxPart3; sep_cancel))
      (Entails.trans hrd3 (by unfold CliRatchetDataCtxPart3; sep_cancel))))))))))))

/-! ## 4. Persistent `SampleNTT` Stuckness Excuse (`SampleNttExcuseCtx` & `SampleNttStuckAdequacy`) -/

export LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (
  SampleNttStuckPost sampleNttStuckPost_absorb
  SampleNttExcuseCtx instSepPersistentSampleNttExcuseCtx reaches_of_sampleNttStuck
)

/-- Whole-process adequacy principle with `SampleNTT` stuckness bifurcation: if `elf.loadState`
succeeds on `cliProcessInputs i`, `elf`'s `.symtab` pins the 5 `SampleNTT` symbols (`CryptoSampleNttSymtab`),
and `fullStateWorldAt .gib2 s0` together with `SampleNttExcuseCtx` entails `ExecAt` at `elf.entry`
for the outcome predicate `fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out`, then
`OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i P` holds. -/
@[expose] def SampleNttStuckAdequacy (elf : ElfImage) (pl : LinkPlacement) : Prop :=
  ∀ (i : Inputs) (s0 : State) (P : Outcome → Prop),
    elf.loadState (cliProcessInputs i) = .ok s0 →
    CryptoSampleNttSymtab elf pl →
    ((fullStateWorldAt .gib2 s0 ∗
      SampleNttExcuseCtx (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) pl) ⊢
      ExecAt (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) elf.entry) →
    OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i P

end LibsignalBinary.Proofs.Cli.ExtDepsPlacement
