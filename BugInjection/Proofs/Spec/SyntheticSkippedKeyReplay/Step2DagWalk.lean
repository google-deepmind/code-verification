/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2Comparse

/-!
# Symbolic Term-to-DAG Walk (`dagN_0`..`dagN_157`) for Clean Alice & Bob Runs
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent CliEvent RunEvent)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open Symbolic.Swarm.CREF
open Symbolic.BugInjection
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compI0 compTag4 compSha256Rows)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable
  (cliSetupMatchesPinned_satisfiable_of_plausible compHooks0 compRecordsI0)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws (compI0_kyberCorrectOn)
open ByteSpecs
open Symbolic.BugInjection.Proofs.Common443.CompRTag
open Symbolic.BugInjection.Proofs.Common443.CompRNbscTable
open Symbolic.BugInjection.Proofs.Common443.CompRI0ShaInj
open Symbolic.BugInjection.Proofs.Common443.CompRNbsc38MacKey
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire
open Symbolic.Swarm.COMPOSED

@[expose] public section

attribute [local irreducible] Symbolic.BugInjection.hexBytes

section Step2DagWalk

open DY.Libsignal.TripleRatchet (TRSignalMsg messageVersion trHonestWireMsg trMsgKeys computeMac)
open DY.Libsignal.Composed.Refinement (TrialCtx trialTerms)

def cleanAddrBs : HwBytes := serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩

abbrev dagT_0 : DY.Bytes := DY.Literal.literalToBytes ByteArray.empty
abbrev dagT_1 : DY.Bytes := DY.Libsignal.TripleRatchet.litByte 0
abbrev dagT_2 : DY.Bytes := DY.Libsignal.TripleRatchet.litByte 1
abbrev dagT_3 : DY.Bytes := DY.Libsignal.TripleRatchet.litByte 2
abbrev dagT_4 : DY.Bytes := DY.Libsignal.TripleRatchet.litByte 3
abbrev dagT_5 : DY.Bytes := DY.Libsignal.TripleRatchet.litByte 5
abbrev dagT_6 : DY.Bytes := DY.Literal.literalToBytes ⟨Array.replicate 32 0xff⟩
abbrev dagT_7 : DY.Bytes := DY.Literal.literalToBytes ⟨Array.replicate 32 0⟩
abbrev dagT_8 : DY.Bytes := DY.Literal.literalToBytes "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8
abbrev dagT_9 : DY.Bytes := DY.Libsignal.TripleRatchet.lit "WhisperRatchet"
abbrev dagT_10 : DY.Bytes := DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys"
abbrev dagT_11 : DY.Bytes := DY.Literal.literalToBytes "alice".toUTF8
abbrev dagT_12 : DY.Bytes := DY.Literal.literalToBytes "bob".toUTF8
abbrev dagT_13 : DY.Bytes := DY.Concat.concat dagT_9 dagT_2
abbrev dagT_14 : DY.Bytes := DY.Concat.concat dagT_9 dagT_3
abbrev dagT_15 : DY.Bytes := DY.Concat.concat dagT_10 dagT_2
abbrev dagT_16 : DY.Bytes := DY.Concat.concat dagT_10 dagT_3
abbrev dagT_17 : DY.Bytes := DY.Concat.concat dagT_10 dagT_4
abbrev dagT_18 : DY.Bytes := DY.Concat.concat dagT_8 dagT_2
abbrev dagT_19 : DY.Bytes := DY.Concat.concat dagT_8 dagT_3
abbrev dagT_20 : DY.Bytes := DY.Concat.concat dagT_8 dagT_4
abbrev dagT_21 (salt1T : DY.Bytes) : DY.Bytes := salt1T
abbrev dagT_22 (pqm1T : DY.Bytes) : DY.Bytes := pqm1T
abbrev dagT_23 (salt2T : DY.Bytes) : DY.Bytes := salt2T
abbrev dagT_24 (pqm2T : DY.Bytes) : DY.Bytes := pqm2T
abbrev dagT_25 (pqpkT : DY.Bytes) : DY.Bytes := pqpkT
abbrev dagT_26 : DY.Bytes := randTerm 0 32
abbrev dagT_27 : DY.Bytes := DY.DiffieHellman.dhPk dagT_26
abbrev dagT_28 : DY.Bytes := DY.Concat.concat dagT_5 dagT_27
abbrev dagT_29 : DY.Bytes := randTerm 5 32
abbrev dagT_30 : DY.Bytes := DY.DiffieHellman.dhPk dagT_29
abbrev dagT_31 : DY.Bytes := DY.Concat.concat dagT_5 dagT_30
abbrev dagT_32 : DY.Bytes := randTerm 10 32
abbrev dagT_33 : DY.Bytes := DY.DiffieHellman.dhPk dagT_32
abbrev dagT_34 : DY.Bytes := randTerm 11 64
abbrev dagT_35 : DY.Bytes := randTerm 16 64
abbrev dagT_36 : DY.Bytes := randTerm 17 64
abbrev dagT_37 : DY.Bytes := DY.Concat.concat dagT_1 dagT_26
abbrev dagT_38 : DY.Bytes := DY.Concat.concat dagT_1 dagT_37
abbrev dagT_39 : DY.Bytes := DY.Concat.concat dagT_11 dagT_38
abbrev dagT_40 : DY.Bytes := DY.Concat.concat dagT_1 dagT_39
abbrev dagT_41 : DY.Bytes := DY.Concat.concat dagT_2 dagT_40
abbrev dagT_42 : DY.Bytes := DY.Concat.concat dagT_2 dagT_41
abbrev dagT_43 : DY.Bytes := DY.Concat.concat dagT_2 dagT_42
abbrev dagT_44 : DY.Bytes := DY.Concat.concat dagT_2 dagT_43
abbrev dagT_45 : DY.Bytes := DY.Concat.concat dagT_2 dagT_44
abbrev dagT_46 : DY.Bytes := DY.Concat.concat dagT_1 dagT_29
abbrev dagT_47 : DY.Bytes := DY.Concat.concat dagT_1 dagT_46
abbrev dagT_48 : DY.Bytes := DY.Concat.concat dagT_12 dagT_47
abbrev dagT_49 : DY.Bytes := DY.Concat.concat dagT_1 dagT_48
abbrev dagT_50 : DY.Bytes := DY.Concat.concat dagT_2 dagT_49
abbrev dagT_51 : DY.Bytes := DY.Concat.concat dagT_2 dagT_50
abbrev dagT_52 : DY.Bytes := DY.Concat.concat dagT_2 dagT_51
abbrev dagT_53 : DY.Bytes := DY.Concat.concat dagT_2 dagT_32
abbrev dagT_54 : DY.Bytes := DY.Concat.concat dagT_1 dagT_53
abbrev dagT_55 : DY.Bytes := DY.Concat.concat dagT_12 dagT_54
abbrev dagT_56 : DY.Bytes := DY.Concat.concat dagT_1 dagT_55
abbrev dagT_57 : DY.Bytes := DY.Concat.concat dagT_2 dagT_56
abbrev dagT_58 : DY.Bytes := DY.Concat.concat dagT_2 dagT_57
abbrev dagT_59 : DY.Bytes := DY.Concat.concat dagT_2 dagT_58
abbrev dagT_60 : DY.Bytes := DY.Concat.concat dagT_1 dagT_35
abbrev dagT_61 : DY.Bytes := DY.Concat.concat dagT_2 dagT_60
abbrev dagT_62 : DY.Bytes := DY.Concat.concat dagT_12 dagT_61
abbrev dagT_63 : DY.Bytes := DY.Concat.concat dagT_1 dagT_62
abbrev dagT_64 : DY.Bytes := DY.Concat.concat dagT_2 dagT_63
abbrev dagT_65 : DY.Bytes := DY.Concat.concat dagT_2 dagT_64
abbrev dagT_66 : DY.Bytes := DY.Concat.concat dagT_2 dagT_65
abbrev dagT_67 : DY.Bytes := randTerm 22 32
abbrev dagT_68 : DY.Bytes := DY.DiffieHellman.dhPk dagT_67
abbrev dagT_69 : DY.Bytes := randTerm 23 32
abbrev dagT_70 (pqpkT : DY.Bytes) : DY.Bytes := (DY.PQKem.kemEncap (dagT_25 pqpkT) dagT_69).1
abbrev dagT_71 (pqpkT : DY.Bytes) : DY.Bytes := (DY.PQKem.kemEncap (dagT_25 pqpkT) dagT_69).2
abbrev dagT_72 : DY.Bytes := randTerm 24 32
abbrev dagT_73 : DY.Bytes := DY.DiffieHellman.dhPk dagT_72
abbrev dagT_74 : DY.Bytes := DY.DiffieHellman.dh dagT_33 dagT_26
abbrev dagT_75 : DY.Bytes := DY.DiffieHellman.dh dagT_68 dagT_29
abbrev dagT_76 : DY.Bytes := DY.DiffieHellman.dh dagT_68 dagT_32
abbrev dagT_77 (pqpkT : DY.Bytes) : DY.Bytes := DY.Concat.concat dagT_76 (dagT_71 pqpkT)
abbrev dagT_78 (pqpkT : DY.Bytes) : DY.Bytes := DY.Concat.concat dagT_75 (dagT_77 pqpkT)
abbrev dagT_79 (pqpkT : DY.Bytes) : DY.Bytes := DY.Concat.concat dagT_74 (dagT_78 pqpkT)
abbrev dagT_80 (pqpkT : DY.Bytes) : DY.Bytes := DY.Concat.concat dagT_6 (dagT_79 pqpkT)
abbrev dagT_81 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract dagT_7 (dagT_80 pqpkT)
abbrev dagT_82 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_81 pqpkT) dagT_18
abbrev dagT_83 (pqpkT : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_82 pqpkT) dagT_19
abbrev dagT_84 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_81 pqpkT) (dagT_83 pqpkT)
abbrev dagT_85 (pqpkT : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_84 pqpkT) dagT_20
abbrev dagT_86 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_81 pqpkT) (dagT_85 pqpkT)
abbrev dagT_87 : DY.Bytes := DY.DiffieHellman.dh dagT_73 dagT_32
abbrev dagT_88 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_82 pqpkT) dagT_87
abbrev dagT_89 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_88 pqpkT) dagT_13
abbrev dagT_90 (pqpkT : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_89 pqpkT) dagT_14
abbrev dagT_91 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_88 pqpkT) (dagT_90 pqpkT)
abbrev dagT_92 (pqpkT : DY.Bytes) : DY.Bytes := DY.Concat.concat dagT_73 (dagT_82 pqpkT)
abbrev dagT_93 : DY.Bytes := randTerm 32 32
abbrev dagT_94 : DY.Bytes := randTerm 32 64
abbrev dagT_95 : DY.Bytes := randTerm 39 32
abbrev dagT_96 : DY.Bytes := randTerm 39 64
abbrev dagT_97 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_91 pqpkT) dagT_2
abbrev dagT_98 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_91 pqpkT) dagT_3
abbrev dagT_99 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_21 salt1T) (dagT_97 pqpkT)
abbrev dagT_100 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_99 pqpkT salt1T) dagT_15
abbrev dagT_101 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_100 pqpkT salt1T) dagT_16
abbrev dagT_102 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_99 pqpkT salt1T) (dagT_101 pqpkT salt1T)
abbrev dagT_103 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_102 pqpkT salt1T) dagT_17
abbrev dagT_104 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_99 pqpkT salt1T) (dagT_103 pqpkT salt1T)
abbrev dagT_105 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.SymEnc.symEnc (dagT_100 pqpkT salt1T) (dagT_104 pqpkT salt1T) (randTerm 31 32)
abbrev dagT_106 (pqpkT salt1T pqm1T : DY.Bytes) : DY.Bytes := trHonestWireMsg dagT_73 0 0 (dagT_105 pqpkT salt1T) (dagT_22 pqm1T)
abbrev dagT_107 (pqpkT salt1T pqm1T : DY.Bytes) : DY.Bytes := DY.Concat.concat dagT_31 (dagT_106 pqpkT salt1T pqm1T)
abbrev dagT_108 (pqpkT salt1T pqm1T : DY.Bytes) : DY.Bytes := DY.Concat.concat dagT_28 (dagT_107 pqpkT salt1T pqm1T)
abbrev dagT_109 (pqpkT salt1T pqm1T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_102 pqpkT salt1T) (dagT_108 pqpkT salt1T pqm1T)
abbrev dagT_110 (pqpkT salt1T pqm1T : DY.Bytes) : DY.Bytes := DY.Trunc.trunc8 (dagT_109 pqpkT salt1T pqm1T)
abbrev dagT_111 (pqpkT salt1T pqm1T : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_106 pqpkT salt1T pqm1T) (dagT_110 pqpkT salt1T pqm1T)
abbrev dagT_112 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_98 pqpkT) dagT_2
abbrev dagT_113 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_98 pqpkT) dagT_3
abbrev dagT_114 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_23 salt2T) (dagT_112 pqpkT)
abbrev dagT_115 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_114 pqpkT salt2T) dagT_15
abbrev dagT_116 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_115 pqpkT salt2T) dagT_16
abbrev dagT_117 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_114 pqpkT salt2T) (dagT_116 pqpkT salt2T)
abbrev dagT_118 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_117 pqpkT salt2T) dagT_17
abbrev dagT_119 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_114 pqpkT salt2T) (dagT_118 pqpkT salt2T)
abbrev dagT_120 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.SymEnc.symEnc (dagT_115 pqpkT salt2T) (dagT_119 pqpkT salt2T) (randTerm 38 32)
abbrev dagT_121 (pqpkT salt2T pqm2T : DY.Bytes) : DY.Bytes := trHonestWireMsg dagT_73 1 0 (dagT_120 pqpkT salt2T) (dagT_24 pqm2T)
abbrev dagT_122 (pqpkT salt2T pqm2T : DY.Bytes) : DY.Bytes := DY.Concat.concat dagT_31 (dagT_121 pqpkT salt2T pqm2T)
abbrev dagT_123 (pqpkT salt2T pqm2T : DY.Bytes) : DY.Bytes := DY.Concat.concat dagT_28 (dagT_122 pqpkT salt2T pqm2T)
abbrev dagT_124 (pqpkT salt2T pqm2T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_117 pqpkT salt2T) (dagT_123 pqpkT salt2T pqm2T)
abbrev dagT_125 (pqpkT salt2T pqm2T : DY.Bytes) : DY.Bytes := DY.Trunc.trunc8 (dagT_124 pqpkT salt2T pqm2T)
abbrev dagT_126 (pqpkT salt2T pqm2T : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_121 pqpkT salt2T pqm2T) (dagT_125 pqpkT salt2T pqm2T)
abbrev dagT_127 : DY.Bytes := randTerm 45 32
abbrev dagT_128 : DY.Bytes := DY.DiffieHellman.dhPk dagT_127
abbrev dagT_129 : DY.Bytes := DY.DiffieHellman.dh dagT_128 dagT_72
abbrev dagT_130 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_89 pqpkT) dagT_129
abbrev dagT_131 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_130 pqpkT) dagT_13
abbrev dagT_132 (pqpkT : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_131 pqpkT) dagT_14
abbrev dagT_133 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_130 pqpkT) (dagT_132 pqpkT)
abbrev dagT_134 : DY.Bytes := DY.DiffieHellman.dh dagT_73 dagT_72
abbrev dagT_135 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_89 pqpkT) dagT_134
abbrev dagT_136 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_135 pqpkT) dagT_13
abbrev dagT_137 (pqpkT : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_136 pqpkT) dagT_14
abbrev dagT_138 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_135 pqpkT) (dagT_137 pqpkT)
abbrev dagT_139 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_138 pqpkT) dagT_2
abbrev dagT_140 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_138 pqpkT) dagT_3
abbrev dagT_141 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract dagT_7 (dagT_112 pqpkT)
abbrev dagT_142 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_141 pqpkT) dagT_15
abbrev dagT_143 (pqpkT : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_142 pqpkT) dagT_16
abbrev dagT_144 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_141 pqpkT) (dagT_143 pqpkT)
abbrev dagT_145 (pqpkT : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_144 pqpkT) dagT_17
abbrev dagT_146 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_141 pqpkT) (dagT_145 pqpkT)
abbrev dagT_147 (pqpkT salt2T pqm2T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_144 pqpkT) (dagT_123 pqpkT salt2T pqm2T)
abbrev dagT_148 (pqpkT salt2T pqm2T : DY.Bytes) : DY.Bytes := DY.Trunc.trunc8 (dagT_147 pqpkT salt2T pqm2T)
abbrev dagT_149 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_21 salt1T) (dagT_112 pqpkT)
abbrev dagT_150 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_149 pqpkT salt1T) dagT_15
abbrev dagT_151 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_150 pqpkT salt1T) dagT_16
abbrev dagT_152 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_149 pqpkT salt1T) (dagT_151 pqpkT salt1T)
abbrev dagT_153 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_152 pqpkT salt1T) dagT_17
abbrev dagT_154 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_149 pqpkT salt1T) (dagT_153 pqpkT salt1T)
abbrev dagT_155 (pqpkT salt1T salt2T pqm2T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_152 pqpkT salt1T) (dagT_123 pqpkT salt2T pqm2T)
abbrev dagT_156 (pqpkT salt1T salt2T pqm2T : DY.Bytes) : DY.Bytes := DY.Trunc.trunc8 (dagT_155 pqpkT salt1T salt2T pqm2T)
abbrev dagT_157 (pqpkT salt1T pqm1T : DY.Bytes) : DY.Bytes := DY.Concat.concat dagT_28 (dagT_106 pqpkT salt1T pqm1T)
abbrev dagT_158 (pqpkT salt1T pqm1T : DY.Bytes) : DY.Bytes := DY.Concat.concat dagT_31 (dagT_157 pqpkT salt1T pqm1T)
abbrev dagT_159 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract dagT_7 (dagT_139 pqpkT)
abbrev dagT_160 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_159 pqpkT) dagT_15
abbrev dagT_161 (pqpkT : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_160 pqpkT) dagT_16
abbrev dagT_162 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_159 pqpkT) (dagT_161 pqpkT)
abbrev dagT_163 (pqpkT : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_162 pqpkT) dagT_17
abbrev dagT_164 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_159 pqpkT) (dagT_163 pqpkT)
abbrev dagT_165 (pqpkT salt1T pqm1T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_162 pqpkT) (dagT_158 pqpkT salt1T pqm1T)
abbrev dagT_166 (pqpkT salt1T pqm1T : DY.Bytes) : DY.Bytes := DY.Trunc.trunc8 (dagT_165 pqpkT salt1T pqm1T)
abbrev dagT_167 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_21 salt1T) (dagT_139 pqpkT)
abbrev dagT_168 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_167 pqpkT salt1T) dagT_15
abbrev dagT_169 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_168 pqpkT salt1T) dagT_16
abbrev dagT_170 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_167 pqpkT salt1T) (dagT_169 pqpkT salt1T)
abbrev dagT_171 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_170 pqpkT salt1T) dagT_17
abbrev dagT_172 (pqpkT salt1T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_167 pqpkT salt1T) (dagT_171 pqpkT salt1T)
abbrev dagT_173 (pqpkT salt1T pqm1T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_170 pqpkT salt1T) (dagT_158 pqpkT salt1T pqm1T)
abbrev dagT_174 (pqpkT salt1T pqm1T : DY.Bytes) : DY.Bytes := DY.Trunc.trunc8 (dagT_173 pqpkT salt1T pqm1T)
abbrev dagT_175 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_23 salt2T) (dagT_139 pqpkT)
abbrev dagT_176 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_175 pqpkT salt2T) dagT_15
abbrev dagT_177 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_176 pqpkT salt2T) dagT_16
abbrev dagT_178 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_175 pqpkT salt2T) (dagT_177 pqpkT salt2T)
abbrev dagT_179 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_178 pqpkT salt2T) dagT_17
abbrev dagT_180 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_175 pqpkT salt2T) (dagT_179 pqpkT salt2T)
abbrev dagT_181 (pqpkT salt1T pqm1T salt2T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_178 pqpkT salt2T) (dagT_158 pqpkT salt1T pqm1T)
abbrev dagT_182 (pqpkT salt1T pqm1T salt2T : DY.Bytes) : DY.Bytes := DY.Trunc.trunc8 (dagT_181 pqpkT salt1T pqm1T salt2T)
abbrev dagT_183 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract dagT_7 (dagT_97 pqpkT)
abbrev dagT_184 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_183 pqpkT) dagT_15
abbrev dagT_185 (pqpkT : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_184 pqpkT) dagT_16
abbrev dagT_186 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_183 pqpkT) (dagT_185 pqpkT)
abbrev dagT_187 (pqpkT : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_186 pqpkT) dagT_17
abbrev dagT_188 (pqpkT : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_183 pqpkT) (dagT_187 pqpkT)
abbrev dagT_189 (pqpkT salt1T pqm1T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_186 pqpkT) (dagT_108 pqpkT salt1T pqm1T)
abbrev dagT_190 (pqpkT salt1T pqm1T : DY.Bytes) : DY.Bytes := DY.Trunc.trunc8 (dagT_189 pqpkT salt1T pqm1T)
abbrev dagT_191 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_23 salt2T) (dagT_97 pqpkT)
abbrev dagT_192 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_191 pqpkT salt2T) dagT_15
abbrev dagT_193 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_192 pqpkT salt2T) dagT_16
abbrev dagT_194 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_191 pqpkT salt2T) (dagT_193 pqpkT salt2T)
abbrev dagT_195 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.Concat.concat (dagT_194 pqpkT salt2T) dagT_17
abbrev dagT_196 (pqpkT salt2T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_191 pqpkT salt2T) (dagT_195 pqpkT salt2T)
abbrev dagT_197 (pqpkT salt1T pqm1T salt2T : DY.Bytes) : DY.Bytes := DY.KdfExtract.kdfExtract (dagT_194 pqpkT salt2T) (dagT_108 pqpkT salt1T pqm1T)
abbrev dagT_198 (pqpkT salt1T pqm1T salt2T : DY.Bytes) : DY.Bytes := DY.Trunc.trunc8 (dagT_197 pqpkT salt1T pqm1T salt2T)

end Step2DagWalk

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
