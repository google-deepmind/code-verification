/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Synthetic.Bug08.Witness
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsI0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.TraceEvents -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace -- proof-setup: allow-public-import

/-!
# Call, Input, and Outcome Definitions for `EvictedChainSkippedKeyCli`

Defines `evSetup`, `evBundle`, `evAliceBaseFiles`, `evBobBaseFiles`, all 25 CLI calls
(`evCall0..24`), their concrete `Inputs` (`evInp0..24`), and their `Outcome`s (`evOut0..24`).
Kept independent of `RealGuardCore` so `FilesEq0..4` can verify `evInp*_eq` and `evC*Out_eq`
before the real-hook guard modules finish compiling.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceCalls

open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure SignedPreKeyRecordStructure
)
open CryptoVerification.SignalSession (
  Inputs Outcome PublicBundle addressFile bundleDir filesOf identityFile identityKeyPairFile
  le32 partyDirs registrationIdFile
)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (clamp ecKey kyberKey)
open DY.Libsignal.Composed.Refinement.Cli (CliCall aliceUuid bobUuid)
open Symbolic.BugInjection (PQXDHSpqrSetup)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace (
  scrubList textBytesFast
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0 (evictedLookupPub)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents (
  coins0Bytes coins1Bytes coins2Bytes coins3Bytes coins4Bytes coins5Bytes coins6Bytes coins7Bytes
  coins8Bytes coins9Bytes coins10Bytes coins11Bytes coins12Bytes coins13Bytes coins14Bytes
  coins15Bytes coins16Bytes coins17Bytes coins18Bytes coins19Bytes coins20Bytes coins21Bytes
  coins22Bytes coins23Bytes coins24Bytes
  out1Bytes out2Bytes out4Bytes out6Bytes out8Bytes out10Bytes out12Bytes out14Bytes out16Bytes
  out18Bytes out20Bytes out22Bytes
  pt1Bytes pt2Bytes pt4Bytes pt6Bytes pt8Bytes pt10Bytes pt12Bytes pt14Bytes pt16Bytes pt18Bytes
  pt20Bytes pt22Bytes
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

@[expose] def evSetup : PQXDHSpqrSetup :=
  Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli.setup

@[expose] def evC0Coins : HwBytes := coins0Bytes

@[expose] def evC1Pt : HwBytes := pt1Bytes
@[expose] def evC1Coins : HwBytes := coins1Bytes
@[expose] def evC1Out : HwBytes := out1Bytes

@[expose] def evC2Pt : HwBytes := pt2Bytes
@[expose] def evC2Coins : HwBytes := coins2Bytes
@[expose] def evC2Out : HwBytes := out2Bytes

@[expose] def evC3Msg : HwBytes := out2Bytes
@[expose] def evC3Coins : HwBytes := coins3Bytes
@[expose] def evC3Out : HwBytes := pt2Bytes

@[expose] def evC4Pt : HwBytes := pt4Bytes
@[expose] def evC4Coins : HwBytes := coins4Bytes
@[expose] def evC4Out : HwBytes := out4Bytes

@[expose] def evC5Msg : HwBytes := out4Bytes
@[expose] def evC5Coins : HwBytes := coins5Bytes
@[expose] def evC5Out : HwBytes := pt4Bytes

@[expose] def evC6Pt : HwBytes := pt6Bytes
@[expose] def evC6Coins : HwBytes := coins6Bytes
@[expose] def evC6Out : HwBytes := out6Bytes

@[expose] def evC7Msg : HwBytes := out6Bytes
@[expose] def evC7Coins : HwBytes := coins7Bytes
@[expose] def evC7Out : HwBytes := pt6Bytes

@[expose] def evC8Pt : HwBytes := pt8Bytes
@[expose] def evC8Coins : HwBytes := coins8Bytes
@[expose] def evC8Out : HwBytes := out8Bytes

@[expose] def evC9Msg : HwBytes := out8Bytes
@[expose] def evC9Coins : HwBytes := coins9Bytes
@[expose] def evC9Out : HwBytes := pt8Bytes

@[expose] def evC10Pt : HwBytes := pt10Bytes
@[expose] def evC10Coins : HwBytes := coins10Bytes
@[expose] def evC10Out : HwBytes := out10Bytes

@[expose] def evC11Msg : HwBytes := out10Bytes
@[expose] def evC11Coins : HwBytes := coins11Bytes
@[expose] def evC11Out : HwBytes := pt10Bytes

@[expose] def evC12Pt : HwBytes := pt12Bytes
@[expose] def evC12Coins : HwBytes := coins12Bytes
@[expose] def evC12Out : HwBytes := out12Bytes

@[expose] def evC13Msg : HwBytes := out12Bytes
@[expose] def evC13Coins : HwBytes := coins13Bytes
@[expose] def evC13Out : HwBytes := pt12Bytes

@[expose] def evC14Pt : HwBytes := pt14Bytes
@[expose] def evC14Coins : HwBytes := coins14Bytes
@[expose] def evC14Out : HwBytes := out14Bytes

@[expose] def evC15Msg : HwBytes := out14Bytes
@[expose] def evC15Coins : HwBytes := coins15Bytes
@[expose] def evC15Out : HwBytes := pt14Bytes

@[expose] def evC16Pt : HwBytes := pt16Bytes
@[expose] def evC16Coins : HwBytes := coins16Bytes
@[expose] def evC16Out : HwBytes := out16Bytes

@[expose] def evC17Msg : HwBytes := out16Bytes
@[expose] def evC17Coins : HwBytes := coins17Bytes
@[expose] def evC17Out : HwBytes := pt16Bytes

@[expose] def evC18Pt : HwBytes := pt18Bytes
@[expose] def evC18Coins : HwBytes := coins18Bytes
@[expose] def evC18Out : HwBytes := out18Bytes

@[expose] def evC19Msg : HwBytes := out18Bytes
@[expose] def evC19Coins : HwBytes := coins19Bytes
@[expose] def evC19Out : HwBytes := pt18Bytes

@[expose] def evC20Pt : HwBytes := pt20Bytes
@[expose] def evC20Coins : HwBytes := coins20Bytes
@[expose] def evC20Out : HwBytes := out20Bytes

@[expose] def evC21Msg : HwBytes := out20Bytes
@[expose] def evC21Coins : HwBytes := coins21Bytes
@[expose] def evC21Out : HwBytes := pt20Bytes

@[expose] def evC22Pt : HwBytes := pt22Bytes
@[expose] def evC22Coins : HwBytes := coins22Bytes
@[expose] def evC22Out : HwBytes := out22Bytes

@[expose] def evC23Msg : HwBytes := out22Bytes
@[expose] def evC23Coins : HwBytes := coins23Bytes
@[expose] def evC23Out : HwBytes := pt22Bytes

@[expose] def evC24Msg : HwBytes := out1Bytes
@[expose] def evC24Coins : HwBytes := coins24Bytes
@[expose] def evC24Out : HwBytes := pt1Bytes

@[expose] def evBundle (w : PQXDHSpqrSetup) : PublicBundle where
  registrationId := w.regIdB
  identityKey := ecKey (evictedLookupPub (clamp w.bobId))
  signedId := w.spkId
  signedKey := ecKey (evictedLookupPub (clamp w.spk))
  signedSig := w.spkSig
  kyberId := w.kpkId
  kyberKey := kyberKey w.kyberPk
  kyberSig := w.kyberPkSig
  oneTime := none

@[expose] def evAliceBaseFiles (w : PQXDHSpqrSetup) : List (String × HwBytes) :=
  [(addressFile, textBytesFast "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"),
   (identityKeyPairFile,
     IdentityKeyPairStructure.encode
       ⟨ecKey (evictedLookupPub (clamp w.aliceId)), w.aliceId⟩),
   (registrationIdFile, le32 w.regIdA),
   (identityFile bobUuid, ecKey (evictedLookupPub (clamp w.bobId)))]

@[expose] def evBobBaseFiles (w : PQXDHSpqrSetup) : List (String × HwBytes) :=
  [(addressFile, textBytesFast "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"),
   (identityKeyPairFile,
     IdentityKeyPairStructure.encode
       ⟨ecKey (evictedLookupPub (clamp w.bobId)), w.bobId⟩),
   (registrationIdFile, le32 w.regIdB),
   (identityFile aliceUuid, ecKey (evictedLookupPub (clamp w.aliceId))),
   ("signed-pre-keys/7", SignedPreKeyRecordStructure.encode
     ⟨w.spkId, ecKey (evictedLookupPub (clamp w.spk)), w.spk, w.spkSig, 0⟩),
   ("last-resort-kyber-pre-keys/9", SignedPreKeyRecordStructure.encode
     ⟨w.kpkId, kyberKey w.kyberPk, kyberKey (w.kyberSec.drop 1), w.kyberPkSig, 0⟩),
   ("last-resort-kyber-pre-keys/9.base-keys", [])]

@[expose] def evCall0 : CliCall where
  party := "alice"
  cmd := .init ⟨bobUuid, 1⟩ bundleDir
  bundle := (evBundle evSetup).files bundleDir
  stdin := []
  coins := evC0Coins

@[expose] def evCall1 : CliCall where
  party := "alice"
  cmd := .send ⟨bobUuid, 1⟩
  bundle := []
  stdin := evC1Pt
  coins := evC1Coins

@[expose] def evCall2 : CliCall where
  party := "alice"
  cmd := .send ⟨bobUuid, 1⟩
  bundle := []
  stdin := evC2Pt
  coins := evC2Coins

@[expose] def evCall3 : CliCall where
  party := "bob"
  cmd := .recv ⟨aliceUuid, 1⟩
  bundle := []
  stdin := evC3Msg
  coins := evC3Coins

@[expose] def evCall4 : CliCall where
  party := "bob"
  cmd := .send ⟨aliceUuid, 1⟩
  bundle := []
  stdin := evC4Pt
  coins := evC4Coins

@[expose] def evCall5 : CliCall where
  party := "alice"
  cmd := .recv ⟨bobUuid, 1⟩
  bundle := []
  stdin := evC5Msg
  coins := evC5Coins

@[expose] def evCall6 : CliCall where
  party := "alice"
  cmd := .send ⟨bobUuid, 1⟩
  bundle := []
  stdin := evC6Pt
  coins := evC6Coins

@[expose] def evCall7 : CliCall where
  party := "bob"
  cmd := .recv ⟨aliceUuid, 1⟩
  bundle := []
  stdin := evC7Msg
  coins := evC7Coins

@[expose] def evCall8 : CliCall where
  party := "bob"
  cmd := .send ⟨aliceUuid, 1⟩
  bundle := []
  stdin := evC8Pt
  coins := evC8Coins

@[expose] def evCall9 : CliCall where
  party := "alice"
  cmd := .recv ⟨bobUuid, 1⟩
  bundle := []
  stdin := evC9Msg
  coins := evC9Coins

@[expose] def evCall10 : CliCall where
  party := "alice"
  cmd := .send ⟨bobUuid, 1⟩
  bundle := []
  stdin := evC10Pt
  coins := evC10Coins

@[expose] def evCall11 : CliCall where
  party := "bob"
  cmd := .recv ⟨aliceUuid, 1⟩
  bundle := []
  stdin := evC11Msg
  coins := evC11Coins

@[expose] def evCall12 : CliCall where
  party := "bob"
  cmd := .send ⟨aliceUuid, 1⟩
  bundle := []
  stdin := evC12Pt
  coins := evC12Coins

@[expose] def evCall13 : CliCall where
  party := "alice"
  cmd := .recv ⟨bobUuid, 1⟩
  bundle := []
  stdin := evC13Msg
  coins := evC13Coins

@[expose] def evCall14 : CliCall where
  party := "alice"
  cmd := .send ⟨bobUuid, 1⟩
  bundle := []
  stdin := evC14Pt
  coins := evC14Coins

@[expose] def evCall15 : CliCall where
  party := "bob"
  cmd := .recv ⟨aliceUuid, 1⟩
  bundle := []
  stdin := evC15Msg
  coins := evC15Coins

@[expose] def evCall16 : CliCall where
  party := "bob"
  cmd := .send ⟨aliceUuid, 1⟩
  bundle := []
  stdin := evC16Pt
  coins := evC16Coins

@[expose] def evCall17 : CliCall where
  party := "alice"
  cmd := .recv ⟨bobUuid, 1⟩
  bundle := []
  stdin := evC17Msg
  coins := evC17Coins

@[expose] def evCall18 : CliCall where
  party := "alice"
  cmd := .send ⟨bobUuid, 1⟩
  bundle := []
  stdin := evC18Pt
  coins := evC18Coins

@[expose] def evCall19 : CliCall where
  party := "bob"
  cmd := .recv ⟨aliceUuid, 1⟩
  bundle := []
  stdin := evC19Msg
  coins := evC19Coins

@[expose] def evCall20 : CliCall where
  party := "bob"
  cmd := .send ⟨aliceUuid, 1⟩
  bundle := []
  stdin := evC20Pt
  coins := evC20Coins

@[expose] def evCall21 : CliCall where
  party := "alice"
  cmd := .recv ⟨bobUuid, 1⟩
  bundle := []
  stdin := evC21Msg
  coins := evC21Coins

@[expose] def evCall22 : CliCall where
  party := "alice"
  cmd := .send ⟨bobUuid, 1⟩
  bundle := []
  stdin := evC22Pt
  coins := evC22Coins

@[expose] def evCall23 : CliCall where
  party := "bob"
  cmd := .recv ⟨aliceUuid, 1⟩
  bundle := []
  stdin := evC23Msg
  coins := evC23Coins

@[expose] def evCall24 : CliCall where
  party := "bob"
  cmd := .recv ⟨aliceUuid, 1⟩
  bundle := []
  stdin := evC24Msg
  coins := evC24Coins

@[expose] def evInp0 : Inputs where
  argv := ["init", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", bundleDir]
  dirs := partyDirs ++ [bundleDir]
  files := evAliceBaseFiles evSetup ++ evCall0.extra
  stdin := []

@[expose] def evInp1 (files0 : List (String × HwBytes)) : Inputs where
  argv := ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files0 ++ evCall1.extra
  stdin := evC1Pt

@[expose] def evInp2 (files1 : List (String × HwBytes)) : Inputs where
  argv := ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files1 ++ evCall2.extra
  stdin := evC2Pt

@[expose] def evInp3 : Inputs where
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := evBobBaseFiles evSetup ++ evCall3.extra
  stdin := evC3Msg

@[expose] def evInp4 (files3 : List (String × HwBytes)) : Inputs where
  argv := ["send", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files3 ++ evCall4.extra
  stdin := evC4Pt

@[expose] def evInp5 (files2 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files2 ++ evCall5.extra
  stdin := evC5Msg

@[expose] def evInp6 (files5 : List (String × HwBytes)) : Inputs where
  argv := ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files5 ++ evCall6.extra
  stdin := evC6Pt

@[expose] def evInp7 (files4 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files4 ++ evCall7.extra
  stdin := evC7Msg

@[expose] def evInp8 (files7 : List (String × HwBytes)) : Inputs where
  argv := ["send", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files7 ++ evCall8.extra
  stdin := evC8Pt

@[expose] def evInp9 (files6 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files6 ++ evCall9.extra
  stdin := evC9Msg

@[expose] def evInp10 (files9 : List (String × HwBytes)) : Inputs where
  argv := ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files9 ++ evCall10.extra
  stdin := evC10Pt

@[expose] def evInp11 (files8 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files8 ++ evCall11.extra
  stdin := evC11Msg

@[expose] def evInp12 (files11 : List (String × HwBytes)) : Inputs where
  argv := ["send", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files11 ++ evCall12.extra
  stdin := evC12Pt

@[expose] def evInp13 (files10 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files10 ++ evCall13.extra
  stdin := evC13Msg

@[expose] def evInp14 (files13 : List (String × HwBytes)) : Inputs where
  argv := ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files13 ++ evCall14.extra
  stdin := evC14Pt

@[expose] def evInp15 (files12 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files12 ++ evCall15.extra
  stdin := evC15Msg

@[expose] def evInp16 (files15 : List (String × HwBytes)) : Inputs where
  argv := ["send", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files15 ++ evCall16.extra
  stdin := evC16Pt

@[expose] def evInp17 (files14 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files14 ++ evCall17.extra
  stdin := evC17Msg

@[expose] def evInp18 (files17 : List (String × HwBytes)) : Inputs where
  argv := ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files17 ++ evCall18.extra
  stdin := evC18Pt

@[expose] def evInp19 (files16 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files16 ++ evCall19.extra
  stdin := evC19Msg

@[expose] def evInp20 (files19 : List (String × HwBytes)) : Inputs where
  argv := ["send", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files19 ++ evCall20.extra
  stdin := evC20Pt

@[expose] def evInp21 (files18 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files18 ++ evCall21.extra
  stdin := evC21Msg

@[expose] def evInp22 (files21 : List (String × HwBytes)) : Inputs where
  argv := ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files21 ++ evCall22.extra
  stdin := evC22Pt

@[expose] def evInp23 (files20 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files20 ++ evCall23.extra
  stdin := evC23Msg

@[expose] def evInp24 (files23 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files23 ++ evCall24.extra
  stdin := evC24Msg

@[expose] def evOut0 (files0 : List (String × HwBytes)) : Outcome := .exited 0 [] (filesOf files0)
@[expose] def evOut1 (files1 : List (String × HwBytes)) : Outcome := .exited 0 evC1Out (filesOf files1)
@[expose] def evOut2 (files2 : List (String × HwBytes)) : Outcome := .exited 0 evC2Out (filesOf files2)
@[expose] def evOut3 (files3 : List (String × HwBytes)) : Outcome := .exited 0 evC3Out (filesOf files3)
@[expose] def evOut4 (files4 : List (String × HwBytes)) : Outcome := .exited 0 evC4Out (filesOf files4)
@[expose] def evOut5 (files5 : List (String × HwBytes)) : Outcome := .exited 0 evC5Out (filesOf files5)
@[expose] def evOut6 (files6 : List (String × HwBytes)) : Outcome := .exited 0 evC6Out (filesOf files6)
@[expose] def evOut7 (files7 : List (String × HwBytes)) : Outcome := .exited 0 evC7Out (filesOf files7)
@[expose] def evOut8 (files8 : List (String × HwBytes)) : Outcome := .exited 0 evC8Out (filesOf files8)
@[expose] def evOut9 (files9 : List (String × HwBytes)) : Outcome := .exited 0 evC9Out (filesOf files9)
@[expose] def evOut10 (files10 : List (String × HwBytes)) : Outcome := .exited 0 evC10Out (filesOf files10)
@[expose] def evOut11 (files11 : List (String × HwBytes)) : Outcome := .exited 0 evC11Out (filesOf files11)
@[expose] def evOut12 (files12 : List (String × HwBytes)) : Outcome := .exited 0 evC12Out (filesOf files12)
@[expose] def evOut13 (files13 : List (String × HwBytes)) : Outcome := .exited 0 evC13Out (filesOf files13)
@[expose] def evOut14 (files14 : List (String × HwBytes)) : Outcome := .exited 0 evC14Out (filesOf files14)
@[expose] def evOut15 (files15 : List (String × HwBytes)) : Outcome := .exited 0 evC15Out (filesOf files15)
@[expose] def evOut16 (files16 : List (String × HwBytes)) : Outcome := .exited 0 evC16Out (filesOf files16)
@[expose] def evOut17 (files17 : List (String × HwBytes)) : Outcome := .exited 0 evC17Out (filesOf files17)
@[expose] def evOut18 (files18 : List (String × HwBytes)) : Outcome := .exited 0 evC18Out (filesOf files18)
@[expose] def evOut19 (files19 : List (String × HwBytes)) : Outcome := .exited 0 evC19Out (filesOf files19)
@[expose] def evOut20 (files20 : List (String × HwBytes)) : Outcome := .exited 0 evC20Out (filesOf files20)
@[expose] def evOut21 (files21 : List (String × HwBytes)) : Outcome := .exited 0 evC21Out (filesOf files21)
@[expose] def evOut22 (files22 : List (String × HwBytes)) : Outcome := .exited 0 evC22Out (filesOf files22)
@[expose] def evOut23 (files23 : List (String × HwBytes)) : Outcome := .exited 0 evC23Out (filesOf files23)
@[expose] def evOut24 (files24 : List (String × HwBytes)) : Outcome := .exited 0 evC24Out (filesOf files24)

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceCalls
