/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Synthetic.Bug15.Witness
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.ImplTrace

/-!
# Direct-ELF 6-Call CLI Implementation Trace Data for `SkippedKeyReplayCli`

Shared call inputs, expected outcomes, concrete post-Call-3 Bob state (`skrBob3Files`), and
`ValidStepFiles` predicate consumed by `ImplTraceReal` and `Disproofs.Impl.SkippedKeyReplay`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ImplTrace

open CryptoGames.LibsignalSession (SessionState)
open CryptoVerification.E2E (RecordExtras responderRecordExtras)
open CryptoVerification.SignalSession (Inputs Outcome PqParty filesOf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed.Refinement.Cli (CliCall aliceUuid)
open Symbolic.BugInjection (PQXDHSpqrSetup)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.ImplTrace
  (FileList c1Out c2Out hasNonEmptySession mkInpArgv pt1 pt3Out sameEvalFileList scrubList
   validFileList wsAlice1Files wsAlice2Files wsAliceSessPath wsBob0 wsCall0 wsCall1 wsCall2 wsCall3
   wsCompP0 wsInp0 wsInp1 wsInp2 wsInp3 wsMsg3 wsOut0 wsOut1 wsOut2 wsOut3)

public section

set_option autoImplicit false

abbrev skrSetup : PQXDHSpqrSetup :=
  Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli.setup

abbrev skrTrace : List CliEvent :=
  Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli.trace

abbrev skrC1Out : HwBytes := c1Out
abbrev skrC2Out : HwBytes := c2Out
abbrev skrPt3Out : HwBytes := pt3Out
abbrev skrPt4Out : HwBytes := pt1
abbrev skrPt5Out : HwBytes := pt1

@[expose] def skrCoins4 : HwBytes :=
  [0x12#8, 0x96#8, 0x71#8, 0x5b#8, 0x07#8, 0xf2#8, 0x29#8, 0x5c#8,
   0xb6#8, 0x20#8, 0x53#8, 0xe3#8, 0xbf#8, 0x6d#8, 0xee#8, 0x62#8,
   0x7f#8, 0x02#8, 0x17#8, 0x9e#8, 0xe7#8, 0xf0#8, 0x0e#8, 0x5c#8,
   0x99#8, 0xfd#8, 0xfd#8, 0x96#8, 0x02#8, 0xe6#8, 0x62#8, 0x7f#8]

@[expose] def skrCoins5 : HwBytes :=
  [0x87#8, 0x5c#8, 0x64#8, 0x3f#8, 0x97#8, 0x6e#8, 0x46#8, 0xbd#8,
   0x03#8, 0x52#8, 0xb1#8, 0x0c#8, 0xcc#8, 0x9f#8, 0x5a#8, 0x87#8,
   0x94#8, 0xc7#8, 0x95#8, 0xe8#8, 0x46#8, 0xb5#8, 0x1e#8, 0xa2#8,
   0x02#8, 0x13#8, 0xb4#8, 0xdb#8, 0xc9#8, 0x34#8, 0x64#8, 0x96#8]

@[expose] def skrCall0 : CliCall := wsCall0
@[expose] def skrCall1 : CliCall := wsCall1
@[expose] def skrCall2 : CliCall := wsCall2
@[expose] def skrCall3 : CliCall := wsCall3
@[expose] def skrCall4 : CliCall :=
  { party := "bob", cmd := .recv ⟨aliceUuid, 1⟩, bundle := [], stdin := c1Out, coins := skrCoins4 }
@[expose] def skrCall5 : CliCall :=
  { party := "bob", cmd := .recv ⟨aliceUuid, 1⟩, bundle := [], stdin := c1Out, coins := skrCoins5 }

@[expose] def skrInp0 : Inputs := wsInp0
@[expose] def skrInp1 (files0 : FileList) : Inputs := wsInp1 files0
@[expose] def skrInp2 (files1 : FileList) : Inputs := wsInp2 files1
@[expose] def skrInp3 : Inputs := wsInp3
@[expose] def skrInp4 (files3 : FileList) : Inputs :=
  mkInpArgv ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"] skrCall4 (scrubList files3)
@[expose] def skrInp5 (files4 : FileList) : Inputs :=
  mkInpArgv ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"] skrCall5 (scrubList files4)

@[expose] def skrOut0 (files0 : FileList) : Outcome := wsOut0 files0
@[expose] def skrOut1 (files1 : FileList) : Outcome := wsOut1 files1
@[expose] def skrOut2 (files2 : FileList) : Outcome := wsOut2 files2
@[expose] def skrOut3 (files3 : FileList) : Outcome := wsOut3 files3
@[expose] def skrOut4 (files4 : FileList) : Outcome := .exited 0 skrPt4Out (filesOf files4)
@[expose] def skrOut5 (files5 : FileList) : Outcome := .exited 0 skrPt5Out (filesOf files5)

/-- Concrete literal post-Call-3 Bob session state (avoids re-evaluating ML-KEM-1024 decapsulation
during kernel reduction). -/
@[expose] def ws3StLit : SessionState HwBytes where
  sessionVersion := 0x00000004#32
  localIdentity := ⟨⟨⟨[247#8, 109#8, 80#8, 243#8, 118#8, 136#8, 44#8, 111#8, 251#8, 173#8, 206#8, 88#8,
                       76#8, 36#8, 40#8, 170#8, 130#8, 232#8, 133#8, 229#8, 21#8, 181#8, 50#8, 192#8,
                       176#8, 72#8, 3#8, 255#8, 139#8, 172#8, 127#8, 98#8], rfl⟩⟩⟩
  remoteIdentity := some ⟨⟨⟨[90#8, 247#8, 121#8, 180#8, 152#8, 213#8, 132#8, 49#8, 81#8, 244#8, 57#8, 203#8,
                             137#8, 239#8, 255#8, 62#8, 189#8, 99#8, 243#8, 76#8, 184#8, 253#8, 158#8, 215#8,
                             86#8, 105#8, 159#8, 101#8, 45#8, 67#8, 1#8, 60#8], rfl⟩⟩⟩
  rootKey := 90265444911378510547528097673378290714564695771321854611860089182120213587632#256
  previousCounter := 0x00000000#32
  senderChain := some
    { ratchetKey :=
        { publicKey := ⟨⟨[69#8, 104#8, 127#8, 247#8, 36#8, 72#8, 81#8, 141#8, 0#8, 214#8, 9#8, 16#8,
                          55#8, 63#8, 33#8, 171#8, 71#8, 21#8, 176#8, 110#8, 239#8, 125#8, 152#8, 142#8,
                          254#8, 124#8, 53#8, 156#8, 235#8, 110#8, 40#8, 114#8], rfl⟩⟩
          privateKey := ⟨⟨[176#8, 248#8, 4#8, 5#8, 227#8, 12#8, 254#8, 210#8, 4#8, 207#8, 221#8, 86#8,
                           244#8, 39#8, 146#8, 198#8, 118#8, 79#8, 111#8, 72#8, 97#8, 217#8, 212#8, 1#8,
                           123#8, 204#8, 87#8, 62#8, 31#8, 96#8, 100#8, 98#8], rfl⟩⟩ }
      chainKey := ⟨54891226312624102466657904800591340997754869280778314752579137433788187066781#256,
                   0x00000000#32⟩ }
  receiverChains :=
    [{ senderRatchetKey := ⟨⟨[39#8, 22#8, 93#8, 235#8, 114#8, 149#8, 99#8, 173#8, 141#8, 145#8, 17#8, 116#8,
                              157#8, 239#8, 24#8, 140#8, 239#8, 44#8, 22#8, 143#8, 245#8, 111#8, 190#8, 138#8,
                              74#8, 205#8, 62#8, 19#8, 240#8, 32#8, 224#8, 74#8], rfl⟩⟩
       chainKey := some ⟨11756124284552480753951225361797232659349181918850522547001757626896981495613#256,
                         0x00000002#32⟩
       messageKeys :=
         [{ seed := [4#8, 203#8, 254#8, 54#8, 73#8, 217#8, 159#8, 193#8, 146#8, 145#8, 252#8, 147#8,
                     156#8, 53#8, 91#8, 79#8, 17#8, 198#8, 25#8, 78#8, 146#8, 110#8, 58#8, 222#8,
                     88#8, 95#8, 50#8, 215#8, 56#8, 70#8, 102#8, 27#8]
            counter := 0x00000000#32 }] }]
  pendingPreKey := false
  pqRatchetState :=
    [18#8, 152#8, 1#8, 8#8, 1#8, 26#8, 112#8, 10#8, 34#8, 18#8, 32#8, 111#8, 88#8, 59#8, 227#8, 187#8,
     92#8, 237#8, 117#8, 26#8, 196#8, 74#8, 69#8, 225#8, 208#8, 182#8, 58#8, 113#8, 86#8, 169#8, 224#8, 136#8,
     18#8, 82#8, 124#8, 100#8, 151#8, 58#8, 138#8, 25#8, 208#8, 198#8, 155#8, 18#8, 74#8, 8#8, 2#8, 18#8,
     32#8, 70#8, 44#8, 222#8, 228#8, 102#8, 190#8, 85#8, 246#8, 11#8, 141#8, 42#8, 1#8, 254#8, 14#8, 11#8,
     53#8, 198#8, 184#8, 146#8, 198#8, 110#8, 81#8, 84#8, 236#8, 184#8, 144#8, 11#8, 44#8, 132#8, 253#8, 68#8,
     182#8, 26#8, 36#8, 0#8, 0#8, 0#8, 1#8, 117#8, 101#8, 207#8, 237#8, 172#8, 88#8, 7#8, 20#8,
     94#8, 126#8, 243#8, 182#8, 84#8, 254#8, 20#8, 66#8, 172#8, 96#8, 97#8, 156#8, 179#8, 198#8, 46#8, 30#8,
     247#8, 246#8, 247#8, 198#8, 68#8, 58#8, 11#8, 138#8, 34#8, 32#8, 19#8, 146#8, 171#8, 6#8, 181#8, 152#8,
     197#8, 112#8, 10#8, 95#8, 227#8, 190#8, 207#8, 197#8, 101#8, 133#8, 149#8, 219#8, 174#8, 112#8, 236#8, 159#8,
     142#8, 72#8, 206#8, 173#8, 182#8, 89#8, 201#8, 123#8, 87#8, 190#8, 50#8, 0#8, 26#8, 179#8, 1#8, 50#8,
     176#8, 1#8, 10#8, 72#8, 8#8, 1#8, 18#8, 68#8, 10#8, 32#8, 141#8, 249#8, 166#8, 198#8, 18#8, 219#8,
     225#8, 73#8, 65#8, 187#8, 13#8, 210#8, 1#8, 106#8, 147#8, 143#8, 206#8, 89#8, 98#8, 65#8, 199#8, 214#8,
     3#8, 120#8, 30#8, 80#8, 204#8, 198#8, 102#8, 93#8, 202#8, 180#8, 18#8, 32#8, 251#8, 59#8, 179#8, 17#8,
     39#8, 49#8, 58#8, 95#8, 59#8, 35#8, 75#8, 78#8, 161#8, 39#8, 55#8, 13#8, 12#8, 149#8, 52#8, 57#8,
     215#8, 71#8, 34#8, 47#8, 188#8, 216#8, 120#8, 204#8, 249#8, 49#8, 149#8, 218#8, 18#8, 100#8, 8#8, 48#8,
     16#8, 16#8, 26#8, 4#8, 0#8, 1#8, 134#8, 2#8, 26#8, 4#8, 0#8, 1#8, 229#8, 196#8, 26#8, 4#8,
     0#8, 1#8, 180#8, 8#8, 26#8, 4#8, 0#8, 1#8, 85#8, 75#8, 26#8, 4#8, 0#8, 1#8, 7#8, 199#8,
     26#8, 4#8, 0#8, 1#8, 211#8, 88#8, 26#8, 4#8, 0#8, 1#8, 251#8, 13#8, 26#8, 4#8, 0#8, 1#8,
     6#8, 34#8, 26#8, 4#8, 0#8, 1#8, 87#8, 141#8, 26#8, 4#8, 0#8, 1#8, 251#8, 149#8, 26#8, 4#8,
     0#8, 1#8, 214#8, 175#8, 26#8, 4#8, 0#8, 1#8, 194#8, 169#8, 26#8, 4#8, 0#8, 1#8, 223#8, 90#8,
     26#8, 4#8, 0#8, 1#8, 172#8, 8#8, 26#8, 4#8, 0#8, 1#8, 55#8, 165#8, 26#8, 4#8, 0#8, 1#8,
     223#8, 197#8]

@[expose] def skrBob3X : RecordExtras := responderRecordExtras wsBob0.me wsMsg3

@[expose] def skrBob3 : PqParty :=
  match CryptoVerification.SignalSession.markKyberUsed wsBob0 wsMsg3 with
  | some st1 =>
    { CryptoVerification.SignalSession.removeOpk st1 wsMsg3 with
      peerId := some ⟨⟨wsMsg3.idPub⟩⟩,
      session := some (skrBob3X, ⟨.B, ws3StLit, 1, [1]⟩) }
  | none => wsBob0

@[expose] def skrBob3Files : FileList :=
  Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.ImplTrace.encodeDirFast wsCompP0 skrBob3

@[expose] def sameStepDirs (f0 f1 f3 f4 : FileList) : Bool :=
  sameEvalFileList (scrubList f0) wsAlice1Files &&
  sameEvalFileList (scrubList f1) wsAlice2Files &&
  sameEvalFileList (scrubList f3) skrBob3Files &&
  sameEvalFileList (scrubList f4) skrBob3Files

@[expose] def ValidStepFiles (f0 f1 f2 f3 f4 f5 : FileList) : Bool :=
  validFileList f0 && validFileList f1 && validFileList f2 && validFileList f3 &&
  validFileList f4 && validFileList f5 &&
  hasNonEmptySession (scrubList f0) wsAliceSessPath &&
  hasNonEmptySession (scrubList f1) wsAliceSessPath &&
  sameStepDirs f0 f1 f3 f4

end

end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ImplTrace
