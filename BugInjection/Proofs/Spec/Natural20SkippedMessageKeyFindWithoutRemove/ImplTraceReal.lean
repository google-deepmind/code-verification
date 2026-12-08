/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.ImplTrace -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Natural20SkippedMessageKeyFindWithoutRemove.Defs -- proof-setup: allow-public-import
public import Symbolic.Specifications.Concrete.SessionRecordDecidable -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness

/-!
# Real-Primitive Direct-ELF 6-Call + 2-Leak CLI Implementation Trace Builder for `N20`

Reduces `(cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned setup) H trace` on any
`H : Arm64.Process.ElfImage` to the six direct-ELF `cliRunElf H addrs` call outcomes
(`n20Inp0..5` -> `n20Out0..5`) validated by `n20ValidStepFiles`, with zero
`RealHooksAgreeOnInput` obligations (`elfRel`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.ImplTraceReal

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64 (FsPath normalizePath)
open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession
  (Address CliElfAddrs Cmd Inputs Outcome PublicBundle baseKeysFile bundleDir cliRunElf
   filesOf lastResortKyberPreKeyFile sessionFile signedPreKeyFile stdioPaths)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Rust (decodeRecordBytes? decodeRecordBytes?_sound recordBytes)
open DY.Libsignal.Composed.Refinement
  (EligibleForSessionPromotion PqFromHonest ProtocolSetup ecKey kyberKey parsePreKeyWire
   preKeyWire pubBytes secretBytes sentBody setupPublic slice)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed BundleFilesFlat CliCall CliTraces CliTurn DirectorySnapshot
   ExternContractsHoldCli FilesBounded HonestBundleFiles InputsFor InvertsGuarded LeaksFrom
   PreKeyNoMatch RealPrimsMatch StdinBounded ValidCall addrOf aliceUuid bobPreKeyFiles bobUuid
   bundleBlob coinsLen commonFiles elfRel idSecret initDirs nameOf parseBundleFiles
   peerIdSecret peerNameOf peerOf realCliHooks regIdOf runEventOf runInput scrub sessionPathOf
   textBytes)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection (cliCompShapeReal hexBytes)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.ImplTrace
  (FileList ValidStepFiles c0InFast c3In cliDirPaths coins0 coins1 coins2 coins3 encodeDirFast
   evalFileList filesOf_eq_evalFileList foldStep hasNonEmptySession hexBytesChars
   hexBytes_eq_hexBytesChars invertsGuarded_of_noInverts isCliFilePath mkInpArgv mkTurn pt1 pt2
   rawExitOutAt rawRun0_coins_eq rawRun0_in_eq rawRun0_out_eq rawRun1_coins_eq rawRun1_in_eq
   rawRun1_out_eq rawRun2_coins_eq rawRun2_in_eq rawRun2_out_eq rawRun3_coins_eq rawRun3_in_eq
   rawRun3_out_eq rawRunAt s1 s2 sameEvalFileList scrubList scrubPred textBytesFast validFileList
   wsAlice1Files wsAlice2Files wsAlice5Files wsAliceBaseList wsAliceSessPath wsBob3 wsBob3Files
   wsBobBaseList wsBobSessPath wsBundle wsCall0 wsCall1 wsCall2 wsCall3 wsCompP0 wsInp0 wsInp1
   wsInp2 wsInp3 wsOut0 wsOut1 wsOut2 wsOut3 wsPub wsSetup)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned cliSetupMatchesRealPinned_of_plausible compRecordsReal
   compRecordsReal_opaque compRecordsReal_secrets)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (interp_x25519Pub_real x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
  (ev0 ev1 ev2 ev3 ev4 ev4_input_eq_fast)
open Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Defs
  (evStop leakSeed0 leakSpqr setup trace trace_eq)

private theorem foldStep_eq_none_of_not_match {l : FileList} {np : FsPath}
    (h : ∀ x ∈ l, (np == normalizePath x.1) = false) : l.foldl (foldStep np) none = none := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    rw [List.foldl_cons]; unfold foldStep; rw [h x (List.mem_cons_self ..)]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem validFileList_paths {l : FileList} (h : validFileList l = true) :
    l.all (fun x => isCliFilePath x.1) = true :=
  List.all_eq_true.mpr fun x hx => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h x hx)).1

private theorem validFileList_filter {l : FileList} (pred : (String × HwBytes) → Bool)
    (h : validFileList l = true) : validFileList (l.filter pred) = true :=
  List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (List.mem_of_mem_filter hx)

abbrev c1Out : HwBytes := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.ImplTrace.c1Out
abbrev c2Out : HwBytes := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.ImplTrace.c2Out
abbrev pt3Out : HwBytes := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.ImplTrace.pt3Out
abbrev pt4Out : HwBytes := pt1

abbrev n20Call0 : CliCall := wsCall0
abbrev n20Call1 : CliCall := wsCall1
abbrev n20Call2 : CliCall := wsCall2
abbrev n20Call3 : CliCall := wsCall3

abbrev n20Inp0 : Inputs := wsInp0
abbrev n20Inp1 : FileList → Inputs := wsInp1
abbrev n20Inp2 : FileList → Inputs := wsInp2
abbrev n20Inp3 : Inputs := wsInp3

abbrev n20Out0 : FileList → Outcome := wsOut0
abbrev n20Out1 : FileList → Outcome := wsOut1
abbrev n20Out2 : FileList → Outcome := wsOut2
abbrev n20Out3 : FileList → Outcome := wsOut3

@[expose] def coins4N20 : HwBytes :=
  [0x12#8, 0x96#8, 0x71#8, 0x5b#8, 0x07#8, 0xf2#8, 0x29#8, 0x5c#8, 0xb6#8, 0x20#8, 0x53#8, 0xe3#8, 0xbf#8, 0x6d#8, 0xee#8, 0x62#8,
   0x7f#8, 0x02#8, 0x17#8, 0x9e#8, 0xe7#8, 0xf0#8, 0x0e#8, 0x5c#8, 0x99#8, 0xfd#8, 0xfd#8, 0x96#8, 0x02#8, 0xe6#8, 0x62#8, 0x7f#8]

@[expose] def coins5N20 : HwBytes :=
  [0x87#8, 0x5c#8, 0x64#8, 0x3f#8, 0x97#8, 0x6e#8, 0x46#8, 0xbd#8, 0x03#8, 0x52#8, 0xb1#8, 0x0c#8, 0xcc#8, 0x9f#8, 0x5a#8, 0x87#8,
   0x94#8, 0xc7#8, 0x95#8, 0xe8#8, 0x46#8, 0xb5#8, 0x1e#8, 0xa2#8, 0x02#8, 0x13#8, 0xb4#8, 0xdb#8, 0xc9#8, 0x34#8, 0x64#8, 0x96#8]

@[expose] def leakSeed0Fast : HwBytes :=
  [0x04#8, 0xcb#8, 0xfe#8, 0x36#8, 0x49#8, 0xd9#8, 0x9f#8, 0xc1#8, 0x92#8, 0x91#8, 0xfc#8, 0x93#8, 0x9c#8, 0x35#8, 0x5b#8, 0x4f#8,
   0x11#8, 0xc6#8, 0x19#8, 0x4e#8, 0x92#8, 0x6e#8, 0x3a#8, 0xde#8, 0x58#8, 0x5f#8, 0x32#8, 0xd7#8, 0x38#8, 0x46#8, 0x66#8, 0x1b#8]

@[expose] def leakSpqrFast : HwBytes :=
  [0x12#8, 0x72#8, 0x08#8, 0x01#8, 0x1a#8, 0x4a#8, 0x0a#8, 0x22#8, 0x12#8, 0x20#8, 0x6f#8, 0x58#8, 0x3b#8, 0xe3#8, 0xbb#8, 0x5c#8,
   0xed#8, 0x75#8, 0x1a#8, 0xc4#8, 0x4a#8, 0x45#8, 0xe1#8, 0xd0#8, 0xb6#8, 0x3a#8, 0x71#8, 0x56#8, 0xa9#8, 0xe0#8, 0x88#8, 0x12#8,
   0x52#8, 0x7c#8, 0x64#8, 0x97#8, 0x3a#8, 0x8a#8, 0x19#8, 0xd0#8, 0xc6#8, 0x9b#8, 0x12#8, 0x24#8, 0x08#8, 0x02#8, 0x12#8, 0x20#8,
   0x46#8, 0x2c#8, 0xde#8, 0xe4#8, 0x66#8, 0xbe#8, 0x55#8, 0xf6#8, 0x0b#8, 0x8d#8, 0x2a#8, 0x01#8, 0xfe#8, 0x0e#8, 0x0b#8, 0x35#8,
   0xc6#8, 0xb8#8, 0x92#8, 0xc6#8, 0x6e#8, 0x51#8, 0x54#8, 0xec#8, 0xb8#8, 0x90#8, 0x0b#8, 0x2c#8, 0x84#8, 0xfd#8, 0x44#8, 0xb6#8,
   0x22#8, 0x20#8, 0x13#8, 0x92#8, 0xab#8, 0x06#8, 0xb5#8, 0x98#8, 0xc5#8, 0x70#8, 0x0a#8, 0x5f#8, 0xe3#8, 0xbe#8, 0xcf#8, 0xc5#8,
   0x65#8, 0x85#8, 0x95#8, 0xdb#8, 0xae#8, 0x70#8, 0xec#8, 0x9f#8, 0x8e#8, 0x48#8, 0xce#8, 0xad#8, 0xb6#8, 0x59#8, 0xc9#8, 0x7b#8,
   0x57#8, 0xbe#8, 0x32#8, 0x00#8, 0x1a#8, 0xf4#8, 0x01#8, 0x32#8, 0xf1#8, 0x01#8, 0x0a#8, 0x48#8, 0x08#8, 0x01#8, 0x12#8, 0x44#8,
   0x0a#8, 0x20#8, 0x8d#8, 0xf9#8, 0xa6#8, 0xc6#8, 0x12#8, 0xdb#8, 0xe1#8, 0x49#8, 0x41#8, 0xbb#8, 0x0d#8, 0xd2#8, 0x01#8, 0x6a#8,
   0x93#8, 0x8f#8, 0xce#8, 0x59#8, 0x62#8, 0x41#8, 0xc7#8, 0xd6#8, 0x03#8, 0x78#8, 0x1e#8, 0x50#8, 0xcc#8, 0xc6#8, 0x66#8, 0x5d#8,
   0xca#8, 0xb4#8, 0x12#8, 0x20#8, 0xfb#8, 0x3b#8, 0xb3#8, 0x11#8, 0x27#8, 0x31#8, 0x3a#8, 0x5f#8, 0x3b#8, 0x23#8, 0x4b#8, 0x4e#8,
   0xa1#8, 0x27#8, 0x37#8, 0x0d#8, 0x0c#8, 0x95#8, 0x34#8, 0x39#8, 0xd7#8, 0x47#8, 0x22#8, 0x2f#8, 0xbc#8, 0xd8#8, 0x78#8, 0xcc#8,
   0xf9#8, 0x31#8, 0x95#8, 0xda#8, 0x12#8, 0xa4#8, 0x01#8, 0x08#8, 0x30#8, 0x10#8, 0x10#8, 0x1a#8, 0x08#8, 0x00#8, 0x00#8, 0x71#8,
   0xd6#8, 0x00#8, 0x01#8, 0x86#8, 0x02#8, 0x1a#8, 0x08#8, 0x00#8, 0x00#8, 0xb8#8, 0x72#8, 0x00#8, 0x01#8, 0xe5#8, 0xc4#8, 0x1a#8,
   0x08#8, 0x00#8, 0x00#8, 0x73#8, 0x54#8, 0x00#8, 0x01#8, 0xb4#8, 0x08#8, 0x1a#8, 0x08#8, 0x00#8, 0x00#8, 0x13#8, 0xd1#8, 0x00#8,
   0x01#8, 0x55#8, 0x4b#8, 0x1a#8, 0x08#8, 0x00#8, 0x00#8, 0xbc#8, 0xb9#8, 0x00#8, 0x01#8, 0x07#8, 0xc7#8, 0x1a#8, 0x08#8, 0x00#8,
   0x00#8, 0xaa#8, 0x63#8, 0x00#8, 0x01#8, 0xd3#8, 0x58#8, 0x1a#8, 0x08#8, 0x00#8, 0x00#8, 0x69#8, 0x38#8, 0x00#8, 0x01#8, 0xfb#8,
   0x0d#8, 0x1a#8, 0x08#8, 0x00#8, 0x00#8, 0xb2#8, 0x4b#8, 0x00#8, 0x01#8, 0x06#8, 0x22#8, 0x1a#8, 0x08#8, 0x00#8, 0x00#8, 0x48#8,
   0x12#8, 0x00#8, 0x01#8, 0x57#8, 0x8d#8, 0x1a#8, 0x08#8, 0x00#8, 0x00#8, 0xa7#8, 0xe8#8, 0x00#8, 0x01#8, 0xfb#8, 0x95#8, 0x1a#8,
   0x08#8, 0x00#8, 0x00#8, 0x00#8, 0x62#8, 0x00#8, 0x01#8, 0xd6#8, 0xaf#8, 0x1a#8, 0x08#8, 0x00#8, 0x00#8, 0x87#8, 0x26#8, 0x00#8,
   0x01#8, 0xc2#8, 0xa9#8, 0x1a#8, 0x08#8, 0x00#8, 0x00#8, 0x44#8, 0xbb#8, 0x00#8, 0x01#8, 0xdf#8, 0x5a#8, 0x1a#8, 0x08#8, 0x00#8,
   0x00#8, 0x49#8, 0x4a#8, 0x00#8, 0x01#8, 0xac#8, 0x08#8, 0x1a#8, 0x08#8, 0x00#8, 0x00#8, 0x91#8, 0x46#8, 0x00#8, 0x01#8, 0x37#8,
   0xa5#8, 0x1a#8, 0x08#8, 0x00#8, 0x00#8, 0x38#8, 0xb0#8, 0x00#8, 0x01#8, 0xdf#8, 0xc5#8]

section HexEq
attribute [local irreducible] Symbolic.BugInjection.hexBytes

private theorem hexBytes_of_ofList' (s : String) (cs : List Char) (bs : HwBytes)
    (hs : s = String.ofList cs) (hb : hexBytesChars cs = bs) : hexBytes s = bs := by
  rw [hexBytes_eq_hexBytesChars, hs, String.toList_ofList, hb]

theorem ev4_in_eq : ev4.input = c1Out :=
  ev4_input_eq_fast.trans (by rfl_kernel)

open Lean Meta Elab in
local elab "prove_fast_hex_eq " lhs:term " ; " rhs:term : term => do
  let listBv8Ty := mkApp (mkConst ``List [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
  let lhsExpr ← instantiateMVars (← Term.elabTermEnsuringType lhs listBv8Ty)
  let rhsExpr ← instantiateMVars (← Term.elabTermEnsuringType rhs listBv8Ty)
  let .lit (.strVal s) ← whnf (← whnf lhsExpr).getAppArgs[0]! | throwError "expected hex string literal"
  let charTy := mkConst ``Char; let strTy := mkConst ``String
  let mut csExpr := mkApp (mkConst ``List.nil [0]) charTy
  for c in s.toList.reverse do
    csExpr := mkApp3 (mkConst ``List.cons [0]) charTy (toExpr c) csExpr
  let sLit := mkStrLit s
  let hsPrf := mkApp2 (mkConst ``Eq.refl [1]) strTy sLit
  let hbPrf := mkApp2 (mkConst ``Eq.refl [1]) listBv8Ty rhsExpr
  return mkApp5 (mkConst ``hexBytes_of_ofList') sLit csExpr rhsExpr hsPrf hbPrf

theorem ev4_coins_eq : ev4.coins = coins4N20 :=
  prove_fast_hex_eq ev4.coins ; coins4N20

theorem ev4_exit_eq : ev4.exit = some (0, pt4Out) :=
  congrArg (fun b => some (0, b))
    (prove_fast_hex_eq (hexBytes "6669727374") ; pt4Out)

theorem evStop_in_eq : evStop.input = [] := by
  unfold evStop
  exact hexBytes_of_ofList' _ [] [] rfl rfl

theorem evStop_coins_eq : evStop.coins = coins5N20 := by
  unfold evStop
  exact prove_fast_hex_eq
    (hexBytes "875c643f976e46bd0352b10ccc9f5a8794c795e846b51ea20213b4dbc9346496") ; coins5N20

theorem leakSeed0_eq : leakSeed0 = leakSeed0Fast := by
  unfold leakSeed0
  exact prove_fast_hex_eq
    (hexBytes "04cbfe3649d99fc19291fc939c355b4f11c6194e926e3ade585f32d73846661b") ; leakSeed0Fast

theorem leakSpqr_eq : leakSpqr = leakSpqrFast := by
  unfold leakSpqr
  exact prove_fast_hex_eq
    (hexBytes "127208011a4a0a2212206f583be3bb5ced751ac44a45e1d0b63a7156a9e08812527c64973a8a19d0c69b122408021220462cdee466be55f60b8d2a01fe0e0b35c6b892c66e5154ecb8900b2c84fd44b622201392ab06b598c5700a5fe3becfc5658595dbae70ec9f8e48ceadb659c97b57be32001af40132f1010a48080112440a208df9a6c612dbe14941bb0dd2016a938fce596241c7d603781e50ccc6665dcab41220fb3bb31127313a5f3b234b4ea127370d0c953439d747222fbcd878ccf93195da12a401083010101a08000071d6000186021a080000b8720001e5c41a08000073540001b4081a08000013d10001554b1a080000bcb9000107c71a080000aa630001d3581a08000069380001fb0d1a080000b24b000106221a08000048120001578d1a080000a7e80001fb951a08000000620001d6af1a08000087260001c2a91a08000044bb0001df5a1a080000494a0001ac081a0800009146000137a51a08000038b00001dfc5") ; leakSpqrFast

end HexEq

@[expose] def n20Call4 : CliCall :=
  { party := "bob", cmd := .recv ⟨aliceUuid, 1⟩, bundle := [], stdin := c1Out, coins := coins4N20 }

@[expose] def n20Call5 : CliCall :=
  { party := "bob", cmd := .recv ⟨aliceUuid, 1⟩, bundle := [], stdin := [], coins := coins5N20 }

@[expose] def n20Inp4 (files3 : FileList) : Inputs :=
  mkInpArgv ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"] n20Call4 (scrubList files3)

@[expose] def n20Inp5 (files4 : FileList) : Inputs :=
  mkInpArgv ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"] n20Call5 (scrubList files4)

@[expose] def n20Out4 (files4 : FileList) : Outcome := .exited 0 pt4Out (filesOf files4)
@[expose] def n20Out5 (files5 : FileList) : Outcome := .exited 1 [] (filesOf files5)

/-- Mutant Bob party state after Call `4` (`recv m1`): identical to `wsBob3` except `pqRatchetState`
advanced to `leakSpqrFast` while the skipped key `(pk_A0, 0)` remained in `receiverChains[0]`. -/
@[expose] def wsBob4Mut : CryptoVerification.SignalSession.PqParty :=
  match wsBob3.session with
  | some (x, g) =>
    { wsBob3 with session := some (x, { g with session := { g.session with pqRatchetState := leakSpqrFast } }) }
  | none => wsBob3

@[expose] def wsBob4MutFiles : FileList := encodeDirFast wsCompP0 wsBob4Mut

@[expose] def hasEligibleBobSession (l : FileList) : Bool :=
  match evalFileList l wsBobSessPath with
  | some rec_ => !rec_.isEmpty && decide (EligibleForSessionPromotion rec_ c1Out)
  | none => false

@[expose] def hasLeakedBobKeys (l : FileList) : Bool :=
  match evalFileList l wsBobSessPath with
  | some rec_ =>
    match decodeRecordBytes? rec_ with
    | some rr =>
      (rr.current.receiverChains.any fun rc => rc.messageKeys.any fun mk => mk.2 == leakSeed0Fast) &&
      (rr.current.pqRatchetState == leakSpqrFast)
    | none => false
  | none => false

/-- Decidable step-file guard across the 6 CLI runs of `N20SkippedMessageKeyFindWithoutRemoveCli`. -/
@[expose] def n20ValidStepFiles (f0 f1 f2 f3 f4 f5 : FileList) : Bool :=
  ValidStepFiles f0 f1 f2 f3 wsAlice5Files [] [] &&
  validFileList f4 && validFileList f5 &&
  hasEligibleBobSession (scrubList f3) &&
  sameEvalFileList (scrubList f4) wsBob4MutFiles &&
  hasLeakedBobKeys (scrubList f4)

private theorem setup_plausible : setup.Plausible := by decide +kernel

private theorem n20Trace_invertsGuarded (interp : ExternInterpretation) (r : ProtocolSetup) :
    InvertsGuarded interp r trace :=
  invertsGuarded_of_noInverts (by decide +kernel)

private theorem isCliFilePath_props {p : String} (h : isCliFilePath p = true) :
    normalizePath p ≠ [] ∧ normalizePath p ∉ stdioPaths.map normalizePath ∧
    normalizePath p ∉ cliDirPaths ∧
    (∀ pref ∈ (FsPath.nonEmptyPrefixes (normalizePath p)).dropLast, pref ∈ cliDirPaths) ∧
    Arm64.hasLeadingSlash p = false ∧ Arm64.hasDotDot p = false := by
  unfold isCliFilePath at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨(fun hemp => by rw [hemp] at h; cases h.1.1.1.1.1), h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem foldStep_init (np : FsPath) (l : FileList) (init : Option HwBytes) :
    l.foldl (foldStep np) init = (l.foldl (foldStep np) none).or init := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]; rw [ih (foldStep np init x), ih (foldStep np none x), Option.or_assoc]
    congr 1; unfold foldStep; split <;> rfl

private theorem evalFileList_append (l1 l2 : FileList) (p : String) :
    evalFileList (l1 ++ l2) p = (evalFileList l2 p).or (evalFileList l1 p) := by
  unfold evalFileList; rw [List.foldl_append, foldStep_init]

private theorem foldStep_mem {np : FsPath} {l : FileList} {init : Option HwBytes} {b : HwBytes}
    (h : l.foldl (foldStep np) init = some b) : init = some b ∨ ∃ q, (q, b) ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl h
  | cons x rest ih =>
    rw [List.foldl_cons] at h; rcases ih h with hinit | ⟨q, hq⟩
    · unfold foldStep at hinit; split at hinit
      · injection hinit with hb; exact Or.inr ⟨x.1, hb ▸ List.mem_cons_self ..⟩
      · exact Or.inl hinit
    · exact Or.inr ⟨q, List.mem_cons_of_mem x hq⟩

private theorem filesBounded_of_validFileList {l : FileList} (h : validFileList l = true) :
    FilesBounded (filesOf l) := by
  intro path b hb; rw [filesOf_eq_evalFileList (validFileList_paths h), evalFileList] at hb
  rcases foldStep_mem hb with hnone | ⟨q, hq⟩
  · cases hnone
  · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h (q, b) hq)).2

private theorem foldStep_filter_neg (pred : FsPath → Bool) (np : FsPath)
    (hpred : pred np = false) (l : FileList) (init : Option HwBytes) :
    (l.filter (fun x => !pred (normalizePath x.1))).foldl (foldStep np) init = l.foldl (foldStep np) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter_cons, List.foldl_cons]; cases hx : pred (normalizePath x.1)
    · simp only [Bool.not_false, ↓reduceIte, List.foldl_cons]; exact ih (foldStep np init x)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hne : (np == normalizePath x.1) = false :=
        beq_eq_false_iff_ne.mpr fun heq => by rw [heq, hx] at hpred; cases hpred
      rw [show foldStep np init x = init by simp [foldStep, hne]]; exact ih init

private theorem evalFileList_filterOutPath (pred : FsPath → Bool) (l : FileList) (p : String) :
    evalFileList (l.filter (fun x => !pred (normalizePath x.1))) p =
      if pred (normalizePath p) then none else evalFileList l p := by
  unfold evalFileList; cases hpred : pred (normalizePath p)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact foldStep_filter_neg pred (normalizePath p) hpred l none
  · simp only [↓reduceIte]; refine foldStep_eq_none_of_not_match fun x hx => beq_eq_false_iff_ne.mpr fun heq => ?_
    have hx' : (!pred (normalizePath x.1)) = true := (List.mem_filter.mp hx).2
    rw [← heq, hpred] at hx'; cases hx'

private theorem scrubList_valid {l : FileList} (h : validFileList l = true) :
    validFileList (scrubList l) = true :=
  validFileList_filter (fun x => !scrubPred (normalizePath x.1)) h

private theorem scrub_filesOf_eq_scrubList {l : FileList} (hl : validFileList l = true) :
    scrub (filesOf l) = filesOf (scrubList l) := by
  have hp_orig := validFileList_paths hl; have hp_scr := validFileList_paths (scrubList_valid hl)
  funext p; rw [filesOf_eq_evalFileList hp_scr, scrubList, evalFileList_filterOutPath]
  unfold scrub DY.Libsignal.Composed.Refinement.Cli.SamePath scrubPred
  rw [filesOf_eq_evalFileList hp_orig]

private theorem extra_paths_valid (c : CliCall) (hb : c.bundle.all (fun x => isCliFilePath x.1) = true) :
    c.extra.all (fun x => isCliFilePath x.1) = true := by
  unfold CliCall.extra; rw [List.all_append, hb, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
  dsimp only; decide

private theorem inputsFor_mkInpArgv (argv : List String) (c : CliCall) (base : FileList)
    (hargv : argv = c.cmd.argv)
    (hbase : validFileList base = true)
    (hbundle : c.bundle.all (fun x => isCliFilePath x.1) = true)
    (hbundle_len : c.bundle.all (fun x => decide (x.2.length < 2 ^ 31)) = true)
    (hcoins_len : c.coins.length < 2 ^ 31) :
    InputsFor c (filesOf base) (mkInpArgv argv c base) := by
  have hbp := validFileList_paths hbase; have hexp := extra_paths_valid c hbundle
  have hall : (base ++ c.extra).all (fun x => isCliFilePath x.1) = true := by
    rw [List.all_append, hbp, hexp]; rfl
  refine ⟨hargv, rfl, rfl, fun p _ => ?_, fun f hf => ?_⟩
  · show filesOf (base ++ c.extra) p = (filesOf c.extra p).or (filesOf base p)
    rw [filesOf_eq_evalFileList hall, evalFileList_append,
        filesOf_eq_evalFileList hexp, filesOf_eq_evalFileList hbp]
  · obtain ⟨hne, hstd, _, _, hsl, hdd⟩ := isCliFilePath_props (List.all_eq_true.mp hall f hf)
    have hlt : f.2.length < 2 ^ 31 := by
      rcases List.mem_append.mp hf with hb | hex
      · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hbase f hb)).2
      · simp only [CliCall.extra, List.mem_append, List.mem_singleton] at hex
        rcases hex with hbun | rfl
        · exact of_decide_eq_true (List.all_eq_true.mp hbundle_len f hbun)
        · exact hcoins_len
    exact ⟨hne, hstd, hsl, hdd, Nat.le_trans (Nat.le_of_lt hlt) (by decide)⟩

private theorem byteArray_loop_eq (arr : Array UInt8) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop ⟨arr⟩ i r = r.reverse ++ arr.toList.drop i := by
  unfold ByteArray.toList.loop; split
  · next h =>
    have hi : i < arr.size := h; have his : i < arr.toList.length := by simpa using hi
    have hget : (ByteArray.mk arr).get! i = arr.toList[i]'his := by simp [ByteArray.get!, getElem!_pos arr i hi]
    rw [byteArray_loop_eq arr (i + 1) ((ByteArray.mk arr).get! i :: r), hget,
      List.reverse_cons, List.append_assoc, List.singleton_append, List.drop_eq_getElem_cons his]
  · next h =>
    have hi : arr.toList.length ≤ i := by have : ¬ i < arr.size := h; simp at *; omega
    rw [List.drop_eq_nil_of_le hi, List.append_nil]
termination_by arr.size - i
decreasing_by have : i < arr.size := ‹_›; omega

private theorem textBytes_eq_fast (s : String) : textBytes s = textBytesFast s := by
  conv_lhs => rw [← String.ofList_toList (s := s)]
  unfold textBytes CryptoVerification.Wire.utf8 textBytesFast
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode]
  have hba : ∀ l : List UInt8, l.toByteArray.toList = l := fun l => by
    have h1 : l.toByteArray = ⟨l.toArray⟩ := by ext1; exact List.data_toByteArray
    rw [ByteArray.toList.eq_1, h1, byteArray_loop_eq]; simp
  rw [hba]

private theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl
private theorem toString_seven : toString (7 : Nat) = "7" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_seven.mpr rfl]; rfl
private theorem toString_nine : toString (9 : Nat) = "9" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_nine.mpr rfl]; rfl

private theorem wsAliceBaseList_valid : validFileList wsAliceBaseList = true := by decide +kernel
private theorem wsBobBaseList_valid : validFileList wsBobBaseList = true := by decide +kernel
private theorem wsBundle_paths_valid : (wsBundle.files bundleDir).all (fun x => isCliFilePath x.1) = true := by
  decide +kernel
private theorem wsAliceBaseList_no_sess : evalFileList wsAliceBaseList wsAliceSessPath = none := by
  decide +kernel
private theorem wsBobBaseList_no_sess : evalFileList wsBobBaseList wsBobSessPath = none := by
  decide +kernel

private theorem parseBundleFiles_congr {d1 d2 : DirectorySnapshot} (h : ∀ p, d1 p = d2 p) :
    parseBundleFiles d1 = parseBundleFiles d2 := by have hd : d1 = d2 := funext h; subst hd; rfl

private def publicBundleEq (a b : PublicBundle) : Bool :=
  a.identityKey == b.identityKey && a.registrationId == b.registrationId &&
  a.signedId == b.signedId && a.signedKey == b.signedKey && a.signedSig == b.signedSig &&
  a.kyberId == b.kyberId && a.kyberKey == b.kyberKey && a.kyberSig == b.kyberSig && a.oneTime == b.oneTime

private theorem parseBundle_wsBundle_eval :
    parseBundleFiles (evalFileList (wsBundle.files bundleDir)) = some wsBundle := by
  have h : (match parseBundleFiles (evalFileList (wsBundle.files bundleDir)) with
      | some b => publicBundleEq b wsBundle | none => false) = true := by decide +kernel
  cases hp : parseBundleFiles (evalFileList (wsBundle.files bundleDir)) <;> rw [hp] at h
  · cases h
  · rename_i b; cases b; unfold publicBundleEq at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; cases h9; rfl

private theorem parseBundle_wsBundle :
    parseBundleFiles (filesOf (wsBundle.files bundleDir)) = some wsBundle := by
  rw [parseBundleFiles_congr (filesOf_eq_evalFileList wsBundle_paths_valid)]
  exact parseBundle_wsBundle_eval

private theorem bundleBlob_wsBundle_eq_c0In : bundleBlob wsBundle = c0InFast := by decide +kernel

private theorem wsBundle_flat : BundleFilesFlat (wsBundle.files bundleDir) := by
  have hdec : (wsBundle.files bundleDir).all (fun f =>
      (match normalizePath f.1 with | [d, _] => d == bundleDir | _ => false) &&
      decide (f.2.length < 2 ^ 31)) = true := by decide +kernel
  intro f hf; have h := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hdec f hf)
  refine ⟨?_, of_decide_eq_true h.2⟩
  rcases hnp : normalizePath f.1 with _ | ⟨d, _ | ⟨name, _ | _⟩⟩ <;> rw [hnp] at h
  · cases h.1
  · cases h.1
  · exact ⟨name, congrArg (· :: [name]) (beq_iff_eq.mp h.1)⟩
  · cases h.1

private theorem pubBytes_real {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {sk : HwBytes} (hsk : sk.length = 32) :
    pubBytes interp sk = x25519PubBytesFast sk := by
  unfold pubBytes
  exact interp_x25519Pub_real hReal hsk

private theorem x25519PubBytesFast_wsAlice :
    x25519PubBytesFast wsSetup.aliceId = wsPub wsSetup.aliceId := by decide +kernel
private theorem x25519PubBytesFast_wsBob :
    x25519PubBytesFast wsSetup.bobId = wsPub wsSetup.bobId := by decide +kernel
private theorem x25519PubBytesFast_wsSpk :
    x25519PubBytesFast wsSetup.spk = wsPub wsSetup.spk := by decide +kernel

private theorem wsBundle_honest_slices :
    slice (bundleBlob wsBundle) 46 33 = ecKey (wsPub wsSetup.spk) ∧
    slice (bundleBlob wsBundle) 79 64 = wsSetup.spkSig ∧
    slice (bundleBlob wsBundle) 147 1569 = kyberKey wsSetup.kyberPk ∧
    slice (bundleBlob wsBundle) 1716 64 = wsSetup.kyberPkSig ∧
    slice (bundleBlob wsBundle) 1780 33 = ecKey (wsPub wsSetup.bobId) := by decide +kernel

private theorem setup_fields_eq :
    setup.aliceId = wsSetup.aliceId ∧ setup.bobId = wsSetup.bobId ∧
    setup.spk = wsSetup.spk ∧ setup.spkSig = wsSetup.spkSig ∧
    setup.kyberPk = wsSetup.kyberPk ∧ setup.kyberPkSig = wsSetup.kyberPkSig ∧
    setup.kyberSec = wsSetup.kyberSec ∧ setup.regIdA = wsSetup.regIdA ∧
    setup.regIdB = wsSetup.regIdB ∧ setup.spkId = wsSetup.spkId ∧
    setup.kpkId = wsSetup.kpkId :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem wsBundle_honestFiles_real {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    HonestBundleFiles interp (compRecordsReal interp setup) (wsBundle.files bundleDir) := by
  intro b hb; rw [parseBundle_wsBundle] at hb; injection hb with hb'; subst hb'; intro _
  obtain ⟨_, hs1, hs2⟩ := compRecordsReal_secrets interp setup
  obtain ⟨ho5, ho6, ho7⟩ := compRecordsReal_opaque interp setup
  rcases setup_fields_eq with ⟨_, hbobId, hspk, hspkSig, hkyberPk, hkyberPkSig, _, _, _, _, _⟩
  dsimp only [ProtocolSetup.spkSecBytes, ProtocolSetup.ikBSecBytes,
    ProtocolSetup.spkSigTerm, ProtocolSetup.pqpkPubTerm, ProtocolSetup.pqpkSigTerm]
  rw [hs1, hs2, ho5, ho6, ho7, hbobId, hspk, hspkSig, hkyberPk, hkyberPkSig,
      pubBytes_real hReal (by decide), pubBytes_real hReal (by decide),
      x25519PubBytesFast_wsSpk, x25519PubBytesFast_wsBob]
  exact wsBundle_honest_slices

private theorem initDirs_real_eq_wsBase {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    initDirs interp (compRecordsReal interp setup) =
      (fun q => if q = "alice" then filesOf wsAliceBaseList
        else if q = "bob" then filesOf wsBobBaseList else fun _ => none) := by
  obtain ⟨hs0, hs1, hs2⟩ := compRecordsReal_secrets interp setup
  obtain ⟨ho5, ho6, ho7⟩ := compRecordsReal_opaque interp setup
  set r := compRecordsReal interp setup with hr_def
  rcases setup_fields_eq with
    ⟨haliceId, hbobId, hspk, hspkSig, hkyberPk, hkyberPkSig, hkyberSec, hregA', hregB', hspkId', hkpkId'⟩
  have halice : r.alice = "alice" := rfl
  have hbob : r.bob = "bob" := rfl
  have hopk : r.withOpk = false := rfl
  have hregA : r.regIdA = wsSetup.regIdA := by rw [hr_def]; exact hregA'
  have hregB : r.regIdB = wsSetup.regIdB := by rw [hr_def]; exact hregB'
  have hspkId : r.spkId = wsSetup.spkId := by rw [hr_def]; exact hspkId'
  have hkpkId : r.kpkId = wsSetup.kpkId := by rw [hr_def]; exact hkpkId'
  have hsec : r.kyberSecB = wsSetup.kyberSec := by rw [hr_def]; exact hkyberSec
  have hba : ("bob" : String) ≠ "alice" := by decide
  have haddrA : (addrOf r "alice").text = "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1" := by
    simp [addrOf, nameOf, halice, aliceUuid, Address.text, nat_repr_one]
  have haddrB : (addrOf r "bob").text = "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1" := by
    simp [addrOf, nameOf, halice, hba, bobUuid, Address.text, nat_repr_one]
  have hspkF : signedPreKeyFile r.spkId = "signed-pre-keys/7" := by
    unfold signedPreKeyFile; rw [show r.spkId.toNat = 7 from rfl, toString_seven]; rfl
  have hkpkF : lastResortKyberPreKeyFile r.kpkId = "last-resort-kyber-pre-keys/9" := by
    unfold lastResortKyberPreKeyFile; rw [show r.kpkId.toNat = 9 from rfl, toString_nine]; rfl
  have hbkF : baseKeysFile r.kpkId = "last-resort-kyber-pre-keys/9.base-keys" := by
    unfold baseKeysFile; rw [show r.kpkId.toNat = 9 from rfl, toString_nine]; rfl
  funext q; unfold initDirs
  rw [halice, hbob]
  by_cases hqa : q = "alice"
  · subst hqa; simp only [↓reduceIte]; congr 1; unfold commonFiles wsAliceBaseList
    rw [haddrA, textBytes_eq_fast]
    have hpA : pubBytes interp wsSetup.aliceId = wsPub wsSetup.aliceId :=
      (pubBytes_real hReal (by decide)).trans x25519PubBytesFast_wsAlice
    have hpB : pubBytes interp wsSetup.bobId = wsPub wsSetup.bobId :=
      (pubBytes_real hReal (by decide)).trans x25519PubBytesFast_wsBob
    simp [idSecret, peerIdSecret, ProtocolSetup.ikASecBytes, ProtocolSetup.ikBSecBytes,
      regIdOf, peerNameOf, halice, hs0, hs1, haliceId, hbobId, hpA, hpB, hregA]
  · by_cases hqb : q = "bob"
    · subst hqb; simp only [hba, ↓reduceIte]; congr 1
      unfold commonFiles bobPreKeyFiles wsBobBaseList
      rw [haddrB, textBytes_eq_fast, hspkF, hkpkF, hbkF]
      have hpA : pubBytes interp wsSetup.aliceId = wsPub wsSetup.aliceId :=
        (pubBytes_real hReal (by decide)).trans x25519PubBytesFast_wsAlice
      have hpB : pubBytes interp wsSetup.bobId = wsPub wsSetup.bobId :=
        (pubBytes_real hReal (by decide)).trans x25519PubBytesFast_wsBob
      have hpS : pubBytes interp wsSetup.spk = wsPub wsSetup.spk :=
        (pubBytes_real hReal (by decide)).trans x25519PubBytesFast_wsSpk
      simp [idSecret, peerIdSecret, ProtocolSetup.ikASecBytes, ProtocolSetup.ikBSecBytes,
        ProtocolSetup.spkSecBytes, ProtocolSetup.spkSigTerm, ProtocolSetup.pqpkPubTerm,
        ProtocolSetup.pqpkSigTerm, regIdOf, peerNameOf, halice, hba, hopk,
        hs0, hs1, hs2, ho5, ho6, ho7, haliceId, hbobId, hspk, hspkSig, hkyberPk, hkyberPkSig,
        hpA, hpB, hpS, hregB, hspkId, hkpkId, hsec]
    · simp [hqa, hqb]

private theorem sentBody_c1Out : sentBody c1Out = some s1 := by decide +kernel
private theorem sentBody_c2Out : sentBody c2Out = some s2 := by decide +kernel
private theorem coins0_len : coins0.length = 192 := by decide +kernel
private theorem coins1_len : coins1.length = 64 := by decide +kernel
private theorem coins2_len : coins2.length = 64 := by decide +kernel
private theorem coins3_len : coins3.length = 32 := by decide +kernel
private theorem coins4N20_len : coins4N20.length = 32 := by decide +kernel
private theorem coins5N20_len : coins5N20.length = 32 := by decide +kernel
private theorem pt1_len_lt : pt1.length < 2 ^ 32 := by decide +kernel
private theorem pt2_len_lt : pt2.length < 2 ^ 32 := by decide +kernel
private theorem c3In_head_ne_whisper : c3In.head? ≠ some wireWhisperTag := by decide +kernel
private theorem c1Out_head_ne_whisper : c1Out.head? ≠ some wireWhisperTag := by decide +kernel
private theorem c3In_len_short : c3In.length + 2048 < 2 ^ 32 := by decide +kernel
private theorem c1Out_len_short : c1Out.length + 2048 < 2 ^ 32 := by decide +kernel
private theorem c3In_parsed_ok : ((parsePreKeyWire c3In).map (fun q =>
    decide (q.message ∈ [s1, s2]) && decide (q.message.length + 2048 < 2 ^ 32))) = some true := by
  decide +kernel
private theorem c1Out_parsed_ok : ((parsePreKeyWire c1Out).map (fun q =>
    decide (q.message ∈ [s1, s2]) && decide (q.message.length + 2048 < 2 ^ 32))) = some true := by
  decide +kernel
private theorem parsePreKeyWire_nil : parsePreKeyWire [] = none := by decide +kernel

private theorem msg_length_le_preKeyWire (preKeyId : Option (BitVec 32))
    (spkId kpkId regId : BitVec 32) (ik ek ct msg : HwBytes) :
    msg.length ≤ (preKeyWire preKeyId spkId kpkId regId ik ek ct msg).length := by
  unfold preKeyWire DY.Libsignal.PQXDH.Refinement.PreKeyProto.encode
    CryptoVerification.LibsignalProtoCodec.encodeBytesField
  simp only [List.length_cons, List.length_append]; omega

private theorem pqFromHonest_of_mem {sent : List HwBytes} {body : HwBytes} (hmem : body ∈ sent) :
    PqFromHonest sent body := fun m hm => ⟨body, hmem, m, hm, rfl⟩

private theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot}
    {s1' s2' : List HwBytes} {b1 b2 : Bool}
    (hd : d1 = d2) (hs : s1' = s2') (hb : b1 = b2) : CliTurn.mk d1 s1' b1 = CliTurn.mk d2 s2' b2 := by
  subst hd hs hb; rfl

private theorem sessPath_alice_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    sessionPathOf r "alice" = wsAliceSessPath := by
  simp [sessionPathOf, peerOf, peerNameOf, ha, sessionFile, Address.text, bobUuid, wsAliceSessPath, nat_repr_one]
private theorem sessPath_bob_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    sessionPathOf r "bob" = wsBobSessPath := by
  simp [sessionPathOf, peerOf, peerNameOf, ha, (by decide : ("bob" : String) ≠ "alice"),
    sessionFile, Address.text, aliceUuid, wsBobSessPath, nat_repr_one]
private theorem peerOf_alice_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    peerOf r "alice" = ⟨bobUuid, 1⟩ := by simp [peerOf, peerNameOf, ha]
private theorem peerOf_bob_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    peerOf r "bob" = ⟨aliceUuid, 1⟩ := by
  simp [peerOf, peerNameOf, ha, (by decide : ("bob" : String) ≠ "alice")]

private theorem records_alice_of_eval_none {r : ProtocolSetup} (ha : r.alice = "alice")
    {l : FileList} (hl : validFileList l = true) (hnone : evalFileList l wsAliceSessPath = none)
    (bDir : DirectorySnapshot) (sent : List HwBytes) (off : Bool) :
    (mkTurn (filesOf l) bDir sent off).records r "alice" = none := by
  unfold CliTurn.records mkTurn
  rw [sessPath_alice_eq ha]
  simp [filesOf_eq_evalFileList (validFileList_paths hl), hnone]
private theorem records_bob_of_eval_none {r : ProtocolSetup} (ha : r.alice = "alice")
    {l : FileList} (hl : validFileList l = true) (hnone : evalFileList l wsBobSessPath = none)
    (aDir : DirectorySnapshot) (sent : List HwBytes) (off : Bool) :
    (mkTurn aDir (filesOf l) sent off).records r "bob" = none := by
  unfold CliTurn.records mkTurn
  rw [sessPath_bob_eq ha]
  simp [(by decide : ("bob" : String) ≠ "alice"), filesOf_eq_evalFileList (validFileList_paths hl), hnone]
private theorem records_alice_ne_none {r : ProtocolSetup} (ha : r.alice = "alice")
    {l : FileList} (hl : validFileList l = true) (hsess : hasNonEmptySession l wsAliceSessPath = true)
    (bDir : DirectorySnapshot) (sent : List HwBytes) (off : Bool) :
    (mkTurn (filesOf l) bDir sent off).records r "alice" ≠ none := by
  unfold hasNonEmptySession at hsess; cases hev : evalFileList l wsAliceSessPath <;> rw [hev] at hsess
  · cases hsess
  · rename_i bs; have hne : bs ≠ [] := fun h => by rw [h] at hsess; cases hsess
    unfold CliTurn.records mkTurn
    rw [sessPath_alice_eq ha]
    simp [filesOf_eq_evalFileList (validFileList_paths hl), hev, hne]

open Classical in
private theorem after_alice_mkTurn {r : ProtocolSetup} (hb : r.bob = "bob")
    {aDir bDir : DirectorySnapshot} {sent : List HwBytes} {c : CliCall} {out : HwBytes}
    {files : FileList} (hp : c.party = "alice") (hv : validFileList files = true) :
    (mkTurn aDir bDir sent false).after r c 0 out (filesOf files) =
      mkTurn (filesOf (scrubList files)) bDir
        (sent ++ (match c.cmd with | .send _ => (sentBody out).toList | _ => [])) false := by
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c) := fun ⟨_, hbob, _⟩ =>
    absurd (hp.symm.trans (hbob.trans hb)) (by decide)
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c)) = false := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or]; exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]; simp only [hp, scrub_filesOf_eq_scrubList hv]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) (by cases c.cmd <;> rfl) rfl
  by_cases hqa : q = "alice" <;> simp [hqa]

open Classical in
private theorem after_bob_call3 {r : ProtocolSetup} (ha : r.alice = "alice") (hb : r.bob = "bob")
    {aDir : DirectorySnapshot} {sent : List HwBytes} {files3 : FileList} (hv3 : validFileList files3 = true) :
    (mkTurn aDir (filesOf wsBobBaseList) sent false).after r wsCall3 0 pt3Out (filesOf files3) =
      mkTurn aDir (filesOf (scrubList files3)) sent false := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir (filesOf wsBobBaseList) sent false) wsCall3) := by
    rintro ⟨_, _, _, _, rec_, hrec, _⟩
    rw [hb, records_bob_of_eval_none ha wsBobBaseList_valid wsBobBaseList_no_sess] at hrec; cases hrec
  have hbob : ((mkTurn aDir (filesOf wsBobBaseList) sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir (filesOf wsBobBaseList) sent false) wsCall3)) = false := by
    rw [show (mkTurn aDir (filesOf wsBobBaseList) sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]
  simp only [show wsCall3.party = "bob" from rfl, show wsCall3.cmd = .recv ⟨aliceUuid, 1⟩ from rfl,
    scrub_filesOf_eq_scrubList hv3, List.append_nil]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) rfl rfl
  by_cases hqa : q = "alice"
  · subst hqa; simp [hba.symm]
  · by_cases hqb : q = "bob" <;> simp [hqa, hqb]

open Classical in
private theorem after_bob_call4 {r : ProtocolSetup} (ha : r.alice = "alice") (hb : r.bob = "bob")
    {aDir : DirectorySnapshot} {sent : List HwBytes} {files3 files4 : FileList}
    (hv3 : validFileList files3 = true) (helig : hasEligibleBobSession (scrubList files3) = true)
    (hv4 : validFileList files4 = true) :
    (mkTurn aDir (filesOf (scrubList files3)) sent false).after r n20Call4 0 pt4Out (filesOf files4) =
      mkTurn aDir (filesOf (scrubList files4)) sent false := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hv3s := scrubList_valid hv3
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir (filesOf (scrubList files3)) sent false) n20Call4) := by
    rintro ⟨_, _, _, _, rec_, hrec, hnotElig⟩
    unfold hasEligibleBobSession at helig
    cases hev : evalFileList (scrubList files3) wsBobSessPath <;> rw [hev] at helig
    · cases helig
    · rename_i rec3
      obtain ⟨hne3, heligBool⟩ := (Bool.and_eq_true _ _).mp helig
      have hne : rec3 ≠ [] := fun h => by rw [h] at hne3; cases hne3
      unfold CliTurn.records mkTurn at hrec
      rw [hb, sessPath_bob_eq ha] at hrec
      simp only [hba, filesOf_eq_evalFileList (validFileList_paths hv3s), hev, hne, ↓reduceIte,
        Option.some.injEq] at hrec
      subst hrec
      exact hnotElig (of_decide_eq_true heligBool)
  have hbob : ((mkTurn aDir (filesOf (scrubList files3)) sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir (filesOf (scrubList files3)) sent false) n20Call4)) = false := by
    rw [show (mkTurn aDir (filesOf (scrubList files3)) sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]
  simp only [show n20Call4.party = "bob" from rfl, show n20Call4.cmd = .recv ⟨aliceUuid, 1⟩ from rfl,
    scrub_filesOf_eq_scrubList hv4, List.append_nil]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) rfl rfl
  by_cases hqa : q = "alice"
  · subst hqa; simp [hba.symm]
  · by_cases hqb : q = "bob" <;> simp [hqa, hqb]

private theorem validCall_init_real {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {aList : FileList} (ha_valid : validFileList aList = true)
    (ha_nosess : evalFileList aList wsAliceSessPath = none)
    {bDir : DirectorySnapshot} {sent : List HwBytes} {c : CliCall}
    (hc : c = { party := "alice", cmd := .init ⟨bobUuid, 1⟩ bundleDir,
                bundle := wsBundle.files bundleDir, stdin := [], coins := c.coins })
    (hcoins : c.coins.length = 192) :
    ValidCall interp (compRecordsReal interp setup) (mkTurn (filesOf aList) bDir sent false) c := by
  set r := compRecordsReal interp setup
  have ha : r.alice = "alice" := rfl
  rw [hc]; dsimp only [ValidCall, StdinBounded, BobCallAllowed, coinsLen]
  refine ⟨hcoins, trivial, (by simpa [mkTurn] using filesBounded_of_validFileList ha_valid),
    (fun h => nomatch h), ha.symm, (by rw [ha, peerOf_alice_eq ha]), rfl, rfl,
    (by rw [ha]; exact records_alice_of_eval_none ha ha_valid ha_nosess bDir sent false),
    wsBundle_flat, wsBundle_honestFiles_real hReal⟩

private theorem validCall_send {interp : ExternInterpretation} {r : ProtocolSetup} (ha : r.alice = "alice")
    {aList : FileList} (ha_valid : validFileList aList = true)
    (ha_sess : hasNonEmptySession aList wsAliceSessPath = true)
    {bDir : DirectorySnapshot} {sent : List HwBytes} (hsent : sent.length < 2 ^ 32 - 1) {c : CliCall}
    (hc : c = { party := "alice", cmd := .send ⟨bobUuid, 1⟩, bundle := [], stdin := c.stdin, coins := c.coins })
    (hcoins : c.coins.length = 64) (hstdin : c.stdin.length < 2 ^ 32) :
    ValidCall interp r (mkTurn (filesOf aList) bDir sent false) c := by
  rw [hc]; dsimp only [ValidCall, StdinBounded, BobCallAllowed, coinsLen]
  refine ⟨hcoins, hstdin, (by simpa [mkTurn] using filesBounded_of_validFileList ha_valid),
    (fun h => nomatch h), Or.inl ha.symm, (peerOf_alice_eq ha).symm, rfl, hsent,
    records_alice_ne_none ha ha_valid ha_sess bDir sent false⟩

private theorem stdinBounded_recv {c : CliCall} {peer : Address} (hcmd : c.cmd = .recv peer)
    (hshort : c.stdin.length + 2048 < 2 ^ 32)
    (hparsed : ∀ q, parsePreKeyWire c.stdin = some q → q.message.length + 2048 < 2 ^ 32) :
    StdinBounded c := by
  unfold StdinBounded; rw [hcmd]
  refine ⟨fun body h => ?_, fun _ => by omega, hparsed,
    fun preKeyId spkId kpkId regId ik ek ct msg _ _ _ hst => ?_⟩
  · rw [h] at hshort; simp only [List.length_cons] at hshort; omega
  · have hle := msg_length_le_preKeyWire preKeyId spkId kpkId regId (ecKey ik) ek ct msg; rw [← hst] at hle; omega

private theorem validCall3 {interp : ExternInterpretation} {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (aDir : DirectorySnapshot) :
    ValidCall interp r (mkTurn aDir (filesOf wsBobBaseList) [s1, s2] false) wsCall3 := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hparsed : ∀ q, parsePreKeyWire c3In = some q → q.message ∈ [s1, s2] ∧ q.message.length + 2048 < 2 ^ 32 :=
    fun q hq => by
      have hok := c3In_parsed_ok; rw [hq, Option.map_some, Option.some.injEq] at hok
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hok; exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  refine ⟨coins3_len, stdinBounded_recv rfl c3In_len_short (fun q hq => (hparsed q hq).2),
    (by simpa [mkTurn, wsCall3, hba] using filesBounded_of_validFileList wsBobBaseList_valid),
    (fun h => nomatch h), Or.inr hb.symm, (peerOf_bob_eq ha).symm, rfl,
    Or.inr ⟨hb.symm, Or.inl c3In_head_ne_whisper, fun q hq => pqFromHonest_of_mem (hparsed q hq).1⟩⟩

private theorem validCall4 {interp : ExternInterpretation} {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob")
    {bList : FileList} (hb_valid : validFileList bList = true) (aDir : DirectorySnapshot) :
    ValidCall interp r (mkTurn aDir (filesOf bList) [s1, s2] false) n20Call4 := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hparsed : ∀ q, parsePreKeyWire c1Out = some q → q.message ∈ [s1, s2] ∧ q.message.length + 2048 < 2 ^ 32 :=
    fun q hq => by
      have hok := c1Out_parsed_ok; rw [hq, Option.map_some, Option.some.injEq] at hok
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hok; exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  refine ⟨coins4N20_len, stdinBounded_recv rfl c1Out_len_short (fun q hq => (hparsed q hq).2),
    (by simpa [mkTurn, n20Call4, hba] using filesBounded_of_validFileList hb_valid),
    (fun h => nomatch h), Or.inr hb.symm, (peerOf_bob_eq ha).symm, rfl,
    Or.inr ⟨hb.symm, Or.inl c1Out_head_ne_whisper, fun q hq => pqFromHonest_of_mem (hparsed q hq).1⟩⟩

private theorem validCall5 {interp : ExternInterpretation} {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob")
    {bList : FileList} (hb_valid : validFileList bList = true) (aDir : DirectorySnapshot) :
    ValidCall interp r (mkTurn aDir (filesOf bList) [s1, s2] false) n20Call5 := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  refine ⟨coins5N20_len,
    stdinBounded_recv rfl (by decide) (fun q hq => by dsimp only [n20Call5] at hq; rw [parsePreKeyWire_nil] at hq; nomatch hq),
    (by simpa [mkTurn, n20Call5, hba] using filesBounded_of_validFileList hb_valid),
    (fun h => nomatch h), Or.inr hb.symm, (peerOf_bob_eq ha).symm, rfl,
    Or.inr ⟨hb.symm, Or.inl (by decide), fun q hq => by dsimp only [n20Call5] at hq; rw [parsePreKeyWire_nil] at hq; nomatch hq⟩⟩

private theorem leaksFrom_bob_call5 {r : ProtocolSetup} (ha : r.alice = "alice")
    {bList : FileList} (hb_valid : validFileList bList = true)
    (hleaks : hasLeakedBobKeys bList = true)
    (aDir : DirectorySnapshot) (sent : List HwBytes) :
    LeaksFrom r (mkTurn aDir (filesOf bList) sent false)
      [.env (.leak "bob" leakSeed0), .env (.leak "bob" leakSpqr)] := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  unfold hasLeakedBobKeys at hleaks
  cases hev : evalFileList bList wsBobSessPath <;> rw [hev] at hleaks
  · cases hleaks
  · rename_i rec_
    dsimp only at hleaks
    cases hdec : decodeRecordBytes? rec_ <;> rw [hdec] at hleaks
    · cases hleaks
    · rename_i rr
      have hrecEq := decodeRecordBytes?_sound hdec
      have hne : rec_ ≠ [] := by
        rw [hrecEq]; unfold recordBytes DY.Libsignal.Rust.msgField DY.Libsignal.Refinement.encodeField
        dsimp only
        rw [show DY.Libsignal.Refinement.paddedVarint (1 * 8 + 2) 0 = [10#8] by decide +kernel]
        simp
      have htrec : (mkTurn aDir (filesOf bList) sent false).records r "bob" = some (recordBytes rr) := by
        unfold CliTurn.records mkTurn
        rw [sessPath_bob_eq ha]
        simp only [hba, filesOf_eq_evalFileList (validFileList_paths hb_valid), hev, hne, ↓reduceIte]
        exact congrArg some hrecEq
      obtain ⟨hseedAny, hpqEqBool⟩ := (Bool.and_eq_true _ _).mp hleaks
      obtain ⟨rc, hrcMem, hmkAny⟩ := List.any_eq_true.mp hseedAny
      obtain ⟨mk, hmkMem, hmkBeq⟩ := List.any_eq_true.mp hmkAny
      have hseedEq : leakSeed0 = mk.2 := leakSeed0_eq.trans (beq_iff_eq.mp hmkBeq).symm
      have hpqEq : leakSpqr = rr.current.pqRatchetState := leakSpqr_eq.trans (beq_iff_eq.mp hpqEqBool).symm
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨"bob", leakSeed0,
          Or.inr (Or.inr ⟨rr, htrec, Or.inr (Or.inr (Or.inl ⟨rc, hrcMem, Or.inr (Or.inr ⟨mk, hmkMem, hseedEq⟩)⟩))⟩), rfl⟩
      · exact ⟨"bob", leakSpqr,
          Or.inr (Or.inr ⟨rr, htrec, Or.inr (Or.inr (Or.inr hpqEq))⟩), rfl⟩

private theorem runEvent_eq_mk {e1 e2 : RunEvent} (hp : e1.party = e2.party) (hc : e1.cmd = e2.cmd)
    (hi : e1.input = e2.input) (hco : e1.coins = e2.coins) (hex : e1.exit = e2.exit) : e1 = e2 := by
  cases e1; cases e2; dsimp only at hp hc hi hco hex; subst hp hc hi hco hex; rfl

private theorem rawExit_eq {k : Nat} (hk : ∃ out, (rawRunAt k).exit = some (0, out)) :
    (rawRunAt k).exit = some (0, rawExitOutAt k) := by obtain ⟨out, hout⟩ := hk; simp [rawExitOutAt, hout]

private theorem n20Trace_events_eq :
    [.run (runEventOf wsCall0 (some (0, []))), .run (runEventOf wsCall1 (some (0, c1Out))),
     .run (runEventOf wsCall2 (some (0, c2Out))), .run (runEventOf wsCall3 (some (0, pt3Out))),
     .run (runEventOf n20Call4 (some (0, pt4Out))),
     .env (.leak "bob" leakSeed0), .env (.leak "bob" leakSpqr),
     .run (runEventOf n20Call5 (some (1, [])))] = trace := by
  rw [trace_eq]
  have he0 : runEventOf wsCall0 (some (0, [])) = ev0 := runEvent_eq_mk rfl rfl
    (by dsimp only [runEventOf, runInput, wsCall0]; rw [parseBundle_wsBundle]
        dsimp only [Option.map, Option.getD]; rw [bundleBlob_wsBundle_eq_c0In, ← rawRun0_in_eq]; rfl)
    (rawRun0_coins_eq.symm.trans rfl)
    (by dsimp only [runEventOf]; have h := rawExit_eq (k := 0) ⟨_, rfl⟩; rw [rawRun0_out_eq] at h; exact h.symm)
  have he1 : runEventOf wsCall1 (some (0, c1Out)) = ev1 := runEvent_eq_mk rfl rfl
    (rawRun1_in_eq.symm.trans rfl) (rawRun1_coins_eq.symm.trans rfl)
    (by dsimp only [runEventOf]; have h := rawExit_eq (k := 1) ⟨_, rfl⟩; rw [rawRun1_out_eq] at h; exact h.symm)
  have he2 : runEventOf wsCall2 (some (0, c2Out)) = ev2 := runEvent_eq_mk rfl rfl
    (rawRun2_in_eq.symm.trans rfl) (rawRun2_coins_eq.symm.trans rfl)
    (by dsimp only [runEventOf]; have h := rawExit_eq (k := 2) ⟨_, rfl⟩; rw [rawRun2_out_eq] at h; exact h.symm)
  have he3 : runEventOf wsCall3 (some (0, pt3Out)) = ev3 := runEvent_eq_mk rfl rfl
    (rawRun3_in_eq.symm.trans rfl) (rawRun3_coins_eq.symm.trans rfl)
    (by dsimp only [runEventOf]; have h := rawExit_eq (k := 3) ⟨_, rfl⟩; rw [rawRun3_out_eq] at h; exact h.symm)
  have he4 : runEventOf n20Call4 (some (0, pt4Out)) = ev4 := runEvent_eq_mk rfl rfl
    ev4_in_eq.symm ev4_coins_eq.symm ev4_exit_eq.symm
  have he5 : runEventOf n20Call5 (some (1, [])) = evStop := runEvent_eq_mk rfl rfl
    evStop_in_eq.symm evStop_coins_eq.symm rfl
  rw [he0, he1, he2, he3, he4, he5]

private theorem argv_init_bob : ["init", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", bundleDir] =
    (Cmd.init ⟨bobUuid, 1⟩ bundleDir).argv := by simp [Cmd.argv, Address.text, bobUuid, nat_repr_one]
private theorem argv_send_bob : ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] =
    (Cmd.send ⟨bobUuid, 1⟩).argv := by simp [Cmd.argv, Address.text, bobUuid, nat_repr_one]
private theorem argv_recv_alice : ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"] =
    (Cmd.recv ⟨aliceUuid, 1⟩).argv := by simp [Cmd.argv, Address.text, aliceUuid, nat_repr_one]

/-- Reduces `(cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned setup) H trace` to the six
`cliRunElf H addrs` runs (`n20Inp0..5` -> `n20Out0..5`) and `n20ValidStepFiles`. -/
theorem impl_half_real_of_six_calls_elf
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 files4 files5 : FileList)
    (hValid : n20ValidStepFiles files0 files1 files2 files3 files4 files5 = true)
    (hRun0 : cliRunElf H addrs n20Inp0 = some (n20Out0 files0))
    (hRun1 : cliRunElf H addrs (n20Inp1 files0) = some (n20Out1 files1))
    (hRun2 : cliRunElf H addrs (n20Inp2 files1) = some (n20Out2 files2))
    (hRun3 : cliRunElf H addrs n20Inp3 = some (n20Out3 files3))
    (hRun4 : cliRunElf H addrs (n20Inp4 files3) = some (n20Out4 files4))
    (hRun5 : cliRunElf H addrs (n20Inp5 files4) = some (n20Out5 files5)) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned setup) H trace := by
  have hValidCopy := hValid
  unfold n20ValidStepFiles at hValidCopy
  simp only [Bool.and_eq_true] at hValidCopy
  obtain ⟨⟨⟨⟨⟨hws, hv4⟩, _hv5⟩, helig3⟩, _⟩, hleaks4⟩ := hValidCopy
  unfold ValidStepFiles at hws
  simp only [Bool.and_eq_true] at hws
  have hv0 : validFileList files0 = true := hws.1.1.1.1.1.1.1.1.1.1
  have hv1 : validFileList files1 = true := hws.1.1.1.1.1.1.1.1.1.2
  have hv2 : validFileList files2 = true := hws.1.1.1.1.1.1.1.1.2
  have hv3 : validFileList files3 = true := hws.1.1.1.1.1.1.1.2
  have hs0 : hasNonEmptySession (scrubList files0) wsAliceSessPath = true := hws.1.1.1.2
  have hs1_sess : hasNonEmptySession (scrubList files1) wsAliceSessPath = true := hws.1.1.2
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  set r := compRecordsReal interp setup
  have ha : r.alice = "alice" := rfl
  have hb : r.bob = "bob" := rfl
  have hPin : CliSetupMatchesRealPinned setup (interp, realCliHooks) r :=
    cliSetupMatchesRealPinned_of_plausible setup setup_plausible hc hReal
  refine ⟨(interp, realCliHooks), r, hPin, ⟨hc, hReal⟩, ?_, n20Trace_invertsGuarded interp r⟩
  have hba : ("bob" : String) ≠ "alice" := by decide
  let a0 := wsAliceBaseList; let b0 := wsBobBaseList
  let a1 := scrubList files0; let a2 := scrubList files1; let a3 := scrubList files2
  let b3 := scrubList files3; let b4 := scrubList files4
  have hv_a1 := scrubList_valid hv0; have hv_a2 := scrubList_valid hv1
  have _hv_a3 := scrubList_valid hv2; have hv_b3 := scrubList_valid hv3
  have hv_b4 := scrubList_valid hv4
  let t0 := mkTurn (filesOf a0) (filesOf b0) [] false
  let t1 := mkTurn (filesOf a1) (filesOf b0) [] false
  let t2 := mkTurn (filesOf a2) (filesOf b0) [s1] false
  let t3 := mkTurn (filesOf a3) (filesOf b0) [s1, s2] false
  let t4 := mkTurn (filesOf a3) (filesOf b3) [s1, s2] false
  let t5 := mkTurn (filesOf a3) (filesOf b4) [s1, s2] false
  have hinit : CliTurn.init (initDirs interp r) = t0 := by
    unfold CliTurn.init t0 mkTurn; rw [initDirs_real_eq_wsBase hReal]
  change CliTraces (elfRel H) interp r (CliTurn.init (initDirs interp r)) trace
  rw [hinit, ← n20Trace_events_eq]
  have ht01 : t0.after r wsCall0 0 [] (filesOf files0) = t1 := by
    simpa [t0, t1, a1, show wsCall0.cmd = .init ⟨bobUuid, 1⟩ bundleDir from rfl] using
      after_alice_mkTurn hb (aDir := filesOf a0) (bDir := filesOf b0) (sent := []) (c := wsCall0) (out := []) rfl hv0
  have ht12 : t1.after r wsCall1 0 c1Out (filesOf files1) = t2 := by
    simpa [t1, t2, a2, show wsCall1.cmd = .send ⟨bobUuid, 1⟩ from rfl, sentBody_c1Out] using
      after_alice_mkTurn hb (aDir := filesOf a1) (bDir := filesOf b0) (sent := []) (c := wsCall1) (out := c1Out) rfl hv1
  have ht23 : t2.after r wsCall2 0 c2Out (filesOf files2) = t3 := by
    simpa [t2, t3, a3, show wsCall2.cmd = .send ⟨bobUuid, 1⟩ from rfl, sentBody_c2Out] using
      after_alice_mkTurn hb (aDir := filesOf a2) (bDir := filesOf b0) (sent := [s1]) (c := wsCall2) (out := c2Out) rfl hv2
  have ht34 : t3.after r wsCall3 0 pt3Out (filesOf files3) = t4 := after_bob_call3 ha hb hv3
  have ht45 : t4.after r n20Call4 0 pt4Out (filesOf files4) = t5 := after_bob_call4 ha hb hv3 helig3 hv4
  have hwsBundle_len : (wsBundle.files bundleDir).all (fun x => decide (x.2.length < 2 ^ 31)) = true :=
    List.all_eq_true.mpr fun x hx => decide_eq_true (wsBundle_flat x hx).2
  let Rel := elfRel H
  have hs5 : CliTraces Rel interp r t5
      [.env (.leak "bob" leakSeed0), .env (.leak "bob" leakSpqr),
       .run (runEventOf n20Call5 (some (1, [])))] :=
    CliTraces.step (leaks := [.env (.leak "bob" leakSeed0), .env (.leak "bob" leakSpqr)])
      (i := n20Inp5 files4)
      (leaksFrom_bob_call5 ha hv_b4 hleaks4 (filesOf a3) [s1, s2])
      (validCall5 ha hb hv_b4 (filesOf a3))
      (by simp only [t5, mkTurn, show n20Call5.party = "bob" from rfl, hba, ↓reduceIte, b4, n20Inp5]
          exact inputsFor_mkInpArgv _ n20Call5 b4 argv_recv_alice hv_b4 rfl rfl
            (by have := coins5N20_len; dsimp only [n20Call5]; omega))
      hRun5 (CliTraces.done _)
  have hs4 : CliTraces Rel interp r t4 _ :=
    CliTraces.step (leaks := []) (i := n20Inp4 files3) (fun _ h => nomatch h)
      (validCall4 ha hb hv_b3 (filesOf a3))
      (by simp only [t4, mkTurn, show n20Call4.party = "bob" from rfl, hba, ↓reduceIte, b3, n20Inp4]
          exact inputsFor_mkInpArgv _ n20Call4 b3 argv_recv_alice hv_b3 rfl rfl
            (by have := coins4N20_len; dsimp only [n20Call4]; omega))
      hRun4 (ht45.symm ▸ hs5)
  have hs3 : CliTraces Rel interp r t3 _ :=
    CliTraces.step (leaks := []) (i := n20Inp3) (fun _ h => nomatch h)
      (validCall3 ha hb (filesOf a3))
      (by simp only [t3, mkTurn, show wsCall3.party = "bob" from rfl, hba, ↓reduceIte, b0, n20Inp3, wsInp3]
          exact inputsFor_mkInpArgv _ wsCall3 b0 argv_recv_alice wsBobBaseList_valid rfl rfl
            (by have := coins3_len; dsimp only [wsCall3]; omega))
      hRun3 (ht34.symm ▸ hs4)
  have hs2 : CliTraces Rel interp r t2 _ :=
    CliTraces.step (leaks := []) (i := n20Inp2 files1) (fun _ h => nomatch h)
      (validCall_send ha hv_a2 hs1_sess (by decide) rfl coins2_len pt2_len_lt)
      (by simp only [t2, mkTurn, show wsCall2.party = "alice" from rfl, ↓reduceIte, a2, n20Inp2, wsInp2]
          exact inputsFor_mkInpArgv _ wsCall2 a2 argv_send_bob hv_a2 rfl rfl
            (by have := coins2_len; dsimp only [wsCall2]; omega))
      hRun2 (ht23.symm ▸ hs3)
  have hs1_tr : CliTraces Rel interp r t1 _ :=
    CliTraces.step (leaks := []) (i := n20Inp1 files0) (fun _ h => nomatch h)
      (validCall_send ha hv_a1 hs0 (by decide) rfl coins1_len pt1_len_lt)
      (by simp only [t1, mkTurn, show wsCall1.party = "alice" from rfl, ↓reduceIte, a1, n20Inp1, wsInp1]
          exact inputsFor_mkInpArgv _ wsCall1 a1 argv_send_bob hv_a1 rfl rfl
            (by have := coins1_len; dsimp only [wsCall1]; omega))
      hRun1 (ht12.symm ▸ hs2)
  exact CliTraces.step (leaks := []) (i := n20Inp0) (fun _ h => nomatch h)
    (validCall_init_real hReal wsAliceBaseList_valid wsAliceBaseList_no_sess rfl coins0_len)
    (by simp only [t0, mkTurn, show wsCall0.party = "alice" from rfl, ↓reduceIte, a0, n20Inp0, wsInp0]
        exact inputsFor_mkInpArgv _ wsCall0 a0 argv_init_bob wsAliceBaseList_valid wsBundle_paths_valid hwsBundle_len
          (by have := coins0_len; dsimp only [wsCall0]; omega))
    hRun0 (ht01.symm ▸ hs1_tr)

end Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.ImplTraceReal
