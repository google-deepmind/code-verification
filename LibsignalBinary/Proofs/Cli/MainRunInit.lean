/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit4 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.MainRun1b
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.MainRunInit3
import LibsignalBinary.Proofs.Cli.MainRunInit5

/-!
# `libsignal_cli::run` `Call::Init` Top Assembly (`Cli.MainRunInit`)

Composes the ProofLib V5 `Call::Init` pipeline (`MainRunInit1` through `MainRunInit5`):
- `run_b52_init_none_ok` (`me = none`, `B52 → B69 → B302`);
- `run_b52_init_some_ok` (`me = some (lName, lDev)`, `B52 → B60 → B97 → B228 → B253 → B126 / B302`),
  bridging all five bundle-read / parse / deserialize stages directly to
  `MainRunDefs.readBundleData?` and `HrmSpecs.handshakeInitiateSpec`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunInit

open Arm64
open Arm64.Process (ProcessOutcome)
open ProofLib.V4 (AllocaId Val)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToUninit fsTreeOwn)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (PublicKey IdentityKey ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.LinkBase (CliAllPlacement CliAllLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_CALL_PHYS IO_CALL_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (readU32LE splitId splitSigned kemPublicKeyDecode)
open LibsignalBinary.Proofs.Cli.StoresDefs (regIdFileBytes PATH_PHYS PATH_SLOTS)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropPlacement CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliCallOwn CliRunResultOwn StoresState StoresOwn
  PreKeyBundleData)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeInitiateSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps HrmEval handshakeInitiateSpec)
open LibsignalBinary.Proofs.Cli.MainRunDefs (idKeyFileBytes spkFileBytes kpkFileBytes opkFileBytes
  BundleAllValidRead bundleReadFileOpt readBundleData? CliMainRunLeafDeps VecU8Tail)
open LibsignalBinary.Proofs.Cli.MainRun1a (runWpBlock RunAbOk)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (run_b52_init_none_ok)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (INIT_READ5_PHYS INIT_READ5_SLOTS
  splitSigned_eq run_b52_to_b60_ok run_b60_to_b97_ok)
open LibsignalBinary.Proofs.Cli.MainRunInit3 (INIT_STAGE2B_PHYS INIT_STAGE2B_SLOTS
  run_b97_to_b228_ok)
open LibsignalBinary.Proofs.Cli.MainRunInit4 (INIT_STAGEB_PHYS INIT_STAGEB_SLOTS
  run_b228_to_b253_ok)
open LibsignalBinary.Proofs.Cli.MainRunInit5 (run_b253_to_end_ok)

/-! ## 1. Bundle Heap Budgets & Pure `readBundleData?` Bridging Lemmas -/

/-- Total physical heap cost of reading, parsing, and deserializing the 5-file bundle
before calling `libsignal_cli_handshake::initiate`. -/
@[expose] def INIT_BUNDLE_PHYS : Nat :=
  INIT_READ5_PHYS + INIT_STAGEB_PHYS

/-- Total VA-slot cost of reading, parsing, and deserializing the 5-file bundle
before calling `libsignal_cli_handshake::initiate`. -/
@[expose] def INIT_BUNDLE_SLOTS : Nat :=
  INIT_READ5_SLOTS + INIT_STAGEB_SLOTS

private theorem bundleReadFileOpt_len_lt64 {entries : FsPath → Option FsEntry}
    {bundleDir nameBytes content : List (BitVec 8)}
    (h : bundleReadFileOpt entries bundleDir nameBytes = some content) :
    content.length < 2 ^ 64 := by
  unfold bundleReadFileOpt at h
  cases hE : entries (normalizePath (AtomSep.cStringOfBytes (ParseDefs.pathBytes bundleDir nameBytes))) with
  | none =>
    rw [hE] at h; injection h with hEq; subst hEq; decide
  | some entry =>
    rw [hE] at h
    cases entry with
    | file bs =>
      dsimp only at h
      split_ifs at h with hCap
      injection h with hEq; subst hEq
      have : FILE_CAP < 2 ^ 64 := by decide
      omega
    | dir | opaqueFile _ | symlink _ | opaqueSymlink _ => cases h

private theorem readBundleData?_none_stage1 {entries : FsPath → Option FsEntry}
    {bundleDir : List (BitVec 8)} {rDev : BitVec 8}
    (h : bundleReadFileOpt entries bundleDir idKeyFileBytes = none ∨
      ∃ idBs err, bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs ∧
        decodeIdentityKey idBs = .error err) :
    readBundleData? entries bundleDir rDev = none := by
  unfold readBundleData?
  rcases h with hNone | ⟨idBs, err, hSome, hErr⟩
  · simp only [hNone, bind, Option.bind]
  · simp only [hSome, hErr, bind, Option.bind, Except.toOption]

private theorem readBundleData?_none_stage2a {entries : FsPath → Option FsEntry}
    {bundleDir idBs : List (BitVec 8)} {rDev : BitVec 8} {ik : IdentityKey}
    (hidRead : bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs)
    (hidDec : decodeIdentityKey idBs = .ok ik)
    (h : bundleReadFileOpt entries bundleDir regIdFileBytes = none ∨
      ∃ regBs, bundleReadFileOpt entries bundleDir regIdFileBytes = some regBs ∧
        readU32LE regBs = none) :
    readBundleData? entries bundleDir rDev = none := by
  unfold readBundleData?
  rcases h with hNone | ⟨regBs, hSome, hErr⟩
  · simp only [hidRead, hidDec, hNone, bind, Option.bind, Except.toOption]
  · simp only [hidRead, hidDec, hSome, hErr, bind, Option.bind, Except.toOption]

private theorem readBundleData?_none_stage2b {entries : FsPath → Option FsEntry}
    {bundleDir idBs regBs : List (BitVec 8)} {rDev : BitVec 8}
    {ik : IdentityKey} {regId : BitVec 32}
    (hidRead : bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs)
    (hidDec : decodeIdentityKey idBs = .ok ik)
    (hregRead : bundleReadFileOpt entries bundleDir regIdFileBytes = some regBs)
    (hru : readU32LE regBs = some regId)
    (h : bundleReadFileOpt entries bundleDir spkFileBytes = none ∨
      (∃ spkFile, bundleReadFileOpt entries bundleDir spkFileBytes = some spkFile ∧
        (splitSigned spkFile = none ∨
          ((∃ a b c, splitSigned spkFile = some (a, b, c)) ∧
           (bundleReadFileOpt entries bundleDir kpkFileBytes = none ∨
            (∃ kpkFile, bundleReadFileOpt entries bundleDir kpkFileBytes = some kpkFile ∧
              (splitSigned kpkFile = none ∨
                ((∃ d e f, splitSigned kpkFile = some (d, e, f)) ∧
                 (bundleReadFileOpt entries bundleDir opkFileBytes = none ∨
                  (∃ opkFile, bundleReadFileOpt entries bundleDir opkFileBytes = some opkFile ∧
                    opkFile ≠ [] ∧
                    (splitId opkFile = none ∨
                      ∃ opkId opkKeyRaw err, splitId opkFile = some (opkId, opkKeyRaw) ∧
                        PublicKey.deserialize opkKeyRaw = .error err))))))))))) :
    readBundleData? entries bundleDir rDev = none := by
  unfold readBundleData?
  rcases h with hSpkN | ⟨spkFile, hSpkS, hSpkR⟩
  · simp only [hidRead, hidDec, hregRead, hru, hSpkN, bind, Option.bind, Except.toOption]
  · rcases hSpkR with hSpkSplitN | ⟨⟨a, b, c, hSpkSplitS⟩, hKpk⟩
    · simp only [hidRead, hidDec, hregRead, hru, hSpkS, hSpkSplitN, bind, Option.bind, Except.toOption]
    · rcases hKpk with hKpkN | ⟨kpkFile, hKpkS, hKpkR⟩
      · simp only [hidRead, hidDec, hregRead, hru, hSpkS, hSpkSplitS, hKpkN, bind, Option.bind, Except.toOption]
      · rcases hKpkR with hKpkSplitN | ⟨⟨d, e, f, hKpkSplitS⟩, hOpk⟩
        · simp only [hidRead, hidDec, hregRead, hru, hSpkS, hSpkSplitS, hKpkS, hKpkSplitN,
            bind, Option.bind, Except.toOption]
        · rcases hOpk with hOpkN | ⟨opkFile, hOpkS, hOpkNe, hOpkR⟩
          · simp only [hidRead, hidDec, hregRead, hru, hSpkS, hSpkSplitS, hKpkS, hKpkSplitS, hOpkN,
              bind, Option.bind, Except.toOption]
          · have hEmpty : opkFile.isEmpty = false := by
              cases opkFile with
              | nil => exact absurd rfl hOpkNe
              | cons _ _ => rfl
            rcases hOpkR with hIdN | ⟨opkId, opkKeyRaw, err, hIdS, hDesE⟩
            · simp only [hidRead, hidDec, hregRead, hru, hSpkS, hSpkSplitS, hKpkS, hKpkSplitS,
                hOpkS, hEmpty, Bool.false_eq_true, ↓reduceIte, hIdN, bind, Option.bind, Except.toOption]
            · simp only [hidRead, hidDec, hregRead, hru, hSpkS, hSpkSplitS, hKpkS, hKpkSplitS,
                hOpkS, hEmpty, Bool.false_eq_true, ↓reduceIte, hIdS, hDesE, bind, Option.bind, Except.toOption]

private theorem readBundleData?_none_stageB {entries : FsPath → Option FsEntry}
    {bundleDir idBs regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile : List (BitVec 8)}
    {rDev : BitVec 8} {ik : IdentityKey} {regId spkId kpkId : BitVec 32}
    {optId : Option (BitVec 32)} {optPk : Option PublicKey}
    (hidRead : bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs)
    (hidDec : decodeIdentityKey idBs = .ok ik)
    (hregRead : bundleReadFileOpt entries bundleDir regIdFileBytes = some regBs)
    (hru : readU32LE regBs = some regId)
    (hspkRead : bundleReadFileOpt entries bundleDir spkFileBytes = some spkFile)
    (hspkSplit : splitSigned spkFile = some (spkId, spkKeyRaw, spkSig))
    (hkpkRead : bundleReadFileOpt entries bundleDir kpkFileBytes = some kpkFile)
    (hkpkSplit : splitSigned kpkFile = some (kpkId, kpkKeyRaw, kpkSig))
    (hopkRead : bundleReadFileOpt entries bundleDir opkFileBytes = some opkFile)
    (hOpt : (opkFile = [] ∧ optId = none ∧ optPk = none) ∨
      (∃ opkId opkKeyRaw opkPk, opkFile ≠ [] ∧
        splitId opkFile = some (opkId, opkKeyRaw) ∧
        PublicKey.deserialize opkKeyRaw = .ok opkPk ∧
        optId = some opkId ∧ optPk = some opkPk))
    (h : (∃ err, PublicKey.deserialize spkKeyRaw = .error err) ∨
      ((∃ spkPk, PublicKey.deserialize spkKeyRaw = .ok spkPk) ∧
       (∃ err, kemPublicKeyDecode kpkKeyRaw = .error err))) :
    readBundleData? entries bundleDir rDev = none := by
  unfold readBundleData?
  rcases hOpt with ⟨rfl, rfl, rfl⟩ | ⟨opkId, opkKeyRaw, opkPk, hOpkNe, hIdS, hDesOk, rfl, rfl⟩
  · rcases h with ⟨err, hSpkE⟩ | ⟨⟨spkPk, hSpkOk⟩, ⟨err, hKemE⟩⟩
    · simp only [hidRead, hidDec, hregRead, hru, hspkRead, hspkSplit, hkpkRead, hkpkSplit, hopkRead,
        List.isEmpty_nil, ↓reduceIte, hSpkE, bind, Option.bind, Except.toOption]
    · simp only [hidRead, hidDec, hregRead, hru, hspkRead, hspkSplit, hkpkRead, hkpkSplit, hopkRead,
        List.isEmpty_nil, ↓reduceIte, hSpkOk, hKemE, bind, Option.bind, Except.toOption]
  · have hEmpty : opkFile.isEmpty = false := by
      cases opkFile with
      | nil => exact absurd rfl hOpkNe
      | cons _ _ => rfl
    rcases h with ⟨err, hSpkE⟩ | ⟨⟨spkPk, hSpkOk⟩, ⟨err, hKemE⟩⟩
    · simp only [hidRead, hidDec, hregRead, hru, hspkRead, hspkSplit, hkpkRead, hkpkSplit, hopkRead,
        hEmpty, Bool.false_eq_true, ↓reduceIte, hIdS, hDesOk, hSpkE, bind, Option.bind, Except.toOption]
    · simp only [hidRead, hidDec, hregRead, hru, hspkRead, hspkSplit, hkpkRead, hkpkSplit, hopkRead,
        hEmpty, Bool.false_eq_true, ↓reduceIte, hIdS, hDesOk, hSpkOk, hKemE, bind, Option.bind, Except.toOption]

private theorem readBundleData?_some_all {entries : FsPath → Option FsEntry}
    {bundleDir idBs regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile kpkRaw : List (BitVec 8)}
    {rDev : BitVec 8} {ik : IdentityKey} {spkPk : PublicKey} {regId spkId kpkId : BitVec 32}
    {optId : Option (BitVec 32)} {optPk : Option PublicKey}
    (hidRead : bundleReadFileOpt entries bundleDir idKeyFileBytes = some idBs)
    (hidDec : decodeIdentityKey idBs = .ok ik)
    (hregRead : bundleReadFileOpt entries bundleDir regIdFileBytes = some regBs)
    (hru : readU32LE regBs = some regId)
    (hspkRead : bundleReadFileOpt entries bundleDir spkFileBytes = some spkFile)
    (hspkSplit : splitSigned spkFile = some (spkId, spkKeyRaw, spkSig))
    (hkpkRead : bundleReadFileOpt entries bundleDir kpkFileBytes = some kpkFile)
    (hkpkSplit : splitSigned kpkFile = some (kpkId, kpkKeyRaw, kpkSig))
    (hopkRead : bundleReadFileOpt entries bundleDir opkFileBytes = some opkFile)
    (hOpt : (opkFile = [] ∧ optId = none ∧ optPk = none) ∨
      (∃ opkId opkKeyRaw opkPk, opkFile ≠ [] ∧
        splitId opkFile = some (opkId, opkKeyRaw) ∧
        PublicKey.deserialize opkKeyRaw = .ok opkPk ∧
        optId = some opkId ∧ optPk = some opkPk))
    (hspkOk : PublicKey.deserialize spkKeyRaw = .ok spkPk)
    (hkemOk : kemPublicKeyDecode kpkKeyRaw = .ok kpkRaw) :
    readBundleData? entries bundleDir rDev = some {
      registrationId := regId
      deviceId := rDev
      preKeyId := optId
      preKeyPublic := optPk
      signedPreKeyId := spkId
      signedPreKeyPublic := spkPk
      signedPreKeySig := spkSig
      kyberPreKeyId := kpkId
      kyberPreKeyPublicRaw := kpkRaw
      kyberPreKeySig := kpkSig
      identityKey := ik
    } := by
  unfold readBundleData?
  rcases hOpt with ⟨rfl, rfl, rfl⟩ | ⟨opkId, opkKeyRaw, opkPk, hOpkNe, hIdS, hDesOk, rfl, rfl⟩
  · simp only [hidRead, hidDec, hregRead, hru, hspkRead, hspkSplit, hkpkRead, hkpkSplit, hopkRead,
      List.isEmpty_nil, ↓reduceIte, hspkOk, hkemOk, bind, Option.bind, Except.toOption]
  · have hEmpty : opkFile.isEmpty = false := by
      cases opkFile with
      | nil => exact absurd rfl hOpkNe
      | cons _ _ => rfl
    simp only [hidRead, hidDec, hregRead, hru, hspkRead, hspkSplit, hkpkRead, hkpkSplit, hopkRead,
      hEmpty, Bool.false_eq_true, ↓reduceIte, hIdS, hDesOk, hspkOk, hkemOk, bind, Option.bind, Except.toOption]

/-! ## 2. Top `Call::Init` Arm Theorems (`me = none` and `me = some`) -/

/-- `Call::Init` when `me = none` (`lCapW = vecNoneNicheWord`): delegates to
`MainRunInit1.run_b52_init_none_ok`. -/
theorem run_b52_init_none_arm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (sretPtr callPtr storesPtr lPtr : BitVec 64)
    (rName bundleDir : List (BitVec 8)) (rDev : BitVec 8)
    (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hRet : (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ ptsToUninit callPtr 56 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsToUninit (ab 0) 10736 ∗ ptsToUninit sretPtr 344 ∗
      CliCallOwn m.Block callPtr .full (.init rName rDev bundleDir) ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 52
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 vecNoneNicheWord,
         Val.int .w64 callPtr, Val.int .w64 lPtr] :=
  run_b52_init_none_ok m sretPtr callPtr storesPtr lPtr rName bundleDir rDev st pa sa F
    hpl_d hctx_d hrt hm hAbBnd hsret hStack hRet

private theorem init_read5_phys_ge :
    (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) +
    ((PATH_PHYS + IO_CALL_PHYS + Nat.max (mallocPhysCost 22) (mallocPhysCost 14)) +
    INIT_STAGE2B_PHYS) ≤ INIT_READ5_PHYS := by
  dsimp only [INIT_READ5_PHYS, INIT_STAGE2B_PHYS]
  have hLe : mallocPhysCost 14 ≤ mallocPhysCost 22 := by decide
  have h1 : Nat.max (mallocPhysCost 22) (mallocPhysCost 14) ≤ mallocPhysCost 22 :=
    Nat.max_le.mpr ⟨Nat.le_refl _, hLe⟩
  have h2 : Nat.max (mallocPhysCost 22) (2 * mallocPhysCost 14) ≤ mallocPhysCost 22 + 2 * mallocPhysCost 14 :=
    Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  omega

private theorem init_read5_slots_ge :
    (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) +
    ((PATH_SLOTS + IO_CALL_SLOTS + Nat.max (mallocSlotsCost 22) (mallocSlotsCost 14)) +
    INIT_STAGE2B_SLOTS) ≤ INIT_READ5_SLOTS := by
  dsimp only [INIT_READ5_SLOTS, INIT_STAGE2B_SLOTS]
  have hLe : mallocSlotsCost 14 ≤ mallocSlotsCost 22 := by decide
  have h1 : Nat.max (mallocSlotsCost 22) (mallocSlotsCost 14) ≤ mallocSlotsCost 22 :=
    Nat.max_le.mpr ⟨Nat.le_refl _, hLe⟩
  have h2 : Nat.max (mallocSlotsCost 22) (2 * mallocSlotsCost 14) ≤ mallocSlotsCost 22 + 2 * mallocSlotsCost 14 :=
    Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  omega

private theorem budget_init_weaken {c1 c2 c3 c4 c5 R cur fl : Nat}
    (hR : c1 + (c2 + c3) ≤ R) (hIn : R + c4 + c5 ≤ cur) (hFl : fl ≤ cur - (R + c4 + c5)) :
    (c1 + (c2 + (c3 + (c4 + c5))) ≤ cur) ∧ (fl ≤ cur - (c1 + (c2 + (c3 + (c4 + c5))))) := by
  omega

private theorem budget_step {c rem x fl : Nat} (hIn : c + rem ≤ x) (hFl : fl ≤ x - (c + rem)) :
    c ≤ x ∧ fl ≤ x - c ∧ (∀ x', x - c ≤ x' → rem ≤ x' ∧ fl ≤ x' - rem) :=
  ⟨by omega, by omega, fun _ _ => ⟨by omega, by omega⟩⟩

private theorem stack_init_to_end {m1 m2 m3 maxC : Nat}
    (h : 8600 + m1 + m2 + m3 ≤ maxC) :
    96 + m3 ≤ maxC := by
  omega

/-- Full `Call::Init` arm when `me = some (lName, lDev)`: reads, parses, and deserializes the
5-file peer bundle, then either unwinds cleanly on `readBundleData? = none` or runs
`libsignal_cli_handshake::initiate` and finishes through `B126` (`ok`) or `B302` (`err`). -/
theorem run_b52_init_some_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv abortPre : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (F_sha : ShaCompress) (K : MlKem)
    (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (ext : CliExtProtocol onExit pl ctx m F_sha K ops abortPre)
    (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hinit :
      ∀ sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
        dqR dqL dqB dqFs dqTape dqSp tree rName rDev lName lDev
        chIdOwn chIdPeers chSess bundle tape pa sa,
        AtomSep.AbiCallOk onExit (pl.symAddr handshakeInitiateSym) ctx
          (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr
            bundlePtr nextPtr dqR dqL dqB dqFs dqTape dqSp tree rName rDev lName lDev
            chIdOwn chIdPeers chSess bundle tape pa sa))
    (sretPtr callPtr storesPtr lPtr nextPtr : BitVec 64)
    (lCap paCur saCur physFloor slotsFloor : Nat)
    (padMe7 : List (BitVec 8)) (dqFs dqTape : Dfrac) (tree : FsTree)
    (rName bundleDir lName tape : List (BitVec 8)) (rDev lDev : BitVec 8)
    (st : StoresState) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0)
    (hstores_bnd : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hStack : 8600 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ maxCallee ∧
      hops.hrmStack ≤ maxCallee)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64) (hlBnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hpadMe7 : padMe7.length = 7)
    (hbv : BundleAllValidRead tree bundleDir)
    (hInitDom : ∀ b, readBundleData? tree.entries bundleDir rDev = some b →
      hops.initDom tree rName rDev lName lDev st.identityOwn st.identityPeers st.sessions b tape)
    (hPaIn : INIT_BUNDLE_PHYS + hops.initPhys ≤ paCur)
    (hSaIn : INIT_BUNDLE_SLOTS + hops.initSlots ≤ saCur)
    (hPaFl : physFloor ≤ paCur - (INIT_BUNDLE_PHYS + hops.initPhys))
    (hSaFl : slotsFloor ≤ saCur - (INIT_BUNDLE_SLOTS + hops.initSlots))
    (hPost :
      match readBundleData? tree.entries bundleDir rDev with
      | none =>
        ∀ pa' sa', physFloor ≤ pa' → slotsFloor ≤ sa' →
          (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
            ptsToUninit storesPtr 320 ∗ ptsToUninit callPtr 56 ∗
            CoinsState pl dqTape nextPtr tape ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
            m.Heap pa' sa' ∗ F) ⊢ retPost []
      | some bundle =>
        match hops.initEval tree.entries rName rDev lName lDev
            st.identityOwn st.identityPeers st.sessions bundle tape with
        | .panic => True
        | .err =>
          ∀ pa' sa' np' tp', physFloor ≤ pa' → slotsFloor ≤ sa' →
            (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
              ptsToUninit storesPtr 320 ∗ ptsToUninit callPtr 56 ∗
              CoinsState pl dqTape np' tp' ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
              m.Heap pa' sa' ∗ F) ⊢ retPost []
        | .ok (cIdOwn, cIdPeers, cSess) =>
          let st' : StoresState :=
            { st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess }
          ∀ pa' sa' np' tp', physFloor ≤ pa' → slotsFloor ≤ sa' →
            (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr (some (st', [])) ∗
              ptsToUninit storesPtr 320 ∗ ptsToUninit callPtr 56 ∗
              CoinsState pl dqTape np' tp' ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
              m.Heap pa' sa' ∗ F) ⊢ retPost []) :
    (ctx ∗ ptsToUninit (ab 0) 464 ∗
      ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
      ptsToUninit (ab 0 + 480#64) 10256 ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full (.init rName rDev bundleDir) ∗
      StoresOwn pl m.Block storesPtr .full st ∗
      CoinsState pl dqTape nextPtr tape ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
      (if (match readBundleData? tree.entries bundleDir rDev with
           | none => (HrmEval.err : HrmEval (StoresState × List (BitVec 8)))
           | some b =>
             match hops.initEval tree.entries rName rDev lName lDev
                 st.identityOwn st.identityPeers st.sessions b tape with
             | .panic => .panic
             | .err => .err
             | .ok (cIdOwn, cIdPeers, cSess) =>
               .ok ({ st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess }, [])).isPanic
        then abortEnv else emp) ∗
      m.Heap paCur saCur ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 52
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 callPtr, Val.int .w64 lPtr] := by
  have ⟨hP0, hFlP0⟩ :=
    budget_init_weaken (c4 := INIT_STAGEB_PHYS) (c5 := hops.initPhys)
      init_read5_phys_ge hPaIn hPaFl
  have ⟨hS0, hFlS0⟩ :=
    budget_init_weaken (c4 := INIT_STAGEB_SLOTS) (c5 := hops.initSlots)
      init_read5_slots_ge hSaIn hSaFl
  have ⟨hP1, hFlP1, hNextP1⟩ := budget_step hP0 hFlP0
  have ⟨hS1, hFlS1, hNextS1⟩ := budget_step hS0 hFlS0
  set abortOpt : SepProp :=
    if (match readBundleData? tree.entries bundleDir rDev with
        | none => (HrmEval.err : HrmEval (StoresState × List (BitVec 8)))
        | some b =>
          match hops.initEval tree.entries rName rDev lName lDev
              st.identityOwn st.identityPeers st.sessions b tape with
          | .panic => .panic
          | .err => .err
          | .ok (cIdOwn, cIdPeers, cSess) =>
            .ok ({ st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess }, [])).isPanic
    then abortEnv else emp
  have hErrClose (hNone : readBundleData? tree.entries bundleDir rDev = none)
      (pa' sa' : Nat) (hpa' : physFloor ≤ pa') (hsa' : slotsFloor ≤ sa') :
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ ptsToUninit callPtr 56 ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗
        (CoinsState pl dqTape nextPtr tape ∗ abortOpt ∗ F)) ⊢ retPost [] := by
    have hAbEmp : abortOpt = emp := by
      dsimp only [abortOpt]; rw [hNone]; rfl
    rw [hNone] at hPost; dsimp only at hPost
    rw [hAbEmp]
    exact Entails.trans (by simp only [AtomSep.emp_sepConj]; sep_perm) (hPost pa' sa' hpa' hsa')
  -- Stage 1 (`B52 → B60`): unpack `CliCallOwn`, read & decode `identity-key`.
  refine Entails.trans (by sep_perm)
    (run_b52_to_b60_ok m F_sha K ops ext deps sretPtr callPtr storesPtr lPtr
      lCap paCur saCur physFloor slotsFloor padMe7 dqFs tree rName bundleDir lName rDev lDev st
      (CoinsState pl dqTape nextPtr tape ∗ abortOpt ∗ F)
      hpl hctx hrt hm hAb hsret hStack.1 hlLe hl63 hlNe hlBnd hpadMe7 hbv
      hP1 hS1 hFlP1 hFlS1
      (fun hE pa' sa' hpa' hsa' => hErrClose (readBundleData?_none_stage1 hE) pa' sa' hpa' hsa')
      ?_)
  intro idBs ik bCap bPtr pa1 sa1 hidRead hidDec hbLe hb63 hbNe hbBnd hpa1 hsa1 qTail
  have ⟨hP1', hFlP1'⟩ := hNextP1 pa1 (Nat.le_trans (Nat.sub_le_sub_left (Nat.le_add_right _ _) _) hpa1)
  have ⟨hS1', hFlS1'⟩ := hNextS1 sa1 (Nat.le_trans (Nat.sub_le_sub_left (Nat.le_add_right _ _) _) hsa1)
  have ⟨hP2, hFlP2, hNextP2⟩ := budget_step hP1' hFlP1'
  have ⟨hS2, hFlS2, hNextS2⟩ := budget_step hS1' hFlS1'
  -- Stage 2a (`B60 → B97`): read & parse `registration-id`.
  refine Entails.trans (by sep_perm)
    (run_b60_to_b97_ok m deps sretPtr storesPtr lPtr bPtr lCap bCap pa1 sa1 physFloor slotsFloor
      qTail dqFs tree rName bundleDir lName rDev ik st
      (ptsToUninit callPtr 56 ∗ CoinsState pl dqTape nextPtr tape ∗ abortOpt ∗ F)
      hpl hctx hrt hm hAb hsret hStack.1 hlLe hl63 hlNe hbLe hb63 hbNe hbBnd hbv
      hP2 hS2 hFlP2 hFlS2
      (fun hE pa' sa' hpa' hsa' =>
        Entails.trans (by sep_perm)
          (hErrClose (readBundleData?_none_stage2a hidRead hidDec hE) pa' sa' hpa' hsa'))
      ?_)
  intro regBs regId rCap rPtr pa2 sa2 hregRead hru hreg4 hrLe hr63 hrNe hrBnd hpa2 hsa2
  have ⟨hP2', hFlP2'⟩ := hNextP2 pa2 (Nat.le_trans (Nat.sub_le_sub_left (Nat.le_add_right _ _) _) hpa2)
  have ⟨hS2', hFlS2'⟩ := hNextS2 sa2 (Nat.le_trans (Nat.sub_le_sub_left (Nat.le_add_right _ _) _) hsa2)
  have ⟨hP3, hFlP3, hNextP3⟩ := budget_step hP2' hFlP2'
  have ⟨hS3, hFlS3, hNextS3⟩ := budget_step hS2' hFlS2'
  -- Stage 2b (`B97 → B228`): read & split `signed-pre-key`, `kyber-pre-key`, optional `one-time-pre-key`.
  refine Entails.trans (by sep_perm)
    (run_b97_to_b228_ok m deps ext.public_key_deserialize_ok sretPtr storesPtr rPtr lPtr bPtr
      rCap lCap bCap pa2 sa2 physFloor slotsFloor qTail dqFs tree rName bundleDir lName regBs rDev regId ik st
      (ptsToUninit callPtr 56 ∗ CoinsState pl dqTape nextPtr tape ∗ abortOpt ∗ F)
      hpl hctx hrt hm hAb hsret hStack.1 hru hreg4 hrLe hr63 hrNe hlLe hl63 hlNe hbLe hb63 hbNe hbBnd hbv
      hP3 hS3 hFlP3 hFlS3
      (fun hE pa' sa' hpa' hsa' =>
        Entails.trans (by sep_perm)
          (hErrClose (readBundleData?_none_stage2b hidRead hidDec hregRead hru hE) pa' sa' hpa' hsa'))
      ?_)
  intro spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile spkId kpkId optId optPk
    kCap sCap kPtr sPtr pa6 sa6 hspkRead hspkSplit hkpkRead hkpkSplit hopkRead hOpt
    hkLe hk63 hkNe hkBnd hsLe hs63 hsNe hsBnd hpa6 hsa6
  have ⟨hP3', hFlP3'⟩ := hNextP3 pa6 hpa6
  have ⟨hS3', hFlS3'⟩ := hNextS3 sa6 hsa6
  have ⟨hP4, hFlP4, hNextP4⟩ := budget_step hP3' hFlP3'
  have ⟨hS4, hFlS4, hNextS4⟩ := budget_step hS3' hFlS3'
  have hOptRel : (opkFile = [] ∧ optId = none ∧ optPk = none) ∨
      (∃ opkId opkPk, opkFile ≠ [] ∧ optId = some opkId ∧ optPk = some opkPk) :=
    match hOpt with
    | Or.inl h => Or.inl h
    | Or.inr ⟨opkId, _, opkPk, hNe, _, _, hI, hP⟩ => Or.inr ⟨opkId, opkPk, hNe, hI, hP⟩
  -- Stage B (`B228 → B253`): deserialize `spkKeyRaw` and `kpkKeyRaw`, copy 64 B sigs, relocate OPK.
  refine Entails.trans (by sep_perm)
    (run_b228_to_b253_ok m deps ext.public_key_deserialize_ok sretPtr storesPtr kPtr sPtr rPtr lPtr bPtr
      kCap sCap rCap lCap bCap pa6 sa6 physFloor slotsFloor qTail dqFs tree
      rName bundleDir lName regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile
      rDev regId spkId kpkId optId optPk ik st
      (ptsToUninit callPtr 56 ∗ CoinsState pl dqTape nextPtr tape ∗ abortOpt ∗ F)
      hpl hctx hrt hm hAb hsret hStack.1 hspkSplit hkpkSplit hOptRel
      (bundleReadFileOpt_len_lt64 hopkRead)
      hkLe hk63 hkNe hkBnd hsLe hs63 hsNe hsBnd hrLe hr63 hrNe hlLe hl63 hlNe hbLe hb63 hbNe
      hP4 hS4 hFlP4 hFlS4
      (fun hE pa' sa' hpa' hsa' =>
        Entails.trans (by sep_perm)
          (hErrClose (readBundleData?_none_stageB hidRead hidDec hregRead hru
            hspkRead hspkSplit hkpkRead hkpkSplit hopkRead hOpt hE) pa' sa' hpa' hsa'))
      ?_)
  intro spkPk kpkRaw spkSigBuf kpkBoxPtr kpkSigBuf hspkOk hkemOk
    hSpkNe hSpkBnd hRaw63 hBoxNe hBoxBnd hKpkNe hKpkBnd
  have ⟨hP5, hFlP5⟩ := hNextP4 _ (Nat.le_refl _)
  have ⟨hS5, hFlS5⟩ := hNextS4 _ (Nat.le_refl _)
  let bundle : PreKeyBundleData :=
    { registrationId := regId, deviceId := rDev, preKeyId := optId, preKeyPublic := optPk,
      signedPreKeyId := spkId, signedPreKeyPublic := spkPk, signedPreKeySig := spkSig,
      kyberPreKeyId := kpkId, kyberPreKeyPublicRaw := kpkRaw, kyberPreKeySig := kpkSig,
      identityKey := ik }
  have hBundleEq : readBundleData? tree.entries bundleDir rDev = some bundle :=
    readBundleData?_some_all hidRead hidDec hregRead hru hspkRead hspkSplit
      hkpkRead hkpkSplit hopkRead hOpt hspkOk hkemOk
  have hAbEq : abortOpt =
      if (hops.initEval tree.entries rName rDev lName lDev
          st.identityOwn st.identityPeers st.sessions bundle tape).isPanic
      then abortEnv else emp := by
    dsimp only [abortOpt]
    rw [hBundleEq]; dsimp only
    refine congrArg (fun b => if b = true then abortEnv else emp) ?_
    clear *-
    cases hops.initEval tree.entries rName rDev lName lDev
        st.identityOwn st.identityPeers st.sessions bundle tape with
    | panic => rfl
    | err => rfl
    | ok v => rcases v with ⟨_, _, _⟩; rfl
  rw [hAbEq]
  -- Stage C (`B253 → B126 / B302`): marshal `localAddr` & `PreKeyBundleOwn`, call `handshake::initiate`.
  refine Entails.trans (by sep_perm)
    (run_b253_to_end_ok m hops hinit storesPtr sretPtr spkSigBuf kpkBoxPtr kpkSigBuf kPtr sPtr rPtr lPtr bPtr nextPtr
      kCap sCap rCap lCap bCap (pa6 - INIT_STAGEB_PHYS) (sa6 - INIT_STAGEB_SLOTS) physFloor slotsFloor
      qTail dqFs dqTape tree rName bundleDir lName spkSig kpkRaw kpkSig tape padMe7 rDev lDev
      regId spkId kpkId optId optPk spkPk ik st (ptsToUninit callPtr 56 ∗ F)
      hpl hctx hrt hm hAb hsret hstores_nz hstores_al hstores_bnd ⟨stack_init_to_end hStack.1, hStack.2⟩
      (splitSigned_eq hspkSplit).2.2.1 hSpkNe hSpkBnd
      (splitSigned_eq hkpkSplit).2.2.1 hKpkNe hKpkBnd
      hRaw63 hBoxNe hBoxBnd hk63 hs63 hr63 hlLe hl63 hlNe hlBnd hbLe hb63 hbNe hpadMe7 rfl
      (hInitDom bundle hBundleEq)
      hP5 hS5 hFlP5 hFlS5
      ?_)
  rw [hBundleEq] at hPost; dsimp only at hPost
  dsimp only [bundle] at hPost ⊢
  cases hEv : hops.initEval tree.entries rName rDev lName lDev st.identityOwn st.identityPeers st.sessions
      { registrationId := regId, deviceId := rDev, preKeyId := optId, preKeyPublic := optPk,
        signedPreKeyId := spkId, signedPreKeyPublic := spkPk, signedPreKeySig := spkSig,
        kyberPreKeyId := kpkId, kyberPreKeyPublicRaw := kpkRaw, kyberPreKeySig := kpkSig,
        identityKey := ik } tape with
  | panic => trivial
  | err =>
    rw [hEv] at hPost; dsimp only at hPost ⊢
    intro pa' sa' np' tp' hpa' hsa'
    exact Entails.trans (by sep_perm) (hPost pa' sa' np' tp' hpa' hsa')
  | ok res =>
    rcases res with ⟨cIdOwn, cIdPeers, cSess⟩
    rw [hEv] at hPost; dsimp only at hPost ⊢
    intro pa' sa' np' tp' hpa' hsa'
    exact Entails.trans (by sep_perm) (hPost pa' sa' np' tp' hpa' hsa')

end LibsignalBinary.Proofs.Cli.MainRunInit
