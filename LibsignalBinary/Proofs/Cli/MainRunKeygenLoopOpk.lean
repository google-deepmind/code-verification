/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
import VerifiedLibraries.Mallocng
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.MainRunInit1
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli::run` `Call::Keygen` Loop Body — OPK Half (`Cli.MainRunKeygenLoopOpk`)

Proves the first half of the `for i in 1..=n` loop body (`cliRunAtom + 0x1c70..+0x1cd8`):
`KeyPair::generate` → `PreKeyRecord::new` → `OneTimePreKeyFiles::save` →
`PublicFiles::one_time_pre_key`, preserving `PreKeyRecordOwn` live at `spF + 0x380` into
`KeygenMidLoopInv`. Carves the 104-byte sub-atom `cliRunSub1c70Atom` (`+0x1c70..+0x1cd8`) from
`cliRunAtom`, joins the `32`-byte consumed coin prefix, reclaims temporary `KeyPairAt` and
`ResultNeg2AnyErrOwn` slots, and preserves the `130k`/`65k` `DeserHeap0` budget.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunKeygenLoopOpk

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent CalleeSavedPreserved Dfrac Entails Reaches ReachesAt
  GName MachineRegs CodeAtomLoaded regsOwn StackBelow
  emp ptsTo ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add
  sepExists_elim sepExists_intro sepConj_assoc pure_sepConj_elim_left pure_sepConj_intro_left
)
open Carbon.ObjLink (CodeAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngBlock)
open CryptoGames.LibsignalSession (PublicKey KeyPair)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word KeyPairAt PublicKeyAt PrivateKeyAt PreKeyRecordOwn ResultNeg2AnyErrOwn
)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  preKeyRecordNewSym PREKEY_NEW_POOL_PHYS PREKEY_NEW_POOL_SLOTS6400
  preKeyRecordNewDeserSpec_frameX16 preKeyRecordNewDeserSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (DirOwn StoresState StoresOwn)
open LibsignalBinary.Proofs.Cli.StoresDefs (oneTimePreKeysDirBytes dirUpsert_length_le)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_forget_ptsTo reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  checkSubCodeAtom shiftAtomPl shiftAtomPl_no_veneers
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllPlacement CliAllLoadedCtx cliRunAtom)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (
  reaches_enter_cliRunSub reaches_exit_cliRunSub liftRunSymOk liftRunAtomOk
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (
  CliKeygenPlacement CliKeygenLoadedCtx
  cliOneTimePreKeyFilesSaveAtom cliPublicFilesOneTimePreKeyAtom
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  ITER_POOL_PHYS ITER_POOL_SLOTS6400 DECIMAL_POOL_PHYS DECIMAL_POOL_SLOTS6400
  dirPutStringPoolPhys dirPutStringPoolSlots6400 pathPoolPhys pathPoolSlots6400
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  CLI_RUN_KEYGEN_LOOP_HDR_OFF CLI_RUN_KEYGEN_MID_LOOP_OFF
  curveKeyPairGenerateSym keygenCoinsOff keygenCurveKeyPair tapeSliceVec
  keygenStoresAfterPrelude keygenStepOpkStores keygenStepKyberStores keygenStoresPrefix
  opkSavePoolPhys opkSavePoolSlots6400 pubOpkPoolPhys pubOpkPoolSlots6400
  keyPairGenerateSpec_frameX16 keyPairGenerateSpec_frameX30
  cliOneTimePreKeyFilesSaveDeserSpec_frameX16 cliOneTimePreKeyFilesSaveDeserSpec_frameX30
  cliPublicFilesOneTimePreKeyDeserSpec_frameX16 cliPublicFilesOneTimePreKeyDeserSpec_frameX30
  KeygenRunDeps KeygenEpilogueFrame KeygenLoopScratch KeygenPreludeLiveFrame
  KeygenLoopInv KeygenMidLoopInv
)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  rINvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB6_7KeyPair8generateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom
)

private abbrev keyPairGenerateCoinsAtom : CodeAtom :=
  rINvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB6_7KeyPair8generateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom

attribute [local simp]
  keyPairGenerateSpec_frameX16 keyPairGenerateSpec_frameX30
  preKeyRecordNewDeserSpec_frameX16 preKeyRecordNewDeserSpec_frameX30
  cliOneTimePreKeyFilesSaveDeserSpec_frameX16 cliOneTimePreKeyFilesSaveDeserSpec_frameX30
  cliPublicFilesOneTimePreKeyDeserSpec_frameX16 cliPublicFilesOneTimePreKeyDeserSpec_frameX30

/-- Carved 104-byte (`0x68` B) sub-atom for `cliRunAtom + 0x1c70..+0x1cd8` (`C13`). -/
private def cliRunSub1c70Atom : CodeAtom :=
  { id := { unit := "__cli_run_sub", idx := 0x1c70 }, align := 4,
    bytes := [
      0xdf#8, 0x02#8, 0x08#8, 0x6b#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8,
      0xa1#8, 0x47#8, 0x00#8, 0xd1#8, 0xd5#8, 0x26#8, 0x96#8, 0x1a#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x03#8, 0x0e#8, 0x91#8,
      0xe1#8, 0x43#8, 0x13#8, 0x91#8, 0xe0#8, 0x03#8, 0x16#8, 0x2a#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x07#8, 0x40#8, 0x91#8,
      0x61#8, 0x22#8, 0x03#8, 0x91#8, 0xe3#8, 0x03#8, 0x0e#8, 0x91#8,
      0x00#8, 0x40#8, 0x1d#8, 0x91#8, 0xe2#8, 0x03#8, 0x16#8, 0x2a#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xab#8, 0x4b#8, 0xf9#8,
      0x1f#8, 0x09#8, 0x00#8, 0xb1#8, 0x41#8, 0x6c#8, 0x00#8, 0x54#8,
      0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0x61#8, 0x62#8, 0x04#8, 0x91#8,
      0xe2#8, 0x03#8, 0x0e#8, 0x91#8, 0x00#8, 0x40#8, 0x1d#8, 0x91#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xab#8, 0x4b#8, 0xf9#8,
      0x1f#8, 0x09#8, 0x00#8, 0xb1#8, 0x41#8, 0x6b#8, 0x00#8, 0x54#8
    ],
    relocs := [
      { offset := 0x10, kind := .call26, target := .atom keyPairGenerateCoinsAtom.id 0, addend := 0 },
      { offset := 0x20, kind := .call26, target := .sym preKeyRecordNewSym false, addend := 0 },
      { offset := 0x38, kind := .call26, target := .atom cliOneTimePreKeyFilesSaveAtom.id 0, addend := 0 },
      { offset := 0x58, kind := .call26, target := .atom cliPublicFilesOneTimePreKeyAtom.id 0, addend := 0 }
    ] }

set_option maxRecDepth 100000 in
private theorem cliRunSub1c70Atom_ok :
    checkSubCodeAtom cliRunAtom cliRunSub1c70Atom 0x1c70 = true := by decide

private theorem keygenCurveKeyPair_drop (tape : List (BitVec 8)) (off : Nat) :
    keygenCurveKeyPair (tape.drop off) 0 = keygenCurveKeyPair tape off := by
  simp only [keygenCurveKeyPair, tapeSliceVec, List.drop_zero]

private theorem tape_take_min_append (tape : List (BitVec 8)) (off : Nat) :
    tape.take (Nat.min off tape.length) ++
      (tape.drop off).take (Nat.min (tape.drop off).length 32) =
      tape.take (Nat.min (off + 32) tape.length) := by
  have h1 : tape.take (Nat.min off tape.length) = tape.take off := by
    rw [List.take_eq_take_iff]; simp
  have h2 : (tape.drop off).take (Nat.min (tape.drop off).length 32) = (tape.drop off).take 32 := by
    rw [List.take_eq_take_iff]; simp [Nat.min_comm]
  have h3 : tape.take (Nat.min (off + 32) tape.length) = tape.take (off + 32) := by
    rw [List.take_eq_take_iff]; simp
  rw [h1, h2, h3]
  have hsplit : tape.take (off + 32) = (tape.take (off + 32)).take off ++ (tape.take (off + 32)).drop off :=
    (List.take_append_drop off (tape.take (off + 32))).symm
  rw [hsplit, List.take_take, Nat.min_eq_left (by omega), List.drop_take,
    show off + 32 - off = 32 by omega]

private theorem tape_drop_min_32 (tape : List (BitVec 8)) (off : Nat) :
    (tape.drop off).drop (Nat.min (tape.drop off).length 32) = tape.drop (off + 32) := by
  rw [List.drop_drop]
  simp only [Nat.min_def]
  split
  · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp at *; omega)]
  · rfl

private theorem min_add_min_drop (len off : Nat) :
    Nat.min off len + Nat.min (len - off) 32 = Nat.min (off + 32) len := by
  simp only [Nat.min_def]; split <;> split <;> split <;> omega

private theorem cinc_lo_tr32 {k n : Nat} (hk : k < n) (hn : n ≤ 100)
    {w8 w22 : BitVec 64}
    (hw8 : w8.truncate 32 = BitVec.ofNat 32 n)
    (hw22 : w22.truncate 32 = BitVec.ofNat 32 (k + 1)) :
    (BitVec.zeroExtend 64
      (BitVec.truncate 32
        (if decide (w8.truncate 32 ≤ w22.truncate 32) = true then
          BitVec.zeroExtend 64 (w22.truncate 32)
        else
          BitVec.zeroExtend 64 (w22.truncate 32) + 1#64))).truncate 32 =
      BitVec.ofNat 32 (if k + 1 < n then k + 2 else k + 1) := by
  rw [hw8, hw22]
  apply BitVec.eq_of_toNat_eq
  have hle_iff : (BitVec.ofNat 32 n ≤ BitVec.ofNat 32 (k + 1)) ↔ n ≤ k + 1 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases hlt : k + 1 < n
  · have hnot : ¬ (BitVec.ofNat 32 n ≤ BitVec.ofNat 32 (k + 1)) := by rw [hle_iff]; omega
    simp only [hlt, hnot, decide_false, Bool.false_eq_true, ↓reduceIte,
      BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · have hle : BitVec.ofNat 32 n ≤ BitVec.ofNat 32 (k + 1) := by rw [hle_iff]; omega
    simp only [hlt, hle, decide_true, ↓reduceIte,
      BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

private theorem reaches_forget_keyPairAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) (kp : KeyPair)
    (hperm : P ⊢ KeyPairAt ptr .full kp ∗ R)
    (hk : Reaches onExit pc (ptsToUninit ptr 64 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]
  simp only [sepConj_assoc]
  apply Reaches.pure_left; intro _
  apply Reaches.pure_left; intro _
  refine Reaches.mono_pre (P' := ⌜(ptr + 32#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo ptr .full kp.publicKey.bytes.toList ∗
    ptsTo (ptr + 32#64) .full kp.privateKey.bytes.toList ∗ R) (by sep_perm) ?_
  apply Reaches.pure_left; intro _
  refine reaches_forget_ptsTo ptr 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (ptr + 32#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  exact reaches_merge_uninit ptr 32 32 (by decide) (by sep_frame; exact Entails.rfl)
    (Reaches.mono_pre (by sep_perm) hk)

private theorem reaches_open_resUnit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (hperm : P ⊢ ResultNeg2AnyErrOwn block 0 (fun _ _ _ => emp) ptr .full (some ()) ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = 40 →
      Reaches onExit pc (ptsToU64 ptr .full resultOkNeg2Word ∗ ptsTo (ptr + 8#64) .full pad ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [ResultNeg2AnyErrOwn]
  rw [Carbon.sepExists_sepConj_left]
  apply Reaches.exists_left; intro pad
  rw [sepConj_assoc]
  apply Reaches.pure_left; rintro ⟨_, _, hpad⟩
  exact Reaches.mono_pre (by sep_cancel) (hk pad hpad)

private theorem reaches_forget_resUnit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (ptr : BitVec 64) {pad : List (BitVec 8)} (hpad : pad.length = 40)
    (hperm : P ⊢ (ptsToU64 ptr .full resultOkNeg2Word ∗ ptsTo (ptr + 8#64) .full pad) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit ptr 48 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [ptsToU64]
  refine reaches_forget_ptsTo ptr 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (ptr + 8#64) 40 (by sep_frame; exact Entails.rfl) hpad ?_
  exact reaches_merge_uninit ptr 8 40 (by decide) (by sep_frame; exact Entails.rfl)
    (Reaches.mono_pre (by sep_perm) hk)

private theorem dirPutStringPoolPhys_le (len : Nat) :
    dirPutStringPoolPhys len ≤ 2 * (48 * Nat.max (2 * len) 4) + 24576 := by
  unfold dirPutStringPoolPhys LibsignalBinary.Proofs.Cli.ParseAlloc.rawVecGrowOneCap
  have h192 : poolAllocPhys 192 = 24960 := by decide
  have hge : 192 ≤ 48 * Nat.max (2 * len) 4 := by
    have : 4 ≤ Nat.max (2 * len) 4 := Nat.le_max_right _ _
    omega
  have hg : poolAllocPhys (48 * Nat.max (2 * len) 4) = 2 * (48 * Nat.max (2 * len) 4) + 24576 := by
    unfold poolAllocPhys
    simp only [show 48 * Nat.max (2 * len) 4 ≠ 0 by omega,
      show ¬ 48 * Nat.max (2 * len) 4 ≤ 126 by omega, ↓reduceIte]
  dsimp only
  rw [h192, hg]
  exact Nat.max_le.mpr ⟨by omega, Nat.le_refl _⟩

private theorem dirPutStringPoolSlots6400_le (len : Nat) :
    dirPutStringPoolSlots6400 len = 25600 := by
  unfold dirPutStringPoolSlots6400 LibsignalBinary.Proofs.Cli.ParseAlloc.rawVecGrowOneCap
  have h192 : poolAllocSlots6400 192 = 25600 := by decide
  have hge : 192 ≤ 48 * Nat.max (2 * len) 4 := by
    have : 4 ≤ Nat.max (2 * len) 4 := Nat.le_max_right _ _
    omega
  have hg : poolAllocSlots6400 (48 * Nat.max (2 * len) 4) = 25600 := by
    unfold poolAllocSlots6400
    simp only [show 48 * Nat.max (2 * len) 4 ≠ 0 by omega,
      show ¬ 48 * Nat.max (2 * len) 4 ≤ 64 by omega,
      show ¬ 48 * Nat.max (2 * len) 4 ≤ 108 by omega,
      show ¬ 48 * Nat.max (2 * len) 4 ≤ 126 by omega, ↓reduceIte]
  dsimp only
  rw [h192, hg]; rfl

private theorem opk_pool_phys_budget {c1 c2 : Nat} (hc1 : c1 ≤ 100) (hc2 : c2 ≤ 204) :
    PREKEY_NEW_POOL_PHYS + opkSavePoolPhys 33 32 c1 + pubOpkPoolPhys c2 ≤ 130000 := by
  unfold PREKEY_NEW_POOL_PHYS opkSavePoolPhys pubOpkPoolPhys DECIMAL_POOL_PHYS
  have hp97 : poolAllocPhys (33 + 32 + 32) = 384 := by decide
  have hp33 : poolAllocPhys 33 = 384 := by decide
  have hp37 : poolAllocPhys 37 = 384 := by decide
  have hpath : pathPoolPhys oneTimePreKeysDirBytes.length 10 = 768 := by decide
  have hd1 := dirPutStringPoolPhys_le c1
  have hd2 := dirPutStringPoolPhys_le c2
  have hm1 : Nat.max (2 * c1) 4 ≤ 200 := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm2 : Nat.max (2 * c2) 4 ≤ 408 := Nat.max_le.mpr ⟨by omega, by omega⟩
  rw [hp97, hp33, hp37, hpath]
  omega

private theorem opk_pool_slots_budget (c1 c2 : Nat) :
    PREKEY_NEW_POOL_SLOTS6400 + opkSavePoolSlots6400 33 32 c1 + pubOpkPoolSlots6400 c2 ≤ 65000 := by
  unfold PREKEY_NEW_POOL_SLOTS6400 opkSavePoolSlots6400 pubOpkPoolSlots6400
    DECIMAL_POOL_SLOTS6400
  have hs97 : poolAllocSlots6400 (33 + 32 + 32) = 550 := by decide
  have hs33 : poolAllocSlots6400 33 = 375 := by decide
  have hs37 : poolAllocSlots6400 37 = 375 := by decide
  have hpath : pathPoolSlots6400 oneTimePreKeysDirBytes.length 10 = 750 := by decide
  rw [hs97, hs33, hs37, hpath, dirPutStringPoolSlots6400_le c1, dirPutStringPoolSlots6400_le c2]
  omega

private theorem keygenStoresPrefix_lens (meName : List (BitVec 8)) (meDev : BitVec 8)
    (tape : List (BitVec 8)) :
    ∀ k : Nat,
      (keygenStoresPrefix meName meDev tape k).oneTime.length ≤ k ∧
      (keygenStoresPrefix meName meDev tape k).pubDir.length ≤ 4 + 2 * k
  | 0 => by
    simp [keygenStoresPrefix, keygenStoresAfterPrelude]
  | k + 1 => by
    have ⟨h1, h2⟩ := keygenStoresPrefix_lens meName meDev tape k
    simp only [keygenStoresPrefix, keygenStepKyberStores, keygenStepOpkStores]
    have h1' := dirUpsert_length_le (keygenStoresPrefix meName meDev tape k).oneTime
      (LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes (BitVec.ofNat 32 (k + 1)).toNat)
      (CryptoVerification.RecordCodecs.PreKeyRecordStructure.encode
        ⟨BitVec.ofNat 32 (k + 1),
          (keygenCurveKeyPair tape (keygenCoinsOff k)).publicKey.serialize,
          (keygenCurveKeyPair tape (keygenCoinsOff k)).privateKey.bytes.toList⟩)
    have h2a := dirUpsert_length_le (keygenStoresPrefix meName meDev tape k).pubDir
      (LibsignalBinary.Proofs.Cli.ExtDepsTypes.pathBytes oneTimePreKeysDirBytes
        (LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes (BitVec.ofNat 32 (k + 1)).toNat))
      (CryptoVerification.SignalSession.le32 (BitVec.ofNat 32 (k + 1)) ++
        (keygenCurveKeyPair tape (keygenCoinsOff k)).publicKey.serialize)
    have h2b := dirUpsert_length_le
      (LibsignalBinary.Proofs.Cli.StoresDefs.dirUpsert
        (keygenStoresPrefix meName meDev tape k).pubDir
        (LibsignalBinary.Proofs.Cli.ExtDepsTypes.pathBytes oneTimePreKeysDirBytes
          (LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes (BitVec.ofNat 32 (k + 1)).toNat))
        (CryptoVerification.SignalSession.le32 (BitVec.ofNat 32 (k + 1)) ++
          (keygenCurveKeyPair tape (keygenCoinsOff k)).publicKey.serialize))
      (LibsignalBinary.Proofs.Cli.ExtDepsTypes.pathBytes
        LibsignalBinary.Proofs.Cli.StoresDefs.oneTimeKyberDirBytes
        (LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes (BitVec.ofNat 32 (k + 2)).toNat))
      (CryptoVerification.SignalSession.le32 (BitVec.ofNat 32 (k + 2)) ++
        (LibsignalBinary.Proofs.Cli.MainRunKeygenBase.keygenKyberRecord
          (keygenCurveKeyPair tape 0).privateKey tape (BitVec.ofNat 32 (k + 2))
          (keygenCoinsOff k + 32) (keygenCoinsOff k + 288)).publicKey ++
        (LibsignalBinary.Proofs.Cli.MainRunKeygenBase.keygenKyberRecord
          (keygenCurveKeyPair tape 0).privateKey tape (BitVec.ofNat 32 (k + 2))
          (keygenCoinsOff k + 32) (keygenCoinsOff k + 288)).signature)
    exact ⟨by omega, by omega⟩

/-- First half of one `Call::Keygen` loop iteration (`cliRunAtom + 0x1c70..+0x1cd8`, `C13`):
transitions `KeygenLoopInv` to `KeygenMidLoopInv` with `PreKeyRecordOwn` kept live at `spF + 0x380`. -/
theorem run_keygen_loop_opk_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (inv : KeygenLoopInv pl γ) (rb0 rb : MachineRegs) (remCap : Nat)
    (hpl : CliAllPlacement pl) (hplK : CliKeygenPlacement pl)
    (hctx : ctx ⊢ CliAllLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hsp_al : inv.spF.toNat % 16 = 0) (hsp_bnd : inv.spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 32768 ≤ remCap)
    (hregs : inv.regsOk rb) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + CLI_RUN_KEYGEN_LOOP_HDR_OFF)
      (pl.atomAddr cliRunAtom.id + CLI_RUN_KEYGEN_MID_LOOP_OFF)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow inv.spF remCap ∗ inv.sepProp)
      (∃ₛ (rb1 : MachineRegs) (mid : KeygenMidLoopInv pl γ),
        ⌜mid.base = inv ∧ mid.regsOk rb1 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow inv.spF remCap ∗ mid.sepProp) := by
  unfold ReachesAt
  have _ := hplK; have _ := hctx; have _ := hctxK; have _ := hrt
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub1c70Atom.id) (startOff := 0x1c70) hpl.hrm.no_veneers
  have v10 := hnv cliRunSub1c70Atom.id 0x10
  have v20 := hnv cliRunSub1c70Atom.id 0x20
  have v38 := hnv cliRunSub1c70Atom.id 0x38
  have v58 := hnv cliRunSub1c70Atom.id 0x58
  rcases hregs with ⟨hsp, hfp, hx19, hx23, hx28, hx8, hx22⟩
  have hrb : rb = { rb with sp := inv.spF, x29 := inv.fp, x19 := inv.storesPtr,
                            x23 := inv.x23Val, x28 := inv.x28Val } := by
    cases rb; dsimp only at hsp hfp hx19 hx23 hx28; rw [hsp, hfp, hx19, hx23, hx28]
  set st := keygenStoresPrefix inv.meName inv.meDev inv.tape inv.k
  have h_st_lens : st.oneTime.length ≤ 100 ∧ st.pubDir.length ≤ 204 := by
    have ⟨h1, h2⟩ := keygenStoresPrefix_lens inv.meName inv.meDev inv.tape inv.k
    have := inv.hk_lt; have := inv.hn_le
    dsimp only [st]; exact ⟨by omega, by omega⟩
  have h_kp_atom : ∀ sretPtr rngPtr nextPtr dqTape tape,
      Carbon.AbiCallOk onExit (pl.atomAddr keyPairGenerateCoinsAtom.id) ctx
        (LibsignalBinary.Proofs.Cli.MainRunKeygenBase.keyPairGenerateSpec pl sretPtr rngPtr nextPtr dqTape tape) := by
    intro sretPtr rngPtr nextPtr dqTape tape
    rw [← deps.crypto.sym_keypair_generate]
    exact deps.crypto.key_pair_generate_ok sretPtr rngPtr nextPtr dqTape tape
  have h4d0_bnd : (inv.spF + 0x4d0#64).toNat + 64 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; change (inv.spF.toNat + 0x4d0) % 2 ^ 64 + 64 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h380_bnd : (inv.spF + 0x380#64).toNat + 56 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; change (inv.spF.toNat + 0x380) % 2 ^ 64 + 56 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h1750_toNat : (inv.spF + 0x1750#64).toNat = inv.spF.toNat + 0x1750 := by
    rw [BitVec.toNat_add]; change (inv.spF.toNat + 0x1750) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have h1750_bnd : (inv.spF + 0x1750#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [h1750_toNat]; omega
  have h1750_al : (inv.spF + 0x1750#64).toNat % 8 = 0 := by
    rw [h1750_toNat]; omega
  set off := keygenCoinsOff inv.k
  set opkId := BitVec.ofNat 32 (inv.k + 1)
  set opkKp := keygenCurveKeyPair inv.tape off
  have hpub_len : opkKp.publicKey.serialize.length = 33 := by
    simp [CryptoGames.LibsignalSession.PublicKey.serialize]
  have hpriv_len : opkKp.privateKey.bytes.toList.length = 32 := by simp
  have hphys_b := opk_pool_phys_budget h_st_lens.1 h_st_lens.2
  have hslots_b := opk_pool_slots_budget st.oneTime.length st.pubDir.length
  have hphys_iter : 600000 ≤ inv.remPhys0 - inv.k * ITER_POOL_PHYS := by
    have := inv.hphys_rem; have := inv.hk_lt; unfold ITER_POOL_PHYS at *; omega
  have hslots_iter : 420000 ≤ inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400 := by
    have := inv.hslots_rem; have := inv.hk_lt; unfold ITER_POOL_SLOTS6400 at *; omega
  have hpre_opk_phys :
      opkSavePoolPhys opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length ≤
        inv.remPhys0 - inv.k * ITER_POOL_PHYS - PREKEY_NEW_POOL_PHYS := by
    rw [hpub_len, hpriv_len]; omega
  have hpre_opk_slots :
      opkSavePoolSlots6400 opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length ≤
        inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400 - PREKEY_NEW_POOL_SLOTS6400 := by
    rw [hpub_len, hpriv_len]; omega
  have hpre_pub_phys :
      pubOpkPoolPhys st.pubDir.length ≤
        inv.remPhys0 - inv.k * ITER_POOL_PHYS - PREKEY_NEW_POOL_PHYS -
          opkSavePoolPhys opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length := by
    rw [hpub_len, hpriv_len]; omega
  have hpre_pub_slots :
      pubOpkPoolSlots6400 st.pubDir.length ≤
        inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400 - PREKEY_NEW_POOL_SLOTS6400 -
          opkSavePoolSlots6400 opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length := by
    rw [hpub_len, hpriv_len]; omega
  have hpre_lens_bnd : opkKp.publicKey.serialize.length + opkKp.privateKey.bytes.toList.length + 32 ≤ 2 ^ 30 := by
    omega
  rw [hrb]
  dsimp only [KeygenLoopInv.sepProp, KeygenEpilogueFrame, KeygenLoopScratch]
  rw [ptsToUninit_add (addr := inv.spF + 0x4d0#64) (m := 64) (n := 4672) (by decide),
      ptsToUninit_add (addr := inv.spF + 0x1750#64) (m := 48) (n := 3120) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub1c70Atom 0x1c70 0x00 cliRunSub1c70Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  -- Step 1 (`+0x1c70..+0x1c80`): `cmp w22, w8; add x0, sp, #0x4d0; sub x1, x29, #0x11; cinc w21, w22, lo`
  sym_steps to 0x10
  -- Call 1 (`+0x1c80`): `KeyPair::generate::<Coins>`
  sym_call (liftRunAtomOk cliRunSub1c70Atom 0x1c70
    (h_kp_atom (inv.spF + 0x4d0#64) (inv.fp - 17#64)
      (inv.nextPtr + BitVec.ofNat 64 (Nat.min off inv.tape.length)) inv.dqTape (inv.tape.drop off)))
  have hcs1 := ‹CalleeSavedPreserved _ _›
  -- Step 2 (`+0x1c84..+0x1c90`): `add x8, sp, #0x380; add x1, sp, #0x4d0; mov w0, w22`
  sym_steps to 0x20
  rw [keygenCurveKeyPair_drop inv.tape off]
  -- Call 2 (`+0x1c90`): `PreKeyRecord::new`
  sym_call (liftRunSymOk cliRunSub1c70Atom 0x1c70
    (deps.proto.pre_key_record_new_ok (inv.spF + 0x380#64) (inv.spF + 0x4d0#64) .full opkId opkKp
      inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
      (inv.remPhys0 - inv.k * ITER_POOL_PHYS) (inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400)))
  have hcs2 := ‹CalleeSavedPreserved _ _›
  -- Reclaim temporary `KeyPairAt` at `spF + 0x4d0` back into `ptsToUninit (spF + 0x4d0) 4736`
  refine reaches_forget_keyPairAt (inv.spF + 0x4d0#64) opkKp (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (inv.spF + 0x4d0#64) 64 4672 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Open `StoresOwn` to expose `oneTime` (`+200`) and `pubDir` (`+280`)
  dsimp only [StoresOwn]
  apply Reaches.assert_pure (φ := inv.storesPtr.toNat + 320 ≤ 2 ^ 64) (by sep_cancel)
  intro hstores_bnd
  -- Step 3 (`+0x1c94..+0x1ca8`): setup args for `OneTimePreKeyFiles::save`
  sym_steps to 0x38
  -- Call 3 (`+0x1ca8`): `OneTimePreKeyFiles::save`
  sym_call (liftRunAtomOk cliRunSub1c70Atom 0x1c70
    (deps.cli.opk_save_ok (inv.spF + 0x1750#64) (inv.storesPtr + 200#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) (inv.spF + 0x380#64)
      17 .full st.oneTime opkId opkId opkKp.publicKey.serialize opkKp.privateKey.bytes.toList
      inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
      (inv.remPhys0 - inv.k * ITER_POOL_PHYS - PREKEY_NEW_POOL_PHYS)
      (inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400 - PREKEY_NEW_POOL_SLOTS6400)))
  have hcs3 := ‹CalleeSavedPreserved _ _›
  -- Open `ResultNeg2AnyErrOwn` (Ok) at `spF + 0x1750`
  refine reaches_open_resUnit (MallocngBlock γ) (inv.spF + 0x1750#64)
    (by sep_frame; exact Entails.rfl) fun pad1 hpad1 => ?_
  -- Step 4 (`+0x1cac..+0x1cc8`): `ldr x8, [sp, #0x1750]; cmn x8, #0x2; b.ne` (not taken) + setup Call 4
  sym_steps to 0x48
  refine reaches_forget_resUnit (inv.spF + 0x1750#64) hpad1
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x58
  -- Call 4 (`+0x1cc8`): `PublicFiles::one_time_pre_key`
  sym_call (liftRunAtomOk cliRunSub1c70Atom 0x1c70
    (deps.cli.pub_one_time_pre_key_ok (inv.spF + 0x1750#64) (inv.storesPtr + 280#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) (inv.spF + 0x380#64)
      6 .full st.pubDir opkKp.publicKey opkKp.privateKey.bytes.toList opkId
      inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
      (inv.remPhys0 - inv.k * ITER_POOL_PHYS - PREKEY_NEW_POOL_PHYS -
        opkSavePoolPhys opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length)
      (inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400 - PREKEY_NEW_POOL_SLOTS6400 -
        opkSavePoolSlots6400 opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length)))
  have hcs4 := ‹CalleeSavedPreserved _ _›
  -- Open `ResultNeg2AnyErrOwn` (Ok) at `spF + 0x1750`
  refine reaches_open_resUnit (MallocngBlock γ) (inv.spF + 0x1750#64)
    (by sep_frame; exact Entails.rfl) fun pad2 hpad2 => ?_
  -- Step 5 (`+0x1ccc..+0x1cd8`): `ldr x8, [sp, #0x1750]; cmn x8, #0x2; b.ne` (not taken) → `+0x1cd8`
  sym_steps to 0x68
  refine reaches_forget_resUnit (inv.spF + 0x1750#64) hpad2
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (inv.spF + 0x1750#64) 48 3120 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Exit sub-atom at `+0x1c70 + 0x68 = +0x1cd8`
  refine reaches_exit_cliRunSub cliRunSub1c70Atom 0x1c70 0x68 CLI_RUN_KEYGEN_MID_LOOP_OFF
    rfl (by sep_frame; exact Entails.rfl) ?_
  -- Join consumed 32-byte coins prefix and pack `KeygenMidLoopInv`
  let remPhysMid :=
    inv.remPhys0 - inv.k * ITER_POOL_PHYS - PREKEY_NEW_POOL_PHYS -
      opkSavePoolPhys opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length -
      pubOpkPoolPhys st.pubDir.length
  let remSlotsMid :=
    inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400 - PREKEY_NEW_POOL_SLOTS6400 -
      opkSavePoolSlots6400 opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length -
      pubOpkPoolSlots6400 st.pubDir.length
  let mid : KeygenMidLoopInv pl γ :=
    { base := inv
      remPhysMid := remPhysMid
      remSlotsMid := remSlotsMid
      hphys_mid := by
        dsimp only [remPhysMid]
        rw [hpub_len, hpriv_len]
        have := inv.hphys_rem; have := inv.hk_lt; unfold ITER_POOL_PHYS at *; omega
      hslots_mid := by
        dsimp only [remSlotsMid]
        rw [hpub_len, hpriv_len]
        have := inv.hslots_rem; have := inv.hk_lt; unfold ITER_POOL_SLOTS6400 at *; omega }
  have hcoins_join :
      (ptsTo inv.nextPtr inv.dqTape (inv.tape.take (Nat.min off inv.tape.length)) ∗
        ptsTo (inv.nextPtr + BitVec.ofNat 64 (Nat.min off inv.tape.length)) inv.dqTape
          ((inv.tape.drop off).take (Nat.min (inv.tape.drop off).length 32))) =
      ptsTo inv.nextPtr inv.dqTape (inv.tape.take (Nat.min (off + 32) inv.tape.length)) := by
    have hlen_sum :
        (inv.tape.take (Nat.min off inv.tape.length)).length +
          ((inv.tape.drop off).take (Nat.min (inv.tape.drop off).length 32)).length ≤ 2 ^ 64 := by
      have hoff_le : off ≤ 452 + 352 * 100 := by
        dsimp only [off, keygenCoinsOff]; have := inv.hk_lt; have := inv.hn_le; omega
      have h1 : (inv.tape.take (Nat.min off inv.tape.length)).length ≤ off := by
        rw [List.length_take]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
      have h2 : ((inv.tape.drop off).take (Nat.min (inv.tape.drop off).length 32)).length ≤ 32 := by
        rw [List.length_take]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
      omega
    have hlen1 : (inv.tape.take (Nat.min off inv.tape.length)).length = Nat.min off inv.tape.length := by
      rw [List.length_take, Nat.min_eq_left (Nat.min_le_right _ _)]
    rw [← tape_take_min_append inv.tape off, ptsTo_append hlen_sum, hlen1]
  have hcoins_off :
      Nat.min off inv.tape.length + Nat.min (inv.tape.drop off).length 32 =
      Nat.min (off + 32) inv.tape.length := by
    rw [List.length_drop, min_add_min_drop]
  have hcoins_drop :
      (inv.tape.drop off).drop (Nat.min (inv.tape.drop off).length 32) = inv.tape.drop (off + 32) :=
    tape_drop_min_32 inv.tape off
  have hsimd4 : RunSimdSaved rb0 _ :=
    runSimdSaved_step hcs4 (runSimdSaved_step hcs3 (runSimdSaved_step hcs2 (runSimdSaved_step hcs1 hsimd)))
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine Entails.trans ?_ (sepExists_intro _ mid)
  refine pure_sepConj_intro_left ?_ ?_
  · refine ⟨rfl, ?_, hsimd4⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, hx22, cinc_lo_tr32 inv.hk_lt inv.hn_le hx8 hx22⟩
  · dsimp only [KeygenMidLoopInv.sepProp, keygenStepOpkStores, StoresOwn, mid, Nat.reduceAdd]
    rw [hcoins_off, hcoins_drop]
    simp only [show inv.n ≠ 0 by have := inv.hk_lt; omega, ↓reduceIte]
    sep_rw [Entails.of_eq hcoins_join]
    sep_frame

end LibsignalBinary.Proofs.Cli.MainRunKeygenLoopOpk
