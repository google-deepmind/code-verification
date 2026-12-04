/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.ParseAlloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresKyber1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresKyber3a -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.RecordCodecs.Proto
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import LibsignalBinary.Proofs.Cli.StoresKyber2
import LibsignalBinary.Proofs.Cli.StoresKyber4
import GeneratedLean.CliAtoms

/-!
# `KyberPreKeyFiles` Top Contracts (`Cli.StoresKyber`)

Exports the `0-sorry` `.rodata` directory helpers, `DynFutureVtableLoaded` lemmas, async
trait-method `AbiCallOk` contracts, and `ExtDepsStoresSpecs.*PollSpec` `{closure#0}` poll contracts
for `KyberPreKeyFiles::{get_kyber_pre_key, mark_kyber_pre_key_used}` (unreachable
`save_kyber_pre_key`, `save_one_time`, and `save_last_resort` omitted) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresKyber

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac SepProp SepPersistent Entails ptsTo
  sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (PublicKey)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure KyberPreKeyRecord)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  getKyberPreKeySym markKyberPreKeyUsedSym
  getKyberPreKeyFutVtAtom markKyberPreKeyUsedFutVtAtom
  evalGetKyberPreKey evalMarkKyberUsed
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DECIMAL_PHYS DECIMAL_SLOTS DIR_GET_PHYS DIR_GET_SLOTS DECODE_SPK_PHYS DECODE_SPK_SLOTS
  oneTimeKyberDirBytes lastResortKyberDirBytes baseKeysSuffixBytes dirGetOpt
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresDataCtxPart1 CliStoresLoadedCtx
  CliStoresExtDeps CliStoresIntraDeps
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (pers_pair)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (
  abiCallOk_conseq_ctx rodata_dir_ptsTo
)
open LibsignalBinary.Proofs.Cli.StoresKyber1 (
  getKyberPreKeyAtom markKyberPreKeyUsedAtom
  getKyberPreKeyPollAtom markKyberPreKeyUsedPollAtom
  get_kyber_pre_key_vtable_loaded mark_kyber_pre_key_used_vtable_loaded
  kyber_pre_key_files_get_kyber_pre_key_atom_ok
  kyber_pre_key_files_mark_kyber_pre_key_used_atom_ok
)
open LibsignalBinary.Proofs.Cli.StoresKyber2 (
  getKyberPreKeyOpt kyber_pre_key_files_get_kyber_pre_key_poll_atom_ok
)
open LibsignalBinary.Proofs.Cli.StoresKyber3a (
  MARK_KYBER_AUX_PHYS MARK_KYBER_AUX_SLOTS markKyberUsedRes
)
open LibsignalBinary.Proofs.Cli.StoresKyber4 (
  mark_poll_ot_none_ok mark_poll_ot_some_ok mark_poll_lr_none_ok
  mark_poll_lr_mod37_err_ok mark_poll_lr_reused_err_ok mark_poll_lr_append_ok
)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
)

/-! ## 1. Cross-Namespace Alignment & `.rodata` Directory Helpers -/

private theorem ext_decimalBytes_eq (n : Nat) :
    ExtDepsTypes.decimalBytes n = ParseDefs.decimalBytes n := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    rw [ExtDepsTypes.decimalBytes, ParseDefs.decimalBytes]
    by_cases hk : k ≤ 9
    · simp [hk]
    · simp [hk, ih (k / 10) (Nat.div_lt_self (by omega) (by decide))]

private theorem ext_dirLookup_eq : ExtDepsStoresLayout.dirLookup = StoresDefs.dirLookup := by
  funext ch nm; induction ch with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    dsimp only [ExtDepsStoresLayout.dirLookup, StoresDefs.dirLookup]; rw [ih]

private theorem ext_dirUpsert_eq : ExtDepsStoresLayout.dirUpsert = StoresDefs.dirUpsert := by
  funext ch nm val; induction ch with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    dsimp only [ExtDepsStoresLayout.dirUpsert, StoresDefs.dirUpsert]; rw [ih]

private theorem ext_dirGetOpt_eq : ExtDepsStoresLayout.dirGetOpt = StoresDefs.dirGetOpt := by
  funext e d c n
  unfold ExtDepsStoresLayout.dirGetOpt StoresDefs.dirGetOpt ExtDepsStoresLayout.dirEffectivePath
    StoresDefs.dirEffectivePath ExtDepsTypes.pathBytes ParseDefs.pathBytes
  rw [ext_dirLookup_eq]
  cases StoresDefs.dirLookup c n with
  | some _ => rfl
  | none =>
    cases e (normalizePath (Carbon.cStringOfBytes (if d.isEmpty = true then n else d ++ [0x2f#8] ++ n))) with
    | none => rfl
    | some fe => cases fe <;> rfl

private theorem ext_dirValidRead_eq : ExtDepsStoresLayout.DirValidRead = StoresDefs.DirValidRead := by
  funext e d c n
  unfold ExtDepsStoresLayout.DirValidRead StoresDefs.DirValidRead ExtDepsStoresLayout.dirEffectivePath
    StoresDefs.dirEffectivePath ExtDepsTypes.pathBytes ParseDefs.pathBytes
  rw [ext_dirLookup_eq]
  cases StoresDefs.dirLookup c n <;> rfl

private theorem ext_spkDecodeSteps_eq : ExtDepsStoresLayout.spkDecodeSteps = StoresDefs.spkDecodeSteps := by
  funext fuel; induction fuel with
  | zero => funext r bs; rfl
  | succ f ih =>
    funext r bs; cases bs with
    | nil => rfl
    | cons b rest =>
      dsimp only [ExtDepsStoresLayout.spkDecodeSteps, StoresDefs.spkDecodeSteps]
      cases CryptoVerification.LibsignalProtoCodec.decodeKey (b :: rest) with
      | none => rfl
      | some kw =>
        rcases kw with ⟨⟨tag, wt⟩, rest'⟩; dsimp only
        cases SignedPreKeyRecordStructure.mergeField r tag wt rest' with
        | none => rfl
        | some rn => rcases rn with ⟨r', nextBs⟩; dsimp only; rw [ih]

private theorem ext_spkFileBounded_eq : ExtDepsStoresLayout.SpkFileBounded = StoresDefs.SpkFileBounded := by
  funext e d c n; unfold ExtDepsStoresLayout.SpkFileBounded StoresDefs.SpkFileBounded
  rw [ext_dirGetOpt_eq, ext_spkDecodeSteps_eq]

private theorem ext_hasChunk37_aux (n : Nat) :
    ∀ (seen used : List (BitVec 8)), seen.length = n →
      ExtDepsStoresLayout.hasChunk37 seen used = StoresDefs.hasChunk37 seen used := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    intro seen used hlen; cases seen with
    | nil => rw [ExtDepsStoresLayout.hasChunk37.eq_def, StoresDefs.hasChunk37.eq_def]
    | cons b bs =>
      rw [ExtDepsStoresLayout.hasChunk37.eq_def, StoresDefs.hasChunk37.eq_def]
      dsimp only
      split_ifs with hlt heq
      · rfl
      · rfl
      · exact ih ((b :: bs).drop 37).length (by simp [← hlen]) _ _ rfl

private theorem ext_hasChunk37_eq : ExtDepsStoresLayout.hasChunk37 = StoresDefs.hasChunk37 := by
  funext seen used; exact ext_hasChunk37_aux seen.length seen used rfl

private theorem ext_dirEntrySliceOwn_eq : ExtDepsTypes.DirEntrySliceOwn = StoresDrop1.DirEntrySliceOwn := by
  funext blk bp dq ch; induction ch generalizing bp with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    dsimp only [ExtDepsTypes.DirEntrySliceOwn, StoresDrop1.DirEntrySliceOwn]; rw [ih]

private theorem ext_dirOwn_eq : ExtDepsTypes.DirOwn = StoresDrop1.DirOwn := by
  funext blk p pp pl dq ch; unfold ExtDepsTypes.DirOwn StoresDrop1.DirOwn; rw [ext_dirEntrySliceOwn_eq]

private theorem ext_oneTimeKyberDirBytes_eq :
    ExtDepsStoresLayout.oneTimeKyberDirBytes = StoresDefs.oneTimeKyberDirBytes := rfl
private theorem ext_lastResortKyberDirBytes_eq :
    ExtDepsStoresLayout.lastResortKyberDirBytes = StoresDefs.lastResortKyberDirBytes := rfl
private theorem ext_baseKeysSuffixBytes_eq :
    ExtDepsStoresLayout.baseKeysSuffixBytes = StoresDefs.baseKeysSuffixBytes := rfl
private theorem ext_fut16Id_eq : ExtDepsStoresLayout.BoxedFuture16IdOwn = StoresDefs.BoxedFuture16IdOwn := rfl
private theorem ext_fut32MarkKyber_eq :
    ExtDepsStoresLayout.BoxedFuture32MarkKyberOwn = StoresDefs.BoxedFuture32MarkKyberOwn := rfl
private theorem ext_unitRes_eq :
    ExtDepsTypes.PollReadyUnitResultOwn = StoresDefs.PollReadyUnitResultOwn := rfl
private theorem ext_spkRes_eq :
    ExtDepsStoresLayout.PollReadySignedPreKeyResultOwn = StoresDefs.PollReadySignedPreKeyResultOwn := rfl

private theorem entails_pull_pure_ro2 {R0 R1 C S P : SepProp} {Q0 Q1 Q : Prop}
    (h : Q0 → Q1 → Q → (R0 ∗ R1 ∗ C ∗ S ⊢ P)) :
    (⌜Q0⌝ ∗ R0 ∗ ⌜Q1⌝ ∗ R1 ∗ C ∗ ⌜Q⌝ ∗ S) ⊢ P :=
  Entails.trans (by sep_perm : _ ⊢ ⌜Q0⌝ ∗ ⌜Q1⌝ ∗ ⌜Q⌝ ∗ (R0 ∗ R1 ∗ C ∗ S))
    (pure_sepConj_elim_left fun h0 => pure_sepConj_elim_left fun h1 => pure_sepConj_elim_left (h h0 h1))

private theorem getKyberPreKeyOpt_eq_evalGetKyberPreKey (entries : FsPath → Option FsEntry)
    (chOt chLr : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) :
    getKyberPreKeyOpt entries oneTimeKyberDirBytes lastResortKyberDirBytes chOt chLr id =
      evalGetKyberPreKey entries chOt chLr id := by
  unfold getKyberPreKeyOpt evalGetKyberPreKey; dsimp only
  rw [ext_decimalBytes_eq, ext_dirGetOpt_eq, ← ext_oneTimeKyberDirBytes_eq, ← ext_lastResortKyberDirBytes_eq]
  cases dirGetOpt entries ExtDepsStoresLayout.oneTimeKyberDirBytes chOt (ParseDefs.decimalBytes id.toNat) with
  | none => rfl
  | some bs0 =>
    cases bs0 with
    | cons b0 rest0 => rfl
    | nil =>
      dsimp only
      cases dirGetOpt entries ExtDepsStoresLayout.lastResortKyberDirBytes chLr (ParseDefs.decimalBytes id.toNat) with
      | none => rfl
      | some bs1 =>
        cases bs1 with
        | nil => rfl
        | cons b1 rest1 =>
          dsimp only; cases KyberPreKeyRecord.deserialize (b1 :: rest1) <;> rfl

private theorem markKyberUsedRes_eq_evalMarkKyberUsed (entries : FsPath → Option FsEntry)
    (chOt chLr : List (List (BitVec 8) × List (BitVec 8)))
    (id signedId : BitVec 32) (baseKey : PublicKey) :
    markKyberUsedRes entries oneTimeKyberDirBytes lastResortKyberDirBytes chOt chLr id signedId baseKey =
      evalMarkKyberUsed entries chOt chLr id signedId baseKey := by
  unfold markKyberUsedRes evalMarkKyberUsed; dsimp only
  rw [ext_decimalBytes_eq, ext_dirGetOpt_eq, ext_dirUpsert_eq, ext_hasChunk37_eq,
    ← ext_oneTimeKyberDirBytes_eq, ← ext_lastResortKyberDirBytes_eq, ← ext_baseKeysSuffixBytes_eq]
  cases dirGetOpt entries ExtDepsStoresLayout.oneTimeKyberDirBytes chOt (ParseDefs.decimalBytes id.toNat) with
  | none => rfl
  | some bs0 =>
    cases bs0 with
    | cons _ _ => rfl
    | nil =>
      dsimp only
      cases dirGetOpt entries ExtDepsStoresLayout.lastResortKyberDirBytes chLr
        (ParseDefs.decimalBytes id.toNat ++ ExtDepsStoresLayout.baseKeysSuffixBytes) <;> rfl

theorem rodata_one_time_kyber_dir_ptsTo (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id).toNat +
        oneTimeKyberDirBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) .discarded
        oneTimeKyberDirBytes :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
    (rodata_dir_ptsTo lanon_003f00a79e91920624d59726495b7b90_48Atom pl oneTimeKyberDirBytes)

theorem rodata_last_resort_kyber_dir_ptsTo (pl : LinkPlacement) :
    CliStoresLoadedCtx pl ⊢
      ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id).toNat +
        lastResortKyberDirBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) .discarded
        lastResortKyberDirBytes :=
  Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
    (rodata_dir_ptsTo lanon_003f00a79e91920624d59726495b7b90_49Atom pl lastResortKyberDirBytes)

/-! ## 2. `dyn Future` Vtables & Async Trait-Method Contracts -/

theorem vt_get_kyber_pre_key_of_ctx {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliStoresLoadedCtx pl) :
    ctx ⊢ ExtDepsStoresLayout.DynFutureVtableLoaded pl getKyberPreKeyFutVtAtom getKyberPreKeyPollAtom 16 :=
  hctx.trans (get_kyber_pre_key_vtable_loaded pl)

theorem vt_mark_kyber_pre_key_used_of_ctx {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliStoresLoadedCtx pl) :
    ctx ⊢ ExtDepsStoresLayout.DynFutureVtableLoaded pl markKyberPreKeyUsedFutVtAtom markKyberPreKeyUsedPollAtom 32 :=
  hctx.trans (mark_kyber_pre_key_used_vtable_loaded pl)

theorem get_kyber_pre_key_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hsym : pl.symAddr getKyberPreKeySym = pl.atomAddr getKyberPreKeyAtom.id := by rfl)
    (selfPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr getKyberPreKeySym) ctx
      (ExtDepsStoresSpecs.getKyberPreKeySpec m selfPtr id physAvail slotsAvail) := by
  rw [hsym]; exact kyber_pre_key_files_get_kyber_pre_key_atom_ok hpl hctx hext selfPtr id physAvail slotsAvail

theorem mark_kyber_pre_key_used_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hsym : pl.symAddr markKyberPreKeyUsedSym = pl.atomAddr markKyberPreKeyUsedAtom.id := by rfl)
    (selfPtr baseKeyPtr : BitVec 64) (id signedId : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr markKyberPreKeyUsedSym) ctx
      (ExtDepsStoresSpecs.markKyberPreKeyUsedSpec m selfPtr baseKeyPtr id signedId physAvail slotsAvail) := by
  rw [hsym]
  exact kyber_pre_key_files_mark_kyber_pre_key_used_atom_ok hpl hctx hext selfPtr baseKeyPtr id signedId physAvail slotsAvail

/-! ## 3. Synchronous `{closure#0}` `Future::poll` Corollaries (`ExtDepsStoresSpecs.*PollSpec`) -/

theorem poll_get_kyber_pre_key_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr futPtr selfPtr : BitVec 64) (id : BitVec 32) (dqOt dqLr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (chOt chLr : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : 12720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ stackNeed)
    (hphys : 2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS ≤ physNeed)
    (hslots : 2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (ExtDepsStoresSpecs.getKyberPreKeyPollSpec m sretPtr futPtr selfPtr id dqOt dqLr dqFs
        entries chOt chLr physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine abiCallOk_conseq_ctx hstack ?_ ?_
    (kyber_pre_key_files_get_kyber_pre_key_poll_atom_ok hpl hctx hext hintra sretPtr futPtr selfPtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id)
      dqOt dqLr .discarded .discarded dqFs entries oneTimeKyberDirBytes lastResortKyberDirBytes
      chOt chLr id physAvail slotsAvail)
  · intro rb; dsimp only [ExtDepsStoresSpecs.getKyberPreKeyPollSpec, StoresKyber2.getKyberPreKeyPollSpec]
    have hro := pers_pair (hctx.trans (rodata_one_time_kyber_dir_ptsTo pl))
      (hctx.trans (rodata_last_resort_kyber_dir_ptsTo pl))
    sep_rw [hro]
    apply entails_pull_pure_ro2
    rintro hpb0 hpb1 ⟨hx8, hx0, _, hsret, hself, hvr0, hvr1, hspk0, hspk1, hp, hs⟩
    rw [ext_decimalBytes_eq, ext_dirValidRead_eq, ext_oneTimeKyberDirBytes_eq] at hvr0
    rw [ext_decimalBytes_eq, ext_dirValidRead_eq, ext_lastResortKyberDirBytes_eq] at hvr1
    rw [ext_decimalBytes_eq, ext_spkFileBounded_eq, ext_oneTimeKyberDirBytes_eq] at hspk0
    rw [ext_decimalBytes_eq, ext_spkFileBounded_eq, ext_lastResortKyberDirBytes_eq] at hspk1
    rw [ext_fut16Id_eq, ext_dirOwn_eq,
      show oneTimeKyberDirBytes.length = 23 from rfl,
      show lastResortKyberDirBytes.length = 26 from rfl]
    exact pure_sepConj_intro_left
      ⟨hx8, hx0, hsret, hself, hpb0, hpb1, hvr0, hvr1, hspk0, hspk1, by omega, by omega⟩ (by sep_cancel)
  · intro _ _; dsimp only [ExtDepsStoresSpecs.getKyberPreKeyPollSpec, StoresKyber2.getKyberPreKeyPollSpec]
    rw [getKyberPreKeyOpt_eq_evalGetKyberPreKey, ext_spkRes_eq, ext_fut16Id_eq, ext_dirOwn_eq,
      show oneTimeKyberDirBytes.length = 23 from rfl,
      show lastResortKyberDirBytes.length = 26 from rfl]
    set pa' := physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS)
    set sa' := slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS)
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_cancel)

theorem kyber_pre_key_files_mark_kyber_pre_key_used_poll_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr : BitVec 64)
    (dqPath0 dqPath1 dqBk dqFs : Dfrac) (entries : FsPath → Option FsEntry)
    (dirBytes0 dirBytes1 : List (BitVec 8)) (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8)))
    (id signedId : BitVec 32) (baseKey : PublicKey) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ctx
      (StoresKyber3a.markKyberPreKeyUsedPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr
        dqPath0 dqPath1 dqBk dqFs entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail) := by
  match hget0 : dirGetOpt entries dirBytes0 ch0 (ParseDefs.decimalBytes id.toNat) with
  | none =>
    exact mark_poll_ot_none_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr
      dqPath0 dqPath1 dqBk dqFs entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail hget0
  | some (b0 :: bs0) =>
    exact mark_poll_ot_some_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr
      dqPath0 dqPath1 dqBk dqFs entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey b0 bs0 physAvail slotsAvail hget0
  | some [] =>
    match hget1 : dirGetOpt entries dirBytes1 ch1 (ParseDefs.decimalBytes id.toNat ++ baseKeysSuffixBytes) with
    | none =>
      exact mark_poll_lr_none_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr
        dqPath0 dqPath1 dqBk dqFs entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail hget0 hget1
    | some seen =>
      cases hmod : (seen.length % 37 != 0) with
      | true =>
        exact mark_poll_lr_mod37_err_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr
          dqPath0 dqPath1 dqBk dqFs entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey seen physAvail slotsAvail hget0 hget1 hmod
      | false =>
        cases hchk : StoresDefs.hasChunk37 seen (leBytes32 signedId ++ baseKey.serialize) with
        | true =>
          exact mark_poll_lr_reused_err_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr
            dqPath0 dqPath1 dqBk dqFs entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey seen physAvail slotsAvail hget0 hget1 hmod hchk
        | false =>
          exact mark_poll_lr_append_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr
            dqPath0 dqPath1 dqBk dqFs entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey seen physAvail slotsAvail hget0 hget1 hmod hchk

theorem poll_mark_kyber_pre_key_used_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr futPtr selfPtr baseKeyPtr : BitVec 64) (id signedId : BitVec 32)
    (dqBk dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (chOt chLr : List (List (BitVec 8) × List (BitVec 8)))
    (baseKey : PublicKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : 8848 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ stackNeed)
    (hphys : MARK_KYBER_AUX_PHYS + Nat.max (mallocPhysCost 192)
      (Nat.max (reallocPhysCost (48 * rawVecGrowOneCap chOt.length))
               (reallocPhysCost (48 * rawVecGrowOneCap chLr.length))) ≤ physNeed)
    (hslots : MARK_KYBER_AUX_SLOTS + Nat.max (mallocSlotsCost 192)
      (Nat.max (reallocSlotsCost (48 * rawVecGrowOneCap chOt.length))
               (reallocSlotsCost (48 * rawVecGrowOneCap chLr.length))) ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ctx
      (ExtDepsStoresSpecs.markKyberPreKeyUsedPollSpec m sretPtr futPtr selfPtr baseKeyPtr id signedId
        dqBk dqFs entries chOt chLr baseKey physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine abiCallOk_conseq_ctx hstack ?_ ?_
    (kyber_pre_key_files_mark_kyber_pre_key_used_poll_atom_ok hpl hctx hext hintra sretPtr futPtr selfPtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id)
      baseKeyPtr .discarded .discarded dqBk dqFs entries oneTimeKyberDirBytes lastResortKyberDirBytes
      chOt chLr id signedId baseKey physAvail slotsAvail)
  · intro rb; dsimp only [ExtDepsStoresSpecs.markKyberPreKeyUsedPollSpec, StoresKyber3a.markKyberPreKeyUsedPollSpec]
    have hro := pers_pair (hctx.trans (rodata_one_time_kyber_dir_ptsTo pl))
      (hctx.trans (rodata_last_resort_kyber_dir_ptsTo pl))
    sep_rw [hro]
    apply entails_pull_pure_ro2
    rintro hpb0 hpb1 ⟨hx8, hx0, _, hsret, hself, hch0, hch1, hvr0, hvr1, hp, hs⟩
    have hgrow0 : 48 * rawVecGrowOneCap chOt.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ := by
      unfold rawVecGrowOneCap VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ; simp only [Nat.max_def]; split_ifs <;> omega
    have hgrow1 : 48 * rawVecGrowOneCap chLr.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ := by
      unfold rawVecGrowOneCap VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ; simp only [Nat.max_def]; split_ifs <;> omega
    rw [ext_decimalBytes_eq, ext_dirValidRead_eq, ext_oneTimeKyberDirBytes_eq] at hvr0
    rw [ext_decimalBytes_eq, ext_dirValidRead_eq, ext_lastResortKyberDirBytes_eq, ext_baseKeysSuffixBytes_eq] at hvr1
    rw [ext_fut32MarkKyber_eq, ext_dirOwn_eq,
      show oneTimeKyberDirBytes.length = 23 from rfl,
      show lastResortKyberDirBytes.length = 26 from rfl]
    exact pure_sepConj_intro_left
      ⟨hx8, hx0, hsret, hself, hpb0, hpb1, hgrow0, hgrow1, hvr0, hvr1, by omega, by omega⟩ (by sep_cancel)
  · intro _ _; dsimp only [ExtDepsStoresSpecs.markKyberPreKeyUsedPollSpec, StoresKyber3a.markKyberPreKeyUsedPollSpec]
    rw [markKyberUsedRes_eq_evalMarkKyberUsed]
    rcases evalMarkKyberUsed entries chOt chLr id signedId baseKey with ⟨ok, chOt', chLr'⟩
    dsimp only
    rw [ext_unitRes_eq, ext_fut32MarkKyber_eq, ext_dirOwn_eq,
      show oneTimeKyberDirBytes.length = 23 from rfl,
      show lastResortKyberDirBytes.length = 26 from rfl]
    set pa' := physAvail - (MARK_KYBER_AUX_PHYS + Nat.max (mallocPhysCost 192)
      (Nat.max (reallocPhysCost (48 * rawVecGrowOneCap chOt.length))
               (reallocPhysCost (48 * rawVecGrowOneCap chLr.length))))
    set sa' := slotsAvail - (MARK_KYBER_AUX_SLOTS + Nat.max (mallocSlotsCost 192)
      (Nat.max (reallocSlotsCost (48 * rawVecGrowOneCap chOt.length))
               (reallocSlotsCost (48 * rawVecGrowOneCap chLr.length))))
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_cancel)

end LibsignalBinary.Proofs.Cli.StoresKyber
