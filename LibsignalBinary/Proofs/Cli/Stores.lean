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
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Stores1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresIdentity
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey
import LibsignalBinary.Proofs.Cli.StoresKyber3a
import LibsignalBinary.Proofs.Cli.StoresKyber

/-!
# Top-Level `libsignal_cli::stores` Contracts (`Cli.Stores`)

Re-exports all `Cli.Stores1` placement, budget, `StoresDrop`, `stores_new_ok`, `StoresDir`, and
`Parse` contracts, and assembles `CliStoresContracts` (all 37 `Stores` fields of
`ExtDepsStoresSpqr.CliExtStoresSpqr`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.Stores

export LibsignalBinary.Proofs.Cli.Stores1 (
  CliStoresTraitSymPlacement STORES_POLL_FIXED_PHYS STORES_POLL_FIXED_SLOTS
  STORES_SPK_POLL_PHYS STORES_SPK_POLL_SLOTS
)
export LibsignalBinary.Proofs.Cli.Stores1 (
  STORES_KPK_POLL_PHYS STORES_KPK_POLL_SLOTS
  storesSessPollPhys storesSessPollSlots
)
export LibsignalBinary.Proofs.Cli.Stores1 (
  storesKeyPollPhys storesKeyPollSlots
  storesPollStack fut_drop_noop_ok fut_drop_noop_of_stores_ctx
)
export LibsignalBinary.Proofs.Cli.Stores1 (
  stores_new_ok
)
export LibsignalBinary.Proofs.Cli.Stores1 (
  cli_drop_glue_stores_ok cli_drop_glue_session_files_ok cli_drop_glue_identity_files_ok
  cli_drop_glue_spe_any_ok handshake_drop_glue_spe_any_ok
)
export LibsignalBinary.Proofs.Cli.Stores1 (
  cli_drop_glue_spe_ok handshake_drop_glue_spe_ok cli_drop_glue_decode_error_box_ok
  cli_drop_glue_kem_key_pair_ok cli_drop_glue_pre_key_record_ok
)
export LibsignalBinary.Proofs.Cli.Stores1 (
  cli_drop_glue_kyber_pre_key_record_ok cli_drop_glue_signal_message_ok
  cli_drop_glue_pre_key_signal_message_ok dir_put_string_ok dir_put_str_ok
)
export LibsignalBinary.Proofs.Cli.Stores1 (
  dir_get_hit_ok dir_get_ok decimal_stores_ok
  path_stores_ok address_text_stores_ok
)
export LibsignalBinary.Proofs.Cli.Stores1 (
  decode_kyber_pre_key_ok cli_address_ok kem_public_key_deserialize_ok
  cliMainRunLeafDeps_mk cliStoresIntraDeps_mk
)

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac AbiCallOk pure_sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open CryptoGames.LibsignalSession (PublicKey IdentityKey)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (
  IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS reallocSlotsCost_le_io_step
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (cliDropGlueGetIdentityClosureAtom)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DECIMAL_PHYS DECIMAL_SLOTS ADDR_TEXT_PHYS ADDR_TEXT_SLOTS
  DIR_GET_PHYS DIR_GET_SLOTS DECODE_SPK_PHYS DECODE_SPK_SLOTS
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  loadSessionSym storeSessionSym getIdentityKeyPairSym getLocalRegistrationIdSym
  saveIdentitySym isTrustedIdentitySym getIdentitySym getSignedPreKeySym
  getPreKeySym removePreKeySym getKyberPreKeySym markKyberPreKeyUsedSym
  loadSessionFutVtAtom storeSessionFutVtAtom getIdentityKeyPairFutVtAtom
  getLocalRegistrationIdFutVtAtom saveIdentityFutVtAtom isTrustedIdentityFutVtAtom
  getIdentityFutVtAtom getSignedPreKeyFutVtAtom getPreKeyFutVtAtom removePreKeyFutVtAtom
  getKyberPreKeyFutVtAtom markKyberPreKeyUsedFutVtAtom
  loadSessionPollAtom storeSessionPollAtom getIdentityKeyPairPollAtom
  getLocalRegistrationIdPollAtom saveIdentityPollAtom isTrustedIdentityPollAtom
  getIdentityPollAtom getSignedPreKeyPollAtom getPreKeyPollAtom removePreKeyPollAtom
  getKyberPreKeyPollAtom markKyberPreKeyUsedPollAtom
  DynFutureVtableLoaded noopRetSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  loadSessionSpec storeSessionSpec getIdentityKeyPairSpec getLocalRegistrationIdSpec
  saveIdentitySpec isTrustedIdentitySpec getIdentitySpec getSignedPreKeySpec
  getPreKeySpec removePreKeySpec getKyberPreKeySpec markKyberPreKeyUsedSpec
  loadSessionPollSpec storeSessionPollSpec getIdentityKeyPairPollSpec
  getLocalRegistrationIdPollSpec saveIdentityPollSpec isTrustedIdentityPollSpec
  getIdentityPollSpec getSignedPreKeyPollSpec getPreKeyPollSpec removePreKeyPollSpec
  getKyberPreKeyPollSpec markKyberPreKeyUsedPollSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.StoresKyber3a (MARK_KYBER_AUX_PHYS MARK_KYBER_AUX_SLOTS)
open LibsignalBinary.Proofs.Cli.Stores1 (
  reallocPhysCost_le_6144 mallocSlotsCost_le_step abiCallOk_of_pre_false
)

/-! ## Fixed-Budget `{closure#0}` Poll Contracts & Unified `CliStoresContracts` Bundle -/

/-- Complete `Stores` contract bundle matching the 37 `Stores` fields of
`ExtDepsStoresSpqr.CliExtStoresSpqr` (`fut_drop_noop_ok`, all 12 `vt_*`, all 12 async `*_ok`
trait methods, and all 12 `{closure#0}` `poll_*_ok` closures). -/
structure CliStoresContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sops : CliStoresSpqrOps) : Prop where
  fut_drop_noop_ok :
    AbiCallOk onExit (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) ctx noopRetSpec
  vt_load_session : ctx ⊢ DynFutureVtableLoaded pl loadSessionFutVtAtom loadSessionPollAtom 24
  vt_store_session : ctx ⊢ DynFutureVtableLoaded pl storeSessionFutVtAtom storeSessionPollAtom 32
  vt_get_id_kp :
    ctx ⊢ DynFutureVtableLoaded pl getIdentityKeyPairFutVtAtom getIdentityKeyPairPollAtom 16
  vt_get_local_reg :
    ctx ⊢ DynFutureVtableLoaded pl getLocalRegistrationIdFutVtAtom getLocalRegistrationIdPollAtom 16
  vt_save_identity : ctx ⊢ DynFutureVtableLoaded pl saveIdentityFutVtAtom saveIdentityPollAtom 32
  vt_is_trusted_id :
    ctx ⊢ DynFutureVtableLoaded pl isTrustedIdentityFutVtAtom isTrustedIdentityPollAtom 32
  vt_get_identity : ctx ⊢ DynFutureVtableLoaded pl getIdentityFutVtAtom getIdentityPollAtom 24
  vt_get_spk : ctx ⊢ DynFutureVtableLoaded pl getSignedPreKeyFutVtAtom getSignedPreKeyPollAtom 16
  vt_get_opk : ctx ⊢ DynFutureVtableLoaded pl getPreKeyFutVtAtom getPreKeyPollAtom 16
  vt_remove_opk : ctx ⊢ DynFutureVtableLoaded pl removePreKeyFutVtAtom removePreKeyPollAtom 16
  vt_get_kpk : ctx ⊢ DynFutureVtableLoaded pl getKyberPreKeyFutVtAtom getKyberPreKeyPollAtom 16
  vt_mark_kpk :
    ctx ⊢ DynFutureVtableLoaded pl markKyberPreKeyUsedFutVtAtom markKyberPreKeyUsedPollAtom 32
  load_session_ok : ∀ s a pa sa,
    AbiCallOk onExit (pl.symAddr loadSessionSym) ctx (loadSessionSpec m s a pa sa)
  store_session_ok : ∀ s a r pa sa,
    AbiCallOk onExit (pl.symAddr storeSessionSym) ctx (storeSessionSpec m s a r pa sa)
  get_id_kp_ok : ∀ s pa sa,
    AbiCallOk onExit (pl.symAddr getIdentityKeyPairSym) ctx (getIdentityKeyPairSpec m s pa sa)
  get_local_reg_ok : ∀ s pa sa,
    AbiCallOk onExit (pl.symAddr getLocalRegistrationIdSym) ctx (getLocalRegistrationIdSpec m s pa sa)
  save_identity_ok : ∀ s a k pa sa,
    AbiCallOk onExit (pl.symAddr saveIdentitySym) ctx (saveIdentitySpec m s a k pa sa)
  is_trusted_id_ok : ∀ s a k d pa sa,
    AbiCallOk onExit (pl.symAddr isTrustedIdentitySym) ctx (isTrustedIdentitySpec m s a k d pa sa)
  get_identity_ok : ∀ s a pa sa,
    AbiCallOk onExit (pl.symAddr getIdentitySym) ctx (getIdentitySpec m s a pa sa)
  get_spk_ok : ∀ s id pa sa,
    AbiCallOk onExit (pl.symAddr getSignedPreKeySym) ctx (getSignedPreKeySpec m s id pa sa)
  get_opk_ok : ∀ s id pa sa,
    AbiCallOk onExit (pl.symAddr getPreKeySym) ctx (getPreKeySpec m s id pa sa)
  remove_opk_ok : ∀ s id pa sa,
    AbiCallOk onExit (pl.symAddr removePreKeySym) ctx (removePreKeySpec m s id pa sa)
  get_kpk_ok : ∀ s id pa sa,
    AbiCallOk onExit (pl.symAddr getKyberPreKeySym) ctx (getKyberPreKeySpec m s id pa sa)
  mark_kpk_ok : ∀ s bk id sid pa sa,
    AbiCallOk onExit (pl.symAddr markKyberPreKeyUsedSym) ctx
      (markKyberPreKeyUsedSpec m s bk id sid pa sa)
  poll_load_session_ok : ∀ sr fp sp ap d1 d2 d3 e ch nm dv pa sa,
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sops.sessDec sops.sessDeserBounded sr fp sp ap d1 d2 d3 e ch nm dv
        pa sa sops.sessPollPhys sops.sessPollSlots sops.pollStack)
  poll_store_session_ok : ∀ sr fp sp ap rp d1 d2 ch nm dv pr cu pa sa,
    AbiCallOk onExit (pl.atomAddr storeSessionPollAtom.id) ctx
      (storeSessionPollSpec m sops.sessEnc sops.sessSerBounded sr fp sp ap rp d1 d2 ch nm dv pr cu
        pa sa sops.sessPollPhys sops.sessPollSlots sops.pollStack)
  poll_get_id_kp_ok : ∀ sr fp sp d1 d2 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr getIdentityKeyPairPollAtom.id) ctx
      (getIdentityKeyPairPollSpec m sr fp sp d1 d2 e ch
        pa sa sops.keyPollPhys sops.keyPollSlots sops.pollStack)
  poll_get_local_reg_ok : ∀ sr fp sp d1 d2 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr getLocalRegistrationIdPollAtom.id) ctx
      (getLocalRegistrationIdPollSpec m sr fp sp d1 d2 e ch
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  poll_save_identity_ok : ∀ sr fp sp ap kp d1 d2 d3 e ch nm dv ik pa sa,
    AbiCallOk onExit (pl.atomAddr saveIdentityPollAtom.id) ctx
      (saveIdentityPollSpec m sr fp sp ap kp d1 d2 d3 e ch nm dv ik
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  poll_is_trusted_id_ok : ∀ sr fp sp ap kp dr d1 d2 d3 d4 e ch nm dv ik pa sa,
    AbiCallOk onExit (pl.atomAddr isTrustedIdentityPollAtom.id) ctx
      (isTrustedIdentityPollSpec m sr fp sp ap kp dr d1 d2 d3 d4 e ch nm dv ik
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  poll_get_identity_ok : ∀ sr fp sp ap d1 d2 d3 e ch nm dv pa sa,
    AbiCallOk onExit (pl.atomAddr getIdentityPollAtom.id) ctx
      (getIdentityPollSpec m sr fp sp ap d1 d2 d3 e ch nm dv
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  poll_get_spk_ok : ∀ sr fp sp id d1 d2 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sr fp sp id d1 d2 e ch
        pa sa sops.spkPollPhys sops.spkPollSlots sops.pollStack)
  poll_get_opk_ok : ∀ sr fp sp id d1 d2 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (getPreKeyPollSpec m sr fp sp id d1 d2 e ch
        pa sa sops.keyPollPhys sops.keyPollSlots sops.pollStack)
  poll_remove_opk_ok : ∀ sr fp sp id d1 e ch pa sa,
    AbiCallOk onExit (pl.atomAddr removePreKeyPollAtom.id) ctx
      (removePreKeyPollSpec m sr fp sp id d1 e ch
        pa sa sops.pollPhys sops.pollSlots sops.pollStack)
  poll_get_kpk_ok : ∀ sr fp sp id d1 d2 d3 e c1 c2 pa sa,
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sr fp sp id d1 d2 d3 e c1 c2
        pa sa sops.kpkPollPhys sops.kpkPollSlots sops.pollStack)
  poll_mark_kpk_ok : ∀ sr fp sp bp id sid d1 d2 e c1 c2 bk pa sa,
    AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ctx
      (markKyberPreKeyUsedPollSpec m sr fp sp bp id sid d1 d2 e c1 c2 bk
        pa sa sops.keyPollPhys sops.keyPollSlots sops.pollStack)

private theorem nat_max_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : Nat.max a b ≤ c := by
  dsimp only [Nat.max]; omega
private theorem grow48_le_6144 {n : Nat} (hn : n ≤ 64) : 48 * rawVecGrowOneCap n ≤ 6144 := by
  unfold rawVecGrowOneCap; simp only [Nat.max_def]; split_ifs <;> omega
private theorem dir_get_phys_eq : DIR_GET_PHYS = 13000000 := by decide
private theorem decimal_phys_eq : DECIMAL_PHYS = 2200000 := by decide
private theorem addr_text_phys_eq : ADDR_TEXT_PHYS = 8800000 := by decide
private theorem decode_spk_phys_eq : DECODE_SPK_PHYS = 52800000 := by decide
private theorem mark_kyber_aux_phys_eq : MARK_KYBER_AUX_PHYS = 43600000 := by decide
private theorem io_step_phys_eq : IO_STEP_PHYS = 2200000 := by decide

theorem poll_store_session_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop}
    {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr futPtr selfPtr addrPtr recPtr : BitVec 64) (dqAddr dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : storesPollStack m ≤ stackNeed)
    (hphys : storesSessPollPhys sessCodecPhys ≤ physNeed)
    (hslots : storesSessPollSlots sessCodecSlots ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr storeSessionPollAtom.id) ctx
      (storeSessionPollSpec m sessEnc sessSerBounded sretPtr futPtr selfPtr addrPtr recPtr
        dqAddr dqRec changed nameBytes devId prev curr
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  by_cases hch : changed.length ≤ 64
  · have hreq := grow48_le_6144 hch
    have hrp := reallocPhysCost_le_6144 hreq
    have hrs := reallocSlotsCost_le_io_step (48 * rawVecGrowOneCap changed.length)
    have hmp192 : mallocPhysCost 192 = 140288 := by decide
    have hms192 := mallocSlotsCost_le_step 192
    have hmaxP : Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap changed.length)) ≤ 425984 :=
      nat_max_le (by rw [hmp192]; omega) hrp
    have hmaxS : Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap changed.length)) ≤ IO_STEP_SLOTS :=
      nat_max_le hms192 hrs
    refine StoresSessionPreKey.poll_store_session_ok hpl hctx hext hintra
      sretPtr futPtr selfPtr addrPtr recPtr dqAddr dqRec changed nameBytes devId prev curr
      physAvail slotsAvail physNeed slotsNeed stackNeed
      (by dsimp [storesPollStack] at hstack; omega)
      (by unfold storesSessPollPhys at hphys; rw [addr_text_phys_eq]; omega)
      (by dsimp only [storesSessPollSlots, ADDR_TEXT_SLOTS, IO_STEP_SLOTS] at hslots hmaxS ⊢; omega)
  · refine abiCallOk_of_pre_false fun rb => ?_
    dsimp only [storeSessionPollSpec]
    exact pure_sepConj_elim_left fun ⟨_, _, _, _, _, hch64, _, _, _⟩ => False.elim (hch hch64)

theorem poll_save_identity_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr futPtr selfPtr addrPtr keyPtr : BitVec 64) (dqAddr dqKey dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (chPeers : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (ik : IdentityKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : storesPollStack m ≤ stackNeed)
    (hphys : STORES_POLL_FIXED_PHYS ≤ physNeed)
    (hslots : STORES_POLL_FIXED_SLOTS ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr saveIdentityPollAtom.id) ctx
      (saveIdentityPollSpec m sretPtr futPtr selfPtr addrPtr keyPtr
        dqAddr dqKey dqFs entries chPeers nameBytes devId ik
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  by_cases hch : chPeers.length ≤ 64
  · have hreq := grow48_le_6144 hch
    have hrp := reallocPhysCost_le_6144 hreq
    have hrs := reallocSlotsCost_le_io_step (48 * rawVecGrowOneCap chPeers.length)
    have hmp33 : mallocPhysCost 33 = 132656 := by decide
    have hmp192 : mallocPhysCost 192 = 140288 := by decide
    have hms33 := mallocSlotsCost_le_step 33
    have hms192 := mallocSlotsCost_le_step 192
    have hmaxP : Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)) ≤ 425984 :=
      nat_max_le (by rw [hmp192]; omega) hrp
    have hmaxS : Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)) ≤ IO_STEP_SLOTS :=
      nat_max_le hms192 hrs
    refine StoresIdentity.poll_save_identity_ok hpl hctx hext hintra
      sretPtr futPtr selfPtr addrPtr keyPtr dqAddr dqKey dqFs entries chPeers nameBytes devId ik
      physAvail slotsAvail physNeed slotsNeed stackNeed
      (by dsimp [storesPollStack] at hstack; omega)
      (by unfold STORES_POLL_FIXED_PHYS at hphys; rw [hmp33, dir_get_phys_eq, io_step_phys_eq]; omega)
      (by dsimp only [STORES_POLL_FIXED_SLOTS, DIR_GET_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hslots hms33 hmaxS ⊢; omega)
  · refine abiCallOk_of_pre_false fun rb => ?_
    dsimp only [saveIdentityPollSpec]
    exact pure_sepConj_elim_left fun ⟨_, _, _, _, _, _, hch64, _, _, _⟩ => False.elim (hch hch64)

theorem poll_remove_pre_key_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr futPtr selfPtr : BitVec 64) (id : BitVec 32) (dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : storesPollStack m ≤ stackNeed)
    (hphys : STORES_POLL_FIXED_PHYS ≤ physNeed)
    (hslots : STORES_POLL_FIXED_SLOTS ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr removePreKeyPollAtom.id) ctx
      (removePreKeyPollSpec m sretPtr futPtr selfPtr id dqFs
        entries changed physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  by_cases hch : changed.length ≤ 64
  · have hreq := grow48_le_6144 hch
    have hrp := reallocPhysCost_le_6144 hreq
    have hrs := reallocSlotsCost_le_io_step (48 * rawVecGrowOneCap changed.length)
    have hmp192 : mallocPhysCost 192 = 140288 := by decide
    have hms192 := mallocSlotsCost_le_step 192
    have hmaxP : Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap changed.length)) ≤ 425984 :=
      nat_max_le (by rw [hmp192]; omega) hrp
    have hmaxS : Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap changed.length)) ≤ IO_STEP_SLOTS :=
      nat_max_le hms192 hrs
    refine StoresSessionPreKey.poll_remove_pre_key_ok hpl hctx hext hintra
      sretPtr futPtr selfPtr id dqFs entries changed
      physAvail slotsAvail physNeed slotsNeed stackNeed
      (by dsimp [storesPollStack] at hstack; omega)
      (by unfold STORES_POLL_FIXED_PHYS at hphys; rw [decimal_phys_eq, dir_get_phys_eq]; omega)
      (by dsimp only [STORES_POLL_FIXED_SLOTS, DECIMAL_SLOTS, DIR_GET_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hslots hmaxS ⊢; omega)
  · refine abiCallOk_of_pre_false fun rb => ?_
    dsimp only [removePreKeyPollSpec]
    exact pure_sepConj_elim_left fun ⟨_, _, _, _, hch64, _, _, _⟩ => False.elim (hch hch64)

theorem poll_mark_kyber_pre_key_used_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr futPtr selfPtr baseKeyPtr : BitVec 64) (id signedId : BitVec 32)
    (dqBk dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (chOt chLr : List (List (BitVec 8) × List (BitVec 8)))
    (baseKey : PublicKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : storesPollStack m ≤ stackNeed)
    (hphys : storesKeyPollPhys keyCodecPhys ≤ physNeed)
    (hslots : storesKeyPollSlots keyCodecSlots ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ctx
      (markKyberPreKeyUsedPollSpec m sretPtr futPtr selfPtr baseKeyPtr id signedId
        dqBk dqFs entries chOt chLr baseKey physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  by_cases hch : chOt.length ≤ 64 ∧ chLr.length ≤ 64
  · rcases hch with ⟨hcOt, hcLr⟩
    have hrpOt := reallocPhysCost_le_6144 (grow48_le_6144 hcOt)
    have hrpLr := reallocPhysCost_le_6144 (grow48_le_6144 hcLr)
    have hrsOt := reallocSlotsCost_le_io_step (48 * rawVecGrowOneCap chOt.length)
    have hrsLr := reallocSlotsCost_le_io_step (48 * rawVecGrowOneCap chLr.length)
    have hmp192 : mallocPhysCost 192 = 140288 := by decide
    have hms192 := mallocSlotsCost_le_step 192
    have hmaxP :
        Nat.max (mallocPhysCost 192)
          (Nat.max (reallocPhysCost (48 * rawVecGrowOneCap chOt.length))
            (reallocPhysCost (48 * rawVecGrowOneCap chLr.length))) ≤ 425984 :=
      nat_max_le (by rw [hmp192]; omega) (nat_max_le hrpOt hrpLr)
    have hmaxS :
        Nat.max (mallocSlotsCost 192)
          (Nat.max (reallocSlotsCost (48 * rawVecGrowOneCap chOt.length))
            (reallocSlotsCost (48 * rawVecGrowOneCap chLr.length))) ≤ IO_STEP_SLOTS :=
      nat_max_le hms192 (nat_max_le hrsOt hrsLr)
    have hkp : 44100000 ≤ physNeed := Nat.le_trans (Nat.le_max_left _ _) hphys
    have hks : 1404 ≤ slotsNeed := Nat.le_trans (Nat.le_max_left _ _) hslots
    refine StoresKyber.poll_mark_kyber_pre_key_used_ok hpl hctx hext hintra
      sretPtr futPtr selfPtr baseKeyPtr id signedId dqBk dqFs entries chOt chLr baseKey
      physAvail slotsAvail physNeed slotsNeed stackNeed
      (by dsimp [storesPollStack] at hstack; omega)
      (by rw [mark_kyber_aux_phys_eq]; omega)
      (by dsimp only [MARK_KYBER_AUX_SLOTS, DECIMAL_SLOTS, DIR_GET_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hmaxS ⊢; omega)
  · refine abiCallOk_of_pre_false fun rb => ?_
    dsimp only [markKyberPreKeyUsedPollSpec]
    exact pure_sepConj_elim_left fun ⟨_, _, _, _, _, hc1, hc2, _, _, _, _⟩ =>
      False.elim (hch ⟨hc1, hc2⟩)

/-- Assembles all 37 `Stores` contracts (`fut_drop_noop_ok`, 12 `vt_*`, 12 async `*_ok`, and 12
`poll_*_ok`) from `CliStoresPlacement`, `CliStoresTraitSymPlacement`, `CliStoresLoadedCtx`,
`CliStoresExtDeps`, and `CliStoresIntraDeps` with tight split poll budgets. -/
theorem cliStoresContracts_of_intra {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sops : CliStoresSpqrOps} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl)
    (hsyms : CliStoresTraitSymPlacement pl)
    (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sops.sessDec sops.sessEnc
      sops.sessDeserBounded sops.sessSerBounded
      sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (hstack : storesPollStack m ≤ sops.pollStack)
    (hsessPhys : storesSessPollPhys sessCodecPhys ≤ sops.sessPollPhys)
    (hsessSlots : storesSessPollSlots sessCodecSlots ≤ sops.sessPollSlots)
    (hspkPhys : STORES_SPK_POLL_PHYS ≤ sops.spkPollPhys)
    (hspkSlots : STORES_SPK_POLL_SLOTS ≤ sops.spkPollSlots)
    (hkpkPhys : STORES_KPK_POLL_PHYS ≤ sops.kpkPollPhys)
    (hkpkSlots : STORES_KPK_POLL_SLOTS ≤ sops.kpkPollSlots)
    (hkeyPhys : storesKeyPollPhys keyCodecPhys ≤ sops.keyPollPhys)
    (hkeySlots : storesKeyPollSlots keyCodecSlots ≤ sops.keyPollSlots)
    (hphys : STORES_POLL_FIXED_PHYS ≤ sops.pollPhys)
    (hslots : STORES_POLL_FIXED_SLOTS ≤ sops.pollSlots) :
    CliStoresContracts onExit pl ctx m sops := by
  have hmp14 : mallocPhysCost 14 = 131744 := by decide
  have hms14 := mallocSlotsCost_le_step 14
  have hkeyP2 : 15200000 + keyCodecPhys ≤ sops.keyPollPhys := Nat.le_trans (Nat.le_max_right _ _) hkeyPhys
  have hkeyS2 : 576 + keyCodecSlots ≤ sops.keyPollSlots := Nat.le_trans (Nat.le_max_right _ _) hkeySlots
  refine
    { fut_drop_noop_ok := fut_drop_noop_of_stores_ctx hctx
      vt_load_session := StoresSessionPreKey.vt_load_session_of_ctx hctx
      vt_store_session := StoresSessionPreKey.vt_store_session_of_ctx hctx
      vt_get_id_kp := StoresIdentity.vt_get_id_kp_of_ctx hctx
      vt_get_local_reg := StoresIdentity.vt_get_local_reg_of_ctx hctx
      vt_save_identity := StoresIdentity.vt_save_identity_of_ctx hctx
      vt_is_trusted_id := StoresIdentity.vt_is_trusted_id_of_ctx hctx
      vt_get_identity := StoresIdentity.vt_get_identity_of_ctx hctx
      vt_get_spk := StoresSessionPreKey.vt_get_signed_pre_key_of_ctx hctx
      vt_get_opk := StoresSessionPreKey.vt_get_pre_key_of_ctx hctx
      vt_remove_opk := StoresSessionPreKey.vt_remove_pre_key_of_ctx hctx
      vt_get_kpk := StoresKyber.vt_get_kyber_pre_key_of_ctx hctx
      vt_mark_kpk := StoresKyber.vt_mark_kyber_pre_key_used_of_ctx hctx
      load_session_ok := fun s a pa sa =>
        StoresSessionPreKey.load_session_ok hpl hctx hext hsyms.sym_load_session s a pa sa
      store_session_ok := fun s a r pa sa =>
        StoresSessionPreKey.store_session_ok hpl hctx hext hsyms.sym_store_session s a r pa sa
      get_id_kp_ok := fun s pa sa =>
        StoresIdentity.get_id_kp_ok hpl hctx hext hsyms.sym_get_id_kp s pa sa
      get_local_reg_ok := fun s pa sa =>
        StoresIdentity.get_local_reg_ok hpl hctx hext hsyms.sym_get_local_reg s pa sa
      save_identity_ok := fun s a k pa sa =>
        StoresIdentity.save_identity_ok hpl hctx hext hsyms.sym_save_identity s a k pa sa
      is_trusted_id_ok := fun s a k d pa sa =>
        StoresIdentity.is_trusted_id_ok hpl hctx hext hsyms.sym_is_trusted_id s a k d pa sa
      get_identity_ok := fun s a pa sa =>
        StoresIdentity.get_identity_ok hpl hctx hext hsyms.sym_get_identity s a pa sa
      get_spk_ok := fun s id pa sa =>
        StoresSessionPreKey.get_signed_pre_key_ok hpl hctx hext hsyms.sym_get_spk s id pa sa
      get_opk_ok := fun s id pa sa =>
        StoresSessionPreKey.get_pre_key_ok hpl hctx hext hsyms.sym_get_opk s id pa sa
      remove_opk_ok := fun s id pa sa =>
        StoresSessionPreKey.remove_pre_key_ok hpl hctx hext hsyms.sym_remove_opk s id pa sa
      get_kpk_ok := fun s id pa sa =>
        StoresKyber.get_kyber_pre_key_ok hpl hctx hext hsyms.sym_get_kpk s id pa sa
      mark_kpk_ok := fun s bk id sid pa sa =>
        StoresKyber.mark_kyber_pre_key_used_ok hpl hctx hext hsyms.sym_mark_kpk s bk id sid pa sa
      poll_load_session_ok := fun sr fp sp ap d1 d2 d3 e ch nm dv pa sa =>
        StoresSessionPreKey.poll_load_session_ok hpl hctx hext hintra sr fp sp ap d1 d2 d3 e ch nm dv
          pa sa sops.sessPollPhys sops.sessPollSlots sops.pollStack
          (by dsimp [storesPollStack] at hstack; omega)
          (by unfold storesSessPollPhys at hsessPhys; rw [addr_text_phys_eq, dir_get_phys_eq]; omega)
          (by dsimp [storesSessPollSlots, ADDR_TEXT_SLOTS, DIR_GET_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hsessSlots ⊢; omega)
      poll_store_session_ok := fun sr fp sp ap rp d1 d2 ch nm dv pr cu pa sa =>
        poll_store_session_fixed_ok hpl hctx hext hintra sr fp sp ap rp d1 d2 ch nm dv pr cu
          pa sa sops.sessPollPhys sops.sessPollSlots sops.pollStack hstack hsessPhys hsessSlots
      poll_get_id_kp_ok := fun sr fp sp d1 d2 e ch pa sa =>
        StoresIdentity.poll_get_id_kp_ok hpl hctx hext hintra sr fp sp d1 d2 e ch
          pa sa sops.keyPollPhys sops.keyPollSlots sops.pollStack
          (by dsimp [storesPollStack] at hstack; omega)
          (by rw [dir_get_phys_eq]; omega)
          (by dsimp [DIR_GET_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hkeyS2 ⊢; omega)
      poll_get_local_reg_ok := fun sr fp sp d1 d2 e ch pa sa =>
        StoresIdentity.poll_get_local_registration_id_ok hpl hctx hext hintra sr fp sp d1 d2 e ch
          pa sa sops.pollPhys sops.pollSlots sops.pollStack
          (by dsimp [storesPollStack] at hstack; omega)
          (by unfold STORES_POLL_FIXED_PHYS at hphys; rw [dir_get_phys_eq, hmp14]; omega)
          (by dsimp [STORES_POLL_FIXED_SLOTS, DIR_GET_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hslots hms14 ⊢; omega)
      poll_save_identity_ok := fun sr fp sp ap kp d1 d2 d3 e ch nm dv ik pa sa =>
        poll_save_identity_fixed_ok hpl hctx hext hintra sr fp sp ap kp d1 d2 d3 e ch nm dv ik
          pa sa sops.pollPhys sops.pollSlots sops.pollStack hstack hphys hslots
      poll_is_trusted_id_ok := fun sr fp sp ap kp dr d1 d2 d3 d4 e ch nm dv ik pa sa =>
        StoresIdentity.poll_is_trusted_identity_ok hpl hctx hext hintra sr fp sp ap kp dr
          d1 d2 d3 d4 e ch nm dv ik pa sa sops.pollPhys sops.pollSlots sops.pollStack
          (by dsimp [storesPollStack] at hstack; omega)
          (by unfold STORES_POLL_FIXED_PHYS at hphys; rw [dir_get_phys_eq]; omega)
          (by dsimp [STORES_POLL_FIXED_SLOTS, DIR_GET_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hslots ⊢; omega)
      poll_get_identity_ok := fun sr fp sp ap d1 d2 d3 e ch nm dv pa sa =>
        StoresIdentity.poll_get_identity_ok hpl hctx hext hintra sr fp sp ap d1 d2 d3 e ch nm dv
          pa sa sops.pollPhys sops.pollSlots sops.pollStack
          (by dsimp [storesPollStack] at hstack; omega)
          (by unfold STORES_POLL_FIXED_PHYS at hphys; rw [dir_get_phys_eq]; omega)
          (by dsimp [STORES_POLL_FIXED_SLOTS, DIR_GET_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hslots ⊢; omega)
      poll_get_spk_ok := fun sr fp sp id d1 d2 e ch pa sa =>
        StoresSessionPreKey.poll_get_signed_pre_key_ok hpl hctx hext hintra sr fp sp id d1 d2 e ch
          pa sa sops.spkPollPhys sops.spkPollSlots sops.pollStack
          (by dsimp [storesPollStack] at hstack; omega)
          (by unfold STORES_SPK_POLL_PHYS at hspkPhys; rw [decimal_phys_eq, dir_get_phys_eq, decode_spk_phys_eq]; omega)
          (by dsimp [STORES_SPK_POLL_SLOTS, DECIMAL_SLOTS, DIR_GET_SLOTS, DECODE_SPK_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hspkSlots ⊢; omega)
      poll_get_opk_ok := fun sr fp sp id d1 d2 e ch pa sa =>
        StoresSessionPreKey.poll_get_pre_key_ok hpl hctx hext hintra sr fp sp id d1 d2 e ch
          pa sa sops.keyPollPhys sops.keyPollSlots sops.pollStack
          (by dsimp [storesPollStack] at hstack; omega)
          (by rw [decimal_phys_eq, dir_get_phys_eq]; omega)
          (by dsimp [DECIMAL_SLOTS, DIR_GET_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hkeyS2 ⊢; omega)
      poll_remove_opk_ok := fun sr fp sp id d1 e ch pa sa =>
        poll_remove_pre_key_fixed_ok hpl hctx hext hintra sr fp sp id d1 e ch
          pa sa sops.pollPhys sops.pollSlots sops.pollStack hstack hphys hslots
      poll_get_kpk_ok := fun sr fp sp id d1 d2 d3 e c1 c2 pa sa =>
        StoresKyber.poll_get_kyber_pre_key_ok hpl hctx hext hintra sr fp sp id d1 d2 d3 e c1 c2
          pa sa sops.kpkPollPhys sops.kpkPollSlots sops.pollStack
          (by dsimp [storesPollStack] at hstack; omega)
          (by unfold STORES_KPK_POLL_PHYS at hkpkPhys; rw [decimal_phys_eq, dir_get_phys_eq, decode_spk_phys_eq]; omega)
          (by dsimp [STORES_KPK_POLL_SLOTS, DECIMAL_SLOTS, DIR_GET_SLOTS, DECODE_SPK_SLOTS, IO_CALL_SLOTS, IO_STEP_SLOTS] at hkpkSlots ⊢; omega)
      poll_mark_kpk_ok := fun sr fp sp bp id sid d1 d2 e c1 c2 bk pa sa =>
        poll_mark_kyber_pre_key_used_fixed_ok hpl hctx hext hintra sr fp sp bp id sid d1 d2 e c1 c2 bk
          pa sa sops.keyPollPhys sops.keyPollSlots sops.pollStack hstack hkeyPhys hkeySlots }

end LibsignalBinary.Proofs.Cli.Stores
