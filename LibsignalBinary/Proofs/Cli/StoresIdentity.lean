/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresIdentity2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresIdentity3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresIdentity4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresIdentity1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2

/-!
# `IdentityFiles` Top Contracts (`Cli.StoresIdentity`)

Exports all 15 `IdentityFiles` `dyn Future` vtable, async trait-method, and `{closure#0}` poll
contracts for `CliExtStoresSpqr` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresIdentity

export LibsignalBinary.Proofs.Cli.StoresIdentity2 (poll_get_local_registration_id_ok poll_get_identity_ok)
export LibsignalBinary.Proofs.Cli.StoresIdentity3 (poll_is_trusted_identity_ok)
export LibsignalBinary.Proofs.Cli.StoresIdentity4 (poll_save_identity_ok)

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac SepProp SepPersistent Entails emp_sepConj ptsTo ptsTo_nil
  sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (getIdentityKeyPairSym getLocalRegistrationIdSym saveIdentitySym
  isTrustedIdentitySym getIdentitySym getIdentityFutVtAtom saveIdentityFutVtAtom isTrustedIdentityFutVtAtom
  getIdentityKeyPairFutVtAtom getLocalRegistrationIdFutVtAtom getIdentityPollAtom saveIdentityPollAtom
  isTrustedIdentityPollAtom getIdentityKeyPairPollAtom getLocalRegistrationIdPollAtom)
open LibsignalBinary.Proofs.Cli.StoresDefs (DIR_GET_PHYS DIR_GET_SLOTS)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (abiCallOk_conseq_ctx)
open LibsignalBinary.Proofs.Cli.StoresIdentity1 (getIdentityAtom saveIdentityAtom isTrustedIdentityAtom
  getIdentityKeyPairAtom getLocalRegistrationIdAtom idKeyPairFileAtom
  get_identity_vtable_loaded save_identity_vtable_loaded is_trusted_identity_vtable_loaded
  get_identity_key_pair_vtable_loaded get_local_registration_id_vtable_loaded
  rodata_id_key_pair_file_ptsTo identity_files_get_identity_atom_ok identity_files_save_identity_atom_ok
  identity_files_is_trusted_identity_atom_ok identity_files_get_identity_key_pair_atom_ok
  identity_files_get_local_registration_id_atom_ok dirValidRead_iff
  identity_files_get_identity_key_pair_poll_atom_ok)
open LibsignalBinary.Proofs.Cli.StoresIdentity3 (dirOwn_eq)

/-! ## 1. `IdentityFiles` `dyn Future` Vtables & Async Trait-Method Contracts -/

theorem vt_get_id_kp_of_ctx {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ CliStoresLoadedCtx pl) :
    ctx ⊢ ExtDepsStoresLayout.DynFutureVtableLoaded pl getIdentityKeyPairFutVtAtom getIdentityKeyPairPollAtom 16 :=
  hctx.trans (get_identity_key_pair_vtable_loaded pl)

theorem vt_get_local_reg_of_ctx {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ CliStoresLoadedCtx pl) :
    ctx ⊢ ExtDepsStoresLayout.DynFutureVtableLoaded pl getLocalRegistrationIdFutVtAtom getLocalRegistrationIdPollAtom 16 :=
  hctx.trans (get_local_registration_id_vtable_loaded pl)

theorem vt_save_identity_of_ctx {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ CliStoresLoadedCtx pl) :
    ctx ⊢ ExtDepsStoresLayout.DynFutureVtableLoaded pl saveIdentityFutVtAtom saveIdentityPollAtom 32 :=
  hctx.trans (save_identity_vtable_loaded pl)

theorem vt_is_trusted_id_of_ctx {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ CliStoresLoadedCtx pl) :
    ctx ⊢ ExtDepsStoresLayout.DynFutureVtableLoaded pl isTrustedIdentityFutVtAtom isTrustedIdentityPollAtom 32 :=
  hctx.trans (is_trusted_identity_vtable_loaded pl)

theorem vt_get_identity_of_ctx {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ CliStoresLoadedCtx pl) :
    ctx ⊢ ExtDepsStoresLayout.DynFutureVtableLoaded pl getIdentityFutVtAtom getIdentityPollAtom 24 :=
  hctx.trans (get_identity_vtable_loaded pl)

theorem get_id_kp_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hsym : pl.symAddr getIdentityKeyPairSym = pl.atomAddr getIdentityKeyPairAtom.id := by rfl)
    (selfPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr getIdentityKeyPairSym) ctx
      (ExtDepsStoresSpecs.getIdentityKeyPairSpec m selfPtr physAvail slotsAvail) := by
  rw [hsym]; exact identity_files_get_identity_key_pair_atom_ok hpl hctx hext selfPtr physAvail slotsAvail

theorem get_local_reg_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hsym : pl.symAddr getLocalRegistrationIdSym = pl.atomAddr getLocalRegistrationIdAtom.id := by rfl)
    (selfPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr getLocalRegistrationIdSym) ctx
      (ExtDepsStoresSpecs.getLocalRegistrationIdSpec m selfPtr physAvail slotsAvail) := by
  rw [hsym]; exact identity_files_get_local_registration_id_atom_ok hpl hctx hext selfPtr physAvail slotsAvail

theorem save_identity_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hsym : pl.symAddr saveIdentitySym = pl.atomAddr saveIdentityAtom.id := by rfl)
    (selfPtr addrPtr keyPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr saveIdentitySym) ctx
      (ExtDepsStoresSpecs.saveIdentitySpec m selfPtr addrPtr keyPtr physAvail slotsAvail) := by
  rw [hsym]; exact identity_files_save_identity_atom_ok hpl hctx hext selfPtr addrPtr keyPtr physAvail slotsAvail

theorem is_trusted_id_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hsym : pl.symAddr isTrustedIdentitySym = pl.atomAddr isTrustedIdentityAtom.id := by rfl)
    (selfPtr addrPtr keyPtr : BitVec 64) (dir : BitVec 8) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr isTrustedIdentitySym) ctx
      (ExtDepsStoresSpecs.isTrustedIdentitySpec m selfPtr addrPtr keyPtr dir physAvail slotsAvail) := by
  rw [hsym]; exact identity_files_is_trusted_identity_atom_ok hpl hctx hext selfPtr addrPtr keyPtr dir physAvail slotsAvail

theorem get_identity_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hsym : pl.symAddr getIdentitySym = pl.atomAddr getIdentityAtom.id := by rfl)
    (selfPtr addrPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr getIdentitySym) ctx
      (ExtDepsStoresSpecs.getIdentitySpec m selfPtr addrPtr physAvail slotsAvail) := by
  rw [hsym]; exact identity_files_get_identity_atom_ok hpl hctx hext selfPtr addrPtr physAvail slotsAvail

/-! ## 2. `poll_get_id_kp_ok` & Re-exports of `{closure#0}` Poll Contracts -/

private theorem pull_pure_3 {A B : SepProp} {φ : Prop} {R Q : SepProp} (h : φ → A ∗ B ∗ R ⊢ Q) :
    A ∗ B ∗ ⌜φ⌝ ∗ R ⊢ Q := Entails.trans (by sep_perm : (A ∗ B ∗ ⌜φ⌝ ∗ R) ⊢ ⌜φ⌝ ∗ (A ∗ B ∗ R)) (pure_sepConj_elim_left h)

theorem poll_get_id_kp_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr futPtr selfPtr : BitVec 64) (dqOwn dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (chOwn : List (List (BitVec 8) × List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : 32944 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ stackNeed)
    (hphys : DIR_GET_PHYS + keyCodecPhys ≤ physNeed) (hslots : DIR_GET_SLOTS + keyCodecSlots ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr getIdentityKeyPairPollAtom.id) ctx
      (ExtDepsStoresSpecs.getIdentityKeyPairPollSpec m sretPtr futPtr selfPtr dqOwn dqFs
        entries chOwn physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine abiCallOk_conseq_ctx hstack ?_ ?_
    (identity_files_get_identity_key_pair_poll_atom_ok hpl hctx hext hintra sretPtr futPtr selfPtr
      dqOwn .discarded .discarded dqFs entries chOwn physAvail slotsAvail)
  · intro rb; dsimp only [ExtDepsStoresSpecs.getIdentityKeyPairPollSpec, StoresIdentity1.getIdKpPollAtomSpec]
    rw [dirOwn_eq, dirValidRead_iff]
    have hro := hctx.trans (rodata_id_key_pair_file_ptsTo pl)
    sep_rw [hro]; apply pure_sepConj_elim_left; intro hfn_bnd
    apply pull_pure_3; rintro ⟨hx8, hx0, _, hsret, hvread, hp, hs⟩
    refine Entails.trans (by rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl : _ ⊢ ptsTo 1#64 .discarded [] ∗ _) ?_
    exact pure_sepConj_intro_left ⟨hx8, hx0, hsret, hfn_bnd, hvread, by omega, by omega⟩
      (by dsimp only [idKeyPairFileAtom]; sep_cancel)
  · intro _ _; dsimp only [ExtDepsStoresSpecs.getIdentityKeyPairPollSpec, StoresIdentity1.getIdKpPollAtomSpec]; rw [dirOwn_eq]
    set pa' := physAvail - (DIR_GET_PHYS + keyCodecPhys); set sa' := slotsAvail - (DIR_GET_SLOTS + keyCodecSlots)
    refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_cancel)

end LibsignalBinary.Proofs.Cli.StoresIdentity
