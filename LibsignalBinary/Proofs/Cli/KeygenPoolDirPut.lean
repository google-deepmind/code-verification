/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.MemcmpStrlen
import LibsignalBinary.Proofs.Cli.StoresDir2
import LibsignalBinary.Proofs.Cli.StoresDir3

/-!
# Pooled `DeserHeap0` `RawVec::grow_one`, `str::to_owned`, & `Dir::put` Contracts (`Cli.KeygenPoolDirPut`)

Instantiates the unified `CliAllocIface` proofs in `ParseAlloc`, `StoresDir2`, and `StoresDir3`
at `cliAllocOfDeserHeap0` (full-range `.gib2` `DeserHeap0` pool heap), lifting
`<RawVec<(String, Vec<u8>)>>::grow_one`, `<str as ToOwned>::to_owned`, `Dir::put::<String>`,
and `Dir::put::<&str>` onto `(poolAllocPhys, poolAllocSlots6400)`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenPoolDirPut

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails GName AbiCallOk
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_mono
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement mkMallocngIfaceGib2)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Defs (bcmpSpec)
open LibsignalBinary.Proofs.Runtime.MemcmpStrlen (bcmp_sym_ok)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (CliAllocIface)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParsePlacement CliParseLoadedCtx growOneDirEntrySym)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  growOneDirEntryAtom strToOwnedAtom
  unifiedRawVecGrowOneFreshSpec unifiedRawVecGrowOneGrowSpec unifiedStrToOwnedSpec
  grow_one_dir_entry_fresh_gen_ok grow_one_dir_entry_grow_gen_ok str_to_owned_gen_ok
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresDirPutCtx CliStoresLoadedCtx
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropPlacement DirEntrySliceOwn DirOwn)
open LibsignalBinary.Proofs.Cli.StoresDir2 (unifiedDirPutStringSpec dir_put_string_gen_ok)
open LibsignalBinary.Proofs.Cli.StoresDir3 (unifiedDirPutStrSpec dir_put_str_gen_ok)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  cliDirPutStringAtom cliDirPutStrAtom cliAllocOfDeserHeap0
  dirPutStringPoolPhys dirPutStringPoolSlots6400 dirPutStrPoolPhys dirPutStrPoolSlots6400
  growOneDirEntryFreshDeserSpec growOneDirEntryGrowDeserSpec
  strToOwnedDeserSpec dirPutStringDeserSpec dirPutStrDeserSpec
)

private theorem ext_dirEntrySliceOwn_eq :
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirEntrySliceOwn = DirEntrySliceOwn := by
  funext blk bp dq ch; induction ch generalizing bp with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirEntrySliceOwn, DirEntrySliceOwn]; rw [ih]

private theorem ext_dirOwn_eq :
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn = DirOwn := by
  funext blk p pp pl dq ch
  unfold LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn DirOwn
  rw [ext_dirEntrySliceOwn_eq]

private theorem bcmp_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) :=
  bcmp_sym_ok hplR
    (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
    (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
    p1 p2 dq1 dq2 bs1 bs2

/-- Pooled `<RawVec<(String, Vec<u8>)>>::grow_one` fresh (`cap = 0 → 4`) contract on `DeserHeap0`. -/
theorem grow_one_dir_entry_fresh_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr oldPtr : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
      (growOneDirEntryFreshDeserSpec γ pl selfPtr oldPtr
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  let A := cliAllocOfDeserHeap0 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor
  refine AbiCallOk.conseq
    (spec := unifiedRawVecGrowOneFreshSpec A selfPtr oldPtr 48 remPhys remSlots6400)
    (Nat.le_refl _) (fun _ => by
      dsimp only [growOneDirEntryFreshDeserSpec, unifiedRawVecGrowOneFreshSpec, A, cliAllocOfDeserHeap0]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, by decide, h3, h4⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)
    (grow_one_dir_entry_fresh_gen_ok A selfPtr oldPtr remPhys remSlots6400 hplP hctxP hrt)

/-- Pooled `<RawVec<(String, Vec<u8>)>>::grow_one` realloc (`oldCap → max (2*oldCap) 4`) contract on `DeserHeap0`. -/
theorem grow_one_dir_entry_grow_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
      (growOneDirEntryGrowDeserSpec γ pl selfPtr oldPtr oldCap bs
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  let A := cliAllocOfDeserHeap0 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor
  refine AbiCallOk.conseq
    (spec := unifiedRawVecGrowOneGrowSpec A selfPtr oldPtr 48 oldCap bs remPhys remSlots6400)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => by
      dsimp only [growOneDirEntryGrowDeserSpec, unifiedRawVecGrowOneGrowSpec, A, cliAllocOfDeserHeap0]
      exact sepExists_mono fun _ => by simp only [Nat.add_zero]; exact Entails.rfl)
    (grow_one_dir_entry_grow_gen_ok A selfPtr oldPtr oldCap bs remPhys remSlots6400 hplP hctxP)

/-- Pooled `<str as ToOwned>::to_owned` contract on `DeserHeap0` (`1 ≤ bs.length ≤ 2 ^ 30`). -/
theorem str_to_owned_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr strPtr : BitVec 64) (dqStr : Dfrac) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr strToOwnedAtom.id) ctx
      (strToOwnedDeserSpec γ pl sretPtr strPtr dqStr bs
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  let A := cliAllocOfDeserHeap0 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor
  refine AbiCallOk.conseq
    (spec := unifiedStrToOwnedSpec A sretPtr strPtr dqStr bs remPhys remSlots6400)
    (by dsimp only [unifiedStrToOwnedSpec, strToOwnedDeserSpec, A, cliAllocOfDeserHeap0]; decide)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (str_to_owned_gen_ok A sretPtr strPtr dqStr bs remPhys remSlots6400 hplP hctxP hrt)

/-- Pooled `Dir::put::<String>` contract on `DeserHeap0`. -/
theorem dir_put_string_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl) (hplS : CliStoresPlacement pl) (hplD : CliStoresDropPlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hdirPut : ctx ⊢ CliStoresDirPutCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (dirPtr pathPtr keyStringPtr valVecPtr : BitVec 64) (pathLen : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes valBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliDirPutStringAtom.id) ctx
      (dirPutStringDeserSpec γ pl dirPtr pathPtr keyStringPtr valVecPtr pathLen
        changed nameBytes valBytes gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have _ := hplD
  let A := cliAllocOfDeserHeap0 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor
  refine AbiCallOk.conseq
    (spec := unifiedDirPutStringSpec A dirPtr pathPtr keyStringPtr valVecPtr pathLen
      changed nameBytes valBytes remPhys remSlots6400)
    (by dsimp only [unifiedDirPutStringSpec, dirPutStringDeserSpec, A, cliAllocOfDeserHeap0]; decide)
    (fun _ => by
      dsimp only [dirPutStringDeserSpec, unifiedDirPutStringSpec, dirPutStringPoolPhys,
        dirPutStringPoolSlots6400, A, cliAllocOfDeserHeap0]
      rw [ext_dirOwn_eq]; exact Entails.rfl)
    (fun _ _ => by
      dsimp only [dirPutStringDeserSpec, unifiedDirPutStringSpec, dirPutStringPoolPhys,
        dirPutStringPoolSlots6400, A, cliAllocOfDeserHeap0]
      rw [ext_dirOwn_eq]; exact Entails.rfl)
    (dir_put_string_gen_ok A dirPtr pathPtr keyStringPtr valVecPtr pathLen
      changed nameBytes valBytes remPhys remSlots6400 hplS hdirPut
      (bcmp_in_runtime_ctx hplS.runtime hrt)
      (fun s o pa sa => by
        rw [hplP.sym_grow_one_dir_entry]
        exact grow_one_dir_entry_fresh_gen_ok A s o pa sa hplP hctxP hrt)
      (fun s o oc bs pa sa => by
        rw [hplP.sym_grow_one_dir_entry]
        exact grow_one_dir_entry_grow_gen_ok A s o oc bs pa sa hplP hctxP))

/-- Pooled `Dir::put::<&str>` contract on `DeserHeap0`. -/
theorem dir_put_str_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl) (hplS : CliStoresPlacement pl) (hplD : CliStoresDropPlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hctxS : ctx ⊢ CliStoresLoadedCtx pl)
    (hdirPut : ctx ⊢ CliStoresDirPutCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (dirPtr pathPtr keyPtr valVecPtr : BitVec 64) (pathLen : Nat) (dqKey : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes valBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliDirPutStrAtom.id) ctx
      (dirPutStrDeserSpec γ pl dirPtr pathPtr keyPtr valVecPtr pathLen dqKey
        changed nameBytes valBytes gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have _ := hplD
  let A := cliAllocOfDeserHeap0 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor
  by_cases hk0 : nameBytes.length = 0
  · apply AbiCallOk.of_exact_stack; intro rb _hsp
    dsimp only [dirPutStrDeserSpec]
    exact AtomSep.Reaches.mono_pre (P' :=
        ⌜rb.x0 = dirPtr ∧ rb.x1 = keyPtr ∧ rb.x2 = BitVec.ofNat 64 nameBytes.length ∧
          rb.x3 = valVecPtr ∧ keyPtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
          1 ≤ nameBytes.length ∧ nameBytes.length ≤ 2 ^ 30 ∧
          48 * LibsignalBinary.Proofs.Cli.ParseAlloc.rawVecGrowOneCap changed.length ≤ 2 ^ 30 ∧
          dirPutStrPoolPhys nameBytes.length changed.length ≤ remPhys ∧
          dirPutStrPoolSlots6400 nameBytes.length changed.length ≤ remSlots6400⌝ ∗ _)
      (by sep_perm) (AtomSep.Reaches.pure_left fun h => absurd h.2.2.2.2.2.1 (by omega))
  · refine AbiCallOk.conseq
      (spec := unifiedDirPutStrSpec A dirPtr pathPtr keyPtr valVecPtr pathLen dqKey
        changed nameBytes valBytes remPhys remSlots6400)
      (by dsimp only [unifiedDirPutStrSpec, dirPutStrDeserSpec, A, cliAllocOfDeserHeap0]; decide)
      (fun _ => by
        dsimp only [dirPutStrDeserSpec, unifiedDirPutStrSpec, dirPutStrPoolPhys,
          dirPutStrPoolSlots6400, dirPutStringPoolPhys, dirPutStringPoolSlots6400,
          CliAllocIface.optAllocPhys, CliAllocIface.optAllocSlots, A, cliAllocOfDeserHeap0]
        simp only [hk0, ↓reduceIte]; rw [ext_dirOwn_eq]
        exact pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, _, h6, h7, h8, h9⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h6, h7, h8, h9⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [dirPutStrDeserSpec, unifiedDirPutStrSpec, dirPutStrPoolPhys,
          dirPutStrPoolSlots6400, dirPutStringPoolPhys, dirPutStringPoolSlots6400,
          CliAllocIface.optAllocPhys, CliAllocIface.optAllocSlots, A, cliAllocOfDeserHeap0]
        simp only [hk0, ↓reduceIte]; rw [ext_dirOwn_eq]; exact Entails.rfl)
      (dir_put_str_gen_ok A dirPtr pathPtr keyPtr valVecPtr pathLen dqKey
        changed nameBytes valBytes remPhys remSlots6400 hplS hctxS hdirPut hrt
        (bcmp_in_runtime_ctx hplS.runtime hrt)
        (fun s o pa sa => by
          rw [hplP.sym_grow_one_dir_entry]
          exact grow_one_dir_entry_fresh_gen_ok A s o pa sa hplP hctxP hrt)
        (fun s o oc bs pa sa => by
          rw [hplP.sym_grow_one_dir_entry]
          exact grow_one_dir_entry_grow_gen_ok A s o oc bs pa sa hplP hctxP))

end LibsignalBinary.Proofs.Cli.KeygenPoolDirPut
