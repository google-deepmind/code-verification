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
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AutoCliEngine -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecCommit1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.AllocIfaceDefs
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a

/-!
# Pooled `DeserHeap0` `Stores::commit` Environment (`≤ 409` Files) (`Cli.MainExecCommitPool`)

Defines `DirShortKeys`, `StoresShortKeys`, `cliAllocOfPool`, and `commitEnvOfPool` instantiating
`MainExecCommit1.CommitEnv` over full-range `.gib2` `DeserHeap0` (`KeygenPoolContracts`) for
`Stores::commit` on up to `KEYGEN_MAX_COMMIT_ENTRIES = 409` buffered files (`v0.92.0` `FsTree`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecCommitPool

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Entails GName pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.RustStd (rawVecGrowCapGen)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (unifiedRdlAllocSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (rdlAllocDeserReqSpec rdlReallocDeserReqSpec)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (
  CliAllocIface abiCallOk_of_pointwise cliRdlReallocSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (StoresState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllPlacement CliAllLoadedCtx DirChanges)
open LibsignalBinary.Proofs.Cli.MainExecCommit1 (
  CommitEnv rawVecGrowCapGen_le_bound
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  COMMIT_POOL_ENTRY_PHYS COMMIT_POOL_ENTRY_SLOTS6400 KeygenPoolContracts
)
open LibsignalBinary.Generated.Cli (mainAtom)

/-- Every queued filename key in a `Dir` with prefix length `dirLen` satisfies
`dirLen ≤ 32 ∧ dirLen + 1 + kv.1.length ≤ 63`, keeping all `Stores::commit` temporary path
allocations within the slotted `DeserHeap0` budget (`≤ 2,048` phys and `≤ 2,048` slots6400 per
entry, matching `COMMIT_POOL_ENTRY_{PHYS,SLOTS6400}`). -/
@[expose] def DirShortKeys (dirLen : Nat) (ch : DirChanges) : Prop :=
  dirLen ≤ 32 ∧ ∀ kv ∈ ch, dirLen + 1 + kv.1.length ≤ 63

/-- Every queued filename key across all 8 `Dir`s of `st` satisfies `DirShortKeys` for its
directory prefix length (`0, 10, 15, 23, 26, 17, 8, 6`). -/
@[expose] def StoresShortKeys (st : StoresState) : Prop :=
  DirShortKeys 0 st.identityOwn ∧ DirShortKeys 10 st.identityPeers ∧
  DirShortKeys 15 st.signed ∧ DirShortKeys 23 st.kyberOneTime ∧
  DirShortKeys 26 st.kyberLastResort ∧ DirShortKeys 17 st.oneTime ∧
  DirShortKeys 8 st.sessions ∧ DirShortKeys 6 st.pubDir

private theorem poolAllocPhys_le_384 {r : Nat} (h126 : r ≤ 126) : poolAllocPhys r ≤ 384 := by
  unfold poolAllocPhys; simp only [h126, ↓reduceIte]; split <;> omega

private theorem poolAllocSlots6400_le_625 {r : Nat} (h126 : r ≤ 126) :
    poolAllocSlots6400 r ≤ 625 := by
  unfold poolAllocSlots6400; simp only [h126, ↓reduceIte]
  split <;> [omega; (split <;> [omega; (split <;> omega)])]

/-- `CliAllocIface` instance backed by `KeygenPoolContracts` (`DeserHeap0`). -/
def cliAllocOfPool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {γ : GName} (pool : KeygenPoolContracts onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor : Nat) : CliAllocIface onExit pl ctx where
  Heap := DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
  Block := MallocngBlock γ
  maxReq := 2 ^ 30
  maxReq_le := by decide
  allocPhys := poolAllocPhys
  allocSlots := poolAllocSlots6400
  reallocPhys := poolAllocPhys
  reallocSlots := poolAllocSlots6400
  freeRefund := fun _ => 0
  allocStackNeed := 4880
  reallocStackNeed := 4960
  freeStackNeed := 1680
  Heap_mono := fun hp hs => deserHeap0_mono γ pl hp hs
  alloc_ok rp rs := abiCallOk_of_pointwise fun rb =>
    ⟨rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor rb.x0.toNat rp rs,
      Nat.le_refl _,
      by
        dsimp only [unifiedRdlAllocSpec, rdlAllocDeserReqSpec]
        exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
          pure_sepConj_intro_left ⟨rfl, h1, h2, h3, h4, h5, h6⟩ Entails.rfl,
      fun _ => Entails.rfl,
      pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor rb.x0.toNat rp rs⟩
  realloc_ok ptr bs oldReq rp rs := abiCallOk_of_pointwise fun rb =>
    ⟨rdlReallocDeserReqSpec γ pl ptr bs gid0 ma0 m0 paFloor saFloor oldReq rb.x3.toNat rp rs,
      Nat.le_refl _,
      by
        dsimp only [cliRdlReallocSpec, rdlReallocDeserReqSpec]
        exact pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, h3, h4, rfl, h2, h5, h6, h7, h8, h9, h10⟩ Entails.rfl,
      fun _ => Entails.rfl,
      pool.rust_realloc_ok ptr bs gid0 ma0 m0 paFloor saFloor oldReq rb.x3.toNat rp rs⟩
  dealloc_ok ptr req rp rs := pool.rust_dealloc_ok ptr req gid0 ma0 m0 paFloor saFloor rp rs

/-- `CommitEnv` instance backed by `KeygenPoolContracts` (`DeserHeap0`) for `Stores::commit`. -/
def commitEnvOfPool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {γ : GName} (pool : KeygenPoolContracts onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hmain : ctx ⊢ CodeAtomLoaded mainAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (gid0 ma0 m0 paFloor saFloor remCap : Nat) (hstack : 32768 ≤ remCap) :
    CommitEnv onExit pl ctx where
  alloc := cliAllocOfPool pool gid0 ma0 m0 paFloor saFloor
  hpl := hpl
  hctx := hctx
  hmain := hmain
  hrt := hrt
  entryPhys := COMMIT_POOL_ENTRY_PHYS
  entrySlots := COMMIT_POOL_ENTRY_SLOTS6400
  remCap := remCap
  KeyOk := fun d k => d ≤ 32 ∧ d + 1 + k.length ≤ 63
  hrem_alloc := by dsimp [cliAllocOfPool]; omega
  hrem_realloc := by dsimp [cliAllocOfPool]; omega
  hrem_free := by dsimp [cliAllocOfPool]; omega
  hrem_wf := by omega
  hmax_req := by dsimp [cliAllocOfPool]; decide
  hwrite := pool.write_file_ok
  hempty_budget k _ _ hk := by
    dsimp only [cliAllocOfPool, COMMIT_POOL_ENTRY_PHYS, COMMIT_POOL_ENTRY_SLOTS6400]
    have hp := poolAllocPhys_le_384 (by omega : k.length ≤ 126)
    have hs := poolAllocSlots6400_le_625 (by omega : k.length ≤ 126)
    omega
  hnonempty_budget d k _ hd32 _ hk := by
    dsimp only [cliAllocOfPool, COMMIT_POOL_ENTRY_PHYS, COMMIT_POOL_ENTRY_SLOTS6400]
    have hc1 : rawVecGrowCapGen 1 d (d + 1) ≤ 64 := rawVecGrowCapGen_le_bound (by omega) (by omega) (by omega)
    have hp_d := poolAllocPhys_le_384 (by omega : d ≤ 126)
    have hp_c1 := poolAllocPhys_le_384 (by omega : rawVecGrowCapGen 1 d (d + 1) ≤ 126)
    have hs_d := poolAllocSlots6400_le_625 (by omega : d ≤ 126)
    have hs_c1 := poolAllocSlots6400_le_625 (by omega : rawVecGrowCapGen 1 d (d + 1) ≤ 126)
    by_cases hfit : d + 1 + k.length ≤ rawVecGrowCapGen 1 d (d + 1)
    · simp only [hfit, ↓reduceIte]; omega
    · simp only [hfit, ↓reduceIte]
      have hc2 : rawVecGrowCapGen 1 (rawVecGrowCapGen 1 d (d + 1)) (d + 1 + k.length) ≤ 126 :=
        rawVecGrowCapGen_le_bound (by omega) (by omega) (by omega)
      have hp_c2 := poolAllocPhys_le_384 hc2
      have hs_c2 := poolAllocSlots6400_le_625 hc2
      omega

end LibsignalBinary.Proofs.Cli.MainExecCommitPool
