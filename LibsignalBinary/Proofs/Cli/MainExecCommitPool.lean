/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Cli.Base
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.MainExecParse2
import LibsignalBinary.Proofs.Cli.MainExecCommit1
import LibsignalBinary.Proofs.Cli.MainExecCommit
import LibsignalBinary.Proofs.Cli.MainExecMain1

/-!
# Pooled `DeserHeap0` `Stores::commit` (`≤ 409` Files, `changed.length ≤ 256`) (`Cli.MainExecCommitPool`)

Verifies `Stores::commit` inside `mainAtom` (`+0x8ac .. +0xf74`) directly over full-range `.gib2`
`DeserHeap0`, handling up to `KEYGEN_MAX_COMMIT_ENTRIES = 409` buffered files (with up to `256`
entries per `Dir` and `StoresShortKeys st`: `dir.length ≤ 32 ∧ dir.length + 1 + key.length ≤ 63`,
covering `pubDir.changed.length = 204`, max `keygen` path length `34`, and arbitrary UUID `.127`
paths up to `51`) at `COMMIT_POOL_ENTRY_PHYS = 2,048` B and
`COMMIT_POOL_ENTRY_SLOTS6400 = 2,048` per file instead of the stateless `6.6 MB`/file bound.

Mirrors `MainExecCommit1` (post-`Dir` entry/array deallocation `+0xa94 .. +0xad8` and empty-prefix
loop `+0x9ec .. +0xa70`), `MainExecCommit` (`+0xa70 .. +0xad8` cleanup and non-empty prefix loop
`+0x900 .. +0xa70`), and `MainExecMain1` (`+0x8bc .. +0xad8` single-`Dir` dispatch and
`+0x8ac .. +0xf74` 8-`Dir` commit), replacing stateless `MallocngIface` calls with `DeserHeap0`
contracts from `KeygenPoolContracts` (`rust_alloc_ok`, `do_reserve_grow_u8_ok`, `write_file_ok`,
`rust_dealloc_ok`) and `deserHeap0_mono`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecCommitPool

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails GName AbiCallOk CodeAtomLoaded MachineRegs StackBelow
  Reaches ReachesAt emp ptsTo ptsToU64 ptsToUninit regsOwn fdCredit fsEntries
  cStringOfBytes updateFsEntries
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right pers_dup
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpy_uninit_sym_ok memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (DirEntrySliceOwn DirOwn StoresState StoresOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliMainDataCtx CliMainDataCtxPart1
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  identitiesDirBytes sessionsDirBytes signedPreKeysDirBytes oneTimePreKeysDirBytes
  oneTimeKyberDirBytes lastResortKyberDirBytes
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx DirChanges cliAllLoadedCtx_to_hrm
)
open LibsignalBinary.Proofs.Cli.IoDefs (
  writeFileOkSpec_frameX16 writeFileOkSpec_frameX30
  reaches_inspect_regs reaches_bupd_focus bv_sub_of_le64 bv_add_nat64 out24_to_uninit
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
)
open LibsignalBinary.Proofs.Cli.ParseDefs (pathBytes)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirEffectivePath)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit reaches_forget_vecHdr24
  reaches_forget_vec_data ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  pubDirBytes CommitEntryValid CommitDirValid commitDirChanges
  totalStoresEntries commitStoresEntries CommitStoresValidBounded DirHeapOwn MainSimdPreserved
)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (mainSimdPreserved_step)
open LibsignalBinary.Proofs.Cli.MainExecCommit1 (
  reaches_here DirEntryRest dirEntry_borrow dirEntry_restore reaches_bind_ctx
  getLsbD_63_false_of_lt FreeLoopRegs
)
open LibsignalBinary.Proofs.Cli.MainExecCommit (
  reaches_inspect_regs3 reaches_inspect_any reaches_rw2 reaches_ent1
  reaches_forget_dirHdr40 dirOwn_open_hdr4 NonemptyLoopRegs
)
open LibsignalBinary.Proofs.Cli.MainExecMain1 (rodata_extract)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  COMMIT_POOL_ENTRY_PHYS COMMIT_POOL_ENTRY_SLOTS6400 KEYGEN_MAX_COMMIT_ENTRIES
  KeygenPoolContracts rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
  cliDoReserveGrowU8DeserSpec_frameX16 cliDoReserveGrowU8DeserSpec_frameX30
)
open LibsignalBinary.Generated.Cli (
  mainAtom cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom lanon_003f00a79e91920624d59726495b7b90_53Atom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
  cliDoReserveGrowU8DeserSpec_frameX16 cliDoReserveGrowU8DeserSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  writeFileOkSpec_frameX16 writeFileOkSpec_frameX30
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

/-! ## 1. Short-Key Predicate & Arithmetic / Spatial Helpers -/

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

private theorem spF_aligned {sp : BitVec 64} (hal : sp.toNat % 16 = 0) (_hbnd : 65536 ≤ sp.toNat) :
    (sp - 1248#64).toNat % 16 = 0 := by bv_omega

private theorem selfPtr_bnd {sp : BitVec 64} (h : 65536 ≤ sp.toNat) :
    ((sp - 96#64) - 0x28#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega

private theorem selfPtr_add16 (sp : BitVec 64) :
    ((sp - 96#64) - 0x28#64) + BitVec.ofNat 64 16 = (sp - 96#64) - 0x18#64 := by bv_omega

private theorem selfPtr_add8 (sp : BitVec 64) :
    (sp - 96#64) - 0x20#64 = ((sp - 96#64) - 0x28#64) + 8#64 := by bv_omega

private theorem cons2_ne_one {n : Nat} (hn : n + 1 + 1 < 2 ^ 63) :
    BitVec.ofNat 64 (n + 1 + 1) ≠ 1#64 := by
  intro heq
  have htn : (BitVec.ofNat 64 (n + 1 + 1)).toNat = 1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; omega

private theorem mul48_cons2_ne_256 {α : Type} {a b : α} {xs : List α}
    (h : (a :: b :: xs).length ≤ 256) :
    BitVec.ofNat 64 (48 * (a :: b :: xs).length) ≠ 48#64 := by
  intro heq
  simp only [List.length_cons] at h heq
  have htn : (BitVec.ofNat 64 (48 * (xs.length + 1 + 1))).toNat = 48 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; omega

private theorem lsl48_len_256 {n : Nat} (hn : n ≤ 256) :
    (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 4 = BitVec.ofNat 64 (48 * n) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 n <<< 1).toNat = 2 * n := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, show 2 ^ 1 = 2 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)).toNat = 3 * n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_shiftLeft, h2, BitVec.toNat_ofNat, Nat.shiftLeft_eq, show 2 ^ 4 = 16 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem cmn1_ne_zero {cap : Nat} (hc : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
  intro hb; have htn : (BitVec.ofNat 64 cap + 1#64).toNat = 0 := congrArg BitVec.toNat hb
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn; omega

private theorem poolAllocPhys_le_384 {r : Nat} (h126 : r ≤ 126) : poolAllocPhys r ≤ 384 := by
  unfold poolAllocPhys; simp only [h126, ↓reduceIte]; split <;> omega

private theorem poolAllocSlots6400_le_625 {r : Nat} (h126 : r ≤ 126) :
    poolAllocSlots6400 r ≤ 625 := by
  unfold poolAllocSlots6400; simp only [h126, ↓reduceIte]
  split <;> [omega; (split <;> [omega; (split <;> omega)])]

private theorem reaches_forget_saved32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp} (spF w0 w1 w2 w3 : BitVec 64)
    (hperm : P ⊢ (ptsTo (spF + 0x18#64) .full (leBytes64 w0) ∗
      ptsTo (spF + 0x20#64) .full (leBytes64 w1 ++ leBytes64 w2) ∗
      ptsTo (spF + 0x30#64) .full (leBytes64 w3)) ∗ Frame)
    (hcont : Reaches onExit pc (ptsToUninit (spF + 0x18#64) 32 ∗ Frame) post) :
    Reaches onExit pc P post := by
  have hb : (ptsTo (spF + 0x18#64) .full (leBytes64 w0) ∗
      ptsTo (spF + 0x20#64) .full (leBytes64 w1 ++ leBytes64 w2) ∗
      ptsTo (spF + 0x30#64) .full (leBytes64 w3)) ⊢ |==> ptsToUninit (spF + 0x18#64) 32 := by
    rw [Carbon.ptsToUninit_add (addr := spF + 0x18#64) (m := 8) (n := 24) (by decide),
        show (spF + 0x18#64) + BitVec.ofNat 64 8 = spF + 0x20#64 by rw [BitVec.add_assoc]; rfl,
        Carbon.ptsToUninit_add (addr := spF + 0x20#64) (m := 16) (n := 8) (by decide),
        show (spF + 0x20#64) + BitVec.ofNat 64 16 = spF + 0x30#64 by rw [BitVec.add_assoc]; rfl]
    change _ ⊢ |==> (ptsToUninit _ (leBytes64 w0).length ∗
      (ptsToUninit _ (leBytes64 w1 ++ leBytes64 w2).length ∗ ptsToUninit _ (leBytes64 w3).length))
    sep_frame
  exact reaches_bupd_focus hb hperm Entails.rfl hcont

private theorem reaches_forget_rawvec24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp} (p w0 w1 w2 : BitVec 64)
    (hperm : P ⊢ (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2)) ∗ Frame)
    (hcont : Reaches onExit pc (ptsToUninit p 24 ∗ Frame) post) :
    Reaches onExit pc P post := by
  have hb : (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2)) ⊢
      |==> ptsToUninit p 24 := by
    rw [← ptsToU64_pair_eq]; dsimp only [ptsToU64]
    rw [show (p + 8#64) + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
    have h := out24_to_uninit p w0 w1 w2; dsimp only [ptsToU64] at h; exact h
  exact reaches_bupd_focus hb hperm Entails.rfl hcont

private theorem save_slots_repack (spF w0 w1 w2 w3 : BitVec 64) :
    (ptsTo (spF + 0x18#64) .full (leBytes64 w0 ++ leBytes64 w1) ∗
      ptsTo (spF + 0x28#64) .full (leBytes64 w2 ++ leBytes64 w3)) =
    (ptsTo (spF + 0x18#64) .full (leBytes64 w0) ∗
      ptsTo (spF + 0x20#64) .full (leBytes64 w1 ++ leBytes64 w2) ∗
      ptsTo (spF + 0x30#64) .full (leBytes64 w3)) := by
  rw [← ptsToU64_pair_eq, ← ptsToU64_pair_eq, ← ptsToU64_pair_eq]; dsimp only [ptsToU64]
  rw [show (spF + 0x18#64) + 8#64 = spF + 0x20#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x20#64) + 8#64 = spF + 0x28#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x28#64) + 8#64 = spF + 0x30#64 by rw [BitVec.add_assoc]; rfl]
  simp only [Carbon.sepConj_assoc]

private theorem dirHeapOwn_nil (block : BitVec 64 → Nat → SepProp) (dirCap : Nat) (bufPtr : BitVec 64) :
    DirHeapOwn block dirCap bufPtr [] ⊢
      if dirCap = 0 then emp else ptsToUninit bufPtr (48 * dirCap) ∗ block bufPtr (48 * dirCap) := by
  unfold DirHeapOwn DirEntrySliceOwn
  apply pure_sepConj_elim_left; intro _
  by_cases hc : dirCap = 0 <;>
    simp only [hc, ↓reduceIte, List.length_nil, Nat.mul_zero, Nat.sub_zero,
      BitVec.add_zero, Carbon.emp_sepConj] <;> exact Entails.rfl

private theorem dirHeapOwn_cons_open (block : BitVec 64 → Nat → SepProp)
    {dirCap : Nat} (hne : dirCap ≠ 0) (bufPtr : BitVec 64)
    (kv : List (BitVec 8) × List (BitVec 8)) (chRest : DirChanges) :
    DirHeapOwn block dirCap bufPtr (kv :: chRest) ⊢
      DirEntrySliceOwn block bufPtr .full (kv :: chRest) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv :: chRest).length))
        (48 * (dirCap - (kv :: chRest).length)) ∗
      block bufPtr (48 * dirCap) := by
  unfold DirHeapOwn; simp only [hne, ↓reduceIte]; exact pure_sepConj_elim_left fun _ => Entails.rfl

private theorem reaches_close_dirHeap {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) {dirCap : Nat} (hne : dirCap ≠ 0) {bufPtr : BitVec 64}
    {kv : List (BitVec 8) × List (BitVec 8)} {chRest : DirChanges}
    (hp : (kv :: chRest).length ≤ dirCap ∧ dirCap < 2 ^ 63 ∧ 48 * dirCap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 48 * dirCap ≤ 2 ^ 64)
    (hperm : P ⊢ (DirEntrySliceOwn block bufPtr .full (kv :: chRest) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv :: chRest).length))
        (48 * (dirCap - (kv :: chRest).length)) ∗
      block bufPtr (48 * dirCap)) ∗ Frame)
    (hcont : Reaches onExit pc (DirHeapOwn block dirCap bufPtr (kv :: chRest) ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left Frame ?_)) hcont
  unfold DirHeapOwn; simp only [hne, ↓reduceIte]; exact pure_sepConj_intro_left hp Entails.rfl

private theorem reaches_ctx_front {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B ctx tail : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ A ∗ B ∗ tail) post) :
    Reaches onExit pc (A ∗ B ∗ ctx ∗ tail) post :=
  Reaches.mono_pre (by sep_perm) h

private theorem reaches_perm {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc P' post) (hp : P ⊢ P') : Reaches onExit pc P post :=
  Reaches.mono_pre hp h

private theorem reaches_merge_uninit_8x40 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) (_hbnd : p.toNat + 320 ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 40 ∗ ptsToUninit (p + 80#64) 40 ∗
      ptsToUninit (p + 120#64) 40 ∗ ptsToUninit (p + 160#64) 40 ∗ ptsToUninit (p + 200#64) 40 ∗
      ptsToUninit (p + 240#64) 40 ∗ ptsToUninit (p + 280#64) 40) ∗ Frame)
    (hcont : Reaches onExit pc (ptsToUninit p 320 ∗ Frame) post) :
    Reaches onExit pc P post := by
  have heq : (ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 40 ∗ ptsToUninit (p + 80#64) 40 ∗
      ptsToUninit (p + 120#64) 40 ∗ ptsToUninit (p + 160#64) 40 ∗ ptsToUninit (p + 200#64) 40 ∗
      ptsToUninit (p + 240#64) 40 ∗ ptsToUninit (p + 280#64) 40) = ptsToUninit p 320 := by
    rw [Carbon.ptsToUninit_add (addr := p) (m := 40) (n := 280) (by omega),
        Carbon.ptsToUninit_add (addr := p + 40#64) (m := 40) (n := 240) (by bv_omega),
        show (p + 40#64) + 40#64 = p + 80#64 by rw [BitVec.add_assoc]; rfl,
        Carbon.ptsToUninit_add (addr := p + 80#64) (m := 40) (n := 200) (by bv_omega),
        show (p + 80#64) + 40#64 = p + 120#64 by rw [BitVec.add_assoc]; rfl,
        Carbon.ptsToUninit_add (addr := p + 120#64) (m := 40) (n := 160) (by bv_omega),
        show (p + 120#64) + 40#64 = p + 160#64 by rw [BitVec.add_assoc]; rfl,
        Carbon.ptsToUninit_add (addr := p + 160#64) (m := 40) (n := 120) (by bv_omega),
        show (p + 160#64) + 40#64 = p + 200#64 by rw [BitVec.add_assoc]; rfl,
        Carbon.ptsToUninit_add (addr := p + 200#64) (m := 40) (n := 80) (by bv_omega),
        show (p + 200#64) + 40#64 = p + 240#64 by rw [BitVec.add_assoc]; rfl,
        Carbon.ptsToUninit_add (addr := p + 240#64) (m := 40) (n := 40) (by bv_omega),
        show (p + 240#64) + 40#64 = p + 280#64 by rw [BitVec.add_assoc]; rfl]
  rw [heq] at hperm; exact Reaches.mono_pre hperm hcont

/-! ## 2. Post-`Dir` Cleanup on `DeserHeap0` (`+0xa70 .. +0xad8`) -/

private theorem commit_free_entry_one_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    {rb0 rb : MachineRegs} {cstrBufPtr bufPtr storesBase elemPtr x20v : BitVec 64}
    {nextIdx pairsLen dirCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap : Nat}
    {k v : List (BitVec 8)}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 65536 ≤ rb0.sp.toNat) (hstack : 32768 ≤ remCap)
    (hregs : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rb)
    (hx20 : rb.x20 = x20v) (hx21 : rb.x21 = elemPtr + 32#64) :
    ReachesAt onExit (pl.atomAddr mainAtom.id + 0xa94#64) (pl.atomAddr mainAtom.id + 0xa88#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
        RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗
        RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full v ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (∃ₛ rb' : MachineRegs,
        ⌜FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rb' ∧
          rb'.x20 = x20v ∧ rb'.x21 = elemPtr + 32#64⌝ ∗
        regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
        ptsToUninit elemPtr 48 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  unfold ReachesAt
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm hctx) (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  have hven_aa4 := hpl.hrm.no_veneers mainAtom.id 0xaa4
  have hven_ab8 := hpl.hrm.no_veneers mainAtom.id 0xab8
  have hspF_al := spF_aligned hsp0_al hsp0_bnd
  have hfree_stk : 1680 ≤ remCap := by omega
  have hsp0_cur := hregs.1
  let rb_in : MachineRegs := { rb with sp := rb0.sp - 1248#64, x20 := x20v, x21 := elemPtr + 32#64 }
  have hrb_eq : rb = rb_in := by
    cases rb; dsimp only [rb_in] at hsp0_cur hx20 hx21 ⊢; subst hsp0_cur hx20 hx21; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  refine reaches_bind_ctx (nextPc := pl.atomAddr mainAtom.id + 0xaa8#64)
    (A := ctx ∗ regsOwn rb_in ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
      RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    (Q := ∃ₛ r1 : MachineRegs,
      ⌜FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase r1 ∧
        r1.x20 = x20v ∧ r1.x21 = elemPtr + 32#64⌝ ∗
      regsOwn r1 ∗ StackBelow (rb0.sp - 1248#64) remCap ∗ ptsToUninit elemPtr 24 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    (by
      unfold ReachesAt; sym_open_inv [RustVecU8Own] as ⟨cap, kBufPtr, _, _, _, _, _⟩
      sym_steps; sym_branch hcbz
      · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
        subst hc0; simp only [↓reduceIte]
        refine reaches_forget_vecHdr24 elemPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_inspect_regs3 fun rCur hrCur => reaches_here (Entails.trans ?_ (sepExists_intro _ rCur))
        have hp : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rCur ∧
            rCur.x20 = x20v ∧ rCur.x21 = elemPtr + 32#64 := by
          rw [hrCur]; exact ⟨⟨rfl, hregs.2.1, hregs.2.2.1, hregs.2.2.2.1, hregs.2.2.2.2.1, hregs.2.2.2.2.2.1,
            hregs.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.2⟩, rfl, rfl⟩
        exact pure_sepConj_intro_left hp (Entails.trans (by sep_perm) (sepConj_elim_right ctx _))
      · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
        simp only [hc_ne, ↓reduceIte]
        refine reaches_forget_vec_data kBufPtr cap _ (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps
        sym_call (pool.rust_dealloc_ok kBufPtr cap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        have hsimd_k := mainSimdPreserved_step hregs.2.2.2.2.2.2.2.2.2 hcs
        refine reaches_forget_vecHdr24 elemPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_inspect_regs3 fun rCur hrCur => reaches_here (Entails.trans ?_ (sepExists_intro _ rCur))
        have hp : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rCur ∧
            rCur.x20 = x20v ∧ rCur.x21 = elemPtr + 32#64 := by
          rw [hrCur]; exact ⟨⟨rfl, hregs.2.1, hregs.2.2.1, hregs.2.2.2.1, hregs.2.2.2.2.1, hregs.2.2.2.2.2.1,
            hregs.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.1, hsimd_k⟩, rfl, rfl⟩
        exact pure_sepConj_intro_left hp (Entails.trans (by sep_perm) (sepConj_elim_right ctx _)))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨rb1, hregs1, hx20_1, hx21_1⟩
  have hsp1 := hregs1.1
  let rb1_in : MachineRegs := { rb1 with sp := rb0.sp - 1248#64, x20 := x20v, x21 := elemPtr + 32#64 }
  have hrb1 : rb1 = rb1_in := by
    cases rb1; dsimp only [rb1_in] at hsp1 hx20_1 hx21_1 ⊢; subst hsp1 hx20_1 hx21_1; rfl
  rw [show regsOwn rb1 = regsOwn rb1_in from congrArg regsOwn hrb1]; clear hrb1
  refine reaches_bind_framed (nextPc := pl.atomAddr mainAtom.id + 0xa88#64)
    (A := ctx ∗ regsOwn rb1_in ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
      RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full v ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    (Q := ∃ₛ r2 : MachineRegs,
      ⌜FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase r2 ∧
        r2.x20 = x20v ∧ r2.x21 = elemPtr + 32#64⌝ ∗
      regsOwn r2 ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
      ptsToUninit (elemPtr + 24#64) 24 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    (by sep_frame; exact Entails.rfl)
    (by
      unfold ReachesAt; sym_open_inv [RustVecU8Own] as ⟨cap, vBufPtr, _, _, _, _, _⟩
      sym_steps; sym_branch hcbz
      · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
        subst hc0; simp only [↓reduceIte]
        refine reaches_forget_vecHdr24 (elemPtr + 24#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_inspect_regs3 fun rCur hrCur => reaches_here (Entails.trans ?_ (sepExists_intro _ rCur))
        have hp : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rCur ∧
            rCur.x20 = x20v ∧ rCur.x21 = elemPtr + 32#64 := by
          rw [hrCur]; exact ⟨⟨rfl, hregs1.2.1, hregs1.2.2.1, hregs1.2.2.2.1, hregs1.2.2.2.2.1, hregs1.2.2.2.2.2.1,
            hregs1.2.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.2.2.2⟩, rfl, rfl⟩
        exact pure_sepConj_intro_left hp (Entails.trans (by sep_perm) (sepConj_elim_right ctx _))
      · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
        simp only [hc_ne, ↓reduceIte]
        refine reaches_forget_vec_data vBufPtr cap _ (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps
        sym_call (pool.rust_dealloc_ok vBufPtr cap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        have hsimd_v := mainSimdPreserved_step hregs1.2.2.2.2.2.2.2.2.2 hcs
        sym_steps 1
        refine reaches_forget_vecHdr24 (elemPtr + 24#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_inspect_regs3 fun rCur hrCur => reaches_here (Entails.trans ?_ (sepExists_intro _ rCur))
        have hp : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rCur ∧
            rCur.x20 = x20v ∧ rCur.x21 = elemPtr + 32#64 := by
          rw [hrCur]; exact ⟨⟨rfl, hregs1.2.1, hregs1.2.2.1, hregs1.2.2.2.1, hregs1.2.2.2.2.1, hregs1.2.2.2.2.2.1,
            hregs1.2.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.2.2.1, hsimd_v⟩, rfl, rfl⟩
        exact pure_sepConj_intro_left hp (Entails.trans (by sep_perm) (sepConj_elim_right ctx _))) ?_
  sym_open_inv as ⟨rb2, hregs2, hx20_2, hx21_2⟩
  refine reaches_merge_uninit elemPtr 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_here (Entails.trans ?_ (sepExists_intro _ rb2))
  exact pure_sepConj_intro_left ⟨hregs2, hx20_2, hx21_2⟩ (by sep_perm)

private theorem commit_free_entries_loop_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    {rb0 : MachineRegs} {cstrBufPtr bufPtr storesBase : BitVec 64}
    {nextIdx pairsLen dirCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap : Nat}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 65536 ≤ rb0.sp.toNat) (hstack : 32768 ≤ remCap) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : DirChanges) (elemPtr : BitVec 64) (rb : MachineRegs),
      (kv :: rest).length < 2 ^ 63 → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 →
      FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rb →
      rb.x20 = BitVec.ofNat 64 (kv :: rest).length → rb.x21 = elemPtr + 32#64 →
      ReachesAt onExit (pl.atomAddr mainAtom.id + 0xa94#64) (pl.atomAddr mainAtom.id + 0xac0#64)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
          DirEntrySliceOwn (MallocngBlock γ) elemPtr .full (kv :: rest) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (∃ₛ rb' : MachineRegs,
          ⌜FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
          ptsToUninit elemPtr (48 * (kv :: rest).length) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  intro kv rest
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm hctx) (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  induction rest generalizing kv with
  | nil =>
    rcases kv with ⟨k, v⟩; intro elemPtr rb hlen hbnd hregs hx20 hx21
    unfold ReachesAt; dsimp only [DirEntrySliceOwn]
    refine reaches_bind_ctx
      (commit_free_entry_one_deser (gid0 := gid0) (ma0 := ma0) (m0 := m0)
        (paFloor := paFloor) (saFloor := saFloor) (remPhys := remPhys) (remSlots6400 := remSlots6400)
        pool hpl hctx hsp0_al hsp0_bnd hstack hregs hx20 hx21)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb1, hregs1, hx20_1, hx21_1⟩
    have hsp1 := hregs1.1
    have hrb1_eq : rb1 = { rb1 with sp := rb0.sp - 1248#64, x20 := 1#64, x21 := elemPtr + 32#64 } := by
      cases rb1; dsimp only [List.length_singleton] at hsp1 hx20_1 hx21_1 ⊢; subst hsp1 hx20_1 hx21_1; rfl
    rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hrb1_eq]; clear hrb1_eq
    simp only [List.length_singleton, Nat.mul_one]; sym_steps 2; sym_branch hbr_eq
    refine reaches_inspect_regs fun rbE hrbE => reaches_here (Entails.trans ?_ (sepExists_intro _ rbE))
    have hregsE : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rbE := by
      rw [hrbE]; exact ⟨rfl, hregs1.2.1, hregs1.2.2.1, hregs1.2.2.2.1, hregs1.2.2.2.2.1,
        hregs1.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.2.1,
        hregs1.2.2.2.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.2.2.2⟩
    exact pure_sepConj_intro_left hregsE (Entails.trans (by sep_perm) (sepConj_elim_right ctx _))
  | cons kv2 rest2 ih =>
    rcases kv with ⟨k, v⟩; intro elemPtr rb hlen hbnd hregs hx20 hx21
    unfold ReachesAt
    rw [show DirEntrySliceOwn (MallocngBlock γ) elemPtr .full ((k, v) :: kv2 :: rest2) =
      (RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗
        RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full v ∗
        DirEntrySliceOwn (MallocngBlock γ) (elemPtr + 48#64) .full (kv2 :: rest2)) from rfl]
    refine reaches_bind_ctx
      (commit_free_entry_one_deser (gid0 := gid0) (ma0 := ma0) (m0 := m0)
        (paFloor := paFloor) (saFloor := saFloor) (remPhys := remPhys) (remSlots6400 := remSlots6400)
        pool hpl hctx hsp0_al hsp0_bnd hstack hregs hx20 hx21)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb1, hregs1, hx20_1, hx21_1⟩
    have hsp1 := hregs1.1
    have hrb1_eq : rb1 =
        { rb1 with sp := rb0.sp - 1248#64, x20 := BitVec.ofNat 64 (((k, v) :: kv2 :: rest2).length),
                   x21 := elemPtr + 32#64 } := by
      cases rb1; dsimp only at hsp1 hx20_1 hx21_1 ⊢; subst hsp1 hx20_1 hx21_1; rfl
    rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hrb1_eq]; clear hrb1_eq
    sym_steps 2; sym_branch hbr_eq
    · exact absurd (beq_iff_eq.mp hbr_eq) (cons2_ne_one (by simp only [List.length_cons] at hlen; exact hlen))
    · refine reaches_inspect_regs fun rbNext hrbNext => ?_
      have hregsN : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rbNext := by
        rw [hrbNext]; exact ⟨rfl, hregs1.2.1, hregs1.2.2.1, hregs1.2.2.2.1, hregs1.2.2.2.2.1,
          hregs1.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.2.1,
          hregs1.2.2.2.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.2.2.2⟩
      have hx20N : rbNext.x20 = BitVec.ofNat 64 ((kv2 :: rest2).length) := by
        rw [hrbNext]; dsimp only [List.length_cons]
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
            bv_sub_of_le64 (by simp only [List.length_cons] at hlen; omega) (by omega)]; congr 1
      have hx21N : rbNext.x21 = (elemPtr + 48#64) + 32#64 := by
        rw [hrbNext]; dsimp only; rw [BitVec.add_assoc]; rfl
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (ih kv2 (elemPtr + 48#64) rbNext (by simp only [List.length_cons] at hlen ⊢; omega)
          (by rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
                Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbnd; omega)]
              simp only [List.length_cons] at hbnd ⊢; omega)
          hregsN hx20N hx21N) ?_
      sym_open_inv as ⟨rbE, hregsE⟩
      have hu : ptsToUninit elemPtr (48 * ((k, v) :: kv2 :: rest2).length) =
          (ptsToUninit elemPtr 48 ∗ ptsToUninit (elemPtr + 48#64) (48 * (kv2 :: rest2).length)) := by
        simp only [List.length_cons]
        rw [show 48 * (rest2.length + 1 + 1) = 48 + 48 * (rest2.length + 1) by omega]
        exact Carbon.ptsToUninit_add (addr := elemPtr) (m := 48) (n := 48 * (rest2.length + 1))
          (by simp only [List.length_cons] at hbnd; omega)
      refine reaches_here (Entails.trans ?_ (sepExists_intro _ rbE))
      exact pure_sepConj_intro_left hregsE (by rw [hu]; sep_perm)

private theorem commit_free_dir_at_ac0_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    {rb0 rb : MachineRegs} {cstrBufPtr bufPtr storesBase : BitVec 64}
    {nextIdx pairsLen dirCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap : Nat}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 65536 ≤ rb0.sp.toNat) (hstack : 32768 ≤ remCap)
    (hcap63 : dirCap < 2 ^ 63) (hbuf_nz : bufPtr ≠ 0#64)
    (hregs : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rb)
    (hk : ∀ rb' : MachineRegs, rb'.sp = rb0.sp - 1248#64 → rb'.x19 = cstrBufPtr →
      rb'.x23 = BitVec.ofNat 64 nextIdx → rb'.x24 = BitVec.ofNat 64 pairsLen →
      rb'.x25 = storesBase → rb'.x26 = 40#64 → rb'.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb' →
      Reaches onExit (pl.atomAddr mainAtom.id + 0xad8#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0xac0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
        (if dirCap = 0 then emp else ptsToUninit bufPtr (48 * dirCap) ∗ MallocngBlock γ bufPtr (48 * dirCap)) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗ rest) post := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm hctx) (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  have hven_ad4 := hpl.hrm.no_veneers mainAtom.id 0xad4
  have hspF_al := spF_aligned hsp0_al hsp0_bnd
  have hfree_stk : 1680 ≤ remCap := by omega
  rcases hregs with ⟨hsp, h19, h22, h23, h24, h25, h26, h27, h29, hsimd⟩
  let rb_in : MachineRegs := { rb with sp := rb0.sp - 1248#64, x22 := bufPtr, x27 := BitVec.ofNat 64 dirCap }
  have hrb_eq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp h22 h27 ⊢; subst hsp h22 h27; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_branch hbr_z
  · have hc0 : dirCap = 0 := by
      have hb := beq_iff_eq.mp hbr_z; have htn : (BitVec.ofNat 64 dirCap).toNat = 0 := by rw [hb]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; exact htn
    subst hc0; simp only [↓reduceIte, Carbon.emp_sepConj]
    refine reaches_inspect_regs fun rbE hrbE => hk rbE (by rw [hrbE]) (by rw [hrbE]; exact h19)
      (by rw [hrbE]; exact h23) (by rw [hrbE]; exact h24) (by rw [hrbE]; exact h25)
      (by rw [hrbE]; exact h26) (by rw [hrbE]; exact h29) (by rw [hrbE]; exact hsimd)
  · have hc_ne : dirCap ≠ 0 := fun h0 => by subst h0; simp at hbr_z
    simp only [hc_ne, ↓reduceIte]; sym_steps 4
    sym_call (pool.rust_dealloc_ok bufPtr (48 * dirCap) gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    have hsimd_ret := mainSimdPreserved_step hsimd hcs
    refine reaches_inspect_regs fun rbE hrbE => Reaches.mono_pre
      (P' := ctx ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗ rest)
      (by sep_perm) (hk rbE (by rw [hrbE]) (by rw [hrbE]; exact h19) (by rw [hrbE]; exact h23)
        (by rw [hrbE]; exact h24) (by rw [hrbE]; exact h25) (by rw [hrbE]; exact h26)
        (by rw [hrbE]; exact h29) (by rw [hrbE]; exact hsimd_ret))

private theorem commit_after_loop_a70_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    {rb0 rb : MachineRegs} {cstrBufPtr bufPtr storesBase : BitVec 64}
    {nextIdx pairsLen dirCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap : Nat}
    {changed : DirChanges} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 65536 ≤ rb0.sp.toNat) (hstack : 32768 ≤ remCap)
    (hlen_pos : 1 ≤ changed.length) (hlen_le : changed.length ≤ 256)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr)
    (h20 : rb.x20 = BitVec.ofNat 64 changed.length) (h24 : rb.x24 = BitVec.ofNat 64 pairsLen)
    (h29 : rb.x29 = rb0.sp - 96#64) (hsimd : MainSimdPreserved rb0 rb)
    (hk : ∀ rb' : MachineRegs, rb'.sp = rb0.sp - 1248#64 → rb'.x19 = cstrBufPtr →
      rb'.x23 = BitVec.ofNat 64 nextIdx → rb'.x24 = BitVec.ofNat 64 pairsLen →
      rb'.x25 = storesBase → rb'.x26 = 40#64 → rb'.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb' →
      Reaches onExit (pl.atomAddr mainAtom.id + 0xad8#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0xa70#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
        ptsTo ((rb0.sp - 1248#64) + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 dirCap)) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x20#64) .full (leBytes64 bufPtr ++ leBytes64 storesBase) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 nextIdx)) ∗
        DirHeapOwn (MallocngBlock γ) dirCap bufPtr changed ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗ rest) post := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm hctx) (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  cases hc_list : changed with
  | nil => simp [hc_list] at hlen_pos
  | cons kv chRest =>
    subst hc_list; unfold DirHeapOwn; sym_open_inv as ⟨hle_cap, hc63, _, hbuf_nz, _, hbuf_bnd⟩
    have hcap_ne : dirCap ≠ 0 := by simp at hle_cap; omega
    simp only [hcap_ne, ↓reduceIte]
    let rb_in : MachineRegs :=
      { rb with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x20 := BitVec.ofNat 64 (kv :: chRest).length,
                x24 := BitVec.ofNat 64 pairsLen, x29 := rb0.sp - 96#64 }
    have hrb_eq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp h19 h20 h24 h29 ⊢; subst hsp h19 h20 h24 h29; rfl
    rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
    sym_steps 6
    refine reaches_forget_saved32 (rb0.sp - 1248#64) (BitVec.ofNat 64 dirCap) bufPtr storesBase
      (BitVec.ofNat 64 nextIdx) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_inspect_regs3 fun rbL hrbL => ?_
    have hregsL : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rbL := by
      rw [hrbL]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩
    refine reaches_ent1 (A := ctx) Entails.rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bind_ctx
      (commit_free_entries_loop_deser (gid0 := gid0) (ma0 := ma0) (m0 := m0)
        (paFloor := paFloor) (saFloor := saFloor) (remPhys := remPhys) (remSlots6400 := remSlots6400)
        pool hpl hctx hsp0_al hsp0_bnd hstack kv chRest bufPtr rbL
        (by simp at hlen_le ⊢; omega) (by omega) hregsL (by rw [hrbL]) (by rw [hrbL]))
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rbAc, hregsAc⟩
    have hu_full : ptsToUninit bufPtr (48 * dirCap) =
        (ptsToUninit bufPtr (48 * (kv :: chRest).length) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * (kv :: chRest).length)) (48 * (dirCap - (kv :: chRest).length))) := by
      conv => lhs; rw [show 48 * dirCap = 48 * (kv :: chRest).length + 48 * (dirCap - (kv :: chRest).length) from by omega]
      exact Carbon.ptsToUninit_add (by omega)
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rbAc ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
        (if dirCap = 0 then emp else ptsToUninit bufPtr (48 * dirCap) ∗ MallocngBlock γ bufPtr (48 * dirCap)) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗
        (ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗ rest))
      (by simp only [hcap_ne, ↓reduceIte, hu_full]; sep_perm) ?_
    exact commit_free_dir_at_ac0_deser pool hpl hctx hsp0_al hsp0_bnd hstack hc63 hbuf_nz hregsAc
      (fun rb' hsp' h19' h23' h24' h25' h26' h29' hsimd' =>
        Reaches.mono_pre (by sep_perm) (hk rb' hsp' h19' h23' h24' h25' h26' h29' hsimd'))

/-! ## 3. Empty-Prefix (`dirBytes = []`) Entry Commit Loop on `DeserHeap0` (`+0x9ec .. +0xa70`) -/

private def EmptyLoopRegs (rb0 : MachineRegs) (spF cstrBufPtr : BitVec 64)
    (totalLen pairsLen : Nat) (r : MachineRegs) : Prop :=
  r.sp = spF ∧ r.x19 = cstrBufPtr ∧ r.x20 = BitVec.ofNat 64 totalLen ∧
  r.x24 = BitVec.ofNat 64 pairsLen ∧ r.x29 = rb0.sp - 96#64 ∧ MainSimdPreserved rb0 r

set_option maxHeartbeats 400000 in
private theorem commit_empty_one_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    {rb0 rb : MachineRegs} {cstrBufPtr elemPtr x26v : BitVec 64}
    {totalLen pairsLen gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap : Nat}
    {entries : FsPath → Option FsEntry} {k v : List (BitVec 8)}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 65536 ≤ rb0.sp.toNat) (hstack : 32768 ≤ remCap)
    (hval : CommitEntryValid entries [] k v) (hk_short : k.length ≤ 62)
    (hphys : COMMIT_POOL_ENTRY_PHYS ≤ remPhys) (hslots : COMMIT_POOL_ENTRY_SLOTS6400 ≤ remSlots6400)
    (hregs : EmptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen rb)
    (hx25 : rb.x25 = elemPtr + 40#64) (hx26 : rb.x26 = x26v) :
    ReachesAt onExit (pl.atomAddr mainAtom.id + 0x9ec#64) (pl.atomAddr mainAtom.id + 0xa64#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) remCap ∗ fdCredit 1 ∗
        fsEntries .full entries ∗
        (RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗
          RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full v) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (∃ₛ rb' : MachineRegs,
        ⌜EmptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen rb' ∧
          rb'.x25 = elemPtr + 40#64 ∧ rb'.x26 = x26v⌝ ∗
        regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) remCap ∗ fdCredit 1 ∗
        fsEntries .full (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath [] k))) (some (.file v))) ∗
        (RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗
          RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full v) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - COMMIT_POOL_ENTRY_PHYS) (remSlots6400 - COMMIT_POOL_ENTRY_SLOTS6400)) := by
  unfold ReachesAt
  have hrm_ctx := cliAllLoadedCtx_to_hrm hctx
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := Entails.trans hrm_ctx (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans hrm_ctx (by unfold CliHrmLoadedCtx; sep_cancel)
  have hven_9fc := hpl.hrm.no_veneers mainAtom.id 0x9fc
  have hven_a08 := hpl.hrm.no_veneers mainAtom.id 0xa08
  have hven_a24 := hpl.hrm.no_veneers mainAtom.id 0xa24
  have hven_a34 := hpl.hrm.no_veneers mainAtom.id 0xa34
  have hven_a48 := hpl.hrm.no_veneers mainAtom.id 0xa48
  have hspF_al := spF_aligned hsp0_al hsp0_bnd
  rcases hval with ⟨hk_pos, hk_le4096, _, hk_lt4096, hk_nnul, hv_max, hk_rel, hk_ndir, hk_anc⟩
  simp only [dirEffectivePath, List.isEmpty_nil, ↓reduceIte] at hk_lt4096 hk_nnul hk_rel hk_ndir hk_anc ⊢
  refine Reaches.mono_pre
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono_left _ (dirEntry_borrow (MallocngBlock γ) elemPtr k v))))))) ?_
  sym_open_inv as ⟨kPtr, vPtr, hk_bnd, hv_bnd⟩
  rcases hregs with ⟨hsp_cur, h19, h20, h24, h29, hsimd0⟩
  let rb_in : MachineRegs :=
    { rb with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x20 := BitVec.ofNat 64 totalLen,
              x24 := BitVec.ofNat 64 pairsLen, x25 := elemPtr + 40#64, x26 := x26v, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by
    cases rb; dsimp only [rb_in] at hsp_cur h19 h20 h24 hx25 hx26 h29 ⊢
    subst hsp_cur h19 h20 h24 hx25 hx26 h29; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_steps 1; sym_branch hbr_tbnz
  · exfalso; rw [getLsbD_63_false_of_lt (by omega)] at hbr_tbnz; simp at hbr_tbnz
  · sym_branch hbr_cbz
    · exfalso
      have hb := beq_iff_eq.mp hbr_cbz
      have htn : (BitVec.ofNat 64 k.length).toNat = 0 := by rw [hb]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; omega
    · sym_steps 1; sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)
      have hsimd_sh := mainSimdPreserved_step hsimd0 hcs
      sym_steps 2
      have halloc_stk : 4880 ≤ remCap := by omega
      have hk_tn : (BitVec.ofNat 64 k.length).toNat = k.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hal_p : poolAllocPhys k.length ≤ remPhys := by
        have := poolAllocPhys_le_384 (r := k.length) (by omega)
        dsimp [COMMIT_POOL_ENTRY_PHYS] at hphys; omega
      have hal_s : poolAllocSlots6400 k.length ≤ remSlots6400 := by
        have := poolAllocSlots6400_le_625 (r := k.length) (by omega)
        dsimp [COMMIT_POOL_ENTRY_SLOTS6400] at hslots; omega
      sym_call (pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor k.length remPhys remSlots6400)
      have hsimd_al := mainSimdPreserved_step hsimd_sh hcs
      obtain ⟨tmpPtr, htmp_eq⟩ : ∃ p, rb_ret.x0 = p := ⟨rb_ret.x0, rfl⟩
      sym_open_inv as ⟨htmp_nz, _, _, htmp_bnd⟩
      rw [htmp_eq] at htmp_nz htmp_bnd ⊢
      let rp1 := remPhys - poolAllocPhys k.length
      let rs1 := remSlots6400 - poolAllocSlots6400 k.length
      sym_steps 2; sym_branch hbr_oom
      · exact absurd (beq_iff_eq.mp hbr_oom) htmp_nz
      · sym_steps 3
        have hmc_dst : tmpPtr.toNat + (BitVec.ofNat 64 k.length).toNat ≤ 2 ^ 64 := by rw [hk_tn]; exact htmp_bnd
        have hmc_src : kPtr.toNat + (BitVec.ofNat 64 k.length).toNat ≤ 2 ^ 64 := by rw [hk_tn]; exact hk_bnd
        rw [show ptsToUninit tmpPtr k.length = ptsToUninit tmpPtr (BitVec.ofNat 64 k.length).toNat by rw [hk_tn]]
        sym_call (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok .full k hpl.hrm.sym_memcpy))
        have hsimd_mc := mainSimdPreserved_step hsimd_al hcs
        sym_open_inv as ⟨_⟩; sym_steps 3
        have hwf_stk : 4304 ≤ remCap := by omega
        sym_call (pool.write_file_ok tmpPtr vPtr .full .full entries k v)
        have hsimd_wf := mainSimdPreserved_step hsimd_mc hcs
        sym_open_inv as ⟨hx0_wf⟩; rw [hx0_wf]; sym_branch hbr_err
        refine reaches_forget_ptsTo tmpPtr k.length (by sep_frame; exact Entails.rfl) rfl ?_
        sym_steps 3
        have hfree_stk : 1680 ≤ remCap := by omega
        sym_call (pool.rust_dealloc_ok tmpPtr k.length gid0 ma0 m0 paFloor saFloor rp1 rs1)
        have hsimd_fr := mainSimdPreserved_step hsimd_wf hcs
        sym_steps 1
        refine reaches_inspect_regs fun rbE hrbE => ?_
        have hrp_le : remPhys - COMMIT_POOL_ENTRY_PHYS ≤ rp1 := by
          have := poolAllocPhys_le_384 (r := k.length) (by omega)
          dsimp [rp1, COMMIT_POOL_ENTRY_PHYS]; omega
        have hrs_le : remSlots6400 - COMMIT_POOL_ENTRY_SLOTS6400 ≤ rs1 := by
          have := poolAllocSlots6400_le_625 (r := k.length) (by omega)
          dsimp [rs1, COMMIT_POOL_ENTRY_SLOTS6400]; omega
        refine reaches_here (Entails.trans ?_ (sepExists_intro _ rbE))
        refine pure_sepConj_intro_left
          ⟨⟨by rw [hrbE], by rw [hrbE], by rw [hrbE], by rw [hrbE], by rw [hrbE],
            by rw [hrbE]; exact hsimd_fr⟩, by rw [hrbE], by rw [hrbE]⟩ ?_
        refine Entails.trans (by dsimp only [rp1, rs1]; sep_perm : _ ⊢
          ctx ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
          fdCredit 1 ∗ fsEntries .full (updateFsEntries entries (normalizePath (cStringOfBytes k)) (some (.file v))) ∗
          (ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗ ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
            ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) ∗
            ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗ DirEntryRest (MallocngBlock γ) elemPtr kPtr vPtr k v) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys k.length) (remSlots6400 - poolAllocSlots6400 k.length)) ?_
        refine Entails.trans (sepConj_elim_right ctx _) ?_
        exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono (dirEntry_restore (MallocngBlock γ) elemPtr kPtr vPtr k v)
            (deserHeap0_mono γ pl hrp_le hrs_le)))))

private theorem commit_dir_empty_loop_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    {rb0 : MachineRegs} {cstrBufPtr : BitVec 64}
    {totalLen pairsLen gid0 ma0 m0 paFloor saFloor remCap : Nat}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 65536 ≤ rb0.sp.toNat) (hstack : 32768 ≤ remCap) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : DirChanges)
      (elemPtr : BitVec 64) (entries : FsPath → Option FsEntry) (remPhys remSlots6400 : Nat) (rb : MachineRegs),
      (kv :: rest).length ≤ 256 → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 →
      CommitDirValid [] entries (kv :: rest) → DirShortKeys 0 (kv :: rest) →
      (kv :: rest).length * COMMIT_POOL_ENTRY_PHYS ≤ remPhys →
      (kv :: rest).length * COMMIT_POOL_ENTRY_SLOTS6400 ≤ remSlots6400 →
      rb.sp = rb0.sp - 1248#64 → rb.x19 = cstrBufPtr → rb.x20 = BitVec.ofNat 64 totalLen →
      rb.x24 = BitVec.ofNat 64 pairsLen → rb.x25 = elemPtr + 40#64 →
      rb.x26 = BitVec.ofNat 64 (48 * (kv :: rest).length) →
      rb.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb →
      ReachesAt onExit (pl.atomAddr mainAtom.id + 0x9ec#64) (pl.atomAddr mainAtom.id + 0xa70#64)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
          fdCredit 1 ∗ fsEntries .full entries ∗
          DirEntrySliceOwn (MallocngBlock γ) elemPtr .full (kv :: rest) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = rb0.sp - 1248#64 ∧ rb'.x19 = cstrBufPtr ∧ rb'.x20 = BitVec.ofNat 64 totalLen ∧
            rb'.x24 = BitVec.ofNat 64 pairsLen ∧ rb'.x29 = rb0.sp - 96#64 ∧ MainSimdPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
          fdCredit 1 ∗ fsEntries .full (commitDirChanges [] entries (kv :: rest)) ∗
          DirEntrySliceOwn (MallocngBlock γ) elemPtr .full (kv :: rest) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - (kv :: rest).length * COMMIT_POOL_ENTRY_PHYS)
            (remSlots6400 - (kv :: rest).length * COMMIT_POOL_ENTRY_SLOTS6400)) := by
  intro kv rest
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm hctx) (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  induction rest generalizing kv with
  | nil =>
    rcases kv with ⟨k, v⟩; intro elemPtr entries rp rs rb hlen hbnd hval hshort hphys hslots hsp h19 h20 h24 h25 h26 h29 hsimd
    unfold ReachesAt; dsimp only [DirEntrySliceOwn, CommitDirValid, commitDirChanges] at hval ⊢
    rcases hval with ⟨hval1, _⟩
    have hk_short : k.length ≤ 62 := by have h := hshort.2 (k, v) (List.mem_cons_self ..); dsimp only at h; omega
    refine reaches_bind_ctx
      (commit_empty_one_deser (gid0 := gid0) (ma0 := ma0) (m0 := m0)
        (paFloor := paFloor) (saFloor := saFloor) (remPhys := rp) (remSlots6400 := rs)
        pool hpl hctx hrt hsp0_al hsp0_bnd hstack hval1 hk_short
        (by simp at hphys; omega) (by simp at hslots; omega) ⟨hsp, h19, h20, h24, h29, hsimd⟩ h25 h26)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb1, hregs1, hx25_1, hx26_1⟩
    have hsp1 := hregs1.1
    have hrb1_eq : rb1 = { rb1 with sp := rb0.sp - 1248#64, x25 := elemPtr + 40#64, x26 := 48#64 } := by
      cases rb1; dsimp only [List.length_singleton, Nat.mul_one] at hsp1 hx25_1 hx26_1 ⊢
      subst hsp1 hx25_1 hx26_1; rfl
    rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hrb1_eq]; clear hrb1_eq
    simp only [List.length_singleton, Nat.one_mul]; sym_steps 2; sym_branch hbr_ne
    refine reaches_inspect_regs fun rbE hrbE => reaches_here (Entails.trans ?_ (sepExists_intro _ rbE))
    refine pure_sepConj_intro_left ⟨by rw [hrbE], by rw [hrbE]; exact hregs1.2.1, by rw [hrbE]; exact hregs1.2.2.1,
      by rw [hrbE]; exact hregs1.2.2.2.1, by rw [hrbE]; exact hregs1.2.2.2.2.1, by rw [hrbE]; exact hregs1.2.2.2.2.2⟩ ?_
    exact Entails.trans (by sep_perm) (sepConj_elim_right ctx _)
  | cons kv2 rest2 ih =>
    rcases kv with ⟨k, v⟩; intro elemPtr entries rp rs rb hlen hbnd hval hshort hphys hslots hsp h19 h20 h24 h25 h26 h29 hsimd
    unfold ReachesAt
    rw [show DirEntrySliceOwn (MallocngBlock γ) elemPtr .full ((k, v) :: kv2 :: rest2) =
      (RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗
        RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full v ∗
        DirEntrySliceOwn (MallocngBlock γ) (elemPtr + 48#64) .full (kv2 :: rest2)) from rfl]
    rcases hval with ⟨hval1, hval_rest⟩
    have hk_short : k.length ≤ 62 := by have h := hshort.2 (k, v) (List.mem_cons_self ..); dsimp only at h; omega
    have hshort_rest : DirShortKeys 0 (kv2 :: rest2) :=
      ⟨hshort.1, fun x hx => hshort.2 x (List.mem_cons_of_mem _ hx)⟩
    refine reaches_bind_ctx
      (commit_empty_one_deser (gid0 := gid0) (ma0 := ma0) (m0 := m0)
        (paFloor := paFloor) (saFloor := saFloor) (remPhys := rp) (remSlots6400 := rs)
        pool hpl hctx hrt hsp0_al hsp0_bnd hstack hval1 hk_short
        (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hphys; omega)
        (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hslots; omega)
        ⟨hsp, h19, h20, h24, h29, hsimd⟩ h25 h26)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb1, hregs1, hx25_1, hx26_1⟩
    have hsp1 := hregs1.1
    have hrb1_eq : rb1 =
        { rb1 with sp := rb0.sp - 1248#64, x25 := elemPtr + 40#64,
                   x26 := BitVec.ofNat 64 (48 * (((k, v) :: kv2 :: rest2).length)) } := by
      cases rb1; dsimp only at hsp1 hx25_1 hx26_1 ⊢; subst hsp1 hx25_1 hx26_1; rfl
    rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hrb1_eq]; clear hrb1_eq
    sym_steps 2; sym_branch hbr_ne
    · refine reaches_inspect_regs fun rbNext hrbNext => ?_
      obtain ⟨entries1, hent1⟩ :
          ∃ e, e = updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath [] k))) (some (.file v)) :=
        ⟨_, rfl⟩
      rw [show commitDirChanges [] entries ((k, v) :: kv2 :: rest2) =
        commitDirChanges [] (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath [] k))) (some (.file v)))
          (kv2 :: rest2) from rfl]
      rw [← hent1] at hval_rest ⊢
      have hx25N : rbNext.x25 = (elemPtr + 48#64) + 40#64 := by
        rw [hrbNext]; dsimp only; rw [BitVec.add_assoc]; rfl
      have hx26N : rbNext.x26 = BitVec.ofNat 64 (48 * ((kv2 :: rest2).length)) := by
        rw [hrbNext]; dsimp only [List.length_cons]
        rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
            bv_sub_of_le64 (by simp only [List.length_cons] at hlen; omega) (by omega)]; congr 1
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (ih kv2 (elemPtr + 48#64) entries1 (rp - COMMIT_POOL_ENTRY_PHYS) (rs - COMMIT_POOL_ENTRY_SLOTS6400) rbNext
          (by simp only [List.length_cons] at hlen ⊢; omega)
          (by rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
                Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbnd; omega)]
              simp only [List.length_cons] at hbnd ⊢; omega)
          hval_rest hshort_rest
          (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hphys ⊢; omega)
          (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hslots ⊢; omega)
          (by rw [hrbNext]) (by rw [hrbNext]; exact hregs1.2.1) (by rw [hrbNext]; exact hregs1.2.2.1)
          (by rw [hrbNext]; exact hregs1.2.2.2.1) hx25N hx26N
          (by rw [hrbNext]; exact hregs1.2.2.2.2.1) (by rw [hrbNext]; exact hregs1.2.2.2.2.2)) ?_
      sym_open_inv as ⟨rbE, hspE, h19E, h20E, h24E, h29E, hsimdE⟩
      rw [show (rp - COMMIT_POOL_ENTRY_PHYS) - (kv2 :: rest2).length * COMMIT_POOL_ENTRY_PHYS =
            rp - ((k, v) :: kv2 :: rest2).length * COMMIT_POOL_ENTRY_PHYS by
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega,
          show (rs - COMMIT_POOL_ENTRY_SLOTS6400) - (kv2 :: rest2).length * COMMIT_POOL_ENTRY_SLOTS6400 =
            rs - ((k, v) :: kv2 :: rest2).length * COMMIT_POOL_ENTRY_SLOTS6400 by
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega]
      refine reaches_here (Entails.trans ?_ (sepExists_intro _ rbE))
      exact pure_sepConj_intro_left ⟨hspE, h19E, h20E, h24E, h29E, hsimdE⟩ (by sep_perm)
    · exact absurd (by simpa [Bool.not_eq_true, bne_eq_false_iff_eq] using hbr_ne) (mul48_cons2_ne_256 hlen)

/-! ## 4. Non-Empty Prefix (`1 ≤ dirBytes.length ≤ 26`) Entry Commit Loop on `DeserHeap0` (`+0x900 .. +0xa70`) -/

set_option maxHeartbeats 400000 in
private theorem commit_nonempty_tail_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    {rb0 rb : MachineRegs} {cstrBufPtr elemPtr kPtr vPtr buf2 x26v : BitVec 64}
    {totalLen pairsLen cap2 gid0 ma0 m0 paFloor saFloor rpFin rsFin remCap : Nat}
    {entries : FsPath → Option FsEntry} {dirBytes k v : List (BitVec 8)}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 65536 ≤ rb0.sp.toNat) (hstack : 32768 ≤ remCap)
    (hdir_pos : 1 ≤ dirBytes.length) (hval : CommitEntryValid entries dirBytes k v)
    (hcap_fit : dirBytes.length + 1 + k.length ≤ cap2) (hcap_le : cap2 ≤ 126)
    (hbuf2_nz : buf2 ≠ 0#64) (hbuf2_bnd : buf2.toNat + cap2 ≤ 2 ^ 64)
    (hk_bnd : kPtr.toNat + k.length ≤ 2 ^ 64) (hv_bnd : vPtr.toNat + v.length ≤ 2 ^ 64)
    (hregs : NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rb)
    (hx21 : rb.x21 = BitVec.ofNat 64 k.length) (hx22 : rb.x22 = buf2)
    (hx23 : rb.x23 = BitVec.ofNat 64 cap2) (hx25 : rb.x25 = BitVec.ofNat 64 (dirBytes.length + 1))
    (hx26 : rb.x26 = x26v) (hx27 : rb.x27 = elemPtr + 40#64) :
    ReachesAt onExit (pl.atomAddr mainAtom.id + 0x974#64) (pl.atomAddr mainAtom.id + 0x9ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) remCap ∗ fdCredit 1 ∗
        fsEntries .full entries ∗ ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 kPtr) ∗
        ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr ++ leBytes64 (BitVec.ofNat 64 k.length)) ∗
        ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) ∗
        ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗ DirEntryRest (MallocngBlock γ) elemPtr kPtr vPtr k v ∗
        ptsTo buf2 .full (dirBytes ++ [0x2f#8]) ∗
        ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) (cap2 - (dirBytes.length + 1)) ∗
        MallocngBlock γ buf2 cap2 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rpFin rsFin)
      (∃ₛ rb' : MachineRegs,
        ⌜NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rb' ∧
          rb'.x26 = x26v ∧ rb'.x27 = elemPtr + 40#64⌝ ∗
        regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) remCap ∗ fdCredit 1 ∗
        fsEntries .full (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗
        (RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗
          RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full v) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rpFin rsFin) := by
  unfold ReachesAt
  have hrm_ctx := cliAllLoadedCtx_to_hrm hctx
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := Entails.trans hrm_ctx (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans hrm_ctx (by unfold CliHrmLoadedCtx; sep_cancel)
  have hven_980 := hpl.hrm.no_veneers mainAtom.id 0x980
  have hven_990 := hpl.hrm.no_veneers mainAtom.id 0x990
  have hven_9a8 := hpl.hrm.no_veneers mainAtom.id 0x9a8
  have hspF_al := spF_aligned hsp0_al hsp0_bnd
  rcases hval with ⟨hk_pos, hk_le4096, _, heff_lt, heff_nnul, hv_max, heff_rel, heff_ndir, heff_anc⟩
  have hdir_ne : dirBytes.isEmpty = false := by cases dirBytes with | nil => simp at hdir_pos | cons _ _ => rfl
  have heff_eq : dirEffectivePath dirBytes k = dirBytes ++ [0x2f#8] ++ k := by simp [dirEffectivePath, hdir_ne, pathBytes]
  have heff_len : (dirEffectivePath dirBytes k).length = dirBytes.length + 1 + k.length := by
    rw [heff_eq]; simp [List.length_append]; omega
  rcases hregs with ⟨hsp, h19, h20, h24, h28, h29, hsimd0⟩
  let rb_in : MachineRegs :=
    { rb with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x20 := BitVec.ofNat 64 totalLen,
              x21 := BitVec.ofNat 64 k.length, x22 := buf2, x23 := BitVec.ofNat 64 cap2,
              x24 := BitVec.ofNat 64 pairsLen, x25 := BitVec.ofNat 64 (dirBytes.length + 1),
              x26 := x26v, x27 := elemPtr + 40#64, x28 := BitVec.ofNat 64 dirBytes.length, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by
    cases rb; dsimp only [rb_in] at hsp h19 h20 hx21 hx22 hx23 h24 hx25 hx26 hx27 h28 h29 ⊢
    subst hsp h19 h20 hx21 hx22 hx23 h24 hx25 hx26 hx27 h28 h29; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  have hk_tn : (BitVec.ofNat 64 k.length).toNat = k.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hd1_bnd : (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)).toNat = buf2.toNat + (dirBytes.length + 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hu_split : ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) (cap2 - (dirBytes.length + 1)) =
      (ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) k.length ∗
        ptsToUninit ((buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) + BitVec.ofNat 64 k.length)
          (cap2 - (dirBytes.length + 1 + k.length))) := by
    conv => lhs; rw [show cap2 - (dirBytes.length + 1) = k.length + (cap2 - (dirBytes.length + 1 + k.length)) by omega]
    exact Carbon.ptsToUninit_add (by omega)
  rw [hu_split]; sym_steps 3
  have hmc_dst : (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 k.length).toNat ≤ 2 ^ 64 := by
    rw [hd1_bnd, hk_tn]; omega
  have hmc_src : kPtr.toNat + (BitVec.ofNat 64 k.length).toNat ≤ 2 ^ 64 := by rw [hk_tn]; exact hk_bnd
  rw [show ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) k.length =
    ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) (BitVec.ofNat 64 k.length).toNat by rw [hk_tn]]
  sym_call (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok .full k hpl.hrm.sym_memcpy))
  have hsimd_mc := mainSimdPreserved_step hsimd0 hcs
  sym_open_inv as ⟨_⟩; sym_steps 3
  have hp_eff : (ptsTo buf2 .full (dirBytes ++ [0x2f#8]) ∗
      ptsTo (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) .full k) = ptsTo buf2 .full (dirEffectivePath dirBytes k) := by
    rw [heff_eq]; have h := Carbon.ptsTo_append (addr := buf2) (dq := .full) (bs1 := dirBytes ++ [0x2f#8]) (bs2 := k)
      (by simp [List.length_append]; omega)
    simp only [List.length_append, List.length_singleton] at h; exact h.symm
  have hadd_len : BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 k.length =
      BitVec.ofNat 64 (dirEffectivePath dirBytes k).length := by rw [heff_len, bv_add_nat64 (by omega)]
  have hwf_stk : 4304 ≤ remCap := by omega
  have hbuf2_eff : buf2.toNat + (dirEffectivePath dirBytes k).length ≤ 2 ^ 64 := by rw [heff_len]; omega
  refine reaches_rw2 hp_eff (by sep_frame; exact Entails.rfl) ?_; rw [hadd_len]
  sym_call (pool.write_file_ok buf2 vPtr .full .full entries (dirEffectivePath dirBytes k) v)
  have hsimd_wf := mainSimdPreserved_step hsimd_mc hcs; sym_open_inv as ⟨hx0_wf⟩; rw [hx0_wf]; sym_branch hbr_err
  refine reaches_forget_ptsTo buf2 (dirBytes.length + 1 + k.length) (by sep_frame; exact Entails.rfl) heff_len ?_
  rw [show (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) + BitVec.ofNat 64 k.length =
      buf2 + BitVec.ofNat 64 (dirBytes.length + 1 + k.length) by rw [BitVec.add_assoc, bv_add_nat64 (by omega)]]
  refine reaches_merge_uninit buf2 (dirBytes.length + 1 + k.length)
    (cap2 - (dirBytes.length + 1 + k.length)) (by omega) (by sep_frame; exact Entails.rfl) ?_
  rw [show (dirBytes.length + 1 + k.length) + (cap2 - (dirBytes.length + 1 + k.length)) = cap2 by omega]
  sym_branch hbr_cbz
  · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_cbz) (by omega)
  · sym_steps 3; have hfree_stk : 1680 ≤ remCap := by omega
    sym_call (pool.rust_dealloc_ok buf2 cap2 gid0 ma0 m0 paFloor saFloor rpFin rsFin)
    have hsimd_fr := mainSimdPreserved_step hsimd_wf hcs
    refine reaches_forget_ptsTo ((rb0.sp - 1248#64) + 0x48#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
    rw [← ptsToU64_pair_eq (elemPtr + 8#64), show (elemPtr + 8#64) + 8#64 = elemPtr + 16#64 by rw [BitVec.add_assoc]; rfl]
    unfold ptsToU64; refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbE hrbE =>
      reaches_here (Entails.trans ?_ (sepExists_intro _ rbE))
    refine pure_sepConj_intro_left
      ⟨⟨by rw [hrbE], by rw [hrbE], by rw [hrbE], by rw [hrbE], by rw [hrbE], by rw [hrbE],
        by rw [hrbE]; exact hsimd_fr⟩, by rw [hrbE], by rw [hrbE]⟩ ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ctx ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 1248#64) remCap ∗ fdCredit 1 ∗
      fsEntries .full (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
      ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗
      (ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗
        ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
        ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) ∗
        ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗ DirEntryRest (MallocngBlock γ) elemPtr kPtr vPtr k v) ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rpFin rsFin) ?_
    refine Entails.trans (sepConj_elim_right ctx _) ?_
    exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono_left _ (dirEntry_restore (MallocngBlock γ) elemPtr kPtr vPtr k v))))))

set_option maxHeartbeats 400000 in
private theorem commit_nonempty_one_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    {rb0 rb : MachineRegs} {cstrBufPtr pathPtr elemPtr x26v : BitVec 64}
    {totalLen pairsLen gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap : Nat}
    {entries : FsPath → Option FsEntry} {dirBytes k v : List (BitVec 8)}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 65536 ≤ rb0.sp.toNat) (hstack : 32768 ≤ remCap)
    (hdir_pos : 1 ≤ dirBytes.length) (hdir_le : dirBytes.length ≤ 26)
    (hpath_bnd : pathPtr.toNat + dirBytes.length ≤ 2 ^ 64)
    (hctx_dir : ctx ⊢ ptsTo pathPtr .discarded dirBytes) (hval : CommitEntryValid entries dirBytes k v)
    (hk_short : dirBytes.length + 1 + k.length ≤ 63)
    (hphys : COMMIT_POOL_ENTRY_PHYS ≤ remPhys) (hslots : COMMIT_POOL_ENTRY_SLOTS6400 ≤ remSlots6400)
    (hregs : NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rb)
    (hx26 : rb.x26 = x26v) (hx27 : rb.x27 = elemPtr + 40#64) :
    ReachesAt onExit (pl.atomAddr mainAtom.id + 0x900#64) (pl.atomAddr mainAtom.id + 0x9ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) remCap ∗ fdCredit 1 ∗
        fsEntries .full entries ∗ ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 pathPtr) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
        (RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗
          RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full v) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (∃ₛ rb' : MachineRegs,
        ⌜NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rb' ∧
          rb'.x26 = x26v ∧ rb'.x27 = elemPtr + 40#64⌝ ∗
        regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) remCap ∗ fdCredit 1 ∗
        fsEntries .full (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 pathPtr) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
        (RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗
          RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full v) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - COMMIT_POOL_ENTRY_PHYS) (remSlots6400 - COMMIT_POOL_ENTRY_SLOTS6400)) := by
  unfold ReachesAt
  have hrm_ctx := cliAllLoadedCtx_to_hrm hctx
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := Entails.trans hrm_ctx (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans hrm_ctx (by unfold CliHrmLoadedCtx; sep_cancel)
  have hven_908 := hpl.hrm.no_veneers mainAtom.id 0x908
  have hven_914 := hpl.hrm.no_veneers mainAtom.id 0x914
  have hven_928 := hpl.hrm.no_veneers mainAtom.id 0x928
  have hven_948 := hpl.hrm.no_veneers mainAtom.id 0x948
  have hven_9d0 := hpl.hrm.no_veneers mainAtom.id 0x9d0
  have hspF_al := spF_aligned hsp0_al hsp0_bnd
  have hk_pos := hval.1
  have hk_tn : (BitVec.ofNat 64 k.length).toNat = k.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hd_tn : (BitVec.ofNat 64 dirBytes.length).toNat = dirBytes.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine Reaches.mono_pre
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono_left _ (dirEntry_borrow (MallocngBlock γ) elemPtr k v)))))))))) ?_
  sym_open_inv as ⟨kPtr, vPtr, hk_bnd, hv_bnd⟩
  have hkpair : (ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗
      ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length))) =
      ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr ++ leBytes64 (BitVec.ofNat 64 k.length)) := by
    rw [show elemPtr + 16#64 = (elemPtr + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
    exact ptsToU64_pair_eq (elemPtr + 8#64) _ _
  refine reaches_rw2 hkpair (by sep_frame; exact Entails.rfl) ?_
  rcases hregs with ⟨hsp, h19, h20, h24, h28, h29, hsimd0⟩
  let rb_in : MachineRegs :=
    { rb with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x20 := BitVec.ofNat 64 totalLen,
              x24 := BitVec.ofNat 64 pairsLen, x26 := x26v, x27 := elemPtr + 40#64,
              x28 := BitVec.ofNat 64 dirBytes.length, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by
    cases rb; dsimp only [rb_in] at hsp h19 h20 h24 hx26 hx27 h28 h29 ⊢
    subst hsp h19 h20 h24 hx26 hx27 h28 h29; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_steps 2; sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)
  have hsimd_sh := mainSimdPreserved_step hsimd0 hcs
  sym_steps 2
  have halloc_stk : 4880 ≤ remCap := by omega
  have hp0_le : poolAllocPhys dirBytes.length ≤ 384 := poolAllocPhys_le_384 (by omega)
  have hs0_le : poolAllocSlots6400 dirBytes.length ≤ 625 := poolAllocSlots6400_le_625 (by omega)
  have hal_p : poolAllocPhys dirBytes.length ≤ remPhys := by dsimp [COMMIT_POOL_ENTRY_PHYS] at hphys; omega
  have hal_s : poolAllocSlots6400 dirBytes.length ≤ remSlots6400 := by dsimp [COMMIT_POOL_ENTRY_SLOTS6400] at hslots; omega
  sym_call (pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor dirBytes.length remPhys remSlots6400)
  have hsimd_al := mainSimdPreserved_step hsimd_sh hcs
  obtain ⟨buf0, hbuf0_eq⟩ : ∃ p, rb_ret.x0 = p := ⟨rb_ret.x0, rfl⟩
  sym_open_inv as ⟨hbuf0_nz, _, _, hbuf0_bnd⟩
  rw [hbuf0_eq] at hbuf0_nz hbuf0_bnd ⊢
  let rp1 := remPhys - poolAllocPhys dirBytes.length
  let rs1 := remSlots6400 - poolAllocSlots6400 dirBytes.length
  sym_branch hbr_oom
  · exact absurd (beq_iff_eq.mp hbr_oom) hbuf0_nz
  · sym_steps 3
    refine Reaches.mono_pre (sepConj_mono_left _ (by
      conv => lhs; rw [pers_dup (P := ctx)]
      exact sepConj_mono Entails.rfl hctx_dir)) ?_
    rw [Carbon.sepConj_assoc]
    have hcode_p : (ctx ∗ ptsTo pathPtr .discarded dirBytes) ⊢ CodeAtomLoaded mainAtom pl :=
      Entails.trans (sepConj_elim_left _ _) hcode
    have hmc_p : (ctx ∗ ptsTo pathPtr .discarded dirBytes) ⊢ CodeAtomLoaded memcpyAtom pl :=
      Entails.trans (sepConj_elim_left _ _) hmc_ctx
    have hmc_dst : buf0.toNat + (BitVec.ofNat 64 dirBytes.length).toNat ≤ 2 ^ 64 := by rw [hd_tn]; exact hbuf0_bnd
    have hmc_src : pathPtr.toNat + (BitVec.ofNat 64 dirBytes.length).toNat ≤ 2 ^ 64 := by rw [hd_tn]; exact hpath_bnd
    rw [show ptsToUninit buf0 dirBytes.length =
      ptsToUninit buf0 (BitVec.ofNat 64 dirBytes.length).toNat by rw [hd_tn]]
    sym_call (AbiCallOk.mono_ctx hmc_p (memcpy_uninit_sym_ok .discarded dirBytes hpl.hrm.sym_memcpy))
    have hsimd_mc := mainSimdPreserved_step hsimd_al hcs
    sym_open_inv as ⟨_⟩
    refine Reaches.mono_pre
      (by rw [← Carbon.sepConj_assoc]; exact sepConj_mono_left _ (sepConj_elim_left _ _)) ?_
    have hself_bnd : ((rb0.sp - 96#64) - 0x28#64).toNat + 16 ≤ 2 ^ 64 := selfPtr_bnd hsp0_bnd
    have hself_split : ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ⊢
        ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 16 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x18#64) 8 := by
      rw [Carbon.ptsToUninit_add (addr := (rb0.sp - 96#64) - 0x28#64) (m := 16) (n := 8) (by decide),
          selfPtr_add16 rb0.sp]
      exact Entails.rfl
    refine reaches_ent1 hself_split (by sep_frame; exact Entails.rfl) ?_
    sym_steps 7
    rw [← selfPtr_add16 rb0.sp, show BitVec.ofNat 64 16 = 16#64 from rfl,
        ← ptsToU64_pair_eq ((rb0.sp - 96#64) - 0x28#64)]
    let cap1 := Nat.max 8 (Nat.max (2 * dirBytes.length) (dirBytes.length + 1))
    have hcap1_le52 : cap1 ≤ 52 := Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
    have hcap1_ge : dirBytes.length + 1 ≤ cap1 := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have hp1_le : poolAllocPhys cap1 ≤ 384 := poolAllocPhys_le_384 (by omega)
    have hs1_le : poolAllocSlots6400 cap1 ≤ 625 := poolAllocSlots6400_le_625 (by omega)
    have hdr1_p : poolAllocPhys cap1 ≤ rp1 := by dsimp [rp1, COMMIT_POOL_ENTRY_PHYS] at hphys ⊢; omega
    have hdr1_s : poolAllocSlots6400 cap1 ≤ rs1 := by dsimp [rs1, COMMIT_POOL_ENTRY_SLOTS6400] at hslots ⊢; omega
    have hdr_stk : 128 + 4960 ≤ remCap := by omega
    rw [show MallocngBlock γ buf0 dirBytes.length =
      (ptsToUninit (buf0 + BitVec.ofNat 64 dirBytes.length) (dirBytes.length - dirBytes.length) ∗
        MallocngBlock γ buf0 dirBytes.length) by simp [Carbon.ptsToUninit_zero, Carbon.emp_sepConj]]
    sym_call (pool.do_reserve_grow_u8_ok ((rb0.sp - 96#64) - 0x28#64) buf0 dirBytes.length dirBytes
      gid0 ma0 m0 paFloor saFloor dirBytes.length 1 rp1 rs1)
    have hsimd_dr1 := mainSimdPreserved_step hsimd_mc hcs
    sym_open_inv as ⟨buf1, hbuf1_nz, _, _, hbuf1_bnd⟩
    let rp2 := rp1 - poolAllocPhys cap1
    let rs2 := rs1 - poolAllocSlots6400 cap1
    have hp16_1 : (ptsTo (((rb0.sp - 96#64) - 0x28#64) + 8#64) .full (leBytes64 buf1) ∗
        ptsTo (((rb0.sp - 96#64) - 0x28#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 dirBytes.length))) =
        ptsTo (((rb0.sp - 96#64) - 0x28#64) + 8#64) .full (leBytes64 buf1 ++ leBytes64 (BitVec.ofNat 64 dirBytes.length)) := by
      rw [show ((rb0.sp - 96#64) - 0x28#64) + 16#64 = (((rb0.sp - 96#64) - 0x28#64) + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
      exact ptsToU64_pair_eq (((rb0.sp - 96#64) - 0x28#64) + 8#64) _ _
    have hu1_split : ptsToUninit (buf1 + BitVec.ofNat 64 dirBytes.length) (cap1 - dirBytes.length) =
        (ptsToUninit (buf1 + BitVec.ofNat 64 dirBytes.length) 1 ∗
          ptsToUninit (buf1 + BitVec.ofNat 64 (dirBytes.length + 1)) (cap1 - (dirBytes.length + 1))) := by
      conv => lhs; rw [show cap1 - dirBytes.length = 1 + (cap1 - (dirBytes.length + 1)) by omega]
      rw [Carbon.ptsToUninit_add (by omega), BitVec.add_assoc, bv_add_nat64 (by omega)]
    unfold ptsToU64 at *; rw [hu1_split]
    refine reaches_rw2 hp16_1 (by sep_frame; exact Entails.rfl) ?_
    rw [← selfPtr_add8 rb0.sp]
    sym_steps 5; rw [selfPtr_add8 rb0.sp, ← hp16_1, selfPtr_add16 rb0.sp]; sym_steps 3
    have hslash_join : (ptsTo buf1 .full dirBytes ∗ ptsTo (buf1 + BitVec.ofNat 64 dirBytes.length) .full [0x2f#8]) =
        ptsTo buf1 .full (dirBytes ++ [0x2f#8]) :=
      (Carbon.ptsTo_append (addr := buf1) (dq := .full) (bs1 := dirBytes) (bs2 := [0x2f#8]) (by simp; omega)).symm
    refine reaches_rw2 hslash_join (by sep_frame; exact Entails.rfl) ?_
    have hd1_add : BitVec.ofNat 64 dirBytes.length + 1#64 = BitVec.ofNat 64 (dirBytes.length + 1) := bv_add_nat64 (by omega)
    have hrem_sub : BitVec.ofNat 64 cap1 - (BitVec.ofNat 64 dirBytes.length + 1#64) =
        BitVec.ofNat 64 (cap1 - (dirBytes.length + 1)) := by rw [hd1_add, bv_sub_of_le64 (by omega) hcap1_ge]
    have hfin : ∀ (rbFin : MachineRegs),
        NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rbFin →
        rbFin.x26 = x26v → rbFin.x27 = elemPtr + 40#64 →
        (regsOwn rbFin ∗ StackBelow (rb0.sp - 1248#64) remCap ∗ fdCredit 1 ∗
          fsEntries .full (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗
          (RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗
            RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full v) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - COMMIT_POOL_ENTRY_PHYS) (remSlots6400 - COMMIT_POOL_ENTRY_SLOTS6400) ∗
          (ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗ ctx ∗
            ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 pathPtr))) ⊢
          ∃ₛ rb' : MachineRegs,
            ⌜NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rb' ∧
              rb'.x26 = x26v ∧ rb'.x27 = elemPtr + 40#64⌝ ∗
            regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) remCap ∗ fdCredit 1 ∗
            fsEntries .full (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
            ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 pathPtr) ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
            (RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗
              RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full v) ∗
            DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
              (remPhys - COMMIT_POOL_ENTRY_PHYS) (remSlots6400 - COMMIT_POOL_ENTRY_SLOTS6400) := by
      intro rbFin hregsFin hx26Fin hx27Fin
      refine Entails.trans ?_ (sepExists_intro _ rbFin)
      refine pure_sepConj_intro_left ⟨hregsFin, hx26Fin, hx27Fin⟩ ?_
      exact Entails.trans (by sep_perm : _ ⊢ ctx ∗ (regsOwn rbFin ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
        fdCredit 1 ∗ fsEntries .full (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 pathPtr) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
        (RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗
          RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full v) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - COMMIT_POOL_ENTRY_PHYS) (remSlots6400 - COMMIT_POOL_ENTRY_SLOTS6400))) (sepConj_elim_right ctx _)
    sym_branch hbr_hi
    · have hcap1_lt : cap1 < (dirBytes.length + 1) + k.length := by
        rw [hrem_sub] at hbr_hi; simp only [decide_eq_true_eq] at hbr_hi
        rw [BitVec.lt_def, hk_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hbr_hi; omega
      sym_steps 5
      let cap2 := Nat.max 8 (Nat.max (2 * cap1) ((dirBytes.length + 1) + k.length))
      have hcap2_le126 : cap2 ≤ 126 := Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
      have hcap2_fit : dirBytes.length + 1 + k.length ≤ cap2 :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      have hp2_le : poolAllocPhys cap2 ≤ 384 := poolAllocPhys_le_384 hcap2_le126
      have hs2_le : poolAllocSlots6400 cap2 ≤ 625 := poolAllocSlots6400_le_625 hcap2_le126
      have hdr2_p : poolAllocPhys cap2 ≤ rp2 := by dsimp [rp2, rp1, COMMIT_POOL_ENTRY_PHYS] at hphys ⊢; omega
      have hdr2_s : poolAllocSlots6400 cap2 ≤ rs2 := by dsimp [rs2, rs1, COMMIT_POOL_ENTRY_SLOTS6400] at hslots ⊢; omega
      have hdr2_len : (dirBytes ++ [0x2f#8]).length ≤ cap1 := by simp [List.length_append]; omega
      rw [← selfPtr_add16 rb0.sp, hd1_add]
      sym_call (pool.do_reserve_grow_u8_ok ((rb0.sp - 96#64) - 0x28#64) buf1 cap1 (dirBytes ++ [0x2f#8])
        gid0 ma0 m0 paFloor saFloor (dirBytes.length + 1) k.length rp2 rs2)
      have hsimd_dr2 := mainSimdPreserved_step hsimd_dr1 hcs
      sym_open_inv as ⟨buf2, hbuf2_nz, _, _, hbuf2_bnd⟩
      let rp3 := rp2 - poolAllocPhys cap2
      let rs3 := rs2 - poolAllocSlots6400 cap2
      have hp16_2 : (ptsTo (((rb0.sp - 96#64) - 0x28#64) + 8#64) .full (leBytes64 buf2) ∗
          ptsTo (((rb0.sp - 96#64) - 0x28#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 (dirBytes.length + 1)))) =
          ptsTo (((rb0.sp - 96#64) - 0x28#64) + 8#64) .full (leBytes64 buf2 ++ leBytes64 (BitVec.ofNat 64 (dirBytes.length + 1))) := by
        rw [show ((rb0.sp - 96#64) - 0x28#64) + 16#64 = (((rb0.sp - 96#64) - 0x28#64) + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
        exact ptsToU64_pair_eq (((rb0.sp - 96#64) - 0x28#64) + 8#64) _ _
      unfold ptsToU64 at *; refine reaches_rw2 hp16_2 (by sep_frame; exact Entails.rfl) ?_
      rw [← selfPtr_add8 rb0.sp]; sym_steps 3; rw [selfPtr_add8 rb0.sp]
      refine reaches_forget_rawvec24 ((rb0.sp - 96#64) - 0x28#64) (BitVec.ofNat 64 cap2) buf2
        (BitVec.ofNat 64 (dirBytes.length + 1)) (by sep_frame; exact Entails.rfl)
        (reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbT hrbT => ?_)
      have hrp3_le : remPhys - COMMIT_POOL_ENTRY_PHYS ≤ rp3 := by
        dsimp [rp3, rp2, rp1, COMMIT_POOL_ENTRY_PHYS]; omega
      have hrs3_le : remSlots6400 - COMMIT_POOL_ENTRY_SLOTS6400 ≤ rs3 := by
        dsimp [rs3, rs2, rs1, COMMIT_POOL_ENTRY_SLOTS6400]; omega
      refine reaches_ent1 (deserHeap0_mono γ pl hrp3_le hrs3_le)
        (by dsimp only [rp3, rs3]; sep_frame; exact Entails.rfl) ?_
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (commit_nonempty_tail_deser (gid0 := gid0) (ma0 := ma0) (m0 := m0)
          (paFloor := paFloor) (saFloor := saFloor)
          (rpFin := remPhys - COMMIT_POOL_ENTRY_PHYS) (rsFin := remSlots6400 - COMMIT_POOL_ENTRY_SLOTS6400)
          pool hpl hctx hsp0_al hsp0_bnd hstack hdir_pos hval hcap2_fit hcap2_le126
          hbuf2_nz hbuf2_bnd hk_bnd hv_bnd
          ⟨by rw [hrbT], by rw [hrbT], by rw [hrbT], by rw [hrbT], by rw [hrbT], by rw [hrbT],
           by rw [hrbT]; exact hsimd_dr2⟩
          (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT])) ?_
      sym_open_inv as ⟨rbFin, hregsFin, hx26Fin, hx27Fin⟩
      exact reaches_here (Entails.trans (by sep_perm) (hfin rbFin hregsFin hx26Fin hx27Fin))
    · have hk_fit : dirBytes.length + 1 + k.length ≤ cap1 := by
        rw [hrem_sub] at hbr_hi; simp only [decide_eq_false_iff_not] at hbr_hi
        rw [BitVec.lt_def, hk_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hbr_hi; omega
      sym_branch hbr_cbz
      · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_cbz) (by omega)
      · rw [← selfPtr_add16 rb0.sp]
        refine reaches_forget_vecHdr24 ((rb0.sp - 96#64) - 0x28#64) (BitVec.ofNat 64 cap1) buf1
          (BitVec.ofNat 64 dirBytes.length + 1#64) (by sep_frame; exact Entails.rfl)
          (reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbT hrbT => ?_)
        have hrp2_le : remPhys - COMMIT_POOL_ENTRY_PHYS ≤ rp2 := by
          dsimp [rp2, rp1, COMMIT_POOL_ENTRY_PHYS]; omega
        have hrs2_le : remSlots6400 - COMMIT_POOL_ENTRY_SLOTS6400 ≤ rs2 := by
          dsimp [rs2, rs1, COMMIT_POOL_ENTRY_SLOTS6400]; omega
        refine reaches_ent1 (deserHeap0_mono γ pl hrp2_le hrs2_le)
          (by dsimp only [rp2, rs2]; sep_frame; exact Entails.rfl) ?_
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (commit_nonempty_tail_deser (gid0 := gid0) (ma0 := ma0) (m0 := m0)
            (paFloor := paFloor) (saFloor := saFloor)
            (rpFin := remPhys - COMMIT_POOL_ENTRY_PHYS) (rsFin := remSlots6400 - COMMIT_POOL_ENTRY_SLOTS6400)
            pool hpl hctx hsp0_al hsp0_bnd hstack hdir_pos hval hk_fit (by omega)
            hbuf1_nz hbuf1_bnd hk_bnd hv_bnd
            ⟨by rw [hrbT], by rw [hrbT], by rw [hrbT], by rw [hrbT], by rw [hrbT], by rw [hrbT],
             by rw [hrbT]; exact hsimd_dr1⟩
            (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT]; exact hd1_add) (by rw [hrbT]) (by rw [hrbT])) ?_
        sym_open_inv as ⟨rbFin, hregsFin, hx26Fin, hx27Fin⟩
        exact reaches_here (Entails.trans (by sep_perm) (hfin rbFin hregsFin hx26Fin hx27Fin))

attribute [local irreducible] COMMIT_POOL_ENTRY_PHYS COMMIT_POOL_ENTRY_SLOTS6400

private theorem commit_dir_nonempty_loop_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    {rb0 : MachineRegs} {cstrBufPtr pathPtr : BitVec 64}
    {totalLen pairsLen gid0 ma0 m0 paFloor saFloor remCap : Nat} {dirBytes : List (BitVec 8)}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 65536 ≤ rb0.sp.toNat) (hstack : 32768 ≤ remCap)
    (hdir_pos : 1 ≤ dirBytes.length) (hdir_le : dirBytes.length ≤ 26)
    (hpath_bnd : pathPtr.toNat + dirBytes.length ≤ 2 ^ 64) (hctx_dir : ctx ⊢ ptsTo pathPtr .discarded dirBytes) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : DirChanges)
      (elemPtr : BitVec 64) (entries : FsPath → Option FsEntry) (remPhys remSlots6400 : Nat) (rb : MachineRegs),
      (kv :: rest).length ≤ 256 → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 →
      CommitDirValid dirBytes entries (kv :: rest) → DirShortKeys dirBytes.length (kv :: rest) →
      (kv :: rest).length * COMMIT_POOL_ENTRY_PHYS ≤ remPhys →
      (kv :: rest).length * COMMIT_POOL_ENTRY_SLOTS6400 ≤ remSlots6400 →
      NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rb →
      rb.x26 = BitVec.ofNat 64 (48 * (kv :: rest).length) → rb.x27 = elemPtr + 40#64 →
      ReachesAt onExit (pl.atomAddr mainAtom.id + 0x900#64) (pl.atomAddr mainAtom.id + 0xa70#64)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) remCap ∗ fdCredit 1 ∗
          fsEntries .full entries ∗ ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 pathPtr) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
          DirEntrySliceOwn (MallocngBlock γ) elemPtr .full (kv :: rest) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (∃ₛ rb' : MachineRegs,
          ⌜NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) remCap ∗ fdCredit 1 ∗
          fsEntries .full (commitDirChanges dirBytes entries (kv :: rest)) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 pathPtr) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
          DirEntrySliceOwn (MallocngBlock γ) elemPtr .full (kv :: rest) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - (kv :: rest).length * COMMIT_POOL_ENTRY_PHYS)
            (remSlots6400 - (kv :: rest).length * COMMIT_POOL_ENTRY_SLOTS6400)) := by
  intro kv rest
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm hctx) (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  induction rest generalizing kv with
  | nil =>
    rcases kv with ⟨k, v⟩; intro elemPtr entries rp rs rb hlen hbnd hval hshort hphys hslots hregs h26 h27
    unfold ReachesAt; dsimp only [DirEntrySliceOwn, CommitDirValid, commitDirChanges] at hval ⊢
    rcases hval with ⟨hval1, _⟩
    have hk_short : dirBytes.length + 1 + k.length ≤ 63 := hshort.2 (k, v) (List.mem_cons_self ..)
    refine reaches_bind_ctx
      (commit_nonempty_one_deser (gid0 := gid0) (ma0 := ma0) (m0 := m0)
        (paFloor := paFloor) (saFloor := saFloor) (remPhys := rp) (remSlots6400 := rs)
        pool hpl hctx hrt hsp0_al hsp0_bnd hstack hdir_pos hdir_le
        hpath_bnd hctx_dir hval1 hk_short (by simp at hphys; omega) (by simp at hslots; omega) hregs h26 h27)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb1, hregs1, hx26_1, hx27_1⟩
    have hsp1 := hregs1.1
    have hrb1_eq : rb1 = { rb1 with sp := rb0.sp - 1248#64, x26 := 48#64, x27 := elemPtr + 40#64 } := by
      cases rb1; dsimp only [List.length_singleton, Nat.mul_one] at hsp1 hx26_1 hx27_1 ⊢; subst hsp1 hx26_1 hx27_1; rfl
    rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hrb1_eq]; clear hrb1_eq
    simp only [List.length_singleton, Nat.one_mul]; sym_steps 2; sym_branch hbr_ne; sym_steps 1
    refine reaches_inspect_regs fun rbE hrbE => reaches_here (Entails.trans ?_ (sepExists_intro _ rbE))
    have hpE : NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rbE := by
      rw [hrbE]; exact ⟨rfl, hregs1.2.1, hregs1.2.2.1, hregs1.2.2.2.1, hregs1.2.2.2.2.1,
        hregs1.2.2.2.2.2.1, hregs1.2.2.2.2.2.2⟩
    exact pure_sepConj_intro_left hpE (Entails.trans (by sep_perm) (sepConj_elim_right ctx _))
  | cons kv2 rest2 ih =>
    rcases kv with ⟨k, v⟩; intro elemPtr entries rp rs rb hlen hbnd hval hshort hphys hslots hregs h26 h27
    unfold ReachesAt
    rw [show DirEntrySliceOwn (MallocngBlock γ) elemPtr .full ((k, v) :: kv2 :: rest2) =
      (RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗
        RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full v ∗
        DirEntrySliceOwn (MallocngBlock γ) (elemPtr + 48#64) .full (kv2 :: rest2)) from rfl]
    rcases hval with ⟨hval1, hval_rest⟩
    have hk_short : dirBytes.length + 1 + k.length ≤ 63 := hshort.2 (k, v) (List.mem_cons_self ..)
    have hshort_rest : DirShortKeys dirBytes.length (kv2 :: rest2) :=
      ⟨hshort.1, fun x hx => hshort.2 x (List.mem_cons_of_mem _ hx)⟩
    refine reaches_bind_ctx
      (commit_nonempty_one_deser (gid0 := gid0) (ma0 := ma0) (m0 := m0)
        (paFloor := paFloor) (saFloor := saFloor) (remPhys := rp) (remSlots6400 := rs)
        pool hpl hctx hrt hsp0_al hsp0_bnd hstack hdir_pos hdir_le
        hpath_bnd hctx_dir hval1 hk_short
        (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hphys; omega)
        (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hslots; omega) hregs h26 h27)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb1, hregs1, hx26_1, hx27_1⟩
    have hsp1 := hregs1.1
    have hrb1_eq : rb1 =
        { rb1 with sp := rb0.sp - 1248#64, x26 := BitVec.ofNat 64 (48 * (((k, v) :: kv2 :: rest2).length)),
                   x27 := elemPtr + 40#64 } := by
      cases rb1; dsimp only at hsp1 hx26_1 hx27_1 ⊢; subst hsp1 hx26_1 hx27_1; rfl
    rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hrb1_eq]; clear hrb1_eq
    sym_steps 2; sym_branch hbr_ne
    · refine reaches_inspect_regs fun rbNext hrbNext => ?_
      obtain ⟨entries1, hent1⟩ :
          ∃ e, e = updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v)) :=
        ⟨_, rfl⟩
      rw [show commitDirChanges dirBytes entries ((k, v) :: kv2 :: rest2) =
        commitDirChanges dirBytes (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v)))
          (kv2 :: rest2) from rfl]
      rw [← hent1] at hval_rest ⊢
      have hregsN : NonemptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen dirBytes.length rbNext := by
        rw [hrbNext]; exact ⟨rfl, hregs1.2.1, hregs1.2.2.1, hregs1.2.2.2.1, hregs1.2.2.2.2.1,
          hregs1.2.2.2.2.2.1, hregs1.2.2.2.2.2.2⟩
      have hx26N : rbNext.x26 = BitVec.ofNat 64 (48 * ((kv2 :: rest2).length)) := by
        rw [hrbNext]; dsimp only [List.length_cons]
        rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
            bv_sub_of_le64 (by simp only [List.length_cons] at hlen; omega) (by omega)]; congr 1
      have hx27N : rbNext.x27 = (elemPtr + 48#64) + 40#64 := by rw [hrbNext]; dsimp only; rw [BitVec.add_assoc]; rfl
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (ih kv2 (elemPtr + 48#64) entries1 (rp - COMMIT_POOL_ENTRY_PHYS) (rs - COMMIT_POOL_ENTRY_SLOTS6400) rbNext
          (by simp only [List.length_cons] at hlen ⊢; omega)
          (by rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
                Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbnd; omega)]
              simp only [List.length_cons] at hbnd ⊢; omega)
          hval_rest hshort_rest
          (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hphys ⊢; omega)
          (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hslots ⊢; omega)
          hregsN hx26N hx27N) ?_
      sym_open_inv as ⟨rbE, hregsE⟩
      rw [show (rp - COMMIT_POOL_ENTRY_PHYS) - (kv2 :: rest2).length * COMMIT_POOL_ENTRY_PHYS =
            rp - ((k, v) :: kv2 :: rest2).length * COMMIT_POOL_ENTRY_PHYS by
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega,
          show (rs - COMMIT_POOL_ENTRY_SLOTS6400) - (kv2 :: rest2).length * COMMIT_POOL_ENTRY_SLOTS6400 =
            rs - ((k, v) :: kv2 :: rest2).length * COMMIT_POOL_ENTRY_SLOTS6400 by
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega]
      refine reaches_here (Entails.trans ?_ (sepExists_intro _ rbE))
      exact pure_sepConj_intro_left hregsE (by sep_perm)
    · exact absurd (by simpa [Bool.not_eq_true, bne_eq_false_iff_eq] using hbr_ne) (mul48_cons2_ne_256 hlen)

/-! ## 5. Single-`Dir` Commit (`+0x8bc .. +0xad8`) & Full 8-`Dir` `Stores::commit` (`+0x8ac .. +0xf74`) -/

set_option maxHeartbeats 400000 in
private theorem commit_one_dir_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    {rb0 : MachineRegs} (rb : MachineRegs) {cstrBufPtr storesBase : BitVec 64}
    (dirPtr pathPtr : BitVec 64) (idx : Nat) {pairsLen : Nat}
    (pathLen gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap : Nat)
    {dirBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry} {changed : DirChanges}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 65536 ≤ rb0.sp.toNat) (hstack : 32768 ≤ remCap)
    (hidx : idx < 8) (hdir : storesBase + BitVec.ofNat 64 idx * 40#64 = dirPtr)
    (hlen_le : changed.length ≤ 256)
    (hpath : (pathLen = 0 ∧ dirBytes = []) ∨
      (1 ≤ dirBytes.length ∧ dirBytes.length ≤ 26 ∧ pathLen = dirBytes.length ∧
        (ctx ⊢ ⌜pathPtr.toNat + dirBytes.length ≤ 2 ^ 64⌝) ∧ (ctx ⊢ ptsTo pathPtr .discarded dirBytes)))
    (hval : CommitDirValid dirBytes entries changed) (hshort : DirShortKeys dirBytes.length changed)
    (hphys : changed.length * COMMIT_POOL_ENTRY_PHYS ≤ remPhys)
    (hslots : changed.length * COMMIT_POOL_ENTRY_SLOTS6400 ≤ remSlots6400)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr)
    (h23 : rb.x23 = BitVec.ofNat 64 idx) (h24 : rb.x24 = BitVec.ofNat 64 pairsLen)
    (h25 : rb.x25 = storesBase) (h26 : rb.x26 = 40#64)
    (h29 : rb.x29 = rb0.sp - 96#64) (hsimd : MainSimdPreserved rb0 rb)
    (hk : ∀ rb' : MachineRegs, rb'.sp = rb0.sp - 1248#64 → rb'.x19 = cstrBufPtr →
      rb'.x23 = BitVec.ofNat 64 (idx + 1) → rb'.x24 = BitVec.ofNat 64 pairsLen →
      rb'.x25 = storesBase → rb'.x26 = 40#64 → rb'.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb' →
      Reaches onExit (pl.atomAddr mainAtom.id + 0xad8#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) remCap ∗ fdCredit 1 ∗
          fsEntries .full (commitDirChanges dirBytes entries changed) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗
          ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗ ptsToUninit dirPtr 40 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - changed.length * COMMIT_POOL_ENTRY_PHYS)
            (remSlots6400 - changed.length * COMMIT_POOL_ENTRY_SLOTS6400) ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x8bc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) remCap ∗ fdCredit 1 ∗
        fsEntries .full entries ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
        DirOwn (MallocngBlock γ) dirPtr pathPtr pathLen .full changed ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗ rest) post := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm hctx) (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  have hspF_al := spF_aligned hsp0_al hsp0_bnd
  refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono_left _ (dirOwn_open_hdr4 (MallocngBlock γ) dirPtr pathPtr pathLen changed)))))))))) ?_
  sym_open_inv as ⟨dirCap, bufPtr, hle_cap, hc63, h48, hbuf_nz, hbuf_al, hbuf_bnd⟩
  let rb_in : MachineRegs :=
    { rb with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x23 := BitVec.ofNat 64 idx,
              x24 := BitVec.ofNat 64 pairsLen, x25 := storesBase, x26 := 40#64, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp h19 h23 h24 h25 h26 h29 ⊢; subst hsp h19 h23 h24 h25 h26 h29; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_steps 2
  rw [hdir, bv_add_nat64 (a := idx) (b := 1) (by omega)]
  sym_steps 2; sym_branch hbr_cmn
  · exact absurd (beq_iff_eq.mp hbr_cmn) (cmn1_ne_zero hc63)
  · sym_steps 1; sym_branch hbr_empty
    · have hch_nil : changed = [] :=
        List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp hbr_empty)
      subst hch_nil
      refine reaches_forget_dirHdr40 dirPtr (BitVec.ofNat 64 dirCap)
        bufPtr 0#64 pathPtr (BitVec.ofNat 64 pathLen) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_ent1 (dirHeapOwn_nil (MallocngBlock γ) dirCap bufPtr) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbAc hrbAc => ?_
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn rbAc ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
          (if dirCap = 0 then emp else ptsToUninit bufPtr (48 * dirCap) ∗ MallocngBlock γ bufPtr (48 * dirCap)) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗ (fdCredit 1 ∗ fsEntries .full entries ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗
            ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗ ptsToUninit dirPtr 40 ∗ rest))
        (by sep_perm) ?_
      have hregsAc : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr (idx + 1) pairsLen dirCap storesBase rbAc := by
        rw [hrbAc]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩
      exact commit_free_dir_at_ac0_deser pool hpl hctx hsp0_al hsp0_bnd hstack hc63 hbuf_nz hregsAc
        (fun rb' hsp' h19' h23' h24' h25' h26' h29' hsimd' => by
          have hk' := hk rb' hsp' h19' h23' h24' h25' h26' h29' hsimd'
          rw [List.length_nil, Nat.zero_mul, Nat.zero_mul, Nat.sub_zero, Nat.sub_zero] at hk'
          exact Reaches.mono_pre (by sep_perm) hk')
    · cases hc_eq : changed with
      | nil => exfalso; subst hc_eq; simp at hbr_empty
      | cons kv chRest =>
        subst hc_eq
        have hlen_pos : 1 ≤ (kv :: chRest).length := by simp
        have hcap_ne : dirCap ≠ 0 := by omega
        have hu32 : ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 =
            (ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 16 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x28#64) 16) := by
          rw [Carbon.ptsToUninit_add (m := 16) (n := 16) (by decide), BitVec.add_assoc]; rfl
        sym_steps 3; sym_branch hbr_plen0
        · rcases hpath with ⟨hplen0, hdir_nil⟩ | ⟨hd_pos, _, hplen_eq, _, _⟩
          · subst hplen0 hdir_nil; rw [hu32]; sym_steps 3
            refine reaches_forget_dirHdr40 dirPtr (BitVec.ofNat 64 dirCap)
              bufPtr (BitVec.ofNat 64 (kv :: chRest).length) pathPtr 0#64 (by sep_frame; exact Entails.rfl) ?_
            refine reaches_ent1 (dirHeapOwn_cons_open (MallocngBlock γ) hcap_ne bufPtr kv chRest)
              (by sep_frame; exact Entails.rfl) ?_
            refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbE0 hrbE0 => ?_
            refine reaches_ent1 (A := ctx) Entails.rfl (by sep_frame; exact Entails.rfl) ?_
            refine reaches_bind_ctx
              (commit_dir_empty_loop_deser (gid0 := gid0) (ma0 := ma0) (m0 := m0)
                (paFloor := paFloor) (saFloor := saFloor)
                pool hpl hctx hrt hsp0_al hsp0_bnd hstack kv chRest bufPtr entries remPhys remSlots6400 rbE0
                hlen_le (by omega) hval hshort hphys hslots (by rw [hrbE0]) (by rw [hrbE0]) (by rw [hrbE0])
                (by rw [hrbE0]) (by rw [hrbE0]) (by rw [hrbE0]; exact lsl48_len_256 hlen_le)
                (by rw [hrbE0]) (by rw [hrbE0]; exact hsimd))
              (by sep_frame; exact Entails.rfl) ?_
            sym_open_inv as ⟨rbA7, hsp7, h197, h207, h247, h297, hsimd7⟩
            refine reaches_rw2 (save_slots_repack (rb0.sp - 1248#64) (BitVec.ofNat 64 dirCap)
              bufPtr storesBase (BitVec.ofNat 64 (idx + 1))) (by sep_frame; exact Entails.rfl) ?_
            refine reaches_close_dirHeap (MallocngBlock γ) hcap_ne ⟨hle_cap, hc63, h48, hbuf_nz, hbuf_al, hbuf_bnd⟩
              (by sep_frame; exact Entails.rfl) ?_
            refine Reaches.mono_pre
              (P' := ctx ∗ regsOwn rbA7 ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
                ptsTo ((rb0.sp - 1248#64) + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 dirCap)) ∗
                ptsTo ((rb0.sp - 1248#64) + 0x20#64) .full (leBytes64 bufPtr ++ leBytes64 storesBase) ∗
                ptsTo ((rb0.sp - 1248#64) + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1))) ∗
                DirHeapOwn (MallocngBlock γ) dirCap bufPtr (kv :: chRest) ∗
                DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
                  (remPhys - (kv :: chRest).length * COMMIT_POOL_ENTRY_PHYS)
                  (remSlots6400 - (kv :: chRest).length * COMMIT_POOL_ENTRY_SLOTS6400) ∗
                (fdCredit 1 ∗ fsEntries .full (commitDirChanges [] entries (kv :: chRest)) ∗
                  ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
                  ptsToUninit dirPtr 40 ∗ rest))
              (by sep_perm) ?_
            exact commit_after_loop_a70_deser pool hpl hctx hsp0_al hsp0_bnd hstack hlen_pos hlen_le
              hsp7 h197 h207 h247 h297 hsimd7
              (fun rb' hsp' h19' h23' h24' h25' h26' h29' hsimd' =>
                Reaches.mono_pre (by sep_perm) (hk rb' hsp' h19' h23' h24' h25' h26' h29' hsimd'))
          · subst hplen_eq; exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_plen0) (by omega)
        · rcases hpath with ⟨hplen0, _⟩ | ⟨hd_pos, hd_le, hplen_eq, hctx_pbnd, hctx_pbytes⟩
          · exfalso; subst hplen0; simp at hbr_plen0
          · subst hplen_eq
            refine Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _) hctx_pbnd) fun hpath_bnd => ?_
            sym_branch hbr_tbnz
            · exfalso; rw [getLsbD_63_false_of_lt (by omega)] at hbr_tbnz; simp at hbr_tbnz
            · have hu16 : ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 =
                  (ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 8 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8) := by
                rw [Carbon.ptsToUninit_add (m := 8) (n := 8) (by decide), BitVec.add_assoc]; rfl
              rw [hu32, hu16]; sym_steps 5
              refine reaches_forget_dirHdr40 dirPtr (BitVec.ofNat 64 dirCap)
                bufPtr (BitVec.ofNat 64 (kv :: chRest).length) pathPtr (BitVec.ofNat 64 dirBytes.length)
                (by sep_frame; exact Entails.rfl) ?_
              refine reaches_ent1 (dirHeapOwn_cons_open (MallocngBlock γ) hcap_ne bufPtr kv chRest)
                (by sep_frame; exact Entails.rfl) ?_
              refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbN0 hrbN0 => ?_
              refine reaches_ent1 (A := ctx) Entails.rfl (by sep_frame; exact Entails.rfl) ?_
              refine reaches_bind_ctx
                (commit_dir_nonempty_loop_deser (gid0 := gid0) (ma0 := ma0) (m0 := m0)
                  (paFloor := paFloor) (saFloor := saFloor)
                  pool hpl hctx hrt hsp0_al hsp0_bnd hstack hd_pos hd_le hpath_bnd hctx_pbytes
                  kv chRest bufPtr entries remPhys remSlots6400 rbN0 hlen_le (by omega) hval hshort hphys hslots
                  ⟨by rw [hrbN0], by rw [hrbN0], by rw [hrbN0], by rw [hrbN0], by rw [hrbN0],
                   by rw [hrbN0], by rw [hrbN0]; exact hsimd⟩
                  (by rw [hrbN0]; exact lsl48_len_256 hlen_le) (by rw [hrbN0]))
                (by sep_frame; exact Entails.rfl) ?_
              sym_open_inv as ⟨rbA7, hregs7⟩; rcases hregs7 with ⟨hsp7, h197, h207, h247, _, h297, hsimd7⟩
              refine reaches_forget_ptsTo ((rb0.sp - 1248#64) + 0x40#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
              refine reaches_merge_uninit ((rb0.sp - 1248#64) + 0x40#64) 8 8 (by decide)
                (by sep_frame; exact Entails.rfl) ?_
              refine reaches_rw2 (save_slots_repack (rb0.sp - 1248#64) (BitVec.ofNat 64 dirCap)
                bufPtr storesBase (BitVec.ofNat 64 (idx + 1))) (by sep_frame; exact Entails.rfl) ?_
              refine reaches_close_dirHeap (MallocngBlock γ) hcap_ne ⟨hle_cap, hc63, h48, hbuf_nz, hbuf_al, hbuf_bnd⟩
                (by sep_frame; exact Entails.rfl) ?_
              refine Reaches.mono_pre
                (P' := ctx ∗ regsOwn rbA7 ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
                  ptsTo ((rb0.sp - 1248#64) + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 dirCap)) ∗
                  ptsTo ((rb0.sp - 1248#64) + 0x20#64) .full (leBytes64 bufPtr ++ leBytes64 storesBase) ∗
                  ptsTo ((rb0.sp - 1248#64) + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1))) ∗
                  DirHeapOwn (MallocngBlock γ) dirCap bufPtr (kv :: chRest) ∗
                  DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
                    (remPhys - (kv :: chRest).length * COMMIT_POOL_ENTRY_PHYS)
                    (remSlots6400 - (kv :: chRest).length * COMMIT_POOL_ENTRY_SLOTS6400) ∗
                  (fdCredit 1 ∗ fsEntries .full (commitDirChanges dirBytes entries (kv :: chRest)) ∗
                    ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
                    ptsToUninit dirPtr 40 ∗ rest))
                (by sep_perm) ?_
              exact commit_after_loop_a70_deser pool hpl hctx hsp0_al hsp0_bnd hstack hlen_pos hlen_le
                hsp7 h197 h207 h247 h297 hsimd7
                (fun rb' hsp' h19' h23' h24' h25' h26' h29' hsimd' =>
                  Reaches.mono_pre (by sep_perm) (hk rb' hsp' h19' h23' h24' h25' h26' h29' hsimd'))

private theorem step_ad8_lt7 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {nextIdx : Nat} {rest : SepProp}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mainAtom pl) (hne : BitVec.ofNat 64 nextIdx != 8#64 := by decide)
    (hx23 : rb.x23 = BitVec.ofNat 64 nextIdx) (hsm : MainSimdPreserved rb0 rb)
    (hk : ∀ rb' : MachineRegs, rb'.sp = rb.sp → rb'.x19 = rb.x19 → rb'.x23 = BitVec.ofNat 64 nextIdx →
      rb'.x24 = rb.x24 → rb'.x25 = rb.x25 → rb'.x26 = rb.x26 → rb'.x29 = rb.x29 →
      MainSimdPreserved rb0 rb' →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x8bc#64) (ctx ∗ regsOwn rb' ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0xad8#64) (ctx ∗ regsOwn rb ∗ rest) post := by
  have heq : rb = { rb with x23 := BitVec.ofNat 64 nextIdx } := by cases rb; dsimp only at hx23 ⊢; subst hx23; rfl
  rw [show regsOwn rb = regsOwn _ from congrArg regsOwn heq]; clear heq
  sym_steps 1; sym_branch hbr
  refine reaches_inspect_regs fun rb' hrb' => hk rb' (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
    (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
    (by unfold MainSimdPreserved at hsm ⊢; rw [hrb']; exact hsm)

set_option maxHeartbeats 400000 in
/-- Pooled `Stores::commit` (`mainAtom + 0x8ac .. +0xf74`) across all 8 `Dir`s of `StoresOwn` under
`DeserHeap0`, supporting up to `KEYGEN_MAX_COMMIT_ENTRIES = 409` files, `changed.length ≤ 256` per
directory, and `StoresShortKeys st` (`dir.length ≤ 32 ∧ dir.length + 1 + key.length ≤ 63`) (`C17`). -/
theorem stores_commit_deserHeap0_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (rb0 rb : MachineRegs) (cstrBufPtr : BitVec 64) (pairsLen : Nat)
    (entries : FsPath → Option FsEntry) (st : StoresState)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap : Nat)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 65536 ≤ rb0.sp.toNat)
    (hstack : 32768 ≤ remCap)
    (hvalid : CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES entries st)
    (hdir_le : st.identityOwn.length ≤ 256 ∧ st.identityPeers.length ≤ 256 ∧
      st.signed.length ≤ 256 ∧ st.kyberOneTime.length ≤ 256 ∧
      st.kyberLastResort.length ≤ 256 ∧ st.oneTime.length ≤ 256 ∧
      st.sessions.length ≤ 256 ∧ st.pubDir.length ≤ 256)
    (hshort : StoresShortKeys st)
    (hphys : totalStoresEntries st * COMMIT_POOL_ENTRY_PHYS ≤ remPhys)
    (hslots : totalStoresEntries st * COMMIT_POOL_ENTRY_SLOTS6400 ≤ remSlots6400)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr)
    (h24 : rb.x24 = BitVec.ofNat 64 pairsLen) (h25 : rb.x25 = (rb0.sp - 1248#64) + 0x1c8#64)
    (h29 : rb.x29 = rb0.sp - 96#64) (hsimd : MainSimdPreserved rb0 rb) :
    let spF := rb0.sp - 1248#64
    ReachesAt onExit (pl.atomAddr mainAtom.id + 0x8ac#64) (pl.atomAddr mainAtom.id + 0xf74#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x18#64) 32 ∗
        ptsToUninit (spF + 0x40#64) 16 ∗
        ptsToUninit (spF + 0x58#64) 8 ∗
        ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
        StoresOwn pl (MallocngBlock γ) (spF + 0x1c8#64) .full st ∗
        fdCredit 1 ∗ fsEntries .full entries ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x19 = cstrBufPtr ∧ rb1.x22 = 0#64 ∧
          rb1.x24 = BitVec.ofNat 64 pairsLen ∧ rb1.x29 = rb0.sp - 96#64 ∧
          MainSimdPreserved rb0 rb1⌝ ∗
        regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x18#64) 32 ∗
        ptsToUninit (spF + 0x40#64) 16 ∗
        ptsToUninit (spF + 0x58#64) 8 ∗
        ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
        ptsToUninit (spF + 0x1c8#64) 320 ∗
        fdCredit 1 ∗ fsEntries .full (commitStoresEntries entries st) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - totalStoresEntries st * COMMIT_POOL_ENTRY_PHYS)
          (remSlots6400 - totalStoresEntries st * COMMIT_POOL_ENTRY_SLOTS6400)) := by
  dsimp only; unfold ReachesAt
  have hrm := cliAllLoadedCtx_to_hrm hctx
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := Entails.trans hrm (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  have hmd1 : ctx ⊢ CliMainDataCtxPart1 pl := Entails.trans hrm (by unfold CliHrmLoadedCtx CliMainDataCtx; sep_cancel)
  have hr1 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_51Atom identitiesDirBytes
    (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hr2 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_46Atom signedPreKeysDirBytes
    (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hr3 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_48Atom oneTimeKyberDirBytes
    (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hr4 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_49Atom lastResortKyberDirBytes
    (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hr5 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_47Atom oneTimePreKeysDirBytes
    (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hr6 := rodata_extract cst8Atom sessionsDirBytes
    (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hr7 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_53Atom pubDirBytes
    (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  rcases hvalid with ⟨_, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7⟩
  rcases hdir_le with ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7⟩
  rcases hshort with ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩
  dsimp only [totalStoresEntries] at hphys hslots ⊢
  simp only [Nat.add_mul] at hphys hslots ⊢
  unfold StoresOwn; sym_open_inv as ⟨hstores_bnd⟩
  let rb_in : MachineRegs :=
    { rb with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x24 := BitVec.ofNat 64 pairsLen,
              x25 := (rb0.sp - 1248#64) + 0x1c8#64, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp h19 h24 h25 h29 ⊢; subst hsp h19 h24 h25 h29; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_steps 4
  refine reaches_forget_ptsTo ((rb0.sp - 1248#64) + 0x58#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun r0 hr0 => reaches_ctx_front ?_
  refine reaches_perm
    (commit_one_dir_deser pool hpl hctx hrt r0 (cstrBufPtr := cstrBufPtr) (pairsLen := pairsLen)
      (storesBase := (rb0.sp - 1248#64) + 0x1c8#64)
      ((rb0.sp - 1248#64) + 0x1c8#64) 1#64 0 0 gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap
      hsp0_al hsp0_bnd hstack (by decide) (by simp) hl0 (.inl ⟨rfl, rfl⟩) hv0 hs0 (by omega) (by omega)
      (by rw [hr0]) (by rw [hr0]) (by rw [hr0]) (by rw [hr0]) (by rw [hr0]) (by rw [hr0]; rfl) (by rw [hr0])
      (by rw [hr0]; exact hsimd) fun r1 hs1' h19_1 h23_1 h24_1 h25_1 h26_1 h29_1 hsm1 => ?_)
    (sepConj_mono Entails.rfl (by sep_frame; exact Entails.rfl))
  refine step_ad8_lt7 hcode (by decide) h23_1 hsm1 fun r1' hs1'' h19_1' h23_1' h24_1' h25_1' h26_1' h29_1' hsm1' => ?_
  refine reaches_perm
    (commit_one_dir_deser pool hpl hctx hrt r1' (cstrBufPtr := cstrBufPtr) (pairsLen := pairsLen)
      (storesBase := (rb0.sp - 1248#64) + 0x1c8#64)
      (((rb0.sp - 1248#64) + 0x1c8#64) + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 1 10
      gid0 ma0 m0 paFloor saFloor
      (remPhys - st.identityOwn.length * COMMIT_POOL_ENTRY_PHYS)
      (remSlots6400 - st.identityOwn.length * COMMIT_POOL_ENTRY_SLOTS6400) remCap
      hsp0_al hsp0_bnd hstack (by decide) rfl hl1 (.inr ⟨by decide, by decide, by decide, hr1.1, hr1.2⟩) hv1 hs1
      (by omega) (by omega)
      (hs1''.trans hs1') (h19_1'.trans h19_1) h23_1' (h24_1'.trans h24_1) (h25_1'.trans h25_1)
      (h26_1'.trans h26_1) (h29_1'.trans h29_1) hsm1'
      fun r2 hs2' h19_2 h23_2 h24_2 h25_2 h26_2 h29_2 hsm2 => ?_)
    (sepConj_mono Entails.rfl (by sep_frame; exact Entails.rfl))
  refine step_ad8_lt7 hcode (by decide) h23_2 hsm2 fun r2' hs2'' h19_2' h23_2' h24_2' h25_2' h26_2' h29_2' hsm2' => ?_
  refine reaches_perm
    (commit_one_dir_deser pool hpl hctx hrt r2' (cstrBufPtr := cstrBufPtr) (pairsLen := pairsLen)
      (storesBase := (rb0.sp - 1248#64) + 0x1c8#64)
      (((rb0.sp - 1248#64) + 0x1c8#64) + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 2 15
      gid0 ma0 m0 paFloor saFloor
      (remPhys - st.identityOwn.length * COMMIT_POOL_ENTRY_PHYS - st.identityPeers.length * COMMIT_POOL_ENTRY_PHYS)
      (remSlots6400 - st.identityOwn.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.identityPeers.length * COMMIT_POOL_ENTRY_SLOTS6400) remCap
      hsp0_al hsp0_bnd hstack (by decide) rfl hl2 (.inr ⟨by decide, by decide, by decide, hr2.1, hr2.2⟩) hv2 hs2
      (by omega) (by omega)
      (hs2''.trans hs2') (h19_2'.trans h19_2) h23_2' (h24_2'.trans h24_2) (h25_2'.trans h25_2)
      (h26_2'.trans h26_2) (h29_2'.trans h29_2) hsm2'
      fun r3 hs3' h19_3 h23_3 h24_3 h25_3 h26_3 h29_3 hsm3 => ?_)
    (sepConj_mono Entails.rfl (by sep_frame; exact Entails.rfl))
  refine step_ad8_lt7 hcode (by decide) h23_3 hsm3 fun r3' hs3'' h19_3' h23_3' h24_3' h25_3' h26_3' h29_3' hsm3' => ?_
  refine reaches_perm
    (commit_one_dir_deser pool hpl hctx hrt r3' (cstrBufPtr := cstrBufPtr) (pairsLen := pairsLen)
      (storesBase := (rb0.sp - 1248#64) + 0x1c8#64)
      (((rb0.sp - 1248#64) + 0x1c8#64) + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 3 23
      gid0 ma0 m0 paFloor saFloor
      (remPhys - st.identityOwn.length * COMMIT_POOL_ENTRY_PHYS - st.identityPeers.length * COMMIT_POOL_ENTRY_PHYS - st.signed.length * COMMIT_POOL_ENTRY_PHYS)
      (remSlots6400 - st.identityOwn.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.identityPeers.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.signed.length * COMMIT_POOL_ENTRY_SLOTS6400) remCap
      hsp0_al hsp0_bnd hstack (by decide) rfl hl3 (.inr ⟨by decide, by decide, by decide, hr3.1, hr3.2⟩) hv3 hs3
      (by omega) (by omega)
      (hs3''.trans hs3') (h19_3'.trans h19_3) h23_3' (h24_3'.trans h24_3) (h25_3'.trans h25_3)
      (h26_3'.trans h26_3) (h29_3'.trans h29_3) hsm3'
      fun r4 hs4' h19_4 h23_4 h24_4 h25_4 h26_4 h29_4 hsm4 => ?_)
    (sepConj_mono Entails.rfl (by sep_frame; exact Entails.rfl))
  refine step_ad8_lt7 hcode (by decide) h23_4 hsm4 fun r4' hs4'' h19_4' h23_4' h24_4' h25_4' h26_4' h29_4' hsm4' => ?_
  refine reaches_perm
    (commit_one_dir_deser pool hpl hctx hrt r4' (cstrBufPtr := cstrBufPtr) (pairsLen := pairsLen)
      (storesBase := (rb0.sp - 1248#64) + 0x1c8#64)
      (((rb0.sp - 1248#64) + 0x1c8#64) + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 4 26
      gid0 ma0 m0 paFloor saFloor
      (remPhys - st.identityOwn.length * COMMIT_POOL_ENTRY_PHYS - st.identityPeers.length * COMMIT_POOL_ENTRY_PHYS - st.signed.length * COMMIT_POOL_ENTRY_PHYS - st.kyberOneTime.length * COMMIT_POOL_ENTRY_PHYS)
      (remSlots6400 - st.identityOwn.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.identityPeers.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.signed.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.kyberOneTime.length * COMMIT_POOL_ENTRY_SLOTS6400) remCap
      hsp0_al hsp0_bnd hstack (by decide) rfl hl4 (.inr ⟨by decide, by decide, by decide, hr4.1, hr4.2⟩) hv4 hs4
      (by omega) (by omega)
      (hs4''.trans hs4') (h19_4'.trans h19_4) h23_4' (h24_4'.trans h24_4) (h25_4'.trans h25_4)
      (h26_4'.trans h26_4) (h29_4'.trans h29_4) hsm4'
      fun r5 hs5' h19_5 h23_5 h24_5 h25_5 h26_5 h29_5 hsm5 => ?_)
    (sepConj_mono Entails.rfl (by sep_frame; exact Entails.rfl))
  refine step_ad8_lt7 hcode (by decide) h23_5 hsm5 fun r5' hs5'' h19_5' h23_5' h24_5' h25_5' h26_5' h29_5' hsm5' => ?_
  refine reaches_perm
    (commit_one_dir_deser pool hpl hctx hrt r5' (cstrBufPtr := cstrBufPtr) (pairsLen := pairsLen)
      (storesBase := (rb0.sp - 1248#64) + 0x1c8#64)
      (((rb0.sp - 1248#64) + 0x1c8#64) + 200#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 5 17
      gid0 ma0 m0 paFloor saFloor
      (remPhys - st.identityOwn.length * COMMIT_POOL_ENTRY_PHYS - st.identityPeers.length * COMMIT_POOL_ENTRY_PHYS - st.signed.length * COMMIT_POOL_ENTRY_PHYS - st.kyberOneTime.length * COMMIT_POOL_ENTRY_PHYS - st.kyberLastResort.length * COMMIT_POOL_ENTRY_PHYS)
      (remSlots6400 - st.identityOwn.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.identityPeers.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.signed.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.kyberOneTime.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.kyberLastResort.length * COMMIT_POOL_ENTRY_SLOTS6400) remCap
      hsp0_al hsp0_bnd hstack (by decide) rfl hl5 (.inr ⟨by decide, by decide, by decide, hr5.1, hr5.2⟩) hv5 hs5
      (by omega) (by omega)
      (hs5''.trans hs5') (h19_5'.trans h19_5) h23_5' (h24_5'.trans h24_5) (h25_5'.trans h25_5)
      (h26_5'.trans h26_5) (h29_5'.trans h29_5) hsm5'
      fun r6 hs6' h19_6 h23_6 h24_6 h25_6 h26_6 h29_6 hsm6 => ?_)
    (sepConj_mono Entails.rfl (by sep_frame; exact Entails.rfl))
  refine step_ad8_lt7 hcode (by decide) h23_6 hsm6 fun r6' hs6'' h19_6' h23_6' h24_6' h25_6' h26_6' h29_6' hsm6' => ?_
  refine reaches_perm
    (commit_one_dir_deser pool hpl hctx hrt r6' (cstrBufPtr := cstrBufPtr) (pairsLen := pairsLen)
      (storesBase := (rb0.sp - 1248#64) + 0x1c8#64)
      (((rb0.sp - 1248#64) + 0x1c8#64) + 240#64) (pl.atomAddr cst8Atom.id) 6 8
      gid0 ma0 m0 paFloor saFloor
      (remPhys - st.identityOwn.length * COMMIT_POOL_ENTRY_PHYS - st.identityPeers.length * COMMIT_POOL_ENTRY_PHYS - st.signed.length * COMMIT_POOL_ENTRY_PHYS - st.kyberOneTime.length * COMMIT_POOL_ENTRY_PHYS - st.kyberLastResort.length * COMMIT_POOL_ENTRY_PHYS - st.oneTime.length * COMMIT_POOL_ENTRY_PHYS)
      (remSlots6400 - st.identityOwn.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.identityPeers.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.signed.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.kyberOneTime.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.kyberLastResort.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.oneTime.length * COMMIT_POOL_ENTRY_SLOTS6400) remCap
      hsp0_al hsp0_bnd hstack (by decide) rfl hl6 (.inr ⟨by decide, by decide, by decide, hr6.1, hr6.2⟩) hv6 hs6
      (by omega) (by omega)
      (hs6''.trans hs6') (h19_6'.trans h19_6) h23_6' (h24_6'.trans h24_6) (h25_6'.trans h25_6)
      (h26_6'.trans h26_6) (h29_6'.trans h29_6) hsm6'
      fun r7 hs7' h19_7 h23_7 h24_7 h25_7 h26_7 h29_7 hsm7 => ?_)
    (sepConj_mono Entails.rfl (by sep_frame; exact Entails.rfl))
  refine step_ad8_lt7 hcode (by decide) h23_7 hsm7 fun r7' hs7'' h19_7' h23_7' h24_7' h25_7' h26_7' h29_7' hsm7' => ?_
  refine reaches_perm
    (commit_one_dir_deser pool hpl hctx hrt r7' (cstrBufPtr := cstrBufPtr) (pairsLen := pairsLen)
      (storesBase := (rb0.sp - 1248#64) + 0x1c8#64)
      (((rb0.sp - 1248#64) + 0x1c8#64) + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 7 6
      gid0 ma0 m0 paFloor saFloor
      (remPhys - st.identityOwn.length * COMMIT_POOL_ENTRY_PHYS - st.identityPeers.length * COMMIT_POOL_ENTRY_PHYS - st.signed.length * COMMIT_POOL_ENTRY_PHYS - st.kyberOneTime.length * COMMIT_POOL_ENTRY_PHYS - st.kyberLastResort.length * COMMIT_POOL_ENTRY_PHYS - st.oneTime.length * COMMIT_POOL_ENTRY_PHYS - st.sessions.length * COMMIT_POOL_ENTRY_PHYS)
      (remSlots6400 - st.identityOwn.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.identityPeers.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.signed.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.kyberOneTime.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.kyberLastResort.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.oneTime.length * COMMIT_POOL_ENTRY_SLOTS6400 - st.sessions.length * COMMIT_POOL_ENTRY_SLOTS6400) remCap
      hsp0_al hsp0_bnd hstack (by decide) rfl hl7 (.inr ⟨by decide, by decide, by decide, hr7.1, hr7.2⟩) hv7 hs7
      (by omega) (by omega)
      (hs7''.trans hs7') (h19_7'.trans h19_7) h23_7' (h24_7'.trans h24_7) (h25_7'.trans h25_7)
      (h26_7'.trans h26_7) (h29_7'.trans h29_7) hsm7'
      fun r8 hs8 h19_8 h23_8 h24_8 _ _ h29_8 hsm8 => ?_)
    (sepConj_mono Entails.rfl (by sep_frame; exact Entails.rfl))
  have hr8_eq : r8 = { r8 with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x23 := 8#64,
                               x24 := BitVec.ofNat 64 pairsLen, x29 := rb0.sp - 96#64 } := by
    cases r8; dsimp only at hs8 h19_8 h23_8 h24_8 h29_8 ⊢; subst hs8 h19_8 h23_8 h24_8 h29_8; rfl
  rw [show regsOwn r8 = regsOwn _ from congrArg regsOwn hr8_eq]; clear hr8_eq
  sym_steps 1; sym_branch hbr_done; sym_steps 3; sym_branch hbr_c60
  refine reaches_inspect_regs fun rbFin hrbFin => ?_
  have hrp_eq : remPhys - st.identityOwn.length * COMMIT_POOL_ENTRY_PHYS -
        st.identityPeers.length * COMMIT_POOL_ENTRY_PHYS -
        st.signed.length * COMMIT_POOL_ENTRY_PHYS -
        st.kyberOneTime.length * COMMIT_POOL_ENTRY_PHYS -
        st.kyberLastResort.length * COMMIT_POOL_ENTRY_PHYS -
        st.oneTime.length * COMMIT_POOL_ENTRY_PHYS -
        st.sessions.length * COMMIT_POOL_ENTRY_PHYS -
        st.pubDir.length * COMMIT_POOL_ENTRY_PHYS =
      remPhys - (st.identityOwn.length * COMMIT_POOL_ENTRY_PHYS +
        st.identityPeers.length * COMMIT_POOL_ENTRY_PHYS +
        st.signed.length * COMMIT_POOL_ENTRY_PHYS +
        st.kyberOneTime.length * COMMIT_POOL_ENTRY_PHYS +
        st.kyberLastResort.length * COMMIT_POOL_ENTRY_PHYS +
        st.oneTime.length * COMMIT_POOL_ENTRY_PHYS +
        st.sessions.length * COMMIT_POOL_ENTRY_PHYS +
        st.pubDir.length * COMMIT_POOL_ENTRY_PHYS) := by omega
  have hrs_eq : remSlots6400 - st.identityOwn.length * COMMIT_POOL_ENTRY_SLOTS6400 -
        st.identityPeers.length * COMMIT_POOL_ENTRY_SLOTS6400 -
        st.signed.length * COMMIT_POOL_ENTRY_SLOTS6400 -
        st.kyberOneTime.length * COMMIT_POOL_ENTRY_SLOTS6400 -
        st.kyberLastResort.length * COMMIT_POOL_ENTRY_SLOTS6400 -
        st.oneTime.length * COMMIT_POOL_ENTRY_SLOTS6400 -
        st.sessions.length * COMMIT_POOL_ENTRY_SLOTS6400 -
        st.pubDir.length * COMMIT_POOL_ENTRY_SLOTS6400 =
      remSlots6400 - (st.identityOwn.length * COMMIT_POOL_ENTRY_SLOTS6400 +
        st.identityPeers.length * COMMIT_POOL_ENTRY_SLOTS6400 +
        st.signed.length * COMMIT_POOL_ENTRY_SLOTS6400 +
        st.kyberOneTime.length * COMMIT_POOL_ENTRY_SLOTS6400 +
        st.kyberLastResort.length * COMMIT_POOL_ENTRY_SLOTS6400 +
        st.oneTime.length * COMMIT_POOL_ENTRY_SLOTS6400 +
        st.sessions.length * COMMIT_POOL_ENTRY_SLOTS6400 +
        st.pubDir.length * COMMIT_POOL_ENTRY_SLOTS6400) := by omega
  refine reaches_merge_uninit_8x40 ((rb0.sp - 1248#64) + 0x1c8#64) hstores_bnd
    (by sep_frame; exact Entails.rfl) ?_
  rw [hrp_eq, hrs_eq]
  refine reaches_here (Entails.trans ?_ (sepExists_intro _ rbFin))
  refine pure_sepConj_intro_left
    ⟨by rw [hrbFin], by rw [hrbFin], by rw [hrbFin]; rfl, by rw [hrbFin], by rw [hrbFin],
     by rw [hrbFin]; exact hsm8⟩ ?_
  exact Entails.trans (by sep_perm : _ ⊢ ctx ∗ (regsOwn rbFin ∗ StackBelow (rb0.sp - 1248#64) remCap ∗
    ptsToUninit ((rb0.sp - 1248#64) + 0x18#64) 32 ∗
    ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗
    ptsToUninit ((rb0.sp - 1248#64) + 0x58#64) 8 ∗
    ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
    ptsToUninit ((rb0.sp - 1248#64) + 0x1c8#64) 320 ∗
    fdCredit 1 ∗ fsEntries .full (commitStoresEntries entries st) ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - (st.identityOwn.length * COMMIT_POOL_ENTRY_PHYS +
        st.identityPeers.length * COMMIT_POOL_ENTRY_PHYS +
        st.signed.length * COMMIT_POOL_ENTRY_PHYS +
        st.kyberOneTime.length * COMMIT_POOL_ENTRY_PHYS +
        st.kyberLastResort.length * COMMIT_POOL_ENTRY_PHYS +
        st.oneTime.length * COMMIT_POOL_ENTRY_PHYS +
        st.sessions.length * COMMIT_POOL_ENTRY_PHYS +
        st.pubDir.length * COMMIT_POOL_ENTRY_PHYS))
      (remSlots6400 - (st.identityOwn.length * COMMIT_POOL_ENTRY_SLOTS6400 +
        st.identityPeers.length * COMMIT_POOL_ENTRY_SLOTS6400 +
        st.signed.length * COMMIT_POOL_ENTRY_SLOTS6400 +
        st.kyberOneTime.length * COMMIT_POOL_ENTRY_SLOTS6400 +
        st.kyberLastResort.length * COMMIT_POOL_ENTRY_SLOTS6400 +
        st.oneTime.length * COMMIT_POOL_ENTRY_SLOTS6400 +
        st.sessions.length * COMMIT_POOL_ENTRY_SLOTS6400 +
        st.pubDir.length * COMMIT_POOL_ENTRY_SLOTS6400)))) (sepConj_elim_right ctx _)

end LibsignalBinary.Proofs.Cli.MainExecCommitPool
