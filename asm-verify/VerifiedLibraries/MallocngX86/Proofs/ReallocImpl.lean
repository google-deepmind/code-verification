/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.Deps
public import VerifiedLibraries.MallocngX86.Proofs.AlignedAlloc
public import VerifiedLibraries.MallocngX86.Proofs.FreeImplDefs
public import VerifiedLibraries.MallocngX86.Proofs.ReallocBase

import ProofLib.X86.Lowering.Cert
import VerifiedLibraries.MallocngX86.Proofs.PosixMemalign
import VerifiedLibraries.MallocngX86.Proofs.GetMeta
import VerifiedLibraries.MallocngX86.Proofs.MallocImplEnframe
import ProofLib.X86.Program.Tiers
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.Core.V4.Tactics.Call
import VerifiedLibraries.Mallocng.Proofs.Pure.FreePure
import VerifiedLibraries.MallocngX86.Proofs.HeapOps
import VerifiedLibraries.MallocngX86.Proofs.Leaves
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers
import VerifiedLibraries.MallocngX86.Proofs.CertShards
import VerifiedLibraries.MallocngX86.Proofs.ReallocMremap
import VerifiedLibraries.MallocngX86.Proofs.ReallocMremapWp
import VerifiedLibraries.MallocngX86.Proofs.ReallocEntryWp
import VerifiedLibraries.MallocngX86.Generated.X86.LibcReallocCert

/-!
# ProofLib V5 Verification of `__libc_realloc` (`VerifiedLibraries.MallocngX86.Proofs.ReallocImpl`)

Proves `libc_reallocAtom` (`226` x86-64 instructions, `75` L2 blocks) over arbitrary
`pl : LinkPlacement` from `libc_reallocCert` (`LowerCertTailAlloca` with distinct tail/non-tail
`SymId`s for `__libc_malloc_impl`):
1. **`libc_realloc_null_fnSpecAt`**: `p = 0` tail-jumps directly to `__libc_malloc_impl(req)`
   at `B24` after reclaiming the 24-byte spill alloca;
2. **`libc_realloc_grow_open_fnSpecAt`**: `p ≠ 0`, `bs.length ≤ oldReq ≤ newReq ≤ maxReq`
   runs `get_meta` + `get_stride` + `get_nominal_size` (`B1..B28`, `B49..B66`) and discharges
   all three live branches:
   - in-place slack resize (`B67..B71 -> B32..B36 -> B74`),
   - `sc = 63` `mremap` grow (`B37..B48 -> B74`, spilling `newLen` to `ab 0 + 8`), and
   - `malloc + memcpy + free` fallback (`B72..B74`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.Realloc

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI
open ProofLib.X86.Program ProofLib.X86.Lowering
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open VerifiedLibraries.MallocngX86.Generated.X86.LibcReallocCert
open scoped X86.SepNotation

/-! ## 1. Sharded `TailAlloca` Certificate Lemmas -/

private theorem libcReallocCert_frameSize_eq : libc_reallocCert.frameSize = 72 := rfl
private theorem libcReallocCert_stackNeed_eq : libc_reallocCert.stackNeed = 80 := rfl
private theorem libcReallocCert_no_ind : libc_reallocCert.hasCallInd = false := rfl
private theorem libcReallocCert_no_switch : libc_reallocCert.switchSites = [] := rfl
private theorem libcReallocCert_atom_id : libc_reallocCert.atom.id = libc_reallocAtomId := rfl
private theorem libcReallocCert_atom_eq : libc_reallocCert.atom = libc_reallocAtom := rfl
private theorem libcReallocCert_ccId_eq : libc_reallocCert.ccId = ccSysv6 := rfl

private theorem lookup_sysv6Cc_realloc :
    x86CertCallConvTable.lookup ccSysv6 = some sysv6Cc := rfl

private theorem libcReallocCert_callees_mem :
    ∀ c ∈ libc_reallocCert.callees,
      (c.symId = 3 ∧ c.target = .sym "__libc_malloc_impl" false ∧
        c.ccId = ccSysv6 ∧ c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
        c.isTail = true ∧ c.isGot = false) ∨
      (c.symId = 4 ∧ c.target = .sym "___errno_location" false ∧
        c.ccId = ccSysv6 ∧ c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
        c.isTail = false ∧ c.isGot = false) ∨
      (c.symId = 5 ∧ c.target = .sym "__mremap" false ∧
        c.ccId = ccSysv6 ∧ c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
        c.isTail = false ∧ c.isGot = false) ∨
      (c.symId = 7 ∧ c.target = .sym "__libc_malloc_impl" false ∧
        c.ccId = ccSysv6 ∧ c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
        c.isTail = false ∧ c.isGot = false) ∨
      (c.symId = 8 ∧ c.target = .sym "memcpy" false ∧
        c.ccId = ccSysv6 ∧ c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
        c.isTail = false ∧ c.isGot = false) ∨
      (c.symId = 9 ∧ c.target = .sym "__libc_free" false ∧
        c.ccId = ccSysv6 ∧ c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
        c.isTail = false ∧ c.isGot = false) := by
  decide

private theorem libcReallocCert_dataRefs_targets :
    (libc_reallocCert.dataRefs.all fun d =>
      !d.isGot &&
      ((d.target == .sym "__malloc_context" false && d.effAddend == 0) ||
       (d.target == .sym "__malloc_size_classes" false && d.effAddend == 0) ||
       (d.target == .atom { unit := "mallocng_realloc", idx := 4 } 0 && d.effAddend == 0))) = true := by
  decide

private theorem libcReallocCert_dataRefs_unique :
    (libc_reallocCert.dataRefs.all fun d =>
      match libc_reallocCert.dataRefs.find? (fun d' => d'.symId == d.symId) with
      | some d' => d'.target == d.target && d'.effAddend == d.effAddend
      | none => false) = true := by
  decide

private theorem libcReallocCert_dataRefs_ne :
    (libc_reallocCert.dataRefs.all fun d =>
      d.symId != 0 && d.symId != 3 && d.symId != 4 && d.symId != 5 &&
      d.symId != 7 && d.symId != 8 && d.symId != 9) = true := by
  decide

private theorem libcReallocCert_blocks_ok_mono (s : Nat) :
    L0L1BlocksOk (x86AtomCheckData { libc_reallocCert with stackNeed := s } .erased)
      libc_reallocCert.machCfg libc_reallocCert.l1Fn :=
  l0L1BlocksOk_of_4shards (n0 := 27) (n1 := 18) (n2 := 22) (n3 := 8)
    (by dsimp only; decide) (by dsimp only; decide)
    (checkX86AtomCertShard_mono_stackNeed libc_reallocCert_shard_0)
    (checkX86AtomCertShard_mono_stackNeed libc_reallocCert_shard_1)
    (checkX86AtomCertShard_mono_stackNeed libc_reallocCert_shard_2)
    (checkX86AtomCertShard_mono_stackNeed libc_reallocCert_shard_3)

private theorem libcReallocCert_lower_mono {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : (AllocaId → BitVec 64) → ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    {s : Nat} (hs : 80 ≤ s)
    (hEnv : X86AtomEnvTailAllocaOk runCfg .erased tls ctx pl envCtx calleeStack
      { libc_reallocCert with stackNeed := s }) :
    LowerCertTailAlloca runCfg (pl.atomAddr libc_reallocAtomId) ctx envCtx sysv6Cc s .erased tls
      ({ libc_reallocCert with stackNeed := s } : X86AtomCert).abPred libc_reallocCert.l2Fn := by
  have hHdr := checkX86AtomCertHeaderTailAlloca_mono_stackNeed libc_reallocCert_header_ok hs
  have hBlocks := libcReallocCert_blocks_ok_mono s
  exact x86LowerCert_of_shards_tailAlloca lookup_sysv6Cc_realloc hHdr hBlocks hEnv

/-! ## 2. Null-Pointer Fast Path (`libc_realloc_null_step_fnSpecAt`, `libc_realloc_null_fnSpecAt`) -/

/-- Verified `__libc_realloc(NULL, req)` (`1 ≤ req ≤ maxReq`) stepping `HeapIn → HeapOut`
    over arbitrary `pl : LinkPlacement` and abstract `Block`, tail-jumping directly to
    `__libc_malloc_impl(req)` at `B24`. -/
public theorem libc_realloc_null_step_fnSpecAt {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {HeapIn HeapOut : Nat → Nat → X86.SepProp} {Block : BitVec 64 → Nat → X86.SepProp}
    {physAvail slotsAvail mallocStackNeed maxReq : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_realloc", idx := 4 } 0) = false)
    (hMallocDef : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMremapDef : pl.isUndefWeakTarget (.sym "__mremap" false) = false)
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hFreeDef : pl.isUndefWeakTarget (.sym "__libc_free" false) = false)
    (hMalloc : FnSpecAt runCfg (pl.symAddr "__libc_malloc_impl") ctx
      (mallocStepFnSpec HeapIn HeapOut Block physAvail slotsAvail mallocStackNeed maxReq)) :
    FnSpecAt runCfg (pl.atomAddr libc_reallocAtomId) ctx
      (reallocNullStepFnSpec HeapIn HeapOut Block physAvail slotsAvail (mallocStackNeed + 80) maxReq) := by
  let sn := mallocStackNeed + 80
  let certS : X86AtomCert := { libc_reallocCert with stackNeed := sn }
  let realSpec := (mallocStepFnSpec HeapIn HeapOut Block physAvail slotsAvail mallocStackNeed maxReq).spec
  let tailSpec (ab : AllocaId → BitVec 64) : V4CallSpec X86.SepProp :=
    { cc := ccSysv6
      pre := fun args =>
        midAllocaRes x86V4Arch.logic libc_reallocCert.l1Fn.allocas ab ∗ realSpec.pre args
      post := realSpec.post }
  let envCtx (ab : AllocaId → BitVec 64) : ProofLib.X86.V4.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 3 then pl.symAddr "__libc_malloc_impl"
        else if s = 4 then pl.symAddr "___errno_location"
        else if s = 5 then pl.symAddr "__mremap"
        else if s = 7 then pl.symAddr "__libc_malloc_impl"
        else if s = 8 then pl.symAddr "memcpy"
        else if s = 9 then pl.symAddr "__libc_free"
        else match libc_reallocCert.dataRefs.find? (fun d => d.symId == s) with
          | some d => pl.targetBase d.target + BitVec.ofInt 64 d.effAddend
          | none => 0#64
      calls := fun s ccId sp => s = 3 ∧ ccId = ccSysv6 ∧ sp = tailSpec ab
      callsInd := fun _ _ _ => False }
  let calleeStack : SymId → Nat := fun s => if s = 3 then mallocStackNeed else 0
  have hLower : LowerCertTailAlloca runCfg (pl.atomAddr libc_reallocAtomId) ctx envCtx sysv6Cc
      sn .erased none certS.abPred libc_reallocCert.l2Fn :=
    libcReallocCert_lower_mono (calleeStack := calleeStack) (by omega)
      { codeLoaded := hCode
        noExtern := hNoExt
        calleeAddrs := fun _ _ c hc => by
          rcases libcReallocCert_callees_mem c hc with
            ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ |
            ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩
          · rw [h1, h2, h4]; exact ⟨hMallocDef, by simp [envCtx, X86.ObjLink.LinkPlacement.targetBase]⟩
          · rw [h1, h2, h4]; exact ⟨hErrnoDef, by simp [envCtx, X86.ObjLink.LinkPlacement.targetBase]⟩
          · rw [h1, h2, h4]; exact ⟨hMremapDef, by simp [envCtx, X86.ObjLink.LinkPlacement.targetBase]⟩
          · rw [h1, h2, h4]; exact ⟨hMallocDef, by simp [envCtx, X86.ObjLink.LinkPlacement.targetBase]⟩
          · rw [h1, h2, h4]; exact ⟨hMemcpyDef, by simp [envCtx, X86.ObjLink.LinkPlacement.targetBase]⟩
          · rw [h1, h2, h4]; exact ⟨hFreeDef, by simp [envCtx, X86.ObjLink.LinkPlacement.targetBase]⟩
        calleeSound := fun _ _ c hc hNotTail _ _ _ hCall => by
          rcases hCall with ⟨hS3, _, _⟩
          rcases libcReallocCert_callees_mem c hc with
            ⟨_, _, _, _, hT, _⟩ | ⟨h1, _, _, _, _, _⟩ | ⟨h1, _, _, _, _, _⟩ |
            ⟨h1, _, _, _, _, _⟩ | ⟨h1, _, _, _, _, _⟩ | ⟨h1, _, _, _, _, _⟩ <;>
          simp_all
        tailCalleeSound := fun ab _ c hc hTail cc' sp hLk hCall => by
          rcases hCall with ⟨hS3, hCc, rfl⟩
          rw [hCc, lookup_sysv6Cc_realloc] at hLk; cases hLk
          have hAddr : (envCtx ab).symAddr c.symId = pl.symAddr "__libc_malloc_impl" := by
            simp [envCtx, hS3]
          have hSn : calleeStack c.symId = mallocStackNeed := by
            simp [calleeStack, hS3]
          rw [hAddr, hSn]
          exact ⟨realSpec, fun _ => X86.bupd_intro _, fun _ _ => X86.Entails.rfl, hMalloc⟩
        calleeGotSlots := fun _ _ c hc hGot => by
          rcases libcReallocCert_callees_mem c hc with
            ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
            ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;>
          simp [h] at hGot
        calleeStacks := fun c hc => by
          rcases libcReallocCert_callees_mem c hc with
            ⟨h1, _, _, _, hT, _⟩ | ⟨h1, _, _, _, hT, _⟩ | ⟨h1, _, _, _, hT, _⟩ |
            ⟨h1, _, _, _, hT, _⟩ | ⟨h1, _, _, _, hT, _⟩ | ⟨h1, _, _, _, hT, _⟩ <;>
          · dsimp only [certS, calleeStack]; rw [h1, hT, libcReallocCert_frameSize_eq]; simp [sn]
        dataRefAddrs := fun _ _ d hd => by
          have hTgt := List.all_eq_true.mp libcReallocCert_dataRefs_targets d hd
          have hUniq := List.all_eq_true.mp libcReallocCert_dataRefs_unique d hd
          have hNe := List.all_eq_true.mp libcReallocCert_dataRefs_ne d hd
          simp only [Bool.and_eq_true, bne_iff_ne] at hNe
          refine ⟨?_, ?_⟩
          · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hTgt
            rcases hTgt.2 with (⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩
            · rw [h1]; exact hCtxDef
            · rw [h1]; exact hScDef
            · rw [h1]; exact hDbDef
          · dsimp only [envCtx]
            simp only [hNe.1.1.1.1.1.2, hNe.1.1.1.1.2, hNe.1.1.1.2, hNe.1.1.2, hNe.1.2, hNe.2, ↓reduceIte]
            cases hfind : libc_reallocCert.dataRefs.find? (fun d' => d'.symId == d.symId) with
            | none => simp [hfind] at hUniq
            | some d' =>
              simp only [hfind, Bool.and_eq_true, beq_iff_eq] at hUniq
              dsimp only; rw [hUniq.1, hUniq.2]
        dataRefGotSlots := fun _ _ d hd hGot => by
          have hTgt := List.all_eq_true.mp libcReallocCert_dataRefs_targets d hd
          simp [hGot] at hTgt
        callIndSound := fun h => by simp [libcReallocCert_no_ind] at h
        switchTables := fun sw hsw => by simp [libcReallocCert_no_switch] at hsw }
  refine fnSpecAt_of_sysv6_len6 rfl ?_
  refine LowerCertTailAlloca.toFnSpecAt
    (fnSpec := { reallocNullStepFnSpec HeapIn HeapOut Block physAvail slotsAvail sn maxReq with
      spec := { (reallocNullStepFnSpec HeapIn HeapOut Block physAvail slotsAvail sn maxReq).spec with
        pre := fun args => ⌜args.length = 6⌝ ∗ (reallocNullStepFnSpec HeapIn HeapOut Block physAvail slotsAvail sn maxReq).spec.pre args } })
    hLower fun ab args _ => ?_
  dsimp only [reallocNullStepFnSpec, reallocNullFnSpec]
  rw [X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun hArgsLen => ?_
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hArgsLen
  cases a0 with
  | int w0 p =>
    cases w0 with
    | w64 =>
      cases a1 with
      | int w1 reqBv =>
        cases w1 with
        | w64 =>
          rw [X86.sepConj_assoc]
          refine X86.pure_sepConj_elim_left fun ⟨hp0, h1, hmax, hphys, hslots⟩ => ?_
          subst hp0
          -- Step B0 -> B24 -> tailCall 3 0
          wp_erased_steps
          wp_erased_term
          simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            ↓reduceDIte, BitVec.and_self, beq_self_eq_true, ↓reduceIte]
          wp_erased_steps
          dsimp only [wpTerm]
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ (tailSpec ab))
          refine X86.pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ ?_
          simp only [tailSpec, realSpec, mallocStepFnSpec, mallocFnSpec, envGetList, envGet, List.map,
            L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.reverse_cons,
            List.reverse_nil, List.nil_append, List.cons_append, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, x86V4Arch]
          have hAllocasEq : libc_reallocCert.l2Fn.allocas = libc_reallocCert.l1Fn.allocas := rfl
          rw [hAllocasEq]
          refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp _).symm) ?_
          refine X86.sepConj_mono ?_ (X86.sepForall_intro fun rets => X86.sepImp_intro (by
            rcases rets with _ | ⟨r0, _ | _⟩
            · exact X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _)) (X86.bupd_intro _)
            · cases r0 with
              | int w _ => cases w <;>
                exact X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _)) (X86.bupd_intro _)
              | _ => exact X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _)) (X86.bupd_intro _)
            · cases r0 with
              | int w _ => cases w <;>
                exact X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _)) (X86.bupd_intro _)
              | _ => exact X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _)) (X86.bupd_intro _)))
          refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) ?_
          refine X86.sepConj_mono_right _ ?_
          exact X86.pure_sepConj_intro_left ⟨h1, hmax, hphys, hslots⟩ X86.Entails.rfl
        | w8 | w16 | w32 => exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim False.elim)
      | _ => exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim False.elim)
    | w8 | w16 | w32 => exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim False.elim)
  | _ => exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim False.elim)

/-- Verified `__libc_realloc(NULL, req)` (`1 ≤ req ≤ maxReq`) over arbitrary `pl : LinkPlacement`
    and abstract `Heap`/`Block`, tail-jumping directly to `__libc_malloc_impl(req)` at `B24`. -/
public theorem libc_realloc_null_fnSpecAt {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {Heap : Nat → Nat → X86.SepProp} {Block : BitVec 64 → Nat → X86.SepProp}
    {physAvail slotsAvail mallocStackNeed maxReq : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_realloc", idx := 4 } 0) = false)
    (hMallocDef : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMremapDef : pl.isUndefWeakTarget (.sym "__mremap" false) = false)
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hFreeDef : pl.isUndefWeakTarget (.sym "__libc_free" false) = false)
    (hMalloc : FnSpecAt runCfg (pl.symAddr "__libc_malloc_impl") ctx
      (mallocFnSpec Heap Block physAvail slotsAvail mallocStackNeed maxReq)) :
    FnSpecAt runCfg (pl.atomAddr libc_reallocAtomId) ctx
      (reallocNullFnSpec Heap Block physAvail slotsAvail (mallocStackNeed + 80) maxReq) :=
  libc_realloc_null_step_fnSpecAt hNoExt hCode hCtxDef hScDef hDbDef hMallocDef hErrnoDef
    hMremapDef hMemcpyDef hFreeDef hMalloc

/-! ## 3. Grow-Path Helper Lemmas (`B32..B36`, `B44..B48`, `B72..B74`) -/

/-- Exact extra postcondition expected from `__libc_malloc_impl` on the fallback path
    (definitionally equal to `MallocImpl.mallocImplAllocExtraPost st`). -/
@[expose] public def reallocMallocExtraPost (st : Pure.MallocngState)
    (ptr : BitVec 64) (req : Nat) (st' : Pure.MallocngState)
    (gPos idx aid offUnits physRem _slotsRem : Nat) : X86.SepProp :=
  ⌜∃ (hgPos : gPos < st'.groups.length),
    st.allocTable aid = none ∧
    st'.allocTable = fun k =>
      if k = aid then
        some (Pure.encodeBlockInfo
          { ptr := ptr, reqSize := req, groupId := (st'.groups[gPos]'hgPos).groupId,
            slotIdx := idx, offUnits := offUnits,
            sc := (st'.groups[gPos]'hgPos).sc, mapPages := (st'.groups[gPos]'hgPos).mapPages })
      else st.allocTable k⌝ ∗
  AllocatorExtraInv physRem st'

private theorem allocTable_of_userAlloc {st : Pure.MallocngState}
    {gPos idx aid req offUnits : Nat}
    (hInv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hSl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc aid req offUnits) :
    let g := st.groups[gPos]'hgPos
    st.allocTable aid = some (Pure.encodeBlockInfo
      { ptr := g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits),
        reqSize := req, groupId := g.groupId, slotIdx := idx,
        offUnits := offUnits, sc := g.sc, mapPages := g.mapPages }) := by
  intro g
  have hNdAll : (st.groups.flatMap Pure.userAllocIds).Nodup :=
    hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hHit : Pure.groupAllocHit g aid = some (Pure.encodeBlockInfo
      { ptr := g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits),
        reqSize := req, groupId := g.groupId, slotIdx := idx,
        offUnits := offUnits, sc := g.sc, mapPages := g.mapPages }) := by
    have hMemG : g ∈ st.groups := List.getElem_mem hgPos
    obtain ⟨l1, l2, hEq⟩ := List.append_of_mem hMemG
    rw [hEq] at hNdAll
    simp only [List.flatMap_append, List.flatMap_cons, List.nodup_append] at hNdAll
    have hNdG : (Pure.userAllocIds g).Nodup := hNdAll.2.1.1
    unfold Pure.groupAllocHit
    have hSet : g.slots.set idx (.userAlloc aid req offUnits) = g.slots := by
      have h1 : g.slots[idx]'hidx = .userAlloc aid req offUnits := hSl
      rw [← h1]; exact List.set_getElem_self hidx
    rw [← hSet]
    apply Pure.zipIdx_findSome_set_hit _ g.slots idx 0 hidx (.userAlloc aid req offUnits)
    · intro j hj
      simp only [Nat.zero_add]
      have hjLen : j < g.slots.length := by dsimp only [g]; omega
      cases hslJ : g.slots[j]'hjLen with
      | free _ => rfl
      | nestedGroup _ _ _ => rfl
      | userAlloc aid2 r2 o2 =>
        by_cases ha : aid2 == aid
        · have haEq : aid2 = aid := beq_iff_eq.mp ha; subst aid2
          have heq := Pure.nodup_filterMap_unique (a := aid) hNdG hjLen
            hidx (by simp [hslJ]) (by simp [g, hSl])
          omega
        · simp [ha]
    · simp only [Nat.zero_add, beq_self_eq_true, ↓reduceIte, Option.some.injEq]; rfl
  have hNoneBefore : ∀ j (hj : j < gPos), Pure.groupAllocHit (st.groups[j]'(by omega)) aid = none := by
    intro j hj
    cases h : Pure.groupAllocHit (st.groups[j]'(by omega)) aid with
    | none => rfl
    | some bs =>
      exfalso
      have hm1 : aid ∈ Pure.userAllocIds (st.groups[j]'(by omega)) :=
        Pure.groupAllocHit_mem_userAllocIds h
      have hm2 : aid ∈ Pure.userAllocIds g := Pure.groupAllocHit_mem_userAllocIds hHit
      have hSplit : st.groups = st.groups.take gPos ++ g :: st.groups.drop (gPos + 1) := by
        apply List.ext_getElem (by simp; omega)
        intro k hk1 hk2
        have htk : (st.groups.take gPos).length = gPos := by simp; omega
        by_cases hlt : k < gPos
        · rw [List.getElem_append_left (by omega)]; simp
        · by_cases heq : k = gPos
          · subst heq
            rw [List.getElem_append_right (by omega)]
            simp [g, htk]
          · rw [List.getElem_append_right (by omega)]
            have hsub : k - (st.groups.take gPos).length = (k - gPos - 1) + 1 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
            congr 1; omega
      rw [hSplit] at hNdAll
      simp only [List.flatMap_append, List.flatMap_cons, List.nodup_append] at hNdAll
      have hmTk : aid ∈ (st.groups.take gPos).flatMap Pure.userAllocIds := by
        rw [List.mem_flatMap]
        refine ⟨st.groups[j]'(by omega), ?_, hm1⟩
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp; omega, by simp⟩
      exact hNdAll.2.2 aid hmTk aid (List.mem_append_left _ hm2) rfl
  unfold Pure.MallocngState.allocTable
  have hSetG : st.groups.set gPos g = st.groups := List.set_getElem_self hgPos
  rw [← hSetG, Pure.findSome_set_hit (Pure.groupAllocHit · aid) st.groups gPos hgPos g _ hNoneBefore hHit]

private theorem realloc_fallback_b72_wp
    {vg : VaGranularity} {pl : LinkPlacement} {tp ptr : BitVec 64}
    {bs bsTail : List (BitVec 8)}
    {oldReq newReq physAvail slotsAvail maxReq : Nat}
    {st : Pure.MallocngState} {gPos idx oldAid offUnits : Nat}
    {hgPos : gPos < st.groups.length}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {v0 v1 v3 v4 v5 : Val}
    (hInv : Pure.MallocngStateInv st)
    (hPEq : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits))
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hSl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc oldAid oldReq offUnits)
    (hBsLen : bs.length ≤ oldReq)
    (hTailLen : bsTail.length = oldReq - bs.length)
    (hGrow : oldReq ≤ newReq)
    (hPos : 1 ≤ newReq)
    (hMax : newReq ≤ maxReq)
    (hMaxBound : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hPhys : Pure.reallocPhysCost newReq ≤ physAvail)
    (hSlots : Pure.reallocSlotsCost newReq ≤ slotsAvail)
    (hPtrBound : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hCallMalloc : envCtx.calls 7 ccSysv6
      { (mallocOpenResFnSpec x86VmResources vg pl physAvail slotsAvail st
          (AllocatorExtraInv physAvail st) (reallocMallocExtraPost st) 0 maxReq).spec with
        pre := fun args => |==> (mallocOpenResFnSpec x86VmResources vg pl physAvail slotsAvail st
          (AllocatorExtraInv physAvail st) (reallocMallocExtraPost st) 0 maxReq).spec.pre args })
    (hCallMemcpy : ∀ newPtr,
      envCtx.calls 8 ccSysv6 (memcpyUninitFnSpec newPtr ptr .full (bs ++ bsTail)).spec)
    (hCallFree : ∀ st1 gPos1 idx1 off1 phys1 slots1 (hg1 : gPos1 < st1.groups.length),
      envCtx.calls 9 ccSysv6
        { (libcFreeOpenFnSpec vg pl tp phys1 slots1 st1 gPos1 idx1 oldAid oldReq off1 hg1 0).spec with
          pre := fun args => |==> (libcFreeOpenFnSpec vg pl tp phys1 slots1 st1 gPos1 idx1 oldAid oldReq off1 hg1 0).spec.pre args
          post := fun args rets => ⌜rets.length = 1⌝ ∗
            (libcFreeOpenFnSpec vg pl tp phys1 slots1 st1 gPos1 idx1 oldAid oldReq off1 hg1 0).spec.post args rets })
    {Pheap : X86.SepProp}
    (hPheap : Pheap ⊢ |==> MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st) :
    let post := fun rets => |==> (libcReallocGrowOpenFnSpec vg pl tp ptr bs oldReq physAvail slotsAvail st
      gPos idx oldAid offUnits hgPos 80 maxReq).spec.post
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 newReq)] rets
    (X86.ptsTo ptr .full bs ∗
     X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
     Pheap ∗
     AllocatorExtraInv physAvail st ∗
     ErrnoOwn tp) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 72
        [v0, v1, .int .w64 ptr, v3, v4, v5, .int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 (ptr + BitVec.ofNat 64 oldReq)] := by
  intro post
  have hBnds := Pure.realloc_fallback_budget_bounds (oldReq := oldReq) hPhys hSlots
  have hNewLt64 : newReq < 2 ^ 64 := by unfold Pure.MAX_MALLOC_REQ at hMaxBound; omega
  have hOldLt64 : oldReq < 2 ^ 64 := by omega
  have hOldTbl : st.allocTable oldAid = some (Pure.encodeBlockInfo
      { ptr := ptr, reqSize := oldReq, groupId := (st.groups[gPos]'hgPos).groupId,
        slotIdx := idx, offUnits := offUnits,
        sc := (st.groups[gPos]'hgPos).sc, mapPages := (st.groups[gPos]'hgPos).mapPages }) := by
    rw [hPEq]; exact allocTable_of_userAlloc hInv hgPos hidx hSl
  -- Step `call 7 0` (`__libc_malloc_impl(newReq)`)
  wp_erased_enter
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit hCallMalloc
    (F := X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗ ErrnoOwn tp) ?_ ?_
  · change _ ⊢ (_ ∗ _)
    conv =>
      arg 2; arg 1
      simp only [mallocOpenResFnSpec, envGetList, envGet, List.map,
        L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
    refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm :
      _ = ((Pheap ∗ AllocatorExtraInv physAvail st) ∗
           (X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗ ErrnoOwn tp)))) ?_
    refine X86.sepConj_mono_left _ ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hPheap) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    exact X86.pure_sepConj_intro_left ⟨hPos, hMax, hBnds.1, hBnds.2.1⟩ X86.Entails.rfl
  · intro retsM
    rcases retsM with _ | ⟨rm0, _ | _⟩
    · change (_ ∗ _) ⊢ _
      conv => arg 1; simp only [mallocOpenResFnSpec, envGetList, envGet, List.map,
        L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact X86.pure_sepConj_elim_left False.elim
    · cases rm0 with
      | int wm newPtr =>
        cases wm with
        | w64 =>
          change (_ ∗ _) ⊢ _
          conv => arg 1; simp only [mallocOpenResFnSpec, envGetList, envGet, List.map,
            L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
          repeat (rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun _ => ?_)
          rename_i st1 gPos1 idx1 newAid off1 phys1 slots1
          rw [X86.sepConj_assoc, X86.sepConj_assoc]
          refine X86.pure_sepConj_elim_left fun ⟨hg1, hidx1, hNewPEq, hSl1, hNewNz, hNewMod16,
            hNewVa, hNew64, hPhys1Ge, hSlots1Ge⟩ => ?_
          dsimp only [reallocMallocExtraPost]
          -- Pull pure facts from `reallocMallocExtraPost`
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (⌜∃ (hgPos1 : gPos1 < st1.groups.length),
                  st.allocTable newAid = none ∧
                  st1.allocTable = fun k =>
                    if k = newAid then
                      some (Pure.encodeBlockInfo
                        { ptr := newPtr, reqSize := newReq,
                          groupId := (st1.groups[gPos1]'hgPos1).groupId,
                          slotIdx := idx1, offUnits := off1,
                          sc := (st1.groups[gPos1]'hgPos1).sc,
                          mapPages := (st1.groups[gPos1]'hgPos1).mapPages })
                    else st.allocTable k⌝ ∗
                 (X86.ptsToUninit newPtr newReq ∗
                  MallocngHeapInv x86VmResources vg pl phys1 slots1 st1 ∗
                  AllocatorExtraInv phys1 st1 ∗
                  X86.ptsTo ptr .full bs ∗
                  X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
                  ErrnoOwn tp))) ?_
          refine X86.pure_sepConj_elim_left fun ⟨hg1', hFreshAid, hTbl1⟩ => ?_
          have hAidNe : newAid ≠ oldAid := by
            intro heq; subst heq; rw [hOldTbl] at hFreshAid; simp at hFreshAid
          -- Check `newPtr != 0` at end of B72 -> jump to B73
          wp_erased_steps
          wp_erased_term
          have hNewEq0 : ((newPtr &&& newPtr) == 0#64) = false := by
            rw [BitVec.and_self]; exact beq_false_of_ne hNewNz
          simp only [L2.Fact.stepOp, L2.opMapVars, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
            List.length_nil, List.getD, List.getElem?_cons_zero,
            Option.getD_some, ↓reduceDIte, hNewEq0, Bool.false_eq_true, ↓reduceIte]
          -- Enter B73: compute `min(oldReq, newReq) = oldReq`, call `memcpy(newPtr, ptr, oldReq)`
          wp_erased_steps
          have hSub : ptr + BitVec.ofNat 64 oldReq - ptr = BitVec.ofNat 64 oldReq := by bv_omega
          have hNotUlt : (BitVec.ofNat 64 newReq).ult (BitVec.ofNat 64 oldReq) = false := by
            simp only [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hOldLt64, Nat.mod_eq_of_lt hNewLt64]
            exact decide_eq_false (by omega)
          have hFullLen : (bs ++ bsTail).length = oldReq := by simp [hTailLen]; omega
          have hJoinSrc : (X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail) ⊢
              X86.ptsTo ptr .full (bs ++ bsTail) := by
            rw [X86.ptsTo_append (by omega)]; exact X86.Entails.rfl
          have hSplitDst : X86.ptsToUninit newPtr newReq ⊢
              (X86.ptsToUninit newPtr (bs ++ bsTail).length ∗
               X86.ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq)) := by
            rw [hFullLen]
            have h := X86.ptsToUninit_add (addr := newPtr) (n := oldReq) (m := newReq - oldReq) (by omega)
            rw [Nat.add_sub_cancel' hGrow] at h
            rw [← h]; exact X86.Entails.rfl
          refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit (hCallMemcpy newPtr)
            (F := X86.ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq) ∗
                  MallocngHeapInv x86VmResources vg pl phys1 slots1 st1 ∗
                  AllocatorExtraInv phys1 st1 ∗ ErrnoOwn tp) ?_ ?_
          · change _ ⊢ (_ ∗ _)
            conv =>
              arg 2; arg 1
              simp only [memcpyUninitFnSpec, envGetList, envGet, List.map,
                L2.Fact.stepOp, L2.opMapVars, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
                List.length_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
                List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                evalCorePureOp, L2.cmpPredInvert, evalCmpPred, Val.asBool, Val.asInt, Val.ty,
                ↓reduceDIte, W.bits, hSub, hNotUlt, Bool.false_eq_true, ↓reduceIte,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOldLt64]
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ ((X86.ptsToUninit newPtr newReq ∗
                    (X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail)) ∗
                   (MallocngHeapInv x86VmResources vg pl phys1 slots1 st1 ∗
                    AllocatorExtraInv phys1 st1 ∗ ErrnoOwn tp))) ?_
            refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono hSplitDst hJoinSrc)) ?_
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ ((X86.ptsToUninit newPtr (bs ++ bsTail).length ∗ X86.ptsTo ptr .full (bs ++ bsTail)) ∗
                   (X86.ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq) ∗
                    MallocngHeapInv x86VmResources vg pl phys1 slots1 st1 ∗
                    AllocatorExtraInv phys1 st1 ∗ ErrnoOwn tp))) ?_
            refine X86.sepConj_mono_left _
              (X86.pure_sepConj_intro_left ⟨trivial, trivial, hFullLen.symm, by omega, by omega⟩ X86.Entails.rfl)
          · intro retsC
            change (_ ∗ _) ⊢ _
            conv => arg 1; simp only [memcpyUninitFnSpec]
            rw [X86.sepConj_assoc]
            refine X86.pure_sepConj_elim_left fun hRetsC => ?_
            subst hRetsC
            -- Extract `Pure.MallocngStateInv st1` from `MallocngHeapInv` to locate `oldAid` in `st1`
            have hExtractInv1 : MallocngHeapInv x86VmResources vg pl phys1 slots1 st1 ⊢
                ⌜Pure.MallocngStateInv st1⌝ ∗ MallocngHeapInv x86VmResources vg pl phys1 slots1 st1 := by
              unfold MallocngHeapInv
              refine X86.pure_sepConj_elim_left fun h1 => ?_
              exact X86.pure_sepConj_intro_left h1.1 (X86.pure_sepConj_intro_left h1 X86.Entails.rfl)
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (MallocngHeapInv x86VmResources vg pl phys1 slots1 st1 ∗
                   (X86.ptsTo newPtr .full (bs ++ bsTail) ∗
                    X86.ptsTo ptr .full (bs ++ bsTail) ∗
                    X86.ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq) ∗
                    AllocatorExtraInv phys1 st1 ∗ ErrnoOwn tp))) ?_
            refine X86.Entails.trans (X86.sepConj_mono_left _ hExtractInv1) ?_
            rw [X86.sepConj_assoc]
            refine X86.pure_sepConj_elim_left fun hInv1 => ?_
            have hOldTbl1 : st1.allocTable oldAid = some (Pure.encodeBlockInfo
                { ptr := ptr, reqSize := oldReq, groupId := (st.groups[gPos]'hgPos).groupId,
                  slotIdx := idx, offUnits := offUnits,
                  sc := (st.groups[gPos]'hgPos).sc, mapPages := (st.groups[gPos]'hgPos).mapPages }) := by
              rw [hTbl1]; simp [Ne.symm hAidNe, hOldTbl]
            obtain ⟨gPosOld1, idxOld1, hgOld1, hidxOld1, offOld1, _, hSlOld1, hPtrOld1, _⟩ :=
              Pure.lookupUserAlloc hInv1 hOldLt64 hOldTbl1
            -- Call `free(ptr)` (`symId = 9`), updating `ptr ↦ bs ++ bsTail` -> `ptsToUninit ptr oldReq` in `pre`
            wp_erased_steps
            have hOldUninit : X86.ptsTo ptr .full (bs ++ bsTail) ⊢ |==> X86.ptsToUninit ptr oldReq := by
              rw [← hFullLen]; exact X86.ptsTo_to_uninit ptr (bs ++ bsTail)
            refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
              (hCallFree st1 gPosOld1 idxOld1 offOld1 phys1 slots1 hgOld1)
              (F := X86.ptsTo newPtr .full (bs ++ bsTail) ∗
                    X86.ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq) ∗
                    AllocatorExtraInv phys1 st1) ?_ ?_
            · change _ ⊢ (_ ∗ _)
              conv =>
                arg 2; arg 1
                dsimp only
                simp only [libcFreeOpenFnSpec, envGetList, envGet, List.map,
                  L2.Fact.stepOp, L2.opMapVars, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
                  List.length_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
                  List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ ((X86.ptsTo ptr .full (bs ++ bsTail) ∗
                      (MallocngHeapInv x86VmResources vg pl phys1 slots1 st1 ∗ ErrnoOwn tp)) ∗
                     (X86.ptsTo newPtr .full (bs ++ bsTail) ∗
                      X86.ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq) ∗
                      AllocatorExtraInv phys1 st1))) ?_
              refine X86.sepConj_mono_left _ ?_
              refine X86.Entails.trans (X86.sepConj_mono_left _ hOldUninit) ?_
              refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
              exact X86.pure_sepConj_intro_left ⟨hPtrOld1, hidxOld1, hSlOld1⟩ X86.Entails.rfl
            · intro retsF
              change (_ ∗ _) ⊢ _
              conv => arg 1; dsimp only; simp only [libcFreeOpenFnSpec]
              rw [X86.sepConj_assoc]
              refine X86.pure_sepConj_elim_left fun hRetsFLen => ?_
              rcases retsF with _ | ⟨rf0, _ | _⟩ <;> simp at hRetsFLen
              rw [X86.sepExists_sepConj_left]
              refine X86.sepExists_elim fun st2 => ?_
              rw [X86.sepConj_assoc]
              refine X86.pure_sepConj_elim_left
                fun ⟨hTbl2, hMa2, hAvMa2, hAvBrk2, hBrkS2, hPhysSum2⟩ => ?_
              -- Jump to B74 and return `newPtr`
              wp_erased_steps
              change _ ⊢ wpTerm x86V4Arch .erased envCtx 73
                (wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit) post post
                (Term.br 74 [29]) _
              wp_erased_term
              wp_erased_enter
              wp_erased_term
              dsimp only [post, libcReallocGrowOpenFnSpec]
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
              -- Extract `Pure.MallocngStateInv st2` to locate `newAid` in `st2`
              have hExtractInv2 :
                  MallocngHeapInv x86VmResources vg pl (phys1 + Pure.freePhysRefund oldReq) slots1 st2 ⊢
                  ⌜Pure.MallocngStateInv st2⌝ ∗
                  MallocngHeapInv x86VmResources vg pl (phys1 + Pure.freePhysRefund oldReq) slots1 st2 := by
                unfold MallocngHeapInv
                refine X86.pure_sepConj_elim_left fun h2 => ?_
                exact X86.pure_sepConj_intro_left h2.1 (X86.pure_sepConj_intro_left h2 X86.Entails.rfl)
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ (MallocngHeapInv x86VmResources vg pl (phys1 + Pure.freePhysRefund oldReq) slots1 st2 ∗
                     (ErrnoOwn tp ∗ X86.ptsTo newPtr .full (bs ++ bsTail) ∗
                      X86.ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq) ∗
                      AllocatorExtraInv phys1 st1))) ?_
              refine X86.Entails.trans (X86.sepConj_mono_left _ hExtractInv2) ?_
              rw [X86.sepConj_assoc]
              refine X86.pure_sepConj_elim_left fun hInv2 => ?_
              have hNewTbl2 : st2.allocTable newAid = some (Pure.encodeBlockInfo
                  { ptr := newPtr, reqSize := newReq,
                    groupId := (st1.groups[gPos1]'hg1').groupId,
                    slotIdx := idx1, offUnits := off1,
                    sc := (st1.groups[gPos1]'hg1').sc,
                    mapPages := (st1.groups[gPos1]'hg1').mapPages }) := by
                rw [hTbl2]; simp [hAidNe, hTbl1]
              obtain ⟨gPos2, idx2, hg2, hidx2, off2, _, hSl2, hPtr2, _⟩ :=
                Pure.lookupUserAlloc hInv2 hNewLt64 hNewTbl2
              dsimp only at hPtr2
              have hNewTbl2' : st2.allocTable newAid = some (Pure.encodeBlockInfo
                  { ptr := newPtr, reqSize := newReq,
                    groupId := (st2.groups[gPos2]'hg2).groupId,
                    slotIdx := idx2, offUnits := off2,
                    sc := (st2.groups[gPos2]'hg2).sc,
                    mapPages := (st2.groups[gPos2]'hg2).mapPages }) := by
                rw [hPtr2]; exact allocTable_of_userAlloc hInv2 hg2 hidx2 hSl2
              -- Split `newPtr ↦ bs ++ bsTail` -> `bs` + `ptsToUninit (newPtr + bs.length) (newReq - bs.length)`
              have hNewPayload :
                  (X86.ptsTo newPtr .full (bs ++ bsTail) ∗
                   X86.ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq)) ⊢
                  |==> (X86.ptsTo newPtr .full bs ∗
                        X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length)) := by
                rw [X86.ptsTo_append (by omega)]
                refine X86.Entails.trans (X86.sepConj_mono_left _
                  (X86.sepConj_mono_right _ (X86.ptsTo_to_uninit _ bsTail))) ?_
                rw [X86.sepConj_assoc]
                refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _)) ?_
                refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
                refine X86.sepConj_mono_right _ ?_
                rw [hTailLen]
                have hA : newPtr + BitVec.ofNat 64 bs.length + BitVec.ofNat 64 (oldReq - bs.length) =
                    newPtr + BitVec.ofNat 64 oldReq := by
                  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hBsLen]
                have hJoinU := X86.ptsToUninit_add (addr := newPtr + BitVec.ofNat 64 bs.length)
                  (n := oldReq - bs.length) (m := newReq - oldReq) (by omega)
                rw [hA] at hJoinU
                rw [← hJoinU]
                have hSub : oldReq - bs.length + (newReq - oldReq) = newReq - bs.length := by omega
                rw [hSub]; exact X86.Entails.rfl
              -- Shrink `MallocngHeapInv` & `AllocatorExtraInv` budgets to `(physOut, slotsOut)`
              let physOut := physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq
              let slotsOut := slotsAvail - Pure.reallocSlotsCost newReq
              have hPhysOutLe : physOut ≤ phys1 + Pure.freePhysRefund oldReq := by
                dsimp only [physOut]; omega
              have hSlotsOutLe : slotsOut ≤ slots1 := by
                dsimp only [slotsOut]; omega
              have hHeapShrink :
                  MallocngHeapInv x86VmResources vg pl (phys1 + Pure.freePhysRefund oldReq) slots1 st2 ⊢
                  MallocngHeapInv x86VmResources vg pl physOut slotsOut st2 := by
                unfold MallocngHeapInv
                refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                  (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))))
                exact slabPool_mono hPhysOutLe hSlotsOutLe
              have hExtra2 : AllocatorExtraInv phys1 st1 ⊢ AllocatorExtraInv physOut st2 := by
                unfold AllocatorExtraInv
                rw [hMa2, hAvMa2, hAvBrk2, hBrkS2]
                refine X86.sepConj_mono_right _ (X86.pure_elim fun ⟨he1, he2, he3⟩ =>
                  X86.pure_intro ⟨by omega, he2, he3⟩)
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ ((X86.ptsTo newPtr .full (bs ++ bsTail) ∗
                      X86.ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq)) ∗
                     MallocngHeapInv x86VmResources vg pl (phys1 + Pure.freePhysRefund oldReq) slots1 st2 ∗
                     AllocatorExtraInv phys1 st1 ∗ ErrnoOwn tp)) ?_
              refine X86.Entails.trans (X86.sepConj_mono hNewPayload
                (X86.sepConj_mono hHeapShrink (X86.sepConj_mono_left _ hExtra2))) ?_
              refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ st2)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ gPos2)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ idx2)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ newAid)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ off2)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ hg2)
              refine X86.pure_sepConj_intro_left
                ⟨hNewNz, hNewMod16, hNewVa, hNew64, hPtr2, ⟨hidx2, hSl2⟩,
                 Or.inr hFreshAid,
                 fun k hko hkn => by rw [hTbl2]; simp [hko, hTbl1, hkn],
                 fun _ => by rw [hTbl2]; simp,
                 hNewTbl2'⟩ ?_
              sep_perm
        | w8 | w16 | w32 =>
          change (_ ∗ _) ⊢ _
          conv => arg 1; simp only [mallocOpenResFnSpec, envGetList, envGet, List.map,
            L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          exact X86.pure_sepConj_elim_left False.elim
      | _ =>
        change (_ ∗ _) ⊢ _
        conv => arg 1; simp only [mallocOpenResFnSpec, envGetList, envGet, List.map,
          L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        exact X86.pure_sepConj_elim_left False.elim
    · change (_ ∗ _) ⊢ _
      conv => arg 1; simp only [mallocOpenResFnSpec, envGetList, envGet, List.map,
        L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact X86.pure_sepConj_elim_left False.elim

/-- Core slack-update kernel for `B32..B36 -> B74`: reclaims `Suf ⊢ |==> (ptsToUninit (p + newReq) rem ∗ Rextra)`
    at the first store (or directly into `hPost0` when `rem = 0`), writes `p[-3]` +
    `activeSlotSuffixSep (p + newReq) slotEnd (availSize - newReq)`, and jumps to `B74`. -/
private theorem realloc_set_size_b32_wp
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {post : List Val → X86.SepProp} {Suf Rextra R : X86.SepProp}
    {p slotEnd : BitVec 64} {idx availSize newReq : Nat} {oldHdr3 : BitVec 8}
    (hIdxLt : idx < 32)
    (hHdrLo : (oldHdr3 &&& 0x1f#8) = BitVec.ofNat 8 idx)
    (hNewLe : newReq ≤ availSize)
    (hAvailLt : availSize < 2 ^ 31)
    (hEndEq : p + BitVec.ofNat 64 availSize = slotEnd)
    (hSufUninit : Suf ⊢ |==> (X86.ptsToUninit (p + BitVec.ofNat 64 newReq) (availSize - newReq) ∗ Rextra))
    (hPost0 : availSize - newReq = 0 →
      (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte idx 0] ∗ Suf ∗ R) ⊢
      post [.int .w64 p])
    (hPostPos : 0 < availSize - newReq →
      (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte idx (availSize - newReq)] ∗
        activeSlotSuffixSep (p + BitVec.ofNat 64 newReq) slotEnd (availSize - newReq) ∗ Rextra ∗ R) ⊢
      post [.int .w64 p]) :
    (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [oldHdr3] ∗ Suf ∗ R) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 32
        [.int .w64 slotEnd, .int .w64 p, .int .w64 (BitVec.ofNat 64 availSize),
         .int .w64 (BitVec.ofNat 64 newReq)] := by
  let rem := availSize - newReq
  have hSub32 : BitVec.truncate 32 (BitVec.ofNat 64 availSize) -
      BitVec.truncate 32 (BitVec.ofNat 64 newReq) = BitVec.ofNat 32 rem := by
    dsimp only [rem]; bv_omega
  have hRemLt31 : rem < 2 ^ 31 := by dsimp only [rem]; omega
  have hZextRem : BitVec.zeroExtend 64 (BitVec.ofNat 32 rem) = BitVec.ofNat 64 rem := by
    dsimp only [rem]; bv_omega
  have hLo8 : BitVec.truncate 8 (BitVec.zeroExtend 32 oldHdr3 &&& 0x1f#32) = BitVec.ofNat 8 idx := by
    have hAll : ∀ b : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 32 b &&& 0x1f#32) = b &&& 0x1f#8 := by
      decide
    rw [hAll, hHdrLo]
  have hModIdx : idx % 32 = idx := Nat.mod_eq_of_lt hIdxLt
  have hTagByte : ∀ (hiVal : BitVec 64) (tag : Nat),
      tag < 8 →
      BitVec.truncate 8 (BitVec.truncate 32 hiVal) = BitVec.ofNat 8 (tag * 32) →
      BitVec.truncate 8 ((BitVec.zeroExtend 32 oldHdr3 &&& 0x1f#32) + BitVec.truncate 32 hiVal) =
        BitVec.ofNat 8 (idx ||| (tag <<< 5)) := by
    intro hiVal tag hTag hHi
    have hAdd : BitVec.truncate 8 ((BitVec.zeroExtend 32 oldHdr3 &&& 0x1f#32) + BitVec.truncate 32 hiVal) =
        BitVec.ofNat 8 idx + BitVec.ofNat 8 (tag * 32) := by
      rw [← hLo8, ← hHi]; bv_omega
    rw [hAdd]
    have hOr : idx ||| (tag <<< 5) = idx + tag * 32 := by
      have hAll : ∀ a : Fin 32, ∀ t : Fin 8, (a.1 ||| (t.1 <<< 5)) = a.1 + t.1 * 32 := by decide
      exact hAll ⟨idx, hIdxLt⟩ ⟨tag, hTag⟩
    rw [hOr, BitVec.ofNat_add]
  -- Helper for B35 (`p[-3] := (p[-3] & 0x1f) + newHi`) -> B74 (`ret p`)
  have hB35 : ∀ (hiVal : BitVec 64) (R' : X86.SepProp),
      BitVec.truncate 8 ((BitVec.zeroExtend 32 oldHdr3 &&& 0x1f#32) + BitVec.truncate 32 hiVal) =
        Pure.ibHdrByte idx rem →
      ((X86.ptsTo (p + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte idx rem] ∗ R') ⊢ post [.int .w64 p]) →
      (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [oldHdr3] ∗ R') ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 35
          [.int .w64 hiVal, .int .w64 p] := by
    intro hiVal R' hByteEq hP
    wp_erased_steps
    rw [hByteEq]
    change _ ⊢ wpTerm x86V4Arch .erased envCtx 35
      (wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit) post post
      (Term.br 74 [11]) _
    wp_erased_term
    wp_erased_enter
    wp_erased_term
    exact hP
  -- Enter B32: check `availSize == newReq`
  wp_erased_steps
  wp_erased_term
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, W.bits, hSub32]
  by_cases hRem0 : rem = 0
  · have hEq0 : (BitVec.truncate 32 (BitVec.ofNat 64 availSize) ==
        BitVec.truncate 32 (BitVec.ofNat 64 newReq)) = true := by
      have : availSize = newReq := by dsimp only [rem] at hRem0; omega
      subst this; simp
    simp only [hEq0, ↓reduceIte]
    refine hB35 0#64 _ ?_ ?_
    · unfold Pure.ibHdrByte Pure.ibHdrTag5; rw [hRem0, hModIdx]; simp only [beq_self_eq_true, ↓reduceIte]
      exact hTagByte 0#64 0 (by omega) rfl
    · rw [show rem = 0 from hRem0]; exact hPost0 hRem0
  · have hRemPos : 0 < availSize - newReq := by dsimp only [rem] at hRem0; omega
    have hPost := hPostPos hRemPos
    have hEq0 : (BitVec.truncate 32 (BitVec.ofNat 64 availSize) ==
        BitVec.truncate 32 (BitVec.ofNat 64 newReq)) = false := by
      apply beq_false_of_ne; intro heq
      have h1 : BitVec.ofNat 32 availSize = BitVec.ofNat 32 newReq := by bv_omega
      have := congrArg BitVec.toNat h1
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega : availSize < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 32)] at this
      dsimp only [rem] at hRem0; omega
    simp only [hEq0, Bool.false_eq_true, ↓reduceIte, hZextRem]
    have hTruncRem : BitVec.truncate 32 (BitVec.ofNat 64 rem) = BitVec.ofNat 32 rem := by
      dsimp only [rem]; bv_omega
    have hSubAddr : slotEnd + BitVec.signExtend 64 (0#32 - BitVec.truncate 32 (BitVec.ofNat 64 rem)) =
        p + BitVec.ofNat 64 newReq := by
      rw [hTruncRem]
      have hNeg : BitVec.signExtend 64 (0#32 - BitVec.ofNat 32 rem) = 0#64 - BitVec.ofNat 64 rem := by
        apply BitVec.eq_of_toInt_eq
        have h1 : (0#32 - BitVec.ofNat 32 rem).toInt = -(rem : Int) := by
          rw [BitVec.toInt_eq_toNat_cond]
          have hTn : (0#32 - BitVec.ofNat 32 rem).toNat = 2 ^ 32 - rem := by
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : rem < 2 ^ 32)]; omega
          rw [hTn]; split <;> omega
        have h2 : (0#64 - BitVec.ofNat 64 rem).toInt = -(rem : Int) := by
          rw [BitVec.toInt_eq_toNat_cond]
          have hTn : (0#64 - BitVec.ofNat 64 rem).toNat = 2 ^ 64 - rem := by
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]; omega
          rw [hTn]; split <;> omega
        have hSe : (BitVec.signExtend 64 (0#32 - BitVec.ofNat 32 rem)).toInt =
            (0#32 - BitVec.ofNat 32 rem).toInt :=
          BitVec.toInt_signExtend_of_le (by omega)
        rw [hSe, h1, h2]
      have hAvEq : availSize = newReq + rem := by dsimp only [rem]; omega
      rw [hNeg, ← hEndEq, hAvEq, BitVec.ofNat_add]
      bv_omega
    by_cases hLe4 : rem ≤ 4
    · -- `1 ≤ rem ≤ 4`: split `ptsToUninit (p + newReq) rem` into 1B + `(rem - 1)B` via `bupd` at first store
      have hSplit1 : X86.ptsToUninit (p + BitVec.ofNat 64 newReq) (availSize - newReq) =
          (X86.ptsToUninit (p + BitVec.ofNat 64 newReq) 1 ∗
           X86.ptsToUninit (p + BitVec.ofNat 64 newReq + 1#64) (rem - 1)) := by
        change X86.ptsToUninit (p + BitVec.ofNat 64 newReq) rem = _
        have h := X86.ptsToUninit_add (addr := p + BitVec.ofNat 64 newReq) (n := 1) (m := rem - 1) (by omega)
        rw [Nat.add_sub_cancel' (by omega : 1 ≤ rem)] at h; exact h
      wp_erased_enter
      repeat wp_erased_pure
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        ↓reduceDIte, W.bits, hSubAddr]
      refine ProofLib.V4.Tactics.wpOps_store_bupd_erased (A := x86V4Arch) (w := .w8)
        (a := p + BitVec.ofNat 64 newReq)
        (F := X86.ptsTo (p + 0xfffffffffffffffd#64) .full [oldHdr3] ∗
              X86.ptsToUninit (p + BitVec.ofNat 64 newReq + 1#64) (rem - 1) ∗ Rextra ∗ R) ?_ ?_ ?_
      · simp [envGet, List.getD, Val.as64]
      · refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hSufUninit)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _)) ?_
        refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
        rw [hSplit1]; change _ ⊢ (X86.ptsToUninit _ 1 ∗ _); sep_perm
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
        ProofLib.V4.Tactics.val_encodeLE_w8]
      wp_erased_steps
      wp_erased_term
      have hSle : (BitVec.ofNat 32 rem).sle 4#32 = true := by
        have h1 : (BitVec.ofNat 32 rem).toInt = (rem : Int) := by
          rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 32)]
          intro h; omega
        simp [BitVec.sle, h1]; omega
      have h4 : BitVec.truncate 32 4#64 = 4#32 := rfl
      simp only [hTruncRem, h4, hSle, ↓reduceIte]
      -- B36 (`rem << 5`) -> B35
      wp_erased_steps
      wp_erased_term
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        ↓reduceDIte, W.bits, hTruncRem]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [oldHdr3] ∗
             (X86.ptsTo (p + BitVec.ofNat 64 newReq) .full [0#8] ∗
              X86.ptsToUninit (p + BitVec.ofNat 64 newReq + 1#64) (rem - 1) ∗ Rextra ∗ R))) ?_
      refine hB35 (BitVec.zeroExtend 64 (BitVec.ofNat 32 rem <<< 5#32)) _ ?_ ?_
      · unfold Pure.ibHdrByte Pure.ibHdrTag5
        have hne0 : (rem == 0) = false := beq_false_of_ne hRem0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte, hLe4, hModIdx]
        refine hTagByte _ rem (by omega) ?_
        have hAll : ∀ r : Fin 5, BitVec.truncate 8 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.ofNat 32 r.1 <<< 5#32))) = BitVec.ofNat 8 (r.1 * 32) := by
          decide
        exact hAll ⟨rem, by omega⟩
      · have hSuf : activeSlotSuffixSep (p + BitVec.ofNat 64 newReq) slotEnd (availSize - newReq) =
            (X86.ptsToU8 (p + BitVec.ofNat 64 newReq) .full 0#8 ∗
             X86.ptsToUninit (p + BitVec.ofNat 64 newReq + 1#64) (rem - 1)) := by
          change activeSlotSuffixSep (p + BitVec.ofNat 64 newReq) slotEnd rem = _
          unfold activeSlotSuffixSep
          have hne0 : (rem == 0) = false := beq_false_of_ne hRem0
          simp [hne0, hLe4]
        rw [hSuf] at hPost; unfold X86.ptsToU8 at hPost
        exact X86.Entails.trans (by sep_perm) hPost
    · -- `5 ≤ rem`: split `rem = 5` vs `rem ≥ 6`, B33 -> B34 (`slotEnd - 4`, `slotEnd - 5`) -> B35
      have hGe5 : 5 ≤ rem := by omega
      have hSle : (BitVec.ofNat 32 rem).sle 4#32 = false := by
        have h1 : (BitVec.ofNat 32 rem).toInt = (rem : Int) := by
          rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 32)]
          intro h; omega
        simp [BitVec.sle, h1]; omega
      by_cases hEq5 : rem = 5
      · have hEnd5 : p + BitVec.ofNat 64 newReq + BitVec.ofNat 64 5 = slotEnd := by
          have hAvEq : availSize = newReq + 5 := by dsimp only [rem] at hEq5; omega
          rw [← hEndEq, hAvEq, BitVec.ofNat_add, BitVec.add_assoc]
        have hS5 := enframe_split_suffix_eq5 (p + BitVec.ofNat 64 newReq) slotEnd hEnd5
        have hP5 : slotEnd + 0xfffffffffffffffb#64 = p + BitVec.ofNat 64 newReq := by
          rw [← hEnd5]; bv_omega
        wp_erased_enter
        repeat wp_erased_pure
        simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ↓reduceDIte, W.bits, hSubAddr, ← hP5]
        refine ProofLib.V4.Tactics.wpOps_store_bupd_erased (A := x86V4Arch) (w := .w8)
          (a := slotEnd + 0xfffffffffffffffb#64)
          (F := X86.ptsToUninit (slotEnd + 0xfffffffffffffffc#64) 4 ∗
                X86.ptsTo (p + 0xfffffffffffffffd#64) .full [oldHdr3] ∗ Rextra ∗ R) ?_ ?_ ?_
        · simp [envGet, List.getD, Val.as64]
        · refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hSufUninit)) ?_
          refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _)) ?_
          refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
          rw [show availSize - newReq = 5 from hEq5, hS5]; change _ ⊢ (X86.ptsToUninit _ 1 ∗ _); sep_perm
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
          ProofLib.V4.Tactics.val_encodeLE_w8]
        wp_erased_steps
        wp_erased_term
        have h4 : BitVec.truncate 32 4#64 = 4#32 := rfl
        simp only [hTruncRem, h4, hSle, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsToUninit (slotEnd + 0xfffffffffffffffc#64) 4 ∗
               (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
                X86.ptsTo (p + 0xfffffffffffffffd#64) .full [oldHdr3] ∗ Rextra ∗ R))) ?_
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w32)
          (a := slotEnd + 0xfffffffffffffffc#64) ?_ ?_
        · simp [envGet, List.getD, Val.as64]
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
          ProofLib.V4.Tactics.val_encodeLE_w32, hTruncRem]
        wp_erased_steps
        wp_erased_term
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [oldHdr3] ∗
               ((X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
                 X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 rem))) ∗
                Rextra ∗ R))) ?_
        refine hB35 0x00000000ffffffa0#64 _ ?_ ?_
        · unfold Pure.ibHdrByte Pure.ibHdrTag5
          have hne0 : (rem == 0) = false := beq_false_of_ne hRem0
          simp only [hne0, Bool.false_eq_true, ↓reduceIte, hLe4, hModIdx]
          exact hTagByte 0x00000000ffffffa0#64 5 (by omega) (by decide)
        · rw [enframe_pack_footer5]
          have hSuf5 : activeSlotSuffixSep (p + BitVec.ofNat 64 newReq) slotEnd (availSize - newReq) =
              X86.ptsTo (slotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 rem)) := by
            change activeSlotSuffixSep (p + BitVec.ofNat 64 newReq) slotEnd rem = _
            unfold activeSlotSuffixSep; rw [hEq5]; rfl
          rw [hSuf5] at hPost; exact hPost
      · have hGe6 : 6 ≤ rem := by omega
        have hEndRem : p + BitVec.ofNat 64 newReq + BitVec.ofNat 64 rem = slotEnd := by
          have hAvEq : availSize = newReq + rem := by dsimp only [rem]; omega
          rw [← hEndEq, hAvEq, BitVec.ofNat_add, BitVec.add_assoc]
        have hS6 := enframe_split_suffix_ge6 (p + BitVec.ofNat 64 newReq) slotEnd rem hGe6 hEndRem (by omega)
        wp_erased_enter
        repeat wp_erased_pure
        simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ↓reduceDIte, W.bits, hSubAddr]
        refine ProofLib.V4.Tactics.wpOps_store_bupd_erased (A := x86V4Arch) (w := .w8)
          (a := p + BitVec.ofNat 64 newReq)
          (F := X86.ptsToUninit (p + BitVec.ofNat 64 newReq + 1#64) (rem - 6) ∗
                X86.ptsToUninit (slotEnd + 0xfffffffffffffffb#64) 1 ∗
                X86.ptsToUninit (slotEnd + 0xfffffffffffffffc#64) 4 ∗
                X86.ptsTo (p + 0xfffffffffffffffd#64) .full [oldHdr3] ∗ Rextra ∗ R) ?_ ?_ ?_
        · simp [envGet, List.getD, Val.as64]
        · refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hSufUninit)) ?_
          refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _)) ?_
          refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
          change (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [oldHdr3] ∗
            (X86.ptsToUninit (p + BitVec.ofNat 64 newReq) rem ∗ Rextra) ∗ R) ⊢ _
          rw [hS6]; change _ ⊢ (X86.ptsToUninit _ 1 ∗ _); sep_perm
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
          ProofLib.V4.Tactics.val_encodeLE_w8]
        wp_erased_steps
        wp_erased_term
        have h4 : BitVec.truncate 32 4#64 = 4#32 := rfl
        simp only [hTruncRem, h4, hSle, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsToUninit (slotEnd + 0xfffffffffffffffc#64) 4 ∗
               (X86.ptsToUninit (slotEnd + 0xfffffffffffffffb#64) 1 ∗
                X86.ptsTo (p + BitVec.ofNat 64 newReq) .full [0#8] ∗
                X86.ptsToUninit (p + BitVec.ofNat 64 newReq + 1#64) (rem - 6) ∗
                X86.ptsTo (p + 0xfffffffffffffffd#64) .full [oldHdr3] ∗ Rextra ∗ R))) ?_
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w32)
          (a := slotEnd + 0xfffffffffffffffc#64) ?_ ?_
        · simp [envGet, List.getD, Val.as64]
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
          ProofLib.V4.Tactics.val_encodeLE_w32, hTruncRem]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsToUninit (slotEnd + 0xfffffffffffffffb#64) 1 ∗
               (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 rem)) ∗
                X86.ptsTo (p + BitVec.ofNat 64 newReq) .full [0#8] ∗
                X86.ptsToUninit (p + BitVec.ofNat 64 newReq + 1#64) (rem - 6) ∗
                X86.ptsTo (p + 0xfffffffffffffffd#64) .full [oldHdr3] ∗ Rextra ∗ R))) ?_
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8)
          (a := slotEnd + 0xfffffffffffffffb#64) ?_ ?_
        · simp [envGet, List.getD, Val.as64]
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
          ProofLib.V4.Tactics.val_encodeLE_w8]
        wp_erased_steps
        wp_erased_term
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [oldHdr3] ∗
               (X86.ptsTo (p + BitVec.ofNat 64 newReq) .full [0#8] ∗
                X86.ptsToUninit (p + BitVec.ofNat 64 newReq + 1#64) (rem - 6) ∗
                (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
                 X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 rem))) ∗
                Rextra ∗ R))) ?_
        refine hB35 0x00000000ffffffa0#64 _ ?_ ?_
        · unfold Pure.ibHdrByte Pure.ibHdrTag5
          have hne0 : (rem == 0) = false := beq_false_of_ne hRem0
          simp only [hne0, Bool.false_eq_true, ↓reduceIte, hLe4, hModIdx]
          exact hTagByte 0x00000000ffffffa0#64 5 (by omega) (by decide)
        · rw [enframe_pack_footer5]
          have hSuf6 : activeSlotSuffixSep (p + BitVec.ofNat 64 newReq) slotEnd (availSize - newReq) =
              (X86.ptsToU8 (p + BitVec.ofNat 64 newReq) .full 0#8 ∗
               X86.ptsToUninit (p + BitVec.ofNat 64 newReq + 1#64) (rem - 6) ∗
               X86.ptsTo (slotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 rem))) := by
            change activeSlotSuffixSep (p + BitVec.ofNat 64 newReq) slotEnd rem = _
            unfold activeSlotSuffixSep
            have hne0 : (rem == 0) = false := beq_false_of_ne hRem0
            have hne5 : (rem == 5) = false := beq_false_of_ne hEq5
            simp [hne0, hLe4, hne5]
          rw [hSuf6] at hPost; unfold X86.ptsToU8 at hPost
          exact X86.Entails.trans (by sep_perm) hPost

/-- Split `activeSlotPrefixSep` into `ptsTo (p - 3) .full [ibHdrByte idx rem]` and the remaining prefix
    (which is independent of `rem`). -/
private theorem activeSlotPrefixSep_split_hdr3 (slot : BitVec 64) (idx rem baseOffUnits offUnits : Nat) :
    let p := slot + BitVec.ofNat 64 (Pure.UNIT * offUnits)
    let offset16 := baseOffUnits + offUnits
    activeSlotPrefixSep slot idx rem baseOffUnits offUnits =
      (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte idx rem] ∗
       (X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
        X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offset16)) ∗
        if offUnits == 0 then X86.emp
        else X86.ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
             X86.ptsToUninit slot (Pure.UNIT * offUnits - 4))) := by
  intro p offset16
  unfold activeSlotPrefixSep
  have hPack := enframe_pack_ibHeader p idx rem offset16
  by_cases h0 : offUnits = 0
  · subst h0
    have hp : p = slot := by simp [p]
    simp only [beq_self_eq_true, ↓reduceIte, X86.sepConj_emp]
    rw [← hp, ← hPack]; sep_perm
  · have hne : (offUnits == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [← hPack]; sep_perm

private theorem groupAt_set_slot_realloc (vg : VaGranularity) (g : Pure.GroupDesc)
    (idx : Nat) (hidx : idx < g.slots.length) (sl' : Pure.SlotStatus) :
    GroupAt x86VmResources vg { g with slots := g.slots.set idx sl' } =
      (SlotAt g idx sl' ∗
       (X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
        GroupActiveIdxAt g ∗
        X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
        sepList (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1)
          (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1)) ∗
        if 0 < g.mapPages then
          let used := 13 + (g.lastIdx + 1) * g.stride
          X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 used) (g.mapPages * 4096 - used) ∗
          x86VmResources.anonRange g.groupAddr (g.mapPages * 4096) ∗
          X86.vmaTokenAt vg g.groupAddr (g.mapPages * 4096)
        else if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
          let used := 13 + (g.lastIdx + 1) * g.stride
          X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 used) (g.nestedBytes - used)
        else X86.emp)) := by
  unfold GroupAt x86VmResources
  have hlen : idx < (g.slots.set idx sl').zipIdx.length := by simp [hidx]
  rw [sepList_extract _ (g.slots.set idx sl').zipIdx idx hlen]
  have hget : (g.slots.set idx sl').zipIdx[idx]'hlen = (sl', idx) := by simp [List.getElem_zipIdx]
  rw [hget]
  have htk : (g.slots.set idx sl').zipIdx.take idx = g.slots.zipIdx.take idx := by
    apply List.ext_getElem (by simp)
    intro k hk1 _
    have hkg : k < idx := by simp at hk1; omega
    simp [List.getElem_take, List.getElem_zipIdx, List.getElem_set_ne (Nat.ne_of_gt hkg)]
  have hdr : (g.slots.set idx sl').zipIdx.drop (idx + 1) = g.slots.zipIdx.drop (idx + 1) := by
    apply List.ext_getElem (by simp)
    intro k hk1 _
    have hkg : idx ≠ idx + 1 + k := by omega
    simp [List.getElem_drop, List.getElem_zipIdx, List.getElem_set_ne hkg]
  have hfn : (fun p : Pure.SlotStatus × Nat => SlotAt { g with slots := g.slots.set idx sl' } p.2 p.1) =
      (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1) := rfl
  have hSl : SlotAt { g with slots := g.slots.set idx sl' } idx sl' = SlotAt g idx sl' := rfl
  have hEnd : ({ g with slots := g.slots.set idx sl' } : Pure.GroupDesc).slotEndAddr g.lastIdx =
      g.slotEndAddr g.lastIdx := rfl
  have hStr : ({ g with slots := g.slots.set idx sl' } : Pure.GroupDesc).stride = g.stride := rfl
  rw [htk, hdr, hfn, hSl, hEnd, hStr]; dsimp only; sep_perm

private theorem allocCtx_inPlaceResize_eq (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (gPos idx aid newReq offUnits : Nat) (hgPos : gPos < st.groups.length) :
    AllocCtx ctxAddr (Pure.inPlaceResizeState st gPos idx aid newReq offUnits) =
      AllocCtx ctxAddr st := by
  let g := st.groups[gPos]'hgPos
  have hSt : Pure.inPlaceResizeState st gPos idx aid newReq offUnits =
      { st with groups := st.groups.set gPos { g with slots := g.slots.set idx (.userAlloc aid newReq offUnits) } } := by
    simp [Pure.inPlaceResizeState, hgPos, g]
  rw [hSt]
  have hHead : ∀ sc,
      activeRingHead { st with groups := st.groups.set gPos { g with slots := g.slots.set idx (.userAlloc aid newReq offUnits) } } sc =
      activeRingHead st sc := by
    intro sc; unfold activeRingHead; dsimp only
    cases (st.activeRings.getD sc []).head? with
    | none => rfl
    | some gid =>
      have hFind : ∀ (l : List Pure.GroupDesc) (k : Nat) (g0 : Pure.GroupDesc),
          l[k]? = some g0 →
          ((l.set k { g0 with slots := g0.slots.set idx (.userAlloc aid newReq offUnits) }).find?
            (fun (x : Pure.GroupDesc) => x.groupId == gid)).map (·.metaAddr) =
          (l.find? (fun (x : Pure.GroupDesc) => x.groupId == gid)).map (·.metaAddr) := by
        intro l; induction l with
        | nil => intro k _ hk; simp at hk
        | cons hd tl ih =>
          intro k g0 hk
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
            simp only [List.set_cons_zero, List.find?_cons]
            cases hd.groupId == gid <;> rfl
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hk
            simp only [List.set_cons_succ, List.find?_cons]
            cases hd.groupId == gid
            · exact ih k' g0 hk
            · rfl
      have hF := hFind st.groups gPos g (List.getElem?_eq_getElem hgPos)
      simp only [] at hF ⊢
      cases h1 : ((st.groups.set gPos { g with slots := g.slots.set idx (.userAlloc aid newReq offUnits) }).find?
          (fun x => x.groupId == gid)) with
      | none =>
        cases h2 : (st.groups.find? (fun x => x.groupId == gid)) with
        | none => rfl
        | some gx => simp [h1, h2] at hF
      | some gx1 =>
        cases h2 : (st.groups.find? (fun x => x.groupId == gid)) with
        | none => simp [h1, h2] at hF
        | some gx2 =>
          simp only [h1, h2, Option.map_some, Option.some.injEq] at hF
          simp [hF]
  have hMap :
      List.map (activeRingHead { st with groups := st.groups.set gPos { g with slots := g.slots.set idx (.userAlloc aid newReq offUnits) } }) (List.range 48) =
      List.map (activeRingHead st) (List.range 48) :=
    List.map_congr_left fun sc _ => hHead sc
  unfold AllocCtx freeMetaHead Pure.NUM_SIZE_CLASSES; dsimp only; rw [hMap]

/-- Full in-place resize block proof `B32..B36 -> B74` for slotted groups (`g.sc < 48`),
    producing `|==> libcReallocGrowOpenFnSpec.post`. -/
private theorem realloc_inPlace_b32_wp
    {vg : VaGranularity} {pl : LinkPlacement} {tp ptr : BitVec 64}
    {bs bsTail : List (BitVec 8)}
    {oldReq newReq physAvail slotsAvail : Nat}
    {st : Pure.MallocngState} {gPos idx oldAid offUnits : Nat}
    {hgPos : gPos < st.groups.length}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {postRes : List Val → X86.SepProp}
    (hInv : Pure.MallocngStateInv st) (hVa : X86VaBounds st)
    (hPEq : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits))
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hSl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc oldAid oldReq offUnits)
    (hSc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hBsLen : bs.length ≤ oldReq)
    (hTailLen : bsTail.length = oldReq - bs.length)
    (hGrow : oldReq ≤ newReq)
    (hNewLtThr : newReq < Pure.MMAP_THRESHOLD)
    (hNewFit : 16 * offUnits + newReq + 4 ≤ (st.groups[gPos]'hgPos).stride)
    (hPost :
      let st' := Pure.inPlaceResizeState st gPos idx oldAid newReq offUnits
      ∀ (hgPos' : gPos < st'.groups.length),
        Pure.MallocngStateInv st' →
        X86VaBounds st' →
        ptr ≠ 0#64 →
        ptr.toNat % 16 = 0 →
        ptr.toNat + newReq ≤ X86_USER_VA_LIMIT.toNat →
        ptr.toNat + newReq ≤ 2 ^ 64 →
        ptr = (st'.groups[gPos]'hgPos').slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) →
        ∀ (hIdx' : idx < (st'.groups[gPos]'hgPos').slots.length),
          (st'.groups[gPos]'hgPos').slots[idx]'hIdx' = .userAlloc oldAid newReq offUnits →
          (st'.allocTable = fun k =>
            if k = oldAid then
              some (Pure.encodeBlockInfo
                { ptr := ptr, reqSize := newReq,
                  groupId := (st'.groups[gPos]'hgPos').groupId,
                  slotIdx := idx, offUnits := offUnits,
                  sc := (st'.groups[gPos]'hgPos').sc,
                  mapPages := (st'.groups[gPos]'hgPos').mapPages })
            else st.allocTable k) →
          (X86.ptsTo ptr .full bs ∗
           X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
           MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st' ∗
           AllocatorExtraInv physAvail st' ∗
           ErrnoOwn tp) ⊢ |==> postRes [.int .w64 ptr]) :
    let g := st.groups[gPos]'hgPos
    let availSize := (g.stride - Pure.IB) - Pure.UNIT * offUnits
    let post := fun rets => |==> postRes rets
    (X86.ptsTo ptr .full bs ∗
     X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
     MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
     AllocatorExtraInv physAvail st ∗
     ErrnoOwn tp) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 32
        [.int .w64 (g.slotEndAddr idx), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 availSize),
         .int .w64 (BitVec.ofNat 64 newReq)] := by
  intro g availSize post
  have hgw := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  have hStrLt31 : g.stride < 2 ^ 31 := hInv.stride_lt_2pow31 g (List.getElem_mem hgPos) hSc48
  have hLast32 : g.lastIdx < 32 := hgw.2.2.2.2.2.1
  have hSlLen : g.slots.length = g.lastIdx + 1 := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hIdxLt : idx < 32 := by change idx < g.slots.length at hidx; omega
  have hNewFit' : 16 * offUnits + newReq + 4 ≤ g.stride := hNewFit
  have hOldRem : (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq) = availSize - oldReq := by
    dsimp only [availSize, Pure.IB, Pure.UNIT]; omega
  have hNewRem : (g.stride - Pure.IB) - (Pure.UNIT * offUnits + newReq) = availSize - newReq := by
    dsimp only [availSize, Pure.IB, Pure.UNIT]; omega
  have hEndEq : ptr + BitVec.ofNat 64 availSize = g.slotEndAddr idx := by
    rw [hPEq]; unfold Pure.GroupDesc.slotEndAddr Pure.GroupDesc.slotAddr Pure.UNIT
    dsimp only [g, availSize, Pure.UNIT, Pure.IB]
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 1; apply congrArg (BitVec.ofNat 64); rw [Nat.add_mul, Nat.one_mul]; omega
  have hOldEndEq : ptr + BitVec.ofNat 64 oldReq + BitVec.ofNat 64 (availSize - oldReq) = g.slotEndAddr idx := by
    rw [← hEndEq, BitVec.add_assoc, ← BitVec.ofNat_add,
        Nat.add_sub_cancel' (by dsimp only [availSize, Pure.IB, Pure.UNIT]; omega)]
  -- Extract `g` from `sepList (GroupAt ...) st.groups` and `SlotAt g idx`
  let st' := Pure.inPlaceResizeState st gPos idx oldAid newReq offUnits
  let g' : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc oldAid newReq offUnits) }
  have hGrps' : st'.groups = st.groups.set gPos g' := by
    simp [st', g', Pure.inPlaceResizeState, hgPos, g]
  have hPure := Pure.inPlaceResize_inv hInv hgPos hidx hSl hSc48 hNewLtThr hNewFit
  have hVa' : X86VaBounds st' := inPlaceResize_vaBounds hVa hgPos
  have hNewLt64 : newReq < 2 ^ 64 := by unfold Pure.MMAP_THRESHOLD at hNewLtThr; omega
  -- Helper to pack final postcondition given `ibHdrByte idx (availSize - newReq)` + new `activeSlotSuffixSep` + `ptsToUninit (ptr + oldReq) (newReq - oldReq)`
  have hSufSplit :
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) (availSize - oldReq) ⊢
      |==> (X86.ptsToUninit (ptr + BitVec.ofNat 64 newReq) (availSize - newReq) ∗
            X86.ptsToUninit (ptr + BitVec.ofNat 64 oldReq) (newReq - oldReq)) := by
    refine X86.Entails.trans (activeSlotSuffixSep_to_uninit _ _ _ hOldEndEq
      (by dsimp only [availSize, Pure.IB, Pure.UNIT]; omega))
      (X86.bupd_mono ?_)
    have hSplitU := X86.ptsToUninit_add (addr := ptr + BitVec.ofNat 64 oldReq)
      (n := newReq - oldReq) (m := availSize - newReq) (by dsimp only [availSize, Pure.IB, Pure.UNIT]; omega)
    have hSumU : newReq - oldReq + (availSize - newReq) = availSize - oldReq := by
      dsimp only [availSize, Pure.IB, Pure.UNIT]; omega
    have hAddrU : ptr + BitVec.ofNat 64 oldReq + BitVec.ofNat 64 (newReq - oldReq) =
        ptr + BitVec.ofNat 64 newReq := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hGrow]
    rw [hSumU, hAddrU] at hSplitU
    rw [hSplitU]; exact X86.Entails.of_eq (X86.sepConj_comm _ _)
  have hOldHdrLo : (Pure.ibHdrByte idx (availSize - oldReq) &&& 0x1f#8) = BitVec.ofNat 8 idx := by
    unfold Pure.ibHdrByte
    have hTagLt : Pure.ibHdrTag5 (availSize - oldReq) < 8 := by
      unfold Pure.ibHdrTag5; split <;> (try split) <;> omega
    have hAll : ∀ a : Fin 32, ∀ t : Fin 8, (BitVec.ofNat 8 (a.1 ||| (t.1 <<< 5)) &&& 0x1f#8) = BitVec.ofNat 8 a.1 := by
      decide
    rw [Nat.mod_eq_of_lt hIdxLt]
    exact hAll ⟨idx, hIdxLt⟩ ⟨Pure.ibHdrTag5 (availSize - oldReq), hTagLt⟩
  -- Unfold `MallocngHeapInv` and pull `SlotAt g idx` out of `st.groups`
  unfold MallocngHeapInv
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
         (X86.ptsTo ptr .full bs ∗
          X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
          AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
          X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
          sepList MetaSlot st.groups ∗
          sepList (GroupAt x86VmResources vg) st.groups ∗
          sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
          FreeMetaRingSep st.freeMetaRing ∗
          X86.brkOwn st.brkStart st.brkCur ∗
          SlabPool x86VmResources vg physAvail slotsAvail ∗
          AllocatorExtraInv physAvail st ∗
          ErrnoOwn tp))) ?_
  refine X86.pure_sepConj_elim_left fun _ => ?_
  rw [sepList_extract (GroupAt x86VmResources vg) st.groups gPos hgPos]
  have hSlSelf : g.slots.set idx (.userAlloc oldAid oldReq offUnits) = g.slots := by
    have h1 : g.slots[idx]'hidx = .userAlloc oldAid oldReq offUnits := hSl
    rw [← h1]; exact List.set_getElem_self hidx
  have hGeq : g = { g with slots := g.slots.set idx (.userAlloc oldAid oldReq offUnits) } := by
    rw [hSlSelf]
  have hSlotAtOld := groupAt_set_slot_realloc vg g idx hidx (.userAlloc oldAid oldReq offUnits)
  rw [← hGeq] at hSlotAtOld
  change (X86.ptsTo ptr .full bs ∗
    X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
    AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
    X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
    sepList MetaSlot st.groups ∗
    (GroupAt x86VmResources vg g ∗
     sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))) ∗
    sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
    FreeMetaRingSep st.freeMetaRing ∗
    X86.brkOwn st.brkStart st.brkCur ∗
    SlabPool x86VmResources vg physAvail slotsAvail ∗
    AllocatorExtraInv physAvail st ∗
    ErrnoOwn tp) ⊢ _
  rw [hSlotAtOld]
  dsimp only [SlotAt]
  rw [hOldRem, activeSlotPrefixSep_split_hdr3]
  have hPEq' : g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) = ptr := hPEq.symm
  have hEndP : g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits + oldReq) = ptr + BitVec.ofNat 64 oldReq := by
    rw [hPEq, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hPEq', hEndP]
  -- Shared closure helper once we have `ptsTo (ptr - 3) [ibHdrByte idx (availSize - newReq)]`,
  -- `activeSlotSuffixSep (ptr + newReq) (g.slotEndAddr idx) (availSize - newReq)`, and `ptsToUninit (ptr + oldReq) (newReq - oldReq)`
  have hFinish :
      (X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte idx (availSize - newReq)] ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 newReq) (g.slotEndAddr idx) (availSize - newReq) ∗
       X86.ptsToUninit (ptr + BitVec.ofNat 64 oldReq) (newReq - oldReq) ∗
       (X86.ptsTo (ptr + 0xfffffffffffffffc#64) .full [0#8] ∗
        X86.ptsTo (ptr + 0xfffffffffffffffe#64) .full
          (AsmCore.leBytes16 (BitVec.ofNat 16 (idx * (g.stride / 16) + offUnits))) ∗
        (if offUnits == 0 then X86.emp
         else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
              X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4))) ∗
       (X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
        GroupActiveIdxAt g ∗
        X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
        sepList (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1)
          (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1)) ∗
        if 0 < g.mapPages then
          let used := 13 + (g.lastIdx + 1) * g.stride
          X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 used) (g.mapPages * 4096 - used) ∗
          x86VmResources.anonRange g.groupAddr (g.mapPages * 4096) ∗
          X86.vmaTokenAt vg g.groupAddr (g.mapPages * 4096)
        else if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
          let used := 13 + (g.lastIdx + 1) * g.stride
          X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 used) (g.nestedBytes - used)
        else X86.emp) ∗
       X86.ptsTo ptr .full bs ∗
       X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
       X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
       sepList MetaSlot st.groups ∗
       sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
       sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
       FreeMetaRingSep st.freeMetaRing ∗
       X86.brkOwn st.brkStart st.brkCur ∗
       SlabPool x86VmResources vg physAvail slotsAvail ∗
       AllocatorExtraInv physAvail st ∗
       ErrnoOwn tp) ⊢
      post [.int .w64 ptr] := by
    -- Turn `bsTail` -> `ptsToUninit` and merge with `ptsToUninit (ptr + oldReq) (newReq - oldReq)`
    dsimp only [post]
    have hTailU : (X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
        X86.ptsToUninit (ptr + BitVec.ofNat 64 oldReq) (newReq - oldReq)) ⊢
        |==> X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) := by
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit _ bsTail)) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
      rw [hTailLen]
      have hA : ptr + BitVec.ofNat 64 bs.length + BitVec.ofNat 64 (oldReq - bs.length) =
          ptr + BitVec.ofNat 64 oldReq := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hBsLen]
      have hJ := X86.ptsToUninit_add (addr := ptr + BitVec.ofNat 64 bs.length)
        (n := oldReq - bs.length) (m := newReq - oldReq) (by omega)
      rw [hA] at hJ; rw [← hJ, show oldReq - bs.length + (newReq - oldReq) = newReq - bs.length by omega]
      exact X86.Entails.rfl
    have hgPos' : gPos < st'.groups.length := by rw [hGrps']; simp [hgPos]
    have hG'get : st'.groups[gPos]'hgPos' = g' := by simp [hGrps', List.getElem_set_self]
    have hMeta' : sepList MetaSlot st'.groups = sepList MetaSlot st.groups := by
      rw [hGrps', sepList_extract MetaSlot _ gPos (by simp [hgPos]),
          List.getElem_set_self (by simp [hgPos]),
          List.take_set_of_le (Nat.le_refl gPos), List.drop_set_of_lt (Nat.lt_succ_self gPos)]
      conv => rhs; rw [sepList_extract MetaSlot st.groups gPos hgPos]
      rfl
    have hGrpsAt' : sepList (GroupAt x86VmResources vg) st'.groups =
        (GroupAt x86VmResources vg g' ∗
         sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))) := by
      rw [hGrps', sepList_extract (GroupAt x86VmResources vg) _ gPos (by simp [hgPos]),
          List.getElem_set_self (by simp [hgPos]),
          List.take_set_of_le (Nat.le_refl gPos), List.drop_set_of_lt (Nat.lt_succ_self gPos)]
    have hFields' : st'.secret = st.secret ∧ st'.metaAreas = st.metaAreas ∧
        st'.freeMetaRing = st.freeMetaRing ∧ st'.brkStart = st.brkStart ∧ st'.brkCur = st.brkCur := by
      simp [st', Pure.inPlaceResizeState, hgPos]
    have hVaG := hVa.2.1 g (List.getElem_mem hgPos)
    have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hSl
    have hSlotEndBound : g.groupAddr.toNat + 13 + (idx + 1) * g.stride ≤ X86_USER_VA_LIMIT.toNat := by
      have hIdxLe : idx ≤ g.lastIdx := Nat.le_trans hsf.idx_le_act hsf.act_le_last
      have hmul : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride :=
        Nat.mul_le_mul_right g.stride (by omega)
      by_cases hmp : 0 < g.mapPages
      · have h1 := hVaG.2; simp only [hmp, ↓reduceIte] at h1
        have h2 := hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp
        have hpb : g.physBytes = g.mapPages * 4096 := by simp [Pure.GroupDesc.physBytes, Nat.mul_comm]
        rw [hpb] at h1; omega
      · have h1 := hVaG.2; simp only [hmp, ↓reduceIte] at h1
        omega
    have hPtrNat : ptr.toNat = g.groupAddr.toNat + 16 + idx * g.stride + 16 * offUnits := by
      rw [hPEq]; unfold Pure.GroupDesc.slotAddr Pure.UNIT
      have hVaLim : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
      have hmul : idx * g.stride + g.stride = (idx + 1) * g.stride := by rw [Nat.add_mul, Nat.one_mul]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      dsimp only [g] at hSlotEndBound hmul hNewFit' ⊢
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hPtrNz : ptr ≠ 0#64 := by
      intro h0; have := congrArg BitVec.toNat h0; rw [hPtrNat] at this; simp at this
    have hPtrMod16 : ptr.toNat % 16 = 0 := by
      have hGaMod := hgw.2.2.2.2.1
      have hStrMod := hsf.stride_mod16
      have hMulMod : (idx * g.stride) % 16 = 0 := by
        rw [Nat.mul_mod, hStrMod, Nat.mul_zero]
      rw [hPtrNat]; omega
    have hPtrVa : ptr.toNat + newReq ≤ X86_USER_VA_LIMIT.toNat := by
      have hmul : idx * g.stride + g.stride = (idx + 1) * g.stride := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hPtr64 : ptr.toNat + newReq ≤ 2 ^ 64 := by
      have : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
      omega
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
            X86.ptsToUninit (ptr + BitVec.ofNat 64 oldReq) (newReq - oldReq)) ∗
           (X86.ptsTo ptr .full bs ∗
            AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
            X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
            sepList MetaSlot st.groups ∗
            ((X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte idx (availSize - newReq)] ∗
              (X86.ptsTo (ptr + 0xfffffffffffffffc#64) .full [0#8] ∗
               X86.ptsTo (ptr + 0xfffffffffffffffe#64) .full
                 (AsmCore.leBytes16 (BitVec.ofNat 16 (idx * (g.stride / 16) + offUnits))) ∗
               (if offUnits == 0 then X86.emp
                else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                     X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4)))) ∗
             activeSlotSuffixSep (ptr + BitVec.ofNat 64 newReq) (g.slotEndAddr idx) (availSize - newReq) ∗
             (X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
              GroupActiveIdxAt g ∗
              X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
              sepList (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1)
                (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1)) ∗
              if 0 < g.mapPages then
                let used := 13 + (g.lastIdx + 1) * g.stride
                X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
                X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 used) (g.mapPages * 4096 - used) ∗
                x86VmResources.anonRange g.groupAddr (g.mapPages * 4096) ∗
                X86.vmaTokenAt vg g.groupAddr (g.mapPages * 4096)
              else if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
                let used := 13 + (g.lastIdx + 1) * g.stride
                X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
                X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 used) (g.nestedBytes - used)
              else X86.emp)) ∗
            sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
            sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
            FreeMetaRingSep st.freeMetaRing ∗
            X86.brkOwn st.brkStart st.brkCur ∗
            SlabPool x86VmResources vg physAvail slotsAvail ∗
            AllocatorExtraInv physAvail st ∗
            ErrnoOwn tp))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hTailU) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
    refine X86.Entails.trans (X86.bupd_mono ?_) (X86.bupd_idemp _)
    have hTbl' : st'.allocTable = fun k =>
        if k = oldAid then
          some (Pure.encodeBlockInfo
            { ptr := ptr, reqSize := newReq,
              groupId := (st'.groups[gPos]'hgPos').groupId,
              slotIdx := idx, offUnits := offUnits,
              sc := (st'.groups[gPos]'hgPos').sc,
              mapPages := (st'.groups[gPos]'hgPos').mapPages })
        else st.allocTable k := by
      have hPEq16 : (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * offUnits) = ptr := hPEq.symm
      rw [hPure.2.1]; funext k
      by_cases hk : k = oldAid
      · subst hk; simp only [↓reduceIte, hG'get]; simp [g', g, hPEq16]
      · simp [hk]
    have hIdxSt' : idx < (st'.groups[gPos]'hgPos').slots.length := by rw [hG'get]; simp [g']; exact hidx
    have hSlSt' : (st'.groups[gPos]'hgPos').slots[idx]'hIdxSt' = .userAlloc oldAid newReq offUnits := by
      have hS : (st'.groups[gPos]'hgPos').slots = g.slots.set idx (.userAlloc oldAid newReq offUnits) := by
        rw [hG'get]
      simp only [hS, List.getElem_set_self]
    refine X86.Entails.trans ?_
      (hPost hgPos' hPure.1 hVa' hPtrNz hPtrMod16 hPtrVa hPtr64
        (by rw [hG'get]; exact hPEq) hIdxSt' hSlSt' hTbl')
    unfold MallocngHeapInv
    rw [allocCtx_inPlaceResize_eq _ st gPos idx oldAid newReq offUnits hgPos,
        hMeta', hGrpsAt', groupAt_set_slot_realloc vg g idx hidx (.userAlloc oldAid newReq offUnits),
        hFields'.1, hFields'.2.1, hFields'.2.2.1, hFields'.2.2.2.1, hFields'.2.2.2.2]
    dsimp only [SlotAt]
    rw [hNewRem, activeSlotPrefixSep_split_hdr3, hPEq',
        show g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits + newReq) = ptr + BitVec.ofNat 64 newReq by
          rw [hPEq, BitVec.add_assoc, ← BitVec.ofNat_add]]
    refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono (X86.pure_sepConj_intro_left ⟨hPure.1, hVa'⟩ X86.Entails.rfl)
        (X86.sepConj_mono_left _ (inPlaceResize_allocatorExtraInv hgPos (Nat.le_refl _))))))
    sep_perm
  -- Invoke `realloc_set_size_b32_wp`
  refine X86.Entails.trans (by sep_perm)
    (realloc_set_size_b32_wp (p := ptr) (slotEnd := g.slotEndAddr idx) (idx := idx)
      (availSize := availSize) (newReq := newReq) (oldHdr3 := Pure.ibHdrByte idx (availSize - oldReq))
      (Suf := activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) (availSize - oldReq))
      (Rextra := X86.ptsToUninit (ptr + BitVec.ofNat 64 oldReq) (newReq - oldReq))
      hIdxLt hOldHdrLo (by dsimp only [availSize, Pure.IB, Pure.UNIT]; omega)
      (by dsimp only [availSize]; omega) hEndEq hSufSplit ?_ ?_)
  · intro hRem0
    have hSuf0 : activeSlotSuffixSep (ptr + BitVec.ofNat 64 newReq) (g.slotEndAddr idx) (availSize - newReq) = X86.emp := by
      unfold activeSlotSuffixSep; rw [hRem0]; rfl
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hSufSplit)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _)) ?_
    refine X86.Entails.trans (X86.bupd_frame_l _ _) ?_
    refine X86.Entails.trans (X86.bupd_mono ?_) (X86.bupd_idemp _)
    have hU0 : X86.ptsToUninit (ptr + BitVec.ofNat 64 newReq) (availSize - newReq) = X86.emp := by
      rw [hRem0]; exact X86.ptsToUninit_zero _
    rw [hU0]
    refine X86.Entails.trans ?_ hFinish
    rw [hSuf0, hRem0]; simp only [X86.emp_sepConj]; sep_perm
  · intro _
    exact X86.Entails.trans (by sep_perm) hFinish


private theorem fnSpecAt_weaken_pre_same {runCfg : X86.RunCfg} {addr : BitVec 64} {ctx : X86.SepProp}
    {s1 s2 : FnSpec} (hOk : FnSpecAt runCfg addr ctx s1)
    (hCc : s1.cc = s2.cc) (hSpecCc : s1.spec.cc = s2.spec.cc)
    (hSn : s1.stackNeed = s2.stackNeed) (hLm : s1.lm = s2.lm) (hTls : s1.tls = s2.tls)
    (hPost : s1.spec.post = s2.spec.post)
    (hPre : ∀ args, s2.spec.pre args ⊢ s1.spec.pre args) : FnSpecAt runCfg addr ctx s2 := by
  have hEq : s1.withPrePost s2.spec.pre s1.spec.post s1.stackNeed = s2 := by
    cases s1 with | mk cc1 sp1 sn1 lm1 tls1 =>
    cases s2 with | mk cc2 sp2 sn2 lm2 tls2 =>
    cases sp1; cases sp2; simp only [FnSpec.withPrePost] at *; subst_vars; rfl
  rw [← hEq]
  exact FnSpec.weaken (Nat.le_refl _) hPre (fun _ _ => X86.Entails.rfl) hOk

private def libcReallocSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  if s = 3 then pl.symAddr "__libc_malloc_impl"
  else if s = 4 then pl.symAddr "___errno_location"
  else if s = 5 then pl.symAddr "__mremap"
  else if s = 7 then pl.symAddr "__libc_malloc_impl"
  else if s = 8 then pl.symAddr "memcpy"
  else if s = 9 then pl.symAddr "__libc_free"
  else match libc_reallocCert.dataRefs.find? (fun d => d.symId == s) with
    | some d => pl.targetBase d.target + BitVec.ofInt 64 d.effAddend
    | none => 0#64

private theorem libcReallocSymAddr_1 {pl : LinkPlacement} (hPl : MallocngX86Placement pl) :
    libcReallocSymAddr pl 1 = pl.atomAddr malloc_contextAtomId := by
  have hfind : (libc_reallocCert.dataRefs.find? (fun d => d.symId == 1)).map (fun d => (d.target, d.effAddend)) =
      some (.sym "__malloc_context" false, 0) := by decide
  dsimp only [libcReallocSymAddr]
  simp only [show (1 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 4 by decide, show (1 : Nat) ≠ 5 by decide,
    show (1 : Nat) ≠ 7 by decide, show (1 : Nat) ≠ 8 by decide, show (1 : Nat) ≠ 9 by decide, ↓reduceIte]
  cases hf : libc_reallocCert.dataRefs.find? (fun d => d.symId == 1) with
  | none => simp [hf] at hfind
  | some d =>
    simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfind
    dsimp only; rcases hfind with ⟨ht, ha⟩; rw [ht, ha]
    simp [X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_context]

private theorem libcReallocSymAddr_2 {pl : LinkPlacement} (hPl : MallocngX86Placement pl) :
    libcReallocSymAddr pl 2 = pl.atomAddr malloc_size_classesAtomId := by
  have hfind : (libc_reallocCert.dataRefs.find? (fun d => d.symId == 2)).map (fun d => (d.target, d.effAddend)) =
      some (.sym "__malloc_size_classes" false, 0) := by decide
  dsimp only [libcReallocSymAddr]
  simp only [show (2 : Nat) ≠ 3 by decide, show (2 : Nat) ≠ 4 by decide, show (2 : Nat) ≠ 5 by decide,
    show (2 : Nat) ≠ 7 by decide, show (2 : Nat) ≠ 8 by decide, show (2 : Nat) ≠ 9 by decide, ↓reduceIte]
  cases hf : libc_reallocCert.dataRefs.find? (fun d => d.symId == 2) with
  | none => simp [hf] at hfind
  | some d =>
    simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfind
    dsimp only; rcases hfind with ⟨ht, ha⟩; rw [ht, ha]
    simp [X86.ObjLink.LinkPlacement.targetBase, hPl.sym_size_classes]

private theorem libcReallocSymAddr_6 (pl : LinkPlacement) :
    libcReallocSymAddr pl 6 = pl.atomAddr debruijn32_3475AtomId := by
  have hfind : (libc_reallocCert.dataRefs.find? (fun d => d.symId == 6)).map (fun d => (d.target, d.effAddend)) =
      some (.atom { unit := "mallocng_realloc", idx := 4 } 0, 0) := by decide
  dsimp only [libcReallocSymAddr]
  simp only [show (6 : Nat) ≠ 3 by decide, show (6 : Nat) ≠ 4 by decide, show (6 : Nat) ≠ 5 by decide,
    show (6 : Nat) ≠ 7 by decide, show (6 : Nat) ≠ 8 by decide, show (6 : Nat) ≠ 9 by decide, ↓reduceIte]
  cases hf : libc_reallocCert.dataRefs.find? (fun d => d.symId == 6) with
  | none => simp [hf] at hfind
  | some d =>
    simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfind
    dsimp only; rcases hfind with ⟨ht, ha⟩; rw [ht, ha]
    simp [X86.ObjLink.LinkPlacement.targetBase]; rfl

private theorem libcRealloc_lower_of_calls {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {tp : BitVec 64}
    {sn mremapStack mallocStack memcpyStack freeStack : Nat}
    {calls : SymId → CallConvId → V4CallSpec X86.SepProp → Prop}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_realloc", idx := 4 } 0) = false)
    (hMallocDef : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMremapDef : pl.isUndefWeakTarget (.sym "__mremap" false) = false)
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hFreeDef : pl.isUndefWeakTarget (.sym "__libc_free" false) = false)
    (hSn80 : 80 ≤ sn)
    (hSnMremap : mremapStack + 80 ≤ sn)
    (hSnMalloc : mallocStack + 80 ≤ sn)
    (hSnMemcpy : memcpyStack + 80 ≤ sn)
    (hSnFree : freeStack + 80 ≤ sn)
    (hNoTail : ∀ s ccId sp, calls s ccId sp → s ≠ 3)
    (hCalleeSound : ∀ s ccId sp, calls s ccId sp →
      ccId = ccSysv6 ∧
      FnSpecAt runCfg (libcReallocSymAddr pl s) ctx
        { cc := sysv6Cc
          spec := sp
          stackNeed :=
            if s = 5 then mremapStack
            else if s = 7 then mallocStack
            else if s = 8 then memcpyStack
            else if s = 9 then freeStack
            else 0
          lm := .erased
          tls := some tp }) :
    let envCtx : (AllocaId → BitVec 64) → x86V4Arch.EnvCtx := fun _ =>
      { symAddr := libcReallocSymAddr pl, calls := calls, callsInd := fun _ _ _ => False }
    LowerCertTailAlloca runCfg (pl.atomAddr libc_reallocAtomId) ctx envCtx sysv6Cc
      sn .erased (some tp) ({ libc_reallocCert with stackNeed := sn } : X86AtomCert).abPred
      libc_reallocCert.l2Fn := by
  intro envCtx
  let certS : X86AtomCert := { libc_reallocCert with stackNeed := sn }
  let calleeStack : SymId → Nat := fun s =>
    if s = 5 then mremapStack
    else if s = 7 then mallocStack
    else if s = 8 then memcpyStack
    else if s = 9 then freeStack
    else 0
  exact libcReallocCert_lower_mono (calleeStack := calleeStack) hSn80
    { codeLoaded := hCode
      noExtern := hNoExt
      calleeAddrs := fun _ _ c hc => by
        rcases libcReallocCert_callees_mem c hc with
          ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ |
          ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩
        · rw [h1, h2, h4]; exact ⟨hMallocDef, by simp [envCtx, libcReallocSymAddr, X86.ObjLink.LinkPlacement.targetBase]⟩
        · rw [h1, h2, h4]; exact ⟨hErrnoDef, by simp [envCtx, libcReallocSymAddr, X86.ObjLink.LinkPlacement.targetBase]⟩
        · rw [h1, h2, h4]; exact ⟨hMremapDef, by simp [envCtx, libcReallocSymAddr, X86.ObjLink.LinkPlacement.targetBase]⟩
        · rw [h1, h2, h4]; exact ⟨hMallocDef, by simp [envCtx, libcReallocSymAddr, X86.ObjLink.LinkPlacement.targetBase]⟩
        · rw [h1, h2, h4]; exact ⟨hMemcpyDef, by simp [envCtx, libcReallocSymAddr, X86.ObjLink.LinkPlacement.targetBase]⟩
        · rw [h1, h2, h4]; exact ⟨hFreeDef, by simp [envCtx, libcReallocSymAddr, X86.ObjLink.LinkPlacement.targetBase]⟩
      calleeSound := fun _ _ c _ _ cc' sp hLk hCall => by
        obtain ⟨hCc, hFn⟩ := hCalleeSound c.symId c.ccId sp hCall
        rw [hCc, lookup_sysv6Cc_realloc] at hLk; cases hLk
        exact hFn
      tailCalleeSound := fun _ _ c hc hTail _ _ _ hCall => by
        rcases libcReallocCert_callees_mem c hc with
          ⟨h1, _, _, _, _, _⟩ | ⟨_, _, _, _, hT, _⟩ | ⟨_, _, _, _, hT, _⟩ |
          ⟨_, _, _, _, hT, _⟩ | ⟨_, _, _, _, hT, _⟩ | ⟨_, _, _, _, hT, _⟩
        · exact absurd h1 (hNoTail _ _ _ hCall)
        all_goals simp [hT] at hTail
      calleeGotSlots := fun _ _ c hc hGot => by
        rcases libcReallocCert_callees_mem c hc with
          ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;>
        simp [h] at hGot
      calleeStacks := fun c hc => by
        rcases libcReallocCert_callees_mem c hc with
          ⟨h1, _, _, _, hT, _⟩ | ⟨h1, _, _, _, hT, _⟩ | ⟨h1, _, _, _, hT, _⟩ |
          ⟨h1, _, _, _, hT, _⟩ | ⟨h1, _, _, _, hT, _⟩ | ⟨h1, _, _, _, hT, _⟩ <;>
        · dsimp only [certS, calleeStack]; rw [h1, hT, libcReallocCert_frameSize_eq]; simp; try omega
      dataRefAddrs := fun _ _ d hd => by
        have hTgt := List.all_eq_true.mp libcReallocCert_dataRefs_targets d hd
        have hUniq := List.all_eq_true.mp libcReallocCert_dataRefs_unique d hd
        have hNe := List.all_eq_true.mp libcReallocCert_dataRefs_ne d hd
        simp only [Bool.and_eq_true, bne_iff_ne] at hNe
        refine ⟨?_, ?_⟩
        · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hTgt
          rcases hTgt.2 with (⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩
          · rw [h1]; exact hCtxDef
          · rw [h1]; exact hScDef
          · rw [h1]; exact hDbDef
        · dsimp only [envCtx, libcReallocSymAddr]
          simp only [hNe.1.1.1.1.1.2, hNe.1.1.1.1.2, hNe.1.1.1.2, hNe.1.1.2, hNe.1.2, hNe.2, ↓reduceIte]
          cases hfind : libc_reallocCert.dataRefs.find? (fun d' => d'.symId == d.symId) with
          | none => simp [hfind] at hUniq
          | some d' =>
            simp only [hfind, Bool.and_eq_true, beq_iff_eq] at hUniq
            dsimp only; rw [hUniq.1, hUniq.2]
      dataRefGotSlots := fun _ _ d hd hGot => by
        have hTgt := List.all_eq_true.mp libcReallocCert_dataRefs_targets d hd
        simp [hGot] at hTgt
      callIndSound := fun h => by simp [libcReallocCert_no_ind] at h
      switchTables := fun sw hsw => by simp [libcReallocCert_no_switch] at hsw }

/-- Shared core `FnSpecAt` engine for `__libc_realloc(ptr, newReq)` (`ptr ≠ 0`) parameterized by
    an arbitrary framed resource `Fuser`, request predicate `reqPred`, postcondition `postRes`,
    and branch continuations (`hInPlace`, `hMremapPost`, `hFb`). -/
private theorem libc_realloc_grow_core_fnSpecAt {runCfg : X86.RunCfg} {vg : VaGranularity}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tp ptr : BitVec 64} {bs : List (BitVec 8)}
    {oldReq physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    {gPos idx oldAid offUnits : Nat} {hgPos : gPos < st.groups.length}
    {sn : Nat} {envCtx : (AllocaId → BitVec 64) → x86V4Arch.EnvCtx}
    {Fuser : X86.SepProp} {reqPred : Nat → Prop} {postRes : Nat → List Val → X86.SepProp}
    (hRodataSc : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hRodataDb : ctx ⊢ RODataAtomLoaded debruijn32_3475Atom pl)
    (hLower : LowerCertTailAlloca runCfg (pl.atomAddr libc_reallocAtomId) ctx envCtx sysv6Cc
      sn .erased (some tp) ({ libc_reallocCert with stackNeed := sn } : X86AtomCert).abPred
      libc_reallocCert.l2Fn)
    (hSym1 : ∀ ab, (envCtx ab).symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym2 : ∀ ab, (envCtx ab).symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSym6 : ∀ ab, (envCtx ab).symAddr 6 = pl.atomAddr debruijn32_3475AtomId)
    (hCallMremap : ∀ ab oldAddr oldSize newSize (mbs : List (BitVec 8)),
      (envCtx ab).calls 5 ccSysv6 (mremapMaymoveVmaFnSpecAt vg tp oldAddr oldSize newSize mbs).spec)
    (hReqBound : ∀ newReq, reqPred newReq →
      oldReq ≤ newReq ∧ 1 ≤ newReq ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxVmaBytes ∧
      Pure.reallocPhysCost newReq ≤ physAvail ∧ Pure.reallocSlotsCost newReq ≤ slotsAvail)
    (hInPlace : ∀ (newReq : Nat),
      bs.length ≤ oldReq → reqPred newReq →
      Pure.MallocngStateInv st → X86VaBounds st →
      ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) →
      (hidx : idx < (st.groups[gPos]'hgPos).slots.length) →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc oldAid oldReq offUnits →
      (st.groups[gPos]'hgPos).sc < 48 →
      newReq < Pure.MMAP_THRESHOLD →
      16 * offUnits + newReq + 4 ≤ (st.groups[gPos]'hgPos).stride →
      let st' := Pure.inPlaceResizeState st gPos idx oldAid newReq offUnits
      ∀ (hgPos' : gPos < st'.groups.length),
        Pure.MallocngStateInv st' →
        X86VaBounds st' →
        ptr ≠ 0#64 →
        ptr.toNat % 16 = 0 →
        ptr.toNat + newReq ≤ X86_USER_VA_LIMIT.toNat →
        ptr.toNat + newReq ≤ 2 ^ 64 →
        ptr = (st'.groups[gPos]'hgPos').slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) →
        ∀ (hIdx' : idx < (st'.groups[gPos]'hgPos').slots.length),
          (st'.groups[gPos]'hgPos').slots[idx]'hIdx' = .userAlloc oldAid newReq offUnits →
          (st'.allocTable = fun k =>
            if k = oldAid then
              some (Pure.encodeBlockInfo
                { ptr := ptr, reqSize := newReq,
                  groupId := (st'.groups[gPos]'hgPos').groupId,
                  slotIdx := idx, offUnits := offUnits,
                  sc := (st'.groups[gPos]'hgPos').sc,
                  mapPages := (st'.groups[gPos]'hgPos').mapPages })
            else st.allocTable k) →
          (Fuser ∗
           X86.ptsTo ptr .full bs ∗
           X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
           MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st' ∗
           AllocatorExtraInv physAvail st' ∗
           ErrnoOwn tp) ⊢ |==> postRes newReq [.int .w64 ptr])
    (hMremapPost : ∀ (newReq : Nat),
      bs.length ≤ oldReq → reqPred newReq →
      Pure.MallocngStateInv st → X86VaBounds st →
      (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC →
      idx = 0 →
      ptr = (st.groups[gPos]'hgPos).slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits) →
      (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length) →
      (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc oldAid oldReq offUnits →
      Pure.MMAP_THRESHOLD ≤ newReq →
      offUnits ≤ 255 →
      (st.groups[gPos]'hgPos).mapPages * 4096 ≤ Pure.mmapAllocPageBytes newReq (16 * offUnits) →
      Pure.mmapAllocPageBytes newReq (16 * offUnits) - (st.groups[gPos]'hgPos).mapPages * 4096 + Pure.freePhysRefund oldReq ≤ Pure.reallocPhysCost newReq →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤ X86_MAX_HEAP_PHYS_INIT →
      ∀ (newBase : BitVec 64),
        AsmCore.MMAP_MIN_ADDR ≤ newBase.toNat →
        newBase.toNat % 4096 = 0 →
        newBase.toNat + Pure.mmapAllocPageBytes newReq (16 * offUnits) ≤ X86_USER_VA_LIMIT.toNat →
        let newLen := Pure.mmapAllocPageBytes newReq (16 * offUnits)
        let newPages := newLen / 4096
        let physMid := physAvail - (newLen - (st.groups[gPos]'hgPos).mapPages * 4096)
        let st' := Pure.mremapResizeState st gPos newBase newPages oldAid newReq offUnits
        let newPtr := newBase + BitVec.ofNat 64 (16 + 16 * offUnits)
        ∀ (hgPos' : gPos < st'.groups.length),
          Pure.MallocngStateInv st' →
          X86VaBounds st' →
          newPtr ≠ 0#64 →
          newPtr.toNat % 16 = 0 →
          newPtr.toNat + newReq ≤ X86_USER_VA_LIMIT.toNat →
          newPtr.toNat + newReq ≤ 2 ^ 64 →
          newPtr = (st'.groups[gPos]'hgPos').slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits) →
          ∀ (hIdx' : 0 < (st'.groups[gPos]'hgPos').slots.length),
            (st'.groups[gPos]'hgPos').slots[0]'hIdx' = .userAlloc oldAid newReq offUnits →
            (st'.allocTable = fun k =>
              if k = oldAid then
                some (Pure.encodeBlockInfo
                  { ptr := newPtr, reqSize := newReq,
                    groupId := (st'.groups[gPos]'hgPos').groupId,
                    slotIdx := 0, offUnits := offUnits,
                    sc := (st'.groups[gPos]'hgPos').sc,
                    mapPages := (st'.groups[gPos]'hgPos').mapPages })
              else st.allocTable k) →
            newPages * 4096 = newLen →
            (Fuser ∗
           X86.ptsTo newPtr .full bs ∗
           X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
           MallocngHeapInv x86VmResources vg pl physMid slotsAvail st' ∗
           AllocatorExtraInv physMid st' ∗
           ErrnoOwn tp) ⊢ |==> postRes newReq [.int .w64 newPtr])
    (hFb : ∀ (ab : AllocaId → BitVec 64) (newReq : Nat) (bsTail : List (BitVec 8))
        (v0' v1' v3' v4' v5' : Val) (F Pheap : X86.SepProp),
      bs.length ≤ oldReq → bsTail.length = oldReq - bs.length → reqPred newReq →
      Pure.MallocngStateInv st →
      ptr ≠ 0#64 →
      ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) →
      (hidx : idx < (st.groups[gPos]'hgPos).slots.length) →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc oldAid oldReq offUnits →
      ptr.toNat + oldReq ≤ 2 ^ 64 →
      (F ⊢ |==> midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab) →
      (Pheap ⊢ |==> MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st) →
      (F ∗ Fuser ∗ X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
       Pheap ∗ AllocatorExtraInv physAvail st ∗ ErrnoOwn tp) ⊢
        wpBlockTerm x86V4Arch .erased (envCtx ab) (mkCallCfg (some tp)) libc_reallocCert.l2Fn ab
          (fun rets => |==> (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ postRes newReq rets))
          (fun rets => |==> (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ postRes newReq rets))
          (fun o _ => runCfg.onExit o) 72
          [v0', v1', .int .w64 ptr, v3', v4', v5', .int .w64 (BitVec.ofNat 64 newReq),
           .int .w64 (ptr + BitVec.ofNat 64 oldReq)]) :
    let g := st.groups[gPos]'hgPos
    FnSpecAt runCfg (pl.atomAddr libc_reallocAtomId) ctx
      { cc := sysv6Cc, stackNeed := sn, tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 p :: .int .w64 newReqBv :: _ =>
                ⌜p = ptr ∧ ptr ≠ 0#64 ∧
                  p = g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
                  (∃ hidx : idx < g.slots.length, g.slots[idx]'hidx = .userAlloc oldAid oldReq offUnits) ∧
                  bs.length ≤ oldReq ∧ reqPred newReqBv.toNat⌝ ∗
                X86.ptsTo ptr .full bs ∗
                X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
                MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
                AllocatorExtraInv physAvail st ∗
                ErrnoOwn tp ∗
                Fuser
              | _ => ⌜False⌝
            post := fun args rets =>
              match args with
              | _ :: .int .w64 newReqBv :: _ => postRes newReqBv.toNat rets
              | _ => ⌜False⌝ } } := by
  intro g
  have hFrameCtx : ∀ {fs : FnSpec},
      FnSpecAt runCfg (pl.atomAddr libc_reallocAtomId) ctx
        { fs with spec := { fs.spec with pre := fun args =>
            (RODataAtomLoaded malloc_size_classesAtom pl ∗ RODataAtomLoaded debruijn32_3475Atom pl) ∗ fs.spec.pre args } } →
      FnSpecAt runCfg (pl.atomAddr libc_reallocAtomId) ctx fs := by
    intro fs hF rb retAddr cap hsp hdf hcap
    refine X86.Reaches.mono_pre ?_ (hF rb retAddr cap hsp hdf hcap)
    dsimp only
    have hDup : ctx ⊢ (ctx ∗ (RODataAtomLoaded malloc_size_classesAtom pl ∗ RODataAtomLoaded debruijn32_3475Atom pl)) :=
      X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx))
        (X86.sepConj_mono_right _ (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx))
          (X86.sepConj_mono hRodataSc hRodataDb)))
    exact X86.Entails.trans (X86.sepConj_mono_left _ hDup) (by sep_perm)
  -- Step 1: enforce `args.length = 6` and materialize `bsTail` at `FnSpecAt` level
  refine fnSpecAt_of_sysv6_len6 rfl ?_
  have hWithMat :
      FnSpecAt runCfg (pl.atomAddr libc_reallocAtomId) ctx
        { cc := sysv6Cc, stackNeed := sn, tls := some tp
          spec :=
            { cc := ccSysv6
              pre := fun args =>
                X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
                (⌜args.length = 6⌝ ∗
                  match args with
                  | .int .w64 p :: .int .w64 newReqBv :: _ =>
                    ⌜p = ptr ∧ ptr ≠ 0#64 ∧
                      p = g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
                      (∃ hidx : idx < g.slots.length, g.slots[idx]'hidx = .userAlloc oldAid oldReq offUnits) ∧
                      bs.length ≤ oldReq ∧ reqPred newReqBv.toNat⌝ ∗
                    X86.ptsTo ptr .full bs ∗
                    MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
                    AllocatorExtraInv physAvail st ∗
                    ErrnoOwn tp ∗
                    Fuser
                  | _ => ⌜False⌝)
              post := fun args rets =>
                match args with
                | _ :: .int .w64 newReqBv :: _ => postRes newReqBv.toNat rets
                | _ => ⌜False⌝ } } := by
    refine fnSpecAt_materialize_uninit fun bsTail hTailLen => ?_
    -- Extract pure facts from `MallocngHeapInv` to case-split on `g.sc = 63` for `GroupAt` materialization
    by_cases hMmapCase :
        Pure.MallocngStateInv st ∧ X86VaBounds st ∧
        (∃ hidx : idx < g.slots.length, g.slots[idx]'hidx = .userAlloc oldAid oldReq offUnits) ∧
        ptr = g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
        g.sc = Pure.MMAP_SC
    · rcases hMmapCase with ⟨hInv, hVa, ⟨hidx, hSl⟩, hPEq, hSc63⟩
      have hgw := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
      have hLast0 : g.lastIdx = 0 := (hgw.2.2.2.2.2.2.2.2.2.1 hSc63).1
      have hMpPos : 0 < g.mapPages := (hgw.2.2.2.2.2.2.2.2.2.1 hSc63).2.1
      have hSlLen : g.slots.length = 1 := by have := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      have hIdx0 : idx = 0 := by omega
      subst hIdx0
      have hGrpSplit := sepList_extract (GroupAt x86VmResources vg) st.groups gPos hgPos
      -- Materialize `GroupAt x86VmResources vg g` via `fnSpecAt_materialize_mmap63Group`
      have hMatGrp :
          FnSpecAt runCfg (pl.atomAddr libc_reallocAtomId) ctx
            { cc := sysv6Cc, stackNeed := sn, tls := some tp
              spec :=
                { cc := ccSysv6
                  pre := fun args =>
                    GroupAt x86VmResources vg g ∗
                    (X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
                     ⌜args.length = 6⌝ ∗
                      match args with
                      | .int .w64 p :: .int .w64 newReqBv :: _ =>
                        ⌜p = ptr ∧ ptr ≠ 0#64 ∧
                          p = g.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
                          (∃ hidx : 0 < g.slots.length, g.slots[0]'hidx = .userAlloc oldAid oldReq offUnits) ∧
                          bs.length ≤ oldReq ∧ reqPred newReqBv.toNat⌝ ∗
                        X86.ptsTo ptr .full bs ∗
                        (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
                         X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                         sepList MetaSlot st.groups ∗
                         sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
                         sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
                         FreeMetaRingSep st.freeMetaRing ∗
                         X86.brkOwn st.brkStart st.brkCur ∗
                         SlabPool x86VmResources vg physAvail slotsAvail) ∗
                        AllocatorExtraInv physAvail st ∗
                        ErrnoOwn tp ∗
                        Fuser
                      | _ => ⌜False⌝)
                  post := fun args rets =>
                    match args with
                    | _ :: .int .w64 newReqBv :: _ => postRes newReqBv.toNat rets
                    | _ => ⌜False⌝ } } := by
        refine fnSpecAt_materialize_mmap63Group hLast0 hMpPos hSlLen hSl hPEq fun pad3 offPad sufMid hP3 hOP hSM => ?_
        refine hFrameCtx (LowerCertTailAlloca.toFnSpecAt hLower fun ab args _ => ?_)
        dsimp only
        -- Destructure args
        refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜args.length = 6⌝ ∗ _)) ?_
        refine X86.pure_sepConj_elim_left fun hArgsLen => ?_
        rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
          simp at hArgsLen
        cases a0 with
        | int w0 p =>
          cases w0 with
          | w64 =>
            cases a1 with
            | int w1 newReqBv =>
              cases w1 with
              | w64 =>
                dsimp only
                let hCond63 : Prop :=
                  p = ptr ∧ ptr ≠ 0#64 ∧
                  p = g.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
                  (∃ hidx : 0 < g.slots.length, g.slots[0]'hidx = .userAlloc oldAid oldReq offUnits) ∧
                  bs.length ≤ oldReq ∧ reqPred newReqBv.toNat
                refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜hCond63⌝ ∗ _)) ?_
                refine X86.pure_sepConj_elim_left fun ⟨hp, hPNe0, _, _, hBsLen, hReqP⟩ => ?_
                subst p
                let newReq := newReqBv.toNat
                obtain ⟨hGrow, hPos, hNewLeMax, hNewVma, hPhys, hSlots⟩ := hReqBound newReq hReqP
                have hNewEq : BitVec.ofNat 64 newReq = newReqBv := by simp [newReq]
                rw [← hNewEq]
                have hNewLt64 : newReq < 2 ^ 64 := by unfold Pure.MAX_MALLOC_REQ at hNewLeMax; omega
                obtain ⟨ai, uf⟩ := extract_userAllocFacts hInv hgPos hidx hSl
                let ma := st.metaAreas[ai]'uf.hai
                let remSlack := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
                let totalOff := 0 * (g.stride / 16) + offUnits
                let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
                let ibByte := Pure.ibHdrByte 0 remSlack
                have hVaG : g.groupAddr.toNat + g.mapPages * 4096 ≤ X86_USER_VA_LIMIT.toNat := by
                  have := (hVa.2.1 g (List.getElem_mem hgPos)).2
                  simpa [Pure.GroupDesc.physBytes, hMpPos] using this
                have hStrideLt : g.stride < Pure.PURE_USER_VA_LIMIT := by
                  have hmb := uf.gWf.2.2.2.2.2.2.2.2.2.2.2.1 hMpPos
                  have h2 : g.groupAddr.toNat + g.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT := hmb.2.2.2.2
                  have hs : g.stride = g.mapPages * 4096 - 16 := by
                    unfold Pure.GroupDesc.stride; rw [hSc63]; exact Pure.groupStride_mmap
                  omega
                have hRemLt32 : remSlack < 2 ^ 32 := by
                  have hSlotWf := uf.gWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 hidx
                  rw [hSl] at hSlotWf
                  have hMmapSlack : g.mapPages * 4096 - (16 + 16 * offUnits + oldReq + 4) < 4096 :=
                    hSlotWf.2.2.2.2.2 hSc63
                  have hfit := uf.hfit
                  have hs : g.stride = g.mapPages * 4096 - 16 := by
                    unfold Pure.GroupDesc.stride; rw [hSc63]; exact Pure.groupStride_mmap
                  dsimp only [remSlack]; rw [hs]; unfold Pure.IB Pure.UNIT; omega
                have hPtrBound : ptr.toNat + oldReq ≤ 2 ^ 64 := by
                  have hmb := uf.gWf.2.2.2.2.2.2.2.2.2.2.2.1 hMpPos
                  have h1 : 16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096 := hmb.2.2.2.1
                  have h1' : 16 + g.stride ≤ g.mapPages * 4096 := by rw [hLast0] at h1; simpa using h1
                  have h2 : g.groupAddr.toNat + g.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT := hmb.2.2.2.2
                  have hfit : 16 * offUnits + oldReq + 4 ≤ g.stride := uf.hfit
                  rw [hPEq]; unfold Pure.GroupDesc.slotAddr Pure.UNIT
                  have : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
                  have h16 : (16 + 0 * g.stride) = 16 := by omega
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h16]
                  rw [Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 16 * offUnits < 2 ^ 64)]
                  omega
                -- Focus read-only pieces of `AllocCtx`, `MetaSlot`, `MetaAreaAt`, and `mmap63MatGroup`
                have hMetaSplit := sepList_extract MetaSlot st.groups gPos hgPos
                have hMaSplit := sepList_extract (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ai uf.hai
                have hCtxFocus : ∃ Fctx : X86.SepProp, AllocCtx (pl.atomAddr malloc_contextAtomId) st =
                    (X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st.secret) ∗ Fctx) := by
                  unfold AllocCtx X86.ptsToU64
                  simp only [Pure.CTX_OFF_SECRET, BitVec.add_zero]
                  exact ⟨_, rfl⟩
                obtain ⟨Fctx, hCtxOpen⟩ := hCtxFocus
                have hMaFocus : ∃ Fma : X86.SepProp, MetaAreaAt x86VmResources vg st.secret ma =
                    (X86.ptsTo ma.base .full (AsmCore.leBytes64 st.secret) ∗ Fma) := by
                  unfold MetaAreaAt X86.ptsToU64
                  exact ⟨_, rfl⟩
                obtain ⟨Fma, hMaOpen⟩ := hMaFocus
                let Psuf : X86.SepProp :=
                  if remSlack == 0 then X86.emp
                  else if remSlack ≤ 4 then
                    X86.ptsToU8 (ptr + BitVec.ofNat 64 oldReq) .full 0#8 ∗
                    X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid
                  else if remSlack == 5 then
                    X86.ptsTo (g.slotEndAddr 0 - 5#64) .full ([0#8] ++ AsmCore.leBytes32 5#32)
                  else
                    X86.ptsToU8 (ptr + BitVec.ofNat 64 oldReq) .full 0#8 ∗
                    X86.ptsTo (ptr + BitVec.ofNat 64 oldReq + 1#64) .full sufMid ∗
                    X86.ptsTo (g.slotEndAddr 0 - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))
                have hMatOpen : mmap63MatGroup vg g oldReq offUnits ptr pad3 offPad sufMid =
                    (X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗
                     X86.ptsTo (ptr + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
                     X86.ptsTo (ptr + 0xfffffffffffffffc#64) .full [0#8] ∗
                     X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
                     X86.ptsToU8 (g.slotEndAddr 0) .full 0#8 ∗
                     Psuf ∗
                     (X86.ptsToU8 (g.groupAddr + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
                      X86.ptsTo (g.groupAddr + 9#64) .full pad3 ∗
                      (if offUnits == 0 then X86.emp
                       else X86.ptsTo (g.slotAddr 0 - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                            X86.ptsTo (g.slotAddr 0) .full offPad) ∗
                      X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (g.mapPages * 4096 - (13 + g.stride)) ∗
                      x86VmResources.anonRange g.groupAddr (g.mapPages * 4096) ∗
                      X86.vmaTokenAt vg g.groupAddr (g.mapPages * 4096))) := by
                  unfold mmap63MatGroup X86.ptsToU64
                  dsimp only [Psuf, remSlack, totalOff, ibByte]
                  simp only [Nat.zero_mul, Nat.zero_add]
                  by_cases hOff0 : offUnits = 0
                  · subst hOff0
                    have hP0 : ptr = g.slotAddr 0 := by rw [hPEq]; simp [Pure.UNIT]
                    simp only [beq_self_eq_true, ↓reduceIte, X86.emp_sepConj]
                    rw [← hP0, ptsTo_ibHeaderBytes_split, add_neg4, add_neg3, add_neg2]
                    unfold X86.ptsToU8 X86.ptsToU16; sep_perm
                  · have hOffF : (offUnits == 0) = false := beq_false_of_ne hOff0
                    simp only [hOffF, Bool.false_eq_true, ↓reduceIte]
                    rw [ptsTo_ibHeaderBytes_split, add_neg4, add_neg3, add_neg2]
                    unfold X86.ptsToU8 X86.ptsToU16; sep_perm
                have hSufGe5 : 5 ≤ remSlack → ∃ Fsuf, Psuf =
                    (X86.ptsTo (g.slotEndAddr 0 + 0xfffffffffffffffb#64) .full [0#8] ∗
                     X86.ptsTo (g.slotEndAddr 0 + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) ∗ Fsuf) := by
                  intro h5
                  have hNe0 : (remSlack == 0) = false := beq_false_of_ne (by omega)
                  have hNot4 : ¬(remSlack ≤ 4) := by omega
                  dsimp only [Psuf]; simp only [hNe0, Bool.false_eq_true, ↓reduceIte, hNot4]
                  have h5Split : ∀ r : BitVec 32,
                      X86.ptsTo (g.slotEndAddr 0 - 5#64) .full ([0#8] ++ AsmCore.leBytes32 r) =
                      (X86.ptsTo (g.slotEndAddr 0 + 0xfffffffffffffffb#64) .full [0#8] ∗
                       X86.ptsTo (g.slotEndAddr 0 + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 r)) := by
                    intro r; rw [X86.ptsTo_append (by simp [AsmCore.leBytes32]), add_neg5]
                    have ha : g.slotEndAddr 0 + 0xfffffffffffffffb#64 + BitVec.ofNat 64 [0#8].length =
                        g.slotEndAddr 0 + 0xfffffffffffffffc#64 := by simp; bv_omega
                    rw [ha]
                  by_cases hEq5 : remSlack = 5
                  · simp only [hEq5, beq_self_eq_true, ↓reduceIte, h5Split]
                    exact ⟨X86.emp, by rw [X86.sepConj_emp]⟩
                  · have hNe5 : (remSlack == 5) = false := beq_false_of_ne hEq5
                    simp only [hNe5, Bool.false_eq_true, ↓reduceIte, h5Split]
                    exact ⟨_, by sep_perm⟩
                have hSufPos : 0 < remSlack → ∃ Fsuf, Psuf = (X86.ptsTo (ptr + BitVec.ofNat 64 oldReq) .full [0#8] ∗ Fsuf) := by
                  intro h0
                  have hNe0 : (remSlack == 0) = false := beq_false_of_ne (by omega)
                  dsimp only [Psuf]; simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
                  by_cases h4 : remSlack ≤ 4
                  · simp only [h4, ↓reduceIte]; unfold X86.ptsToU8; exact ⟨_, rfl⟩
                  · simp only [h4, ↓reduceIte]
                    by_cases hEq5 : remSlack = 5
                    · simp only [hEq5, beq_self_eq_true, ↓reduceIte]
                      have hEnd5 : g.slotEndAddr 0 - 5#64 = ptr + BitVec.ofNat 64 oldReq := by
                        have hSub : g.slotEndAddr 0 - ptr = BitVec.ofNat 64 (oldReq + remSlack) := by
                          rw [hPEq]; unfold Pure.GroupDesc.slotEndAddr Pure.GroupDesc.slotAddr Pure.UNIT
                          exact realloc_slotEnd_sub_ptr_eq g.groupAddr 0 g.stride offUnits oldReq uf.hfit
                        have := realloc_slotEnd_sub_rem_eq ptr (g.slotEndAddr 0) oldReq remSlack hSub
                        simpa [hEq5] using this
                      rw [hEnd5, X86.ptsTo_append (by simp [AsmCore.leBytes32])]
                      exact ⟨_, rfl⟩
                    · have hNe5 : (remSlack == 5) = false := beq_false_of_ne hEq5
                      simp only [hNe5, Bool.false_eq_true, ↓reduceIte]; unfold X86.ptsToU8; exact ⟨_, by sep_perm⟩
                -- Unpack read-only pieces and step `B0..B28` + `B49..B66` -> `B37 | B67`!
                let FgrpRest :=
                  X86.ptsToU8 (g.groupAddr + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
                  X86.ptsTo (g.groupAddr + 9#64) .full pad3 ∗
                  (if offUnits == 0 then X86.emp
                   else X86.ptsTo (g.slotAddr 0 - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                        X86.ptsTo (g.slotAddr 0) .full offPad) ∗
                  X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (g.mapPages * 4096 - (13 + g.stride)) ∗
                  x86VmResources.anonRange g.groupAddr (g.mapPages * 4096) ∗
                  X86.vmaTokenAt vg g.groupAddr (g.mapPages * 4096)
                let Pheap63 : X86.SepProp :=
                  mmap63MatGroup vg g oldReq offUnits ptr pad3 offPad sufMid ∗
                  AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
                  X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                  sepList MetaSlot st.groups ∗
                  sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
                  sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
                  FreeMetaRingSep st.freeMetaRing ∗
                  X86.brkOwn st.brkStart st.brkCur ∗
                  SlabPool x86VmResources vg physAvail slotsAvail
                have hPheap63ToHeap : Pheap63 ⊢ |==> MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st := by
                  refine X86.Entails.trans (X86.sepConj_mono_left _
                    (mmap63MatGroup_to_groupAt vg g oldAid oldReq offUnits ptr pad3 offPad sufMid
                      hLast0 hMpPos hSlLen hSl hPEq hP3 hOP hSM)) ?_
                  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
                  unfold MallocngHeapInv; rw [hGrpSplit]
                  exact X86.pure_sepConj_intro_left ⟨hInv, hVa⟩ (X86.Entails.of_eq (by sep_perm))
                have hPackBack : ∀ R : X86.SepProp,
                    (X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗
                     X86.ptsTo (ptr + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
                     X86.ptsTo (ptr + 0xfffffffffffffffc#64) .full [0#8] ∗
                     X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
                     X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
                     X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
                     X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
                     X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
                     X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st.secret) ∗
                     X86.ptsTo ma.base .full (AsmCore.leBytes64 st.secret) ∗
                     X86.ptsToU8 (g.slotEndAddr 0) .full 0#8 ∗ Psuf ∗ FgrpRest ∗
                     X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
                     X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
                     sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
                     Fctx ∗ Fma ∗
                     sepList (MetaAreaAt x86VmResources vg st.secret) (st.metaAreas.take ai ++ st.metaAreas.drop (ai + 1)) ∗
                     X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                     sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
                     FreeMetaRingSep st.freeMetaRing ∗
                     X86.brkOwn st.brkStart st.brkCur ∗
                     SlabPool x86VmResources vg physAvail slotsAvail ∗ R) =
                    (Pheap63 ∗ R) := by
                  intro R
                  dsimp only [Pheap63]
                  rw [hMatOpen, hCtxOpen, hMetaSplit, hMaSplit, hMaOpen]
                  unfold MetaSlot
                  dsimp only [Pure.META_OFF_MEM, Pure.META_OFF_AVAIL_MASK, Pure.META_OFF_FREED_MASK,
                    Pure.META_OFF_FLAGS, X86.ptsToU32, X86.ptsToU64, FgrpRest, flags]
                  sep_perm
                have hPostEq :
                    (fun rets => |==> (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
                      postRes (BitVec.ofNat 64 newReq).toNat rets)) =
                    (fun rets => |==> (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
                      postRes newReq rets)) := by
                  funext rets; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
                -- Enter `B0..B28` -> `B53..B66` -> `B37 | B67`
                dsimp only [wpFnTerm]
                let retPost63 : List Val → X86.SepProp := fun rets =>
                  |==> (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
                    postRes (BitVec.ofNat 64 newReq).toNat rets)
                refine X86.Entails.trans ?_
                  (ProofLib.V4.wpBlockTerm_mono x86V4Arch .erased (envCtx ab) _ libc_reallocCert.l2Fn ab
                    (post1 := retPost63) (tailPost1 := retPost63)
                    (fun _ => X86.Entails.rfl) (fun _ => X86.bupd_mono (X86.sepConj_elim_right _ _))
                    (fun _ _ h => h) 0 _)
                dsimp only [retPost63]
                refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                  (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                    (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_right _ _)))))) ?_
                refine X86.Entails.trans (by dsimp only [Pheap63]; sep_perm :
                  _ ⊢ (Pheap63 ∗
                       (RODataAtomLoaded malloc_size_classesAtom pl ∗
                        RODataAtomLoaded debruijn32_3475Atom pl ∗
                        midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
                        X86.ptsTo ptr .full bs ∗
                        X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
                        AllocatorExtraInv physAvail st ∗ ErrnoOwn tp ∗ Fuser))) ?_
                rw [← hPackBack _]
                refine X86.Entails.trans (by sep_perm)
                  (realloc_get_meta_b0_wp uf hPEq hPNe0 hNewLeMax (hSym1 ab) (hSym2 ab) ?_)
                refine X86.Entails.trans (by sep_perm)
                  (realloc_nominal_b53_wp hPEq uf.hidx_lt32 uf.hlast_lt (by rw [hSc63]; decide)
                    uf.hfit hStrideLt hRemLt32 hNewLt64 hSufGe5 hSufPos ?_ ?_)
                · -- B37 (`mremap` or fallback)
                  intro v9 _
                  have hPB := hPackBack (RODataAtomLoaded malloc_size_classesAtom pl ∗
                    RODataAtomLoaded debruijn32_3475Atom pl ∗
                    midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
                    X86.ptsTo ptr .full bs ∗
                    X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
                    AllocatorExtraInv physAvail st ∗ ErrnoOwn tp ∗ Fuser)
                  refine X86.Entails.trans (X86.Entails.of_eq (by
                    calc _ = (X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗
                              X86.ptsTo (ptr + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
                              X86.ptsTo (ptr + 0xfffffffffffffffc#64) .full [0#8] ∗
                              X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
                              X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
                              X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
                              X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
                              X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
                              X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st.secret) ∗
                              X86.ptsTo ma.base .full (AsmCore.leBytes64 st.secret) ∗
                              X86.ptsToU8 (g.slotEndAddr 0) .full 0#8 ∗
                              Psuf ∗ FgrpRest ∗
                              X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
                              X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
                              sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
                              Fctx ∗ Fma ∗
                              sepList (MetaAreaAt x86VmResources vg st.secret) (st.metaAreas.take ai ++ st.metaAreas.drop (ai + 1)) ∗
                              X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                              sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
                              FreeMetaRingSep st.freeMetaRing ∗
                              X86.brkOwn st.brkStart st.brkCur ∗
                              SlabPool x86VmResources vg physAvail slotsAvail ∗
                              (RODataAtomLoaded malloc_size_classesAtom pl ∗
                               RODataAtomLoaded debruijn32_3475Atom pl ∗
                               midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
                               X86.ptsTo ptr .full bs ∗
                               X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
                               AllocatorExtraInv physAvail st ∗ ErrnoOwn tp ∗ Fuser)) := by sep_perm
                      _ = _ := hPB
                      _ = ((Fuser ∗
                            midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
                            X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
                            mmap63MatGroup vg g oldReq offUnits ptr pad3 offPad sufMid ∗
                            AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
                            X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                            sepList MetaSlot st.groups ∗
                            sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
                            sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
                            FreeMetaRingSep st.freeMetaRing ∗
                            X86.brkOwn st.brkStart st.brkCur ∗
                            SlabPool x86VmResources vg physAvail slotsAvail ∗
                            AllocatorExtraInv physAvail st ∗ ErrnoOwn tp) ∗
                           (RODataAtomLoaded malloc_size_classesAtom pl ∗
                            RODataAtomLoaded debruijn32_3475Atom pl)) := by dsimp only [Pheap63]; sep_perm)) ?_
                  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
                  rw [hPostEq]
                  exact realloc_mremap_b37_wp
                    (postRes := fun rets => midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ postRes newReq rets)
                    hgPos hInv hVa hPEq hidx hSl hBsLen hTailLen hGrow hPos
                    hNewLeMax hPhys hSlots hPtrBound hNewVma
                    (mmap63MatGroup_to_groupAt vg g oldAid oldReq offUnits ptr pad3 offPad sufMid
                      hLast0 hMpPos hSlLen hSl hPEq hP3 hOP hSM)
                    (fun _ => by
                      have hStrLe : 16 + g.stride ≤ g.mapPages * 4096 := by
                        have hs : g.stride = g.mapPages * 4096 - 16 := by
                          unfold Pure.GroupDesc.stride; rw [hSc63]; exact Pure.groupStride_mmap
                        rw [hs]; omega
                      have hPack := mmap63_pack_unpack_eq vg g oldAid oldReq offUnits ptr pad3 offPad sufMid bs bsTail
                        hLast0 hMpPos hSlLen hSl hPEq uf.hfit hStrLe hVaG hBsLen hTailLen hP3 hOP hSM
                      refine X86.Entails.trans ?_ (X86.sepExists_intro _ pad3)
                      refine X86.Entails.trans ?_ (X86.sepExists_intro _ offPad)
                      refine X86.Entails.trans ?_ (X86.sepExists_intro _ sufMid)
                      refine X86.pure_sepConj_intro_left ⟨hP3, hOP, hSM⟩ (X86.Entails.of_eq ?_)
                      dsimp only [mmap63MatGroup] at hPack ⊢
                      rw [hPack]; sep_perm)
                    (hCallMremap ab)
                    (fun h63 h0 hThr hOffLe hOldLeNew hDiffLe hCap1 newBase hNMin hNAlign hNVa
                        hgPos' hInv' hVa' hNz hAl hVaB h64 hSlot hIdx' hSl' hTbl' hPagesMul => by
                      let newLen := Pure.mmapAllocPageBytes newReq (16 * offUnits)
                      let newPages := newLen / 4096
                      let physMid := physAvail - (newLen - (st.groups[gPos]'hgPos).mapPages * 4096)
                      let st' := Pure.mremapResizeState st gPos newBase newPages oldAid newReq offUnits
                      let newPtr := newBase + BitVec.ofNat 64 (16 + 16 * offUnits)
                      refine X86.Entails.trans (by sep_perm :
                        _ ⊢ (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
                             (Fuser ∗ X86.ptsTo newPtr .full bs ∗
                              X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
                              MallocngHeapInv x86VmResources vg pl physMid slotsAvail st' ∗
                              AllocatorExtraInv physMid st' ∗ ErrnoOwn tp))) ?_
                      refine X86.Entails.trans (X86.sepConj_mono_right _
                        (hMremapPost newReq hBsLen hReqP hInv hVa h63 h0 hPEq hidx hSl hThr hOffLe
                          hOldLeNew hDiffLe hCap1 newBase hNMin hNAlign hNVa
                          hgPos' hInv' hVa' hNz hAl hVaB h64 hSlot hIdx' hSl' hTbl' hPagesMul)) ?_
                      exact X86.bupd_frame_l _ _)
                    (fun v0' v1' v3' v4' v5' F Pheap hF hPh =>
                      hFb ab newReq bsTail v0' v1' v3' v4' v5' F Pheap hBsLen hTailLen hReqP hInv
                        hPNe0 hPEq hidx hSl hPtrBound hF hPh)
                · -- B67 (`size_to_class` -> fallback since `g.sc = 63`)
                  intro hLeMin
                  have hNewLtThr : newReq < Pure.MMAP_THRESHOLD := by
                    unfold Pure.MMAP_THRESHOLD; omega
                  have hPB := hPackBack (RODataAtomLoaded malloc_size_classesAtom pl ∗
                    RODataAtomLoaded debruijn32_3475Atom pl ∗
                    midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
                    X86.ptsTo ptr .full bs ∗
                    X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
                    AllocatorExtraInv physAvail st ∗ ErrnoOwn tp ∗ Fuser)
                  refine X86.Entails.trans (X86.Entails.of_eq (by
                    calc _ = (X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗
                              X86.ptsTo (ptr + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
                              X86.ptsTo (ptr + 0xfffffffffffffffc#64) .full [0#8] ∗
                              X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
                              X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
                              X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
                              X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
                              X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
                              X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st.secret) ∗
                              X86.ptsTo ma.base .full (AsmCore.leBytes64 st.secret) ∗
                              X86.ptsToU8 (g.slotEndAddr 0) .full 0#8 ∗
                              Psuf ∗ FgrpRest ∗
                              X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
                              X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
                              sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
                              Fctx ∗ Fma ∗
                              sepList (MetaAreaAt x86VmResources vg st.secret) (st.metaAreas.take ai ++ st.metaAreas.drop (ai + 1)) ∗
                              X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                              sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
                              FreeMetaRingSep st.freeMetaRing ∗
                              X86.brkOwn st.brkStart st.brkCur ∗
                              SlabPool x86VmResources vg physAvail slotsAvail ∗
                              (RODataAtomLoaded malloc_size_classesAtom pl ∗
                               RODataAtomLoaded debruijn32_3475Atom pl ∗
                               midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
                               X86.ptsTo ptr .full bs ∗
                               X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
                               AllocatorExtraInv physAvail st ∗ ErrnoOwn tp ∗ Fuser)) := by sep_perm
                      _ = _ := hPB
                      _ = (RODataAtomLoaded malloc_size_classesAtom pl ∗
                           RODataAtomLoaded debruijn32_3475Atom pl ∗
                           X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
                           (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser ∗ Pheap63) ∗
                           AllocatorExtraInv physAvail st ∗ ErrnoOwn tp) := by dsimp only [Pheap63]; sep_perm)) ?_
                  rw [hPostEq]
                  exact realloc_size_to_class_b67_wp (cfg := mkCallCfg (some tp)) (ab := ab)
                    (onExit := fun o _ => runCfg.onExit o)
                    (post := fun rets => |==> (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ postRes newReq rets))
                    (v3 := .int .w64 (g.slotAddr 0)) (v2 := a5)
                    (Pheap := midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser ∗ Pheap63)
                    hInv hNewLtThr (hSym2 ab) (hSym6 ab)
                    (fun h48 => absurd (hSc63 ▸ h48) (by decide))
                    (fun v0' v1' v3' v4' v5' =>
                      X86.Entails.trans (by sep_perm)
                        (hFb ab newReq bsTail v0' v1' v3' v4' v5'
                          (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab) Pheap63
                          hBsLen hTailLen hReqP hInv hPNe0 hPEq hidx hSl hPtrBound
                          (X86.bupd_intro _) hPheap63ToHeap))
              | _ => dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
            | _ => dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
          | _ => dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
        | _ => dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
      -- Connect `hMatGrp` by splitting `MallocngHeapInv` into `GroupAt g ∗ rest`
      refine fnSpecAt_weaken_pre_same hMatGrp rfl rfl rfl rfl rfl rfl (fun args => ?_)
      dsimp only
      rcases args with _ | ⟨a0, tl0⟩
      · dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
      · cases a0 with
        | int w0 p =>
          cases w0 with
          | w64 =>
            rcases tl0 with _ | ⟨a1, tl1⟩
            · dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
            · cases a1 with
              | int w1 newReqBv =>
                cases w1 with
                | w64 =>
                  dsimp only; unfold MallocngHeapInv; rw [hGrpSplit]
                  refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗ _)) ?_
                  refine X86.pure_sepConj_elim_left fun _ => by sep_perm
                | _ => dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
              | _ => dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
          | _ => dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
        | _ => dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
    · -- Non-`sc = 63` case (`g.sc < 48`): no group materialization needed!
      refine hFrameCtx (LowerCertTailAlloca.toFnSpecAt hLower fun ab args _ => ?_)
      dsimp only
      refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜args.length = 6⌝ ∗ _)) ?_
      refine X86.pure_sepConj_elim_left fun hArgsLen => ?_
      rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
        simp at hArgsLen
      cases a0 with
      | int w0 p =>
        cases w0 with
        | w64 =>
          cases a1 with
          | int w1 newReqBv =>
            cases w1 with
            | w64 =>
              dsimp only
              let hCondNon63 : Prop :=
                p = ptr ∧ ptr ≠ 0#64 ∧
                p = g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
                (∃ hidx : idx < g.slots.length, g.slots[idx]'hidx = .userAlloc oldAid oldReq offUnits) ∧
                bs.length ≤ oldReq ∧ reqPred newReqBv.toNat
              refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜hCondNon63⌝ ∗ _)) ?_
              refine X86.pure_sepConj_elim_left fun ⟨hp, hPNe0, hPEq, ⟨hidx, hSl⟩, hBsLen, hReqP⟩ => ?_
              subst p
              have hInvOpen : MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ⊢
                  (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
                   MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st) := by
                unfold MallocngHeapInv
                refine X86.pure_sepConj_elim_left fun h =>
                  X86.pure_sepConj_intro_left h (X86.pure_sepConj_intro_left h X86.Entails.rfl)
              refine X86.Entails.trans (by sep_perm : _ ⊢ (MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗ _)) ?_
              refine X86.Entails.trans (X86.sepConj_mono_left _ hInvOpen) ?_
              rw [X86.sepConj_assoc]
              refine X86.pure_sepConj_elim_left fun ⟨hInv, hVa⟩ => ?_
              have hScNot63 : g.sc ≠ Pure.MMAP_SC := fun h63 =>
                hMmapCase ⟨hInv, hVa, ⟨hidx, hSl⟩, hPEq, h63⟩
              obtain ⟨ai, uf⟩ := extract_userAllocFacts hInv hgPos hidx hSl
              have hSc48 : g.sc < 48 := by
                rcases uf.hsc_cases with h | h
                · exact h
                · exact absurd h hScNot63
              let newReq := newReqBv.toNat
              obtain ⟨hGrow, hPos, hNewLeMax, hNewVma, hPhys, hSlots⟩ := hReqBound newReq hReqP
              have hNewEq : BitVec.ofNat 64 newReq = newReqBv := by simp [newReq]
              rw [← hNewEq]
              have hNewLt64 : newReq < 2 ^ 64 := by unfold Pure.MAX_MALLOC_REQ at hNewLeMax; omega
              let ma := st.metaAreas[ai]'uf.hai
              let remSlack := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
              let totalOff := idx * (g.stride / 16) + offUnits
              let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
              let ibByte := Pure.ibHdrByte idx remSlack
              have hStrideLt : g.stride < Pure.PURE_USER_VA_LIMIT := by
                have h : g.stride < 2 ^ 31 := uf.hstride_lt hSc48
                unfold Pure.PURE_USER_VA_LIMIT; omega
              have hRemLt32 : remSlack < 2 ^ 32 := by
                have h : g.stride < 2 ^ 31 := uf.hstride_lt hSc48
                dsimp only [remSlack]; omega
              have hPtrBound : ptr.toNat + oldReq ≤ 2 ^ 64 := by
                have hfit : 16 * offUnits + oldReq + 4 ≤ g.stride := uf.hfit
                have hSlLen : g.slots.length = g.lastIdx + 1 := uf.hslots_len
                have hle1 : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride :=
                  Nat.mul_le_mul_right g.stride (by omega)
                rw [Nat.add_mul, Nat.one_mul] at hle1
                have hVaB : g.groupAddr.toNat + 16 + idx * g.stride + 16 * offUnits + oldReq < 2 ^ 64 := by
                  have : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
                  by_cases hmp : 0 < g.mapPages
                  · have hmb := uf.gWf.2.2.2.2.2.2.2.2.2.2.2.1 hmp
                    have h1 : 16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096 := hmb.2.2.2.1
                    have h2 : g.groupAddr.toNat + g.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT := hmb.2.2.2.2
                    omega
                  · have hmp0 : g.mapPages = 0 := by omega
                    have hnb := uf.gWf.2.2.2.2.2.2.2.2.2.2.2.2.1 hmp0
                    have h1 : 12 + (g.lastIdx + 1) * g.stride ≤ g.nestedBytes := hnb.2.1
                    have h2 : g.groupAddr.toNat + g.nestedBytes < Pure.PURE_USER_VA_LIMIT := hnb.2.2
                    omega
                rw [hPEq]; unfold Pure.GroupDesc.slotAddr Pure.UNIT
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                rw [Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : 16 * offUnits < 2 ^ 64)]
                omega
              -- Focus `MallocngHeapInv` via `mallocngHeapInv_focus_getMeta_slot_canary`
              obtain ⟨Fheap, hHeapEq⟩ := mallocngHeapInv_focus_getMeta_slot_canary (vm := x86VmResources) (vg := vg) (pl := pl)
                (physAvail := physAvail) (slotsAvail := slotsAvail) hInv hgPos uf.hai hidx
              let Psuf := activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack
              let Rrest : X86.SepProp :=
                (if offUnits == 0 then X86.emp
                 else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                      X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4)) ∗
                X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
                X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
                Fheap
              have hUnfoldHeap :
                  MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st =
                  (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
                   X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗
                   X86.ptsTo (ptr + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
                   X86.ptsTo (ptr + 0xfffffffffffffffc#64) .full [0#8] ∗
                   X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
                   X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
                   X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
                   X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
                   X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
                   X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st.secret) ∗
                   X86.ptsTo ma.base .full (AsmCore.leBytes64 st.secret) ∗
                   X86.ptsToU8 (g.slotEndAddr idx) .full 0#8 ∗
                   Psuf ∗ Rrest) := by
                rw [hHeapEq, hSl]
                dsimp only [SlotAt, remSlack, totalOff, flags, ibByte, Psuf, Rrest]
                rw [activeSlotPrefixSep_focus_ibHdr, ptsTo_ibHeaderBytes_split]
                have hPayEnd : g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits + oldReq) =
                    ptr + BitVec.ofNat 64 oldReq := by
                  rw [hPEq, BitVec.ofNat_add, BitVec.add_assoc]
                rw [hPayEnd, ← hPEq, add_neg4, add_neg3, add_neg2]
                unfold MetaSlot
                dsimp only [Pure.META_OFF_MEM, Pure.META_OFF_AVAIL_MASK, Pure.META_OFF_FREED_MASK,
                  Pure.META_OFF_FLAGS, X86.ptsToU8, X86.ptsToU16, X86.ptsToU32, X86.ptsToU64]
                sep_perm
              have hSufGe5 : 5 ≤ remSlack → ∃ Fsuf, Psuf =
                  (X86.ptsTo (g.slotEndAddr idx + 0xfffffffffffffffb#64) .full [0#8] ∗
                   X86.ptsTo (g.slotEndAddr idx + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) ∗ Fsuf) := by
                intro h5
                have hNe0 : (remSlack == 0) = false := beq_false_of_ne (by omega)
                have hNot4 : ¬(remSlack ≤ 4) := by omega
                dsimp only [Psuf]; unfold activeSlotSuffixSep
                simp only [hNe0, Bool.false_eq_true, ↓reduceIte, hNot4]
                have h5Split : ∀ r : BitVec 32,
                    X86.ptsTo (g.slotEndAddr idx - 5#64) .full ([0#8] ++ AsmCore.leBytes32 r) =
                    (X86.ptsTo (g.slotEndAddr idx + 0xfffffffffffffffb#64) .full [0#8] ∗
                     X86.ptsTo (g.slotEndAddr idx + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 r)) := by
                  intro r; rw [X86.ptsTo_append (by simp [AsmCore.leBytes32]), add_neg5]
                  have ha : g.slotEndAddr idx + 0xfffffffffffffffb#64 + BitVec.ofNat 64 [0#8].length =
                      g.slotEndAddr idx + 0xfffffffffffffffc#64 := by simp; bv_omega
                  rw [ha]
                by_cases hEq5 : remSlack = 5
                · simp only [hEq5, beq_self_eq_true, ↓reduceIte, h5Split]
                  exact ⟨X86.emp, by rw [X86.sepConj_emp]⟩
                · have hNe5 : (remSlack == 5) = false := beq_false_of_ne hEq5
                  simp only [hNe5, Bool.false_eq_true, ↓reduceIte, h5Split]
                  exact ⟨_, by sep_perm⟩
              have hSufPos : 0 < remSlack → ∃ Fsuf, Psuf = (X86.ptsTo (ptr + BitVec.ofNat 64 oldReq) .full [0#8] ∗ Fsuf) := by
                intro h0
                have hNe0 : (remSlack == 0) = false := beq_false_of_ne (by omega)
                dsimp only [Psuf]; unfold activeSlotSuffixSep
                simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
                by_cases h4 : remSlack ≤ 4
                · simp only [h4, ↓reduceIte]; unfold X86.ptsToU8; exact ⟨_, rfl⟩
                · simp only [h4, ↓reduceIte]
                  by_cases hEq5 : remSlack = 5
                  · simp only [hEq5, beq_self_eq_true, ↓reduceIte]
                    have hEnd5 : g.slotEndAddr idx - 5#64 = ptr + BitVec.ofNat 64 oldReq := by
                      have hSub : g.slotEndAddr idx - ptr = BitVec.ofNat 64 (oldReq + remSlack) := by
                        rw [hPEq]; unfold Pure.GroupDesc.slotEndAddr Pure.GroupDesc.slotAddr Pure.UNIT
                        exact realloc_slotEnd_sub_ptr_eq g.groupAddr idx g.stride offUnits oldReq uf.hfit
                      have := realloc_slotEnd_sub_rem_eq ptr (g.slotEndAddr idx) oldReq remSlack hSub
                      simpa [hEq5] using this
                    rw [hEnd5, X86.ptsTo_append (by simp [AsmCore.leBytes32])]
                    exact ⟨_, rfl⟩
                  · have hNe5 : (remSlack == 5) = false := beq_false_of_ne hEq5
                    simp only [hNe5, Bool.false_eq_true, ↓reduceIte]; unfold X86.ptsToU8; exact ⟨_, by sep_perm⟩
              have hPostEq :
                  (fun rets => |==> (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
                    postRes (BitVec.ofNat 64 newReq).toNat rets)) =
                  (fun rets => |==> (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
                    postRes newReq rets)) := by
                funext rets; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
              refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq hUnfoldHeap)) ?_
              simp only [X86.sepConj_assoc]
              refine X86.pure_sepConj_elim_left fun hInvVa => ?_
              dsimp only [wpFnTerm]
              let retPostN : List Val → X86.SepProp := fun rets =>
                |==> (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
                  postRes (BitVec.ofNat 64 newReq).toNat rets)
              refine X86.Entails.trans ?_
                (ProofLib.V4.wpBlockTerm_mono x86V4Arch .erased (envCtx ab) _ libc_reallocCert.l2Fn ab
                  (post1 := retPostN) (tailPost1 := retPostN)
                  (fun _ => X86.Entails.rfl) (fun _ => X86.bupd_mono (X86.sepConj_elim_right _ _))
                  (fun _ _ h => h) 0 _)
              dsimp only [retPostN]
              refine X86.Entails.trans (by sep_perm)
                (realloc_get_meta_b0_wp uf hPEq hPNe0 hNewLeMax (hSym1 ab) (hSym2 ab) ?_)
              have hSc64N : (st.groups[gPos]'hgPos).sc < 64 := Nat.lt_trans hSc48 (by decide)
              refine X86.Entails.trans (by sep_perm)
                (realloc_nominal_b53_wp hPEq uf.hidx_lt32 uf.hlast_lt hSc64N
                  uf.hfit hStrideLt hRemLt32 hNewLt64 hSufGe5 hSufPos ?_ ?_)
              · -- B37 (`g.sc < 48` -> immediately takes `B72` inside `realloc_mremap_b37_wp`!)
                intro v9 _
                have hReHeap :
                    (X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗
                     X86.ptsTo (ptr + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
                     X86.ptsTo (ptr + 0xfffffffffffffffc#64) .full [0#8] ∗
                     X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
                     X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
                     X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
                     X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
                     X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
                     X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st.secret) ∗
                     X86.ptsTo ma.base .full (AsmCore.leBytes64 st.secret) ∗
                     X86.ptsToU8 (g.slotEndAddr idx) .full 0#8 ∗ Psuf ∗ Rrest) ⊢
                    MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st := by
                  rw [hUnfoldHeap]; exact X86.pure_sepConj_intro_left hInvVa X86.Entails.rfl
                have hGrpSplit := sepList_extract (GroupAt x86VmResources vg) st.groups gPos hgPos
                refine X86.Entails.trans (by sep_perm :
                  _ ⊢ ((X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗
                        X86.ptsTo (ptr + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
                        X86.ptsTo (ptr + 0xfffffffffffffffc#64) .full [0#8] ∗
                        X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
                        X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
                        X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
                        X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
                        X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
                        X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st.secret) ∗
                        X86.ptsTo ma.base .full (AsmCore.leBytes64 st.secret) ∗
                        X86.ptsToU8 (g.slotEndAddr idx) .full 0#8 ∗ Psuf ∗ Rrest) ∗
                       (Fuser ∗ midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
                        X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
                        AllocatorExtraInv physAvail st ∗ ErrnoOwn tp) ∗
                       (RODataAtomLoaded malloc_size_classesAtom pl ∗ RODataAtomLoaded debruijn32_3475Atom pl))) ?_
                refine X86.Entails.trans (X86.sepConj_mono_left _ hReHeap) ?_
                refine X86.Entails.trans (by sep_perm :
                  _ ⊢ ((MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
                        Fuser ∗ midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
                        X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
                        AllocatorExtraInv physAvail st ∗ ErrnoOwn tp) ∗ _)) ?_
                refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
                unfold MallocngHeapInv; rw [hGrpSplit]
                simp only [X86.sepConj_assoc]
                refine X86.pure_sepConj_elim_left fun _ => ?_
                rw [hPostEq]
                refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm :
                  _ = (Fuser ∗ midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
                       X86.ptsTo ptr .full bs ∗
                       X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
                       GroupAt x86VmResources vg (st.groups[gPos]'hgPos) ∗
                       AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
                       X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                       sepList MetaSlot st.groups ∗
                       sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
                       sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
                       FreeMetaRingSep st.freeMetaRing ∗
                       X86.brkOwn st.brkStart st.brkCur ∗
                       SlabPool x86VmResources vg physAvail slotsAvail ∗
                       AllocatorExtraInv physAvail st ∗
                       ErrnoOwn tp))) ?_
                exact realloc_mremap_b37_wp
                  (postRes := fun rets => midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ postRes newReq rets)
                  hgPos hInv hVa hPEq hidx hSl hBsLen hTailLen hGrow hPos
                  hNewLeMax hPhys hSlots hPtrBound hNewVma
                  (X86.bupd_intro _) (fun h63 => absurd h63 hScNot63) (hCallMremap ab)
                  (fun h63 => absurd h63 hScNot63)
                  (fun v0' v1' v3' v4' v5' F Pheap hF hPh =>
                    hFb ab newReq bsTail v0' v1' v3' v4' v5' F Pheap hBsLen hTailLen hReqP hInv
                      hPNe0 hPEq hidx hSl hPtrBound hF hPh)
              · -- B67 (`size_to_class` -> in-place `B32` or fallback `B72`)
                intro hLeMin
                have hNewLtThr : newReq < Pure.MMAP_THRESHOLD := by
                  unfold Pure.MMAP_THRESHOLD; omega
                have hNewFit : 16 * offUnits + newReq + 4 ≤ g.stride := by
                  have : newReq ≤ (g.stride - Pure.IB) - Pure.UNIT * offUnits := Nat.le_trans hLeMin (Nat.min_le_left _ _)
                  unfold Pure.IB Pure.UNIT at this; omega
                have hReHeap :
                    (X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗
                     X86.ptsTo (ptr + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
                     X86.ptsTo (ptr + 0xfffffffffffffffc#64) .full [0#8] ∗
                     X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
                     X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
                     X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
                     X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
                     X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
                     X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st.secret) ∗
                     X86.ptsTo ma.base .full (AsmCore.leBytes64 st.secret) ∗
                     X86.ptsToU8 (g.slotEndAddr idx) .full 0#8 ∗ Psuf ∗ Rrest) ⊢
                    MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st := by
                  rw [hUnfoldHeap]; exact X86.pure_sepConj_intro_left hInvVa X86.Entails.rfl
                refine X86.Entails.trans (by sep_perm :
                  _ ⊢ ((X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗
                        X86.ptsTo (ptr + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
                        X86.ptsTo (ptr + 0xfffffffffffffffc#64) .full [0#8] ∗
                        X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
                        X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
                        X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
                        X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
                        X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
                        X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st.secret) ∗
                        X86.ptsTo ma.base .full (AsmCore.leBytes64 st.secret) ∗
                        X86.ptsToU8 (g.slotEndAddr idx) .full 0#8 ∗ Psuf ∗ Rrest) ∗ _)) ?_
                refine X86.Entails.trans (X86.sepConj_mono_left _ hReHeap) ?_
                refine X86.Entails.trans (by sep_perm :
                  _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗
                       RODataAtomLoaded debruijn32_3475Atom pl ∗
                       X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
                       (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser ∗
                        MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st) ∗
                       AllocatorExtraInv physAvail st ∗ ErrnoOwn tp)) ?_
                rw [hPostEq]
                exact realloc_size_to_class_b67_wp (cfg := mkCallCfg (some tp)) (ab := ab)
                  (onExit := fun o _ => runCfg.onExit o)
                  (post := fun rets => |==> (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ postRes newReq rets))
                  (v3 := .int .w64 (g.slotAddr idx)) (v2 := a5)
                  (Pheap := midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser ∗
                    MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st)
                  hInv hNewLtThr (hSym2 ab) (hSym6 ab)
                  (fun hSc48' => by
                    let postInner : List Val → X86.SepProp := fun rets =>
                      (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser) -∗
                      |==> (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ postRes newReq rets)
                    refine X86.Entails.trans (by sep_perm :
                      _ ⊢ ((midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser) ∗
                           (X86.ptsTo ptr .full bs ∗
                            X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
                            MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
                            AllocatorExtraInv physAvail st ∗ ErrnoOwn tp))) ?_
                    refine X86.Entails.trans (X86.sepConj_mono_right _
                      (realloc_inPlace_b32_wp (envCtx := envCtx ab) (cfg := mkCallCfg (some tp)) (ab := ab)
                        (onExit := fun o _ => runCfg.onExit o) (postRes := postInner)
                        hInv hVa hPEq hidx hSl hSc48' hBsLen hTailLen hGrow hNewLtThr hNewFit
                        fun hgPos' hInv' hVa' hNz hMod hVaB h64 hSlot hIdx' hSl' hTbl' =>
                          X86.Entails.trans (X86.sepImp_intro (by
                            let st' := Pure.inPlaceResizeState st gPos idx oldAid newReq offUnits
                            refine X86.Entails.trans (by sep_perm :
                              _ ⊢ (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
                                   (Fuser ∗ X86.ptsTo ptr .full bs ∗
                                    X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
                                    MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st' ∗
                                    AllocatorExtraInv physAvail st' ∗ ErrnoOwn tp))) ?_
                            refine X86.Entails.trans (X86.sepConj_mono_right _
                              (hInPlace newReq hBsLen hReqP hInv hVa hPEq hidx hSl hSc48' hNewLtThr hNewFit
                                hgPos' hInv' hVa' hNz hMod hVaB h64 hSlot hIdx' hSl' hTbl')) ?_
                            exact X86.bupd_frame_l _ _)) (X86.bupd_intro _))) ?_
                    exact wpBlockTerm_frame_bupd
                      (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser)
                      (fun rets => X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _))
                        (X86.sepImp_elim X86.Entails.rfl)) 32 _)
                  (fun v0' v1' v3' v4' v5' =>
                    X86.Entails.trans (by sep_perm)
                      (hFb ab newReq bsTail v0' v1' v3' v4' v5'
                        (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab)
                        (MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st)
                        hBsLen hTailLen hReqP hInv hPNe0 hPEq hidx hSl hPtrBound
                        (X86.bupd_intro _) (X86.bupd_intro _)))
            | _ => dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
          | _ => dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
        | _ => dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
      | _ => dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
  refine fnSpecAt_weaken_pre_same hWithMat rfl rfl rfl rfl rfl rfl (fun args => ?_)
  dsimp only
  rcases args with _ | ⟨a0, tl0⟩
  · dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
  · cases a0 with
    | int w0 p =>
      cases w0 with
      | w64 =>
        rcases tl0 with _ | ⟨a1, tl1⟩
        · dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
        · cases a1 with
          | int w1 newReqBv =>
            cases w1 with
            | w64 => dsimp only; sep_perm
            | _ => dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
          | _ => dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
      | _ => dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
    | _ => dsimp only; exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)

/-- End-to-end ProofLib V5 theorem for `__libc_realloc(ptr, newReq)` (`ptr ≠ 0`,
    `bs.length ≤ oldReq ≤ newReq ≤ maxReq`, `1 ≤ newReq`): handles all three live paths
    (in-place slack resize, `sc = 63` `mremap` grow, and `malloc + memcpy + free` fallback)
    over arbitrary `pl : LinkPlacement`. -/
public theorem libc_realloc_grow_open_fnSpecAt {runCfg : X86.RunCfg} {vg : VaGranularity}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tp ptr : BitVec 64} {bs : List (BitVec 8)}
    {oldReq physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    {gPos idx oldAid offUnits : Nat} {hgPos : gPos < st.groups.length}
    {sn mremapStack mallocStack memcpyStack freeStack maxReq : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hRodataSc : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hRodataDb : ctx ⊢ RODataAtomLoaded debruijn32_3475Atom pl)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_realloc", idx := 4 } 0) = false)
    (hMallocDef : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMremapDef : pl.isUndefWeakTarget (.sym "__mremap" false) = false)
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hFreeDef : pl.isUndefWeakTarget (.sym "__libc_free" false) = false)
    (hMaxBound : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hVgMax : Pure.MAX_MALLOC_REQ + 65536 ≤ vg.maxVmaBytes)
    (hSn80 : 80 ≤ sn)
    (hSnMremap : mremapStack + 80 ≤ sn)
    (hSnMalloc : mallocStack + 80 ≤ sn)
    (hSnMemcpy : memcpyStack + 80 ≤ sn)
    (hSnFree : freeStack + 80 ≤ sn)
    (hMremap : ∀ oldAddr oldSize newSize (mbs : List (BitVec 8)),
      FnSpecAt runCfg (pl.symAddr "__mremap") ctx
        { mremapMaymoveVmaFnSpecAt vg tp oldAddr oldSize newSize mbs with stackNeed := mremapStack })
    (hMalloc : FnSpecAt runCfg (pl.symAddr "__libc_malloc_impl") ctx
      (mallocOpenResFnSpec x86VmResources vg pl physAvail slotsAvail st
        (AllocatorExtraInv physAvail st) (reallocMallocExtraPost st) mallocStack maxReq))
    (hMemcpy : ∀ newPtr (bsAll : List (BitVec 8)),
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        { memcpyUninitFnSpec newPtr ptr .full bsAll with stackNeed := memcpyStack, tls := some tp })
    (hFree : ∀ st1 gPos1 idx1 off1 phys1 slots1 (hg1 : gPos1 < st1.groups.length),
      FnSpecAt runCfg (pl.symAddr "__libc_free") ctx
        (libcFreeOpenFnSpec vg pl tp phys1 slots1 st1 gPos1 idx1 oldAid oldReq off1 hg1 freeStack)) :
    FnSpecAt runCfg (pl.atomAddr libc_reallocAtomId) ctx
      (libcReallocGrowOpenFnSpec vg pl tp ptr bs oldReq physAvail slotsAvail st
        gPos idx oldAid offUnits hgPos sn maxReq) := by
  let calls : SymId → CallConvId → V4CallSpec X86.SepProp → Prop := fun s ccId sp =>
    (s = 5 ∧ ccId = ccSysv6 ∧ ∃ oldAddr oldSize newSize mbs,
      sp = (mremapMaymoveVmaFnSpecAt vg tp oldAddr oldSize newSize mbs).spec) ∨
    (s = 7 ∧ ccId = ccSysv6 ∧
      sp = { (mallocOpenResFnSpec x86VmResources vg pl physAvail slotsAvail st
        (AllocatorExtraInv physAvail st) (reallocMallocExtraPost st) 0 maxReq).spec with
        pre := fun args => |==> (mallocOpenResFnSpec x86VmResources vg pl physAvail slotsAvail st
          (AllocatorExtraInv physAvail st) (reallocMallocExtraPost st) 0 maxReq).spec.pre args }) ∨
    (s = 8 ∧ ccId = ccSysv6 ∧ ∃ newPtr bsAll,
      sp = (memcpyUninitFnSpec newPtr ptr .full bsAll).spec) ∨
    (s = 9 ∧ ccId = ccSysv6 ∧ ∃ (st1 : Pure.MallocngState) (gPos1 idx1 off1 phys1 slots1 : Nat)
        (hg1 : gPos1 < st1.groups.length),
      sp = { (libcFreeOpenFnSpec vg pl tp phys1 slots1 st1 gPos1 idx1 oldAid oldReq off1 hg1 0).spec with
        pre := fun args => |==> (libcFreeOpenFnSpec vg pl tp phys1 slots1 st1 gPos1 idx1 oldAid oldReq off1 hg1 0).spec.pre args
        post := fun args rets => ⌜rets.length = 1⌝ ∗
          (libcFreeOpenFnSpec vg pl tp phys1 slots1 st1 gPos1 idx1 oldAid oldReq off1 hg1 0).spec.post args rets })
  have hLower := libcRealloc_lower_of_calls (calls := calls) (tp := tp)
    hNoExt hCode hCtxDef hScDef hDbDef hMallocDef hErrnoDef hMremapDef hMemcpyDef hFreeDef
    hSn80 hSnMremap hSnMalloc hSnMemcpy hSnFree
    (fun s _ _ hCall => by
      rcases hCall with ⟨hS, _, _⟩ | ⟨hS, _, _⟩ | ⟨hS, _, _⟩ | ⟨hS, _, _⟩ <;> (subst hS; decide))
    (fun s ccId sp hCall => by
      rcases hCall with ⟨rfl, rfl, oldAddr, oldSize, newSize, mbs, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, newPtr, bsAll, rfl⟩ |
        ⟨rfl, rfl, st1, gPos1, idx1, off1, phys1, slots1, hg1, rfl⟩
      · refine ⟨rfl, ?_⟩
        simp only [libcReallocSymAddr, show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide, ↓reduceIte]
        exact hMremap oldAddr oldSize newSize mbs
      · refine ⟨rfl, ?_⟩
        simp only [libcReallocSymAddr, show (7 : Nat) ≠ 3 by decide, show (7 : Nat) ≠ 4 by decide,
          show (7 : Nat) ≠ 5 by decide, ↓reduceIte]
        intro rb retAddr cap hsp hdf hcap
        refine X86.Reaches.conseq
          (by
            dsimp only [tlsRes]
            refine X86.sepConj_mono_right _ ?_
            refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
            exact X86.Entails.of_eq (X86.emp_sepConj _).symm)
          (fun _ => X86.Entails.rfl)
          (FnSpecAt.bupd_pre hMalloc rb retAddr cap hsp hdf hcap)
      · refine ⟨rfl, ?_⟩
        simp only [libcReallocSymAddr, show (8 : Nat) ≠ 3 by decide, show (8 : Nat) ≠ 4 by decide,
          show (8 : Nat) ≠ 5 by decide, show (8 : Nat) ≠ 7 by decide, ↓reduceIte]
        exact hMemcpy newPtr bsAll
      · refine ⟨rfl, ?_⟩
        simp only [libcReallocSymAddr, show (9 : Nat) ≠ 3 by decide, show (9 : Nat) ≠ 4 by decide,
          show (9 : Nat) ≠ 5 by decide, show (9 : Nat) ≠ 7 by decide, show (9 : Nat) ≠ 8 by decide, ↓reduceIte]
        intro rb retAddr cap hsp hdf hcap
        refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _
          (X86.sepExists_mono fun rb' => X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.pure_sepConj_intro_left rfl X86.Entails.rfl)))))) ?_
        exact FnSpecAt.bupd_pre (hFree st1 gPos1 idx1 off1 phys1 slots1 hg1) rb retAddr cap hsp hdf hcap)
  let openPost : Nat → List Val → X86.SepProp := fun newReq rets =>
    match rets with
    | [.int .w64 newPtr] =>
      let physOut := physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq
      let slotsOut := slotsAvail - Pure.reallocSlotsCost newReq
      ∃ₛ (st' : Pure.MallocngState) (gPos' idx' newAid offUnits' : Nat),
        ∃ₛ (hgPos' : gPos' < st'.groups.length),
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newReq ≤ X86_USER_VA_LIMIT.toNat ∧
            newPtr.toNat + newReq ≤ 2 ^ 64 ∧
            newPtr = (st'.groups[gPos']'hgPos').slotAddr idx' +
              BitVec.ofNat 64 (Pure.UNIT * offUnits') ∧
            (∃ hidx' : idx' < (st'.groups[gPos']'hgPos').slots.length,
              (st'.groups[gPos']'hgPos').slots[idx']'hidx' =
                .userAlloc newAid newReq offUnits') ∧
            (newAid = oldAid ∨ st.allocTable newAid = none) ∧
            (∀ k, k ≠ oldAid → k ≠ newAid → st'.allocTable k = st.allocTable k) ∧
            (newAid ≠ oldAid → st'.allocTable oldAid = some []) ∧
            st'.allocTable newAid = some (Pure.encodeBlockInfo
              { ptr := newPtr, reqSize := newReq,
                groupId := (st'.groups[gPos']'hgPos').groupId,
                slotIdx := idx', offUnits := offUnits',
                sc := (st'.groups[gPos']'hgPos').sc,
                mapPages := (st'.groups[gPos']'hgPos').mapPages })⌝ ∗
          X86.ptsTo newPtr .full bs ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          MallocngHeapInv x86VmResources vg pl physOut slotsOut st' ∗
          AllocatorExtraInv physOut st' ∗
          ErrnoOwn tp
    | _ => ⌜False⌝
  have hCore := libc_realloc_grow_core_fnSpecAt (runCfg := runCfg) (vg := vg) (pl := pl) (ctx := ctx)
    (tp := tp) (ptr := ptr) (bs := bs) (oldReq := oldReq) (physAvail := physAvail)
    (slotsAvail := slotsAvail) (st := st) (gPos := gPos) (idx := idx) (oldAid := oldAid)
    (offUnits := offUnits) (hgPos := hgPos) (sn := sn)
    (envCtx := fun _ => { symAddr := libcReallocSymAddr pl, calls := calls, callsInd := fun _ _ _ => False })
    (Fuser := X86.emp)
    (reqPred := fun newReq =>
      oldReq ≤ newReq ∧ 1 ≤ newReq ∧ newReq ≤ maxReq ∧
      Pure.reallocPhysCost newReq ≤ physAvail ∧ Pure.reallocSlotsCost newReq ≤ slotsAvail)
    (postRes := openPost)
    hRodataSc hRodataDb hLower
    (fun _ => libcReallocSymAddr_1 hPl) (fun _ => libcReallocSymAddr_2 hPl) (fun _ => libcReallocSymAddr_6 pl)
    (fun _ oldAddr oldSize newSize mbs => Or.inl ⟨rfl, rfl, oldAddr, oldSize, newSize, mbs, rfl⟩)
    (fun newReq ⟨hGrow, hPos, hMax, hPhys, hSlots⟩ =>
      ⟨hGrow, hPos, Nat.le_trans hMax hMaxBound, by
        have hSlk := Pure.mmapAllocPageBytes_slack_lt_page newReq 4080
        omega, hPhys, hSlots⟩)
    (fun newReq _ ⟨hGrow, _, _, hPhys, _⟩ _ _ _ _ _ _ _ _
        hgPos' _ _ hPtrNz hPtrMod16 hPtrVa hPtr64 hPtrSlot hIdx' hSl' hTbl' => by
      dsimp only [openPost]
      rw [X86.emp_sepConj]
      have hBud := Pure.realloc_inplace_budget_le (oldReq := oldReq) (newReq := newReq) (slotsAvail := slotsAvail) hGrow hPhys
      refine X86.Entails.trans ?_ (X86.bupd_intro _)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ (Pure.inPlaceResizeState st gPos idx oldAid newReq offUnits))
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ gPos)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ idx)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ oldAid)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ offUnits)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ hgPos')
      refine X86.pure_sepConj_intro_left
        ⟨hPtrNz, hPtrMod16, hPtrVa, hPtr64, hPtrSlot, ⟨hIdx', hSl'⟩, Or.inl rfl,
         fun k hko _ => by rw [hTbl']; simp [hko],
         fun hne => absurd rfl hne, by rw [hTbl']; simp⟩ ?_
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono (mallocngHeapInv_mono hBud.1 hBud.2)
          (X86.sepConj_mono_left _ (allocatorExtraInv_mono hBud.1)))) )
    (fun newReq _ ⟨_, _, _, hPhys, _⟩ _ _ _ _ _ _ _ _ _ _ hDiffPhysLe _
        newBase _ _ _ hgPos' _ _ hNewPtrNz hNewPtrAl16 hNewPtrVa hNewPtr64 hNewPtrSlot hIdx' hSl' hTbl' _ => by
      dsimp only [openPost]
      rw [X86.emp_sepConj]
      have hPhysOutLe : physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq ≤
          physAvail - (Pure.mmapAllocPageBytes newReq (16 * offUnits) - (st.groups[gPos]'hgPos).mapPages * 4096) := by
        omega
      have hSlotsOutLe : slotsAvail - Pure.reallocSlotsCost newReq ≤ slotsAvail := by omega
      refine X86.Entails.trans ?_ (X86.bupd_intro _)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _
        (Pure.mremapResizeState st gPos newBase (Pure.mmapAllocPageBytes newReq (16 * offUnits) / 4096) oldAid newReq offUnits))
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ gPos)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ 0)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ oldAid)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ offUnits)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ hgPos')
      refine X86.pure_sepConj_intro_left
        ⟨hNewPtrNz, hNewPtrAl16, hNewPtrVa, hNewPtr64, hNewPtrSlot, ⟨hIdx', hSl'⟩, Or.inl rfl,
         fun k hko _ => by rw [hTbl']; simp [hko],
         fun hne => absurd rfl hne, by rw [hTbl']; simp⟩ ?_
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono (mallocngHeapInv_mono hPhysOutLe hSlotsOutLe)
          (X86.sepConj_mono_left _ (allocatorExtraInv_mono hPhysOutLe)))) )
    (fun ab newReq bsTail v0' v1' v3' v4' v5' F Pheap hBsLen hTailLen ⟨hGrow, hPos, hMax, hPhys, hSlots⟩
        hInv _ hPEq hidx hSl hPtrBound hF hPh => by
      have hNewLt64 : newReq < 2 ^ 64 := by unfold Pure.MAX_MALLOC_REQ at hMaxBound; omega
      have hPostMatch :
          (fun rets => |==> (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ openPost newReq rets)) =
          (fun rets => |==> (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
            (libcReallocGrowOpenFnSpec vg pl tp ptr bs oldReq physAvail slotsAvail st
              gPos idx oldAid offUnits hgPos 80 maxReq).spec.post
              [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 newReq)] rets)) := by
        funext rets
        cases rets with
        | nil => rfl
        | cons r rs =>
          cases r with
          | int w v =>
            cases w <;> cases rs <;>
              simp only [openPost, libcReallocGrowOpenFnSpec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
          | _ => rfl
      rw [hPostMatch]
      refine X86.Entails.trans (by rw [X86.emp_sepConj]; exact X86.Entails.rfl) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _
        (realloc_fallback_b72_wp
          (envCtx := { symAddr := libcReallocSymAddr pl, calls := calls, callsInd := fun _ _ _ => False })
          (cfg := mkCallCfg (some tp)) (ab := ab)
          (onExit := fun o _ => runCfg.onExit o)
          (v0 := v0') (v1 := v1') (v3 := v3') (v4 := v4') (v5 := v5')
          hInv hPEq hidx hSl hBsLen hTailLen hGrow hPos hMax hMaxBound hPhys hSlots
          hPtrBound
          (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
          (fun newPtr => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, newPtr, bs ++ bsTail, rfl⟩)))
          (fun st1 gPos1 idx1 off1 phys1 slots1 hg1 =>
            Or.inr (Or.inr (Or.inr ⟨rfl, rfl, st1, gPos1, idx1, off1, phys1, slots1, hg1, rfl⟩)))
          hPh)) ?_
      exact wpBlockTerm_frame_bupd F (fun rets =>
        X86.Entails.trans (X86.sepConj_mono_left _ hF) (X86.bupd_frame_r _ _)) 72 _)
  refine FnSpec.weaken (Nat.le_refl _) (fun args => ?_) (fun args rets => ?_) hCore
  · dsimp only [libcReallocGrowOpenFnSpec]
    rcases args with _ | ⟨a0, tl0⟩
    · exact X86.Entails.rfl
    · cases a0 with
      | int w0 p =>
        cases w0 with
        | w64 =>
          rcases tl0 with _ | ⟨a1, tl1⟩
          · exact X86.Entails.rfl
          · cases a1 with
            | int w1 newReqBv =>
              cases w1 with
              | w64 =>
                dsimp only
                rw [X86.sepConj_emp]
                refine X86.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ?_
                exact X86.pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ X86.Entails.rfl
              | _ => exact X86.Entails.rfl
            | _ => exact X86.Entails.rfl
        | _ => exact X86.Entails.rfl
      | _ => exact X86.Entails.rfl
  · dsimp only [libcReallocGrowOpenFnSpec, openPost]
    rcases args with _ | ⟨a0, tl0⟩
    · exact X86.Entails.rfl
    · rcases tl0 with _ | ⟨a1, tl1⟩
      · exact X86.Entails.rfl
      · cases a1 with
        | int w1 newReqBv =>
          cases w1 with
          | w64 =>
            rcases rets with _ | ⟨r0, tlR⟩
            · exact X86.Entails.rfl
            · cases r0 with
              | int wr newPtr =>
                cases wr with
                | w64 => rcases tlR with _ | ⟨_, _⟩ <;> exact X86.Entails.rfl
                | _ => exact X86.Entails.rfl
              | _ => exact X86.Entails.rfl
          | _ => exact X86.Entails.rfl
        | _ => exact X86.Entails.rfl

/-! ## 6. Open-Step `HeapP` / `VaGranularity` `P → Q → R` Theorems -/

/-- Drop `tls := some tp` to `tls := none` on an `FnSpecAt` when `ctx ⊢ tlsRes (some tp)`. -/
private theorem fnSpecAt_drop_tls {runCfg : X86.RunCfg} {addr tp : BitVec 64}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {fs : FnSpec}
    (hTls : ctx ⊢ tlsRes (some tp))
    (hNone : fs.tls = none := by rfl)
    (h : FnSpecAt runCfg addr ctx { fs with tls := some tp }) :
    FnSpecAt runCfg addr ctx fs := by
  intro rb retAddr cap hsp hdf hcap
  refine X86.Reaches.mono_pre ?_ (h rb retAddr cap hsp hdf hcap)
  dsimp only
  rw [hNone, tlsRes_none, X86.emp_sepConj]
  have hDup : ctx ⊢ (ctx ∗ tlsRes (some tp)) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx))
      (X86.sepConj_mono_right _ hTls)
  exact X86.Entails.trans (X86.sepConj_mono_left _ hDup) (by sep_perm)

private theorem fnSpecAt_exists_pre {α : Sort _} {runCfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} {sn : Nat} {tls : Option (BitVec 64)}
    {pre : α → List Val → X86.SepProp} {post : List Val → List Val → X86.SepProp}
    (h : ∀ x, FnSpecAt runCfg addr ctx
      { cc := sysv6Cc, stackNeed := sn, tls := tls,
        spec := { cc := ccSysv6, pre := pre x, post := post } }) :
    FnSpecAt runCfg addr ctx
      { cc := sysv6Cc, stackNeed := sn, tls := tls,
        spec := { cc := ccSysv6, pre := fun args => ∃ₛ x, pre x args, post := post } } := by
  intro rb retAddr cap hsp hdf hcap
  refine X86.Reaches.mono_pre ?_
    (X86.Reaches.exists_left fun x => h x rb retAddr cap hsp hdf hcap)
  dsimp only
  simp only [X86.sepExists_sepConj_right]
  exact X86.Entails.rfl

private theorem fnSpecAt_pure_pre {P : Prop} {runCfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} {sn : Nat} {tls : Option (BitVec 64)}
    {pre : List Val → X86.SepProp} {post : List Val → List Val → X86.SepProp}
    (h : P → FnSpecAt runCfg addr ctx
      { cc := sysv6Cc, stackNeed := sn, tls := tls,
        spec := { cc := ccSysv6, pre := pre, post := post } }) :
    FnSpecAt runCfg addr ctx
      { cc := sysv6Cc, stackNeed := sn, tls := tls,
        spec := { cc := ccSysv6, pre := fun args => ⌜P⌝ ∗ pre args, post := post } } := by
  intro rb retAddr cap hsp hdf hcap
  refine X86.Reaches.mono_pre ?_
    (X86.Reaches.pure_left fun hp => h hp rb retAddr cap hsp hdf hcap)
  dsimp only
  sep_perm

/-- Closed `B72 -> B73 -> B74` fallback path (`malloc` `P → Q`, `memcpy`, `free` `Q → R`, and
    `MallocngX86HeapPAt_mono hR_mono`) for `reallocGrowReqStepFnSpec`. -/
private theorem realloc_fallback_pqr_b72_wp
    {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop}
    {ghost : X86.GhostNatMapOps} {γ : ghost.GName}
    {P Q R : HeapStatePred} {tp ptr : BitVec 64} {bs bsTail : List (BitVec 8)}
    {oldReq newReq physAvail slotsAvail : Nat}
    {v0 v1 v3 v4 v5 : Val}
    (hR_mono : R.ShiftMono)
    (hPtrNz : ptr ≠ 0#64)
    (hBsLen : bs.length ≤ oldReq)
    (hTailLen : bsTail.length = oldReq - bs.length)
    (hGrow : oldReq ≤ newReq)
    (hPos : 1 ≤ newReq)
    (hNewLeMax : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hPhys : Pure.reallocPhysCost newReq ≤ physAvail)
    (hSlots : Pure.reallocSlotsCost newReq ≤ slotsAvail)
    (hPtrBound : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hCallMalloc : envCtx.calls 7 ccSysv6
      { (mallocReqStepFnSpec
          (MallocngX86HeapPAt ghost vg P pl tp γ)
          (MallocngX86HeapPAt ghost vg Q pl tp γ)
          (MallocngX86BlockP ghost γ)
          newReq physAvail slotsAvail 0).spec with
        pre := fun args => |==> (mallocReqStepFnSpec
          (MallocngX86HeapPAt ghost vg P pl tp γ)
          (MallocngX86HeapPAt ghost vg Q pl tp γ)
          (MallocngX86BlockP ghost γ)
          newReq physAvail slotsAvail 0).spec.pre args })
    (hCallMemcpy : ∀ newPtr,
      envCtx.calls 8 ccSysv6 (memcpyUninitFnSpec newPtr ptr .full (bs ++ bsTail)).spec)
    (hCallFree : envCtx.calls 9 ccSysv6
      { (freeStepFnSpec
          (MallocngX86HeapPAt ghost vg Q pl tp γ)
          (MallocngX86HeapPAt ghost vg R pl tp γ)
          (MallocngX86BlockP ghost γ)
          ptr oldReq (physAvail - Pure.mallocPhysCost newReq)
          (slotsAvail - Pure.mallocSlotsCost newReq) 0).spec with
        pre := fun args => |==> (freeStepFnSpec
          (MallocngX86HeapPAt ghost vg Q pl tp γ)
          (MallocngX86HeapPAt ghost vg R pl tp γ)
          (MallocngX86BlockP ghost γ)
          ptr oldReq (physAvail - Pure.mallocPhysCost newReq)
          (slotsAvail - Pure.mallocSlotsCost newReq) 0).spec.pre args
        post := fun args rets => ⌜rets.length = 1⌝ ∗
          (freeStepFnSpec
            (MallocngX86HeapPAt ghost vg Q pl tp γ)
            (MallocngX86HeapPAt ghost vg R pl tp γ)
            (MallocngX86BlockP ghost γ)
            ptr oldReq (physAvail - Pure.mallocPhysCost newReq)
            (slotsAvail - Pure.mallocSlotsCost newReq) 0).spec.post args rets })
    {Pheap : X86.SepProp}
    (hPheap : Pheap ⊢ |==> MallocngX86HeapPAt ghost vg P pl tp γ physAvail slotsAvail) :
    let post := fun rets => |==> (reallocGrowReqStepFnSpec vg
      (MallocngX86HeapPAt ghost vg P pl tp γ)
      (MallocngX86HeapPAt ghost vg R pl tp γ)
      (MallocngX86BlockP ghost γ)
      ptr bs oldReq newReq physAvail slotsAvail 80).spec.post
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 newReq)] rets
    (X86.ptsTo ptr .full bs ∗
     X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
     MallocngX86BlockP ghost γ ptr oldReq ∗
     Pheap) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 72
        [v0, v1, .int .w64 ptr, v3, v4, v5, .int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 (ptr + BitVec.ofNat 64 oldReq)] := by
  intro post
  have hBnds := Pure.realloc_fallback_budget_bounds (oldReq := oldReq) hPhys hSlots
  have hNewLt64 : newReq < 2 ^ 64 := by unfold Pure.MAX_MALLOC_REQ at hNewLeMax; omega
  have hOldLt64 : oldReq < 2 ^ 64 := by omega
  -- Step 1: `call 7 0` (`__libc_malloc_impl(newReq)` transitioning `P → Q`)
  wp_erased_enter
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit hCallMalloc
    (F := X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
          MallocngX86BlockP ghost γ ptr oldReq) ?_ ?_
  · change _ ⊢ (_ ∗ _)
    conv =>
      arg 2; arg 1
      simp only [mallocReqStepFnSpec, envGetList, envGet, List.map,
        L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
    refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm :
      _ = (Pheap ∗ (X86.ptsTo ptr .full bs ∗
           X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
           MallocngX86BlockP ghost γ ptr oldReq)))) ?_
    refine X86.sepConj_mono_left _ ?_
    refine X86.Entails.trans hPheap (X86.bupd_mono ?_)
    exact X86.pure_sepConj_intro_left ⟨trivial, hPos, hNewLeMax, hBnds.1, hBnds.2.1⟩ X86.Entails.rfl
  · intro retsM
    rcases retsM with _ | ⟨rm0, _ | _⟩
    · change (_ ∗ _) ⊢ _
      conv => arg 1; simp only [mallocReqStepFnSpec, mallocFnSpec, envGetList, envGet, List.map,
        L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact X86.pure_sepConj_elim_left False.elim
    · cases rm0 with
      | int wm newPtr =>
        cases wm with
        | w64 =>
          change (_ ∗ _) ⊢ _
          conv => arg 1; simp only [mallocReqStepFnSpec, mallocFnSpec, envGetList, envGet, List.map,
            L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
          rw [X86.sepConj_assoc]
          refine X86.pure_sepConj_elim_left fun ⟨hNewNz, hNewMod16, hNewVa, hNew64⟩ => ?_
          -- Check `newPtr != 0` at end of B72 -> jump to B73
          wp_erased_steps
          wp_erased_term
          have hNewEq0 : ((newPtr &&& newPtr) == 0#64) = false := by
            rw [BitVec.and_self]; exact beq_false_of_ne hNewNz
          simp only [L2.Fact.stepOp, L2.opMapVars, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
            List.length_nil, List.getD, List.getElem?_cons_zero,
            Option.getD_some, ↓reduceDIte, hNewEq0, Bool.false_eq_true, ↓reduceIte]
          -- Enter B73: compute `min(oldReq, newReq) = oldReq`, call `memcpy(newPtr, ptr, oldReq)`
          wp_erased_steps
          have hSub : ptr + BitVec.ofNat 64 oldReq - ptr = BitVec.ofNat 64 oldReq := by bv_omega
          have hNotUlt : (BitVec.ofNat 64 newReq).ult (BitVec.ofNat 64 oldReq) = false := by
            simp only [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hOldLt64, Nat.mod_eq_of_lt hNewLt64]
            exact decide_eq_false (by omega)
          have hFullLen : (bs ++ bsTail).length = oldReq := by simp [hTailLen]; omega
          have hJoinSrc : (X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail) ⊢
              X86.ptsTo ptr .full (bs ++ bsTail) := by
            rw [X86.ptsTo_append (by omega)]; exact X86.Entails.rfl
          have hSplitDst : X86.ptsToUninit newPtr newReq ⊢
              (X86.ptsToUninit newPtr (bs ++ bsTail).length ∗
               X86.ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq)) := by
            rw [hFullLen]
            have h := X86.ptsToUninit_add (addr := newPtr) (n := oldReq) (m := newReq - oldReq) (by omega)
            rw [Nat.add_sub_cancel' hGrow] at h
            rw [← h]; exact X86.Entails.rfl
          refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit (hCallMemcpy newPtr)
            (F := X86.ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq) ∗
                  MallocngX86BlockP ghost γ newPtr newReq ∗
                  MallocngX86BlockP ghost γ ptr oldReq ∗
                  MallocngX86HeapPAt ghost vg Q pl tp γ (physAvail - Pure.mallocPhysCost newReq)
                    (slotsAvail - Pure.mallocSlotsCost newReq)) ?_ ?_
          · change _ ⊢ (_ ∗ _)
            conv =>
              arg 2; arg 1
              simp only [memcpyUninitFnSpec, envGetList, envGet, List.map,
                L2.Fact.stepOp, L2.opMapVars, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
                List.length_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
                List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                evalCorePureOp, L2.cmpPredInvert, evalCmpPred, Val.asBool, Val.asInt, Val.ty,
                ↓reduceDIte, W.bits, hSub, hNotUlt, Bool.false_eq_true, ↓reduceIte,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOldLt64]
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ ((X86.ptsToUninit newPtr newReq ∗
                    (X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail)) ∗
                   (MallocngX86BlockP ghost γ newPtr newReq ∗
                    MallocngX86BlockP ghost γ ptr oldReq ∗
                    MallocngX86HeapPAt ghost vg Q pl tp γ (physAvail - Pure.mallocPhysCost newReq)
                      (slotsAvail - Pure.mallocSlotsCost newReq)))) ?_
            refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono hSplitDst hJoinSrc)) ?_
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ ((X86.ptsToUninit newPtr (bs ++ bsTail).length ∗ X86.ptsTo ptr .full (bs ++ bsTail)) ∗
                   (X86.ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq) ∗
                    MallocngX86BlockP ghost γ newPtr newReq ∗
                    MallocngX86BlockP ghost γ ptr oldReq ∗
                    MallocngX86HeapPAt ghost vg Q pl tp γ (physAvail - Pure.mallocPhysCost newReq)
                      (slotsAvail - Pure.mallocSlotsCost newReq)))) ?_
            exact X86.sepConj_mono_left _
              (X86.pure_sepConj_intro_left ⟨trivial, trivial, hFullLen.symm, by omega, by omega⟩ X86.Entails.rfl)
          · intro retsC
            change (_ ∗ _) ⊢ _
            conv => arg 1; simp only [memcpyUninitFnSpec]
            rw [X86.sepConj_assoc]
            refine X86.pure_sepConj_elim_left fun hRetsC => ?_
            subst hRetsC
            -- Step 3: `call 9 0` (`__libc_free(ptr)` transitioning `Q → R`)
            wp_erased_steps
            have hOldUninit : X86.ptsTo ptr .full (bs ++ bsTail) ⊢ |==> X86.ptsToUninit ptr oldReq := by
              rw [← hFullLen]; exact X86.ptsTo_to_uninit ptr (bs ++ bsTail)
            refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit hCallFree
              (F := X86.ptsTo newPtr .full (bs ++ bsTail) ∗
                    X86.ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq) ∗
                    MallocngX86BlockP ghost γ newPtr newReq) ?_ ?_
            · change _ ⊢ (_ ∗ _)
              conv =>
                arg 2; arg 1
                dsimp only
                simp only [freeStepFnSpec, freeFnSpec, envGetList, envGet, List.map,
                  L2.Fact.stepOp, L2.opMapVars, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
                  List.length_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
                  List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ ((X86.ptsTo ptr .full (bs ++ bsTail) ∗
                      (MallocngX86BlockP ghost γ ptr oldReq ∗
                       MallocngX86HeapPAt ghost vg Q pl tp γ (physAvail - Pure.mallocPhysCost newReq)
                         (slotsAvail - Pure.mallocSlotsCost newReq))) ∗
                     (X86.ptsTo newPtr .full (bs ++ bsTail) ∗
                      X86.ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq) ∗
                      MallocngX86BlockP ghost γ newPtr newReq))) ?_
              refine X86.sepConj_mono_left _ ?_
              refine X86.Entails.trans (X86.sepConj_mono_left _ hOldUninit) ?_
              refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
              exact X86.pure_sepConj_intro_left ⟨trivial, hPtrNz⟩ X86.Entails.rfl
            · intro retsF
              change (_ ∗ _) ⊢ _
              conv => arg 1; dsimp only; simp only [freeStepFnSpec, freeFnSpec]
              rw [X86.sepConj_assoc]
              refine X86.pure_sepConj_elim_left fun hRetsFLen => ?_
              rcases retsF with _ | ⟨rf0, _ | _⟩ <;> simp at hRetsFLen
              -- Step 4: Jump to B74 and return `newPtr`
              wp_erased_steps
              change _ ⊢ wpTerm x86V4Arch .erased envCtx 73
                (wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit) post post
                (Term.br 74 [29]) _
              wp_erased_term
              wp_erased_enter
              wp_erased_term
              dsimp only [post, reallocGrowReqStepFnSpec, reallocGrowFnSpec]
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
              have hNewPayload :
                  (X86.ptsTo newPtr .full (bs ++ bsTail) ∗
                   X86.ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq)) ⊢
                  |==> (X86.ptsTo newPtr .full bs ∗
                        X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length)) := by
                rw [X86.ptsTo_append (by omega)]
                refine X86.Entails.trans (X86.sepConj_mono_left _
                  (X86.sepConj_mono_right _ (X86.ptsTo_to_uninit _ bsTail))) ?_
                rw [X86.sepConj_assoc]
                refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _)) ?_
                refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
                refine X86.sepConj_mono_right _ ?_
                rw [hTailLen]
                have hA : newPtr + BitVec.ofNat 64 bs.length + BitVec.ofNat 64 (oldReq - bs.length) =
                    newPtr + BitVec.ofNat 64 oldReq := by
                  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hBsLen]
                have hJoinU := X86.ptsToUninit_add (addr := newPtr + BitVec.ofNat 64 bs.length)
                  (n := oldReq - bs.length) (m := newReq - oldReq) (by omega)
                rw [hA] at hJoinU
                rw [← hJoinU]
                have hSub : oldReq - bs.length + (newReq - oldReq) = newReq - bs.length := by omega
                rw [hSub]; exact X86.Entails.rfl
              have hHeapShrink :
                  MallocngX86HeapPAt ghost vg R pl tp γ
                    (physAvail - Pure.mallocPhysCost newReq + Pure.freePhysRefund oldReq)
                    (slotsAvail - Pure.mallocSlotsCost newReq) ⊢
                  MallocngX86HeapPAt ghost vg R pl tp γ
                    (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
                    (slotsAvail - Pure.reallocSlotsCost newReq) :=
                MallocngX86HeapPAt_mono hR_mono (by omega) hBnds.2.2.2
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ ((X86.ptsTo newPtr .full (bs ++ bsTail) ∗
                      X86.ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReq - oldReq)) ∗
                     MallocngX86BlockP ghost γ newPtr newReq ∗
                     MallocngX86HeapPAt ghost vg R pl tp γ
                       (physAvail - Pure.mallocPhysCost newReq + Pure.freePhysRefund oldReq)
                       (slotsAvail - Pure.mallocSlotsCost newReq))) ?_
              refine X86.Entails.trans (X86.sepConj_mono hNewPayload
                (X86.sepConj_mono_right _ hHeapShrink)) ?_
              refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
              refine X86.pure_sepConj_intro_left ⟨hNewNz, hNewMod16, hNewVa, hNew64⟩ ?_
              sep_perm
        | _ =>
          change (_ ∗ _) ⊢ _
          conv => arg 1; simp only [mallocReqStepFnSpec, mallocFnSpec, envGetList, envGet, List.map,
            L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          exact X86.pure_sepConj_elim_left False.elim
      | _ =>
        change (_ ∗ _) ⊢ _
        conv => arg 1; simp only [mallocReqStepFnSpec, mallocFnSpec, envGetList, envGet, List.map,
          L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        exact X86.pure_sepConj_elim_left False.elim
    · change (_ ∗ _) ⊢ _
      conv => arg 1; simp only [mallocReqStepFnSpec, mallocFnSpec, envGetList, envGet, List.map,
        L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact X86.pure_sepConj_elim_left False.elim

/-- Fixed-`newReq` open-step `HeapP` contract for `__libc_realloc(ptr, newReq)` (`ptr ≠ 0`,
    `oldReq ≤ newReq`), transitioning `MallocngX86HeapPAt ghost vg P → R`:
    - fallback `malloc` steps `P → Q` (`hMalloc`), `memcpy` copies `oldReq` bytes, and
      fallback `free` steps `Q → R` (`hFree`),
    - in-place slack resize preserves `P → R` via `hPR_inplace`,
    - `MMAP_SC` `mremap` resize preserves `P → R` via `hPR_mremap` for every `VaGranularity`
      satisfying `Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxVmaBytes`. -/
public theorem libc_realloc_grow_req_pqr_fnSpecAt {runCfg : X86.RunCfg} {vg : VaGranularity}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {ghost : X86.GhostNatMapOps} {γ : ghost.GName}
    {P Q R : HeapStatePred} {tp ptr : BitVec 64} {bs : List (BitVec 8)}
    {oldReq newReq physAvail slotsAvail sn mremapStack mallocStack memcpyStack freeStack : Nat}
    (hR_mono : R.ShiftMono)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hTls : ctx ⊢ tlsRes (some tp))
    (hCode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hRodataSc : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hRodataDb : ctx ⊢ RODataAtomLoaded debruijn32_3475Atom pl)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_realloc", idx := 4 } 0) = false)
    (hMallocDef : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMremapDef : pl.isUndefWeakTarget (.sym "__mremap" false) = false)
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hFreeDef : pl.isUndefWeakTarget (.sym "__libc_free" false) = false)
    (hSn80 : 80 ≤ sn)
    (hSnMremap : mremapStack + 80 ≤ sn)
    (hSnMalloc : mallocStack + 80 ≤ sn)
    (hSnMemcpy : memcpyStack + 80 ≤ sn)
    (hSnFree : freeStack + 80 ≤ sn)
    (hMremap : ∀ oldAddr oldSize newSize (mbs : List (BitVec 8)),
      FnSpecAt runCfg (pl.symAddr "mremap") ctx
        { mremapMaymoveVmaFnSpecAt vg tp oldAddr oldSize newSize mbs with stackNeed := mremapStack })
    (hMalloc :
      FnSpecAt runCfg (pl.symAddr "__libc_malloc_impl") ctx
        (mallocReqStepFnSpec
          (MallocngX86HeapPAt ghost vg P pl tp γ)
          (MallocngX86HeapPAt ghost vg Q pl tp γ)
          (MallocngX86BlockP ghost γ)
          newReq physAvail slotsAvail mallocStack))
    (hMemcpy : ∀ newPtr (bsAll : List (BitVec 8)),
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        { memcpyUninitFnSpec newPtr ptr .full bsAll with stackNeed := memcpyStack })
    (hFree :
      FnSpecAt runCfg (pl.symAddr "__libc_free") ctx
        (freeStepFnSpec
          (MallocngX86HeapPAt ghost vg Q pl tp γ)
          (MallocngX86HeapPAt ghost vg R pl tp γ)
          (MallocngX86BlockP ghost γ)
          ptr oldReq (physAvail - Pure.mallocPhysCost newReq)
          (slotsAvail - Pure.mallocSlotsCost newReq) freeStack))
    (hPR_inplace : ReallocInplaceReqStepAt vg P R ptr oldReq newReq physAvail slotsAvail)
    (hPR_mremap : ReallocMremapReqStepAt vg P R ptr oldReq newReq physAvail slotsAvail) :
    FnSpecAt runCfg (pl.atomAddr libc_reallocAtomId) ctx
      (reallocGrowReqStepFnSpec vg
        (MallocngX86HeapPAt ghost vg P pl tp γ)
        (MallocngX86HeapPAt ghost vg R pl tp γ)
        (MallocngX86BlockP ghost γ)
        ptr bs oldReq newReq physAvail slotsAvail sn) := by
  let calls : SymId → CallConvId → V4CallSpec X86.SepProp → Prop := fun s ccId sp =>
    (s = 5 ∧ ccId = ccSysv6 ∧ ∃ oldAddr oldSize newSize mbs,
      sp = (mremapMaymoveVmaFnSpecAt vg tp oldAddr oldSize newSize mbs).spec) ∨
    (s = 7 ∧ ccId = ccSysv6 ∧
      sp = { (mallocReqStepFnSpec
        (MallocngX86HeapPAt ghost vg P pl tp γ)
        (MallocngX86HeapPAt ghost vg Q pl tp γ)
        (MallocngX86BlockP ghost γ)
        newReq physAvail slotsAvail 0).spec with
        pre := fun args => |==> (mallocReqStepFnSpec
          (MallocngX86HeapPAt ghost vg P pl tp γ)
          (MallocngX86HeapPAt ghost vg Q pl tp γ)
          (MallocngX86BlockP ghost γ)
          newReq physAvail slotsAvail 0).spec.pre args }) ∨
    (s = 8 ∧ ccId = ccSysv6 ∧ ∃ newPtr bsAll,
      sp = (memcpyUninitFnSpec newPtr ptr .full bsAll).spec) ∨
    (s = 9 ∧ ccId = ccSysv6 ∧
      sp = { (freeStepFnSpec
        (MallocngX86HeapPAt ghost vg Q pl tp γ)
        (MallocngX86HeapPAt ghost vg R pl tp γ)
        (MallocngX86BlockP ghost γ)
        ptr oldReq (physAvail - Pure.mallocPhysCost newReq)
        (slotsAvail - Pure.mallocSlotsCost newReq) 0).spec with
        pre := fun args => |==> (freeStepFnSpec
          (MallocngX86HeapPAt ghost vg Q pl tp γ)
          (MallocngX86HeapPAt ghost vg R pl tp γ)
          (MallocngX86BlockP ghost γ)
          ptr oldReq (physAvail - Pure.mallocPhysCost newReq)
          (slotsAvail - Pure.mallocSlotsCost newReq) 0).spec.pre args
        post := fun args rets => ⌜rets.length = 1⌝ ∗
          (freeStepFnSpec
            (MallocngX86HeapPAt ghost vg Q pl tp γ)
            (MallocngX86HeapPAt ghost vg R pl tp γ)
            (MallocngX86BlockP ghost γ)
            ptr oldReq (physAvail - Pure.mallocPhysCost newReq)
            (slotsAvail - Pure.mallocSlotsCost newReq) 0).spec.post args rets })
  have hLower := libcRealloc_lower_of_calls (calls := calls) (tp := tp)
    hNoExt hCode hCtxDef hScDef hDbDef hMallocDef hErrnoDef hMremapDef hMemcpyDef hFreeDef
    hSn80 hSnMremap hSnMalloc hSnMemcpy hSnFree
    (fun s _ _ hCall => by
      rcases hCall with ⟨hS, _, _⟩ | ⟨hS, _, _⟩ | ⟨hS, _, _⟩ | ⟨hS, _, _⟩ <;> (subst hS; decide))
    (fun s ccId sp hCall => by
      rcases hCall with ⟨rfl, rfl, oldAddr, oldSize, newSize, mbs, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, newPtr, bsAll, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨rfl, ?_⟩
        simp only [libcReallocSymAddr, show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide, ↓reduceIte]
        rw [hPl.sym_mremap_alias]
        exact hMremap oldAddr oldSize newSize mbs
      · refine ⟨rfl, ?_⟩
        simp only [libcReallocSymAddr, show (7 : Nat) ≠ 3 by decide, show (7 : Nat) ≠ 4 by decide,
          show (7 : Nat) ≠ 5 by decide, ↓reduceIte]
        intro rb retAddr cap hsp hdf hcap
        refine X86.Reaches.conseq
          (by
            dsimp only [tlsRes]
            refine X86.sepConj_mono_right _ ?_
            refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
            exact X86.Entails.of_eq (X86.emp_sepConj _).symm)
          (fun _ => X86.Entails.rfl)
          (FnSpecAt.bupd_pre hMalloc rb retAddr cap hsp hdf hcap)
      · refine ⟨rfl, ?_⟩
        simp only [libcReallocSymAddr, show (8 : Nat) ≠ 3 by decide, show (8 : Nat) ≠ 4 by decide,
          show (8 : Nat) ≠ 5 by decide, show (8 : Nat) ≠ 7 by decide, ↓reduceIte]
        intro rb retAddr cap hsp hdf hcap
        refine X86.Reaches.conseq
          (by
            dsimp only [tlsRes]
            refine X86.sepConj_mono_right _ ?_
            refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
            exact X86.Entails.of_eq (X86.emp_sepConj _).symm)
          (fun _ => X86.Entails.rfl)
          (hMemcpy newPtr bsAll rb retAddr cap hsp hdf hcap)
      · refine ⟨rfl, ?_⟩
        simp only [libcReallocSymAddr, show (9 : Nat) ≠ 3 by decide, show (9 : Nat) ≠ 4 by decide,
          show (9 : Nat) ≠ 5 by decide, show (9 : Nat) ≠ 7 by decide, show (9 : Nat) ≠ 8 by decide, ↓reduceIte]
        intro rb retAddr cap hsp hdf hcap
        refine X86.Reaches.conseq
          (by
            dsimp only [tlsRes]
            refine X86.sepConj_mono_right _ ?_
            refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
            exact X86.Entails.of_eq (X86.emp_sepConj _).symm)
          (fun _ => X86.sepConj_mono_right _
            (X86.sepExists_mono fun rb' => X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                (X86.pure_sepConj_intro_left rfl X86.Entails.rfl))))))
          (FnSpecAt.bupd_pre hFree rb retAddr cap hsp hdf hcap))
  let reqPost : List Val → List Val → X86.SepProp :=
    (reallocGrowReqStepFnSpec vg
      (MallocngX86HeapPAt ghost vg P pl tp γ)
      (MallocngX86HeapPAt ghost vg R pl tp γ)
      (MallocngX86BlockP ghost γ)
      ptr bs oldReq newReq physAvail slotsAvail sn).spec.post
  refine fnSpecAt_drop_tls hTls rfl ?_
  -- Unpack `MallocngX86BlockP`, `MallocngX86HeapPAt`, ghost lookup, `MallocngStateInv`, and `hCap`
  let innerPre : Nat → Pure.BlockInfo → Pure.MallocngState → Nat → Nat → List Nat →
      List Val → X86.SepProp := fun oldAid info st physExtra slotsExtra retired args =>
    match args with
    | .int .w64 p :: .int .w64 newReqBv :: _ =>
      ⌜p = ptr ∧ newReqBv.toNat = newReq⌝ ∗
      X86.ptsTo ptr .full bs ∗
      X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      MallocngHeapInv x86VmResources vg pl (physAvail + physExtra) (slotsAvail + slotsExtra) st ∗
      AllocatorExtraInv (physAvail + physExtra) st ∗
      ErrnoOwn tp ∗
      (ghost.auth γ st.allocTable ∗
       sepList (fun aid => ghost.frag γ aid .full []) retired ∗
       ghost.frag γ oldAid .full (Pure.encodeBlockInfo info))
    | _ => ⌜False⌝
  let unpackCond : Nat → Pure.BlockInfo → Pure.MallocngState → Nat → Nat → Prop :=
    fun oldAid info st physExtra slotsExtra =>
      P st physAvail physExtra slotsAvail slotsExtra ∧
      ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + oldReq ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + oldReq ≤ 2 ^ 64 ∧
      info.ptr = ptr ∧ info.reqSize = oldReq ∧
      st.allocTable oldAid = some (Pure.encodeBlockInfo info) ∧
      Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        (physAvail + physExtra) ≤ X86_MAX_HEAP_PHYS_INIT ∧
      bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧ 1 ≤ newReq ∧
      newReq ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxVmaBytes ∧
      Pure.reallocPhysCost newReq ≤ physAvail ∧
      Pure.reallocSlotsCost newReq ≤ slotsAvail
  let sUnpacked : FnSpec :=
    { cc := sysv6Cc
      stackNeed := sn
      tls := some tp
      spec :=
        { cc := ccSysv6
          pre := fun args =>
            ∃ₛ (oldAid : Nat) (info : Pure.BlockInfo) (st : Pure.MallocngState)
              (physExtra slotsExtra : Nat) (retired : List Nat),
              ⌜unpackCond oldAid info st physExtra slotsExtra⌝ ∗
              innerPre oldAid info st physExtra slotsExtra retired args
          post := reqPost } }
  refine FnSpec.weaken (s := sUnpacked)
    (Nat.le_refl _) (fun args => ?_) (fun _ _ => X86.Entails.rfl)
    (fnSpecAt_exists_pre fun oldAid =>
     fnSpecAt_exists_pre fun info =>
     fnSpecAt_exists_pre fun st =>
     fnSpecAt_exists_pre fun physExtra =>
     fnSpecAt_exists_pre fun slotsExtra =>
     fnSpecAt_exists_pre fun retired =>
     fnSpecAt_pure_pre fun (hUnpack : unpackCond oldAid info st physExtra slotsExtra) => ?_)
  · dsimp only [reallocGrowReqStepFnSpec, MallocngX86BlockP, MallocngX86HeapPAt]
    rcases args with _ | ⟨a0, tl0⟩
    · exact X86.pure_elim False.elim
    · cases a0 with
      | int w0 p =>
        cases w0 with
        | w64 =>
          rcases tl0 with _ | ⟨a1, tl1⟩
          · exact X86.pure_elim False.elim
          · cases a1 with
            | int w1 newReqBv =>
              cases w1 with
              | w64 =>
                dsimp only
                refine X86.pure_sepConj_elim_left fun ⟨hp, hNewBv, hPtrNz, hBsLen, hGrow, hPos,
                    hNewLeMax, hNewVma, hPhys, hSlots⟩ => ?_
                simp only [X86.sepExists_sepConj_left, X86.sepExists_sepConj_right]
                refine X86.sepExists_elim fun st => X86.sepExists_elim fun physExtra =>
                  X86.sepExists_elim fun slotsExtra => X86.sepExists_elim fun retired =>
                  X86.sepExists_elim fun oldAid => X86.sepExists_elim fun info => ?_
                refine X86.Entails.trans (by sep_perm :
                  _ ⊢ (⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
                        ptr.toNat + oldReq ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + oldReq ≤ 2 ^ 64 ∧
                        info.ptr = ptr ∧ info.reqSize = oldReq⌝ ∗
                       ⌜P st physAvail physExtra slotsAvail slotsExtra⌝ ∗
                       (ghost.auth γ st.allocTable ∗
                        ghost.frag γ oldAid .full (Pure.encodeBlockInfo info)) ∗
                       MallocngHeapInv x86VmResources vg pl (physAvail + physExtra) (slotsAvail + slotsExtra) st ∗
                       AllocatorExtraInv (physAvail + physExtra) st ∗
                       X86.ptsTo ptr .full bs ∗
                       X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
                       sepList (fun aid => ghost.frag γ aid .full []) retired ∗
                       ErrnoOwn tp)) ?_
                refine X86.pure_sepConj_elim_left fun ⟨_, hPtrMod16, hPtrVa, hPtr64, hInfoPtr, hInfoReq⟩ => ?_
                refine X86.pure_sepConj_elim_left fun hP => ?_
                have hLookup := X86.extract_pers
                  (ghost.lookup (γ := γ) (m := st.allocTable) (k := oldAid)
                    (dq := .full) (bs := Pure.encodeBlockInfo info))
                have hExtractInv :
                    MallocngHeapInv x86VmResources vg pl (physAvail + physExtra) (slotsAvail + slotsExtra) st ⊢
                    ⌜Pure.MallocngStateInv st⌝ ∗
                    MallocngHeapInv x86VmResources vg pl (physAvail + physExtra) (slotsAvail + slotsExtra) st := by
                  unfold MallocngHeapInv
                  refine X86.pure_sepConj_elim_left fun h1 => ?_
                  exact X86.pure_sepConj_intro_left h1.1 (X86.pure_sepConj_intro_left h1 X86.Entails.rfl)
                have hExtractCap :
                    AllocatorExtraInv (physAvail + physExtra) st ⊢
                    ⌜4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
                      (physAvail + physExtra) ≤ X86_MAX_HEAP_PHYS_INIT⌝ ∗
                    AllocatorExtraInv (physAvail + physExtra) st := by
                  unfold AllocatorExtraInv
                  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) ?_
                  refine X86.pure_sepConj_elim_left fun h1 => ?_
                  refine X86.pure_sepConj_intro_left h1.1 ?_
                  refine X86.Entails.trans ?_ (X86.Entails.of_eq (X86.sepConj_comm _ _))
                  exact X86.pure_sepConj_intro_left h1 X86.Entails.rfl
                refine X86.Entails.trans (X86.sepConj_mono hLookup
                  (X86.sepConj_mono hExtractInv (X86.sepConj_mono_left _ hExtractCap))) ?_
                refine X86.Entails.trans (by sep_perm :
                  _ ⊢ (⌜st.allocTable oldAid = some (Pure.encodeBlockInfo info)⌝ ∗
                       ⌜Pure.MallocngStateInv st⌝ ∗
                       ⌜4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
                         (physAvail + physExtra) ≤ X86_MAX_HEAP_PHYS_INIT⌝ ∗
                       (X86.ptsTo ptr .full bs ∗
                        X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
                        MallocngHeapInv x86VmResources vg pl (physAvail + physExtra) (slotsAvail + slotsExtra) st ∗
                        AllocatorExtraInv (physAvail + physExtra) st ∗
                        ErrnoOwn tp ∗
                        (ghost.auth γ st.allocTable ∗
                         sepList (fun aid => ghost.frag γ aid .full []) retired ∗
                         ghost.frag γ oldAid .full (Pure.encodeBlockInfo info))))) ?_
                refine X86.pure_sepConj_elim_left fun hOldTbl => ?_
                refine X86.pure_sepConj_elim_left fun hInv => ?_
                refine X86.pure_sepConj_elim_left fun hCap => ?_
                refine X86.Entails.trans ?_ (X86.sepExists_intro _ oldAid)
                refine X86.Entails.trans ?_ (X86.sepExists_intro _ info)
                refine X86.Entails.trans ?_ (X86.sepExists_intro _ st)
                refine X86.Entails.trans ?_ (X86.sepExists_intro _ physExtra)
                refine X86.Entails.trans ?_ (X86.sepExists_intro _ slotsExtra)
                refine X86.Entails.trans ?_ (X86.sepExists_intro _ retired)
                refine X86.pure_sepConj_intro_left
                  ⟨hP, hPtrNz, hPtrMod16, hPtrVa, hPtr64, hInfoPtr, hInfoReq, hOldTbl, hInv, hCap,
                   hBsLen, hGrow, hPos, hNewLeMax, hNewVma, hPhys, hSlots⟩ ?_
                exact X86.pure_sepConj_intro_left ⟨hp, hNewBv⟩ X86.Entails.rfl
              | _ => exact X86.pure_elim False.elim
            | _ => exact X86.pure_elim False.elim
        | _ => exact X86.pure_elim False.elim
      | _ => exact X86.pure_elim False.elim
  · rcases hUnpack with ⟨hP, hPtrNz, hPtrMod16, hPtrVa, hPtr64, hInfoPtr, hInfoReq, hOldTbl,
      hInv, hCap, hBsLen, hGrow, hPos, hNewLeMax, hNewVma, hPhys, hSlots⟩
    have hNewLt64 : newReq < 2 ^ 64 := by unfold Pure.MAX_MALLOC_REQ at hNewLeMax; omega
    have hOldLt64 : oldReq < 2 ^ 64 := by omega
    obtain ⟨gPos, idx, hgPos, hidx, offUnits, _, hSl, hPEq, _⟩ :=
      Pure.lookupUserAlloc hInv (by rw [hInfoReq]; exact hOldLt64) hOldTbl
    rw [hInfoReq] at hSl
    rw [hInfoPtr] at hPEq
    let Fuser : X86.SepProp :=
      ghost.auth γ st.allocTable ∗
      sepList (fun aid => ghost.frag γ aid .full []) retired ∗
      ghost.frag γ oldAid .full (Pure.encodeBlockInfo info)
    let pqrPost : Nat → List Val → X86.SepProp := fun r rets =>
      reqPost [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 r)] rets
    have hCore := libc_realloc_grow_core_fnSpecAt (runCfg := runCfg) (vg := vg) (pl := pl) (ctx := ctx)
      (tp := tp) (ptr := ptr) (bs := bs) (oldReq := oldReq)
      (physAvail := physAvail + physExtra) (slotsAvail := slotsAvail + slotsExtra)
      (st := st) (gPos := gPos) (idx := idx) (oldAid := oldAid)
      (offUnits := offUnits) (hgPos := hgPos) (sn := sn)
      (envCtx := fun _ => { symAddr := libcReallocSymAddr pl, calls := calls, callsInd := fun _ _ _ => False })
      (Fuser := Fuser)
      (reqPred := fun r => r = newReq)
      (postRes := pqrPost)
      hRodataSc hRodataDb hLower
      (fun _ => libcReallocSymAddr_1 hPl) (fun _ => libcReallocSymAddr_2 hPl) (fun _ => libcReallocSymAddr_6 pl)
      (fun _ oldAddr oldSize newSize mbs => Or.inl ⟨rfl, rfl, oldAddr, oldSize, newSize, mbs, rfl⟩)
      (fun r hr => by subst r; exact ⟨hGrow, hPos, hNewLeMax, hNewVma, by omega, by omega⟩)
      (fun r _ hr _ _ hPEq' hidx' hSl' hSc48 hLtThr hFit hgPos' _ _
          hPtrNz' hPtrMod16' hPtrVa' hPtr64' _ _ _ hTbl' => by
        subst r
        dsimp only [pqrPost, reqPost, reallocGrowReqStepFnSpec, reallocGrowFnSpec]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
        let st' := Pure.inPlaceResizeState st gPos idx oldAid newReq offUnits
        let physOut := physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq
        let slotsOut := slotsAvail - Pure.reallocSlotsCost newReq
        let info' : Pure.BlockInfo :=
          { ptr := ptr, reqSize := newReq,
            groupId := (st'.groups[gPos]'hgPos').groupId,
            slotIdx := idx, offUnits := offUnits,
            sc := (st'.groups[gPos]'hgPos').sc,
            mapPages := (st'.groups[gPos]'hgPos').mapPages }
        have hBud := Pure.realloc_inplace_budget_le (oldReq := oldReq) (newReq := newReq)
          (slotsAvail := slotsAvail) hGrow hPhys
        have hR : R st' physOut (physAvail - physOut + physExtra)
            slotsOut (slotsAvail - slotsOut + slotsExtra) :=
          hPR_inplace st physExtra slotsExtra oldAid info gPos idx offUnits hgPos hidx'
            hInv (by rw [maxHeapPhysInit_eq]; omega) hP hOldTbl hInfoPtr hInfoReq
            (by simpa [Pure.UNIT] using hPEq') hSl' hSc48 hGrow (by omega)
            (by unfold Pure.MMAP_THRESHOLD at hLtThr; omega) hPhys hSlots
        have hPhysSum : physOut + (physAvail - physOut + physExtra) = physAvail + physExtra := by
          dsimp only [physOut]; omega
        have hSlotsSum : slotsOut + (slotsAvail - slotsOut + slotsExtra) = slotsAvail + slotsExtra := by
          dsimp only [slotsOut]; omega
        have hGhostUpd :
            (ghost.auth γ st.allocTable ∗ ghost.frag γ oldAid .full (Pure.encodeBlockInfo info)) ⊢
            |==> (ghost.auth γ st'.allocTable ∗ ghost.frag γ oldAid .full (Pure.encodeBlockInfo info')) := by
          rw [hTbl']
          exact ghost.update (Pure.encodeBlockInfo info) (Pure.encodeBlockInfo info')
        refine X86.Entails.trans (by dsimp only [Fuser]; sep_perm :
          _ ⊢ ((ghost.auth γ st.allocTable ∗ ghost.frag γ oldAid .full (Pure.encodeBlockInfo info)) ∗
               (X86.ptsTo ptr .full bs ∗
                X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
                sepList (fun aid => ghost.frag γ aid .full []) retired ∗
                MallocngHeapInv x86VmResources vg pl (physAvail + physExtra) (slotsAvail + slotsExtra) st' ∗
                AllocatorExtraInv (physAvail + physExtra) st' ∗
                ErrnoOwn tp))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hGhostUpd) ?_
        refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
        refine X86.pure_sepConj_intro_left ⟨hPtrNz', hPtrMod16', hPtrVa', hPtr64'⟩ ?_
        have hBlk : ghost.frag γ oldAid .full (Pure.encodeBlockInfo info') ⊢
            MallocngX86BlockP ghost γ ptr newReq := by
          unfold MallocngX86BlockP
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ oldAid)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ info')
          exact X86.pure_sepConj_intro_left
            ⟨hPtrNz', hPtrMod16', hPtrVa', hPtr64', rfl, rfl⟩ X86.Entails.rfl
        have hHp :
            (ghost.auth γ st'.allocTable ∗
             sepList (fun aid => ghost.frag γ aid .full []) retired ∗
             MallocngHeapInv x86VmResources vg pl (physAvail + physExtra) (slotsAvail + slotsExtra) st' ∗
             AllocatorExtraInv (physAvail + physExtra) st' ∗
             ErrnoOwn tp) ⊢
            MallocngX86HeapPAt ghost vg R pl tp γ physOut slotsOut := by
          unfold MallocngX86HeapPAt
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ (physAvail - physOut + physExtra))
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ (slotsAvail - slotsOut + slotsExtra))
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ retired)
          rw [hPhysSum, hSlotsSum]
          exact X86.pure_sepConj_intro_left hR X86.Entails.rfl
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo ptr .full bs ∗
               X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
               ghost.frag γ oldAid .full (Pure.encodeBlockInfo info') ∗
               (ghost.auth γ st'.allocTable ∗
                sepList (fun aid => ghost.frag γ aid .full []) retired ∗
                MallocngHeapInv x86VmResources vg pl (physAvail + physExtra) (slotsAvail + slotsExtra) st' ∗
                AllocatorExtraInv (physAvail + physExtra) st' ∗
                ErrnoOwn tp))) ?_
        exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono hBlk hHp)))
      (fun r _ hr _ _ h63 h0 hPEq0 hidx0 hSl0 hThr hOffLe hOldLeNew hDiffLe _
          newBase hNMin hNAlign hNVa hgPos' _ _ hNz hAl hVaB h64 _ _ _ hTbl' hPagesMul => by
        subst r
        dsimp only [pqrPost, reqPost, reallocGrowReqStepFnSpec, reallocGrowFnSpec]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
        let newLen := Pure.mmapAllocPageBytes newReq (16 * offUnits)
        let newPages := newLen / 4096
        let physDiff := newLen - (st.groups[gPos]'hgPos).mapPages * 4096
        let st' := Pure.mremapResizeState st gPos newBase newPages oldAid newReq offUnits
        let newPtr := newBase + BitVec.ofNat 64 (16 + 16 * offUnits)
        let physOut := physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq
        let slotsOut := slotsAvail - Pure.reallocSlotsCost newReq
        let info' : Pure.BlockInfo :=
          { ptr := newPtr, reqSize := newReq,
            groupId := (st'.groups[gPos]'hgPos').groupId,
            slotIdx := 0, offUnits := offUnits,
            sc := (st'.groups[gPos]'hgPos').sc,
            mapPages := (st'.groups[gPos]'hgPos').mapPages }
        have hNewLenLeVma : newPages * 4096 ≤ vg.maxVmaBytes := by
          rw [hPagesMul]
          exact Nat.le_trans (mmapAllocPageBytes_mono (Nat.le_refl _) (by omega : 16 * offUnits ≤ 4080)) hNewVma
        have hOldLenLeVma : (st.groups[gPos]'hgPos).mapPages * 4096 ≤ vg.maxVmaBytes :=
          Nat.le_trans hOldLeNew (by rw [← hPagesMul]; exact hNewLenLeVma)
        have hSlotDelta0 :
            AtomSep.vmaTokenSlotCost vg (newPages * 4096) -
            AtomSep.vmaTokenSlotCost vg ((st.groups[gPos]'hgPos).mapPages * 4096) = 0 := by
          rw [vmaTokenSlotCost_eq_two_of_le_maxVmaBytes hNewLenLeVma,
              vmaTokenSlotCost_eq_two_of_le_maxVmaBytes hOldLenLeVma]
        have hR0 : R st' (physAvail - physDiff) physExtra slotsAvail slotsExtra := by
          have h := hPR_mremap st physExtra slotsExtra oldAid info gPos offUnits hgPos hidx0
            newBase newPages hInv (by rw [maxHeapPhysInit_eq]; omega) hP hOldTbl hInfoPtr hInfoReq
            (by simpa [Pure.UNIT] using hPEq0) hSl0 h63 (by omega) hPagesMul hGrow hThr
            hNewLeMax hNewVma hPhys hSlots
            (by unfold Pure.PURE_MMAP_MIN_ADDR AsmCore.MMAP_MIN_ADDR at *; omega)
            (by unfold AsmCore.PAGE_SIZE; exact hNAlign)
            (by rw [hPagesMul]; exact hNVa)
          rw [hSlotDelta0, Nat.sub_zero] at h
          have hPM : newPages * 4096 = newLen := hPagesMul
          rw [hPM] at h
          exact h
        have hPhysMidSplit : physAvail + physExtra - physDiff = (physAvail - physDiff) + physExtra := by
          dsimp only [physDiff]; omega
        have hGhostUpd :
            (ghost.auth γ st.allocTable ∗ ghost.frag γ oldAid .full (Pure.encodeBlockInfo info)) ⊢
            |==> (ghost.auth γ st'.allocTable ∗ ghost.frag γ oldAid .full (Pure.encodeBlockInfo info')) := by
          rw [hTbl']
          exact ghost.update (Pure.encodeBlockInfo info) (Pure.encodeBlockInfo info')
        refine X86.Entails.trans (by dsimp only [Fuser]; sep_perm :
          _ ⊢ ((ghost.auth γ st.allocTable ∗ ghost.frag γ oldAid .full (Pure.encodeBlockInfo info)) ∗
               (X86.ptsTo newPtr .full bs ∗
                X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
                sepList (fun aid => ghost.frag γ aid .full []) retired ∗
                MallocngHeapInv x86VmResources vg pl (physAvail + physExtra - physDiff) (slotsAvail + slotsExtra) st' ∗
                AllocatorExtraInv (physAvail + physExtra - physDiff) st' ∗
                ErrnoOwn tp))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hGhostUpd) ?_
        refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
        refine X86.pure_sepConj_intro_left ⟨hNz, hAl, hVaB, h64⟩ ?_
        have hBlk : ghost.frag γ oldAid .full (Pure.encodeBlockInfo info') ⊢
            MallocngX86BlockP ghost γ newPtr newReq := by
          unfold MallocngX86BlockP
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ oldAid)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ info')
          exact X86.pure_sepConj_intro_left ⟨hNz, hAl, hVaB, h64, rfl, rfl⟩ X86.Entails.rfl
        have hHp :
            (ghost.auth γ st'.allocTable ∗
             sepList (fun aid => ghost.frag γ aid .full []) retired ∗
             MallocngHeapInv x86VmResources vg pl (physAvail + physExtra - physDiff) (slotsAvail + slotsExtra) st' ∗
             AllocatorExtraInv (physAvail + physExtra - physDiff) st' ∗
             ErrnoOwn tp) ⊢
            MallocngX86HeapPAt ghost vg R pl tp γ physOut slotsOut := by
          refine X86.Entails.trans ?_
            (MallocngX86HeapPAt_mono hR_mono (phys1 := physAvail - physDiff) (slots1 := slotsAvail)
              (by dsimp only [physOut, physDiff]; omega)
              (by dsimp only [slotsOut]; omega))
          unfold MallocngX86HeapPAt
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ physExtra)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ slotsExtra)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ retired)
          rw [← hPhysMidSplit]
          exact X86.pure_sepConj_intro_left hR0 X86.Entails.rfl
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo newPtr .full bs ∗
               X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
               ghost.frag γ oldAid .full (Pure.encodeBlockInfo info') ∗
               (ghost.auth γ st'.allocTable ∗
                sepList (fun aid => ghost.frag γ aid .full []) retired ∗
                MallocngHeapInv x86VmResources vg pl (physAvail + physExtra - physDiff) (slotsAvail + slotsExtra) st' ∗
                AllocatorExtraInv (physAvail + physExtra - physDiff) st' ∗
                ErrnoOwn tp))) ?_
        exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono hBlk hHp)))
      (fun ab r bsTail v0' v1' v3' v4' v5' F Pheap hBsLen' hTailLen hr _ _ _ _ _ hPtrBound hF hPh => by
        subst r
        let PheapPacked : X86.SepProp :=
          ghost.auth γ st.allocTable ∗
          sepList (fun aid => ghost.frag γ aid .full []) retired ∗
          Pheap ∗ AllocatorExtraInv (physAvail + physExtra) st ∗ ErrnoOwn tp
        have hPheapPacked : PheapPacked ⊢ |==> MallocngX86HeapPAt ghost vg P pl tp γ physAvail slotsAvail := by
          dsimp only [PheapPacked]
          refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_left _ hPh))) ?_
          refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.bupd_frame_r _ _))) ?_
          refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _)) ?_
          refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
          unfold MallocngX86HeapPAt
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ st)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ physExtra)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ slotsExtra)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ retired)
          exact X86.pure_sepConj_intro_left hP X86.Entails.rfl
        have hBlkOld : ghost.frag γ oldAid .full (Pure.encodeBlockInfo info) ⊢
            MallocngX86BlockP ghost γ ptr oldReq := by
          unfold MallocngX86BlockP
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ oldAid)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ info)
          exact X86.pure_sepConj_intro_left
            ⟨hPtrNz, hPtrMod16, hPtrVa, hPtr64, hInfoPtr, hInfoReq⟩ X86.Entails.rfl
        refine X86.Entails.trans (by dsimp only [Fuser, PheapPacked]; sep_perm :
          _ ⊢ (F ∗ (X86.ptsTo ptr .full bs ∗
               X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
               ghost.frag γ oldAid .full (Pure.encodeBlockInfo info) ∗
               PheapPacked))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hBlkOld)))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _
          (realloc_fallback_pqr_b72_wp
            (envCtx := { symAddr := libcReallocSymAddr pl, calls := calls, callsInd := fun _ _ _ => False })
            (cfg := mkCallCfg (some tp)) (ab := ab)
            (onExit := fun o _ => runCfg.onExit o)
            (v0 := v0') (v1 := v1') (v3 := v3') (v4 := v4') (v5 := v5')
            hR_mono hPtrNz hBsLen' hTailLen hGrow hPos hNewLeMax hPhys hSlots hPtrBound
            (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
            (fun newPtr => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, newPtr, bs ++ bsTail, rfl⟩)))
            (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
            hPheapPacked)) ?_
        exact wpBlockTerm_frame_bupd F (fun rets =>
          X86.Entails.trans (X86.sepConj_mono_left _ hF) (X86.bupd_frame_r _ _)) 72 _)
    refine FnSpec.weaken (Nat.le_refl _) (fun args => ?_) (fun args rets => ?_) hCore
    · rcases args with _ | ⟨a0, tl0⟩
      · exact X86.pure_elim False.elim
      · cases a0 with
        | int w0 p =>
          cases w0 with
          | w64 =>
            rcases tl0 with _ | ⟨a1, tl1⟩
            · exact X86.pure_elim False.elim
            · cases a1 with
              | int w1 newReqBv =>
                cases w1 with
                | w64 =>
                  dsimp only
                  refine X86.pure_sepConj_elim_left fun ⟨hp, hNewBv⟩ => ?_
                  exact X86.pure_sepConj_intro_left
                    ⟨hp, hPtrNz, by rw [hp]; exact hPEq, ⟨hidx, hSl⟩, hBsLen, hNewBv⟩ X86.Entails.rfl
                | _ => exact X86.pure_elim False.elim
              | _ => exact X86.pure_elim False.elim
          | _ => exact X86.pure_elim False.elim
        | _ => exact X86.pure_elim False.elim
    · rcases args with _ | ⟨a0, tl0⟩
      · exact X86.pure_elim False.elim
      · rcases tl0 with _ | ⟨a1, tl1⟩
        · exact X86.pure_elim False.elim
        · cases a1 with
          | int w1 newReqBv =>
            cases w1 with
            | w64 =>
              dsimp only [pqrPost, reqPost, reallocGrowReqStepFnSpec, reallocGrowFnSpec]
              rcases rets with _ | ⟨r0, tlR⟩
              · exact X86.Entails.rfl
              · cases r0 with
                | int wr newPtr =>
                  cases wr with
                  | w64 =>
                    rcases tlR with _ | ⟨_, _⟩
                    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt newReqBv.isLt]
                      exact X86.Entails.rfl
                    · exact X86.Entails.rfl
                  | _ => exact X86.Entails.rfl
                | _ => exact X86.Entails.rfl
            | _ => exact X86.Entails.rfl
          | _ => exact X86.Entails.rfl

/-- Universal (`oldReq ≤ newReq ≤ maxReq`) open-step `HeapP` / `VaGranularity` contract for
    `__libc_realloc(ptr, newReq)` (`ptr ≠ 0`) transitioning `MallocngX86HeapPAt ghost vg P → R`,
    stepping `P → Q` across fallback `__libc_malloc_impl`, `Q → R` across fallback `__libc_free`,
    and `P → R` directly across in-place slack resize (`ReallocInplaceStepAt`) and `mremap` grow
    (`ReallocMremapStepAt`). -/
public theorem libc_realloc_grow_pqr_fnSpecAt {runCfg : X86.RunCfg} {vg : VaGranularity}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {ghost : X86.GhostNatMapOps} {γ : ghost.GName}
    {P Q R : HeapStatePred} {tp ptr : BitVec 64} {bs : List (BitVec 8)}
    {oldReq physAvail slotsAvail sn mremapStack mallocStack memcpyStack freeStack maxReq : Nat}
    (hR_mono : R.ShiftMono)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hTls : ctx ⊢ tlsRes (some tp))
    (hMaxLe : maxReq ≤ maxMallocReqAt vg)
    (hMaxVma : Pure.mmapAllocPageBytes maxReq 4080 ≤ vg.maxVmaBytes)
    (hCode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hRodataSc : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hRodataDb : ctx ⊢ RODataAtomLoaded debruijn32_3475Atom pl)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_realloc", idx := 4 } 0) = false)
    (hMallocDef : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMremapDef : pl.isUndefWeakTarget (.sym "__mremap" false) = false)
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hFreeDef : pl.isUndefWeakTarget (.sym "__libc_free" false) = false)
    (hSn80 : 80 ≤ sn)
    (hSnMremap : mremapStack + 80 ≤ sn)
    (hSnMalloc : mallocStack + 80 ≤ sn)
    (hSnMemcpy : memcpyStack + 80 ≤ sn)
    (hSnFree : freeStack + 80 ≤ sn)
    (hMremap : ∀ oldAddr oldSize newSize (mbs : List (BitVec 8)),
      FnSpecAt runCfg (pl.symAddr "mremap") ctx
        { mremapMaymoveVmaFnSpecAt vg tp oldAddr oldSize newSize mbs with stackNeed := mremapStack })
    (hMalloc :
      FnSpecAt runCfg (pl.symAddr "__libc_malloc_impl") ctx
        (mallocStepFnSpec
          (MallocngX86HeapPAt ghost vg P pl tp γ)
          (MallocngX86HeapPAt ghost vg Q pl tp γ)
          (MallocngX86BlockP ghost γ)
          physAvail slotsAvail mallocStack maxReq))
    (hMemcpy : ∀ newPtr (bsAll : List (BitVec 8)),
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        { memcpyUninitFnSpec newPtr ptr .full bsAll with stackNeed := memcpyStack })
    (hFree : ∀ pa sa,
      FnSpecAt runCfg (pl.symAddr "__libc_free") ctx
        (freeStepFnSpec
          (MallocngX86HeapPAt ghost vg Q pl tp γ)
          (MallocngX86HeapPAt ghost vg R pl tp γ)
          (MallocngX86BlockP ghost γ)
          ptr oldReq pa sa freeStack))
    (hPR_inplace : ReallocInplaceStepAt vg P R oldReq physAvail slotsAvail)
    (hPR_mremap : ReallocMremapStepAt vg P R oldReq physAvail slotsAvail) :
    FnSpecAt runCfg (pl.atomAddr libc_reallocAtomId) ctx
      (reallocGrowStepFnSpec
        (MallocngX86HeapPAt ghost vg P pl tp γ)
        (MallocngX86HeapPAt ghost vg R pl tp γ)
        (MallocngX86BlockP ghost γ)
        ptr bs oldReq physAvail slotsAvail sn maxReq) := by
  refine FnSpec.weaken (Nat.le_refl _) (fun args => ?_) (fun _ _ => X86.Entails.rfl)
    (fnSpecAt_exists_pre fun newReq =>
     fnSpecAt_pure_pre fun (hNewLeMaxReq : newReq ≤ maxReq) =>
     libc_realloc_grow_req_pqr_fnSpecAt (vg := vg) (ghost := ghost) (γ := γ) (P := P) (Q := Q) (R := R)
       (newReq := newReq) hR_mono hNoExt hPl hTls hCode hRodataSc hRodataDb
       hCtxDef hScDef hDbDef hMallocDef hErrnoDef hMremapDef hMemcpyDef hFreeDef
       hSn80 hSnMremap hSnMalloc hSnMemcpy hSnFree hMremap
       (FnSpec.weaken (Nat.le_refl _) (fun margs => by
         dsimp only [mallocReqStepFnSpec, mallocStepFnSpec, mallocFnSpec]
         rcases margs with _ | ⟨a0, tl0⟩
         · exact X86.Entails.rfl
         · cases a0 with
           | int w0 reqBv =>
             cases w0 with
             | w64 =>
               refine X86.pure_sepConj_elim_left fun ⟨hEq, hPos, _, hPm, hSm⟩ => ?_
               rw [← hEq] at hPos hPm hSm hNewLeMaxReq
               exact X86.pure_sepConj_intro_left ⟨hPos, hNewLeMaxReq, hPm, hSm⟩ X86.Entails.rfl
             | _ => exact X86.Entails.rfl
           | _ => exact X86.Entails.rfl)
         (fun _ _ => X86.Entails.rfl) hMalloc)
       hMemcpy
       (hFree (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq))
       (reallocInplaceReqStepAt_of_step hPR_inplace)
       (reallocMremapReqStepAt_of_step (Nat.le_trans hNewLeMaxReq hMaxLe) hPR_mremap))
  dsimp only [reallocGrowStepFnSpec, reallocGrowReqStepFnSpec, reallocGrowFnSpec]
  rcases args with _ | ⟨a0, tl0⟩
  · exact X86.pure_elim False.elim
  · cases a0 with
    | int w0 p =>
      cases w0 with
      | w64 =>
        rcases tl0 with _ | ⟨a1, tl1⟩
        · exact X86.pure_elim False.elim
        · cases a1 with
          | int w1 newReqBv =>
            cases w1 with
            | w64 =>
              dsimp only
              refine X86.pure_sepConj_elim_left fun ⟨hp, hNz, hBsLen, hGrow, hPos, hLeMax, hPhys, hSlots⟩ => ?_
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ newReqBv.toNat)
              refine X86.pure_sepConj_intro_left hLeMax ?_
              exact X86.pure_sepConj_intro_left
                ⟨hp, rfl, hNz, hBsLen, hGrow, hPos,
                 Nat.le_trans hLeMax (Nat.le_trans hMaxLe (maxMallocReqAt_le_max vg)),
                 Nat.le_trans (mmapAllocPageBytes_mono hLeMax (Nat.le_refl _)) hMaxVma,
                 hPhys, hSlots⟩
                X86.Entails.rfl
            | _ => exact X86.pure_elim False.elim
          | _ => exact X86.pure_elim False.elim
      | _ => exact X86.pure_elim False.elim
    | _ => exact X86.pure_elim False.elim

/-- Granularity-parameterized `libc_realloc_grow_pqr_fnSpecAt` at `maxReq := maxMallocReqAt vg`
    for every `vg ≠ .mib64`. -/
public theorem libc_realloc_grow_pqr_at_fnSpecAt {runCfg : X86.RunCfg} {vg : VaGranularity}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {ghost : X86.GhostNatMapOps} {γ : ghost.GName}
    {P Q R : HeapStatePred} {tp ptr : BitVec 64} {bs : List (BitVec 8)}
    {oldReq physAvail slotsAvail sn mremapStack mallocStack memcpyStack freeStack : Nat}
    (hvg : vg ≠ .mib64)
    (hR_mono : R.ShiftMono)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hTls : ctx ⊢ tlsRes (some tp))
    (hCode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hRodataSc : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hRodataDb : ctx ⊢ RODataAtomLoaded debruijn32_3475Atom pl)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_realloc", idx := 4 } 0) = false)
    (hMallocDef : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMremapDef : pl.isUndefWeakTarget (.sym "__mremap" false) = false)
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hFreeDef : pl.isUndefWeakTarget (.sym "__libc_free" false) = false)
    (hSn80 : 80 ≤ sn)
    (hSnMremap : mremapStack + 80 ≤ sn)
    (hSnMalloc : mallocStack + 80 ≤ sn)
    (hSnMemcpy : memcpyStack + 80 ≤ sn)
    (hSnFree : freeStack + 80 ≤ sn)
    (hMremap : ∀ oldAddr oldSize newSize (mbs : List (BitVec 8)),
      FnSpecAt runCfg (pl.symAddr "mremap") ctx
        { mremapMaymoveVmaFnSpecAt vg tp oldAddr oldSize newSize mbs with stackNeed := mremapStack })
    (hMalloc :
      FnSpecAt runCfg (pl.symAddr "__libc_malloc_impl") ctx
        (mallocStepFnSpec
          (MallocngX86HeapPAt ghost vg P pl tp γ)
          (MallocngX86HeapPAt ghost vg Q pl tp γ)
          (MallocngX86BlockP ghost γ)
          physAvail slotsAvail mallocStack (maxMallocReqAt vg)))
    (hMemcpy : ∀ newPtr (bsAll : List (BitVec 8)),
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        { memcpyUninitFnSpec newPtr ptr .full bsAll with stackNeed := memcpyStack })
    (hFree : ∀ pa sa,
      FnSpecAt runCfg (pl.symAddr "__libc_free") ctx
        (freeStepFnSpec
          (MallocngX86HeapPAt ghost vg Q pl tp γ)
          (MallocngX86HeapPAt ghost vg R pl tp γ)
          (MallocngX86BlockP ghost γ)
          ptr oldReq pa sa freeStack))
    (hPR_inplace : ReallocInplaceStepAt vg P R oldReq physAvail slotsAvail)
    (hPR_mremap : ReallocMremapStepAt vg P R oldReq physAvail slotsAvail) :
    FnSpecAt runCfg (pl.atomAddr libc_reallocAtomId) ctx
      (reallocGrowStepFnSpecAt vg
        (MallocngX86HeapPAt ghost vg P pl tp γ)
        (MallocngX86HeapPAt ghost vg R pl tp γ)
        (MallocngX86BlockP ghost γ)
        ptr bs oldReq physAvail slotsAvail sn) :=
  libc_realloc_grow_pqr_fnSpecAt hR_mono hNoExt hPl hTls (Nat.le_refl _)
    (mmapAllocPageBytes_maxMallocReqAt_le_maxVmaBytes hvg)
    hCode hRodataSc hRodataDb hCtxDef hScDef hDbDef hMallocDef hErrnoDef hMremapDef
    hMemcpyDef hFreeDef hSn80 hSnMremap hSnMalloc hSnMemcpy hSnFree
    hMremap hMalloc hMemcpy hFree hPR_inplace hPR_mremap

/-- Single-invariant (`P = Q = R`) specialization of `libc_realloc_grow_pqr_fnSpecAt`. -/
public theorem libc_realloc_grow_p_fnSpecAt {runCfg : X86.RunCfg} {vg : VaGranularity}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {ghost : X86.GhostNatMapOps} {γ : ghost.GName}
    {P : HeapStatePred} {tp ptr : BitVec 64} {bs : List (BitVec 8)}
    {oldReq physAvail slotsAvail sn mremapStack mallocStack memcpyStack freeStack maxReq : Nat}
    (hP_mono : P.ShiftMono)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hTls : ctx ⊢ tlsRes (some tp))
    (hMaxLe : maxReq ≤ maxMallocReqAt vg)
    (hMaxVma : Pure.mmapAllocPageBytes maxReq 4080 ≤ vg.maxVmaBytes)
    (hCode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hRodataSc : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hRodataDb : ctx ⊢ RODataAtomLoaded debruijn32_3475Atom pl)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hDbDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_realloc", idx := 4 } 0) = false)
    (hMallocDef : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMremapDef : pl.isUndefWeakTarget (.sym "__mremap" false) = false)
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hFreeDef : pl.isUndefWeakTarget (.sym "__libc_free" false) = false)
    (hSn80 : 80 ≤ sn)
    (hSnMremap : mremapStack + 80 ≤ sn)
    (hSnMalloc : mallocStack + 80 ≤ sn)
    (hSnMemcpy : memcpyStack + 80 ≤ sn)
    (hSnFree : freeStack + 80 ≤ sn)
    (hMremap : ∀ oldAddr oldSize newSize (mbs : List (BitVec 8)),
      FnSpecAt runCfg (pl.symAddr "mremap") ctx
        { mremapMaymoveVmaFnSpecAt vg tp oldAddr oldSize newSize mbs with stackNeed := mremapStack })
    (hMalloc :
      FnSpecAt runCfg (pl.symAddr "__libc_malloc_impl") ctx
        (mallocFnSpec
          (MallocngX86HeapPAt ghost vg P pl tp γ)
          (MallocngX86BlockP ghost γ)
          physAvail slotsAvail mallocStack maxReq))
    (hMemcpy : ∀ newPtr (bsAll : List (BitVec 8)),
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        { memcpyUninitFnSpec newPtr ptr .full bsAll with stackNeed := memcpyStack })
    (hFree : ∀ pa sa,
      FnSpecAt runCfg (pl.symAddr "__libc_free") ctx
        (freeFnSpec
          (MallocngX86HeapPAt ghost vg P pl tp γ)
          (MallocngX86BlockP ghost γ)
          ptr oldReq pa sa freeStack))
    (hP_inplace : ReallocInplaceStepAt vg P P oldReq physAvail slotsAvail)
    (hP_mremap : ReallocMremapStepAt vg P P oldReq physAvail slotsAvail) :
    FnSpecAt runCfg (pl.atomAddr libc_reallocAtomId) ctx
      (reallocGrowFnSpec
        (MallocngX86HeapPAt ghost vg P pl tp γ)
        (MallocngX86BlockP ghost γ)
        ptr bs oldReq physAvail slotsAvail sn maxReq) :=
  libc_realloc_grow_pqr_fnSpecAt hP_mono hNoExt hPl hTls hMaxLe hMaxVma
    hCode hRodataSc hRodataDb hCtxDef hScDef hDbDef hMallocDef hErrnoDef hMremapDef
    hMemcpyDef hFreeDef hSn80 hSnMremap hSnMalloc hSnMemcpy hSnFree
    hMremap hMalloc hMemcpy hFree hP_inplace hP_mremap

end VerifiedLibraries.MallocngX86.Realloc
