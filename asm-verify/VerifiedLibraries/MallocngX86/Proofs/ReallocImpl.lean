/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Lowering.Cert
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.Deps
public import VerifiedLibraries.MallocngX86.Proofs.GetMeta
public import VerifiedLibraries.MallocngX86.Proofs.MallocImplEnframe
public import VerifiedLibraries.MallocngX86.Proofs.AlignedAlloc
public import VerifiedLibraries.MallocngX86.Proofs.FreeImpl
public import VerifiedLibraries.MallocngX86.Proofs.ReallocBase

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

set_option maxRecDepth 2000 in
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
          X86.anonRange g.groupAddr (g.mapPages * 4096) ∗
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
          X86.anonRange g.groupAddr (g.mapPages * 4096) ∗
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
                X86.anonRange g.groupAddr (g.mapPages * 4096) ∗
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

set_option maxRecDepth 4000 in
/-- `size_to_class(newReq)` + in-place vs fallback dispatch (`B67 -> B31 | B68..B70 -> B71 -> B32 | B72`)
    for `newReq < MMAP_THRESHOLD` and `newReq ≤ availSize`. -/
private theorem realloc_size_to_class_b67_wp
    {pl : LinkPlacement} {tp ptr : BitVec 64}
    {bs bsTail : List (BitVec 8)}
    {oldReq newReq physAvail : Nat}
    {st : Pure.MallocngState} {gPos idx offUnits : Nat}
    {hgPos : gPos < st.groups.length}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {post : List Val → X86.SepProp}
    {v2 v3 : Val} {Pheap : X86.SepProp}
    (hInv : Pure.MallocngStateInv st)
    (hNewLtThr : newReq < Pure.MMAP_THRESHOLD)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr debruijn32_3475AtomId)
    (hInPlace : (st.groups[gPos]'hgPos).sc < 48 →
      let g := st.groups[gPos]'hgPos
      let availSize := (g.stride - Pure.IB) - Pure.UNIT * offUnits
      (X86.ptsTo ptr .full bs ∗
       X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
       Pheap ∗
       AllocatorExtraInv physAvail st ∗
       ErrnoOwn tp) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 32
          [.int .w64 (g.slotEndAddr idx), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 availSize),
           .int .w64 (BitVec.ofNat 64 newReq)])
    (hFb : ∀ (v0' v1' v3' v4' v5' : Val),
      (X86.ptsTo ptr .full bs ∗
       X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
       Pheap ∗
       AllocatorExtraInv physAvail st ∗
       ErrnoOwn tp) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 72
          [v0', v1', .int .w64 ptr, v3', v4', v5', .int .w64 (BitVec.ofNat 64 newReq),
           .int .w64 (ptr + BitVec.ofNat 64 oldReq)]) :
    let g := st.groups[gPos]'hgPos
    let availSize := (g.stride - Pure.IB) - Pure.UNIT * offUnits
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     RODataAtomLoaded debruijn32_3475Atom pl ∗
     X86.ptsTo ptr .full bs ∗
     X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
     Pheap ∗
     AllocatorExtraInv physAvail st ∗
     ErrnoOwn tp) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 67
        [.int .w64 (g.slotEndAddr idx), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 availSize),
         .int .w64 (BitVec.ofNat 64 g.sc), v3, v2, .int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 (ptr + BitVec.ofNat 64 oldReq)] := by
  intro g availSize
  have hgw := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  have hScCases : g.sc < 48 ∨ g.sc = Pure.MMAP_SC := hgw.2.2.2.2.2.2.2.2.1
  -- Shared B71 dispatcher (`g.sc ≤ newSc` -> B32, else -> B72) for any `newSc ≤ 48`
  have hB71 : ∀ (newSc : Nat) (vq v3' v2' : Val), newSc ≤ 48 →
      (X86.ptsTo ptr .full bs ∗
       X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
       Pheap ∗
       AllocatorExtraInv physAvail st ∗
       ErrnoOwn tp) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 71
        [.int .w64 (BitVec.ofNat 64 newSc), vq, .int .w64 (g.slotEndAddr idx), .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 availSize), .int .w64 (BitVec.ofNat 64 g.sc), v3', v2',
         .int .w64 (BitVec.ofNat 64 newReq), .int .w64 (ptr + BitVec.ofNat 64 oldReq)] := by
    intro newSc vq v3' v2' hNewSc48
    wp_erased_steps
    wp_erased_term
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, W.bits]
    by_cases hCmp : (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 64 g.sc))).sle
        (BitVec.truncate 32 (BitVec.ofNat 64 newSc)) = true
    · simp only [hCmp, ↓reduceIte]
      have hSc48 : g.sc < 48 := by
        rcases hScCases with h48 | h63
        · exact h48
        · exfalso
          have h1 : BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 64 g.sc)) = 63#32 := by
            rw [h63]; decide
          have h2 : BitVec.truncate 32 (BitVec.ofNat 64 newSc) = BitVec.ofNat 32 newSc := by bv_omega
          rw [h1, h2] at hCmp
          have hI : (BitVec.ofNat 32 newSc).toInt = (newSc : Int) := by
            rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newSc < 2 ^ 32)]
            intro h; omega
          simp [BitVec.sle, hI] at hCmp; omega
      exact hInPlace hSc48
    · simp only [hCmp]
      exact hFb _ _ _ _ _
  -- Enter B67: compute `q = (newReq + 3) >> 4`, check `newReq + 3 ≤ 0x9f`
  have hNewLtThr' : newReq < 131052 := hNewLtThr
  have hQeq : (BitVec.ofNat 64 newReq + 3#64) >>> ((4#64).toNat % 64) = BitVec.ofNat 64 ((newReq + 3) / 16) := by
    change (BitVec.ofNat 64 newReq + 3#64) >>> 4 = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : newReq + 3 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (newReq + 3) / 16 < 2 ^ 64),
        Nat.shiftRight_eq_div_pow]
  wp_erased_steps
  wp_erased_term
  simp only [Bool.false_eq_true, ↓reduceIte, evalCorePureOp, evalBinOp, Val.asInt, W.bits,
    argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte,
    show (4#8).toNat = 4 from rfl, hQeq]
  by_cases hSmall : newReq + 3 ≤ 159
  · have hUle : (BitVec.ofNat 64 newReq + 3#64).ule 0x9f#64 = true := by
      simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : newReq + 3 < 2 ^ 64)]
      exact decide_eq_true (by omega)
    simp only [hUle, ↓reduceIte]
    -- B31: `newSc = (newReq + 3) / 16 + 1 ≤ 10 < 48` -> B71
    wp_erased_steps
    wp_erased_term
    have hZextSmall : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 ((newReq + 3) / 16) + 1#64)) =
        BitVec.ofNat 64 ((newReq + 3) / 16 + 1) := by bv_omega
    simp only [
      
      hZextSmall]
    refine X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _) (hB71 ((newReq + 3) / 16 + 1) _ v3 v2 (by omega)))
  · have hUle : (BitVec.ofNat 64 newReq + 3#64).ule 0x9f#64 = false := by
      simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : newReq + 3 < 2 ^ 64)]
      exact decide_eq_false (by omega)
    simp only [hUle, Bool.false_eq_true, ↓reduceIte]
    -- B68: `9 < q < 8191`, compute `k` from `debruijn32` (`3 ≤ k ≤ 12`), load `size_classes[(k-1)*4+1]`
    let q := (newReq + 3) / 16
    have hqLo : 9 < q := by dsimp only [q]; omega
    have hqHi : q < 8191 := by dsimp only [q]; omega
    have hBounds := Pure.sizeToClassFromQ_large_bounds hqLo hqHi
    let w1 : BitVec 32 := BitVec.ofNat 32 (q + 1)
    let dbIdx := Pure.sizeClassDebruijnIdx w1
    let kb : BitVec 8 := Pure.debruijn32Bytes.getD dbIdx 0#8
    have hDbLt : dbIdx < 32 := hBounds.1
    have hKLo : 3 ≤ kb.toNat := hBounds.2.1
    have hKHi : kb.toNat ≤ 12 := hBounds.2.2.1
    have hBase3 : (kb.toNat - 1) * 4 + 3 < 48 := hBounds.2.2.2.1
    have hAdd1 : BitVec.ofNat 64 ((newReq + 3) / 16) + 1#64 = BitVec.ofNat 64 (q + 1) := by
      dsimp only [q]; bv_omega
    have hTruncW1 : BitVec.truncate 32 (BitVec.ofNat 64 (q + 1)) = w1 := by
      dsimp only [w1]; bv_omega
    have hSmear := realloc_smear_p2_eq w1
    have hDbAddr : envCtx.symAddr 6 +
        BitVec.zeroExtend 64 ((Pure.sizeClassBitSmearP2 w1 * 0x076be629#32) >>> 27) =
        pl.atomAddr debruijn32_3475AtomId + BitVec.ofNat 64 dbIdx := by
      rw [hSym6]; congr 1
      dsimp only [dbIdx, Pure.sizeClassDebruijnIdx]
      have h32 : ∀ x : BitVec 32, BitVec.zeroExtend 64 x = BitVec.ofNat 64 x.toNat := fun x => by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
      exact h32 _
    -- Pull `debruijn32[dbIdx]` from persistent `RODataAtomLoaded debruijn32_3475Atom pl`
    wp_erased_enter
    repeat wp_erased_pure
    have hDupDb : RODataAtomLoaded debruijn32_3475Atom pl ⊢
        X86.ptsTo (pl.atomAddr debruijn32_3475AtomId + BitVec.ofNat 64 dbIdx) .discarded [kb] ∗
        RODataAtomLoaded debruijn32_3475Atom pl :=
      X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.sepConj_mono_left _ (rodata_debruijn32_3475_u8 pl hDbLt))
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hDupDb)) ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr debruijn32_3475AtomId + BitVec.ofNat 64 dbIdx) .discarded [kb] ∗
           (RODataAtomLoaded malloc_size_classesAtom pl ∗
            X86.ptsTo ptr .full bs ∗
            X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
            Pheap ∗
            AllocatorExtraInv physAvail st ∗
            ErrnoOwn tp ∗
            RODataAtomLoaded debruijn32_3475Atom pl))) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
      (a := pl.atomAddr debruijn32_3475AtomId + BitVec.ofNat 64 dbIdx) (dq := .discarded) (bs := [kb])
      ?_ (by simp [MemW.bytes]) ?_
    · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
        
        
        ]
      change envCtx.symAddr 6 + _ = _
      rw [hAdd1, hTruncW1, hSmear, hDbAddr]
    simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
    -- Continue B68 pure ops up to load `size_classes[(k-1)*4 + 1]`
    repeat wp_erased_pure
    have hKFacts := realloc_k_base_eq kb hKLo hKHi
    let base := (kb.toNat - 1) * 4
    have hSc1Addr : envCtx.symAddr 2 + BitVec.ofNat 64 (base + 1) <<< 1 =
        pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1)) := by
      rw [hSym2]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      dsimp only [base] at hBase3 ⊢
      rw [Nat.mod_eq_of_lt (by omega : (kb.toNat - 1) * 4 + 1 < 2 ^ 64), Nat.shiftLeft_eq]
      congr 1; omega
    have hDupSc1 : RODataAtomLoaded malloc_size_classesAtom pl ⊢
        X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded
          (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits (base + 1)))) ∗
        RODataAtomLoaded malloc_size_classesAtom pl :=
      X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _))
        (X86.sepConj_mono_left _ (rodata_size_classes_u16 pl (by dsimp only [base]; omega)))
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hDupSc1)) ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits (base + 1)))) ∗
           (RODataAtomLoaded malloc_size_classesAtom pl ∗
            X86.ptsTo ptr .full bs ∗
            X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
            Pheap ∗
            AllocatorExtraInv physAvail st ∗
            ErrnoOwn tp ∗
            X86.ptsTo (pl.atomAddr debruijn32_3475AtomId + BitVec.ofNat 64 dbIdx) .discarded [kb] ∗
            RODataAtomLoaded debruijn32_3475Atom pl))) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
      (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) (dq := .discarded)
      (bs := AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits (base + 1))))
      ?_ (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
    · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
        ]
      rw [hKFacts.1, hKFacts.2.1, hKFacts.2.2.1]
      exact hSc1Addr
    simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
    wp_erased_steps
    wp_erased_term
    simp only [
      
      
      
      hAdd1, hKFacts.1, hKFacts.2.1]
    -- Shared B70 helper for `cur ∈ {base, base + 2}` (`cur + 1 < 48`)
    have hB70 : ∀ (cur : Nat), cur + 1 < 48 →
        (RODataAtomLoaded malloc_size_classesAtom pl ∗
         X86.ptsTo ptr .full bs ∗
         X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
         Pheap ∗
         AllocatorExtraInv physAvail st ∗
         ErrnoOwn tp) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 70
          [.int .w64 (BitVec.ofNat 64 (cur + 1)), .int .w64 (BitVec.ofNat 64 (q + 1)),
           .int .w64 (g.slotEndAddr idx), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 availSize),
           .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 (BitVec.ofNat 64 cur),
           .int .w64 (envCtx.symAddr 2), .int .w64 (BitVec.ofNat 64 newReq),
           .int .w64 (ptr + BitVec.ofNat 64 oldReq)] := by
      intro cur hCur48
      wp_erased_enter
      repeat wp_erased_pure
      have hCurAddr : envCtx.symAddr 2 +
          BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cur)) <<< 1 =
          pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur) := by
        rw [hSym2]; congr 1
        have hSe : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cur)) = BitVec.ofNat 64 cur := by
          have hAll : ∀ c : Fin 48, BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.1)) =
              BitVec.ofNat 64 c.1 := by decide
          exact hAll ⟨cur, by omega⟩
        rw [hSe]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : cur < 2 ^ 64), Nat.shiftLeft_eq]
        congr 1; omega
      have hDupScC : RODataAtomLoaded malloc_size_classesAtom pl ⊢
          X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) .discarded
            (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits cur))) ∗
          RODataAtomLoaded malloc_size_classesAtom pl :=
        X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _))
          (X86.sepConj_mono_left _ (rodata_size_classes_u16 pl (by omega)))
      refine X86.Entails.trans (X86.sepConj_mono_left _ hDupScC) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) .discarded
               (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits cur))) ∗
             (X86.ptsTo ptr .full bs ∗
              X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
              Pheap ∗
              AllocatorExtraInv physAvail st ∗
              ErrnoOwn tp ∗
              RODataAtomLoaded malloc_size_classesAtom pl))) ?_
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
        (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) (dq := .discarded)
        (bs := AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits cur)))
        ?_ (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
      · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
          ]
        exact hCurAddr
      simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
      wp_erased_steps
      wp_erased_term
      simp only [
        
        W.bits]
      let carry := (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits cur))).ult (BitVec.ofNat 64 (q + 1))
      have hAdc : BitVec.zeroExtend 64
          (evalAdc W.w32 (BitVec.truncate 32 (BitVec.ofNat 64 (cur + 1))) 0#32 carry) =
          BitVec.ofNat 64 (cur + 1 + if carry then 1 else 0) := by
        have hAll : ∀ (c : Fin 48) (b : Bool),
            BitVec.zeroExtend 64 (evalAdc W.w32 (BitVec.truncate 32 (BitVec.ofNat 64 (c.1 + 1))) 0#32 b) =
            BitVec.ofNat 64 (c.1 + 1 + if b then 1 else 0) := by decide
        exact hAll ⟨cur, by omega⟩ carry
      rw [hAdc]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo ptr .full bs ∗
              X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
              Pheap ∗
              AllocatorExtraInv physAvail st ∗
              ErrnoOwn tp) ∗
             (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) .discarded
                (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits cur))) ∗
              RODataAtomLoaded malloc_size_classesAtom pl))) ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _)
        (hB71 (cur + 1 + if carry then 1 else 0) _ _ _ (by cases carry <;> simp <;> omega))
    -- Split `q + 1 ≤ size_classes[base + 1]` (True -> B70 with `base`, False -> B69 -> B70 with `base + 2`)
    have hBaseZextAll : ∀ b : Fin 48,
        BitVec.zeroExtend 64 (BitVec.ofNat 32 b.1) = BitVec.ofNat 64 b.1 ∧
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 b.1) + 1#64)) =
          BitVec.ofNat 64 (b.1 + 1) ∧
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 b.1)) + 2#32) =
          BitVec.ofNat 64 (b.1 + 2) ∧
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 b.1) + 3#64)) =
          BitVec.ofNat 64 (b.1 + 3) := by decide
    have hBZ := hBaseZextAll ⟨base, by dsimp only [base]; omega⟩
    by_cases hCmp1 : (BitVec.ofNat 64 (q + 1)).ule
        (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits (base + 1)))) = true
    · simp only [hCmp1, ↓reduceIte]
      rw [hBZ.2.1, hBZ.1]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((RODataAtomLoaded malloc_size_classesAtom pl ∗
              X86.ptsTo ptr .full bs ∗
              X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
              Pheap ∗
              AllocatorExtraInv physAvail st ∗
              ErrnoOwn tp) ∗
             (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded
                (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits (base + 1)))) ∗
              X86.ptsTo (pl.atomAddr debruijn32_3475AtomId + BitVec.ofNat 64 dbIdx) .discarded [kb] ∗
              RODataAtomLoaded debruijn32_3475Atom pl))) ?_
      exact X86.Entails.trans (X86.sepConj_elim_left _ _) (hB70 base (by omega))
    · simp only [hCmp1, Bool.false_eq_true, ↓reduceIte]
      wp_erased_steps
      wp_erased_term
      have hBZ1 : BitVec.zeroExtend 64 (BitVec.ofNat 32 ((kb.toNat - 1) * 4)) = BitVec.ofNat 64 base := hBZ.1
      have hBZ2 : BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ((kb.toNat - 1) * 4))) + 2#32) =
          BitVec.ofNat 64 (base + 2) := hBZ.2.2.1
      have hBZ3 : BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ((kb.toNat - 1) * 4)) + 3#64)) =
          BitVec.ofNat 64 (base + 3) := hBZ.2.2.2
      rw [hBZ2, hBZ3]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((RODataAtomLoaded malloc_size_classesAtom pl ∗
              X86.ptsTo ptr .full bs ∗
              X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
              Pheap ∗
              AllocatorExtraInv physAvail st ∗
              ErrnoOwn tp) ∗
             (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded
                (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits (base + 1)))) ∗
              X86.ptsTo (pl.atomAddr debruijn32_3475AtomId + BitVec.ofNat 64 dbIdx) .discarded [kb] ∗
              RODataAtomLoaded debruijn32_3475Atom pl))) ?_
      exact X86.Entails.trans (X86.sepConj_elim_left _ _) (hB70 (base + 2) (by omega))



/-! ## 4. `mremap` Grow Path (`B37..B48 -> B74 | B72`) -/

/-- `B46 -> B74` header-byte update kernel for `mremap`. -/
private theorem realloc_set_size_b46_wp
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop}
    {newPtr : BitVec 64} {hdrByte newHdrByte : BitVec 8} {hiVal : BitVec 64} {R : X86.SepProp}
    (hByteEq : BitVec.truncate 8 ((BitVec.zeroExtend 32 hdrByte &&& 0x1f#32) + BitVec.truncate 32 hiVal) = newHdrByte)
    (hFin : (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [newHdrByte] ∗ R) ⊢ post [.int .w64 newPtr]) :
    (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [hdrByte] ∗ R) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 46
        [.int .w64 hiVal, .int .w64 newPtr] := by
  wp_erased_steps
  rw [hByteEq]
  change _ ⊢ wpTerm x86V4Arch .erased envCtx 46
    (wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit) post post
    (Term.br 74 [11]) _
  wp_erased_term
  wp_erased_steps
  exact hFin

/-- `set_size` slack update kernel for `mremap` (`B44` -> `B48`/`B45` -> `B46` -> `B74`). -/
private theorem realloc_set_size_b44_wp
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop}
    {newPtr newSlotEnd : BitVec 64} {newReq rem idx : Nat}
    {hdrByte : BitVec 8} {Rextra : X86.SepProp}
    (hIdx : idx < 32)
    (hLo : (hdrByte &&& 0x1f#8) = BitVec.ofNat 8 idx)
    (hRemPos : 0 < rem)
    (hRemLt : rem < 2 ^ 31)
    (hEndEq : newSlotEnd = newPtr + BitVec.ofNat 64 (newReq + rem))
    (hPost :
      (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte idx rem] ∗
       activeSlotSuffixSep (newPtr + BitVec.ofNat 64 newReq) newSlotEnd rem ∗ Rextra) ⊢
        post [.int .w64 newPtr]) :
    (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [hdrByte] ∗
     X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq) rem ∗
     Rextra) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 44
        [.int .w64 (BitVec.ofNat 64 rem), .int .w64 newSlotEnd, .int .w64 newPtr] := by
  have hLo8 : BitVec.truncate 8 (BitVec.zeroExtend 32 hdrByte &&& 0x1f#32) = BitVec.ofNat 8 idx := by
    have hAll : ∀ b : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 32 b &&& 0x1f#32) = b &&& 0x1f#8 := by
      decide
    rw [hAll, hLo]
  have hTagByte : ∀ (hiVal : BitVec 64) (tag : Nat),
      tag < 8 →
      BitVec.truncate 8 (BitVec.truncate 32 hiVal) = BitVec.ofNat 8 (tag * 32) →
      BitVec.truncate 8 ((BitVec.zeroExtend 32 hdrByte &&& 0x1f#32) + BitVec.truncate 32 hiVal) =
        BitVec.ofNat 8 (idx ||| (tag <<< 5)) := by
    intro hiVal tag hTag hHi
    have hAdd : BitVec.truncate 8 ((BitVec.zeroExtend 32 hdrByte &&& 0x1f#32) + BitVec.truncate 32 hiVal) =
        BitVec.ofNat 8 idx + BitVec.ofNat 8 (tag * 32) := by
      rw [← hLo8, ← hHi]; bv_omega
    rw [hAdd]
    have hOr : idx ||| (tag <<< 5) = idx + tag * 32 := by
      have hAll : ∀ a : Fin 32, ∀ t : Fin 8, (a.1 ||| (t.1 <<< 5)) = a.1 + t.1 * 32 := by decide
      exact hAll ⟨idx, hIdx⟩ ⟨tag, hTag⟩
    rw [hOr, BitVec.ofNat_add]
  have hNegOff :
      newSlotEnd + BitVec.signExtend 64 (0#32 - BitVec.truncate 32 (BitVec.ofNat 64 rem)) =
        newPtr + BitVec.ofNat 64 newReq := by
    have hT : BitVec.truncate 32 (BitVec.ofNat 64 rem) = BitVec.ofNat 32 rem := by bv_omega
    have hSE : BitVec.signExtend 64 (0#32 - BitVec.ofNat 32 rem) = 0#64 - BitVec.ofNat 64 rem := by
      have h1 : (0#32 - BitVec.ofNat 32 rem).toNat = 2 ^ 32 - rem := by
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
      have h2 : (BitVec.signExtend 64 (0#32 - BitVec.ofNat 32 rem)).toNat = 2 ^ 64 - rem := by
        rw [BitVec.signExtend, BitVec.toNat_ofInt]
        have hI : (0#32 - BitVec.ofNat 32 rem).toInt = -(rem : Int) := by
          rw [BitVec.toInt_eq_toNat_cond, h1]
          split <;> omega
        rw [hI]; omega
      apply BitVec.eq_of_toNat_eq; rw [h2, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    rw [hT, hSE, hEndEq, BitVec.ofNat_add]; bv_omega
  -- Step `B44`: split first byte of `ptsToUninit (newPtr + newReq) rem`, store `0#8`
  have hSplit1 : X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq) rem =
      (X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq) 1 ∗
       X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq + 1#64) (rem - 1)) := by
    conv => lhs; rw [show rem = 1 + (rem - 1) by omega]
    exact X86.ptsToUninit_add (n := 1) (m := rem - 1) (by omega)
  rw [hSplit1]
  wp_erased_enter
  repeat wp_erased_pure
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, W.bits, hNegOff]
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq) 1 ∗
           (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [hdrByte] ∗
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq + 1#64) (rem - 1) ∗ Rextra))) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8)
      (a := newPtr + BitVec.ofNat 64 newReq) ?_ ?_
  · simp [envGet, List.getD, Val.as64]
  · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
      ProofLib.V4.Tactics.val_encodeLE_w8]
    wp_erased_steps
    wp_erased_term
    have hT32Rem : BitVec.truncate 32 (BitVec.ofNat 64 rem) = BitVec.ofNat 32 rem := by bv_omega
    by_cases hLe4 : rem ≤ 4
    · have hCond : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 rem)) 4#32 = true := by
        rw [hT32Rem, BitVec.sle_iff_toInt_le, BitVec.toInt_eq_toNat_cond, show (4#32).toInt = 4 from rfl]
        simp only [BitVec.toNat_ofNat]; split <;> omega
      simp only [show BitVec.truncate 32 4#64 = 4#32 from rfl, hCond, ↓reduceIte]
      -- Step `B48` -> `B46`
      wp_erased_steps
      wp_erased_term
      have hByteEq :
          BitVec.truncate 8
            ((BitVec.zeroExtend 32 hdrByte &&& 0x1f#32) +
             BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 rem) <<< 5#32))) =
          Pure.ibHdrByte idx rem := by
        unfold Pure.ibHdrByte Pure.ibHdrTag5
        simp only [hLe4, show (rem == 0) = false from beq_false_of_ne (by omega), Bool.false_eq_true, ↓reduceIte,
          Nat.mod_eq_of_lt hIdx]
        refine hTagByte (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 rem) <<< 5#32)) rem (by omega) ?_
        have hAll : ∀ r : Fin 5,
            BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 r.1) <<< 5#32))) =
            BitVec.ofNat 8 (r.1 * 32) := by decide
        exact hAll ⟨rem, by omega⟩
      refine X86.Entails.trans ?_
        (realloc_set_size_b46_wp hByteEq (R := activeSlotSuffixSep (newPtr + BitVec.ofNat 64 newReq) newSlotEnd rem ∗ Rextra) hPost)
      refine X86.Entails.of_eq ?_
      have hNe0 : (rem == 0) = false := beq_false_of_ne (by omega)
      unfold activeSlotSuffixSep
      simp only [hNe0, Bool.false_eq_true, ↓reduceIte, hLe4]
      change _ = (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [hdrByte] ∗
        ((X86.ptsTo (newPtr + BitVec.ofNat 64 newReq) .full [0#8] ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq + 1#64) (rem - 1)) ∗ Rextra))
      sep_perm
    · have hCond : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 rem)) 4#32 = false := by
        rw [hT32Rem, Bool.eq_false_iff]; intro h
        rw [BitVec.sle_iff_toInt_le, BitVec.toInt_eq_toNat_cond, show (4#32).toInt = 4 from rfl] at h
        simp only [BitVec.toNat_ofNat] at h; split at h <;> omega
      simp only [show BitVec.truncate 32 4#64 = 4#32 from rfl, hCond, Bool.false_eq_true, ↓reduceIte]
      have hByteEq5 :
          BitVec.truncate 8 ((BitVec.zeroExtend 32 hdrByte &&& 0x1f#32) + BitVec.truncate 32 0xffffffa0#64) =
          Pure.ibHdrByte idx rem := by
        unfold Pure.ibHdrByte Pure.ibHdrTag5
        simp only [hLe4, show (rem == 0) = false from beq_false_of_ne (by omega), Bool.false_eq_true, ↓reduceIte,
          Nat.mod_eq_of_lt hIdx]
        exact hTagByte 0xffffffa0#64 5 (by omega) (by decide)
      by_cases hEq5 : rem = 5
      · subst hEq5
        have hEnd4 : newSlotEnd + 0xfffffffffffffffc#64 = newPtr + BitVec.ofNat 64 newReq + 1#64 := by
          rw [hEndEq, BitVec.ofNat_add]; bv_omega
        have hEnd5 : newSlotEnd + 0xfffffffffffffffb#64 = newPtr + BitVec.ofNat 64 newReq := by
          rw [hEndEq, BitVec.ofNat_add]; bv_omega
        wp_erased_enter
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq + 1#64) 4 ∗
                 (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [hdrByte] ∗
                  X86.ptsTo (newPtr + BitVec.ofNat 64 newReq) .full [0#8] ∗ Rextra))) ?_
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w32)
            (a := newPtr + BitVec.ofNat 64 newReq + 1#64) ?_ ?_
        · simp [envGet, List.getD, Val.as64, hEnd4]
        · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
            ProofLib.V4.Tactics.val_encodeLE_w32]
          rw [← hEnd5]
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
              _ ⊢ (X86.ptsTo (newSlotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
                   (X86.ptsTo (newSlotEnd + 0xfffffffffffffffb#64 + 1#64) .full (AsmCore.leBytes32 (BitVec.truncate 32 5#64)) ∗
                    X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [hdrByte] ∗ Rextra))) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_pulled_erased (A := x86V4Arch) (w := .w8)
            (a := newSlotEnd + 0xfffffffffffffffb#64) (oldBs := [0#8])
            rfl rfl (by simp [envGet, List.getD, Val.as64]) rfl ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
            ProofLib.V4.Tactics.val_encodeLE_w8]
          wp_erased_steps
          wp_erased_term
          have hJoin5 :
              (X86.ptsTo (newSlotEnd - 5#64) .full [0#8] ∗
               X86.ptsTo (newSlotEnd - 4#64) .full (AsmCore.leBytes32 5#32)) =
              X86.ptsTo (newSlotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 5#32) := by
            rw [X86.ptsTo_append (by decide),
              show BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = 1#64 from rfl]
            have ha : newSlotEnd - 5#64 + 1#64 = newSlotEnd - 4#64 := by bv_omega
            rw [ha]
          have hE5 : newSlotEnd + 0xfffffffffffffffb#64 = newSlotEnd - 5#64 := by bv_omega
          have hE4 : newSlotEnd + 0xfffffffffffffffb#64 + 1#64 = newSlotEnd - 4#64 := by bv_omega
          refine X86.Entails.trans ?_
            (realloc_set_size_b46_wp hByteEq5 (R := activeSlotSuffixSep (newPtr + BitVec.ofNat 64 newReq) newSlotEnd 5 ∗ Rextra) hPost)
          refine X86.Entails.of_eq ?_
          unfold activeSlotSuffixSep
          simp only [show (5 == 0) = false from rfl, Bool.false_eq_true, show ¬(5 ≤ 4) by omega,
            show (5 == 5) = true from rfl, ↓reduceIte]
          rw [← hJoin5, hE4, hE5]
          have hT : BitVec.truncate 32 (BitVec.ofNat 64 5) = 5#32 := rfl
          rw [hT]; sep_perm
      · -- `rem ≥ 6`
        have hGe6 : 6 ≤ rem := by omega
        have hSplit :
            X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq + 1#64) (rem - 1) =
            (X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq + 1#64) (rem - 6) ∗
             X86.ptsToUninit (newSlotEnd + 0xfffffffffffffffb#64) 1 ∗
             X86.ptsToUninit (newSlotEnd + 0xfffffffffffffffc#64) 4) := by
          conv => lhs; rw [show rem - 1 = (rem - 6) + (1 + 4) by omega]
          rw [X86.ptsToUninit_add (n := rem - 6) (m := 1 + 4) (by omega),
              X86.ptsToUninit_add (n := 1) (m := 4) (by omega)]
          have ha5 : newPtr + BitVec.ofNat 64 newReq + 1#64 + BitVec.ofNat 64 (rem - 6) =
              newSlotEnd + 0xfffffffffffffffb#64 := by
            rw [hEndEq, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
              show newReq + rem = (newReq + (1 + (rem - 6))) + 5 by omega,
              BitVec.add_assoc newPtr, BitVec.ofNat_add (newReq + (1 + (rem - 6))) 5,
              BitVec.add_assoc (BitVec.ofNat 64 _), show (5#64 + 0xfffffffffffffffb#64) = 0#64 from rfl,
              BitVec.add_zero]
          have ha4 : newSlotEnd + 0xfffffffffffffffb#64 + 1#64 = newSlotEnd + 0xfffffffffffffffc#64 := by
            rw [BitVec.add_assoc]; rfl
          rw [ha5, ha4]
        rw [hSplit]
        wp_erased_enter
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsToUninit (newSlotEnd + 0xfffffffffffffffc#64) 4 ∗
                 (X86.ptsToUninit (newSlotEnd + 0xfffffffffffffffb#64) 1 ∗
                  X86.ptsTo (newPtr + BitVec.ofNat 64 newReq) .full [0#8] ∗
                  X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq + 1#64) (rem - 6) ∗
                  X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [hdrByte] ∗ Rextra))) ?_
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w32)
            (a := newSlotEnd + 0xfffffffffffffffc#64) ?_ ?_
        · simp [envGet, List.getD, Val.as64]
        · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
            ProofLib.V4.Tactics.val_encodeLE_w32, hT32Rem]
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
              _ ⊢ (X86.ptsToUninit (newSlotEnd + 0xfffffffffffffffb#64) 1 ∗
                   (X86.ptsTo (newSlotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 rem)) ∗
                    X86.ptsTo (newPtr + BitVec.ofNat 64 newReq) .full [0#8] ∗
                    X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq + 1#64) (rem - 6) ∗
                    X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [hdrByte] ∗ Rextra))) ?_
          refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8)
              (a := newSlotEnd + 0xfffffffffffffffb#64) ?_ ?_
          · simp [envGet, List.getD, Val.as64]
          · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
              ProofLib.V4.Tactics.val_encodeLE_w8]
            wp_erased_steps
            wp_erased_term
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [hdrByte] ∗
                   (X86.ptsTo (newPtr + BitVec.ofNat 64 newReq) .full [0#8] ∗
                    X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq + 1#64) (rem - 6) ∗
                    (X86.ptsTo (newSlotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
                     X86.ptsTo (newSlotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 rem))) ∗
                    Rextra))) ?_
            refine realloc_set_size_b46_wp hByteEq5 ?_
            rw [enframe_pack_footer5]
            refine X86.Entails.trans (X86.Entails.of_eq ?_) hPost
            have hNe0 : (rem == 0) = false := beq_false_of_ne (by omega)
            have hNe5 : (rem == 5) = false := beq_false_of_ne hEq5
            unfold activeSlotSuffixSep
            simp only [hNe0, hNe5, Bool.false_eq_true, ↓reduceIte, hLe4]
            sep_perm



set_option maxRecDepth 4000 in
private theorem realloc_mremap_b43_wp
    {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop}
    {tp : BitVec 64} {bs bsTail : List (BitVec 8)}
    {oldReq newReq physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    {gPos oldAid offUnits : Nat}
    {newBase : BitVec 64} {pad3 offPad sufMid : List (BitVec 8)}
    {physMid : Nat} {FAlloca FAllocaOut : X86.SepProp}
    {postRes : List Val → X86.SepProp}
    (hgPos : gPos < st.groups.length)
    (hInv : Pure.MallocngStateInv st)
    (hVa : X86VaBounds st)
    (hidx : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hSl : (st.groups[gPos]'hgPos).slots[0]'hidx = .userAlloc oldAid oldReq offUnits)
    (hBsLen : bs.length ≤ oldReq)
    (hTailLen : bsTail.length = oldReq - bs.length)
    (hGrow : oldReq ≤ newReq)
    (hNewLt64 : newReq < 2 ^ 64)
    (hSc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hLast0 : (st.groups[gPos]'hgPos).lastIdx = 0)
    (hMpPos : 0 < (st.groups[gPos]'hgPos).mapPages)
    (hFitOld : 16 * offUnits + oldReq + 4 ≤ (st.groups[gPos]'hgPos).stride)
    (hOldLeNew : (st.groups[gPos]'hgPos).mapPages * 4096 ≤ Pure.mmapAllocPageBytes newReq (16 * offUnits))
    (hNewLe36 : Pure.mmapAllocPageBytes newReq (16 * offUnits) ≤ 2 ^ 36)
    (hDiffLePhys : Pure.mmapAllocPageBytes newReq (16 * offUnits) - (st.groups[gPos]'hgPos).mapPages * 4096 ≤ physAvail)
    (hCap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤ X86_MAX_HEAP_PHYS_INIT ∧
      (0 < st.availMetaAreas → st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat) ∧
      st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (hVaG : (st.groups[gPos]'hgPos).groupAddr.toNat + (st.groups[gPos]'hgPos).mapPages * 4096 ≤ X86_USER_VA_LIMIT.toNat)
    (hNewLenMask : (BitVec.ofNat 64 (16 * offUnits + newReq + 0x1013) &&& 0xfffffffffffff000#64) =
      BitVec.ofNat 64 (Pure.mmapAllocPageBytes newReq (16 * offUnits)))
    (hNMin : AsmCore.MMAP_MIN_ADDR ≤ newBase.toNat)
    (hNAlign : newBase.toNat % 4096 = 0)
    (hNVa : newBase.toNat + Pure.mmapAllocPageBytes newReq (16 * offUnits) ≤ X86_USER_VA_LIMIT.toNat)
    (hPhysMidEq : physMid = physAvail - (Pure.mmapAllocPageBytes newReq (16 * offUnits) - (st.groups[gPos]'hgPos).mapPages * 4096))
    (hPad3 : pad3.length = 3)
    (hOffPad : offPad.length = (if offUnits == 0 then 0 else Pure.UNIT * offUnits - 4))
    (hSufMid : sufMid.length =
      (let g := st.groups[gPos]'hgPos
       let r := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
       if r == 0 then 0 else if r ≤ 4 then r - 1 else if r == 5 then 0 else r - 6))
    (hFAlloca : FAlloca ⊢ |==> FAllocaOut)
    (hPost :
      let newLen := Pure.mmapAllocPageBytes newReq (16 * offUnits)
      let newPages := newLen / 4096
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
          (FAllocaOut ∗
           X86.ptsTo newPtr .full bs ∗
           X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
           MallocngHeapInv x86VmResources vg pl physMid slotsAvail st' ∗
           AllocatorExtraInv physMid st' ∗
           ErrnoOwn tp) ⊢ |==> postRes [.int .w64 newPtr]) :
    let g := st.groups[gPos]'hgPos
    let newLen := Pure.mmapAllocPageBytes newReq (16 * offUnits)
    let fullBs := mmap63ContigBytes g oldReq offUnits pad3 offPad sufMid bs bsTail
    let post := fun rets => |==> postRes rets
    (FAlloca ∗
     X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
     X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
     X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
     X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
     X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
     X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
     X86.ptsTo newBase .full (fullBs.take newLen) ∗
     X86.ptsToUninit (newBase + BitVec.ofNat 64 (min fullBs.length newLen))
       (newLen - min fullBs.length newLen) ∗
     X86.anonRange newBase newLen ∗
     X86.vmaTokenAt vg newBase newLen ∗
     mmap63RestHeap vg pl st gPos ∗
     SlabPool x86VmResources vg physMid slotsAvail ∗
     ErrnoOwn tp) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 43
        [.int .w64 (BitVec.ofNat 64 newLen), .int .w64 g.metaAddr, .int .w64 newBase,
         .int .w64 (BitVec.ofNat 64 newReq),
         .int .w64 (BitVec.ofNat 64 (16 * offUnits + newReq + 0x1013)),
         .int .w64 (BitVec.ofNat 64 (16 * offUnits))] := by
  intro g newLen _ post
  let restHeap := mmap63RestHeap vg pl st gPos
  let newPages := newLen / 4096
  have hSc63' : g.sc = 63 := hSc63
  have hNewLenDiv : newLen % 4096 = 0 := by
    dsimp only [newLen]; unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  have hNewPagesMul : newPages * 4096 = newLen := by dsimp only [newPages]; omega
  have hNewPagesPos : 0 < newPages := by
    have hGe := Pure.mmapAllocPageBytes_ge newReq (16 * offUnits)
    dsimp only [newPages, newLen] at hGe ⊢; omega
  have hNewFit : 16 + 16 * offUnits + newReq + 4 ≤ newPages * 4096 := by
    have hGe := Pure.mmapAllocPageBytes_ge newReq (16 * offUnits)
    rw [hNewPagesMul]; dsimp only [newLen]; omega
  have hOffLe : offUnits ≤ 255 := by
    have hgw := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
    exact (Pure.reallocSlotFacts_of_userAlloc hgw hidx hSl).off_ok.1 hSc63
  let fullBs := mmap63ContigBytes g oldReq offUnits pad3 offPad sufMid bs bsTail
  let g' := Pure.mremapResizeGroup g newBase newPages oldAid newReq offUnits
  let st' := Pure.mremapResizeState st gPos newBase newPages oldAid newReq offUnits
  let newPtr := newBase + BitVec.ofNat 64 (16 + 16 * offUnits)
  let newSlotEnd := newBase + BitVec.ofNat 64 (newLen - 4)
  let newStride := newLen - 16
  let newRem := (newStride - Pure.IB) - (Pure.UNIT * offUnits + newReq)
  let oldRem := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
  have hNewFlagsEq :
      ((BitVec.ofNat 64 (16 * offUnits + newReq + 0x1013) &&& 0xfffffffffffff000#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) &&& 0xfff#32)) =
      Pure.packMetaFlags g'.lastIdx g'.freeable g'.sc g'.mapPages := by
    have hVaLim : X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl
    have hOldLt : g.mapPages * 4096 + 4096 < 2 ^ 64 := by
      have h1 : g.groupAddr.toNat + g.mapPages * 4096 ≤ 0x7ffffffff000 := hVaLim ▸ hVaG
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) h1) 4096) (by decide)
    have hNewLt : newPages * 4096 + 4096 < 2 ^ 64 := by
      have h1 : newBase.toNat + newLen ≤ 0x7ffffffff000 := hVaLim ▸ hNVa
      rw [hNewPagesMul]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) h1) 4096) (by decide)
    have hNpm : newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * offUnits) := hNewPagesMul
    rw [hNewLenMask, ← hNpm]
    dsimp only [g', Pure.mremapResizeGroup]
    rw [hLast0, hSc63']
    exact packMetaFlags_mmap_update g.freeable g.mapPages newPages hOldLt hNewLt
  -- Step `B43` ops 0..24 (loads/stores on `MetaSlot`, then pure ops up to `store w8 newSlotEnd 0#8`)
  wp_erased_enter
  repeat wp_erased_pure
  wp_erased_load
  repeat wp_erased_pure
  wp_erased_store
  repeat wp_erased_pure
  wp_erased_store
  repeat wp_erased_pure
  -- Now at `op 25`: `store w8 newSlotEnd 0#8`! Use `wpOps_store_bupd_erased` to apply `mmap63_post_mremap_split`!
  have hNewPtrEq : newBase + 0x10#64 + BitVec.ofNat 64 (16 * offUnits) = newPtr := by
    dsimp only [newPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hNewEndEq : newBase + 0x10#64 + (BitVec.ofNat 64 newLen - 0x14#64) = newSlotEnd := by
    dsimp only [newSlotEnd]; bv_omega
  have hAvailEq : (BitVec.ofNat 64 newLen - 0x14#64) - BitVec.ofNat 64 (16 * offUnits) =
      BitVec.ofNat 64 (newReq + newRem) := by
    dsimp only [newRem, newStride, Pure.IB, Pure.UNIT]
    have : newLen - 20 - 16 * offUnits = newReq + (newLen - 16 - 4 - (16 * offUnits + newReq)) := by omega
    bv_omega
  have hStrOld : g.stride = g.mapPages * 4096 - 16 := by
    unfold Pure.GroupDesc.stride; rw [hSc63]; exact Pure.groupStride_mmap
  have hSplitPost := mmap63_post_mremap_split g oldReq newReq offUnits newPages newBase
    pad3 offPad sufMid bs bsTail hFitOld hGrow (by rw [hStrOld, hNewPagesMul]; dsimp only [g, newLen] at hOldLeNew ⊢; omega)
    hNewFit (by rw [hNewPagesMul]; exact hNVa)
    hBsLen hTailLen hPad3 hOffPad hSufMid
  dsimp only at hSplitPost
  rw [hNewPagesMul] at hSplitPost
  refine ProofLib.V4.Tactics.wpOps_store_bupd_erased (A := x86V4Arch) (w := .w8)
    (a := newSlotEnd)
    (F := FAlloca ∗
          X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
          X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
          X86.ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
          X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
          X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
          X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g'.lastIdx g'.freeable g'.sc g'.mapPages) ∗
          X86.ptsToU64 newBase .full g.metaAddr ∗
          X86.ptsToU8 (newBase + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
          X86.ptsTo (newBase + 9#64) .full pad3 ∗
          (if (offUnits == 0) = true then
             X86.ptsTo (newBase + 12#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)
           else
             X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
             X86.ptsTo (newBase + 16#64) .full offPad ∗
             X86.ptsTo (newPtr - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)) ∗
          X86.ptsTo newPtr .full bs ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq) newRem ∗
          X86.ptsToUninit (newSlotEnd + 1#64) 3 ∗
          X86.anonRange newBase newLen ∗
          X86.vmaTokenAt vg newBase newLen ∗
          restHeap ∗
          SlabPool x86VmResources vg physMid slotsAvail ∗
          ErrnoOwn tp) ?_ ?_ ?_
  · simp [envGet, List.getD, Val.as64, hNewEndEq]
  · rw [hNewFlagsEq]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo newBase .full (fullBs.take newLen) ∗
            X86.ptsToUninit (newBase + BitVec.ofNat 64 (min fullBs.length newLen))
              (newLen - min fullBs.length newLen)) ∗
           (FAlloca ∗
            X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
            X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
            X86.ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
            X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
            X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
            X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g'.lastIdx g'.freeable g'.sc g'.mapPages) ∗
            X86.anonRange newBase newLen ∗
            X86.vmaTokenAt vg newBase newLen ∗
            restHeap ∗
            SlabPool x86VmResources vg physMid slotsAvail ∗
            ErrnoOwn tp))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hSplitPost) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    change _ ⊢ (X86.ptsToUninit _ 1 ∗ _)
    dsimp only [newPtr, newSlotEnd, newRem, newStride, oldRem]
    exact X86.Entails.of_eq (by sep_perm)
  · -- Post-store of `0#8` at `newSlotEnd`! Now step the remaining pure ops of `B43` and branch on `newRem == 0`
    simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
      ProofLib.V4.Tactics.val_encodeLE_w8]
    wp_erased_steps
    wp_erased_term
    have hNewRemLt : newRem < 4096 := by
      have hGe := Pure.mmapAllocPageBytes_ge newReq (16 * offUnits)
      have hLe := Pure.mmapAllocPageBytes_slack_lt_page newReq (16 * offUnits)
      dsimp only [newRem, newStride, newLen, Pure.IB, Pure.UNIT] at hGe hLe ⊢; omega
    have hSub32 : BitVec.truncate 32 ((BitVec.ofNat 64 newLen - 0x14#64) - BitVec.ofNat 64 (16 * offUnits)) -
        BitVec.truncate 32 (BitVec.ofNat 64 newReq) = BitVec.ofNat 32 newRem := by
      rw [hAvailEq]; bv_omega
    -- Split `newPtr - 3#64` byte from `ibHeaderBytes 0 oldRem offUnits`
    have hHdrAddr : (if (offUnits == 0) = true then newBase + 12#64 else newPtr - 4#64) = newPtr - 4#64 := by
      by_cases h : offUnits = 0
      · subst h; simp only [beq_self_eq_true, ↓reduceIte, newPtr]; bv_omega
      · simp [beq_false_of_ne h]
    have hHdrSplit : ∀ (remV : Nat),
        X86.ptsTo (newPtr - 4#64) .full (Pure.ibHeaderBytes 0 remV offUnits) =
        (X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
         X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 remV] ∗
         X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits))) :=
      fun remV => ibHeaderBytes_split3 newPtr remV offUnits
    -- Common post-update closing lemma: once `newPtr[-3] = Pure.ibHdrByte 0 newRem` and `activeSlotSuffixSep`
    -- are produced, reassemble `GroupAt g'`, `MetaSlot g'`, `MallocngHeapInv st'`, `AllocatorExtraInv`, `midAllocaRes`!
    have hFinish :
        (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 newRem] ∗
         activeSlotSuffixSep (newPtr + BitVec.ofNat 64 newReq) newSlotEnd newRem ∗
         FAlloca ∗
         X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
         X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
         X86.ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
         X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
         X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
         X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g'.lastIdx g'.freeable g'.sc g'.mapPages) ∗
         X86.ptsToU64 newBase .full g.metaAddr ∗
         X86.ptsToU8 (newBase + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
         X86.ptsTo (newBase + 9#64) .full pad3 ∗
         (if (offUnits == 0) = true then X86.emp
          else X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
               X86.ptsTo (newBase + 16#64) .full offPad) ∗
         X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
         X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
         X86.ptsTo newPtr .full bs ∗
         X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
         X86.ptsTo newSlotEnd .full [0#8] ∗
         X86.ptsToUninit (newSlotEnd + 1#64) 3 ∗
         X86.anonRange newBase newLen ∗
         X86.vmaTokenAt vg newBase newLen ∗
         restHeap ∗
         SlabPool x86VmResources vg physMid slotsAvail ∗
         ErrnoOwn tp) ⊢ post [.int .w64 newPtr] := by
      have hCapNew : 4096 * st.metaAreas.length +
          ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 -
            g.mapPages * 4096) ≤ Pure.MAX_HEAP_PHYS_INIT := by
        have hCap1 := hCap.1
        have hD := hDiffLePhys
        have hLePure := x86MaxHeapPhysInit_le_pure
        rw [hNewPagesMul]; dsimp only [g, newLen] at *; omega
      have hPureVaLim : X86_USER_VA_LIMIT.toNat ≤ Pure.PURE_USER_VA_LIMIT := by decide
      have hMR := Pure.mremapResize_inv hInv hgPos hidx hSl hSc63 hNewPagesMul
        hNMin hNAlign (by rw [hNewPagesMul]; omega) hCapNew
      obtain ⟨hInv', hTbl', hMaLen', hPhysSum'⟩ := hMR
      have hgPos' : gPos < st'.groups.length := by
        dsimp only [st', Pure.mremapResizeState]; rw [List.getElem?_eq_getElem hgPos]; simp [hgPos]
      have hSt'Eq : st' = { st with groups := st.groups.set gPos g' } := by
        dsimp only [st', Pure.mremapResizeState]; rw [List.getElem?_eq_getElem hgPos]
      have hG'At : st'.groups[gPos]'hgPos' = g' := by
        simp only [hSt'Eq, List.getElem_set_self]
      have hIdx' : 0 < g'.slots.length := by simp [g', Pure.mremapResizeGroup]
      have hSl' : g'.slots[0]'hIdx' = .userAlloc oldAid newReq offUnits := rfl
      have hNewPtrSlot : newPtr = g'.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits) := by
        dsimp only [newPtr, g', Pure.mremapResizeGroup, Pure.GroupDesc.slotAddr, Pure.UNIT]
        simp only [Nat.zero_mul, Nat.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hNewPtrNz : newPtr ≠ 0#64 := by
        intro hz
        have h1 : newPtr.toNat = newBase.toNat + 16 + 16 * offUnits := by
          dsimp only [newPtr]
          have hVaLt : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hz] at h1; simp at h1; unfold AsmCore.MMAP_MIN_ADDR at hNMin; omega
      have hNewPtrAl16 : newPtr.toNat % 16 = 0 := by
        have hVaLt : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
        dsimp only [newPtr]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hNewPtrVa : newPtr.toNat + newReq ≤ X86_USER_VA_LIMIT.toNat := by
        have hVaLt : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
        dsimp only [newPtr]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hNewPtr64 : newPtr.toNat + newReq ≤ 2 ^ 64 := by
        have hLt : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
        exact Nat.le_trans hNewPtrVa (Nat.le_of_lt hLt)
      have hVa' : X86VaBounds st' :=
        mremapResize_vaBounds hVa hgPos (by rw [hNewPagesMul]; exact hNVa) hNewPagesPos
      -- Reassemble `GroupAt x86VmResources vg g'`
      have hGrp' :
          (X86.ptsToU64 newBase .full g.metaAddr ∗
           X86.ptsToU8 (newBase + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
           X86.ptsTo (newBase + 9#64) .full pad3 ∗
           (if (offUnits == 0) = true then X86.emp
            else X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                 X86.ptsTo (newBase + 16#64) .full offPad) ∗
           X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
           X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 newRem] ∗
           X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
           activeSlotSuffixSep (newPtr + BitVec.ofNat 64 newReq) newSlotEnd newRem ∗
           X86.ptsTo newSlotEnd .full [0#8] ∗
           X86.ptsToUninit (newSlotEnd + 1#64) 3 ∗
           X86.anonRange newBase newLen ∗
           X86.vmaTokenAt vg newBase newLen) ⊢
            |==> GroupAt x86VmResources vg g' := by
        -- Convert `pad3` and `offPad` back to `ptsToUninit` via `bupd`!
        have hPadU : X86.ptsTo (newBase + 9#64) .full pad3 ⊢ |==> X86.ptsToUninit (newBase + 9#64) 3 := by
          rw [← hPad3]; exact X86.ptsTo_to_uninit _ _
        have hPfxU :
            ((if (offUnits == 0) = true then X86.emp
              else X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                   X86.ptsTo (newBase + 16#64) .full offPad) ∗
             X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
             X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 newRem] ∗
             X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits))) ⊢
              |==> activeSlotPrefixSep (g'.slotAddr 0) 0 newRem 0 offUnits := by
          have hR : (X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
                     X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 newRem] ∗
                     X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits))) =
                    X86.ptsTo (newPtr - 4#64) .full (Pure.ibHeaderBytes 0 newRem offUnits) :=
            (hHdrSplit newRem).symm
          rw [hR]
          have hS0' : g'.slotAddr 0 = newBase + 16#64 := by
            dsimp only [g', Pure.mremapResizeGroup, Pure.GroupDesc.slotAddr]; simp
          have hS0Sub4' : g'.slotAddr 0 - 4#64 = newBase + 12#64 := by rw [hS0']; bv_omega
          unfold activeSlotPrefixSep
          simp only [Nat.zero_add]
          by_cases h : offUnits = 0
          · subst h
            simp only [beq_self_eq_true, ↓reduceIte, X86.emp_sepConj, hNewPtrSlot,
              Pure.UNIT, Nat.mul_zero, BitVec.add_zero]
            exact X86.bupd_intro _
          · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at hOffPad ⊢
            rw [← hNewPtrSlot, hS0Sub4', hS0']
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (X86.ptsTo (newBase + 16#64) .full offPad ∗
                   (X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                    X86.ptsTo (newPtr - 4#64) .full (Pure.ibHeaderBytes 0 newRem offUnits)))) ?_
            refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit _ _)) ?_
            rw [hOffPad]
            refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (X86.Entails.of_eq (by sep_perm)))
        refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm :
          _ = (X86.ptsTo (newBase + 9#64) .full pad3 ∗
               ((if (offUnits == 0) = true then X86.emp
                 else X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                      X86.ptsTo (newBase + 16#64) .full offPad) ∗
                X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
                X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 newRem] ∗
                X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits))) ∗
               (X86.ptsToU64 newBase .full g.metaAddr ∗
                X86.ptsToU8 (newBase + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
                activeSlotSuffixSep (newPtr + BitVec.ofNat 64 newReq) newSlotEnd newRem ∗
                X86.ptsTo newSlotEnd .full [0#8] ∗
                X86.ptsToUninit (newSlotEnd + 1#64) 3 ∗
                X86.anonRange newBase newLen ∗
                X86.vmaTokenAt vg newBase newLen)))) ?_
        refine X86.Entails.trans (X86.sepConj_mono hPadU (X86.sepConj_mono_left _ hPfxU)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _)) ?_
        refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
        unfold GroupAt GroupActiveIdxAt SlotAt
        have hG'Fields : g'.groupAddr = newBase ∧ g'.metaAddr = g.metaAddr ∧
            g'.activeIdx = g.activeIdx ∧ g'.lastIdx = 0 ∧ g'.mapPages = newPages ∧
            g'.slots = [.userAlloc oldAid newReq offUnits] ∧ g'.stride = newStride := by
          refine ⟨rfl, rfl, rfl, hLast0, rfl, rfl, ?_⟩
          unfold Pure.GroupDesc.stride; dsimp only [g', Pure.mremapResizeGroup]; rw [hSc63, Pure.groupStride_mmap, hNewPagesMul]
        have hG'Phys : g'.physBytes = newLen := by
          unfold Pure.GroupDesc.physBytes; rw [hG'Fields.2.2.2.2.1, hNewPagesMul]
        rw [hG'Fields.2.2.2.2.2.1]
        simp only [List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add,
          sepList_cons, sepList_nil, X86.sepConj_emp, Nat.zero_mul]
        rw [hG'Fields.1, hG'Fields.2.1, hG'Fields.2.2.1, hG'Fields.2.2.2.1, hG'Fields.2.2.2.2.1,
          hG'Phys, Nat.one_mul, hG'Fields.2.2.2.2.2.2]
        simp only [hNewPagesPos, ↓reduceIte]
        have hEnd0' : g'.slotEndAddr 0 = newSlotEnd := by
          unfold Pure.GroupDesc.slotEndAddr
          rw [hG'Fields.1, hG'Fields.2.2.2.2.2.2]; dsimp only [newSlotEnd, newStride]
          exact congrArg (newBase + ·) (congrArg (BitVec.ofNat 64) (by omega))
        have hTrailAddr : newBase + BitVec.ofNat 64 (13 + newStride) = newSlotEnd + 1#64 := by
          dsimp only [newSlotEnd, newStride]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact congrArg (newBase + ·) (congrArg (BitVec.ofNat 64) (by omega))
        have hTrailLen : newLen - (13 + newStride) = 3 := by dsimp only [newStride]; omega
        have hPEnd0' : g'.slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits + newReq) =
            newPtr + BitVec.ofNat 64 newReq := by
          rw [hNewPtrSlot, BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [hEnd0', hTrailAddr, hTrailLen, hPEnd0']
        change _ ⊢ (_ ∗ _ ∗ _ ∗ (_ ∗ _) ∗ X86.ptsToU8 newSlotEnd .full 0#8 ∗ (_ ∗ X86.anonRange newBase newLen ∗ X86.vmaTokenAt vg newBase newLen))
        unfold X86.ptsToU8; exact X86.Entails.of_eq (by sep_perm)
      -- Combine `FAlloca`, `GroupAt g'`, `MetaSlot g'`, `SlabPool`, `restHeap`, `AllocatorExtraInv`
      dsimp only [post]
      refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm :
        _ = (FAlloca ∗
             (X86.ptsToU64 newBase .full g.metaAddr ∗
              X86.ptsToU8 (newBase + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
              X86.ptsTo (newBase + 9#64) .full pad3 ∗
              (if (offUnits == 0) = true then X86.emp
               else X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                    X86.ptsTo (newBase + 16#64) .full offPad) ∗
              X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
              X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 newRem] ∗
              X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
              activeSlotSuffixSep (newPtr + BitVec.ofNat 64 newReq) newSlotEnd newRem ∗
              X86.ptsTo newSlotEnd .full [0#8] ∗
              X86.ptsToUninit (newSlotEnd + 1#64) 3 ∗
              X86.anonRange newBase newLen ∗
              X86.vmaTokenAt vg newBase newLen) ∗
             (X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
              X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
              X86.ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
              X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
              X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
              X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g'.lastIdx g'.freeable g'.sc g'.mapPages) ∗
              restHeap ∗
              SlabPool x86VmResources vg physMid slotsAvail ∗
              X86.ptsTo newPtr .full bs ∗
              X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
              ErrnoOwn tp)))) ?_
      refine X86.Entails.trans (X86.sepConj_mono hFAlloca (X86.sepConj_mono_left _ hGrp')) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _)) ?_
      refine X86.Entails.trans (X86.bupd_sepConj _ _) ?_
      refine X86.Entails.trans (X86.bupd_mono ?_) (X86.bupd_idemp _)
      have hTblPost : st'.allocTable = fun k =>
          if k = oldAid then
            some (Pure.encodeBlockInfo
              { ptr := newPtr, reqSize := newReq,
                groupId := (st'.groups[gPos]'hgPos').groupId,
                slotIdx := 0, offUnits := offUnits,
                sc := (st'.groups[gPos]'hgPos').sc,
                mapPages := (st'.groups[gPos]'hgPos').mapPages })
          else st.allocTable k := by
        rw [hTbl']; funext k
        by_cases hk : k = oldAid
        · subst k; simp only [↓reduceIte, hG'At]
          congr 1
          have hPtrEq : (Pure.mremapResizeGroup (st.groups[gPos]'hgPos) newBase newPages oldAid newReq offUnits).slotAddr 0 +
              BitVec.ofNat 64 (16 * offUnits) = newPtr := hNewPtrSlot.symm
          rw [hPtrEq]; dsimp only [g', Pure.mremapResizeGroup]; rw [hSc63]
        · simp [hk]
      have hIdxSt' : 0 < (st'.groups[gPos]'hgPos').slots.length := by rw [hG'At]; exact hIdx'
      have hSlSt' : (st'.groups[gPos]'hgPos').slots[0]'hIdxSt' = .userAlloc oldAid newReq offUnits := by
        have hS : (st'.groups[gPos]'hgPos').slots = g'.slots := by rw [hG'At]
        simp only [hS]; exact hSl'
      refine X86.Entails.trans ?_
        (hPost hgPos' hInv' hVa' hNewPtrNz hNewPtrAl16 hNewPtrVa hNewPtr64
          (by rw [hG'At]; exact hNewPtrSlot) hIdxSt' hSlSt' hTblPost hNewPagesMul)
      -- Assemble `MallocngHeapInv st'` + `AllocatorExtraInv` at exact `(physMid, slotsAvail)`
      have hCtxEq : AllocCtx (pl.atomAddr malloc_contextAtomId) st =
          AllocCtx (pl.atomAddr malloc_contextAtomId) st' :=
        (allocCtx_mremapResize_eq (pl.atomAddr malloc_contextAtomId) st gPos oldAid newReq offUnits newPages newBase hgPos hInv hSc63).symm
      have hMetaSlotG' :
          (X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
           X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
           X86.ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
           X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
           X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
           X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g'.lastIdx g'.freeable g'.sc g'.mapPages)) =
          MetaSlot g' := by
        unfold MetaSlot
        simp only [Pure.META_OFF_PREV, Pure.META_OFF_NEXT, Pure.META_OFF_MEM,
          Pure.META_OFF_AVAIL_MASK, Pure.META_OFF_FREED_MASK, Pure.META_OFF_FLAGS]
        rfl
      have hMetaBack :
          (MetaSlot g' ∗ sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1))) =
          sepList MetaSlot st'.groups := by
        rw [hSt'Eq]; exact sepList_set MetaSlot st.groups gPos hgPos g'
      have hGrpBack :
          (GroupAt x86VmResources vg g' ∗
           sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))) =
          sepList (GroupAt x86VmResources vg) st'.groups := by
        rw [hSt'Eq]; exact sepList_set (GroupAt x86VmResources vg) st.groups gPos hgPos g'
      have hCap' : 4096 * st.metaAreas.length +
          (st'.groups.map Pure.GroupDesc.physBytes).sum + physMid ≤
          X86_MAX_HEAP_PHYS_INIT := by
        have hCap1 := hCap.1
        have hPS : (st'.groups.map Pure.GroupDesc.physBytes).sum + (st.groups[gPos]'hgPos).mapPages * 4096 =
            (st.groups.map Pure.GroupDesc.physBytes).sum + Pure.mmapAllocPageBytes newReq (16 * offUnits) := by
          have h1 := hPhysSum'
          rw [hNewPagesMul] at h1
          exact h1
        have hD := hDiffLePhys
        omega
      unfold MallocngHeapInv AllocatorExtraInv
      have hStFields : st'.metaAreas = st.metaAreas ∧ st'.secret = st.secret ∧
          st'.freeMetaRing = st.freeMetaRing ∧ st'.brkStart = st.brkStart ∧ st'.brkCur = st.brkCur ∧
          st'.availMetaAreas = st.availMetaAreas ∧ st'.availMetaAreaBrk = st.availMetaAreaBrk := by
        rw [hSt'Eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [hStFields.1, hStFields.2.1, hStFields.2.2.1, hStFields.2.2.2.1, hStFields.2.2.2.2.1,
        hStFields.2.2.2.2.2.1, hStFields.2.2.2.2.2.2]
      dsimp only [restHeap, mmap63RestHeap]
      have hReassoc :
          (FAllocaOut ∗
           (GroupAt x86VmResources vg g' ∗
            (X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
             X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
             X86.ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
             X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
             X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
             X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g'.lastIdx g'.freeable g'.sc g'.mapPages) ∗
             (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
              X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
              sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
              sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
              sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
              FreeMetaRingSep st.freeMetaRing ∗
              X86.brkOwn st.brkStart st.brkCur ∗
              (if 0 < st.availMetaAreas then X86.protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) else X86.emp)) ∗
             SlabPool x86VmResources vg physMid slotsAvail ∗
             X86.ptsTo newPtr .full bs ∗
             X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
             ErrnoOwn tp))) =
          (FAllocaOut ∗
           X86.ptsTo newPtr .full bs ∗
           X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
           AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
           X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
           sepList MetaSlot st'.groups ∗
           sepList (GroupAt x86VmResources vg) st'.groups ∗
           sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
           FreeMetaRingSep st.freeMetaRing ∗
           X86.brkOwn st.brkStart st.brkCur ∗
           SlabPool x86VmResources vg physMid slotsAvail ∗
           (if 0 < st.availMetaAreas then X86.protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) else X86.emp) ∗
           ErrnoOwn tp) := by
        rw [hCtxEq, ← hMetaBack, ← hGrpBack, ← hMetaSlotG']
        sep_perm
      refine X86.Entails.trans (X86.Entails.of_eq hReassoc) ?_
      have hP1 : Pure.MallocngStateInv st' ∧ X86VaBounds st' := ⟨hInv', hVa'⟩
      have hP2 : 4096 * st.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
          physMid ≤ X86_MAX_HEAP_PHYS_INIT ∧
          (0 < st.availMetaAreas → st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat) ∧
          st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat :=
        ⟨hCap', hCap.2.1, hCap.2.2⟩
      refine X86.Entails.trans
        (X86.pure_sepConj_intro_left hP1
          (X86.pure_sepConj_intro_left hP2 X86.Entails.rfl)) ?_
      exact X86.Entails.of_eq (by sep_perm)
    -- Branch on `newRem == 0` -> `B46` vs `B44`
    rw [hNewPtrEq, hNewEndEq]
    have hPfxSplit :
        (if (offUnits == 0) = true then
           X86.ptsTo (newBase + 12#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)
         else
           X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
           X86.ptsTo (newBase + 16#64) .full offPad ∗
           X86.ptsTo (newPtr - 4#64) .full (Pure.ibHeaderBytes 0 oldRem offUnits)) =
        ((if (offUnits == 0) = true then X86.emp
          else X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
               X86.ptsTo (newBase + 16#64) .full offPad) ∗
         X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
         X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 oldRem] ∗
         X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits))) := by
      by_cases h : offUnits = 0
      · subst h; simp only [beq_self_eq_true, ↓reduceIte, X86.emp_sepConj]
        rw [show newBase + 12#64 = newPtr - 4#64 by dsimp only [newPtr]; bv_omega, hHdrSplit oldRem]
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, hHdrSplit oldRem]; sep_perm
    rw [hPfxSplit]
    have hHdrLo : (Pure.ibHdrByte 0 oldRem &&& 0x1f#8) = BitVec.ofNat 8 0 :=
      ibHdrByte_lo_zero oldRem
    by_cases hRem0 : newRem = 0
    · have hCond0 : (BitVec.truncate 32 ((BitVec.ofNat 64 newLen - 0x14#64) - BitVec.ofNat 64 (16 * offUnits)) ==
          BitVec.truncate 32 (BitVec.ofNat 64 newReq)) = true := by
        rw [hAvailEq, hRem0, Nat.add_zero]; simp
      simp only [hCond0, ↓reduceIte]
      have hByteEq0 :
          BitVec.truncate 8 ((BitVec.zeroExtend 32 (Pure.ibHdrByte 0 oldRem) &&& 0x1f#32) +
            BitVec.truncate 32 0#64) = Pure.ibHdrByte 0 newRem := by
        rw [hRem0]; exact ibHdrByte_clear_hi oldRem
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 oldRem] ∗
             (X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq) newRem ∗
              FAlloca ∗
              X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
              X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
              X86.ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
              X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
              X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
              X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g'.lastIdx g'.freeable g'.sc g'.mapPages) ∗
              X86.ptsToU64 newBase .full g.metaAddr ∗
              X86.ptsToU8 (newBase + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
              X86.ptsTo (newBase + 9#64) .full pad3 ∗
              (if (offUnits == 0) = true then X86.emp
               else X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                    X86.ptsTo (newBase + 16#64) .full offPad) ∗
              X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
              X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
              X86.ptsTo newPtr .full bs ∗
              X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
              X86.ptsTo newSlotEnd .full [0#8] ∗
              X86.ptsToUninit (newSlotEnd + 1#64) 3 ∗
              X86.anonRange newBase newLen ∗
              X86.vmaTokenAt vg newBase newLen ∗
              restHeap ∗
              SlabPool x86VmResources vg physMid slotsAvail ∗
              ErrnoOwn tp)))
        (realloc_set_size_b46_wp hByteEq0 ?_)
      refine X86.Entails.trans (X86.Entails.of_eq ?_) hFinish
      have hSuf0 : activeSlotSuffixSep (newPtr + BitVec.ofNat 64 newReq) newSlotEnd newRem = X86.emp := by
        rw [hRem0]; unfold activeSlotSuffixSep; simp
      rw [hSuf0, hRem0, X86.ptsToUninit_zero]
    · have hCond0 : (BitVec.truncate 32 ((BitVec.ofNat 64 newLen - 0x14#64) - BitVec.ofNat 64 (16 * offUnits)) ==
          BitVec.truncate 32 (BitVec.ofNat 64 newReq)) = false := by
        rw [hAvailEq, beq_eq_false_iff_ne]; intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
        omega
      simp only [hCond0, Bool.false_eq_true, ↓reduceIte]
      rw [hSub32, show BitVec.zeroExtend 64 (BitVec.ofNat 32 newRem) = BitVec.ofNat 64 newRem by bv_omega]
      have hEndEq44 : newSlotEnd = newPtr + BitVec.ofNat 64 (newReq + newRem) := by
        dsimp only [newSlotEnd, newPtr, newRem, newStride, Pure.IB, Pure.UNIT]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact congrArg (newBase + ·) (congrArg (BitVec.ofNat 64) (by omega))
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (newPtr + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte 0 oldRem] ∗
             X86.ptsToUninit (newPtr + BitVec.ofNat 64 newReq) newRem ∗
             (FAlloca ∗
              X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
              X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
              X86.ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
              X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
              X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
              X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g'.lastIdx g'.freeable g'.sc g'.mapPages) ∗
              X86.ptsToU64 newBase .full g.metaAddr ∗
              X86.ptsToU8 (newBase + 8#64) .full (BitVec.ofNat 8 g.activeIdx) ∗
              X86.ptsTo (newBase + 9#64) .full pad3 ∗
              (if (offUnits == 0) = true then X86.emp
               else X86.ptsTo (newBase + 12#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                    X86.ptsTo (newBase + 16#64) .full offPad) ∗
              X86.ptsTo (newPtr - 4#64) .full [0#8] ∗
              X86.ptsTo (newPtr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
              X86.ptsTo newPtr .full bs ∗
              X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
              X86.ptsTo newSlotEnd .full [0#8] ∗
              X86.ptsToUninit (newSlotEnd + 1#64) 3 ∗
              X86.anonRange newBase newLen ∗
              X86.vmaTokenAt vg newBase newLen ∗
              restHeap ∗
              SlabPool x86VmResources vg physMid slotsAvail ∗
              ErrnoOwn tp)))
        (realloc_set_size_b44_wp (idx := 0) (by omega) hHdrLo (by omega) (by omega) hEndEq44 ?_)
      exact X86.Entails.trans (X86.Entails.of_eq (by sep_perm)) hFinish


/-- Pure `B42` step when `base ≠ -1#64`: branches directly to `B43`. -/
private theorem realloc_mremap_b42_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {post retPost : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop}
    {P : X86.SepProp}
    {x0 x1 x2 x3 x4 x6 x7 x8 x9 x10 x11 : Val} {base : BitVec 64}
    (hNotNeg1 : (base == 0xffffffffffffffff#64) = false)
    (h43 : P ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post retPost onExit 43
      [x1, x2, .int .w64 base, x8, x10, x11]) :
    P ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post retPost onExit 42
      [x0, x1, x2, x3, x4, .int .w64 base, x6, x7, x8, x9, x10, x11] := by
  wp_erased_steps
  wp_erased_term
  exact h43

/-- Pure `B42` step when `base = -1#64` (`MAP_FAILED`): branches directly to `B72`. -/
private theorem realloc_mremap_b42_fail
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {post retPost : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop}
    {P : X86.SepProp}
    {x0 x1 x2 x3 x4 x6 x7 x8 x9 x10 x11 : Val} {base : BitVec 64}
    (hIsNeg1 : (base == 0xffffffffffffffff#64) = true)
    (h72 : P ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post retPost onExit 72
      [x0, x1, x3, x4, x6, x7, x8, x9]) :
    P ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post retPost onExit 42
      [x0, x1, x2, x3, x4, .int .w64 base, x6, x7, x8, x9, x10, x11] := by
  wp_erased_steps
  wp_erased_term
  exact h72

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
/-- Raw `B47` step: spills `newLen` to `ab 0 + 8#64`, calls `__mremap`, reloads `newLen`,
    and dispatches to `hOk` (entering `B42` with `newBase`) or `hFail` (entering `B42` with `-1#64`),
    carrying an opaque frame `Frest` untouched. -/
private theorem realloc_mremap_b47_raw
    {vg : VaGranularity}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {post retPost : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop}
    {tp groupAddr metaAddr ptr slot0 : BitVec 64} {fullBs : List (BitVec 8)}
    {oldLen newLen newReq oldReq rawNew offBytes : Nat} {v2 : Val} {Frest : X86.SepProp}
    (hOldAlEq : AsmCore.pageAlignUp oldLen = oldLen)
    (hNewAlEq : AsmCore.pageAlignUp newLen = newLen)
    (hOldAlign : groupAddr.toNat % 4096 = 0)
    (hOldPos : 0 < oldLen)
    (hNewPos : 0 < newLen)
    (_hOldLeNew : oldLen ≤ newLen)
    (hOldLt64 : oldLen < 2 ^ 64)
    (hNewLt64 : newLen < 2 ^ 64)
    (hNewLenLtMax : newLen ≤ vg.maxVmaBytes)
    (hVaG : groupAddr.toNat + oldLen ≤ X86_USER_VA_LIMIT.toNat)
    (hFullLenLe : fullBs.length ≤ oldLen)
    (hCallMremap : envCtx.calls 5 ccSysv6 (mremapMaymoveVmaFnSpecAt vg tp groupAddr oldLen newLen fullBs).spec)
    (hOk : ∀ (newBase : BitVec 64) (u0 u1 u2 u3 : Val),
      AsmCore.MMAP_MIN_ADDR ≤ newBase.toNat →
      newBase.toNat % 4096 = 0 →
      newBase.toNat + newLen ≤ X86_USER_VA_LIMIT.toNat →
      (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 newLen)) ∗
       X86.ptsTo newBase .full (fullBs.take newLen) ∗
       X86.ptsToUninit (newBase + BitVec.ofNat 64 (min fullBs.length newLen))
         (newLen - min fullBs.length newLen) ∗
       X86.anonRange newBase newLen ∗
       X86.vmaTokenAt vg newBase newLen ∗
       X86.vaSlotsAt vg 2 ∗
       X86.physMemOwn (oldLen - newLen) ∗
       ErrnoOwn tp ∗
       Frest) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post retPost onExit 42
          [u0, .int .w64 (BitVec.ofNat 64 newLen), .int .w64 metaAddr, .int .w64 ptr,
           u1, .int .w64 newBase, u2, u3,
           .int .w64 (BitVec.ofNat 64 newReq), .int .w64 (ptr + BitVec.ofNat 64 oldReq),
           .int .w64 (BitVec.ofNat 64 rawNew), .int .w64 (BitVec.ofNat 64 offBytes)])
    (hFail : ∀ (u0 u1 u2 u3 : Val),
      (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 newLen)) ∗
       X86.ptsTo groupAddr .full fullBs ∗
       X86.ptsToUninit (groupAddr + BitVec.ofNat 64 fullBs.length) (oldLen - fullBs.length) ∗
       X86.anonRange groupAddr oldLen ∗
       X86.vmaTokenAt vg groupAddr oldLen ∗
       X86.vaSlotsAt vg 2 ∗
       X86.physMemOwn (newLen - oldLen) ∗
       ErrnoOwn tp ∗
       Frest) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post retPost onExit 42
          [u0, .int .w64 (BitVec.ofNat 64 newLen), .int .w64 metaAddr, .int .w64 ptr,
           u1, .int .w64 0xffffffffffffffff#64, u2, u3,
           .int .w64 (BitVec.ofNat 64 newReq), .int .w64 (ptr + BitVec.ofNat 64 oldReq),
           .int .w64 (BitVec.ofNat 64 rawNew), .int .w64 (BitVec.ofNat 64 offBytes)]) :
    (X86.ptsToUninit (ab 0 + 8#64) 8 ∗
     X86.ptsTo groupAddr .full fullBs ∗
     X86.ptsToUninit (groupAddr + BitVec.ofNat 64 fullBs.length) (oldLen - fullBs.length) ∗
     X86.anonRange groupAddr oldLen ∗
     X86.vmaTokenAt vg groupAddr oldLen ∗
     X86.physMemOwn (newLen - oldLen) ∗
     X86.vaSlotsAt vg 2 ∗
     ErrnoOwn tp ∗
     Frest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post retPost onExit 47
        [.int .w64 (BitVec.ofNat 64 newLen), .int .w64 metaAddr, .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 oldLen), .int .w64 groupAddr, .int .w64 slot0,
         v2, .int .w64 (BitVec.ofNat 64 newReq), .int .w64 (ptr + BitVec.ofNat 64 oldReq),
         .int .w64 (BitVec.ofNat 64 rawNew), .int .w64 (BitVec.ofNat 64 offBytes)] := by
  wp_erased_enter
  repeat wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64)
      (a := ab 0 + 8#64) ?_ ?_
  · simp [envGet, List.getD, Val.as64]
  · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
    refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
      hCallMremap
      (F := X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 newLen)) ∗ Frest) ?_ ?_
    · change (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 newLen)) ∗ _) ⊢ (_ ∗ _)
      conv =>
        arg 2; arg 1
        simp only [mremapMaymoveVmaFnSpecAt, envGetList, envGet, List.map,
          L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          hOldAlEq, hNewAlEq]
      refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm))
        (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ?_ X86.Entails.rfl))
      refine ⟨trivial, ?_, ?_, by decide, hOldAlign, hOldPos, hNewPos, hNewLenLtMax, hVaG, hFullLenLe⟩
      · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOldLt64]
      · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
    · intro retsMr
      change (_ ∗ _) ⊢ _
      conv =>
        arg 1; arg 1
        simp only [mremapMaymoveVmaFnSpecAt, hOldAlEq, hNewAlEq]
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepOr_sepConj_left _ _ _)) ?_
      refine X86.sepOr_elim ?_ ?_
      · refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.sepExists_elim fun newBase => ?_)
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
        refine X86.pure_sepConj_elim_left fun ⟨hRetsEq, hNMin, hNAlign, hNVa⟩ => ?_
        subst hRetsEq
        repeat wp_erased_pure
        wp_erased_load
        refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun u0 _ => ?_
        refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun u1 _ => ?_
        refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun u2 _ => ?_
        refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun u3 _ => ?_
        wp_erased_steps
        wp_erased_term
        exact X86.Entails.trans (X86.Entails.of_eq (by sep_perm)) (hOk newBase u0 u1 u2 u3 hNMin hNAlign hNVa)
      · refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
        refine X86.pure_sepConj_elim_left fun hRetsEq => ?_
        subst hRetsEq
        repeat wp_erased_pure
        wp_erased_load
        refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun u0 _ => ?_
        refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun u1 _ => ?_
        refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun u2 _ => ?_
        refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun u3 _ => ?_
        wp_erased_steps
        wp_erased_term
        exact X86.Entails.trans (X86.Entails.of_eq (by sep_perm)) (hFail u0 u1 u2 u3)

/-- `B47`: connects `realloc_mremap_b47_raw` to `realloc_mremap_b43_wp` (on `__mremap` success)
    and `mmap63_restore_heap` + `hFb` (on `MAP_FAILED`). -/
private theorem realloc_mremap_b47_wp
    {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop}
    {tp ptr : BitVec 64} {bs bsTail pad3 offPad sufMid : List (BitVec 8)}
    {oldReq newReq physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    {gPos oldAid offUnits : Nat} {v2 : Val}
    {Fuser : X86.SepProp} {postRes : List Val → X86.SepProp}
    (hgPos : gPos < st.groups.length)
    (hInv : Pure.MallocngStateInv st)
    (hVa : X86VaBounds st)
    (hPEq : ptr = (st.groups[gPos]'hgPos).slotAddr 0 + BitVec.ofNat 64 (Pure.UNIT * offUnits))
    (hidx : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hSl : (st.groups[gPos]'hgPos).slots[0]'hidx = .userAlloc oldAid oldReq offUnits)
    (hSlLen : (st.groups[gPos]'hgPos).slots.length = 1)
    (hSlEq : (st.groups[gPos]'hgPos).slots = [.userAlloc oldAid oldReq offUnits])
    (hBsLen : bs.length ≤ oldReq)
    (hTailLen : bsTail.length = oldReq - bs.length)
    (hGrow : oldReq ≤ newReq)
    (hPhys : Pure.reallocPhysCost newReq ≤ physAvail)
    (_hSlots : Pure.reallocSlotsCost newReq ≤ slotsAvail)
    (hNewLt64 : newReq < 2 ^ 64)
    (hSc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hLast0 : (st.groups[gPos]'hgPos).lastIdx = 0)
    (hMpPos : 0 < (st.groups[gPos]'hgPos).mapPages)
    (hFitOld : 16 * offUnits + oldReq + 4 ≤ (st.groups[gPos]'hgPos).stride)
    (hOldStrideLe : 16 + (st.groups[gPos]'hgPos).stride ≤ (st.groups[gPos]'hgPos).mapPages * 4096)
    (hOldAlign : (st.groups[gPos]'hgPos).groupAddr.toNat % 4096 = 0)
    (hOldLeNew : (st.groups[gPos]'hgPos).mapPages * 4096 ≤ Pure.mmapAllocPageBytes newReq (16 * offUnits))
    (hNewLe36 : Pure.mmapAllocPageBytes newReq (16 * offUnits) ≤ 2 ^ 36)
    (hNewLenLtMax : Pure.mmapAllocPageBytes newReq (16 * offUnits) ≤ vg.maxVmaBytes)
    (hDiffPhysLe : Pure.mmapAllocPageBytes newReq (16 * offUnits) - (st.groups[gPos]'hgPos).mapPages * 4096 + Pure.freePhysRefund oldReq ≤ Pure.reallocPhysCost newReq)
    (hSlotsGe2 : 2 ≤ slotsAvail)
    (hCap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤ X86_MAX_HEAP_PHYS_INIT ∧
      (0 < st.availMetaAreas → st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat) ∧
      st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (hVaG : (st.groups[gPos]'hgPos).groupAddr.toNat + (st.groups[gPos]'hgPos).mapPages * 4096 ≤ X86_USER_VA_LIMIT.toNat)
    (hNewLenMask :
      (BitVec.ofNat 64 (16 * offUnits + newReq + 0x1013) &&& 0xfffffffffffff000#64) =
      BitVec.ofNat 64 (Pure.mmapAllocPageBytes newReq (16 * offUnits)))
    (hP3 : pad3.length = 3)
    (hOP : offPad.length = (if offUnits == 0 then 0 else Pure.UNIT * offUnits - 4))
    (hSM : sufMid.length = (let oldRem := ((st.groups[gPos]'hgPos).stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq);
      if oldRem == 0 then 0 else if oldRem ≤ 4 then oldRem - 1 else if oldRem == 5 then 0 else oldRem - 6))
    (hCallMremap : ∀ oldAddr oldSize newSize (mbs : List (BitVec 8)),
      envCtx.calls 5 ccSysv6 (mremapMaymoveVmaFnSpecAt vg tp oldAddr oldSize newSize mbs).spec)
    (hB43Post : ∀ (newBase : BitVec 64),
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
          ((midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser) ∗
           X86.ptsTo newPtr .full bs ∗
           X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
           MallocngHeapInv x86VmResources vg pl physMid slotsAvail st' ∗
           AllocatorExtraInv physMid st' ∗
           ErrnoOwn tp) ⊢ |==> postRes [.int .w64 newPtr])
    (hFb : ∀ (v0' v1' v3' v4' v5' : Val) (F Pheap : X86.SepProp),
      (F ⊢ |==> midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab) →
      (Pheap ⊢ |==> MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st) →
      (F ∗ Fuser ∗ X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
       Pheap ∗ AllocatorExtraInv physAvail st ∗ ErrnoOwn tp) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab
          (fun rets => |==> postRes rets) (fun rets => |==> postRes rets)
          onExit 72
          [v0', v1', .int .w64 ptr, v3', v4', v5', .int .w64 (BitVec.ofNat 64 newReq),
           .int .w64 (ptr + BitVec.ofNat 64 oldReq)]) :
    let g := st.groups[gPos]'hgPos
    let oldLen := g.mapPages * 4096
    let newLen := Pure.mmapAllocPageBytes newReq (16 * offUnits)
    let fullBs := mmap63ContigBytes g oldReq offUnits pad3 offPad sufMid bs bsTail
    let post := fun rets => |==> postRes rets
    (Fuser ∗
     midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
     X86.ptsTo g.groupAddr .full fullBs ∗
     X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (oldLen - (13 + g.stride)) ∗
     X86.anonRange g.groupAddr oldLen ∗
     X86.vmaTokenAt vg g.groupAddr oldLen ∗
     X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
     X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
     X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
     X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
     X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
     X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
     mmap63RestHeap vg pl st gPos ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗
     ErrnoOwn tp) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 47
        [.int .w64 (BitVec.ofNat 64 newLen), .int .w64 g.metaAddr, .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 oldLen), .int .w64 g.groupAddr, .int .w64 (g.slotAddr 0),
         v2, .int .w64 (BitVec.ofNat 64 newReq), .int .w64 (ptr + BitVec.ofNat 64 oldReq),
         .int .w64 (BitVec.ofNat 64 (16 * offUnits + newReq + 0x1013)),
         .int .w64 (BitVec.ofNat 64 (16 * offUnits))] := by
  intro g oldLen newLen fullBs post
  have hAllocasEq : midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab =
      (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 24) := by
    have hL : libc_reallocCert.l2Fn.allocas = [{ size := 24, align := 8 }] := rfl
    rw [hL, ProofLib.Core.V5.midAllocaRes_singleton]
    change (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 24 ∗ X86.emp) = _
    rw [X86.sepConj_emp]
  have hFullLen : fullBs.length = 13 + g.stride :=
    mmap63ContigBytes_len g oldReq offUnits pad3 offPad sufMid bs bsTail
      hFitOld hBsLen hTailLen hP3 hOP hSM
  have hDiffLePhys : newLen - oldLen ≤ physAvail := by
    dsimp only [newLen, oldLen, g]; omega
  have hOldLt64 : oldLen < 2 ^ 64 := by
    have : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    dsimp only [oldLen, g]; omega
  have hNewLt64' : newLen < 2 ^ 64 := by
    have h2 : (2 : Nat) ^ 36 < 2 ^ 64 := by decide
    dsimp only [newLen] at hNewLe36 ⊢; omega
  have hNewLenDiv : newLen % 4096 = 0 := by
    dsimp only [newLen]; unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  let newPages := newLen / 4096
  have hNewPagesMul : newPages * 4096 = newLen := by dsimp only [newPages]; omega
  have hOldAlEq : AsmCore.pageAlignUp oldLen = oldLen := pageAlignUp_mul4096 g.mapPages
  have hNewAlEq : AsmCore.pageAlignUp newLen = newLen := by
    rw [← hNewPagesMul]; exact pageAlignUp_mul4096 newPages
  let restHeap : X86.SepProp := mmap63RestHeap vg pl st gPos
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
         (Fuser ∗
          X86.ptsTo g.groupAddr .full fullBs ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (oldLen - (13 + g.stride)) ∗
          X86.anonRange g.groupAddr oldLen ∗
          X86.vmaTokenAt vg g.groupAddr oldLen ∗
          X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
          X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
          X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
          X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
          X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
          restHeap ∗
          SlabPool x86VmResources vg physAvail slotsAvail ∗
          ErrnoOwn tp))) ?_
  rw [hAllocasEq, X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun hAbBnd => ?_
  have hAbSplit : X86.ptsToUninit (ab 0) 24 =
      (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 8 ∗ X86.ptsToUninit (ab 0 + 16#64) 8) := by
    conv => lhs; rw [show (24 : Nat) = 8 + (8 + 8) from rfl]
    rw [X86.ptsToUninit_add (n := 8) (m := 8 + 8) (by omega),
        X86.ptsToUninit_add (n := 8) (m := 8) (by omega)]
    have ha16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by bv_omega
    rw [ha16]
  rw [hAbSplit]
  have hSlabSplit :
      SlabPool x86VmResources vg physAvail slotsAvail ⊢
      (SlabPool x86VmResources vg (physAvail - (newLen - oldLen)) (slotsAvail - 2) ∗
       X86.physMemOwn (newLen - oldLen) ∗
       X86.vaSlotsAt vg 2) := by
    have hP : physAvail = (physAvail - (newLen - oldLen)) + (newLen - oldLen) := by omega
    have hS : slotsAvail = (slotsAvail - 2) + 2 := by omega
    conv => lhs; rw [hP, hS]
    refine X86.Entails.trans (slabPool_split_phys (vm := x86VmResources) (vg := vg)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (slabPool_split_slots (vm := x86VmResources) (vg := vg))) ?_
    unfold VaSlots x86VmResources
    exact X86.Entails.of_eq (by sep_perm)
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (SlabPool x86VmResources vg physAvail slotsAvail ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hSlabSplit) ?_
  let Frest : X86.SepProp :=
    Fuser ∗
    X86.ptsToUninit (ab 0) 8 ∗
    X86.ptsToUninit (ab 0 + 16#64) 8 ∗
    X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
    X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
    X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
    X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
    X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
    X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
    restHeap ∗
    SlabPool x86VmResources vg (physAvail - (newLen - oldLen)) (slotsAvail - 2)
  let FAlloca :=
    X86.ptsToUninit (ab 0) 8 ∗
    X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 newLen)) ∗
    X86.ptsToUninit (ab 0 + 16#64) 8
  have hFAllocaBack : FAlloca ⊢ |==> midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab := by
    dsimp only [FAlloca]
    rw [hAllocasEq, hAbSplit]
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit _ _))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _)) ?_
    refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
    exact X86.pure_sepConj_intro_left hAbBnd X86.Entails.rfl
  refine X86.Entails.trans (X86.Entails.of_eq (by dsimp only [Frest]; rw [hFullLen]; sep_perm))
    (realloc_mremap_b47_raw (vg := vg) (envCtx := envCtx) (cfg := cfg) (ab := ab)
      (post := post) (retPost := post) (onExit := onExit)
      (tp := tp) (groupAddr := g.groupAddr) (metaAddr := g.metaAddr) (ptr := ptr)
      (slot0 := g.slotAddr 0) (fullBs := fullBs)
      (oldLen := oldLen) (newLen := newLen) (newReq := newReq) (oldReq := oldReq)
      (rawNew := 16 * offUnits + newReq + 0x1013) (offBytes := 16 * offUnits)
      (v2 := v2) (Frest := Frest)
      hOldAlEq hNewAlEq hOldAlign (by dsimp only [oldLen, g]; omega) (by dsimp only [newLen, oldLen, g]; omega)
      hOldLeNew hOldLt64 hNewLt64' hNewLenLtMax hVaG (by rw [hFullLen]; dsimp only [oldLen, g]; omega)
      (hCallMremap g.groupAddr oldLen newLen fullBs) ?_ ?_)
  · intro newBase u0 u1 u2 u3 hNMin hNAlign hNVa
    have hNotNeg1 : (newBase == 0xffffffffffffffff#64) = false := by
      rw [beq_eq_false_iff_ne]; intro hz
      have hVaLt : X86_USER_VA_LIMIT.toNat < 2 ^ 64 - 1 := by decide
      rw [hz] at hNVa; simp at hNVa; omega
    refine realloc_mremap_b42_ok hNotNeg1 ?_
    have hSlabMerge :
        (SlabPool x86VmResources vg (physAvail - (newLen - oldLen)) (slotsAvail - 2) ∗
         X86.vaSlotsAt vg 2 ∗ X86.physMemOwn (oldLen - newLen)) ⊢
        SlabPool x86VmResources vg (physAvail - (newLen - oldLen)) slotsAvail := by
      have hS : (slotsAvail - 2) + 2 = slotsAvail := by omega
      have hZ : oldLen - newLen = 0 := by dsimp only [newLen, oldLen, g]; omega
      rw [hZ, X86.physMemOwn_zero]
      conv => rhs; rw [← hS]
      refine X86.Entails.trans (by unfold VaSlots x86VmResources; sep_perm :
        _ ⊢ (VaSlots x86VmResources vg 2 ∗ SlabPool x86VmResources vg (physAvail - (newLen - oldLen)) (slotsAvail - 2))) ?_
      exact slabPool_credit_slots
    refine X86.Entails.trans (by dsimp only [Frest, FAlloca]; sep_perm :
      _ ⊢ ((SlabPool x86VmResources vg (physAvail - (newLen - oldLen)) (slotsAvail - 2) ∗
            X86.vaSlotsAt vg 2 ∗ X86.physMemOwn (oldLen - newLen)) ∗
           (X86.ptsTo newBase .full (fullBs.take newLen) ∗
            X86.ptsToUninit (newBase + BitVec.ofNat 64 (min fullBs.length newLen))
              (newLen - min fullBs.length newLen) ∗
            X86.anonRange newBase newLen ∗
            X86.vmaTokenAt vg newBase newLen ∗
            ErrnoOwn tp ∗
            (FAlloca ∗ Fuser) ∗
            X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
            X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
            X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
            X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
            X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
            X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
            restHeap))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hSlabMerge) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm))
      (realloc_mremap_b43_wp (vg := vg) (pl := pl) (envCtx := envCtx) (cfg := cfg) (ab := ab)
        (onExit := onExit) (tp := tp) (bs := bs) (bsTail := bsTail)
        (oldReq := oldReq) (newReq := newReq) (physAvail := physAvail) (slotsAvail := slotsAvail)
        (st := st) (gPos := gPos) (oldAid := oldAid) (offUnits := offUnits)
        (newBase := newBase) (pad3 := pad3) (offPad := offPad) (sufMid := sufMid)
        (physMid := physAvail - (newLen - oldLen))
        (FAlloca := FAlloca ∗ Fuser)
        (FAllocaOut := midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser)
        (postRes := postRes)
        hgPos hInv hVa hidx hSl hBsLen hTailLen hGrow hNewLt64 hSc63 hLast0 hMpPos
        hFitOld hOldLeNew hNewLe36 hDiffLePhys hCap hVaG hNewLenMask
        hNMin hNAlign hNVa rfl hP3 hOP hSM
        (X86.Entails.trans (X86.sepConj_mono_left _ hFAllocaBack) (X86.bupd_frame_r _ _))
        (hB43Post newBase hNMin hNAlign hNVa))
  · intro u0 u1 u2 u3
    refine realloc_mremap_b42_fail (base := 0xffffffffffffffff#64) (by decide) ?_
    have hUnpack := mmap63_pack_unpack_eq vg g oldAid oldReq offUnits ptr pad3 offPad sufMid bs bsTail
      hLast0 hMpPos hSlLen hSl hPEq hFitOld hOldStrideLe hVaG hBsLen hTailLen hP3 hOP hSM
    dsimp only at hUnpack
    rw [hFullLen]
    refine X86.Entails.trans (by dsimp only [Frest, FAlloca]; sep_perm :
      _ ⊢ ((X86.ptsTo g.groupAddr .full fullBs ∗
            X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (oldLen - (13 + g.stride)) ∗
            X86.anonRange g.groupAddr oldLen ∗
            X86.vmaTokenAt vg g.groupAddr oldLen) ∗
           (X86.vaSlotsAt vg 2 ∗ X86.physMemOwn (newLen - oldLen) ∗ ErrnoOwn tp ∗
            FAlloca ∗ Fuser ∗
            X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
            X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
            X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
            X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
            X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
            X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
            restHeap ∗
            SlabPool x86VmResources vg (physAvail - (newLen - oldLen)) (slotsAvail - 2)))) ?_
    have hUnpack' :
        (X86.ptsTo g.groupAddr .full fullBs ∗
         X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (oldLen - (13 + g.stride)) ∗
         X86.anonRange g.groupAddr oldLen ∗
         X86.vmaTokenAt vg g.groupAddr oldLen) = _ := hUnpack
    rw [hUnpack']
    have hRestoreHeap := mmap63_restore_heap (vg := vg) (pl := pl) (ptr := ptr)
      (oldReq := oldReq) (newReq := newReq) (physAvail := physAvail) (slotsAvail := slotsAvail)
      (st := st) (gPos := gPos) (oldAid := oldAid) (offUnits := offUnits)
      (pad3 := pad3) (offPad := offPad) (sufMid := sufMid)
      hgPos hInv hVa hPEq hLast0 hMpPos hSlEq hOldLeNew hDiffLePhys hSlotsGe2 hP3 hOP hSM
    dsimp only [restHeap, mmap63RestHeap]
    refine X86.Entails.trans ?_ (hFb _ _ _ _ _ FAlloca _ hFAllocaBack hRestoreHeap)
    unfold AllocatorExtraInv
    refine X86.Entails.trans (X86.pure_sepConj_intro_left hCap X86.Entails.rfl) ?_
    exact X86.Entails.of_eq (by dsimp only [FAlloca]; sep_perm)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
/-- `B37..B43 + B47`: handles `newReq > min(availSize, 0x1ffeb)`.
    If `newReq ≤ 0x1ffeb` or `g.sc ≤ 47`, jumps to `B72` (`realloc_fallback_b72_wp`).
    If `g.sc = 63` and `newReq > 0x1ffeb`, resizes in-place (if `oldLen = newLen`) or via
    `__mremap` (`B47`, falling back to `B72` on `MAP_FAILED`), then updates `meta.mem`,
    `meta.flags`, sentinel `0#8`, and slack (`B44`/`B46` -> `B74`). -/
theorem realloc_mremap_b37_wp
    {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : ProofLib.X86.V4.X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop}
    {tp ptr : BitVec 64} {bs bsTail : List (BitVec 8)}
    {oldReq newReq physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    {gPos idx oldAid offUnits : Nat}
    {v9 v2 : Val} {Pgroup Fuser : X86.SepProp} {postRes : List Val → X86.SepProp}
    (hgPos : gPos < st.groups.length)
    (hInv : Pure.MallocngStateInv st)
    (hVa : X86VaBounds st)
    (hPEq : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits))
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hSl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc oldAid oldReq offUnits)
    (hBsLen : bs.length ≤ oldReq)
    (hTailLen : bsTail.length = oldReq - bs.length)
    (hGrow : oldReq ≤ newReq)
    (hPos : 1 ≤ newReq)
    (hNewLeMax : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hPhys : Pure.reallocPhysCost newReq ≤ physAvail)
    (hSlots : Pure.reallocSlotsCost newReq ≤ slotsAvail)
    (_hPtrBound : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hNewVma : Pure.mmapAllocPageBytes newReq 4080 ≤ vg.maxVmaBytes)
    (hToGroup : Pgroup ⊢ |==> GroupAt x86VmResources vg (st.groups[gPos]'hgPos))
    (hToMat : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC →
      let g := st.groups[gPos]'hgPos
      let oldRem := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
      (Pgroup ∗ X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail) ⊢
        ∃ₛ (pad3 offPad sufMid : List (BitVec 8)),
          ⌜pad3.length = 3 ∧
           offPad.length = (if offUnits == 0 then 0 else Pure.UNIT * offUnits - 4) ∧
           sufMid.length = (if oldRem == 0 then 0 else if oldRem ≤ 4 then oldRem - 1 else if oldRem == 5 then 0 else oldRem - 6)⌝ ∗
          X86.ptsTo g.groupAddr .full (mmap63ContigBytes g oldReq offUnits pad3 offPad sufMid bs bsTail) ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + g.stride)) (g.mapPages * 4096 - (13 + g.stride)) ∗
          X86.anonRange g.groupAddr (g.mapPages * 4096) ∗
          X86.vmaTokenAt vg g.groupAddr (g.mapPages * 4096))
    (hCallMremap : ∀ oldAddr oldSize newSize (mbs : List (BitVec 8)),
      envCtx.calls 5 ccSysv6 (mremapMaymoveVmaFnSpecAt vg tp oldAddr oldSize newSize mbs).spec)
    (hB43Post :
      (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC →
      idx = 0 →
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
            ((midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser) ∗
           X86.ptsTo newPtr .full bs ∗
           X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
           MallocngHeapInv x86VmResources vg pl physMid slotsAvail st' ∗
           AllocatorExtraInv physMid st' ∗
           ErrnoOwn tp) ⊢ |==> postRes [.int .w64 newPtr])
    (hFb : ∀ (v0' v1' v3' v4' v5' : Val) (F Pheap : X86.SepProp),
      (F ⊢ |==> midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab) →
      (Pheap ⊢ |==> MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st) →
      (F ∗ Fuser ∗ X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
       Pheap ∗ AllocatorExtraInv physAvail st ∗ ErrnoOwn tp) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab
          (fun rets => |==> postRes rets) (fun rets => |==> postRes rets)
          onExit 72
          [v0', v1', .int .w64 ptr, v3', v4', v5', .int .w64 (BitVec.ofNat 64 newReq),
           .int .w64 (ptr + BitVec.ofNat 64 oldReq)]) :
    let g := st.groups[gPos]'hgPos
    let availSize := (g.stride - Pure.IB) - Pure.UNIT * offUnits
    let flags16 := BitVec.zeroExtend 64 (BitVec.truncate 16 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))
    let post := fun rets => |==> postRes rets
    (Fuser ∗
     midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
     X86.ptsTo ptr .full bs ∗
     X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
     Pgroup ∗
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
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 37
        [.int .w64 flags16, v9, .int .w64 (g.slotEndAddr idx), .int .w64 g.metaAddr,
         .int .w64 ptr, .int .w64 (BitVec.ofNat 64 availSize),
         .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 (g.slotAddr idx),
         v2, .int .w64 (BitVec.ofNat 64 newReq), .int .w64 (ptr + BitVec.ofNat 64 oldReq)] := by
  intro g availSize flags16 post
  have hAllocasEq : midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab =
      (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 24) := by
    have hL : libc_reallocCert.l2Fn.allocas = [{ size := 24, align := 8 }] := rfl
    rw [hL, ProofLib.Core.V5.midAllocaRes_singleton]
    change (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 24 ∗ X86.emp) = _
    rw [X86.sepConj_emp]
  have hNewLt64 : newReq < 2 ^ 64 := by unfold Pure.MAX_MALLOC_REQ at hNewLeMax; omega
  have hGrpSplit := sepList_extract (GroupAt x86VmResources vg) st.groups gPos hgPos
  have hToHeap :
      (Pgroup ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
       X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
       sepList MetaSlot st.groups ∗
       sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
       sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
       FreeMetaRingSep st.freeMetaRing ∗
       X86.brkOwn st.brkStart st.brkCur ∗
       SlabPool x86VmResources vg physAvail slotsAvail) ⊢
      |==> MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st := by
    refine X86.Entails.trans (X86.sepConj_mono_left _ hToGroup) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    unfold MallocngHeapInv
    rw [hGrpSplit]
    exact X86.pure_sepConj_intro_left ⟨hInv, hVa⟩ (X86.Entails.of_eq (by sep_perm))
  -- Step `B37`: `newReq ≤ 0x1ffeb` -> `B72`, else -> `B38`
  wp_erased_steps
  wp_erased_term
  by_cases hSmall : newReq ≤ 0x1ffeb
  · have hCond : BitVec.ule (BitVec.ofNat 64 newReq) 0x000000000001ffeb#64 = true := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
      exact decide_eq_true (by omega)
    simp only [hCond, ↓reduceIte]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser ∗
           X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
           (Pgroup ∗ AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
            X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
            sepList MetaSlot st.groups ∗
            sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
            sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
            FreeMetaRingSep st.freeMetaRing ∗
            X86.brkOwn st.brkStart st.brkCur ∗
            SlabPool x86VmResources vg physAvail slotsAvail) ∗
           AllocatorExtraInv physAvail st ∗ ErrnoOwn tp)) ?_
    exact hFb _ _ _ _ _ _ _ (X86.bupd_intro _) hToHeap
  · have hCond : BitVec.ule (BitVec.ofNat 64 newReq) 0x000000000001ffeb#64 = false := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
      exact decide_eq_false (by omega)
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    -- Step `B38`: `g.sc ≤ 0x2f` -> `B72`, else (`g.sc = 63`) -> `B39`
    have hgw : Pure.GroupWf st g := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
    have hScOr : g.sc < 48 ∨ g.sc = Pure.MMAP_SC := hgw.2.2.2.2.2.2.2.2.1
    wp_erased_steps
    wp_erased_term
    conv =>
      rhs; arg 1
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, W.bits]
    rcases hScOr with hSc48 | hSc63
    · have hCondSc : BitVec.ule (BitVec.truncate 8 (BitVec.ofNat 64 g.sc)) 0x2f#8 = true := by
        have hAll : ∀ i : Fin 48, BitVec.ule (BitVec.truncate 8 (BitVec.ofNat 64 i.1)) 0x2f#8 = true := by decide
        exact hAll ⟨g.sc, hSc48⟩
      simp only [hCondSc, ↓reduceIte]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser ∗
             X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
             (Pgroup ∗ AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
              X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
              sepList MetaSlot st.groups ∗
              sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
              sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
              FreeMetaRingSep st.freeMetaRing ∗
              X86.brkOwn st.brkStart st.brkCur ∗
              SlabPool x86VmResources vg physAvail slotsAvail) ∗
             AllocatorExtraInv physAvail st ∗ ErrnoOwn tp)) ?_
      exact hFb _ _ _ _ _ _ _ (X86.bupd_intro _) hToHeap
    · have hCondSc : BitVec.ule (BitVec.truncate 8 (BitVec.ofNat 64 g.sc)) 0x2f#8 = false := by
        rw [hSc63]; decide
      simp only [hCondSc, Bool.false_eq_true, ↓reduceIte]
      -- Step `B39`: `(flags16 & 0xfc0) == 0xfc0` (TRUE since `g.sc = 63`!) -> `B41`
      have hSc63' : g.sc = 63 := hSc63
      have hLast0 : g.lastIdx = 0 := (hgw.2.2.2.2.2.2.2.2.2.1 hSc63).1
      have hMpPos : 0 < g.mapPages := (hgw.2.2.2.2.2.2.2.2.2.1 hSc63).2.1
      have hSlLen : g.slots.length = 1 := by have := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      have hIdx0 : idx = 0 := by dsimp only [g] at hSlLen; omega
      subst hIdx0
      have hMetaFlagsVal :
          Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages =
          BitVec.ofNat 64 ((if g.freeable then 32 else 0) + 63 * 64 + g.mapPages * 4096) := by
        rw [hLast0, hSc63']; exact packMetaFlags_mmap_val g.freeable g.mapPages
      have hFlagsCond : ((BitVec.truncate 16 flags16 &&& 0x0fc0#16) == 0x0fc0#16) = true := by
        dsimp only [flags16]; rw [hMetaFlagsVal]
        have hT16 : BitVec.truncate 16 (BitVec.zeroExtend 64
            (BitVec.truncate 16 (BitVec.ofNat 64 ((if g.freeable then 32 else 0) + 63 * 64 + g.mapPages * 4096)))) =
            BitVec.ofNat 16 ((if g.freeable then 32 else 0) + 63 * 64 + (g.mapPages % 16) * 4096) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega
        rw [hT16]
        have hAll : ∀ (fb : Bool) (hi : Fin 16),
            ((BitVec.ofNat 16 ((if fb then 32 else 0) + 63 * 64 + hi.1 * 4096) &&& 0x0fc0#16) == 0x0fc0#16) = true := by
          decide
        exact hAll g.freeable ⟨g.mapPages % 16, Nat.mod_lt _ (by decide)⟩
      wp_erased_steps
      wp_erased_term
      -- Open `MallocngHeapInv` + `AllocatorExtraInv` to inspect `MetaSlot g` and `GroupAt g`
      have hSf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hSl
      have hOffLe : offUnits ≤ 255 := hSf.off_ok.1 hSc63
      have hFitOld : 16 * offUnits + oldReq + 4 ≤ g.stride := hSf.fit_stride
      have hStrOld : g.stride = g.mapPages * 4096 - 16 := by
        unfold Pure.GroupDesc.stride; rw [hSc63]; exact Pure.groupStride_mmap
      have hOldFitPages : 16 * offUnits + oldReq + 20 ≤ g.mapPages * 4096 := by omega
      have hOldTight : g.mapPages * 4096 < 4096 + oldReq + 16 * offUnits + 20 := by
        have hSw := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 hidx
        rw [hSl] at hSw
        have := hSw.2.2.2.2.2 hSc63
        omega
      have hNewThr : Pure.MMAP_THRESHOLD ≤ newReq := by unfold Pure.MMAP_THRESHOLD; omega
      have hMremapBnds := Pure.realloc_mremap_budget_bounds hGrow (by omega) hNewThr hOffLe hOldFitPages hOldTight
      obtain ⟨hOldLeNew, hNewLe36, hFreeRefLeOld, hNewPhysLe, hDiffPhysLe, hSlotsGe2⟩ := hMremapBnds
      let oldLen := g.mapPages * 4096
      let newLen := Pure.mmapAllocPageBytes newReq (16 * offUnits)
      let newPages := newLen / 4096
      have hNewLenDiv : newLen % 4096 = 0 := by
        dsimp only [newLen]; unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
      have hNewPagesMul : newPages * 4096 = newLen := by dsimp only [newPages]; omega
      have hNewPagesPos : 0 < newPages := by
        have hGe := Pure.mmapAllocPageBytes_ge newReq (16 * offUnits)
        dsimp only [newPages, newLen] at hGe ⊢; omega
      have hNewFit : 16 + 16 * offUnits + newReq + 4 ≤ newPages * 4096 := by
        have hGe := Pure.mmapAllocPageBytes_ge newReq (16 * offUnits)
        rw [hNewPagesMul]; dsimp only [newLen]; omega
      have hNewLenLtMax : newLen ≤ vg.maxVmaBytes :=
        Nat.le_trans (mmapAllocPageBytes_mono (Nat.le_refl _) (by omega)) hNewVma
      have hOldAddrInfo := hgw.2.2.2.2.2.2.2.2.2.2.2.1 hMpPos
      have hOldMin : AsmCore.MMAP_MIN_ADDR ≤ g.groupAddr.toNat := hOldAddrInfo.2.1
      have hOldAlign : g.groupAddr.toNat % 4096 = 0 := hOldAddrInfo.2.2.1
      have hOldStrideLe : 16 + g.stride ≤ oldLen := by omega
      -- Unpack `AllocatorExtraInv` and split `MetaSlot g`
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (AllocatorExtraInv physAvail st ∗ _)) ?_
      unfold AllocatorExtraInv
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.sepConj_comm _ _))) ?_
      rw [X86.sepConj_assoc]
      refine X86.pure_sepConj_elim_left fun hCap => ?_
      have hMetaSplit := sepList_extract MetaSlot st.groups gPos hgPos
      let restHeap : X86.SepProp := mmap63RestHeap vg pl st gPos
      have hVaG : g.groupAddr.toNat + oldLen ≤ X86_USER_VA_LIMIT.toNat := by
        have := (hVa.2.1 g (List.getElem_mem hgPos)).2
        dsimp only [Pure.GroupDesc.physBytes] at this
        simp only [hMpPos, ↓reduceIte] at this; exact this
      have hMetaFlagsMask :
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages &&& 0xfffffffffffff000#64) =
          BitVec.ofNat 64 oldLen := by
        have hMpLt : g.mapPages * 4096 + 4096 < 2 ^ 64 := by
          have hVaLim : X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl
          have h1 : g.groupAddr.toNat + g.mapPages * 4096 ≤ 0x7ffffffff000 := hVaLim ▸ hVaG
          exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) h1) 4096) (by decide)
        rw [hLast0, hSc63']; exact packMetaFlags_mmap_and_f000 g.freeable g.mapPages hMpLt
      have hOffSub : ptr - g.slotAddr 0 = BitVec.ofNat 64 (16 * offUnits) := by
        rw [hPEq]; unfold Pure.UNIT; rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have hRawNew :
          BitVec.ofNat 64 (16 * offUnits) + BitVec.ofNat 64 newReq + 0x1013#64 =
          BitVec.ofNat 64 (16 * offUnits + newReq + 0x1013) := by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
      have hNewLenMask :
          (BitVec.ofNat 64 (16 * offUnits + newReq + 0x1013) &&& 0xfffffffffffff000#64) =
          BitVec.ofNat 64 newLen :=
        mmap_rawNew_and_f000 offUnits newReq (by omega)
      -- Now open `sepList MetaSlot` at `gPos` and fold `restHeap`, then step `B41` (`load64 (meta+32)` and `load64 (meta+16)`)
      rw [hMetaSplit]
      unfold MetaSlot
      simp only [Pure.META_OFF_PREV, Pure.META_OFF_NEXT, Pure.META_OFF_MEM,
        Pure.META_OFF_AVAIL_MASK, Pure.META_OFF_FREED_MASK, Pure.META_OFF_FLAGS]
      refine X86.Entails.trans (by
        dsimp only [restHeap, mmap63RestHeap, g]
        sep_perm :
        _ ⊢ (X86.ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
             X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
             X86.ptsToU64 (g.metaAddr + 0#64) .full g.prevMeta ∗
             X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
             X86.ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
             X86.ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
             Pgroup ∗
             X86.ptsTo ptr .full bs ∗
             X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail ∗
             Fuser ∗
             midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗
             restHeap ∗
             SlabPool x86VmResources vg physAvail slotsAvail ∗
             ErrnoOwn tp)) ?_
      -- Step `B41`
      wp_erased_steps
      wp_erased_term
      rw [hMetaFlagsMask, hOffSub, hRawNew, hNewLenMask]
      let hB43 := fun (newBase : BitVec 64) (pad3 offPad sufMid : List (BitVec 8))
          (physMid : Nat) (FAlloca : X86.SepProp) hNMin hNAlign hNVa
          (hPhysMidEq : physMid = physAvail - (Pure.mmapAllocPageBytes newReq (16 * offUnits) - (st.groups[gPos]'hgPos).mapPages * 4096))
          hPad3 hOffPad hSufMid hFAlloca =>
        realloc_mremap_b43_wp (vg := vg) (pl := pl) (envCtx := envCtx) (cfg := cfg) (ab := ab)
          (onExit := onExit) (tp := tp) (bs := bs) (bsTail := bsTail)
          (oldReq := oldReq) (newReq := newReq) (physAvail := physAvail) (slotsAvail := slotsAvail)
          (st := st) (gPos := gPos) (oldAid := oldAid) (offUnits := offUnits)
          (newBase := newBase) (pad3 := pad3) (offPad := offPad) (sufMid := sufMid)
          (physMid := physMid) (FAlloca := FAlloca)
          (FAllocaOut := midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser)
          (postRes := postRes)
          hgPos hInv hVa hidx hSl hBsLen hTailLen hGrow hNewLt64 hSc63 hLast0 hMpPos
          hFitOld hOldLeNew hNewLe36 (by omega) hCap hVaG hNewLenMask
          hNMin hNAlign hNVa hPhysMidEq hPad3 hOffPad hSufMid hFAlloca
          (by
            subst hPhysMidEq
            exact hB43Post hSc63 rfl hNewThr hOffLe hOldLeNew hDiffPhysLe hCap.1 newBase hNMin hNAlign hNVa)
      -- Apply caller-supplied materialized group packing (`hToMat hSc63`)!
      let oldRem := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
      have hSlEq : g.slots = [.userAlloc oldAid oldReq offUnits] := by
        cases hL : g.slots with
        | nil => simp [hL] at hSlLen
        | cons x xs =>
          cases xs with
          | nil =>
            have h0 : g.slots[0]'hidx = x := by simp [hL]
            rw [hSl] at h0; subst h0; rfl
          | cons _ _ => simp [hL] at hSlLen
      refine X86.Entails.trans (X86.Entails.of_eq (by sep_perm :
        _ = ((Pgroup ∗ X86.ptsTo ptr .full bs ∗ X86.ptsTo (ptr + BitVec.ofNat 64 bs.length) .full bsTail) ∗ _))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (hToMat hSc63)) ?_
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.sepExists_elim fun pad3 => ?_)
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.sepExists_elim fun offPad => ?_)
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.sepExists_elim fun sufMid => ?_)
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
      refine X86.pure_sepConj_elim_left fun ⟨hP3, hOP, hSM⟩ => ?_
      let fullBs := mmap63ContigBytes g oldReq offUnits pad3 offPad sufMid bs bsTail
      have hFullLen : fullBs.length = 13 + g.stride :=
        mmap63ContigBytes_len g oldReq offUnits pad3 offPad sufMid bs bsTail
          hFitOld hBsLen hTailLen hP3 hOP hSM
      -- Branch on `oldLen ≠ newLen` at `B41`!
      by_cases hLenEq : oldLen = newLen
      · have hCondNe : ((BitVec.ofNat 64 oldLen != BitVec.ofNat 64 newLen) : Bool) = false := by
          rw [hLenEq]; simp
        simp only [hCondNe, Bool.false_eq_true, ↓reduceIte]
        -- Step `B42`: `g.groupAddr == -1#64` is FALSE -> `B43`!
        have hNotNeg1 : (g.groupAddr == 0xffffffffffffffff#64) = false := by
          rw [beq_eq_false_iff_ne]; intro hz
          have hVaLt : X86_USER_VA_LIMIT.toNat < 2 ^ 64 - 1 := by decide
          rw [hz] at hVaG; simp at hVaG; omega
        wp_erased_steps
        wp_erased_term
        have hPhysMidSame : physAvail = physAvail - (Pure.mmapAllocPageBytes newReq (16 * offUnits) - g.mapPages * 4096) := by
          have h1 : g.mapPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * offUnits) := hLenEq
          omega
        have hTakeEq : fullBs.take newLen = fullBs := List.take_of_length_le (by rw [hFullLen]; omega)
        have hMinEq : min fullBs.length newLen = 13 + g.stride := by rw [hFullLen]; omega
        have hNVaSame : g.groupAddr.toNat + Pure.mmapAllocPageBytes newReq (16 * offUnits) ≤ X86_USER_VA_LIMIT.toNat := by
          have h1 : g.mapPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * offUnits) := hLenEq
          rw [← h1]; exact hVaG
        refine X86.Entails.trans (X86.Entails.of_eq ?_)
          (hB43 g.groupAddr pad3 offPad sufMid physAvail
            (midAllocaRes x86V4Arch.logic libc_reallocCert.l2Fn.allocas ab ∗ Fuser)
            hOldMin hOldAlign hNVaSame hPhysMidSame hP3 hOP hSM (X86.bupd_intro _))
        have h1 : g.mapPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * offUnits) := hLenEq
        dsimp only [g, fullBs, oldLen, newLen] at hTakeEq hMinEq ⊢
        rw [hTakeEq, hMinEq, ← h1]
        sep_perm
      · have hOldLt64 : oldLen < 2 ^ 64 := by
          have : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
          omega
        have hNewLt64' : newLen < 2 ^ 64 := by omega
        have hCondNe : ((BitVec.ofNat 64 oldLen != BitVec.ofNat 64 newLen) : Bool) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOldLt64, Nat.mod_eq_of_lt hNewLt64'] at this
          exact hLenEq this
        simp only [hCondNe, ↓reduceIte]
        -- Delegate `B47` (`__mremap` + `B42` -> `B43` or `B72`) to `realloc_mremap_b47_wp`
        refine X86.Entails.trans (X86.Entails.of_eq (by dsimp only [g, fullBs, oldLen, newLen, restHeap]; sep_perm))
          (realloc_mremap_b47_wp (vg := vg) (pl := pl) (envCtx := envCtx) (cfg := cfg) (ab := ab)
            (onExit := onExit) (tp := tp) (ptr := ptr) (bs := bs) (bsTail := bsTail)
            (pad3 := pad3) (offPad := offPad) (sufMid := sufMid)
            (oldReq := oldReq) (newReq := newReq) (physAvail := physAvail) (slotsAvail := slotsAvail)
            (st := st) (gPos := gPos) (oldAid := oldAid) (offUnits := offUnits)
            (v2 := v2) (Fuser := Fuser) (postRes := postRes)
            hgPos hInv hVa hPEq hidx hSl hSlLen hSlEq hBsLen hTailLen hGrow hPhys hSlots hNewLt64
            hSc63 hLast0 hMpPos hFitOld hOldStrideLe hOldAlign hOldLeNew hNewLe36 hNewLenLtMax
            hDiffPhysLe (by omega) hCap hVaG hNewLenMask hP3 hOP hSM hCallMremap
            (hB43Post hSc63 rfl hNewThr hOffLe hOldLeNew hDiffPhysLe hCap.1) hFb)

/-! ## 5. Entry `get_meta` / `get_stride` / `get_nominal_size` (`B0..B28`, `B49..B66`) & Top-Level Grow Theorem -/

private theorem realloc_slotEnd_add_eq (a : BitVec 64) (idx stride : Nat) :
    a + BitVec.ofNat 64 (idx * stride) + 16#64 + BitVec.ofNat 64 stride + 0xfffffffffffffffc#64 =
      a + BitVec.ofNat 64 (12 + (idx + 1) * stride) := by
  have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  rw [← add_neg4, h16, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSum : idx * stride + 16 + stride = (12 + (idx + 1) * stride) + 4 := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [← Nat.add_assoc, hSum, BitVec.ofNat_add, ← BitVec.add_assoc]
  generalize a + BitVec.ofNat 64 (12 + (idx + 1) * stride) = x
  bv_omega

private theorem realloc_slotEnd_sub_ptr_eq (a : BitVec 64) (idx stride offUnits req : Nat)
    (hFit : 16 * offUnits + req + 4 ≤ stride) :
    (a + BitVec.ofNat 64 (12 + (idx + 1) * stride)) -
      (a + BitVec.ofNat 64 (16 + idx * stride) + BitVec.ofNat 64 (16 * offUnits)) =
    BitVec.ofNat 64 (req + (stride - 4 - (16 * offUnits + req))) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hDiff : 12 + (idx + 1) * stride =
      (16 + idx * stride + 16 * offUnits) + (req + (stride - 4 - (16 * offUnits + req))) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [hDiff, BitVec.ofNat_add, ← BitVec.add_assoc]
  generalize a + BitVec.ofNat 64 (16 + idx * stride + 16 * offUnits) = x
  generalize BitVec.ofNat 64 (req + (stride - 4 - (16 * offUnits + req))) = y
  bv_omega

private theorem realloc_slotEnd_sub_rem_eq (ptr slotEnd : BitVec 64) (oldReq remSlack : Nat)
    (hSub : slotEnd - ptr = BitVec.ofNat 64 (oldReq + remSlack)) :
    slotEnd - BitVec.ofNat 64 remSlack = ptr + BitVec.ofNat 64 oldReq := by
  have h1 : slotEnd = ptr + BitVec.ofNat 64 (oldReq + remSlack) := by
    rw [← hSub]; bv_omega
  rw [h1, BitVec.ofNat_add, ← BitVec.add_assoc]
  bv_omega

private theorem realloc_load_u64_lo8 {envCtx : x86V4Arch.EnvCtx}
    {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {v : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base)
    (hCont : (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest (.int .w8 (v.truncate 8) :: env) k) :
    (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  have hSp : X86.ptsTo base dq (AsmCore.leBytes64 v) =
      (X86.ptsTo base dq [v.truncate 8] ∗ X86.ptsTo (base + 1#64) dq ((AsmCore.leBytes64 v).drop 1)) := by
    simpa [X86.ptsToU64, X86.ptsToU8] using ptsToU64_split_lo8 base dq v
  rw [hSp, X86.sepConj_assoc]
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := base) (dq := dq) (bs := [v.truncate 8]) hAddr (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  change (X86.ptsTo base dq [v.truncate 8] ∗
    (X86.ptsTo (base + 1#64) dq ((AsmCore.leBytes64 v).drop 1) ∗ F)) ⊢ _
  rw [← X86.sepConj_assoc, ← hSp]
  exact hCont

private theorem realloc_load_u64_lo16 {envCtx : x86V4Arch.EnvCtx}
    {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {v : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base)
    (hCont : (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest (.int .w16 (v.truncate 16) :: env) k) :
    (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit (.load .w16 addrVar :: rest) env k := by
  have hSp : X86.ptsTo base dq (AsmCore.leBytes64 v) =
      (X86.ptsTo base dq (AsmCore.leBytes16 (v.truncate 16)) ∗ X86.ptsTo (base + 2#64) dq ((AsmCore.leBytes64 v).drop 2)) := by
    simpa [X86.ptsToU64, X86.ptsToU16] using ptsToU64_split_lo16 base dq v
  rw [hSp, X86.sepConj_assoc]
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := base) (dq := dq) (bs := AsmCore.leBytes16 (v.truncate 16)) hAddr
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  change (X86.ptsTo base dq (AsmCore.leBytes16 (v.truncate 16)) ∗
    (X86.ptsTo (base + 2#64) dq ((AsmCore.leBytes64 v).drop 2) ∗ F)) ⊢ _
  rw [← X86.sepConj_assoc, ← hSp]
  exact hCont

set_option maxRecDepth 3000 in
/-- `B53 -> {B60 | B54 -> B56 -> B58 -> B60} -> B62 -> B64 -> B66 -> {B37 | B67}`:
    computes `slotStart`, `slotEnd`, `remSlack`, `availSize`, `oldEnd = ptr + oldReq`,
    verifies the end-of-payload and end-of-slot zero canaries, and dispatches to `B37`
    (`min availSize 0x1ffeb < newReq`) or `B67` (`newReq ≤ min availSize 0x1ffeb`). -/
private theorem realloc_nominal_b53_wp
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {g : Pure.GroupDesc} {ptr : BitVec 64} {idx oldReq newReq offUnits : Nat}
    {a5 : Val} {Psuf Frest : X86.SepProp}
    (hPEq : ptr = g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits))
    (hIdx32 : idx < 32) (hLast32 : g.lastIdx < 32) (hSc64 : g.sc < 64)
    (hFit : 16 * offUnits + oldReq + 4 ≤ g.stride)
    (hStrideLt : g.stride < Pure.PURE_USER_VA_LIMIT)
    (hRemLt32 : (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq) < 2 ^ 32)
    (hNewLt64 : newReq < 2 ^ 64)
    (hSufGe5 : 5 ≤ (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq) →
      ∃ Fsuf, Psuf =
        (X86.ptsTo (g.slotEndAddr idx + 0xfffffffffffffffb#64) .full [0#8] ∗
         X86.ptsTo (g.slotEndAddr idx + 0xfffffffffffffffc#64) .full
           (AsmCore.leBytes32 (BitVec.ofNat 32 ((g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)))) ∗
         Fsuf))
    (hSufPos : 0 < (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq) →
      ∃ Fsuf, Psuf = (X86.ptsTo (ptr + BitVec.ofNat 64 oldReq) .full [0#8] ∗ Fsuf))
    (hToB37 : ∀ (v9 : Val),
      min ((g.stride - Pure.IB) - Pure.UNIT * offUnits) 0x1ffeb < newReq →
      (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗
       X86.ptsToU8 (g.slotEndAddr idx) .full 0#8 ∗ Psuf ∗ Frest) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 37
          [.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 16 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))),
           v9, .int .w64 (g.slotEndAddr idx), .int .w64 g.metaAddr, .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 ((g.stride - Pure.IB) - Pure.UNIT * offUnits)),
           .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 (g.slotAddr idx),
           a5, .int .w64 (BitVec.ofNat 64 newReq), .int .w64 (ptr + BitVec.ofNat 64 oldReq)])
    (hToB67 :
      newReq ≤ min ((g.stride - Pure.IB) - Pure.UNIT * offUnits) 0x1ffeb →
      (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗
       X86.ptsToU8 (g.slotEndAddr idx) .full 0#8 ∗ Psuf ∗ Frest) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 67
          [.int .w64 (g.slotEndAddr idx), .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 ((g.stride - Pure.IB) - Pure.UNIT * offUnits)),
           .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 (g.slotAddr idx),
           a5, .int .w64 (BitVec.ofNat 64 newReq), .int .w64 (ptr + BitVec.ofNat 64 oldReq)]) :
    let remSlack := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
    let ibByte := Pure.ibHdrByte idx remSlack
    (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
     X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗
     X86.ptsToU8 (g.slotEndAddr idx) .full 0#8 ∗ Psuf ∗ Frest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 53
        [.int .w64 (BitVec.ofNat 64 g.stride), .int .w64 (BitVec.zeroExtend 64 ibByte),
         .int .w64 (BitVec.ofNat 64 idx), .int .w64 g.metaAddr, .int .w64 ptr, a5,
         .int .w64 (BitVec.ofNat 64 newReq)] := by
  intro remSlack ibByte
  let availSize := (g.stride - Pure.IB) - Pure.UNIT * offUnits
  let slotStart := g.slotAddr idx
  let slotEnd := g.slotEndAddr idx
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hAvailEq : availSize = oldReq + remSlack := by
    dsimp only [availSize, remSlack, Pure.IB, Pure.UNIT]; omega
  have hAvailLt64 : availSize < 2 ^ 64 := by
    dsimp only [availSize, Pure.IB, Pure.UNIT]; unfold Pure.PURE_USER_VA_LIMIT at hStrideLt; omega
  have hRemLt64 : remSlack < 2 ^ 64 := by omega
  have hSlotEndSub : slotEnd - ptr = BitVec.ofNat 64 availSize := by
    dsimp only [slotEnd]
    rw [hPEq, hAvailEq]
    dsimp only [remSlack]
    unfold Pure.GroupDesc.slotEndAddr Pure.GroupDesc.slotAddr Pure.UNIT Pure.IB
    exact realloc_slotEnd_sub_ptr_eq g.groupAddr idx g.stride offUnits oldReq hFit
  have hOldEndEq : slotEnd - BitVec.ofNat 64 remSlack = ptr + BitVec.ofNat 64 oldReq :=
    realloc_slotEnd_sub_rem_eq ptr slotEnd oldReq remSlack (by rw [hSlotEndSub, hAvailEq])
  -- Shared continuation from `B60` (`remSlack64 = BitVec.ofNat 64 remSlack`)
  have hB60 :
      (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗ Psuf ∗ Frest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 60
        [.int .w64 (BitVec.ofNat 64 remSlack), .int .w64 slotEnd, .int .w64 g.metaAddr,
         .int .w64 ptr, .int .w64 slotStart, a5, .int .w64 (BitVec.ofNat 64 newReq)] := by
    -- B60: `availSize = slotEnd - ptr`, `availSize ≥ remSlack` (TRUE) -> B62
    wp_erased_steps
    wp_erased_term
    rw [hSlotEndSub]
    have hUge : BitVec.ule (BitVec.ofNat 64 remSlack) (BitVec.ofNat 64 availSize) = true := by
      simp only [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hAvailLt64, Nat.mod_eq_of_lt hRemLt64]
      exact decide_eq_true (by omega)
    simp only [hUge, ↓reduceIte]
    -- B62: `oldEnd = slotEnd - remSlack = ptr + oldReq`, load `u8 oldEnd = 0#8`, check `== 0#8` -> B64
    have hB64 :
        (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
         X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
         X86.ptsToU8 slotEnd .full 0#8 ∗ Psuf ∗ Frest) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 64
          [.int .w64 slotEnd, .int .w64 g.metaAddr, .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 availSize), .int .w64 slotStart, a5,
           .int .w64 (BitVec.ofNat 64 newReq), .int .w64 (ptr + BitVec.ofNat 64 oldReq)] := by
      -- B64: load `u8 (slotEnd + 0#64) = 0#8`, check `== 0#8` -> B66
      wp_erased_enter
      repeat wp_erased_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo slotEnd .full [0#8] ∗
             (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
              X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
              Psuf ∗ Frest))) ?_
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
        (a := slotEnd) (dq := .full) (bs := [0#8])
        (by simp [envGet, List.getD, Option.getD_some, Val.as64])
        (by simp [MemW.bytes]) ?_
      simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
      wp_erased_steps
      wp_erased_term
      simp only [beq_self_eq_true, ↓reduceIte]
      -- B66: load `u16 (g.metaAddr + 32#64)` = `flags.truncate 16`, extract `sc`, dispatch `B37 | B67`
      wp_erased_enter
      repeat wp_erased_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
             (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
              X86.ptsToU8 slotEnd .full 0#8 ∗ Psuf ∗ Frest))) ?_
      refine realloc_load_u64_lo16 (base := g.metaAddr + 32#64) (dq := .full) (v := flags)
        (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
      wp_erased_steps
      wp_erased_term
      have hScIns : BitVec.zeroExtend 64
          (BitVec.truncate 32 (bvInsertBits 0 16 (BitVec.zeroExtend 64 (BitVec.truncate 16 flags))
            (BitVec.zeroExtend 64 (BitVec.truncate 16 flags >>> 6))) &&& 63#32) =
          BitVec.ofNat 64 g.sc := by
        have h1 := packMetaFlags_sc_insert16 (lastIdx := g.lastIdx) (freeable := g.freeable)
          (sc := g.sc) (mapPages := g.mapPages) hLast32 hSc64
        simp only [W.bits] at h1
        dsimp only [flags]; rw [h1]
        have hAll : ∀ s : Fin 64, BitVec.zeroExtend 64 (BitVec.ofNat 32 s.1) = BitVec.ofNat 64 s.1 := by decide
        exact hAll ⟨g.sc, hSc64⟩
      have hSelEq :
          (if (BitVec.ofNat 64 availSize).ule 0x1ffeb#64 = true then
             BitVec.ofNat 64 availSize else 0x1ffeb#64) =
          BitVec.ofNat 64 (min availSize 0x1ffeb) := by
        by_cases hLe : availSize ≤ 0x1ffeb
        · have hT : (BitVec.ofNat 64 availSize).ule 0x1ffeb#64 = true := by
            simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAvailLt64]
            exact decide_eq_true (by omega)
          simp [hT, Nat.min_eq_left hLe]
        · have hF : (BitVec.ofNat 64 availSize).ule 0x1ffeb#64 = false := by
            simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAvailLt64]
            exact decide_eq_false (by omega)
          simp [hF, Nat.min_eq_right (Nat.le_of_not_le hLe)]
      have hMinLt64 : min availSize 0x1ffeb < 2 ^ 64 := by omega
      by_cases hGt : min availSize 0x1ffeb < newReq
      · have hCond : BitVec.ult (BitVec.ofNat 64 (min availSize 0x1ffeb)) (BitVec.ofNat 64 newReq) = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMinLt64, Nat.mod_eq_of_lt hNewLt64]
          exact decide_eq_true hGt
        simp only [
          
          W.bits, hSelEq, hCond, ↓reduceIte, hScIns]
        exact X86.Entails.trans (by sep_perm) (hToB37 _ hGt)
      · have hCond : BitVec.ult (BitVec.ofNat 64 (min availSize 0x1ffeb)) (BitVec.ofNat 64 newReq) = false := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMinLt64, Nat.mod_eq_of_lt hNewLt64]
          exact decide_eq_false hGt
        simp only [
          
          W.bits, hSelEq, hCond, Bool.false_eq_true, ↓reduceIte, hScIns]
        exact X86.Entails.trans (by sep_perm) (hToB67 (by omega))
    -- Step B62: either `remSlack = 0` (`oldEnd = slotEnd`) or `0 < remSlack` (use `hSufPos`)
    wp_erased_enter
    repeat wp_erased_pure
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
    by_cases hR0 : remSlack = 0
    · have hOldIsEnd : ptr + BitVec.ofNat 64 oldReq = slotEnd := by
        rw [← hOldEndEq, hR0]; bv_omega
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo slotEnd .full [0#8] ∗
             (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
              X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
              Psuf ∗ Frest))) ?_
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
        (a := slotEnd) (dq := .full) (bs := [0#8])
        (by simp [envGet, List.getD, Option.getD_some, Val.as64]; rw [hOldEndEq, hOldIsEnd])
        (by simp [MemW.bytes]) ?_
      simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
      wp_erased_steps
      wp_erased_term
      simp only [beq_self_eq_true, ↓reduceIte, hOldEndEq]
      exact X86.Entails.trans (by sep_perm) hB64
    · obtain ⟨Fsuf, hPsufEq⟩ := hSufPos (by omega)
      rw [hPsufEq]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (ptr + BitVec.ofNat 64 oldReq) .full [0#8] ∗
             (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
              X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
              X86.ptsToU8 slotEnd .full 0#8 ∗ Fsuf ∗ Frest))) ?_
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
        (a := ptr + BitVec.ofNat 64 oldReq) (dq := .full) (bs := [0#8])
        (by simp [envGet, List.getD, Option.getD_some, Val.as64]; exact hOldEndEq)
        (by simp [MemW.bytes]) ?_
      simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
      wp_erased_steps
      wp_erased_term
      simp only [beq_self_eq_true, ↓reduceIte, hOldEndEq]
      refine X86.Entails.trans ?_ hB64
      rw [hPsufEq]; sep_perm
  -- Step B53: load `g.groupAddr` from `g.metaAddr + 16#64`, compute `slotStart`/`slotEnd`, branch on `tag5 ≤ 4`
  wp_erased_enter
  repeat wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 g.groupAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  wp_erased_steps
  wp_erased_term
  have hIdxZext : BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.ofNat 64 idx)) = BitVec.ofNat 64 idx := by
    have hAll : ∀ i : Fin 32, BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.ofNat 64 i.1)) = BitVec.ofNat 64 i.1 := by decide
    exact hAll ⟨idx, hIdx32⟩
  have hSlotStartEq : g.groupAddr + BitVec.ofNat 64 idx * BitVec.ofNat 64 g.stride + 16#64 = slotStart := by
    dsimp only [slotStart]; unfold Pure.GroupDesc.slotAddr
    rw [← BitVec.ofNat_mul, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
  have hSlotEndEq : g.groupAddr + BitVec.ofNat 64 idx * BitVec.ofNat 64 g.stride + 16#64 +
      BitVec.ofNat 64 g.stride + 0xfffffffffffffffc#64 = slotEnd := by
    dsimp only [slotEnd]; unfold Pure.GroupDesc.slotEndAddr
    rw [← BitVec.ofNat_mul]; exact realloc_slotEnd_add_eq g.groupAddr idx g.stride
  have hTag5Eq : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 ibByte)) >>> 5 =
      BitVec.ofNat 8 (Pure.ibHdrTag5 remSlack) := by
    have hT : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 ibByte)) = ibByte := by
      have hAll : ∀ b : BitVec 8, BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) = b := by decide
      exact hAll ibByte
    rw [hT]; dsimp only [ibByte]
    apply BitVec.eq_of_toNat_eq
    have hS := Pure.ibHdrByte_shr5 (idx := idx) (remSlack := remSlack) hIdx32
    have hTagLt : Pure.ibHdrTag5 remSlack < 6 := by
      unfold Pure.ibHdrTag5
      by_cases h0 : remSlack = 0
      · simp [h0]
      · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : remSlack ≤ 4 <;> simp [h4] <;> omega
    simpa [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : Pure.ibHdrTag5 remSlack < 256)] using hS
  have hInsTag5 :
      bvInsertBits 0 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 ibByte)))
        (BitVec.zeroExtend 64 (BitVec.ofNat 8 (Pure.ibHdrTag5 remSlack))) =
      BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack) := by
    have hTagLt : Pure.ibHdrTag5 remSlack < 6 := by
      unfold Pure.ibHdrTag5
      by_cases h0 : remSlack = 0
      · simp [h0]
      · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : remSlack ≤ 4 <;> simp [h4] <;> omega
    have hZeroHi : ∀ b : BitVec 8,
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) &&&
          ~~~(BitVec.ofNat 64 (2 ^ 8 - 1) <<< 0) = 0#64 := by decide
    have hAll : ∀ t : Fin 6,
        (0#64 ||| ((BitVec.zeroExtend 64 (BitVec.ofNat 8 t.1) &&& BitVec.ofNat 64 (2 ^ 8 - 1)) <<< 0)) =
        BitVec.ofNat 64 t.1 := by decide
    unfold bvInsertBits; dsimp only
    rw [hZeroHi ibByte]
    exact hAll ⟨Pure.ibHdrTag5 remSlack, hTagLt⟩
  have hSlotEndFromStart : slotStart + BitVec.ofNat 64 g.stride + 0xfffffffffffffffc#64 = slotEnd := by
    rw [← hSlotStartEq]; exact hSlotEndEq
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte,
    hIdxZext, hSlotStartEq, hSlotEndFromStart, hTag5Eq, hInsTag5, W.bits]
  by_cases hRem4 : remSlack ≤ 4
  · have hTagEq : Pure.ibHdrTag5 remSlack = remSlack := by
      unfold Pure.ibHdrTag5; by_cases h0 : remSlack = 0 <;> simp [h0, hRem4]
    have hUle : BitVec.ule (BitVec.ofNat 8 (Pure.ibHdrTag5 remSlack)) 4#8 = true := by
      rw [hTagEq]
      have hAll : ∀ r : Fin 5, BitVec.ule (BitVec.ofNat 8 r.1) 4#8 = true := by decide
      exact hAll ⟨remSlack, by omega⟩
    have hZextR : BitVec.zeroExtend 64 (BitVec.ofNat 8 remSlack) = BitVec.ofNat 64 remSlack := by
      have hAll : ∀ r : Fin 5, BitVec.zeroExtend 64 (BitVec.ofNat 8 r.1) = BitVec.ofNat 64 r.1 := by decide
      exact hAll ⟨remSlack, by omega⟩
    rw [hUle]; simp only [↓reduceIte, hTagEq, hZextR]
    exact hB60
  · have hTag5 : Pure.ibHdrTag5 remSlack = 5 := by
      unfold Pure.ibHdrTag5; simp [beq_false_of_ne (by omega : remSlack ≠ 0), hRem4]
    have hUle : BitVec.ule (BitVec.ofNat 8 (Pure.ibHdrTag5 remSlack)) 4#8 = false := by
      rw [hTag5]; decide
    rw [hUle]; simp only [Bool.false_eq_true, ↓reduceIte, hTag5]
    -- B54: `5#8 == 5#8` -> B56
    wp_erased_steps
    wp_erased_term
    simp only [W.bits, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
    rw [show (BitVec.truncate 8 5#64 == 5#8) = true by decide]
    simp only [↓reduceIte]
    -- B56: load `u32 (slotEnd + -4)` = `remSlack`, check `remSlack > 4` -> B58 -> load `u8 (slotEnd + -5) = 0#8` -> B60
    obtain ⟨Fsuf, hPsufEq⟩ := hSufGe5 (by omega)
    rw [hPsufEq]
    wp_erased_enter
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) ∗
           (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
            X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
            X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
            X86.ptsToU8 slotEnd .full 0#8 ∗ Fsuf ∗ Frest))) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
      (a := slotEnd + 0xfffffffffffffffc#64) (dq := .full)
      (bs := AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))
      (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
    wp_erased_steps
    wp_erased_term
    have hZextRem : BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack) = BitVec.ofNat 64 remSlack := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hRemLt32, Nat.mod_eq_of_lt hRemLt64]
    have hUgt4 : BitVec.ult 4#64 (BitVec.ofNat 64 remSlack) = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt64]
      exact decide_eq_true (by omega)
    simp only [hZextRem, hUgt4, ↓reduceIte]
    -- B58: load `u8 (slotEnd + -5) = 0#8` -> B60
    wp_erased_enter
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
           (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) ∗
            X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
            X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
            X86.ptsToU8 slotEnd .full 0#8 ∗ Fsuf ∗ Frest))) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
      (a := slotEnd + 0xfffffffffffffffb#64) (dq := .full) (bs := [0#8])
      (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
    wp_erased_steps
    wp_erased_term
    simp only [beq_self_eq_true, ↓reduceIte]
    refine X86.Entails.trans ?_ hB60
    rw [hPsufEq]; sep_perm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 3000 in
/-- `B0..B28` + `B49..B52 -> B53`: verifies `ptr ≠ 0`, `newReq ≤ MAX_MALLOC_REQ`, `get_meta(ptr)`,
    and `get_stride(g)`, delivering the exact `B53` entry arguments with all spatial pieces intact. -/
private theorem realloc_get_meta_b0_wp
    {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {st : Pure.MallocngState} {gPos idx oldAid oldReq newReq offUnits ai : Nat}
    {ptr : BitVec 64} {a2 a3 a4 a5 : Val} {Frest : X86.SepProp}
    (uf : UserAllocFacts st gPos idx oldAid oldReq offUnits ai)
    (hPEq : ptr = (st.groups[gPos]'uf.hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits))
    (hPNe0 : ptr ≠ 0#64)
    (hNewLeMax : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hToB53 :
      let g := st.groups[gPos]'uf.hgPos
      let ma := st.metaAreas[ai]'uf.hai
      let remSlack := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
      let totalOff := idx * (g.stride / 16) + offUnits
      let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
      let ibByte := Pure.ibHdrByte idx remSlack
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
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
       Frest) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 53
          [.int .w64 (BitVec.ofNat 64 g.stride), .int .w64 (BitVec.zeroExtend 64 ibByte),
           .int .w64 (BitVec.ofNat 64 idx), .int .w64 g.metaAddr, .int .w64 ptr, a5,
           .int .w64 (BitVec.ofNat 64 newReq)]) :
    let g := st.groups[gPos]'uf.hgPos
    let ma := st.metaAreas[ai]'uf.hai
    let remSlack := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + oldReq)
    let totalOff := idx * (g.stride / 16) + offUnits
    let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    let ibByte := Pure.ibHdrByte idx remSlack
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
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
     Frest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 0
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 newReq), a2, a3, a4, a5] := by
  intro g ma remSlack totalOff flags ibByte
  have hPAlign := userAllocFacts_ptr_align16 uf
  have hIdx32 := uf.hidx_lt32
  have hLast32 := uf.hlast_lt
  have hIdxLe := uf.hidx_le
  have hTotLe := uf.htotalOff_le
  have hNewLt64 : newReq < 2 ^ 64 := by unfold Pure.MAX_MALLOC_REQ at hNewLeMax; omega
  have hNewNotGt : BitVec.ult 0x7fffffffffffeffe#64 (BitVec.ofNat 64 newReq) = false := by
    unfold Pure.MAX_MALLOC_REQ at hNewLeMax
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt64]
    exact decide_eq_false (by omega)
  have hPNe0Bool : (ptr == 0#64) = false := beq_false_of_ne hPNe0
  have hAlignCond : ((BitVec.truncate 8 ptr &&& 0x0f#8) == 0#8) = true := by
    rw [hPEq]; exact trunc8_and15_eq_zero' hPAlign.2
  have hIbIdx32 : (BitVec.zeroExtend 32 ibByte &&& 0x1f#32) = BitVec.ofNat 32 idx := by
    have h := Pure.ibHdrByte_idx (remSlack := remSlack) hIdx32
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hlt : ibByte.toNat < 2 ^ 32 := Nat.lt_trans ibByte.isLt (by decide)
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]
    exact h
  have hIdxZext64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 idx) = BitVec.ofNat 64 idx := by
    have hAll : ∀ i : Fin 32, BitVec.zeroExtend 64 (BitVec.ofNat 32 i.1) = BitVec.ofNat 64 i.1 := by decide
    exact hAll ⟨idx, hIdx32⟩
  have hBaseRecover0 :
      ptr - BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 16 totalOff) <<< 4) +
        0xfffffffffffffff0#64 = g.groupAddr := by
    rw [show BitVec.setWidth 32 (BitVec.ofNat 16 totalOff) = (BitVec.ofNat 16 totalOff).zeroExtend 32 from rfl,
        shl4_sext64_eq_mul16' hTotLe, ← add_neg16, hPEq]
    exact get_meta_groupAddr_recover uf.hstride_mod16
  have hBaseRecover :
      ptr - BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 16 totalOff)) <<< 4) +
        0xfffffffffffffff0#64 = g.groupAddr := by
    have htr : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 16 totalOff)) =
        BitVec.setWidth 32 (BitVec.ofNat 16 totalOff) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [htr]; exact hBaseRecover0
  -- Shared `B52 -> B53` (`get_stride` via `size_classes[sc]`) when `g.sc < 48` and `(g.mapPages = 0 ∨ g.lastIdx ≠ 0)`
  have hB52 : g.sc < 48 → (g.mapPages = 0 ∨ g.lastIdx ≠ 0) →
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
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
       Frest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 52
        [.int .w64 (BitVec.zeroExtend 64 ibByte), .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 g.metaAddr, .int .w64 ptr, a5, .int .w64 (BitVec.ofNat 64 newReq)] := by
    intro hSc48 hNotSingle
    have hStrideEq : g.stride = Pure.sizeClassStride g.sc :=
      Pure.groupStride_multi_slot hSc48 (by rcases hNotSingle with h | h; exact Or.inr h; exact Or.inl h)
    wp_erased_enter
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗ _)) ?_
    refine realloc_load_u64_lo16 (base := g.metaAddr + 32#64) (dq := .full)
      (v := flags) (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
    repeat wp_erased_pure
    have hScIns : BitVec.zeroExtend 64
        (BitVec.truncate 32 (bvInsertBits 0 16 (BitVec.zeroExtend 64 (BitVec.truncate 16 flags))
          (BitVec.zeroExtend 64 (BitVec.truncate 16 flags >>> 6))) &&& 63#32) =
        BitVec.ofNat 64 g.sc := by
      have h1 := packMetaFlags_sc_insert16 (lastIdx := g.lastIdx) (freeable := g.freeable)
        (sc := g.sc) (mapPages := g.mapPages) hLast32 (by omega)
      simp only [W.bits] at h1
      dsimp only [flags]; rw [h1]
      have hAll : ∀ s : Fin 48, BitVec.zeroExtend 64 (BitVec.ofNat 32 s.1) = BitVec.ofNat 64 s.1 := by decide
      exact hAll ⟨g.sc, hSc48⟩
    have hScAddr : envCtx.symAddr 2 +
        (BitVec.setWidth 64
          (BitVec.setWidth 32
            (bvInsertBits 0 16 (BitVec.setWidth 64 (BitVec.setWidth 16 flags))
              (BitVec.setWidth 64 (BitVec.setWidth 16 flags) >>> 6))) &&&
          63#64) <<< 1 =
        pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc) := by
      have h1 : BitVec.setWidth 64
          (BitVec.setWidth 32
            (bvInsertBits 0 16 (BitVec.setWidth 64 (BitVec.setWidth 16 flags))
              (BitVec.setWidth 64 (BitVec.setWidth 16 flags) >>> 6))) &&& 63#64 =
          BitVec.ofNat 64 g.sc := by
        have hZ : BitVec.setWidth 64 (BitVec.setWidth 16 flags) >>> 6 =
            BitVec.zeroExtend 64 (BitVec.truncate 16 flags >>> 6) := by bv_omega
        rw [hZ, show BitVec.setWidth 64 (BitVec.setWidth 16 flags) =
          BitVec.zeroExtend 64 (BitVec.truncate 16 flags) from rfl]
        have hMove : BitVec.setWidth 64 (BitVec.setWidth 32 (bvInsertBits 0 16
            (BitVec.zeroExtend 64 (BitVec.truncate 16 flags))
            (BitVec.zeroExtend 64 (BitVec.truncate 16 flags >>> 6)))) &&& 63#64 =
            BitVec.zeroExtend 64 (BitVec.truncate 32 (bvInsertBits 0 16
              (BitVec.zeroExtend 64 (BitVec.truncate 16 flags))
              (BitVec.zeroExtend 64 (BitVec.truncate 16 flags >>> 6))) &&& 63#32) := by
          generalize bvInsertBits 0 16 (BitVec.zeroExtend 64 (BitVec.truncate 16 flags))
            (BitVec.zeroExtend 64 (BitVec.truncate 16 flags >>> 6)) = x
          apply BitVec.eq_of_toNat_eq
          have hAnd63 : ∀ n : Nat, n &&& 63 = n % 64 := fun n => by
            rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
          simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_and, BitVec.toNat_setWidth,
            show (63#64).toNat = 63 from rfl, show (63#32).toNat = 63 from rfl, hAnd63]
          omega
        rw [hMove, hScIns]
      have hAll : ∀ s : Fin 48, BitVec.ofNat 64 s.1 <<< 1 = BitVec.ofNat 64 (2 * s.1) := by decide
      rw [h1, hSym2, hAll ⟨g.sc, hSc48⟩]
    have hDupSc : RODataAtomLoaded malloc_size_classesAtom pl ⊢
        X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) .discarded
          (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc))) ∗
        RODataAtomLoaded malloc_size_classesAtom pl :=
      X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _))
        (X86.sepConj_mono_left _ (rodata_size_classes_u16 pl hSc48))
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hDupSc) ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc))) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
      (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) (dq := .discarded)
      (bs := AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)))
      (by simp [envGet, List.getD, Option.getD_some, Val.as64, x86V4Arch, x86V4ArchWith, hScAddr]) (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
    wp_erased_steps
    wp_erased_term
    have hStrShl : BitVec.signExtend 64
        (BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)) <<< 4) =
        BitVec.ofNat 64 g.stride := by
      rw [hStrideEq]; unfold Pure.sizeClassStride Pure.UNIT
      have hAll : ∀ s : Fin 48,
          BitVec.signExtend 64 (BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits s.1)) <<< 4) =
          BitVec.ofNat 64 (Pure.sizeClassUnits s.1 * 16) := by decide
      exact hAll ⟨g.sc, hSc48⟩
    rw [hStrShl]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((RODataAtomLoaded malloc_size_classesAtom pl ∗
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
            Frest) ∗
           X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc))))) ?_
    exact X86.Entails.trans (X86.sepConj_elim_left _ _) hToB53
  -- Shared `B27 -> {B51 -> B52 | B28 -> B49 -> {B52 | B50}} -> B53`
  have hB27 :
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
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
       Frest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg libc_reallocCert.l2Fn ab post post onExit 27
        [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff)),
         .int .w64 g.metaAddr, .int .w64 ptr, a5, .int .w64 (BitVec.ofNat 64 newReq)] := by
    wp_erased_enter
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := g.metaAddr + 32#64) (dq := .full) (bs := AsmCore.leBytes64 flags)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    wp_erased_steps
    wp_erased_term
    have hMapBytes : (flags &&& 0xfffffffffffff000#64) = BitVec.ofNat 64 (g.mapPages * 4096) :=
      packMetaFlags_mapBytes
    rw [hMapBytes]
    by_cases hMp0 : g.mapPages = 0
    · have hSc48 : g.sc < 48 := by
        rcases uf.hsc_cases with h | h
        · exact h
        · exfalso; have h2 := (uf.hmmap_shape h).2.1; change 0 < g.mapPages at h2; omega
      simp only [hMp0, Nat.zero_mul, beq_self_eq_true, ↓reduceIte]
      -- B51: load `u8 (ptr + -3)` = `ibByte` -> B52
      wp_erased_enter
      repeat wp_erased_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
        (a := ptr + 0xfffffffffffffffd#64) (dq := .full) (bs := [ibByte])
        (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes]) ?_
      simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
      wp_erased_steps
      wp_erased_term
      rw [hIbIdx32, hIdxZext64]
      exact X86.Entails.trans (by sep_perm) (hB52 hSc48 (Or.inl hMp0))
    · have hMpPos : 0 < g.mapPages := by omega
      have hMb := uf.hmap_bound hMpPos
      have hMpLt64 : g.mapPages * 4096 < 2 ^ 64 := by
        have hLim : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
        have h2 : g.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT := hMb.2
        omega
      have hMpNe0 : (BitVec.ofNat 64 (g.mapPages * 4096) == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro hz
        have := congrArg BitVec.toNat hz
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMpLt64] at this; omega
      simp only [hMpNe0, Bool.false_eq_true, ↓reduceIte]
      -- B28: check `totalOff ≤ (mapPages * 4096 >>> 4) - 1` (TRUE!) -> B49
      wp_erased_steps
      wp_erased_term
      have hMapMask : (BitVec.ofNat 64 (g.mapPages * 4096) &&& 0xfffffffffffff000#64) =
          BitVec.ofNat 64 (g.mapPages * 4096) := by
        have hAnd : ∀ x : BitVec 64, (x &&& 0xfffffffffffff000#64) &&& 0xfffffffffffff000#64 =
            x &&& 0xfffffffffffff000#64 := fun x => by simp [BitVec.and_assoc, BitVec.and_self]
        rw [← hMapBytes]; exact hAnd flags
      have hMapShr : BitVec.ofNat 64 (g.mapPages * 4096) >>> 4 - 1#64 =
          BitVec.ofNat 64 (g.mapPages * 256 - 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hMpLt64, Nat.shiftRight_eq_div_pow]
        have h1 : g.mapPages * 4096 / 2 ^ 4 = g.mapPages * 256 := by omega
        rw [h1]
        have hGe1 : 1 ≤ g.mapPages * 256 := by omega
        have hLt : g.mapPages * 256 < 2 ^ 64 := by omega
        omega
      have hTotUle : BitVec.ule (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff))
          (BitVec.ofNat 64 (g.mapPages * 256 - 1)) = true := by
        have h1 : 16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096 := hMb.1
        have hIdxLe' : idx ≤ g.lastIdx := hIdxLe
        have hTotLe' : totalOff ≤ 65535 := hTotLe
        have hmul16 : 16 * totalOff < (g.lastIdx + 1) * g.stride := by
          have hmod16 : g.stride % 16 = 0 := uf.hstride_mod16
          have hmul_eq : 16 * (g.stride / 16) = g.stride := by omega
          have htot : 16 * totalOff = idx * g.stride + 16 * offUnits := by
            dsimp only [totalOff]; rw [Nat.mul_add, Nat.mul_left_comm, hmul_eq]
          rw [htot]
          have hfit : 16 * offUnits + oldReq + 4 ≤ g.stride := uf.hfit
          have hle1 : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride :=
            Nat.mul_le_mul_right g.stride (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hle1; omega
        simp only [BitVec.ule, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : totalOff < 2 ^ 16),
          Nat.mod_eq_of_lt (by omega : totalOff < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64)]
        exact decide_eq_true (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, W.bits,
        show (BitVec.ofNat 64 (4#8).toNat).toNat % 64 = 4 from rfl,
        hMapBytes, hMapShr, hTotUle]
      -- B49: load `u8 (ptr + -3)` = `ibByte`, load `u8 (g.metaAddr + 32#64)` = `flags.truncate 8`, check `(lastIdx != 0)`
      wp_erased_enter
      repeat wp_erased_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
        (a := ptr + 0xfffffffffffffffd#64) (dq := .full) (bs := [ibByte])
        (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes]) ?_
      simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
      repeat wp_erased_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗ _)) ?_
      refine realloc_load_u64_lo8 (base := g.metaAddr + 32#64) (dq := .full)
        (v := flags) (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
      wp_erased_steps
      wp_erased_term
      have hLastMask : (BitVec.truncate 8 flags &&& 0x1f#8) = BitVec.ofNat 8 g.lastIdx :=
        packMetaFlags_lastIdx hLast32
      rw [hLastMask, hIbIdx32, hIdxZext64]
      by_cases hLast0 : g.lastIdx = 0
      · simp only [hLast0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        -- B50: `stride = mapPages * 4096 - 16` -> B53
        wp_erased_steps
        wp_erased_term
        have hStrSingle : BitVec.ofNat 64 (g.mapPages * 4096) - 16#64 = BitVec.ofNat 64 g.stride := by
          have hStrEq : g.stride = g.mapPages * 4096 - 16 := by
            unfold Pure.GroupDesc.stride Pure.groupStride
            rcases uf.hsc_cases with h48 | h63
            · have h48' : g.sc < 48 := h48
              simp [hLast0, hMpPos]
            · rw [h63]; exact Pure.groupStride_mmap
          rw [hStrEq]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hMpLt64, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 - 16 < 2 ^ 64)]
          omega
        rw [hStrSingle]
        exact X86.Entails.trans (by sep_perm) hToB53
      · have hSc48 : g.sc < 48 := by
          rcases uf.hsc_cases with h | h
          · exact h
          · exfalso; exact hLast0 (uf.hmmap_shape h).1
        have hLastNe : ((BitVec.ofNat 8 g.lastIdx != 0#8) : Bool) = true := by
          have hAll : ∀ l : Fin 32, l.1 ≠ 0 → ((BitVec.ofNat 8 l.1 != 0#8) : Bool) = true := by decide
          exact hAll ⟨g.lastIdx, hLast32⟩ hLast0
        simp only [hLastNe, ↓reduceIte]
        exact X86.Entails.trans (by sep_perm) (hB52 hSc48 (Or.inr hLast0))
  -- Step B0 -> B1 -> B2 -> B4
  wp_erased_steps
  wp_erased_term
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, BitVec.and_self, hPNe0Bool, Bool.false_eq_true, ↓reduceIte]
  wp_erased_steps
  wp_erased_term
  wp_erased_steps
  wp_erased_term
  -- B4: load `ibByte` (`ptr - 3`), `totalOff` (`ptr - 2`), `0#8` (`ptr - 4`) -> B9
  wp_erased_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (ptr + 0xfffffffffffffffd#64) .full [ibByte] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := ptr + 0xfffffffffffffffd#64) (dq := .full) (bs := [ibByte])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (ptr + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := ptr + 0xfffffffffffffffe#64) (dq := .full) (bs := AsmCore.leBytes16 (BitVec.ofNat 16 totalOff))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (ptr + 0xfffffffffffffffc#64) .full [0#8] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := ptr + 0xfffffffffffffffc#64) (dq := .full) (bs := [0#8])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  wp_erased_steps
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte, hIbIdx32, hIdxZext64]
  -- B9: recover `g.groupAddr`, load `g.metaAddr` from `g.groupAddr`, load `g.groupAddr` from `g.metaAddr + 16`, check equal -> B11
  wp_erased_enter
  repeat wp_erased_pure
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, W.bits]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.groupAddr) (dq := .full) (bs := AsmCore.leBytes64 g.metaAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, 
        hBaseRecover0]) (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 g.groupAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  simp only [
    
    hBaseRecover]
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- B11: load `u8 (g.metaAddr + 32)` (`flags.truncate 8`), check `idx ≤ lastIdx` -> B13
  wp_erased_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗ _)) ?_
  refine realloc_load_u64_lo8 (base := g.metaAddr + 32#64) (dq := .full)
    (v := flags) (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  wp_erased_steps
  wp_erased_term
  have hLastSle : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 idx))
      (BitVec.zeroExtend 32 (BitVec.truncate 8 flags) &&& 0x1f#32) = true := by
    have hL8 : (BitVec.truncate 8 flags &&& 0x1f#8) = BitVec.ofNat 8 g.lastIdx := packMetaFlags_lastIdx hLast32
    have hL32 : (BitVec.zeroExtend 32 (BitVec.truncate 8 flags) &&& 0x1f#32) = BitVec.ofNat 32 g.lastIdx := by
      have hLast32' : g.lastIdx < 32 := hLast32
      apply BitVec.eq_of_toNat_eq
      have h1 := congrArg BitVec.toNat hL8
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_and, BitVec.toNat_setWidth,
        show (0x1f#8).toNat = 31 from rfl, show (0x1f#32).toNat = 31 from rfl,
        BitVec.toNat_ofNat] at h1 ⊢
      have hMod8 : flags.toNat % 2 ^ 8 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      rw [Nat.mod_eq_of_lt hMod8, Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 32)]
      rw [Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 8)] at h1
      exact h1
    rw [hL32]
    have hAll : ∀ (i l : Fin 32), i.1 ≤ l.1 →
        BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 i.1)) (BitVec.ofNat 32 l.1) = true := by decide
    exact hAll ⟨idx, hIdx32⟩ ⟨g.lastIdx, hLast32⟩ hIdxLe
  simp only [hLastSle, ↓reduceIte]
  -- B13: load `u32 (g.metaAddr + 24)` (`availMask`), check bit `idx` is 0 -> B15
  wp_erased_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := g.metaAddr + 24#64) (dq := .full) (bs := AsmCore.leBytes32 g.availMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  wp_erased_steps
  wp_erased_term
  have hAv0 : (g.availMask >>> ((BitVec.truncate 32 (BitVec.ofNat 64 idx)).toNat % 32) &&& 1#32) = 0#32 := by
    have hT : BitVec.truncate 32 (BitVec.ofNat 64 idx) = BitVec.ofNat 32 idx := by bv_omega
    rw [hT]; exact bt_w32_false' hIdx32 uf.havail_false
  simp only [hAv0, beq_self_eq_true, ↓reduceIte]
  -- B15: load `u32 (g.metaAddr + 28)` (`freedMask`), check bit `idx` is 0 -> B17
  wp_erased_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := g.metaAddr + 28#64) (dq := .full) (bs := AsmCore.leBytes32 g.freedMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  wp_erased_steps
  wp_erased_term
  have hFr0 : (g.freedMask >>> ((BitVec.truncate 32 (BitVec.ofNat 64 idx)).toNat % 32) &&& 1#32) = 0#32 := by
    have hT : BitVec.truncate 32 (BitVec.ofNat 64 idx) = BitVec.ofNat 32 idx := by bv_omega
    rw [hT]; exact bt_w32_false' hIdx32 uf.hfreed_false
  simp only [hFr0, beq_self_eq_true, ↓reduceIte]
  -- B17: load `ctx.secret` (`sym 1`) and `ma.base` (`g.metaAddr &&& ~0xfff`), check equal -> B19
  wp_erased_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st.secret) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pl.atomAddr malloc_contextAtomId) (dq := .full) (bs := AsmCore.leBytes64 st.secret)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, x86V4Arch, x86V4ArchWith, hSym1]) (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo ma.base .full (AsmCore.leBytes64 st.secret) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := ma.base) (dq := .full) (bs := AsmCore.leBytes64 st.secret)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, show g.metaAddr &&& 0xfffffffffffff000#64 = ma.base from uf.hmeta_mask]) (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  wp_erased_steps
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- B19: load `u16 (g.metaAddr + 32)`, extract `sc`, branch `sc > 0x2f` -> B25 | B20 -> B22 -> B27
  wp_erased_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗ _)) ?_
  refine realloc_load_u64_lo16 (base := g.metaAddr + 32#64) (dq := .full)
    (v := flags) (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  wp_erased_steps
  wp_erased_term
  have hSc64 : g.sc < 64 := by
    have hsc : g.sc < 48 ∨ g.sc = Pure.MMAP_SC := uf.hsc_cases
    rcases hsc with h | h
    · omega
    · unfold Pure.MMAP_SC at h; omega
  have hScIns32 :
      BitVec.truncate 32 (bvInsertBits 0 16 (BitVec.zeroExtend 64 (BitVec.truncate 16 flags))
        (BitVec.zeroExtend 64 (BitVec.truncate 16 flags >>> 6))) &&& 63#32 =
      BitVec.ofNat 32 g.sc := by
    have h1 := packMetaFlags_sc_insert16 (lastIdx := g.lastIdx) (freeable := g.freeable)
      (sc := g.sc) (mapPages := g.mapPages) hLast32 hSc64
    simp only [W.bits] at h1
    exact h1
  rw [hScIns32]
  rcases uf.hsc_cases with hSc48 | hSc63
  · have hGt47 : BitVec.ult 0x2f#8 (BitVec.truncate 8 (BitVec.ofNat 32 g.sc)) = false := by
      have hAll : ∀ s : Fin 48, BitVec.ult 0x2f#8 (BitVec.truncate 8 (BitVec.ofNat 32 s.1)) = false := by decide
      exact hAll ⟨g.sc, hSc48⟩
    simp only [hGt47, Bool.false_eq_true, ↓reduceIte]
    -- B20: load `size_classes[g.sc]`, check `totalOff ≥ idx * size_classes[g.sc]` -> B22
    wp_erased_enter
    repeat wp_erased_pure
    have hScAddr : envCtx.symAddr 2 +
        ((BitVec.setWidth 64 (BitVec.ofNat 32 g.sc) &&& 63#64) <<< 1) =
        pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc) := by
      have hAll : ∀ s : Fin 48,
          (BitVec.setWidth 64 (BitVec.ofNat 32 s.1) &&& 63#64) <<< 1 =
          BitVec.ofNat 64 (2 * s.1) := by decide
      rw [hSym2, hAll ⟨g.sc, hSc48⟩]
    have hDupSc : RODataAtomLoaded malloc_size_classesAtom pl ⊢
        X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) .discarded
          (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc))) ∗
        RODataAtomLoaded malloc_size_classesAtom pl :=
      X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _))
        (X86.sepConj_mono_left _ (rodata_size_classes_u16 pl hSc48))
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hDupSc) ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc))) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
      (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) (dq := .discarded)
      (bs := AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)))
      (by simp [envGet, List.getD, Option.getD_some,
          Val.as64, x86V4Arch, x86V4ArchWith, W.bits, BitVec.zeroExtend, BitVec.truncate,
          L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, ↓reduceDIte, hScAddr])
      (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
    wp_erased_steps
    wp_erased_term
    have hScUnitsLt : Pure.sizeClassUnits g.sc ≤ 8192 := by
      have hAll : ∀ s : Fin 48, Pure.sizeClassUnits s.1 ≤ 8192 := by decide
      exact hAll ⟨g.sc, hSc48⟩
    have hIdxLe' : idx ≤ g.lastIdx := hIdxLe
    have hLast32' : g.lastIdx < 32 := hLast32
    have hTotLt16 : totalOff < 2 ^ 16 := Nat.lt_of_le_of_lt hTotLe (by decide)
    have hOffBnds : idx * Pure.sizeClassUnits g.sc ≤ totalOff ∧ totalOff < (idx + 1) * Pure.sizeClassUnits g.sc := by
      have hoff : offUnits < Pure.sizeClassUnits g.sc := uf.hoff_slotted hSc48
      by_cases hidx0 : idx = 0
      · subst hidx0; simp [totalOff]; omega
      · have hne0 : g.lastIdx ≠ 0 := by omega
        have hstr : g.stride = Pure.sizeClassStride g.sc :=
          Pure.groupStride_multi_slot hSc48 (Or.inl hne0)
        have hdiv : g.stride / 16 = Pure.sizeClassUnits g.sc := by
          rw [hstr]; unfold Pure.sizeClassStride Pure.UNIT; omega
        dsimp only [totalOff]; rw [hdiv, Nat.add_mul, Nat.one_mul]; omega
    have hSge : BitVec.sle
        (BitVec.truncate 32 (BitVec.ofNat 64 idx) * BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)))
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff))) = true := by
      have h1 : BitVec.truncate 32 (BitVec.ofNat 64 idx) *
          BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)) =
          BitVec.ofNat 32 (idx * Pure.sizeClassUnits g.sc) := by
        have hIdxLt : idx < 32 := hIdx32
        have hU : Pure.sizeClassUnits g.sc < 2 ^ 16 := by omega
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
            Nat.mod_eq_of_lt hU, Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits g.sc < 2 ^ 32)]
      have h2 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff)) = BitVec.ofNat 32 totalOff := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hTotLt16, Nat.mod_eq_of_lt (by omega : totalOff < 2 ^ 64)]
      rw [h1, h2]
      have hB1 : idx * Pure.sizeClassUnits g.sc ≤ totalOff := hOffBnds.1
      have hB2 : totalOff < 2 ^ 31 := by omega
      have hSleNat : ∀ (a b : Nat), a ≤ b → b < 2 ^ 31 → BitVec.sle (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = true := by
        intro a b hab hb
        simp only [BitVec.sle, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
          show 2 * a < 2 ^ 32 by omega, show 2 * b < 2 ^ 32 by omega, ↓reduceIte]
        rw [decide_eq_true_eq]; exact Int.ofNat_le.mpr hab
      exact hSleNat _ _ hB1 hB2
    simp only [hSge, ↓reduceIte]
    -- B22: check `totalOff < (idx + 1) * size_classes[g.sc]` -> B27
    wp_erased_steps
    wp_erased_term
    have hSlt : BitVec.slt
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff)))
        (BitVec.truncate 32 (BitVec.ofNat 64 idx + 1#64) *
         BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)))) = true := by
      have h1 : BitVec.truncate 32 (BitVec.ofNat 64 idx + 1#64) *
          BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc))) =
          BitVec.ofNat 32 ((idx + 1) * Pure.sizeClassUnits g.sc) := by
        have hIdxLt : idx < 32 := hIdx32
        have hU : Pure.sizeClassUnits g.sc < 2 ^ 16 := by omega
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 32),
            Nat.mod_eq_of_lt hU, Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits g.sc < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits g.sc < 2 ^ 32)]
      have h2 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff)) = BitVec.ofNat 32 totalOff := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hTotLt16, Nat.mod_eq_of_lt (by omega : totalOff < 2 ^ 64)]
      rw [h1, h2]
      have hB1 : totalOff < (idx + 1) * Pure.sizeClassUnits g.sc := hOffBnds.2
      have hB2 : (idx + 1) * Pure.sizeClassUnits g.sc < 2 ^ 31 := by
        have hIdxLt : idx < 32 := hIdx32
        have hLe : (idx + 1) * Pure.sizeClassUnits g.sc ≤ 32 * 8192 :=
          Nat.mul_le_mul (by omega) hScUnitsLt
        omega
      have hSltNat : ∀ (a b : Nat), a < b → b < 2 ^ 31 → BitVec.slt (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = true := by
        intro a b hab hb
        simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
          show 2 * a < 2 ^ 32 by omega, show 2 * b < 2 ^ 32 by omega, ↓reduceIte]
        rw [decide_eq_true_eq]; exact Int.ofNat_lt.mpr hab
      exact hSltNat _ _ hB1 hB2
    simp only [hSlt, ↓reduceIte]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((RODataAtomLoaded malloc_size_classesAtom pl ∗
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
            Frest) ∗
           X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc))))) ?_
    exact X86.Entails.trans (X86.sepConj_elim_left _ _) hB27
  · have hGt47 : BitVec.ult 0x2f#8 (BitVec.truncate 8 (BitVec.ofNat 32 g.sc)) = true := by
      rw [hSc63]; decide
    simp only [hGt47, ↓reduceIte]
    -- B25: `(flags16 &&& 0x0fc0#16) == 0x0fc0#16` -> B27
    wp_erased_steps
    wp_erased_term
    have hMmapMask : (BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.truncate 16 flags)) &&& 0x0fc0#16) = 0x0fc0#16 := by
      have hT : BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.truncate 16 flags)) = BitVec.truncate 16 flags := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hT]; dsimp only [flags]
      have hScEq : g.sc = 63 := hSc63
      rw [hScEq]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      unfold Pure.packMetaFlags
      simp only [BitVec.truncate, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
      by_cases hIn : 6 ≤ i ∧ i < 12
      · have h1 : (0x0fc0 : Nat).testBit i = true := by
          have hAll : ∀ j : Fin 6, (0x0fc0 : Nat).testBit (6 + j.1) = true := by decide
          simpa [show 6 + (i - 6) = i by omega] using hAll ⟨i - 6, by omega⟩
        have h2 : (63 : Nat).testBit (i - 6) = true :=
          (by decide : ∀ j : Fin 6, (63 : Nat).testBit j.1 = true) ⟨i - 6, by omega⟩
        simp [hi, show i < 64 by omega, show 6 ≤ i by omega, show i - 6 < 64 by omega, h1, h2]
      · have h1 : (0x0fc0 : Nat).testBit i = false := by
          have hAll : ∀ j : Fin 16, ¬(6 ≤ j.1 ∧ j.1 < 12) → (0x0fc0 : Nat).testBit j.1 = false := by decide
          exact hAll ⟨i, hi⟩ hIn
        simp [hi, h1]
    have hMmapMask' : (BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.setWidth 16 flags)) &&& 0x0fc0#16) = 0x0fc0#16 := by
      simpa only [BitVec.truncate] using hMmapMask
    have hMmapMask16 : (BitVec.setWidth 16 flags &&& 0x0fc0#16) = 0x0fc0#16 := by
      have hT : BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.setWidth 16 flags)) = BitVec.setWidth 16 flags := by
        apply BitVec.eq_of_toNat_eq; simp
      rwa [hT] at hMmapMask'
    simp only [W.bits, BitVec.zeroExtend, BitVec.truncate, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
      List.length_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, hMmapMask', beq_self_eq_true, ↓reduceIte]
    exact X86.Entails.trans (by sep_perm) hB27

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

set_option maxRecDepth 3000 in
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
                      X86.anonRange g.groupAddr (g.mapPages * 4096) ∗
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
                  X86.anonRange g.groupAddr (g.mapPages * 4096) ∗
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

set_option maxRecDepth 3000 in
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

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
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

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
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
