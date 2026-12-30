/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringCtor
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.StringAssignExtDecomp
import VerifiedLibraries.Libcxx.Proofs.V4.StringAssignExtWp

set_option autoImplicit false

/-!
# LLVM `libc++` `std::__1::basic_string<char>::__assign_external(const char*, size_t)` Proof

ProofLib V5 Tier 0 (`MidProg`, 0 TCB) machine-code `AbiCallOk` proofs for
`string_std_1_basic_string_assign_externalAtom`
(`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm`,
73 insns):
- Fast path (`newBs.length ≤ oldCap` in SSO or Long): copies `newBs` in place via `memmove`,
  updates length and NUL terminator, returns `this` with zero heap allocation.
- Slow growth path (`oldCap < newBs.length`): allocates `newCap = alignAllocSize (max newLen (2 * oldCap))`
  via `_Znwm`, copies `newBs` via `memcpy`, writes NUL terminator, frees any previous Long buffer
  via `_ZdlPvm`, installs the new Long header, and returns `this`.
-/

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Mallocng VerifiedLibraries.CxxAbi VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.StringAssignExtDecomp

private theorem assignExt_cc0 :
    stringAssignExt_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem assignExt_cc1 :
    stringAssignExt_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide
private theorem assignExt_cc2 :
    stringAssignExt_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem assignExt_cc3 :
    stringAssignExt_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem assignExt_live_relocs :
    ∀ r ∈ string_std_1_basic_string_assign_externalAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset stringAssignExt_hints r.offset →
      r.offset = 0x94 ∨ r.offset = 0xa8 ∨ r.offset = 0xbc ∨ r.offset = 0xe4 := by
  unfold isLiveAtomOffset
  decide

public section

/-! ## 1. Public Budget Guard -/

/-- Allocation budget guard for `basic_string<char>::__assign_external(const char*, size_t)`:
    whenever `newLen > 22` (the only case that can take the heap-growth path), every candidate
    allocation capacity `c ≤ Pure.alignAllocSize (2 * newLen)` fits within `MAX_MALLOC_REQ`
    and the available physical-memory and slot budgets. -/
@[expose] def libcxxStringAssignExtGuard (newLen physAvail slotsAvail : Nat) : Prop :=
  22 < newLen →
    ∀ c : Nat, c ≤ Pure.alignAllocSize (2 * newLen) →
      c ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail

/-- Any SSO-length string (`newLen ≤ 22`) satisfies `libcxxStringAssignExtGuard` vacuously
    because both SSO (`cap = 22`) and Long (`cap - 1 ≥ 23`) take the zero-allocation fast path. -/
theorem libcxxStringAssignExtGuard_of_sso {newLen physAvail slotsAvail : Nat}
    (hle : newLen ≤ 22) :
    libcxxStringAssignExtGuard newLen physAvail slotsAvail := by
  intro hgt; omega

/-! ## 2. Public `AbiCallOk` Theorems (ProofLib V5) -/

/-- Full fast + growth `AbiCallOk` proof for `string_std_1_basic_string_assign_externalAtom`
    (`basic_string<char>::__assign_external(const char*, size_t)`, 73 insns),
    composing directly with `CxxAbi` `_Znwm` / `_ZdlPvm` and `MuslRust` `memcpy` / `memmove`. -/
theorem libcxx_string_assign_external_ptr_len_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (oldBs newBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hguard : libcxxStringAssignExtGuard newBs.length physAvail slotsAvail)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl)
    (hven_new : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0x94 = none)
    (hven_memcpy : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xa8 = none)
    (hven_del : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xbc = none)
    (hven_memmove : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xe4 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq newBs))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq newBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_assign_externalAtom.id) ctx
      (libcxxStringAssignExternalPtrLenSpec
        (heap physAvail slotsAvail)
        (∃ₛ phys' slots', heap phys' slots')
        block dq oldBs newBs
        (80 + Nat.max newStack deleteStack)) := by
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr "_Znwm"
    else if s == 1 then pl.symAddr "memcpy"
    else if s == 2 then pl.symAddr "_ZdlPvm"
    else if s == 3 then pl.symAddr "memmove"
    else pl.atomAddr string_std_1_basic_string_assign_externalAtom.id
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then newStack
    else if s == 1 then 0
    else if s == 2 then deleteStack
    else if s == 3 then 0
    else 80 + Nat.max newStack deleteStack
  let ext : Arm64EnvCtx :=
    { symAddr := symAddr
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ spec = cxxNewV4Spec heap block physAvail slotsAvail) ∨
        (sym = 1 ∧ cc = 2 ∧ spec = memcpyV4Spec dq newBs) ∨
        (sym = 2 ∧ cc = 3 ∧ ∃ ptr cap physAfter slotsAfter,
          spec = freeBlockV4Spec heap block ptr cap physAfter slotsAfter) ∨
        (sym = 3 ∧ cc = 2 ∧ spec = memcpyV4Spec dq newBs)
      callsInd := fun _ _ _ => False
      callConvs := stringAssignExt_ccTable }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId c sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, ptr, cap, physAfter, slotsAfter, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hcc := Option.some.inj (hLk.symm.trans assignExt_cc1); subst hcc
      have h1 : callConvToCallSig? (aapcs64CallConv 1 1 0 0 false) (stackOf 0) .sysv =
          some (CallSig.c 1 1 newStack .sysv) := by simp [stackOf, callConvToCallSig?_aapcs64C]
      have hSigEq := Option.some.inj (hSig.symm.trans h1); subst hSigEq
      exact fnSpecAt_cxxNewV4 heap block physAvail slotsAvail newStack hnew
    · have hcc := Option.some.inj (hLk.symm.trans assignExt_cc2); subst hcc
      have h1 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) (stackOf 1) .sysv =
          some (CallSig.c 3 1 0 .sysv) := by simp [stackOf, callConvToCallSig?_aapcs64C]
      have hSigEq := Option.some.inj (hSig.symm.trans h1); subst hSigEq
      exact fnSpecAt_memcpyV4 dq newBs hmemcpy
    · have hcc := Option.some.inj (hLk.symm.trans assignExt_cc3); subst hcc
      have h1 : callConvToCallSig? (aapcs64CallConv 2 0 0 0 false) (stackOf 2) .sysv =
          some (CallSig.c 2 0 deleteStack .sysv) := by simp [stackOf, callConvToCallSig?_aapcs64C]
      have hSigEq := Option.some.inj (hSig.symm.trans h1); subst hSigEq
      exact fnSpecAt_freeBlockV4 heap block ptr cap physAfter slotsAfter deleteStack
        (hdel ptr cap physAfter slotsAfter)
    · have hcc := Option.some.inj (hLk.symm.trans assignExt_cc2); subst hcc
      have h1 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) (stackOf 3) .sysv =
          some (CallSig.c 3 1 0 .sysv) := by simp [stackOf, callConvToCallSig?_aapcs64C]
      have hSigEq := Option.some.inj (hSig.symm.trans h1); subst hSigEq
      exact fnSpecAt_memcpyV4 dq newBs hmemmove
  have hVenLive : ctx ⊢ AtomLiveVeneersLoaded string_std_1_basic_string_assign_externalAtom
      stringAssignExt_hints pl := by
    refine Entails.trans (affine_elim ctx)
      (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_)
    rcases assignExt_live_relocs r hr hkind hlive with h | h | h | h <;> rw [h]
    · exact hven_new
    · exact hven_memcpy
    · exact hven_del
    · exact hven_memmove
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 4) ctx envCtx
        (aapcs64CallConv 3 1 0 0 false) (stackOf 4) .sysv stringAssignExt_l2 := by
    intro envCtx _ _ _ hEnvCalls
    have hStackLe : ∀ d ∈ stringAssignExt_hints.callees,
        stackOf d.sym ≤ Nat.max newStack deleteStack := by
      intro d hd
      simp only [stringAssignExt_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact Nat.le_max_left _ _
      · exact Nat.zero_le _
      · exact Nat.le_max_right _ _
      · exact Nat.zero_le _
    have hLo := stringAssignExt_lowerSoundWith_liveVeneers onExit pl ctx envCtx
      (Nat.max newStack deleteStack) (fun d => stackOf d.sym) hcode hVenLive hStackLe
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [stringAssignExt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩
          simpa [ext, symAddr, LinkPlacement.resolveTarget] using
            hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩
          simpa [ext, symAddr, LinkPlacement.resolveTarget] using
            hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩
          simpa [ext, symAddr, LinkPlacement.resolveTarget] using
            hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩
          simpa [ext, symAddr, LinkPlacement.resolveTarget] using
            hEnvCalls 3 2 calleeCc sig spec hLk hSig hCall)
    have hEntryEq : pl.atomAddr string_std_1_basic_string_assign_externalAtom.id = ext.symAddr 4 := rfl
    have hCcEq : stringAssignExt_cc = aapcs64CallConv 3 1 0 0 false := by decide
    have hSnEq : stringAssignExt_hints.frameSize + Nat.max newStack deleteStack = stackOf 4 := by
      simp [stringAssignExt_hints, stackOf]
    simpa [hEntryEq, hCcEq, hSnEq] using hLo.forget
  let v4MatSpec : V4CallSpec SepProp :=
    mkV4GprSpec 0 3 1
      (fun
        | [strPtr, srcPtr, len] =>
            ⌜len = BitVec.ofNat 64 newBs.length⌝ ∗
            LibcxxStringMatAt block strPtr oldBs ∗ ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail
        | _ => ⌜False⌝)
      (fun args rets =>
        match args with
        | [strPtr, srcPtr, _] =>
            match rets with
            | [rv] =>
                ⌜rv = strPtr⌝ ∗ LibcxxStringAt block strPtr newBs ∗ ptsTo srcPtr dq newBs ∗
                (∃ₛ phys' slots', heap phys' slots')
            | _ => ⌜False⌝
        | _ => ⌜False⌝)
  have hMatOk : AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_assign_externalAtom.id) ctx
      (V4CallSpec.toAbiSpec (aapcs64CallConv 3 1 0 0 false) (stackOf 4) v4MatSpec) := by
    refine abiCallOk_of_singleMidFn_noTpidr
      (ext := ext) (stackOf := stackOf) (sym := 4) (ccId := 0)
      (cc := aapcs64CallConv 3 1 0 0 false) (sig := CallSig.c 3 1 (stackOf 4) .sysv)
      (fn := stringAssignExt_l2) (spec := v4MatSpec)
      hExt assignExt_cc0 (by simp [callConvToCallSig?_aapcs64C]) hLower ?_
    intro args
    dsimp only [v4MatSpec, mkV4GprSpec]
    refine matchGprList_elim 3 args _
      (fun a => wpProgCall arm64V4Arch .erased assignExtProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 4 0 a (fun rets => matchGprList 3 a fun xs => matchGprList 1 rets fun rs =>
          match xs with
          | [strPtr, srcPtr, _] =>
              match rs with
              | [rv] =>
                  ⌜rv = strPtr⌝ ∗ LibcxxStringAt block strPtr newBs ∗ ptsTo srcPtr dq newBs ∗
                  (∃ₛ phys' slots', heap phys' slots')
              | _ => ⌜False⌝
          | _ => ⌜False⌝))
      fun xs hxs => ?_
    rcases xs with _ | ⟨strPtr, _ | ⟨srcPtr, _ | ⟨len, _ | _⟩⟩⟩ <;> try simp at hxs
    dsimp only [List.map, matchGprList]
    refine pure_sepConj_elim_left fun hlen => ?_
    subst hlen
    exact stringAssignExt_wpProgCall (onExit := fun o _ => onExit o)
      (ext := ext) (cfg := { tlsBase := 0#64 })
      heap block dq oldBs newBs physAvail slotsAvail strPtr srcPtr hguard
      (Or.inl ⟨rfl, rfl, rfl⟩)
      (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      (fun ptr cap physAfter slotsAfter =>
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ptr, cap, physAfter, slotsAfter, rfl⟩)))
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
  -- Materialize SSO slack bytes once at the `Reaches` boundary via `Reaches.materialize_uninit`
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [libcxxStringAssignExternalPtrLenSpec]
  have hAtEq : LibcxxStringAt block rb0.x0 oldBs =
      (LibcxxStringSsoAt rb0.x0 oldBs ∨ₛ
       (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64, LibcxxStringLongAt block rb0.x0 oldBs cap dataPtr)) := rfl
  refine Reaches.mono_pre (P' := (LibcxxStringSsoAt rb0.x0 oldBs ∨ₛ
      (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64, LibcxxStringLongAt block rb0.x0 oldBs cap dataPtr)) ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
       ⌜rb0.x2 = BitVec.ofNat 64 newBs.length⌝ ∗ ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail))
    (by rw [← hAtEq]; sep_perm) ?_
  rw [sepOr_sepConj_left]
  refine Reaches.or_left ?_ ?_
  · unfold LibcxxStringSsoAt
    refine Reaches.mono_pre (P' := ⌜oldBs.length ≤ 22⌝ ∗
        (ptsToUninit (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 2)) (22 - oldBs.length) ∗
         (ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
          ptsTo (rb0.x0 + 1#64) .full oldBs ∗
          ptsToU8 (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 1)) .full 0#8 ∗
          ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
          ⌜rb0.x2 = BitVec.ofNat 64 newBs.length⌝ ∗ ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail)))
      (by sep_perm) ?_
    refine Reaches.pure_left fun hle => ?_
    refine Reaches.materialize_uninit (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 2)) (22 - oldBs.length)
      fun slack hslack => ?_
    have hRun := hMatOk rb0 (80 + Nat.max newStack deleteStack) hsp0 (by simp [V4CallSpec.toAbiSpec, stackOf])
    refine Reaches.mono_pre ?_ hRun
    have hPackMat : (ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
        ptsTo (rb0.x0 + 1#64) .full oldBs ∗
        ptsToU8 (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 1)) .full 0#8 ∗
        ptsTo (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 2)) .full slack) ⊢
        LibcxxStringMatAt block rb0.x0 oldBs := by
      unfold LibcxxStringMatAt LibcxxStringSsoMatAt
      refine Entails.trans ?_ (sepOr_intro_left _ _)
      refine Entails.trans ?_ (sepExists_intro _ slack)
      exact pure_sepConj_intro_left ⟨hle, hslack⟩ (Entails.refl _)
    change _ ⊢ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
      (⌜rb0.x2 = BitVec.ofNat 64 newBs.length⌝ ∗
       LibcxxStringMatAt block rb0.x0 oldBs ∗ ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail)
    refine Entails.trans (Q := (ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
        ptsTo (rb0.x0 + 1#64) .full oldBs ∗
        ptsToU8 (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 1)) .full 0#8 ∗
        ptsTo (rb0.x0 + BitVec.ofNat 64 (oldBs.length + 2)) .full slack) ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
         ⌜rb0.x2 = BitVec.ofNat 64 newBs.length⌝ ∗ ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail))
      (by sep_perm) ?_
    exact Entails.trans (sepConj_mono_left _ hPackMat) (by sep_perm)
  · have hRun := hMatOk rb0 (80 + Nat.max newStack deleteStack) hsp0 (by simp [V4CallSpec.toAbiSpec, stackOf])
    refine Reaches.mono_pre ?_ hRun
    have hPackLong : (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
        LibcxxStringLongAt block rb0.x0 oldBs cap dataPtr) ⊢ LibcxxStringMatAt block rb0.x0 oldBs := by
      unfold LibcxxStringMatAt
      exact sepOr_intro_right _ _
    change _ ⊢ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + Nat.max newStack deleteStack) ∗
      (⌜rb0.x2 = BitVec.ofNat 64 newBs.length⌝ ∗
       LibcxxStringMatAt block rb0.x0 oldBs ∗ ptsTo rb0.x1 dq newBs ∗ heap physAvail slotsAvail)
    exact Entails.trans (sepConj_mono_left _ hPackLong) (by sep_perm)

/-- Full fast + growth `AbiCallOk` proof for
    `_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm`. -/
@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm"]
theorem libcxx_string_assign_external_ptr_len_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (oldBs newBs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hguard : libcxxStringAssignExtGuard newBs.length physAvail slotsAvail)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" =
      pl.atomAddr string_std_1_basic_string_assign_externalAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl)
    (hven_new : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0x94 = none)
    (hven_memcpy : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xa8 = none)
    (hven_del : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xbc = none)
    (hven_memmove : pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xe4 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq newBs))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq newBs))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx (libcxxStringAssignExternalPtrLenSpec
        (heap physAvail slotsAvail)
        (∃ₛ phys' slots', heap phys' slots')
        block dq oldBs newBs
        (80 + Nat.max newStack deleteStack)) :=
  hsym ▸ libcxx_string_assign_external_ptr_len_atom_ok
    heap block dq oldBs newBs physAvail slotsAvail newStack deleteStack
    hguard hcode hven_new hven_memcpy hven_del hven_memmove hnew hmemcpy hmemmove hdel

end -- public section

end VerifiedLibraries.Libcxx
