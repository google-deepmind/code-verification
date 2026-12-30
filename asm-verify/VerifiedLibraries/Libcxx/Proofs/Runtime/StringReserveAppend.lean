/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringGrow
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.ReserveDecomp
import VerifiedLibraries.Libcxx.Generated.AppendDecomp
import VerifiedLibraries.Libcxx.Proofs.V4.StringReserveAppendWp

/-!
# LLVM `libc++` `basic_string<char>::reserve` & `append(const char*, size_t)` Proofs

Machine-code `AbiCallOk` contracts over abstract `pl : LinkPlacement`, verified via ProofLib V5
Tier 0 (`MidProg`, generated `ReserveDecomp` / `AppendDecomp` + `reserve_wpProgCall` /
`append_wpProgCall` + `abiCallOk_of_singleMidFn_noTpidr`):
1. `std::__1::basic_string<char>::reserve(size_t)` (`std_1_basic_string_reserveAtom`, 47 insns):
   proves both the zero-allocation no-op path (`requestedCap ≤ currentCap`) and the heap-growth
   path (`_Znwm` → `memmove` → conditional `_ZdlPvm` → Long header update with
   `cap ≥ requestedCap + 1`).
2. `std::__1::basic_string<char>::append(const char*, size_t)`
   (`string_std_1_basic_string_append_s15Atom`, 51 insns):
   proves both the zero-allocation fast in-place path (`bs.length + n ≤ currentUsableCap`,
   covering `n = 0`, SSO, and Long) and the slow growth path delegating to
   `__grow_by_and_replace` (parametric over `libcxxStringGrowByAndReplaceCappedSpec`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.ReserveDecomp
open VerifiedLibraries.Libcxx.Generated.AppendDecomp

private theorem reserveAtom_live_relocs :
    ∀ r ∈ std_1_basic_string_reserveAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset reserve_hints r.offset →
      r.offset = 0x60 ∨ r.offset = 0x84 ∨ r.offset = 0x94 := by
  unfold isLiveAtomOffset
  decide

private theorem appendAtom_relocs_offs :
    ∀ r ∈ string_std_1_basic_string_append_s15Atom.relocs,
      r.offset = 0x70 ∨ r.offset = 0x94 := by
  decide

private theorem reserve_cc0 :
    reserve_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by decide
private theorem reserve_cc1 :
    reserve_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide
private theorem reserve_cc2 :
    reserve_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem reserve_cc3 :
    reserve_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem append_cc0 :
    append_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem append_cc1 :
    append_ccTable.lookup 1 = some (aapcs64CallConv 8 0 0 0 false) := by decide
private theorem append_cc2 :
    append_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide

public section

/-! ## 1. `basic_string<char>::reserve(size_t)` -/

/-- Unified AAPCS64 contract for `std::__1::basic_string<char>::reserve(size_t)`
    (`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE7reserveEm`, 47 insns):
    - If `requestedCap` fits within the current usable capacity (`22` in SSO, `cap - 1` in Long),
      returns without allocation or mutation, preserving the string and heap budget.
    - Otherwise allocates `newCap = Pure.alignAllocSize requestedCap` via `_Znwm`, copies
      `bs ++ [0#8]` via `memmove`, frees any old Long buffer via `_ZdlPvm`, and updates the
      string to `LibcxxStringLongAt` with `cap ≥ requestedCap + 1`. -/
@[expose] def libcxxStringReserveSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 80 + max newStack deleteStack
  pre := fun rb =>
    let newCap := Pure.alignAllocSize rb.x1.toNat
    ⌜newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    LibcxxStringAt block rb.x0 bs ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := Pure.alignAllocSize rb.x1.toNat
    ((⌜rb.x1.toNat ≤ 22⌝ ∗ LibcxxStringSsoAt rb.x0 bs) ∨ₛ
     (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
       ⌜rb.x1.toNat + 1 ≤ cap⌝ ∗ LibcxxStringLongAt block rb.x0 bs cap dataPtr)) ∗
    (∃ₛ phys' slots' : Nat,
      ⌜physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ phys' ∧
        slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ slots'⌝ ∗
      heap phys' slots')

#derive_abi_frames libcxxStringReserveSpec

/-- Forget the post-`reserve` capacity guarantee to obtain a plain `LibcxxStringAt`. -/
theorem libcxxStringReservePost_to_stringAt {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} {reqCap : Nat} :
    ((⌜reqCap ≤ 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
     (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
       ⌜reqCap + 1 ≤ cap⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)) ⊢
      LibcxxStringAt block strPtr bs := by
  apply sepOr_elim
  · refine Entails.trans ?_ (libcxxStringAt_of_sso block strPtr bs); sep_frame
  · apply sepExists_elim; intro cap
    apply sepExists_elim; intro dataPtr
    refine Entails.trans ?_ (libcxxStringAt_of_long block strPtr bs cap dataPtr); sep_frame

/-- `std_1_basic_string_reserveAtom` (`basic_string<char>::reserve(size_t)`, 47 insns). -/
theorem libcxx_string_reserve_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_reserveAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_reserveAtom.id 0x60 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_reserveAtom.id 0x84 = none)
    (hven_del : pl.veneerAt std_1_basic_string_reserveAtom.id 0x94 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec .full (bs ++ [0#8])))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_reserveAtom.id) ctx
      (libcxxStringReserveSpec heap block bs physAvail slotsAvail newStack deleteStack) := by
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr "_Znwm"
    else if s == 1 then pl.symAddr "memmove"
    else if s == 2 then pl.symAddr "_ZdlPvm"
    else pl.atomAddr std_1_basic_string_reserveAtom.id
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then newStack
    else if s == 1 then 0
    else if s == 2 then deleteStack
    else 80 + max newStack deleteStack
  let ext : Arm64EnvCtx :=
    { symAddr := symAddr
      calls := fun sym ccId spec =>
        (sym = 0 ∧ ccId = 1 ∧ spec = reserveNewV4Spec heap block physAvail slotsAvail) ∨
        (sym = 1 ∧ ccId = 2 ∧ spec = reserveMemmoveV4Spec .full (bs ++ [0#8])) ∨
        (sym = 2 ∧ ccId = 3 ∧ ∃ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
          spec = reserveDelV4Spec heap block ptr cap physAfter slotsAfter)
      callsInd := fun _ _ _ => False
      callConvs := reserve_ccTable }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId c sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, ptr, cap, physAfter, slotsAfter, rfl⟩
    · have hcc := Option.some.inj (hLk.symm.trans reserve_cc1); subst hcc
      have h1 : callConvToCallSig? (aapcs64CallConv 1 1 0 0 false) (stackOf 0) .sysv =
          some (CallSig.c 1 1 newStack .sysv) := by simp [stackOf, callConvToCallSig?_aapcs64C]
      have hSigEq := Option.some.inj (hSig.symm.trans h1); subst hSigEq
      exact fnSpecAt_reserveNewV4 hnew
    · have hcc := Option.some.inj (hLk.symm.trans reserve_cc2); subst hcc
      have h1 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) (stackOf 1) .sysv =
          some (CallSig.c 3 1 0 .sysv) := by simp [stackOf, callConvToCallSig?_aapcs64C]
      have hSigEq := Option.some.inj (hSig.symm.trans h1); subst hSigEq
      exact fnSpecAt_reserveMemmoveV4 hmemmove
    · have hcc := Option.some.inj (hLk.symm.trans reserve_cc3); subst hcc
      have h1 : callConvToCallSig? (aapcs64CallConv 2 0 0 0 false) (stackOf 2) .sysv =
          some (CallSig.c 2 0 deleteStack .sysv) := by simp [stackOf, callConvToCallSig?_aapcs64C]
      have hSigEq := Option.some.inj (hSig.symm.trans h1); subst hSigEq
      exact fnSpecAt_reserveDelV4 (hdel ptr cap physAfter slotsAfter)
  have hVenLive : ctx ⊢ AtomLiveVeneersLoaded std_1_basic_string_reserveAtom reserve_hints pl := by
    refine Entails.trans (affine_elim ctx)
      (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_)
    rcases reserveAtom_live_relocs r hr hkind hlive with h | h | h <;> rw [h]
    · exact hven_new
    · exact hven_memmove
    · exact hven_del
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 3) ctx envCtx
        (aapcs64CallConv 2 0 0 0 false) (stackOf 3) .sysv reserve_l2 := by
    intro envCtx _ _ _ hEnvCalls
    have hStackLe : ∀ d ∈ reserve_hints.callees, stackOf d.sym ≤ max newStack deleteStack := by
      intro d hd
      simp only [reserve_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact Nat.le_max_left _ _
      · exact Nat.zero_le _
      · exact Nat.le_max_right _ _
    have hLo := reserve_lowerSoundWith_liveVeneers onExit pl ctx envCtx
      (max newStack deleteStack) (fun d => stackOf d.sym) hcode hVenLive hStackLe
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [reserve_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩
          simpa [ext, symAddr, LinkPlacement.resolveTarget] using
            hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩
          simpa [ext, symAddr, LinkPlacement.resolveTarget] using
            hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩
          simpa [ext, symAddr, LinkPlacement.resolveTarget] using
            hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall)
    have hEntryEq : pl.atomAddr std_1_basic_string_reserveAtom.id = ext.symAddr 3 := rfl
    have hCcEq : reserve_cc = aapcs64CallConv 2 0 0 0 false := by decide
    have hSnEq : reserve_hints.frameSize + max newStack deleteStack = stackOf 3 := by
      simp [reserve_hints, stackOf]
    simpa [hEntryEq, hCcEq, hSnEq] using hLo.forget
  let v4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 0 2 0
      (fun
        | [strPtr, reqCapBv] =>
            let newCap := Pure.alignAllocSize reqCapBv.toNat
            ⌜newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
              Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
              Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
            ReserveStringMatAt block strPtr bs ∗
            heap physAvail slotsAvail
        | _ => ⌜False⌝)
      (fun args _ =>
        match args with
        | [strPtr, reqCapBv] =>
            let newCap := Pure.alignAllocSize reqCapBv.toNat
            ((⌜reqCapBv.toNat ≤ 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
             (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
               ⌜reqCapBv.toNat + 1 ≤ cap⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)) ∗
            (∃ₛ phys' slots' : Nat,
              ⌜physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ phys' ∧
                slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ slots'⌝ ∗
              heap phys' slots')
        | _ => ⌜False⌝)
  have hMat : AbiCallOk onExit (pl.atomAddr std_1_basic_string_reserveAtom.id) ctx
      (V4CallSpec.toAbiSpec (aapcs64CallConv 2 0 0 0 false) (stackOf 3) v4Spec) := by
    refine abiCallOk_of_singleMidFn_noTpidr
      (ext := ext) (stackOf := stackOf) (sym := 3) (ccId := 0)
      (cc := aapcs64CallConv 2 0 0 0 false) (sig := CallSig.c 2 0 (stackOf 3) .sysv)
      (fn := reserve_l2) (spec := v4Spec)
      hExt reserve_cc0 (by simp [callConvToCallSig?_aapcs64C]) hLower ?_
    intro args
    dsimp only [v4Spec, mkV4GprSpec]
    refine matchGprList_elim 2 args _
      (fun a => wpProgCall arm64V4Arch .erased reserveProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 3 0 a (fun rets => matchGprList 2 a fun xs => matchGprList 0 rets fun _ =>
          match xs with
          | [strPtr, reqCapBv] =>
              let newCap := Pure.alignAllocSize reqCapBv.toNat
              ((⌜reqCapBv.toNat ≤ 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
               (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
                 ⌜reqCapBv.toNat + 1 ≤ cap⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)) ∗
              (∃ₛ phys' slots' : Nat,
                ⌜physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ phys' ∧
                  slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ slots'⌝ ∗
                heap phys' slots')
          | _ => ⌜False⌝))
      fun xs hxs => ?_
    rcases xs with _ | ⟨strPtr, _ | ⟨reqCapBv, _ | _⟩⟩ <;> try simp at hxs
    exact reserve_wpProgCall (ext := ext) (cfg := { tlsBase := 0#64 })
      (onExit := fun o _ => onExit o) (heap := heap) (block := block) (bs := bs)
      (physAvail := physAvail) (slotsAvail := slotsAvail) strPtr reqCapBv
      (Or.inl ⟨rfl, rfl, rfl⟩)
      (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      (fun ptr cap => Or.inr (Or.inr ⟨rfl, rfl, ptr, cap, _, _, rfl⟩))
  exact abiCallOk_materialize_libcxxStringAt (block := block) (bs := bs)
    (s2 := V4CallSpec.toAbiSpec (aapcs64CallConv 2 0 0 0 false) (stackOf 3) v4Spec)
    (frame := fun rb =>
      let newCap := Pure.alignAllocSize rb.x1.toNat
      ⌜newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail)
    (by simp [libcxxStringReserveSpec, V4CallSpec.toAbiSpec, stackOf])
    (fun rb => by dsimp only [libcxxStringReserveSpec]; sep_perm)
    (fun rb => by
      change (ReserveStringMatAt block rb.x0 bs ∗
        (let newCap := Pure.alignAllocSize rb.x1.toNat
         ⌜newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
           Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
           Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
         heap physAvail slotsAvail)) ⊢
        (let newCap := Pure.alignAllocSize rb.x1.toNat
         ⌜newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
           Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
           Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
         ReserveStringMatAt block rb.x0 bs ∗
         heap physAvail slotsAvail)
      dsimp only
      sep_perm)
    (fun rb rb' => Entails.refl _)
    hMat

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE7reserveEm"]
theorem libcxx_string_reserve_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE7reserveEm" =
      pl.atomAddr std_1_basic_string_reserveAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_reserveAtom pl)
    (hven_new : pl.veneerAt std_1_basic_string_reserveAtom.id 0x60 = none)
    (hven_memmove : pl.veneerAt std_1_basic_string_reserveAtom.id 0x84 = none)
    (hven_del : pl.veneerAt std_1_basic_string_reserveAtom.id 0x94 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec .full (bs ++ [0#8])))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE7reserveEm")
      ctx (libcxxStringReserveSpec heap block bs physAvail slotsAvail newStack deleteStack) :=
  hsym ▸ libcxx_string_reserve_atom_ok
    heap block bs physAvail slotsAvail newStack deleteStack
    hcode hven_new hven_memmove hven_del hnew hmemmove hdel

/-! ## 2. `basic_string<char>::append(const char*, size_t)` -/

/-- Unified AAPCS64 contract for
    `std::__1::basic_string<char>::append(const char* s, size_t n)`
    (`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKcm`, 51 insns):
    - When `bs.length + srcBs.length` fits within the current usable capacity (`22` in SSO,
      `cap - 1` in Long), copies `srcBs` in place via `memmove` (skipped when `srcBs = []`),
      writes the trailing NUL, and updates the length with zero heap allocation.
    - Otherwise delegates to `__grow_by_and_replace`.
    Returns `this` (`rb'.x0 = rb.x0`) and preserves `ptsTo rb.x1 dq srcBs`. -/
@[expose] def libcxxStringAppendSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (growStack : Nat := 0) : AbiSpec where
  stackNeed := 48 + growStack
  pre := fun rb =>
    ⌜rb.x2.toNat = srcBs.length ∧
      (22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))⌝ ∗
    LibcxxStringAt block rb.x0 bs ∗
    ptsTo rb.x1 dq srcBs ∗
    heapPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    LibcxxStringAt block rb.x0 (bs ++ srcBs) ∗
    ptsTo rb.x1 dq srcBs ∗
    heapPost

#derive_abi_frames libcxxStringAppendSpec

/-- `string_std_1_basic_string_append_s15Atom`
    (`basic_string<char>::append(const char*, size_t)`, 51 insns). -/
theorem libcxx_string_append_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop) (growStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_append_s15Atom pl)
    (hven_grow : pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x70 = none)
    (hdef_grow : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" =
      false)
    (hven_memmove : pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x94 = none)
    (hgrow : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq srcBs))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_append_s15Atom.id) ctx
      (libcxxStringAppendSpec heapPre heapPost block dq bs srcBs growGuard growStack) := by
  let growSym :=
    "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc"
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr growSym
    else if s == 1 then pl.symAddr "memmove"
    else pl.atomAddr string_std_1_basic_string_append_s15Atom.id
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then growStack
    else if s == 1 then 0
    else 48 + growStack
  let ext : Arm64EnvCtx :=
    { symAddr := symAddr
      calls := fun sym ccId spec =>
        (sym = 0 ∧ ccId = 1 ∧
          spec = appendGrowV4Spec heapPre heapPost block dq bs srcBs growGuard) ∨
        (sym = 1 ∧ ccId = 2 ∧ spec = reserveMemmoveV4Spec dq srcBs)
      callsInd := fun _ _ _ => False
      callConvs := append_ccTable }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId c sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hcc := Option.some.inj (hLk.symm.trans append_cc1); subst hcc
      have h1 : callConvToCallSig? (aapcs64CallConv 8 0 0 0 false) (stackOf 0) .sysv =
          some (CallSig.c 8 0 growStack .sysv) := by simp [stackOf, callConvToCallSig?_aapcs64C]
      have hSigEq := Option.some.inj (hSig.symm.trans h1); subst hSigEq
      exact fnSpecAt_appendGrowV4 hgrow
    · have hcc := Option.some.inj (hLk.symm.trans append_cc2); subst hcc
      have h1 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) (stackOf 1) .sysv =
          some (CallSig.c 3 1 0 .sysv) := by simp [stackOf, callConvToCallSig?_aapcs64C]
      have hSigEq := Option.some.inj (hSig.symm.trans h1); subst hSigEq
      exact fnSpecAt_reserveMemmoveV4 hmemmove
  have hVen : ctx ⊢ AtomVeneersLoaded string_std_1_basic_string_append_s15Atom pl := by
    refine Entails.trans (affine_elim ctx)
      (atomVeneersLoaded_of_relocs fun r hr _ => ?_)
    rcases appendAtom_relocs_offs r hr with h | h <;> rw [h]
    · exact hven_grow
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
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 2) ctx envCtx
        (aapcs64CallConv 3 1 0 0 false) (stackOf 2) .sysv append_l2 := by
    intro envCtx _ _ _ hEnvCalls
    have hStackLe : ∀ d ∈ append_hints.callees, stackOf d.sym ≤ growStack := by
      intro d hd
      simp only [append_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp [stackOf]
    have hLo := append_lowerSoundWith onExit pl ctx envCtx growStack (fun d => stackOf d.sym)
      hcode hVen hStackLe
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [append_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl
        · refine ⟨by simpa [LinkPlacement.isUndefWeakTarget] using hdef_grow, ?_⟩
          simpa [ext, symAddr, growSym, LinkPlacement.resolveTarget] using
            hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩
          simpa [ext, symAddr, LinkPlacement.resolveTarget] using
            hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall)
    have hEntryEq : pl.atomAddr string_std_1_basic_string_append_s15Atom.id = ext.symAddr 2 := rfl
    have hCcEq : append_cc = aapcs64CallConv 3 1 0 0 false := by decide
    have hSnEq : append_hints.frameSize + growStack = stackOf 2 := by
      simp [append_hints, stackOf]
    simpa [hEntryEq, hCcEq, hSnEq] using hLo.forget
  let v4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 0 3 1
      (fun
        | [strPtr, srcPtr, nBv] =>
            ⌜nBv.toNat = srcBs.length ∧
              (22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))⌝ ∗
            ReserveStringMatAt block strPtr bs ∗
            ptsTo srcPtr dq srcBs ∗
            heapPre
        | _ => ⌜False⌝)
      (fun args rets =>
        match args with
        | [strPtr, srcPtr, _] =>
            match rets with
            | [rv] =>
                ⌜rv = strPtr⌝ ∗
                LibcxxStringAt block strPtr (bs ++ srcBs) ∗
                ptsTo srcPtr dq srcBs ∗
                heapPost
            | _ => ⌜False⌝
        | _ => ⌜False⌝)
  have hMat : AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_append_s15Atom.id) ctx
      (V4CallSpec.toAbiSpec (aapcs64CallConv 3 1 0 0 false) (stackOf 2) v4Spec) := by
    refine abiCallOk_of_singleMidFn_noTpidr
      (ext := ext) (stackOf := stackOf) (sym := 2) (ccId := 0)
      (cc := aapcs64CallConv 3 1 0 0 false) (sig := CallSig.c 3 1 (stackOf 2) .sysv)
      (fn := append_l2) (spec := v4Spec)
      hExt append_cc0 (by simp [callConvToCallSig?_aapcs64C]) hLower ?_
    intro args
    dsimp only [v4Spec, mkV4GprSpec]
    refine matchGprList_elim 3 args _
      (fun a => wpProgCall arm64V4Arch .erased appendProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 2 0 a (fun rets => matchGprList 3 a fun xs => matchGprList 1 rets fun rs =>
          match xs with
          | [strPtr, srcPtr, _] =>
              match rs with
              | [rv] =>
                  ⌜rv = strPtr⌝ ∗
                  LibcxxStringAt block strPtr (bs ++ srcBs) ∗
                  ptsTo srcPtr dq srcBs ∗
                  heapPost
              | _ => ⌜False⌝
          | _ => ⌜False⌝))
      fun xs hxs => ?_
    rcases xs with _ | ⟨strPtr, _ | ⟨srcPtr, _ | ⟨nBv, _ | _⟩⟩⟩ <;> try simp at hxs
    dsimp only [List.map, matchGprList]
    exact append_wpProgCall (ext := ext) (cfg := { tlsBase := 0#64 })
      (onExit := fun o _ => onExit o) (heapPre := heapPre) (heapPost := heapPost)
      (block := block) (dq := dq) (bs := bs) (srcBs := srcBs) (growGuard := growGuard)
      strPtr srcPtr nBv
      (Or.inl ⟨rfl, rfl, rfl⟩)
      (Or.inr ⟨rfl, rfl, rfl⟩)
      hheap
  exact abiCallOk_materialize_libcxxStringAt (block := block) (bs := bs)
    (s2 := V4CallSpec.toAbiSpec (aapcs64CallConv 3 1 0 0 false) (stackOf 2) v4Spec)
    (frame := fun rb =>
      ⌜rb.x2.toNat = srcBs.length ∧
        (22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))⌝ ∗
      ptsTo rb.x1 dq srcBs ∗
      heapPre)
    (by simp [libcxxStringAppendSpec, V4CallSpec.toAbiSpec, stackOf])
    (fun rb => by dsimp only [libcxxStringAppendSpec]; sep_perm)
    (fun rb => by
      change (ReserveStringMatAt block rb.x0 bs ∗
        (⌜rb.x2.toNat = srcBs.length ∧
           (22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))⌝ ∗
         ptsTo rb.x1 dq srcBs ∗ heapPre)) ⊢
        (⌜rb.x2.toNat = srcBs.length ∧
           (22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))⌝ ∗
         ReserveStringMatAt block rb.x0 bs ∗
         ptsTo rb.x1 dq srcBs ∗ heapPre)
      sep_perm)
    (fun rb rb' => Entails.refl _)
    hMat

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKcm"]
theorem libcxx_string_append_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop) (growStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKcm" =
      pl.atomAddr string_std_1_basic_string_append_s15Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_append_s15Atom pl)
    (hven_grow : pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x70 = none)
    (hdef_grow : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" =
      false)
    (hven_memmove : pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x94 = none)
    (hgrow : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq srcBs))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKcm")
      ctx (libcxxStringAppendSpec heapPre heapPost block dq bs srcBs growGuard growStack) :=
  hsym ▸ libcxx_string_append_atom_ok
    heapPre heapPost block dq bs srcBs growGuard growStack
    hcode hven_grow hdef_grow hven_memmove hgrow hmemmove hheap

end -- public section

end VerifiedLibraries.Libcxx
