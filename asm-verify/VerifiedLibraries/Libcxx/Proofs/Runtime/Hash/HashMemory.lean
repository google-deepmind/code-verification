/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashMemory
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.HashAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.HashMemoryCore
import VerifiedLibraries.Libcxx.Generated.HashMemoryNoExcDecomp
import VerifiedLibraries.Libcxx.Generated.HashMemoryExcDecomp

/-!
# ProofLib V5 Machine Proofs for LLVM 22 `libc++` `std::__1::__hash_memory`

Placement-generic ProofLib V5 machine-code verification of LLVM 22 `libc++`:
1. `std::__1::__murmur2_or_cityhash<size_t, 64>::operator()(const void*, size_t) const`
   (`269` insns, `0` relocs, `0` stack) via ProofLib V5 Tier 1 (`HashMemoryCore`).
2. `std::__1::__hash_memory(const void*, size_t)` (`_ZNSt3__113__hash_memoryEPKvm`),
   both `-fno-exceptions` (`10` insns) and `-fexceptions` (`11` insns, with live-veneer
   and full-veneer exports) via ProofLib V5 Tier 0 (`abiCallOk_of_midFn_ext`), plus
   turnkey bundled exports composing `__hash_memory` with `__murmur2_or_cityhash`.

All contracts hold over arbitrary fractional permissions `dq : Dfrac` on the input byte
slice `ptsTo ptr dq bs` (whose VA bound implies `bs.length < 2^64`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Hash

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Generated.HashMemoryNoExcDecomp
open VerifiedLibraries.Libcxx.Generated.HashMemoryExcDecomp

/-! ## 1. Public Contracts (`murmurCityHash64` & `hashMemory`) -/

public section

/-- V1 `AbiSpec` for `std::__1::__murmur2_or_cityhash<size_t, 64>::operator()(const void*, size_t) const`
    (`stackNeed = 0`, arbitrary `thisPtr` and fractional permission `dq`). -/
@[expose] def murmurCityHash64Spec (thisPtr ptr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0 = thisPtr ∧ rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
    ptsTo ptr dq bs
  post _ rb' :=
    ⌜rb'.x0 = cityHash64 bs⌝ ∗
    ptsTo ptr dq bs

/-- V2 `CallSpec` (3 GPR args, 1 GPR return, `stackNeed = 0`) corresponding to
    `murmurCityHash64Spec`. -/
@[expose] def murmurCityHash64CallSpec (thisPtr ptr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : CallSpec :=
  CallSpec.ofAbiSpec (CallSig.c 3 1 0 .sysv) (murmurCityHash64Spec thisPtr ptr dq bs)

/-- V1 `AbiSpec` for `std::__1::__hash_memory(const void*, size_t)` (`stackNeed = 32`,
    arbitrary fractional permission `dq`). -/
@[expose] def hashMemorySpec (ptr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre rb :=
    ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 bs.length⌝ ∗
    ptsTo ptr dq bs
  post _ rb' :=
    ⌜rb'.x0 = cityHash64 bs⌝ ∗
    ptsTo ptr dq bs

/-- V2 `CallSpec` (2 GPR args, 1 GPR return, `stackNeed = 32`) corresponding to
    `hashMemorySpec`. -/
@[expose] def hashMemoryCallSpec (ptr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : CallSpec :=
  CallSpec.ofAbiSpec (CallSig.c 2 1 32 .sysv) (hashMemorySpec ptr dq bs)

end -- public section

/-! ## 2. Internal Wrapper & Live-Veneer Bridge Helpers -/

private def murmurAnyThisSpec (ptr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
    ptsTo ptr dq bs
  post _ rb' :=
    ⌜rb'.x0 = cityHash64 bs⌝ ∗
    ptsTo ptr dq bs

private theorem murmurAnyThis_of_forall {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hAll : ∀ thisPtr : BitVec 64,
      AbiCallOk onExit entry ctx (murmurCityHash64Spec thisPtr ptr dq bs) .sysv) :
    AbiCallOk onExit entry ctx (murmurAnyThisSpec ptr dq bs) .sysv := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) (hAll rb0.x0 rb0 0 hsp (Nat.le_refl 0))
  dsimp only [murmurAnyThisSpec, murmurCityHash64Spec]
  ipm enter as [hC, hR, hS, [pure h12, hP]]
  rcases h12 with ⟨h1, h2⟩
  ipm frame!

private theorem hashMemoryNoExc_pull_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (murmurSym : String) :
    (pullPlacement0 pl (hashAtomIdMap1 canonHashMemoryNoExcId realId)
      (hashMemoryNoExcSymMap murmurSym)).atomAddr hashMemoryNoExcCanonAtom.id =
      pl.atomAddr realId := by
  change pl.atomAddr (hashAtomIdMap1 canonHashMemoryNoExcId realId canonHashMemoryNoExcId) = _
  simp [hashAtomIdMap1]

private theorem hashMemoryNoExc_pull_symAddr (pl : LinkPlacement) (realId : AtomId)
    (murmurSym : String) :
    (pullPlacement0 pl (hashAtomIdMap1 canonHashMemoryNoExcId realId)
      (hashMemoryNoExcSymMap murmurSym)).symAddr stdMurmurCityHash64NoExcSym =
      pl.symAddr murmurSym := by
  simp [pullPlacement0, hashMemoryNoExcSymMap]

private theorem hashMemoryNoExc_pull_undefWeak (pl : LinkPlacement) (realId : AtomId)
    (murmurSym : String) :
    (pullPlacement0 pl (hashAtomIdMap1 canonHashMemoryNoExcId realId)
      (hashMemoryNoExcSymMap murmurSym)).undefWeak stdMurmurCityHash64NoExcSym =
      pl.undefWeak murmurSym := by
  simp [pullPlacement0, hashMemoryNoExcSymMap]

private theorem hashMemoryExc_pull_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (murmurSym : String) :
    (pullPlacement0 pl (hashAtomIdMap1 canonHashMemoryExcId realId)
      (hashMemoryExcSymMap murmurSym)).atomAddr hashMemoryExcCanonAtom.id =
      pl.atomAddr realId := by
  change pl.atomAddr (hashAtomIdMap1 canonHashMemoryExcId realId canonHashMemoryExcId) = _
  simp [hashAtomIdMap1]

private theorem hashMemoryExc_pull_symAddr (pl : LinkPlacement) (realId : AtomId)
    (murmurSym : String) :
    (pullPlacement0 pl (hashAtomIdMap1 canonHashMemoryExcId realId)
      (hashMemoryExcSymMap murmurSym)).symAddr stdMurmurCityHash64ExcSym =
      pl.symAddr murmurSym := by
  simp [pullPlacement0, hashMemoryExcSymMap]

private theorem hashMemoryExc_pull_undefWeak (pl : LinkPlacement) (realId : AtomId)
    (murmurSym : String) :
    (pullPlacement0 pl (hashAtomIdMap1 canonHashMemoryExcId realId)
      (hashMemoryExcSymMap murmurSym)).undefWeak stdMurmurCityHash64ExcSym =
      pl.undefWeak murmurSym := by
  simp [pullPlacement0, hashMemoryExcSymMap]

private theorem hashMemoryExc_liveOffset_eq :
    ∀ r ∈ hashMemoryExcCanonAtom.relocs,
      isLiveAtomOffset hashMemoryExc_hints r.offset → r.offset = 0x18 := by
  have hCheck : hashMemoryExcCanonAtom.relocs.all (fun r =>
      !(hashMemoryExc_hints.blocks.any fun b =>
          b.dead == false && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) ||
        r.offset == 0x18) = true := by
    decide
  intro r hr hLive
  have hAll := List.all_eq_true.mp hCheck r hr
  rcases hLive with ⟨b, hbMem, hbDead, hLo, hHi⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hAll
  rcases hAll with hF | hEq
  · have hBad := hF b hbMem
    simp [hbDead, hLo, hHi] at hBad
  · exact hEq

private theorem atomLiveVeneersLoaded_of_hashMemoryExcLiveVeneersLoaded
    (pl : LinkPlacement) :
    HashMemoryExcLiveVeneersLoaded hashMemoryExcCanonAtom pl ⊢
      AtomLiveVeneersLoaded hashMemoryExcCanonAtom hashMemoryExc_hints pl := by
  unfold HashMemoryExcLiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hmem, hkind, hlive, hven⟩ => ?_
  have hOff : r.offset = 0x18 := hashMemoryExc_liveOffset_eq r hmem hlive
  refine Entails.trans (sepForall_elim _ r) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine Entails.trans
    (sepConj_mono_right _
      (pure_intro (φ := r ∈ hashMemoryExcCanonAtom.relocs ∧
        (r.kind = .call26 ∨ r.kind = .jump26) ∧
        r.offset = 0x18 ∧ pl.veneerAt hashMemoryExcCanonAtom.id r.offset = some v)
        ⟨hmem, hkind, hOff, hven⟩)) ?_
  exact sepImp_elim Entails.rfl

private theorem hashMemoryNoExc_callees_ok :
    hashMemoryNoExc_hints.callees.all (fun d =>
      d.sym == 0 && d.ccId == 1 &&
      d.target == .sym stdMurmurCityHash64NoExcSym true &&
      d.addend == 0 && d.flavor == .sysv) = true := by
  decide

private theorem hashMemoryExc_callees_ok :
    hashMemoryExc_hints.callees.all (fun d =>
      d.sym == 0 && d.ccId == 1 &&
      d.target == .sym stdMurmurCityHash64ExcSym true &&
      d.addend == 0 && d.flavor == .sysv) = true := by
  decide

/-! ## 3. Public `FnSpecAt` & `AbiCallOk` Exports -/

public section

/-! ### 3.1 `std::__1::__murmur2_or_cityhash<size_t, 64>::operator()` -/

/-- Placement-generic ProofLib V5 Tier 1 `AbiCallOk` theorem for LLVM 22 `libc++`
    `std::__1::__murmur2_or_cityhash<size_t, 64>::operator()(const void*, size_t) const`
    over any matching `CodeAtom` (`isMurmurCityHash64Atom real = true`). -/
theorem libcxx_murmur_cityhash64_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (real : CodeAtom) (thisPtr ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hMatch : isMurmurCityHash64Atom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (murmurCityHash64Spec thisPtr ptr dq bs) .sysv := by
  let idMap := hashAtomIdMap1 canonMurmurCityHash64Id real.id
  let pl' := pullPlacement0 pl idMap id
  have hEntry : pl'.atomAddr murmurCityHash64CanonAtom.id = pl.atomAddr real.id := by
    change pl.atomAddr (hashAtomIdMap1 canonMurmurCityHash64Id real.id canonMurmurCityHash64Id) = _
    simp [hashAtomIdMap1]
  have hCodeCanon : ctx ⊢ CodeAtomLoaded murmurCityHash64CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_murmurCityHash64_match hMatch)
  have hVenCanon : ctx ⊢ AtomVeneersLoaded murmurCityHash64CanonAtom pl' :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_murmurCityHash64_emp pl')
  rw [← hEntry]
  exact murmurCityHash64_canon_abiCallOk onExit pl' ctx thisPtr ptr dq bs hCodeCanon hVenCanon

/-- Placement-generic ProofLib V5 Tier 1 `FnSpecAt` theorem for LLVM 22 `libc++`
    `std::__1::__murmur2_or_cityhash<size_t, 64>::operator()(const void*, size_t) const`. -/
theorem libcxx_murmur_cityhash64_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (real : CodeAtom) (thisPtr ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hMatch : isMurmurCityHash64Atom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (murmurCityHash64CallSpec thisPtr ptr dq bs) :=
  fnSpecAt_of_abiCallOk_c 3 1
    (libcxx_murmur_cityhash64_abi_ok onExit pl ctx real thisPtr ptr dq bs hMatch hCode)

/-! ### 3.2 `-fno-exceptions` `std::__1::__hash_memory` -/

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` theorem for `-fno-exceptions` LLVM 22 `libc++`
    `std::__1::__hash_memory(const void*, size_t)` calling any verified `murmurSym` contract. -/
theorem libcxx_hash_memory_noexc_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (real : CodeAtom) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (murmurSym : String := stdMurmurCityHash64NoExcSym)
    (hMatch : isHashMemoryNoExcAtom real murmurSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hndef : pl.undefWeak murmurSym = false)
    (hMurmur : ∀ thisPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr murmurSym) ctx
        (murmurCityHash64Spec thisPtr ptr dq bs) .sysv) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx (hashMemorySpec ptr dq bs) .sysv := by
  let idMap := hashAtomIdMap1 canonHashMemoryNoExcId real.id
  let symMap := hashMemoryNoExcSymMap murmurSym
  let pl' := pullPlacement0 pl idMap symMap
  have hEntry : pl'.atomAddr hashMemoryNoExcCanonAtom.id = pl.atomAddr real.id :=
    hashMemoryNoExc_pull_atomAddr pl real.id murmurSym
  have hSym : pl'.symAddr stdMurmurCityHash64NoExcSym = pl.symAddr murmurSym :=
    hashMemoryNoExc_pull_symAddr pl real.id murmurSym
  have hUndef : pl'.undefWeak stdMurmurCityHash64NoExcSym = false := by
    rw [hashMemoryNoExc_pull_undefWeak]; exact hndef
  have hCodeCanon : ctx ⊢ CodeAtomLoaded hashMemoryNoExcCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_hashMemoryNoExc_match hMatch)
  have hVenCanon : ctx ⊢ AtomVeneersLoaded hashMemoryNoExcCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_hashMemoryNoExc_match hMatch)
  have hCallee : AbiCallOk onExit (pl.symAddr murmurSym) ctx
      (murmurAnyThisSpec ptr dq bs) .sysv :=
    murmurAnyThis_of_forall hMurmur
  refine abiCallOk_of_midFn_ext (ccTable := hashMemoryNoExc_ccTable) 1 0 2 1 hashMemoryNoExc_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 3 1 (pl.symAddr murmurSym)
        (fun xs => match xs with
          | [_, p, l] => ⌜p = ptr ∧ l = BitVec.ofNat 64 bs.length⌝ ∗ ptsTo ptr dq bs
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [r0] => ⌜r0 = cityHash64 bs⌝ ∗ ptsTo ptr dq bs
          | _ => ⌜False⌝)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hCallee ]
    32
    (fun xs => match xs with
      | [p, l] => ⌜p = ptr ∧ l = BitVec.ofNat 64 bs.length⌝ ∗ ptsTo ptr dq bs
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = cityHash64 bs⌝ ∗ ptsTo ptr dq bs
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => by
      have hLo := hashMemoryNoExc_lowerSoundWith onExit pl' ctx envCtx 0 _
        hCodeCanon hVenCanon
        (fun d hd => by
          have h := List.all_eq_true.mp hashMemoryNoExc_callees_ok d hd
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [h.1.1.1.1]
          simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, murmurAnyThisSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          have h := List.all_eq_true.mp hashMemoryNoExc_callees_ok d hd
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨⟨⟨hS, _⟩, hT⟩, hA⟩, hF⟩
          have hFl : d.flavor = .sysv := by
            cases hf : d.flavor <;> first | rfl | (rw [hf] at hF; cases hF)
          refine ⟨hFl, ?_, ?_⟩
          · rw [hT]; simpa [LinkPlacement.isUndefWeakTarget] using hUndef
          · rw [hS, hT, hA]
            simpa [LinkPlacement.resolveTarget, BitVec.add_zero, Arm64ExtCallee.symAddrOf,
              Arm64ExtCallee.ofAbiCallOk] using hSym))
      rw [hEntry] at hLo
      exact hLo)
    (fun xs hLen => by
      match xs with
      | [p, l] =>
        refine Entails.trans (sepConj_mono_left _ (affine_elim ctx)) ?_
        rw [emp_sepConj]
        refine pure_sepConj_elim_left fun ⟨hp, hl⟩ => ?_
        subst p; subst l
        prog_inline
        intro ab _
        prog_steps
        prog_ext_call! => r0
        prog_steps
        prog_reclaim
        dsimp only [matchGprList]
        sep_perm)

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` theorem for `-fno-exceptions` LLVM 22 `libc++`
    `std::__1::__hash_memory(const void*, size_t)`. -/
theorem libcxx_hash_memory_noexc_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (real : CodeAtom) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (murmurSym : String := stdMurmurCityHash64NoExcSym)
    (hMatch : isHashMemoryNoExcAtom real murmurSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hndef : pl.undefWeak murmurSym = false)
    (hMurmur : ∀ thisPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr murmurSym) ctx
        (murmurCityHash64Spec thisPtr ptr dq bs) .sysv) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id) (hashMemoryCallSpec ptr dq bs) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (libcxx_hash_memory_noexc_abi_ok onExit pl ctx real ptr dq bs murmurSym hMatch hCode hVen hndef hMurmur)

/-- Turnkey bundled `AbiCallOk` theorem for `-fno-exceptions` `std::__1::__hash_memory` composed
    with `std::__1::__murmur2_or_cityhash<size_t, 64>`. -/
theorem libcxx_hash_memory_bundled_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hashAtom murmurAtom : CodeAtom) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (murmurSym : String := stdMurmurCityHash64NoExcSym)
    (hMatchHash : isHashMemoryNoExcAtom hashAtom murmurSym = true)
    (hMatchMurmur : isMurmurCityHash64Atom murmurAtom = true)
    (hMurmurSym : pl.symAddr murmurSym = pl.atomAddr murmurAtom.id)
    (hCodeHash : ctx ⊢ CodeAtomLoaded hashAtom pl)
    (hVenHash : ctx ⊢ AtomVeneersLoaded hashAtom pl)
    (hCodeMurmur : ctx ⊢ CodeAtomLoaded murmurAtom pl)
    (hndef : pl.undefWeak murmurSym = false) :
    AbiCallOk onExit (pl.atomAddr hashAtom.id) ctx (hashMemorySpec ptr dq bs) .sysv :=
  libcxx_hash_memory_noexc_abi_ok onExit pl ctx hashAtom ptr dq bs murmurSym
    hMatchHash hCodeHash hVenHash hndef fun thisPtr => by
      rw [hMurmurSym]
      exact libcxx_murmur_cityhash64_abi_ok onExit pl ctx murmurAtom thisPtr ptr dq bs
        hMatchMurmur hCodeMurmur

/-- Turnkey bundled `FnSpecAt` theorem for `-fno-exceptions` `std::__1::__hash_memory` composed
    with `std::__1::__murmur2_or_cityhash<size_t, 64>`. -/
theorem libcxx_hash_memory_bundled_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hashAtom murmurAtom : CodeAtom) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (murmurSym : String := stdMurmurCityHash64NoExcSym)
    (hMatchHash : isHashMemoryNoExcAtom hashAtom murmurSym = true)
    (hMatchMurmur : isMurmurCityHash64Atom murmurAtom = true)
    (hMurmurSym : pl.symAddr murmurSym = pl.atomAddr murmurAtom.id)
    (hCodeHash : ctx ⊢ CodeAtomLoaded hashAtom pl)
    (hVenHash : ctx ⊢ AtomVeneersLoaded hashAtom pl)
    (hCodeMurmur : ctx ⊢ CodeAtomLoaded murmurAtom pl)
    (hndef : pl.undefWeak murmurSym = false) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr hashAtom.id) (hashMemoryCallSpec ptr dq bs) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (libcxx_hash_memory_bundled_abi_ok onExit pl ctx hashAtom murmurAtom ptr dq bs murmurSym
      hMatchHash hMatchMurmur hMurmurSym hCodeHash hVenHash hCodeMurmur hndef)

/-! ### 3.3 `-fexceptions` `std::__1::__hash_memory` (Live-Veneer & Full-Veneer Exports) -/

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` theorem for `-fexceptions` LLVM 22 `libc++`
    `std::__1::__hash_memory(const void*, size_t)`, requiring only live-site veneers
    (`HashMemoryExcLiveVeneersLoaded`, leaving the dead `__clang_call_terminate` site unconstrained). -/
theorem libcxx_hash_memory_exc_liveVeneers_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (real : CodeAtom) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (murmurSym : String := stdMurmurCityHash64ExcSym)
    (hMatch : isHashMemoryExcAtom real murmurSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashMemoryExcLiveVeneersLoaded real pl)
    (hndef : pl.undefWeak murmurSym = false)
    (hMurmur : ∀ thisPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr murmurSym) ctx
        (murmurCityHash64Spec thisPtr ptr dq bs) .sysv) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx (hashMemorySpec ptr dq bs) .sysv := by
  let idMap := hashAtomIdMap1 canonHashMemoryExcId real.id
  let symMap := hashMemoryExcSymMap murmurSym
  let pl' := pullPlacement0 pl idMap symMap
  have hEntry : pl'.atomAddr hashMemoryExcCanonAtom.id = pl.atomAddr real.id :=
    hashMemoryExc_pull_atomAddr pl real.id murmurSym
  have hSym : pl'.symAddr stdMurmurCityHash64ExcSym = pl.symAddr murmurSym :=
    hashMemoryExc_pull_symAddr pl real.id murmurSym
  have hUndef : pl'.undefWeak stdMurmurCityHash64ExcSym = false := by
    rw [hashMemoryExc_pull_undefWeak]; exact hndef
  have hCodeCanon : ctx ⊢ CodeAtomLoaded hashMemoryExcCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_hashMemoryExc_match hMatch)
  have hVenCanon : ctx ⊢ AtomLiveVeneersLoaded hashMemoryExcCanonAtom hashMemoryExc_hints pl' :=
    Entails.trans hVenLive
      (Entails.trans (hashMemoryExcLiveVeneersLoaded_of_match hMatch)
        (atomLiveVeneersLoaded_of_hashMemoryExcLiveVeneersLoaded pl'))
  have hCallee : AbiCallOk onExit (pl.symAddr murmurSym) ctx
      (murmurAnyThisSpec ptr dq bs) .sysv :=
    murmurAnyThis_of_forall hMurmur
  refine abiCallOk_of_midFn_ext (ccTable := hashMemoryExc_ccTable) 1 0 2 1 hashMemoryExc_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 3 1 (pl.symAddr murmurSym)
        (fun xs => match xs with
          | [_, p, l] => ⌜p = ptr ∧ l = BitVec.ofNat 64 bs.length⌝ ∗ ptsTo ptr dq bs
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [r0] => ⌜r0 = cityHash64 bs⌝ ∗ ptsTo ptr dq bs
          | _ => ⌜False⌝)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hCallee ]
    32
    (fun xs => match xs with
      | [p, l] => ⌜p = ptr ∧ l = BitVec.ofNat 64 bs.length⌝ ∗ ptsTo ptr dq bs
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = cityHash64 bs⌝ ∗ ptsTo ptr dq bs
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => by
      have hLo := hashMemoryExc_lowerSoundWith_liveVeneers onExit pl' ctx envCtx 0 _
        hCodeCanon hVenCanon
        (fun d hd => by
          have h := List.all_eq_true.mp hashMemoryExc_callees_ok d hd
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [h.1.1.1.1]
          simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, murmurAnyThisSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          have h := List.all_eq_true.mp hashMemoryExc_callees_ok d hd
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨⟨⟨hS, _⟩, hT⟩, hA⟩, hF⟩
          have hFl : d.flavor = .sysv := by
            cases hf : d.flavor <;> first | rfl | (rw [hf] at hF; cases hF)
          refine ⟨hFl, ?_, ?_⟩
          · rw [hT]; simpa [LinkPlacement.isUndefWeakTarget] using hUndef
          · rw [hS, hT, hA]
            simpa [LinkPlacement.resolveTarget, BitVec.add_zero, Arm64ExtCallee.symAddrOf,
              Arm64ExtCallee.ofAbiCallOk] using hSym))
      rw [hEntry] at hLo
      exact hLo)
    (fun xs hLen => by
      match xs with
      | [p, l] =>
        refine Entails.trans (sepConj_mono_left _ (affine_elim ctx)) ?_
        rw [emp_sepConj]
        refine pure_sepConj_elim_left fun ⟨hp, hl⟩ => ?_
        subst p; subst l
        prog_inline
        intro ab _
        prog_steps
        prog_ext_call! => r0
        prog_steps
        prog_reclaim
        dsimp only [matchGprList]
        sep_perm)

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` theorem for `-fexceptions` LLVM 22 `libc++`
    `std::__1::__hash_memory(const void*, size_t)` using live-site veneers. -/
theorem libcxx_hash_memory_exc_liveVeneers_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (real : CodeAtom) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (murmurSym : String := stdMurmurCityHash64ExcSym)
    (hMatch : isHashMemoryExcAtom real murmurSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashMemoryExcLiveVeneersLoaded real pl)
    (hndef : pl.undefWeak murmurSym = false)
    (hMurmur : ∀ thisPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr murmurSym) ctx
        (murmurCityHash64Spec thisPtr ptr dq bs) .sysv) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id) (hashMemoryCallSpec ptr dq bs) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (libcxx_hash_memory_exc_liveVeneers_abi_ok onExit pl ctx real ptr dq bs murmurSym
      hMatch hCode hVenLive hndef hMurmur)

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` theorem for `-fexceptions` LLVM 22 `libc++`
    `std::__1::__hash_memory(const void*, size_t)` taking full `AtomVeneersLoaded`. -/
theorem libcxx_hash_memory_exc_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (real : CodeAtom) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (murmurSym : String := stdMurmurCityHash64ExcSym)
    (hMatch : isHashMemoryExcAtom real murmurSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hndef : pl.undefWeak murmurSym = false)
    (hMurmur : ∀ thisPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr murmurSym) ctx
        (murmurCityHash64Spec thisPtr ptr dq bs) .sysv) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx (hashMemorySpec ptr dq bs) .sysv :=
  libcxx_hash_memory_exc_liveVeneers_abi_ok onExit pl ctx real ptr dq bs murmurSym
    hMatch hCode (Entails.trans hVen hashMemoryExc_liveVeneers_of_atomVeneersLoaded) hndef hMurmur

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` theorem for `-fexceptions` LLVM 22 `libc++`
    `std::__1::__hash_memory(const void*, size_t)` taking full `AtomVeneersLoaded`. -/
theorem libcxx_hash_memory_exc_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (real : CodeAtom) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (murmurSym : String := stdMurmurCityHash64ExcSym)
    (hMatch : isHashMemoryExcAtom real murmurSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hndef : pl.undefWeak murmurSym = false)
    (hMurmur : ∀ thisPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr murmurSym) ctx
        (murmurCityHash64Spec thisPtr ptr dq bs) .sysv) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id) (hashMemoryCallSpec ptr dq bs) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (libcxx_hash_memory_exc_abi_ok onExit pl ctx real ptr dq bs murmurSym
      hMatch hCode hVen hndef hMurmur)

/-- Turnkey bundled `AbiCallOk` theorem for `-fexceptions` `std::__1::__hash_memory` composed
    with `std::__1::__murmur2_or_cityhash<size_t, 64>` using live-site veneers. -/
theorem libcxx_hash_memory_eh_bundled_liveVeneers_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hashAtom murmurAtom : CodeAtom) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (murmurSym : String := stdMurmurCityHash64ExcSym)
    (hMatchHash : isHashMemoryExcAtom hashAtom murmurSym = true)
    (hMatchMurmur : isMurmurCityHash64Atom murmurAtom = true)
    (hMurmurSym : pl.symAddr murmurSym = pl.atomAddr murmurAtom.id)
    (hCodeHash : ctx ⊢ CodeAtomLoaded hashAtom pl)
    (hVenHashLive : ctx ⊢ HashMemoryExcLiveVeneersLoaded hashAtom pl)
    (hCodeMurmur : ctx ⊢ CodeAtomLoaded murmurAtom pl)
    (hndef : pl.undefWeak murmurSym = false) :
    AbiCallOk onExit (pl.atomAddr hashAtom.id) ctx (hashMemorySpec ptr dq bs) .sysv :=
  libcxx_hash_memory_exc_liveVeneers_abi_ok onExit pl ctx hashAtom ptr dq bs murmurSym
    hMatchHash hCodeHash hVenHashLive hndef fun thisPtr => by
      rw [hMurmurSym]
      exact libcxx_murmur_cityhash64_abi_ok onExit pl ctx murmurAtom thisPtr ptr dq bs
        hMatchMurmur hCodeMurmur

/-- Turnkey bundled `FnSpecAt` theorem for `-fexceptions` `std::__1::__hash_memory` composed
    with `std::__1::__murmur2_or_cityhash<size_t, 64>` using live-site veneers. -/
theorem libcxx_hash_memory_eh_bundled_liveVeneers_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hashAtom murmurAtom : CodeAtom) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (murmurSym : String := stdMurmurCityHash64ExcSym)
    (hMatchHash : isHashMemoryExcAtom hashAtom murmurSym = true)
    (hMatchMurmur : isMurmurCityHash64Atom murmurAtom = true)
    (hMurmurSym : pl.symAddr murmurSym = pl.atomAddr murmurAtom.id)
    (hCodeHash : ctx ⊢ CodeAtomLoaded hashAtom pl)
    (hVenHashLive : ctx ⊢ HashMemoryExcLiveVeneersLoaded hashAtom pl)
    (hCodeMurmur : ctx ⊢ CodeAtomLoaded murmurAtom pl)
    (hndef : pl.undefWeak murmurSym = false) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr hashAtom.id) (hashMemoryCallSpec ptr dq bs) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (libcxx_hash_memory_eh_bundled_liveVeneers_abi_ok onExit pl ctx hashAtom murmurAtom
      ptr dq bs murmurSym hMatchHash hMatchMurmur hMurmurSym hCodeHash hVenHashLive hCodeMurmur hndef)

/-- Turnkey bundled `AbiCallOk` theorem for `-fexceptions` `std::__1::__hash_memory` composed
    with `std::__1::__murmur2_or_cityhash<size_t, 64>` taking full `AtomVeneersLoaded`. -/
theorem libcxx_hash_memory_eh_bundled_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hashAtom murmurAtom : CodeAtom) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (murmurSym : String := stdMurmurCityHash64ExcSym)
    (hMatchHash : isHashMemoryExcAtom hashAtom murmurSym = true)
    (hMatchMurmur : isMurmurCityHash64Atom murmurAtom = true)
    (hMurmurSym : pl.symAddr murmurSym = pl.atomAddr murmurAtom.id)
    (hCodeHash : ctx ⊢ CodeAtomLoaded hashAtom pl)
    (hVenHash : ctx ⊢ AtomVeneersLoaded hashAtom pl)
    (hCodeMurmur : ctx ⊢ CodeAtomLoaded murmurAtom pl)
    (hndef : pl.undefWeak murmurSym = false) :
    AbiCallOk onExit (pl.atomAddr hashAtom.id) ctx (hashMemorySpec ptr dq bs) .sysv :=
  libcxx_hash_memory_eh_bundled_liveVeneers_abi_ok onExit pl ctx hashAtom murmurAtom
    ptr dq bs murmurSym hMatchHash hMatchMurmur hMurmurSym hCodeHash
    (Entails.trans hVenHash hashMemoryExc_liveVeneers_of_atomVeneersLoaded) hCodeMurmur hndef

/-- Turnkey bundled `FnSpecAt` theorem for `-fexceptions` `std::__1::__hash_memory` composed
    with `std::__1::__murmur2_or_cityhash<size_t, 64>` taking full `AtomVeneersLoaded`. -/
theorem libcxx_hash_memory_eh_bundled_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hashAtom murmurAtom : CodeAtom) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (murmurSym : String := stdMurmurCityHash64ExcSym)
    (hMatchHash : isHashMemoryExcAtom hashAtom murmurSym = true)
    (hMatchMurmur : isMurmurCityHash64Atom murmurAtom = true)
    (hMurmurSym : pl.symAddr murmurSym = pl.atomAddr murmurAtom.id)
    (hCodeHash : ctx ⊢ CodeAtomLoaded hashAtom pl)
    (hVenHash : ctx ⊢ AtomVeneersLoaded hashAtom pl)
    (hCodeMurmur : ctx ⊢ CodeAtomLoaded murmurAtom pl)
    (hndef : pl.undefWeak murmurSym = false) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr hashAtom.id) (hashMemoryCallSpec ptr dq bs) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (libcxx_hash_memory_eh_bundled_abi_ok onExit pl ctx hashAtom murmurAtom ptr dq bs murmurSym
      hMatchHash hMatchMurmur hMurmurSym hCodeHash hVenHash hCodeMurmur hndef)

end -- public section

end VerifiedLibraries.Libcxx.Hash
