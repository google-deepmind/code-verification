/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.Atoms
public import VerifiedLibraries.Libcxx.Proofs.Containers.ElemRep
public import VerifiedLibraries.CxxAbi.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.VecU8EmplaceBackDecomp
import VerifiedLibraries.Libcxx.Generated.VecU8EmplaceBackEhDecomp

/-!
# LLVM 22 `std::__1::vector<uint8_t>::emplace_back` Slow-Path Growth Proofs

Placement-generic and allocator-parametric ProofLib V5 Tier 0 (`MidProg`) proofs for the
canonical LLVM 22 `libc++` `std::__1::vector<uint8_t>::emplace_back` slow-path growth lambda
(`204` B / `51` insns, `frameSize = 80`), covering both `-fno-exceptions`
(`vecU8EmplaceBackCanonAtom`) and `-fexceptions` (`vecU8EmplaceBackEhCanonAtom`) variants.

Exports:
- Pure growth-capacity helper `vecU8GrowCap` and byte element representation `vecU8ElemRep`.
- Allocator-parametric `AbiSpec` contract `vecU8EmplaceBackSlowSpec` taking any `_Znwm`,
  `memcpy`, and `_ZdlPvm` contracts, together with `AbiCallOk` and `FnSpecAt` theorems over
  arbitrary byte-matched `CodeAtom`s (supporting both live-only `veneerAt = none` hypotheses
  and full `AtomVeneersLoaded` hypotheses).
- `CxxAbiIface` specialization wrappers over `CxxVecAtPtr` and `CxxVecAt`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace VerifiedLibraries.Libcxx.Vector

open Arm64 AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Libcxx
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.MuslRust

/-! ## 1. Element Representation & Pure Capacity Helper -/

/-- Element representation for `uint8_t` inside `CxxElemsAt` / `CxxVecAtPtr` / `CxxVecAt`. -/
@[expose] def vecU8ElemRep (p : BitVec 64) (b : BitVec 8) : SepProp :=
  ptsToU8 p .full b

/-- `CxxElemsAt 1 vecU8ElemRep` is identical to contiguous `ptsTo` byte ownership. -/
theorem cxxElemsAt_vecU8ElemRep_eq_ptsTo (p : BitVec 64) (bs : List (BitVec 8))
    (h264 : bs.length ≤ 2 ^ 64) :
    CxxElemsAt 1 vecU8ElemRep p bs = ptsTo p .full bs :=
  cxxElemsAt_flatBytes_eq_ptsTo .full p bs h264

/-- Exact LLVM 22 `libc++` growth capacity `max (len + n) (2 * cap)` for
    `std::__1::vector<uint8_t>` when `cap < 2^62 - 1` and `len + n < 2^63`. -/
@[expose] def vecU8GrowCap (len cap n : Nat) : Nat :=
  max (len + n) (2 * cap)

theorem vecU8GrowCap_pos {len cap n : Nat} (hn : 1 ≤ n) :
    1 ≤ vecU8GrowCap len cap n := by
  unfold vecU8GrowCap; omega

theorem vecU8GrowCap_ne_zero {len cap n : Nat} (hn : 1 ≤ n) :
    vecU8GrowCap len cap n ≠ 0 := by
  unfold vecU8GrowCap; omega

theorem vecU8GrowCap_ge_len_add (len cap n : Nat) :
    len + n ≤ vecU8GrowCap len cap n := by
  unfold vecU8GrowCap; omega

theorem vecU8GrowCap_lt_2p63 {len cap n : Nat}
    (hcap : cap < 2 ^ 62 - 1) (hlen : len + n < 2 ^ 63) :
    vecU8GrowCap len cap n < 2 ^ 63 := by
  unfold vecU8GrowCap; omega

/-! ## 2. Allocator-Parametric Callee & Growth Specifications -/

/-- Allocator-parametric `_Znwm(req)` contract consumed by `vecU8EmplaceBackSlowSpec`. -/
@[expose] def vecU8AllocSpec (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid : SepProp) (req stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 req⌝ ∗
    allocPre
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat + req < 2 ^ 63⌝ ∗
    ptsToUninit rb'.x0 req ∗
    block rb'.x0 req ∗
    allocMid

#derive_abi_frames vecU8AllocSpec

/-- Allocator-parametric `_ZdlPvm(ptr, cap)` contract consumed when freeing a non-null
    backing buffer (`cap ≠ 0`). -/
@[expose] def vecU8FreeSpec (block : BitVec 64 → Nat → SepProp)
    (allocMid allocPost : SepProp) (ptr : BitVec 64) (cap stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 cap ∧ ptr ≠ 0#64⌝ ∗
    ptsToUninit ptr cap ∗
    block ptr cap ∗
    allocMid
  post := fun _ _ => allocPost

#derive_abi_frames vecU8FreeSpec

/-- `memcpy(dst, src, n)` into `ptsToUninit` with configurable `stackNeed` (default `0`,
    definitionally equal to `memcpyUninitSpec .full bs`). -/
@[expose] def vecU8MemcpySpec (bs : List (BitVec 8)) (memcpyStack : Nat := 0) : AbiSpec :=
  { memcpyUninitSpec .full bs with stackNeed := memcpyStack }

#derive_abi_frames vecU8MemcpySpec

/-- Total stack requirement (`80` B frame + maximum callee stack) for the slow-path lambda. -/
@[expose] def vecU8EmplaceBackSlowStackNeed (newStack memcpyStack delStack : Nat) : Nat :=
  80 + max newStack (max memcpyStack delStack)

/-- Allocator-parametric AAPCS64 contract for the LLVM 22 `libc++`
    `std::__1::vector<uint8_t>::emplace_back` slow-path growth lambda.

    The closure struct passed in `x0` has 3 pointer fields `[0..24)`:
    `{ uint8_t** outEndPtr; const uint8_t* valPtr; vector<uint8_t>* vecPtr; }`. -/
@[expose] def vecU8EmplaceBackSlowSpec
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜cap < 2 ^ 62 - 1⌝ ∗
    ptsToU64 rb.x0 .full outEndPtr ∗
    ptsToU64 (rb.x0 + 8#64) .full valPtr ∗
    ptsToU64 (rb.x0 + 16#64) .full vecPtr ∗
    ptsToU64 outEndPtr .full oldEndVal ∗
    ptsToU8 valPtr dqVal newByte ∗
    CxxVecAtPtr block 1 vecU8ElemRep vecPtr cap bufPtr bs ∗
    allocPre
  post := fun rb _ =>
    let newCap := vecU8GrowCap bs.length cap 1
    ∃ₛ newBuf : BitVec 64,
      ptsToU64 rb.x0 .full outEndPtr ∗
      ptsToU64 (rb.x0 + 8#64) .full valPtr ∗
      ptsToU64 (rb.x0 + 16#64) .full vecPtr ∗
      ptsToU64 outEndPtr .full (newBuf + BitVec.ofNat 64 (bs.length + 1)) ∗
      ptsToU8 valPtr dqVal newByte ∗
      CxxVecAtPtr block 1 vecU8ElemRep vecPtr newCap newBuf (bs ++ [newByte]) ∗
      allocPost

#derive_abi_frames vecU8EmplaceBackSlowSpec

end VerifiedLibraries.Libcxx.Vector

end -- public section

namespace VerifiedLibraries.Libcxx.Vector

open Arm64 AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.VecU8EmplaceBackDecomp
open VerifiedLibraries.Libcxx.Generated.VecU8EmplaceBackEhDecomp

/-! ## 3. Shared V5 Tier-0 (`MidProg`) Environment & Lowering Bridges -/

private theorem vecU8EmplaceBack_l2_eq_eh :
    vecU8EmplaceBack_l2 = vecU8EmplaceBackEh_l2 := by
  decide

private theorem vecU8EmplaceBack_ccEntries_eq_eh :
    vecU8EmplaceBack_ccEntries = vecU8EmplaceBackEh_ccEntries := by
  decide

private theorem vecU8EmplaceBack_ccTable_eq_eh :
    vecU8EmplaceBack_ccTable = vecU8EmplaceBackEh_ccTable := by
  unfold vecU8EmplaceBack_ccTable vecU8EmplaceBackEh_ccTable
  rw [vecU8EmplaceBack_ccEntries_eq_eh]

private theorem vecU8EmplaceBack_noTls : fnUsesTlsBase vecU8EmplaceBack_l1 = false := by
  decide

private theorem vecU8EmplaceBackEh_noTls : fnUsesTlsBase vecU8EmplaceBackEh_l1 = false := by
  decide

private theorem vecU8EmplaceBack_cc0 :
    vecU8EmplaceBack_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide
private theorem vecU8EmplaceBack_cc1 :
    vecU8EmplaceBack_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide
private theorem vecU8EmplaceBack_cc2 :
    vecU8EmplaceBack_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem vecU8EmplaceBack_cc3 :
    vecU8EmplaceBack_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private def vecU8SlowSymAddr (pl : LinkPlacement) (entryAddr : BitVec 64) : SymId → BitVec 64
  | 0 => pl.symAddr "_Znwm"
  | 1 => pl.symAddr "memcpy"
  | 2 => pl.symAddr "_ZdlPvm"
  | _ => entryAddr

private def vecU8AllocV4Spec (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid : SepProp) (req : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 1
    (fun
      | [a0] => ⌜a0 = BitVec.ofNat 64 req⌝ ∗ allocPre
      | _ => ⌜False⌝)
    (fun _ rets =>
      match rets with
      | [r0] =>
          ⌜r0 ≠ 0#64 ∧ r0.toNat + req < 2 ^ 63⌝ ∗
          ptsToUninit r0 req ∗
          block r0 req ∗
          allocMid
      | _ => ⌜False⌝)

private def vecU8MemcpyV4Spec (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun
      | [a0, a1, a2] =>
          ⌜bs.length = a2.toNat ∧
            a0.toNat + a2.toNat ≤ 2 ^ 64 ∧
            a1.toNat + a2.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit a0 bs.length ∗
          ptsTo a1 .full bs
      | _ => ⌜False⌝)
    (fun args rets =>
      match args, rets with
      | [a0, a1, _], [r0] =>
          ptsTo a0 .full bs ∗ ptsTo a1 .full bs ∗ ⌜r0 = a0⌝
      | _, _ => ⌜False⌝)

private def vecU8FreeV4Spec (block : BitVec 64 → Nat → SepProp)
    (allocMid allocPost : SepProp) (ptr : BitVec 64) (cap : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 0
    (fun
      | [a0, a1] =>
          ⌜a0 = ptr ∧ a1 = BitVec.ofNat 64 cap ∧ ptr ≠ 0#64⌝ ∗
          ptsToUninit ptr cap ∗
          block ptr cap ∗
          allocMid
      | _ => ⌜False⌝)
    (fun _ _ => allocPost)

private def vecU8SlowEnvBase (pl : LinkPlacement) (entryAddr : BitVec 64)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid : SepProp)
    (newCap : Nat) (bs : List (BitVec 8)) : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty (vecU8SlowSymAddr pl entryAddr) vecU8EmplaceBack_ccTable).withCall
    0 1 (vecU8AllocV4Spec block allocPre allocMid newCap)).withCall
    1 2 (vecU8MemcpyV4Spec bs)

private def vecU8SlowEnvFull (pl : LinkPlacement) (entryAddr : BitVec 64)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (newCap : Nat) (bs : List (BitVec 8)) (bufPtr : BitVec 64) (cap : Nat) : Arm64EnvCtx :=
  (vecU8SlowEnvBase pl entryAddr block allocPre allocMid newCap bs).withCall
    2 3 (vecU8FreeV4Spec block allocMid allocPost bufPtr cap)

private def vecU8SlowProg : MidProg :=
  MidProg.add MidProg.empty 3 { fn := vecU8EmplaceBack_l2, cc := 0 }

private def vecU8SlowV4Spec
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8)) :
    V4CallSpec SepProp :=
  mkV4GprSpec 0 1 0
    (fun
      | [a0] =>
          ⌜cap < 2 ^ 62 - 1⌝ ∗
          ptsToU64 a0 .full outEndPtr ∗
          ptsToU64 (a0 + 8#64) .full valPtr ∗
          ptsToU64 (a0 + 16#64) .full vecPtr ∗
          ptsToU64 outEndPtr .full oldEndVal ∗
          ptsToU8 valPtr dqVal newByte ∗
          CxxVecAtPtr block 1 vecU8ElemRep vecPtr cap bufPtr bs ∗
          allocPre
      | _ => ⌜False⌝)
    (fun args _ =>
      match args with
      | [a0] =>
          let newCap := vecU8GrowCap bs.length cap 1
          ∃ₛ newBuf : BitVec 64,
            ptsToU64 a0 .full outEndPtr ∗
            ptsToU64 (a0 + 8#64) .full valPtr ∗
            ptsToU64 (a0 + 16#64) .full vecPtr ∗
            ptsToU64 outEndPtr .full (newBuf + BitVec.ofNat 64 (bs.length + 1)) ∗
            ptsToU8 valPtr dqVal newByte ∗
            CxxVecAtPtr block 1 vecU8ElemRep vecPtr newCap newBuf (bs ++ [newByte]) ∗
            allocPost
      | _ => ⌜False⌝)

private theorem vecU8Slow_liveVeneers_of_none {ctx : SepProp} {pl : LinkPlacement}
    (hven_new : pl.veneerAt vecU8EmplaceBackCanonAtom.id 0x60 = none)
    (hven_memcpy : pl.veneerAt vecU8EmplaceBackCanonAtom.id 0x8c = none)
    (hven_del : pl.veneerAt vecU8EmplaceBackCanonAtom.id 0xa4 = none) :
    ctx ⊢ AtomLiveVeneersLoaded vecU8EmplaceBackCanonAtom vecU8EmplaceBack_hints pl := by
  refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs ?_)
  intro r hr _ hlive
  simp only [vecU8EmplaceBackCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact hven_new
  · exact hven_memcpy
  · exact hven_del
  · simp [isLiveAtomOffset, vecU8EmplaceBack_hints] at hlive

private theorem vecU8SlowEh_liveVeneers_of_none {ctx : SepProp} {pl : LinkPlacement}
    (hven_new : pl.veneerAt vecU8EmplaceBackEhCanonAtom.id 0x60 = none)
    (hven_memcpy : pl.veneerAt vecU8EmplaceBackEhCanonAtom.id 0x8c = none)
    (hven_del : pl.veneerAt vecU8EmplaceBackEhCanonAtom.id 0xa4 = none) :
    ctx ⊢ AtomLiveVeneersLoaded vecU8EmplaceBackEhCanonAtom vecU8EmplaceBackEh_hints pl := by
  refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs ?_)
  intro r hr _ hlive
  simp only [vecU8EmplaceBackEhCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact hven_new
  · exact hven_memcpy
  · exact hven_del
  · simp [isLiveAtomOffset, vecU8EmplaceBackEh_hints] at hlive

private theorem vecU8Slow_lower_l2_liveVeneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded vecU8EmplaceBackCanonAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded vecU8EmplaceBackCanonAtom vecU8EmplaceBack_hints pl)
    (hStackLe : ∀ d ∈ vecU8EmplaceBack_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ vecU8EmplaceBack_hints.callees →
      vecU8EmplaceBack_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr vecU8EmplaceBackCanonAtom.id)
      ctx envCtx vecU8EmplaceBack_cc (80 + maxCalleeStack) .sysv vecU8EmplaceBack_l2 := by
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ vecU8EmplaceBack_cc.preservedLocs :=
    fun _ hl => hl
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit vecU8EmplaceBackCanonAtom pl ctx vecU8EmplaceBack_ccTable vecU8EmplaceBack_cc
    vecU8EmplaceBack_hints vecU8EmplaceBack_l1 envCtx maxCalleeStack calleeStack
    (by decide) hPres vecU8EmplaceBack_noTls hCode hVen
    vecU8EmplaceBack_atom_ok hStackLe hCalls
  have hPersEmp : arm64V4Arch.logic.Persistent emp := pers_emp_persistent arm64V4Arch.logic
  have hRef : FnRefinesTerm arm64V4Arch .erased emp hPersEmp
      vecU8EmplaceBack_l2 vecU8EmplaceBack_l1 :=
    L2.raise_sound_pure_term arm64V4Arch .erased emp hPersEmp
      vecU8EmplaceBack_l1 vecU8EmplaceBack_l2 {} rfl rfl rfl
  have hAlloc : vecU8EmplaceBack_l2.allocas = vecU8EmplaceBack_l1.allocas := by decide
  have hL2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines hAlloc (affine_elim ctx) hRef hL1
  exact hL2.forget

private theorem vecU8SlowEh_lower_l2_liveVeneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded vecU8EmplaceBackEhCanonAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded vecU8EmplaceBackEhCanonAtom vecU8EmplaceBackEh_hints pl)
    (hStackLe : ∀ d ∈ vecU8EmplaceBackEh_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ vecU8EmplaceBackEh_hints.callees →
      vecU8EmplaceBackEh_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr vecU8EmplaceBackEhCanonAtom.id)
      ctx envCtx vecU8EmplaceBack_cc (80 + maxCalleeStack) .sysv vecU8EmplaceBack_l2 := by
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ vecU8EmplaceBackEh_cc.preservedLocs :=
    fun _ hl => hl
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit vecU8EmplaceBackEhCanonAtom pl ctx vecU8EmplaceBackEh_ccTable vecU8EmplaceBackEh_cc
    vecU8EmplaceBackEh_hints vecU8EmplaceBackEh_l1 envCtx maxCalleeStack calleeStack
    (by decide) hPres vecU8EmplaceBackEh_noTls hCode hVen
    vecU8EmplaceBackEh_atom_ok hStackLe hCalls
  have hPersEmp : arm64V4Arch.logic.Persistent emp := pers_emp_persistent arm64V4Arch.logic
  have hRef : FnRefinesTerm arm64V4Arch .erased emp hPersEmp
      vecU8EmplaceBackEh_l2 vecU8EmplaceBackEh_l1 :=
    L2.raise_sound_pure_term arm64V4Arch .erased emp hPersEmp
      vecU8EmplaceBackEh_l1 vecU8EmplaceBackEh_l2 {} rfl rfl rfl
  have hAlloc : vecU8EmplaceBackEh_l2.allocas = vecU8EmplaceBackEh_l1.allocas := by decide
  have hL2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines hAlloc (affine_elim ctx) hRef hL1
  have hCc : vecU8EmplaceBackEh_cc = vecU8EmplaceBack_cc := by decide
  rw [hCc, ← vecU8EmplaceBack_l2_eq_eh] at hL2
  exact hL2.forget

/-! ## 4. Shared V5 Tier-0 (`MidProg`) WP Proof -/

private theorem vecU8_growCap_bv_eq {len cap : Nat} (hle : len ≤ cap) (hcap : cap < 2 ^ 62 - 1) :
    let lenBv := BitVec.ofNat 64 len
    let capBv := BitVec.ofNat 64 cap
    let newSz := lenBv + 1#64
    let dbl := capBv <<< 1
    let maxCap := if BitVec.ult newSz dbl then dbl else newSz
    (if BitVec.ult capBv 0x3fffffffffffffff#64 then maxCap else 0x7fffffffffffffff#64) =
      BitVec.ofNat 64 (vecU8GrowCap len cap 1) := by
  unfold vecU8GrowCap
  have hcap_lt : BitVec.ult (BitVec.ofNat 64 cap) 0x3fffffffffffffff#64 = true := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
    omega
  dsimp only
  simp only [hcap_lt, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  by_cases h : len + 1 < 2 * cap
  · have hult : BitVec.ult (BitVec.ofNat 64 len + 1#64) (BitVec.ofNat 64 cap <<< 1) = true := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.toNat_shiftLeft]
      omega
    simp only [hult, ↓reduceIte, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    omega
  · have hult : BitVec.ult (BitVec.ofNat 64 len + 1#64) (BitVec.ofNat 64 cap <<< 1) = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.toNat_shiftLeft]
      omega
    simp only [hult, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

private theorem ptsToUninit_split_new_vec {newBuf : BitVec 64} {len newCap : Nat}
    (hlen : len + 1 ≤ newCap) (hcap : newCap < 2 ^ 63) :
    ptsToUninit newBuf newCap =
      (ptsToUninit newBuf len ∗
        ptsToUninit (newBuf + BitVec.ofNat 64 len) 1 ∗
        ptsToUninit (newBuf + BitVec.ofNat 64 (len + 1)) (newCap - (len + 1))) := by
  have h1 : newCap = len + (1 + (newCap - (len + 1))) := by omega
  have h2 := ptsToUninit_split newBuf len (1 + (newCap - (len + 1))) (by omega)
  have h3 := ptsToUninit_split (newBuf + BitVec.ofNat 64 len) 1 (newCap - (len + 1)) (by omega)
  have haddr : (newBuf + BitVec.ofNat 64 len) + BitVec.ofNat 64 1 =
      newBuf + BitVec.ofNat 64 (len + 1) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [← h1] at h2
  rw [h2, h3, haddr]

private theorem pack_cxxVecAtPtr_u8_grown {block : BitVec 64 → Nat → SepProp}
    {vecPtr newBuf : BitVec 64} {bs : List (BitVec 8)} {newByte : BitVec 8} {newCap : Nat}
    (hvec : vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hne : newBuf ≠ 0#64) (hbnd : newBuf.toNat + newCap < 2 ^ 63)
    (hlen : bs.length + 1 ≤ newCap) :
    (ptsToU64 vecPtr .full newBuf ∗
      ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (bs.length + 1)) ∗
      ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 newCap) ∗
      ptsTo newBuf .full bs ∗
      ptsToU8 (newBuf + BitVec.ofNat 64 bs.length) .full newByte ∗
      ptsToUninit (newBuf + BitVec.ofNat 64 (bs.length + 1)) (newCap - (bs.length + 1)) ∗
      block newBuf newCap) ⊢
      CxxVecAtPtr block 1 vecU8ElemRep vecPtr newCap newBuf (bs ++ [newByte]) := by
  have hncNe : newCap ≠ 0 := by omega
  have hlen' : (bs ++ [newByte]).length = bs.length + 1 := by simp
  have hElems : CxxElemsAt 1 vecU8ElemRep newBuf (bs ++ [newByte]) =
      (ptsTo newBuf .full bs ∗ ptsToU8 (newBuf + BitVec.ofNat 64 bs.length) .full newByte) := by
    rw [cxxElemsAt_vecU8ElemRep_eq_ptsTo newBuf (bs ++ [newByte]) (by simp; omega)]
    rw [ptsTo_append (by simp; omega)]
    rfl
  unfold CxxVecAtPtr CxxVecBufOwn
  simp only [hncNe, ↓reduceIte, Nat.one_mul, hlen', hElems]
  refine pure_sepConj_intro_left hvec ?_
  have hbufPure : bs.length + 1 ≤ newCap ∧ newBuf ≠ 0#64 ∧ newBuf.toNat + newCap < 2 ^ 63 :=
    ⟨hlen, hne, hbnd⟩
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (pure_sepConj_intro_left hbufPure (Entails.refl _)))))
  sep_perm

private theorem reclaim_old_vec_buf {bufPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (hle : bs.length ≤ cap) :
    (ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit bufPtr cap :=
  ProofLib.V4.Tactics.bupd_reclaim_merge
    (ProofLib.V4.Tactics.bupd_reclaim_ptsTo bufPtr bs)
    (ProofLib.V4.Tactics.bupd_reclaim_uninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length))
    rfl (by omega)

private theorem wp_vecU8EmplaceBack
    {onExit : ProcessOutcome → Prop}
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal a0 : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (ext : Arm64EnvCtx)
    (hExtNew : ext.calls 0 1 (vecU8AllocV4Spec block allocPre allocMid (vecU8GrowCap bs.length cap 1)))
    (hExtMemcpy : ext.calls 1 2 (vecU8MemcpyV4Spec bs))
    (hExtDel : cap ≠ 0 → ext.calls 2 3 (vecU8FreeV4Spec block allocMid allocPost bufPtr cap))
    (hcap0 : cap = 0 → (allocMid ⊢ allocPost)) :
    (⌜cap < 2 ^ 62 - 1⌝ ∗
      ptsToU64 a0 .full outEndPtr ∗
      ptsToU64 (a0 + 8#64) .full valPtr ∗
      ptsToU64 (a0 + 16#64) .full vecPtr ∗
      ptsToU64 outEndPtr .full oldEndVal ∗
      ptsToU8 valPtr dqVal newByte ∗
      CxxVecAtPtr block 1 vecU8ElemRep vecPtr cap bufPtr bs ∗
      allocPre) ⊢
      wpProgCall arm64V4Arch .erased vecU8SlowProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
        3 0 [.int .w64 a0]
        (fun rets =>
          matchGprList 1 [.int .w64 a0] fun _ =>
            matchGprList 0 rets fun _ =>
              ∃ₛ newBuf : BitVec 64,
                ptsToU64 a0 .full outEndPtr ∗
                ptsToU64 (a0 + 8#64) .full valPtr ∗
                ptsToU64 (a0 + 16#64) .full vecPtr ∗
                ptsToU64 outEndPtr .full (newBuf + BitVec.ofNat 64 (bs.length + 1)) ∗
                ptsToU8 valPtr dqVal newByte ∗
                CxxVecAtPtr block 1 vecU8ElemRep vecPtr (vecU8GrowCap bs.length cap 1) newBuf
                  (bs ++ [newByte]) ∗
                allocPost) := by
  refine pure_sepConj_elim_left fun hcapLt => ?_
  let newCap := vecU8GrowCap bs.length cap 1
  have hnewCapPos : 1 ≤ newCap := vecU8GrowCap_pos (Nat.le_refl 1)
  let oldTail : SepProp :=
    if cap = 0 then emp
    else ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
  have hunpack :
      CxxVecAtPtr block 1 vecU8ElemRep vecPtr cap bufPtr bs ⊢
        ⌜(vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64) ∧
          bs.length ≤ cap ∧
          (bufPtr = 0#64 ↔ cap = 0) ∧
          bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 vecPtr .full bufPtr ∗
        ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 cap) ∗
        ptsTo bufPtr .full bs ∗
        oldTail := by
    unfold CxxVecAtPtr CxxVecBufOwn oldTail
    refine pure_sepConj_elim_left fun hvec => ?_
    by_cases hcapZero : cap = 0
    · subst hcapZero
      simp only [↓reduceIte, Nat.one_mul, BitVec.add_zero]
      refine Entails.trans (show _ ⊢
          ⌜bs = [] ∧ bufPtr = 0#64⌝ ∗
          ptsToU64 vecPtr .full bufPtr ∗
          ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (vecPtr + 16#64) .full bufPtr by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hbsNil, hbufZero⟩ => ?_
      subst hbsNil hbufZero
      refine pure_sepConj_intro_left
        ⟨hvec, Nat.le_refl 0, ⟨fun _ => trivial, fun _ => rfl⟩, by simp⟩ ?_
      simp only [ptsTo_nil, sepConj_emp]
      exact Entails.refl _
    · simp only [hcapZero, ↓reduceIte, Nat.one_mul]
      refine Entails.trans (show _ ⊢
          ⌜bs.length ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap < 2 ^ 63⌝ ∗
          ptsToU64 vecPtr .full bufPtr ∗
          ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 cap) ∗
          CxxElemsAt 1 vecU8ElemRep bufPtr bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block bufPtr cap by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hle, hne, hbnd⟩ => ?_
      rw [cxxElemsAt_vecU8ElemRep_eq_ptsTo bufPtr bs (by omega)]
      exact pure_sepConj_intro_left
        ⟨hvec, hle, ⟨fun h => absurd h hne, False.elim⟩, by omega⟩
        (by sep_perm)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hunpack)))))) ?_
  refine Entails.trans (show _ ⊢
      ⌜(vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64) ∧
        bs.length ≤ cap ∧ (bufPtr = 0#64 ↔ cap = 0) ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsToU64 a0 .full outEndPtr ∗
      ptsToU64 (a0 + 8#64) .full valPtr ∗
      ptsToU64 (a0 + 16#64) .full vecPtr ∗
      ptsToU64 outEndPtr .full oldEndVal ∗
      ptsToU8 valPtr dqVal newByte ∗
      ptsToU64 vecPtr .full bufPtr ∗
      ptsToU64 (vecPtr + 8#64) .full (bufPtr + BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (vecPtr + 16#64) .full (bufPtr + BitVec.ofNat 64 cap) ∗
      ptsTo bufPtr .full bs ∗
      oldTail ∗
      allocPre by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hvec, hle, hbufZeroIff, hbufBnd⟩ => ?_
  have hnewCapLt : newCap < 2 ^ 63 := vecU8GrowCap_lt_2p63 hcapLt (by omega)
  have hnewCapGe : bs.length + 1 ≤ newCap := vecU8GrowCap_ge_len_add bs.length cap 1
  have hSubLen : (bufPtr + BitVec.ofNat 64 bs.length) - bufPtr = BitVec.ofNat 64 bs.length := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
  have hSubCap : (bufPtr + BitVec.ofNat 64 cap) - bufPtr = BitVec.ofNat 64 cap := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
  have hNoOvfl : BitVec.slt (BitVec.ofNat 64 bs.length + 1#64) 0#64 = false := by
    rw [BitVec.slt_eq_decide]
    simp only [decide_eq_false_iff_not, BitVec.toInt_zero]
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    split <;> omega
  prog_inline
  intro ab _
  prog_steps_block
  rw [hSubLen]
  prog_branch_false
  prog_steps_block
  rw [hSubCap]
  have hGrowEq := vecU8_growCap_bv_eq hle hcapLt
  dsimp only at hGrowEq
  have hNewCapNe : BitVec.ofNat 64 newCap ≠ 0#64 := by
    intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at ht
    omega
  rw [hGrowEq]
  split
  · next h => exact absurd (beq_iff_eq.mp h) hNewCapNe
  prog_steps_block
  prog_ext_call! hExtNew => newBuf
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hNewNe, hNewBnd⟩ => ?_
  rw [ptsToUninit_split_new_vec (newBuf := newBuf) hnewCapGe hnewCapLt]
  prog_steps_block; prog_steps_block
  change (ptsToU8 (newBuf + BitVec.ofNat 64 bs.length) .full newByte ∗ _) ⊢ _
  prog_ext_call! hExtMemcpy => _rMemcpy
  · exact ⟨by simp [BitVec.toNat_ofNat]; omega,
      by simp [BitVec.toNat_ofNat]; omega,
      by simp [BitVec.toNat_ofNat]; omega⟩
  prog_steps_block
  have hNewEnd : (newBuf + BitVec.ofNat 64 bs.length) + 1#64 =
      newBuf + BitVec.ofNat 64 (bs.length + 1) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [hNewEnd]
  by_cases hcapZero : cap = 0
  · have hbufEq : bufPtr = 0#64 := hbufZeroIff.mpr hcapZero
    simp only [hbufEq, beq_self_eq_true, ↓reduceIte]
    prog_steps_block
    dsimp only [matchGprList]
    refine Entails.trans ?_ (sepExists_intro _ newBuf)
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono (pack_cxxVecAtPtr_u8_grown hvec hNewNe hNewBnd hnewCapGe)
          (hcap0 hcapZero)))))))
    sep_perm
  · have hbufNe : bufPtr ≠ 0#64 := fun h => hcapZero (hbufZeroIff.mp h)
    have hbufBeq : (bufPtr == 0#64) = false := beq_false_of_ne hbufNe
    simp only [hbufBeq, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    dsimp only [oldTail]
    simp only [hcapZero, ↓reduceIte]
    have hRec := reclaim_old_vec_buf (bufPtr := bufPtr) (bs := bs) (cap := cap) hle
    refine wpProgOps_call_ext_gpr0_bupd (P := vecU8SlowProg) (ext := ext)
      (sym := 2) (cc := 3) (nArgs := 2) (xs := [bufPtr, BitVec.ofNat 64 cap])
      (F := ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (vecU8GrowCap bs.length cap 1)) ∗
        ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (bs.length + 1)) ∗
        ptsToU64 vecPtr .full newBuf ∗
        ptsTo newBuf .full bs ∗
        ptsToU8 (newBuf + BitVec.ofNat 64 bs.length) .full newByte ∗
        ptsToUninit (newBuf + BitVec.ofNat 64 (bs.length + 1)) (newCap - (bs.length + 1)) ∗
        block newBuf (vecU8GrowCap bs.length cap 1) ∗
        ptsToU64 a0 .full outEndPtr ∗
        ptsToU64 (a0 + 8#64) .full valPtr ∗
        ptsToU64 (a0 + 16#64) .full vecPtr ∗
        ptsToU64 outEndPtr .full oldEndVal ∗
        ptsToU8 valPtr dqVal newByte)
      rfl (hExtDel hcapZero) rfl rfl ?_ ?_
    · refine Entails.trans (show _ ⊢
          (ptsTo bufPtr .full bs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗
          (block bufPtr cap ∗ allocMid ∗
            ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (vecU8GrowCap bs.length cap 1)) ∗
            ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (bs.length + 1)) ∗
            ptsToU64 vecPtr .full newBuf ∗
            ptsTo newBuf .full bs ∗
            ptsToU8 (newBuf + BitVec.ofNat 64 bs.length) .full newByte ∗
            ptsToUninit (newBuf + BitVec.ofNat 64 (bs.length + 1)) (newCap - (bs.length + 1)) ∗
            block newBuf (vecU8GrowCap bs.length cap 1) ∗
            ptsToU64 a0 .full outEndPtr ∗
            ptsToU64 (a0 + 8#64) .full valPtr ∗
            ptsToU64 (a0 + 16#64) .full vecPtr ∗
            ptsToU64 outEndPtr .full oldEndVal ∗
            ptsToU8 valPtr dqVal newByte) by
        change (ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (vecU8GrowCap bs.length cap 1)) ∗
          ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (bs.length + 1)) ∗
          ptsToU64 vecPtr .full newBuf ∗ _) ⊢ _
        sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ hRec) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hbufNe⟩ (Entails.refl _)))
      sep_perm
    · prog_steps_block
      dsimp only [matchGprList]
      refine Entails.trans ?_ (sepExists_intro _ newBuf)
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ (pack_cxxVecAtPtr_u8_grown hvec hNewNe hNewBnd hnewCapGe)))))))
      sep_perm

/-! ## 5. Shared Machine-Level Export Core -/

private theorem vecU8Slow_abi_ok_core
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {entryAddr : BitVec 64}
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (newStack memcpyStack delStack : Nat)
    (hLowerFn : ∀ (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat)
        (calleeStack : Arm64AtomCalleeDesc → Nat),
      (∀ d ∈ vecU8EmplaceBack_hints.callees, calleeStack d ≤ maxCalleeStack) →
      (∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
          (sig : CallSig) (spec : V4CallSpec SepProp),
        desc ∈ vecU8EmplaceBack_hints.callees →
        vecU8EmplaceBack_ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
        envCtx.calls desc.sym desc.ccId spec →
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig spec))) →
      Arm64AbiLowerSoundTermNoTpidr onExit entryAddr
        ctx envCtx vecU8EmplaceBack_cc (80 + maxCalleeStack) .sysv vecU8EmplaceBack_l2)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecU8AllocSpec block allocPre allocMid (vecU8GrowCap bs.length cap 1) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecU8FreeSpec block allocMid allocPost bufPtr cap delStack))
    (hcap0 : cap = 0 → (allocMid ⊢ allocPost)) :
    AbiCallOk onExit entryAddr ctx
      (vecU8EmplaceBackSlowSpec block allocPre allocPost vecPtr outEndPtr valPtr bufPtr oldEndVal
        dqVal newByte cap bs (vecU8EmplaceBackSlowStackNeed newStack memcpyStack delStack)) := by
  let maxCS := max newStack (max memcpyStack delStack)
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then newStack
    else if s == 1 then memcpyStack
    else if s == 2 then delStack
    else 80 + maxCS
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d => stackOf d.sym
  have hStackLe : ∀ d ∈ vecU8EmplaceBack_hints.callees, calleeStack d ≤ maxCS := by
    intro d hd
    have hMem : d.sym = 0 ∨ d.sym = 1 ∨ d.sym = 2 := by
      have hAll : vecU8EmplaceBack_hints.callees.all
          (fun x => x.sym == 0 || x.sym == 1 || x.sym == 2) = true := by decide
      have hx := List.all_eq_true.mp hAll d hd
      simp only [Bool.or_eq_true, beq_iff_eq] at hx
      rcases hx with (h0 | h1) | h2
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    rcases hMem with h0 | h1 | h2
    · simp only [calleeStack, stackOf, h0, beq_self_eq_true, ↓reduceIte]; exact Nat.le_max_left _ _
    · simp only [calleeStack, stackOf, h1]
      change memcpyStack ≤ max newStack (max memcpyStack delStack)
      exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    · simp only [calleeStack, stackOf, h2]
      change delStack ≤ max newStack (max memcpyStack delStack)
      exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hSig0 : callConvToCallSig? (aapcs64CallConv 1 0 0 0 false) (stackOf 3) .sysv =
      some (.c 1 0 (80 + maxCS) .sysv) := rfl
  have hExtBase : Arm64ExtSound onExit ctx
      (vecU8SlowEnvBase pl entryAddr block allocPre allocMid (vecU8GrowCap bs.length cap 1) bs)
      stackOf .sysv := by
    refine arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr
        (arm64ExtSound_empty (vecU8SlowSymAddr pl entryAddr) vecU8EmplaceBack_ccTable stackOf)
        vecU8EmplaceBack_cc1 (Nat.le_refl _)
        (fun rb => Entails.refl _) (fun _ _ => Entails.refl _) hnew)
      vecU8EmplaceBack_cc2 (Nat.le_refl _)
      (fun rb => by
        dsimp only [vecU8MemcpySpec, memcpyUninitSpec, aapcs64GprVals]
        refine pure_sepConj_elim_left fun ⟨hlen, hb0, hb1⟩ => ?_
        refine pure_sepConj_intro_left ⟨hlen, hb0, hb1⟩ ?_
        rw [← hlen]
        exact Entails.refl _)
      (fun _ _ => Entails.refl _)
      hmemcpy
  have hMkLower : ∀ (ext : Arm64EnvCtx),
      ext.symAddr = vecU8SlowSymAddr pl entryAddr →
      ext.callConvs = vecU8EmplaceBack_ccTable →
      ∀ (envCtx : Arm64EnvCtx),
        envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
        envCtx.callConvs = ext.callConvs →
        (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
            (sp : V4CallSpec SepProp),
          ext.callConvs.lookup cId = some c →
          callConvToCallSig? c (stackOf s) .sysv = some sig' →
          envCtx.calls s cId sp →
          ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
        Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 3) ctx envCtx
          (aapcs64CallConv 1 0 0 0 false) (stackOf 3) .sysv vecU8EmplaceBack_l2 := by
    intro ext hSym hCcT envCtx _ _ _ hEnvCalls
    have hLo := hLowerFn envCtx maxCS calleeStack hStackLe (by
      intro desc calleeCc sig spec hMem hLk hSig hCall
      have hDesc : (desc.sym = 0 ∧ desc.target = .sym "_Znwm" false ∧ desc.addend = 0 ∧ desc.flavor = .sysv) ∨
          (desc.sym = 1 ∧ desc.target = .sym "memcpy" false ∧ desc.addend = 0 ∧ desc.flavor = .sysv) ∨
          (desc.sym = 2 ∧ desc.target = .sym "_ZdlPvm" false ∧ desc.addend = 0 ∧ desc.flavor = .sysv) := by
        have hAll : vecU8EmplaceBack_hints.callees.all (fun d =>
            (d.sym == 0 && d.target == .sym "_Znwm" false && d.addend == 0 && decide (d.flavor = .sysv)) ||
            (d.sym == 1 && d.target == .sym "memcpy" false && d.addend == 0 && decide (d.flavor = .sysv)) ||
            (d.sym == 2 && d.target == .sym "_ZdlPvm" false && d.addend == 0 && decide (d.flavor = .sysv))) = true := by
          decide
        have hx := List.all_eq_true.mp hAll desc hMem
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
        rcases hx with (⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        · exact Or.inl ⟨h1, h2, h3, h4⟩
        · exact Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, h3, h4⟩)
      rcases hDesc with ⟨hs, ht, ha, hf⟩ | ⟨hs, ht, ha, hf⟩ | ⟨hs, ht, ha, hf⟩
      · rw [hf] at hSig
        have hSpec := hEnvCalls desc.sym desc.ccId calleeCc sig spec (hCcT ▸ hLk) hSig hCall
        rw [ht, ha]
        refine ⟨rfl, ?_⟩
        simpa [hSym, hs, vecU8SlowSymAddr, LinkPlacement.resolveTarget] using hSpec
      · rw [hf] at hSig
        have hSpec := hEnvCalls desc.sym desc.ccId calleeCc sig spec (hCcT ▸ hLk) hSig hCall
        rw [ht, ha]
        refine ⟨rfl, ?_⟩
        simpa [hSym, hs, vecU8SlowSymAddr, LinkPlacement.resolveTarget] using hSpec
      · rw [hf] at hSig
        have hSpec := hEnvCalls desc.sym desc.ccId calleeCc sig spec (hCcT ▸ hLk) hSig hCall
        rw [ht, ha]
        refine ⟨rfl, ?_⟩
        simpa [hSym, hs, vecU8SlowSymAddr, LinkPlacement.resolveTarget] using hSpec)
    have hCcEq : vecU8EmplaceBack_cc = aapcs64CallConv 1 0 0 0 false := by decide
    have hSnEq : 80 + maxCS = stackOf 3 := rfl
    simpa [hSym, vecU8SlowSymAddr, hCcEq, hSnEq] using hLo
  have hRun : ∀ (ext : Arm64EnvCtx),
      ext.symAddr = vecU8SlowSymAddr pl entryAddr →
      ext.callConvs = vecU8EmplaceBack_ccTable →
      Arm64ExtSound onExit ctx ext stackOf .sysv →
      ext.calls 0 1 (vecU8AllocV4Spec block allocPre allocMid (vecU8GrowCap bs.length cap 1)) →
      ext.calls 1 2 (vecU8MemcpyV4Spec bs) →
      (cap ≠ 0 → ext.calls 2 3 (vecU8FreeV4Spec block allocMid allocPost bufPtr cap)) →
      AbiCallOk onExit entryAddr ctx
        (vecU8EmplaceBackSlowSpec block allocPre allocPost vecPtr outEndPtr valPtr bufPtr oldEndVal
          dqVal newByte cap bs (vecU8EmplaceBackSlowStackNeed newStack memcpyStack delStack)) := by
    intro ext hSym hCcT hExt hENew hEMem hEDel
    have hOk := abiCallOk_of_singleMidFn_noTpidr
      (sym := 3) (ccId := 0) (fn := vecU8EmplaceBack_l2)
      (spec := vecU8SlowV4Spec block allocPre allocPost vecPtr outEndPtr valPtr bufPtr oldEndVal
        dqVal newByte cap bs)
      hExt (hCcT ▸ vecU8EmplaceBack_cc0) hSig0 (hMkLower ext hSym hCcT) (by
        intro args
        dsimp only [vecU8SlowV4Spec, mkV4GprSpec]
        rcases args with _ | ⟨v0, _ | _⟩
        · exact pure_elim False.elim
        · cases v0 with
          | int w a0 =>
              cases w with
              | w64 =>
                  have hWp := wp_vecU8EmplaceBack (onExit := onExit) block allocPre allocMid allocPost
                    vecPtr outEndPtr valPtr bufPtr oldEndVal a0 dqVal newByte cap bs ext
                    hENew hEMem hEDel hcap0
                  simpa only [matchGprList, vecU8SlowProg] using hWp
              | _ => exact pure_elim False.elim
          | _ => exact pure_elim False.elim
        · cases v0 with
          | int w _ => cases w <;> exact pure_elim False.elim
          | _ => exact pure_elim False.elim)
    have hEntry : ext.symAddr 3 = entryAddr := by rw [hSym]; rfl
    rw [hEntry] at hOk
    exact AbiCallOk.conseq
      (spec := V4CallSpec.toAbiSpec (aapcs64CallConv 1 0 0 0 false) (stackOf 3)
        (vecU8SlowV4Spec block allocPre allocPost vecPtr outEndPtr valPtr bufPtr oldEndVal
          dqVal newByte cap bs))
      (spec' := vecU8EmplaceBackSlowSpec block allocPre allocPost vecPtr outEndPtr valPtr bufPtr oldEndVal
        dqVal newByte cap bs (vecU8EmplaceBackSlowStackNeed newStack memcpyStack delStack))
      (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hOk
  by_cases hcapZero : cap = 0
  · refine hRun (vecU8SlowEnvBase pl entryAddr block allocPre allocMid (vecU8GrowCap bs.length cap 1) bs)
      rfl rfl hExtBase
      (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_self _ _ _ _))
      (Arm64EnvCtx.withCall_self _ _ _ _)
      (fun h => absurd hcapZero h)
  · have hExtFull : Arm64ExtSound onExit ctx
        (vecU8SlowEnvFull pl entryAddr block allocPre allocMid allocPost
          (vecU8GrowCap bs.length cap 1) bs bufPtr cap)
        stackOf .sysv :=
      arm64ExtSound_withCall_abiCallOk_gpr hExtBase vecU8EmplaceBack_cc3 (Nat.le_refl _)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hdel hcapZero)
    refine hRun
      (vecU8SlowEnvFull pl entryAddr block allocPre allocMid allocPost
        (vecU8GrowCap bs.length cap 1) bs bufPtr cap)
      rfl rfl hExtFull
      (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_self _ _ _ _)))
      (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_self _ _ _ _))
      (fun _ => Arm64EnvCtx.withCall_self _ _ _ _)

private theorem vecU8Slow_abi_ok_with_liveVeneers
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecU8EmplaceBackAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (newStack memcpyStack delStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ AtomLiveVeneersLoaded vecU8EmplaceBackCanonAtom vecU8EmplaceBack_hints
      (pullPlacement0 pl (vectorIdMap1 canonVecU8EmplaceBackId real.id) (vecU8SymMap throwLenSym)))
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecU8AllocSpec block allocPre allocMid (vecU8GrowCap bs.length cap 1) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecU8FreeSpec block allocMid allocPost bufPtr cap delStack))
    (hcap0 : cap = 0 → (allocMid ⊢ allocPost)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecU8EmplaceBackSlowSpec block allocPre allocPost vecPtr outEndPtr valPtr bufPtr oldEndVal
        dqVal newByte cap bs (vecU8EmplaceBackSlowStackNeed newStack memcpyStack delStack)) := by
  let idMap := vectorIdMap1 canonVecU8EmplaceBackId real.id
  let symMap := vecU8SymMap throwLenSym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded vecU8EmplaceBackCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_vecU8EmplaceBack_match hMatch)
  have hAtomAddr : pl'.atomAddr vecU8EmplaceBackCanonAtom.id = pl.atomAddr real.id := by
    simp [pl', idMap, vectorIdMap1, vecU8EmplaceBackCanonAtom, canonVecU8EmplaceBackId]
  have hSymNew : pl'.symAddr "_Znwm" = pl.symAddr "_Znwm" := by
    simp [pl', symMap, vecU8SymMap, vecU8ThrowLengthErrorSym]
  have hSymMemcpy : pl'.symAddr "memcpy" = pl.symAddr "memcpy" := by
    simp [pl', symMap, vecU8SymMap, vecU8ThrowLengthErrorSym]
  have hSymDel : pl'.symAddr "_ZdlPvm" = pl.symAddr "_ZdlPvm" := by
    simp [pl', symMap, vecU8SymMap, vecU8ThrowLengthErrorSym]
  rw [← hAtomAddr]
  exact vecU8Slow_abi_ok_core (pl := pl') (entryAddr := pl'.atomAddr vecU8EmplaceBackCanonAtom.id)
    block allocPre allocMid allocPost vecPtr outEndPtr valPtr bufPtr oldEndVal
    dqVal newByte cap bs newStack memcpyStack delStack
    (fun envCtx maxCS cStack hSL hC =>
      vecU8Slow_lower_l2_liveVeneers envCtx maxCS cStack hCode' hven hSL hC)
    (hSymNew ▸ hnew) (hSymMemcpy ▸ hmemcpy) (fun h => hSymDel ▸ hdel h) hcap0

private theorem vecU8SlowEh_abi_ok_with_liveVeneers
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    (hMatch : isVecU8EmplaceBackEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (newStack memcpyStack delStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ AtomLiveVeneersLoaded vecU8EmplaceBackEhCanonAtom vecU8EmplaceBackEh_hints
      (pullPlacement0 pl (vectorIdMap1 canonVecU8EmplaceBackEhId real.id) (vecU8SymMap throwLenSym)))
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecU8AllocSpec block allocPre allocMid (vecU8GrowCap bs.length cap 1) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecU8FreeSpec block allocMid allocPost bufPtr cap delStack))
    (hcap0 : cap = 0 → (allocMid ⊢ allocPost)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecU8EmplaceBackSlowSpec block allocPre allocPost vecPtr outEndPtr valPtr bufPtr oldEndVal
        dqVal newByte cap bs (vecU8EmplaceBackSlowStackNeed newStack memcpyStack delStack)) := by
  let idMap := vectorIdMap1 canonVecU8EmplaceBackEhId real.id
  let symMap := vecU8SymMap throwLenSym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded vecU8EmplaceBackEhCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_vecU8EmplaceBackEh_match hMatch)
  have hAtomAddr : pl'.atomAddr vecU8EmplaceBackEhCanonAtom.id = pl.atomAddr real.id := by
    simp [pl', idMap, vectorIdMap1, vecU8EmplaceBackEhCanonAtom, canonVecU8EmplaceBackEhId]
  have hSymNew : pl'.symAddr "_Znwm" = pl.symAddr "_Znwm" := by
    simp [pl', symMap, vecU8SymMap, vecU8ThrowLengthErrorSym]
  have hSymMemcpy : pl'.symAddr "memcpy" = pl.symAddr "memcpy" := by
    simp [pl', symMap, vecU8SymMap, vecU8ThrowLengthErrorSym]
  have hSymDel : pl'.symAddr "_ZdlPvm" = pl.symAddr "_ZdlPvm" := by
    simp [pl', symMap, vecU8SymMap, vecU8ThrowLengthErrorSym]
  have hCalleesEq : vecU8EmplaceBack_hints.callees = vecU8EmplaceBackEh_hints.callees := by decide
  rw [← hAtomAddr]
  exact vecU8Slow_abi_ok_core (pl := pl') (entryAddr := pl'.atomAddr vecU8EmplaceBackEhCanonAtom.id)
    block allocPre allocMid allocPost vecPtr outEndPtr valPtr bufPtr oldEndVal
    dqVal newByte cap bs newStack memcpyStack delStack
    (fun envCtx maxCS cStack hSL hC =>
      vecU8SlowEh_lower_l2_liveVeneers envCtx maxCS cStack hCode' hven
        (fun d hd => hSL d (hCalleesEq ▸ hd))
        (fun desc calleeCc sig spec hMem hLk hSig hCall =>
          hC desc calleeCc sig spec (hCalleesEq ▸ hMem)
            (vecU8EmplaceBack_ccTable_eq_eh ▸ hLk) hSig hCall))
    (hSymNew ▸ hnew) (hSymMemcpy ▸ hmemcpy) (fun h => hSymDel ▸ hdel h) hcap0

end VerifiedLibraries.Libcxx.Vector

public section

namespace VerifiedLibraries.Libcxx.Vector

open Arm64 AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Libcxx
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.MuslRust

/-! ## 6. Public Allocator-Parametric Exports (`-fno-exceptions` & `-fexceptions`) -/

/-- Placement-generic, allocator-parametric `AbiCallOk` contract for any byte-matched
    `-fno-exceptions` LLVM 22 `std::__1::vector<uint8_t>::emplace_back` slow-path lambda,
    requiring only that the 3 live call sites (`0x60`, `0x8c`, `0xa4`) have no linker veneer
    (the dead `__throw_length_error` site `0xc8` is unconstrained). -/
theorem libcxx_vecU8_emplace_back_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := vecU8ThrowLengthErrorSym)
    (hMatch : isVecU8EmplaceBackAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (newStack memcpyStack delStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven_new : pl.veneerAt real.id 0x60 = none)
    (hven_memcpy : pl.veneerAt real.id 0x8c = none)
    (hven_del : pl.veneerAt real.id 0xa4 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecU8AllocSpec block allocPre allocMid (vecU8GrowCap bs.length cap 1) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecU8FreeSpec block allocMid allocPost bufPtr cap delStack))
    (hcap0 : cap = 0 → (allocMid ⊢ allocPost)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecU8EmplaceBackSlowSpec block allocPre allocPost vecPtr outEndPtr valPtr bufPtr oldEndVal
        dqVal newByte cap bs (vecU8EmplaceBackSlowStackNeed newStack memcpyStack delStack)) := by
  have hven := vecU8Slow_liveVeneers_of_none (ctx := ctx)
    (pl := pullPlacement0 pl (vectorIdMap1 canonVecU8EmplaceBackId real.id) (vecU8SymMap throwLenSym))
    (by simpa [vectorIdMap1, vecU8EmplaceBackCanonAtom, canonVecU8EmplaceBackId] using hven_new)
    (by simpa [vectorIdMap1, vecU8EmplaceBackCanonAtom, canonVecU8EmplaceBackId] using hven_memcpy)
    (by simpa [vectorIdMap1, vecU8EmplaceBackCanonAtom, canonVecU8EmplaceBackId] using hven_del)
  exact vecU8Slow_abi_ok_with_liveVeneers hMatch block allocPre allocMid allocPost
    vecPtr outEndPtr valPtr bufPtr oldEndVal dqVal newByte cap bs
    newStack memcpyStack delStack hcode hven hnew hmemcpy hdel hcap0

/-- Placement-generic, allocator-parametric `FnSpecAt` contract for any byte-matched
    `-fno-exceptions` LLVM 22 `std::__1::vector<uint8_t>::emplace_back` slow-path lambda
    (live-veneer-free form). -/
theorem libcxx_vecU8_emplace_back_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := vecU8ThrowLengthErrorSym)
    (hMatch : isVecU8EmplaceBackAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (newStack memcpyStack delStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven_new : pl.veneerAt real.id 0x60 = none)
    (hven_memcpy : pl.veneerAt real.id 0x8c = none)
    (hven_del : pl.veneerAt real.id 0xa4 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecU8AllocSpec block allocPre allocMid (vecU8GrowCap bs.length cap 1) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecU8FreeSpec block allocMid allocPost bufPtr cap delStack))
    (hcap0 : cap = 0 → (allocMid ⊢ allocPost)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (CallSpec.ofAbiSpec
        (.c 1 0 (vecU8EmplaceBackSlowStackNeed newStack memcpyStack delStack))
        (vecU8EmplaceBackSlowSpec block allocPre allocPost vecPtr outEndPtr valPtr bufPtr oldEndVal
          dqVal newByte cap bs (vecU8EmplaceBackSlowStackNeed newStack memcpyStack delStack))) :=
  fnSpecAt_of_abiCallOk_c 1 0
    (libcxx_vecU8_emplace_back_abi_ok throwLenSym hMatch block allocPre allocMid allocPost
      vecPtr outEndPtr valPtr bufPtr oldEndVal dqVal newByte cap bs
      newStack memcpyStack delStack hcode hven_new hven_memcpy hven_del hnew hmemcpy hdel hcap0)

/-- `AtomVeneersLoaded` convenience wrapper for `-fno-exceptions`
    `std::__1::vector<uint8_t>::emplace_back` slow-path lambda (`AbiCallOk`). -/
theorem libcxx_vecU8_emplace_back_veneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := vecU8ThrowLengthErrorSym)
    (hMatch : isVecU8EmplaceBackAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (newStack memcpyStack delStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecU8AllocSpec block allocPre allocMid (vecU8GrowCap bs.length cap 1) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecU8FreeSpec block allocMid allocPost bufPtr cap delStack))
    (hcap0 : cap = 0 → (allocMid ⊢ allocPost)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecU8EmplaceBackSlowSpec block allocPre allocPost vecPtr outEndPtr valPtr bufPtr oldEndVal
        dqVal newByte cap bs (vecU8EmplaceBackSlowStackNeed newStack memcpyStack delStack)) :=
  vecU8Slow_abi_ok_with_liveVeneers hMatch block allocPre allocMid allocPost
    vecPtr outEndPtr valPtr bufPtr oldEndVal dqVal newByte cap bs
    newStack memcpyStack delStack hcode
    (Entails.trans (Entails.trans hven (atomVeneersLoaded_of_vecU8EmplaceBack_match hMatch))
      ProofLib.Arm64.V4.atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel hcap0

/-- `AtomVeneersLoaded` convenience wrapper for `-fno-exceptions`
    `std::__1::vector<uint8_t>::emplace_back` slow-path lambda (`FnSpecAt`). -/
theorem libcxx_vecU8_emplace_back_veneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := vecU8ThrowLengthErrorSym)
    (hMatch : isVecU8EmplaceBackAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (newStack memcpyStack delStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecU8AllocSpec block allocPre allocMid (vecU8GrowCap bs.length cap 1) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecU8FreeSpec block allocMid allocPost bufPtr cap delStack))
    (hcap0 : cap = 0 → (allocMid ⊢ allocPost)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (CallSpec.ofAbiSpec
        (.c 1 0 (vecU8EmplaceBackSlowStackNeed newStack memcpyStack delStack))
        (vecU8EmplaceBackSlowSpec block allocPre allocPost vecPtr outEndPtr valPtr bufPtr oldEndVal
          dqVal newByte cap bs (vecU8EmplaceBackSlowStackNeed newStack memcpyStack delStack))) :=
  fnSpecAt_of_abiCallOk_c 1 0
    (libcxx_vecU8_emplace_back_veneers_abi_ok throwLenSym hMatch block allocPre allocMid allocPost
      vecPtr outEndPtr valPtr bufPtr oldEndVal dqVal newByte cap bs
      newStack memcpyStack delStack hcode hven hnew hmemcpy hdel hcap0)

/-- Placement-generic, allocator-parametric `AbiCallOk` contract for any byte-matched
    `-fexceptions` LLVM 22 `std::__1::vector<uint8_t>::emplace_back` slow-path lambda,
    requiring only that the 3 live call sites (`0x60`, `0x8c`, `0xa4`) have no linker veneer. -/
theorem libcxx_vecU8_emplace_back_eh_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := vecU8ThrowLengthErrorSym)
    (hMatch : isVecU8EmplaceBackEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (newStack memcpyStack delStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven_new : pl.veneerAt real.id 0x60 = none)
    (hven_memcpy : pl.veneerAt real.id 0x8c = none)
    (hven_del : pl.veneerAt real.id 0xa4 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecU8AllocSpec block allocPre allocMid (vecU8GrowCap bs.length cap 1) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecU8FreeSpec block allocMid allocPost bufPtr cap delStack))
    (hcap0 : cap = 0 → (allocMid ⊢ allocPost)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecU8EmplaceBackSlowSpec block allocPre allocPost vecPtr outEndPtr valPtr bufPtr oldEndVal
        dqVal newByte cap bs (vecU8EmplaceBackSlowStackNeed newStack memcpyStack delStack)) := by
  have hven := vecU8SlowEh_liveVeneers_of_none (ctx := ctx)
    (pl := pullPlacement0 pl (vectorIdMap1 canonVecU8EmplaceBackEhId real.id) (vecU8SymMap throwLenSym))
    (by simpa [vectorIdMap1, vecU8EmplaceBackEhCanonAtom, canonVecU8EmplaceBackEhId] using hven_new)
    (by simpa [vectorIdMap1, vecU8EmplaceBackEhCanonAtom, canonVecU8EmplaceBackEhId] using hven_memcpy)
    (by simpa [vectorIdMap1, vecU8EmplaceBackEhCanonAtom, canonVecU8EmplaceBackEhId] using hven_del)
  exact vecU8SlowEh_abi_ok_with_liveVeneers hMatch block allocPre allocMid allocPost
    vecPtr outEndPtr valPtr bufPtr oldEndVal dqVal newByte cap bs
    newStack memcpyStack delStack hcode hven hnew hmemcpy hdel hcap0

/-- Placement-generic, allocator-parametric `FnSpecAt` contract for any byte-matched
    `-fexceptions` LLVM 22 `std::__1::vector<uint8_t>::emplace_back` slow-path lambda
    (live-veneer-free form). -/
theorem libcxx_vecU8_emplace_back_eh_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := vecU8ThrowLengthErrorSym)
    (hMatch : isVecU8EmplaceBackEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (newStack memcpyStack delStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven_new : pl.veneerAt real.id 0x60 = none)
    (hven_memcpy : pl.veneerAt real.id 0x8c = none)
    (hven_del : pl.veneerAt real.id 0xa4 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecU8AllocSpec block allocPre allocMid (vecU8GrowCap bs.length cap 1) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecU8FreeSpec block allocMid allocPost bufPtr cap delStack))
    (hcap0 : cap = 0 → (allocMid ⊢ allocPost)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (CallSpec.ofAbiSpec
        (.c 1 0 (vecU8EmplaceBackSlowStackNeed newStack memcpyStack delStack))
        (vecU8EmplaceBackSlowSpec block allocPre allocPost vecPtr outEndPtr valPtr bufPtr oldEndVal
          dqVal newByte cap bs (vecU8EmplaceBackSlowStackNeed newStack memcpyStack delStack))) :=
  fnSpecAt_of_abiCallOk_c 1 0
    (libcxx_vecU8_emplace_back_eh_abi_ok throwLenSym hMatch block allocPre allocMid allocPost
      vecPtr outEndPtr valPtr bufPtr oldEndVal dqVal newByte cap bs
      newStack memcpyStack delStack hcode hven_new hven_memcpy hven_del hnew hmemcpy hdel hcap0)

/-- `AtomVeneersLoaded` convenience wrapper for `-fexceptions`
    `std::__1::vector<uint8_t>::emplace_back` slow-path lambda (`AbiCallOk`). -/
theorem libcxx_vecU8_emplace_back_eh_veneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := vecU8ThrowLengthErrorSym)
    (hMatch : isVecU8EmplaceBackEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (newStack memcpyStack delStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecU8AllocSpec block allocPre allocMid (vecU8GrowCap bs.length cap 1) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecU8FreeSpec block allocMid allocPost bufPtr cap delStack))
    (hcap0 : cap = 0 → (allocMid ⊢ allocPost)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecU8EmplaceBackSlowSpec block allocPre allocPost vecPtr outEndPtr valPtr bufPtr oldEndVal
        dqVal newByte cap bs (vecU8EmplaceBackSlowStackNeed newStack memcpyStack delStack)) :=
  vecU8SlowEh_abi_ok_with_liveVeneers hMatch block allocPre allocMid allocPost
    vecPtr outEndPtr valPtr bufPtr oldEndVal dqVal newByte cap bs
    newStack memcpyStack delStack hcode
    (Entails.trans (Entails.trans hven (atomVeneersLoaded_of_vecU8EmplaceBackEh_match hMatch))
      ProofLib.Arm64.V4.atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel hcap0

/-- `AtomVeneersLoaded` convenience wrapper for `-fexceptions`
    `std::__1::vector<uint8_t>::emplace_back` slow-path lambda (`FnSpecAt`). -/
theorem libcxx_vecU8_emplace_back_eh_veneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := vecU8ThrowLengthErrorSym)
    (hMatch : isVecU8EmplaceBackEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (newStack memcpyStack delStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecU8AllocSpec block allocPre allocMid (vecU8GrowCap bs.length cap 1) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecU8FreeSpec block allocMid allocPost bufPtr cap delStack))
    (hcap0 : cap = 0 → (allocMid ⊢ allocPost)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (CallSpec.ofAbiSpec
        (.c 1 0 (vecU8EmplaceBackSlowStackNeed newStack memcpyStack delStack))
        (vecU8EmplaceBackSlowSpec block allocPre allocPost vecPtr outEndPtr valPtr bufPtr oldEndVal
          dqVal newByte cap bs (vecU8EmplaceBackSlowStackNeed newStack memcpyStack delStack))) :=
  fnSpecAt_of_abiCallOk_c 1 0
    (libcxx_vecU8_emplace_back_eh_veneers_abi_ok throwLenSym hMatch block allocPre allocMid allocPost
      vecPtr outEndPtr valPtr bufPtr oldEndVal dqVal newByte cap bs
      newStack memcpyStack delStack hcode hven hnew hmemcpy hdel hcap0)

/-! ## 7. `CxxAbiIface` Specialization Wrappers (`CxxVecAtPtr` & `CxxVecAt`) -/

/-- Post-growth physical memory budget under `CxxAbiIface` (`Mallocng` accounting):
    charges `mallocPhysCost newCap` and credits `freePhysRefund cap` when `cap ≠ 0`. -/
@[expose] def vecU8EmplaceBackCxxAbiPhysOut (len cap physAvail : Nat) : Nat :=
  physAvail - Mallocng.Pure.mallocPhysCost (vecU8GrowCap len cap 1) +
    (if cap = 0 then 0 else Mallocng.Pure.freePhysRefund cap)

/-- Post-growth VA slot budget under `CxxAbiIface`. -/
@[expose] def vecU8EmplaceBackCxxAbiSlotsOut (len cap slotsAvail : Nat) : Nat :=
  slotsAvail - Mallocng.Pure.mallocSlotsCost (vecU8GrowCap len cap 1)

/-- Pure capacity and `CxxAbiIface` heap-budget side condition for a single slow-path growth. -/
@[expose] def vecU8EmplaceBackCxxAbiFits (len cap physAvail slotsAvail : Nat) : Prop :=
  cap < 2 ^ 62 - 1 ∧
  vecU8GrowCap len cap 1 ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
  Mallocng.Pure.mallocPhysCost (vecU8GrowCap len cap 1) ≤ physAvail ∧
  Mallocng.Pure.mallocSlotsCost (vecU8GrowCap len cap 1) ≤ slotsAvail

/-- `CxxAbiIface`-specialized AAPCS64 contract exposing exact `CxxVecAtPtr` capacity and buffer
    pointer in both precondition and postcondition. -/
@[expose] def vecU8EmplaceBackCxxAbiSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜vecU8EmplaceBackCxxAbiFits bs.length cap physAvail slotsAvail⌝ ∗
    ptsToU64 rb.x0 .full outEndPtr ∗
    ptsToU64 (rb.x0 + 8#64) .full valPtr ∗
    ptsToU64 (rb.x0 + 16#64) .full vecPtr ∗
    ptsToU64 outEndPtr .full oldEndVal ∗
    ptsToU8 valPtr dqVal newByte ∗
    CxxVecAtPtr block 1 vecU8ElemRep vecPtr cap bufPtr bs ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := vecU8GrowCap bs.length cap 1
    ∃ₛ newBuf : BitVec 64,
      ptsToU64 rb.x0 .full outEndPtr ∗
      ptsToU64 (rb.x0 + 8#64) .full valPtr ∗
      ptsToU64 (rb.x0 + 16#64) .full vecPtr ∗
      ptsToU64 outEndPtr .full (newBuf + BitVec.ofNat 64 (bs.length + 1)) ∗
      ptsToU8 valPtr dqVal newByte ∗
      CxxVecAtPtr block 1 vecU8ElemRep vecPtr newCap newBuf (bs ++ [newByte]) ∗
      heap (vecU8EmplaceBackCxxAbiPhysOut bs.length cap physAvail)
           (vecU8EmplaceBackCxxAbiSlotsOut bs.length cap slotsAvail)

#derive_abi_frames vecU8EmplaceBackCxxAbiSpec

/-- `CxxAbiIface`-specialized AAPCS64 contract with existential `CxxVecAt` postcondition. -/
@[expose] def vecU8EmplaceBackCxxAbiVecAtSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜vecU8EmplaceBackCxxAbiFits bs.length cap physAvail slotsAvail⌝ ∗
    ptsToU64 rb.x0 .full outEndPtr ∗
    ptsToU64 (rb.x0 + 8#64) .full valPtr ∗
    ptsToU64 (rb.x0 + 16#64) .full vecPtr ∗
    ptsToU64 outEndPtr .full oldEndVal ∗
    ptsToU8 valPtr dqVal newByte ∗
    CxxVecAtPtr block 1 vecU8ElemRep vecPtr cap bufPtr bs ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    (∃ₛ newEnd : BitVec 64, ptsToU64 outEndPtr .full newEnd) ∗
    ptsToU64 rb.x0 .full outEndPtr ∗
    ptsToU64 (rb.x0 + 8#64) .full valPtr ∗
    ptsToU64 (rb.x0 + 16#64) .full vecPtr ∗
    ptsToU8 valPtr dqVal newByte ∗
    CxxVecAt block 1 vecU8ElemRep vecPtr (bs ++ [newByte]) ∗
    heap (vecU8EmplaceBackCxxAbiPhysOut bs.length cap physAvail)
         (vecU8EmplaceBackCxxAbiSlotsOut bs.length cap slotsAvail)

#derive_abi_frames vecU8EmplaceBackCxxAbiVecAtSpec

end VerifiedLibraries.Libcxx.Vector

end -- public section

namespace VerifiedLibraries.Libcxx.Vector

open Arm64 AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Libcxx
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.MuslRust

private theorem vecU8AllocSpec_of_cxxAbi
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (cxx : CxxAbiIface onExit pl) (hctx : ctx ⊢ cxx.Ctx)
    (len cap physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecU8AllocSpec cxx.Block
        (⌜vecU8EmplaceBackCxxAbiFits len cap physAvail slotsAvail⌝ ∗ cxx.Heap physAvail slotsAvail)
        (cxx.Heap
          (physAvail - Mallocng.Pure.mallocPhysCost (vecU8GrowCap len cap 1))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (vecU8GrowCap len cap 1)))
        (vecU8GrowCap len cap 1) cxx.newStackNeed) := by
  let newCap := vecU8GrowCap len cap 1
  have hPos : 1 ≤ newCap := vecU8GrowCap_pos (Nat.le_refl 1)
  have hVaLt : USER_VA_LIMIT < 2 ^ 63 := by unfold USER_VA_LIMIT; omega
  have hMaxLt : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
  intro rb stk hsp hstk
  dsimp only [vecU8AllocSpec]
  refine Reaches.conseq
    (show (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stk ∗
        (⌜rb.x0 = BitVec.ofNat 64 newCap⌝ ∗
          ⌜vecU8EmplaceBackCxxAbiFits len cap physAvail slotsAvail⌝ ∗
          cxx.Heap physAvail slotsAvail)) ⊢
      (⌜rb.x0 = BitVec.ofNat 64 newCap⌝ ∗
        ⌜vecU8EmplaceBackCxxAbiFits len cap physAvail slotsAvail⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stk ∗ cxx.Heap physAvail slotsAvail)) by sep_perm)
    (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun hx0 => Reaches.pure_left fun ⟨_, hMax, hPhys, hSlots⟩ => ?_
  have hx0Nat : rb.x0.toNat = newCap := by
    rw [hx0, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hReqEq : max rb.x0.toNat 1 = newCap := by rw [hx0Nat]; omega
  have hBase := cxx.new_ok_in_ctx hctx physAvail slotsAvail rb stk hsp hstk
  refine Reaches.conseq ?_ ?_ hBase
  · dsimp only [cxxNewNonOomSpec]
    rw [hReqEq]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hMax, hPhys, hSlots⟩ (Entails.refl _))))
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [cxxNewNonOomSpec]
    rw [hReqEq]
    refine pure_sepConj_elim_left fun ⟨hne, _, hva, _⟩ => ?_
    exact pure_sepConj_intro_left ⟨hne, by omega⟩ (Entails.refl _)

private theorem vecU8FreeSpec_of_cxxAbi
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (cxx : CxxAbiIface onExit pl) (hctx : ctx ⊢ cxx.Ctx)
    (bufPtr : BitVec 64) (len cap physAvail slotsAvail : Nat) (hcapNe : cap ≠ 0) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecU8FreeSpec cxx.Block
        (cxx.Heap
          (physAvail - Mallocng.Pure.mallocPhysCost (vecU8GrowCap len cap 1))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (vecU8GrowCap len cap 1)))
        (cxx.Heap
          (vecU8EmplaceBackCxxAbiPhysOut len cap physAvail)
          (vecU8EmplaceBackCxxAbiSlotsOut len cap slotsAvail))
        bufPtr cap cxx.deleteStackNeed) := by
  have hDel := AbiCallOk.mono_ctx hctx
    (cxx.delete_sized_block_ok bufPtr cap
      (physAvail - Mallocng.Pure.mallocPhysCost (vecU8GrowCap len cap 1))
      (slotsAvail - Mallocng.Pure.mallocSlotsCost (vecU8GrowCap len cap 1)))
  refine AbiCallOk.conseq
    (spec := Mallocng.freeBlockBudgetSpec cxx.Heap cxx.Block bufPtr cap
      (physAvail - Mallocng.Pure.mallocPhysCost (vecU8GrowCap len cap 1))
      (slotsAvail - Mallocng.Pure.mallocSlotsCost (vecU8GrowCap len cap 1)) cxx.deleteStackNeed)
    (spec' := vecU8FreeSpec cxx.Block
      (cxx.Heap
        (physAvail - Mallocng.Pure.mallocPhysCost (vecU8GrowCap len cap 1))
        (slotsAvail - Mallocng.Pure.mallocSlotsCost (vecU8GrowCap len cap 1)))
      (cxx.Heap
        (vecU8EmplaceBackCxxAbiPhysOut len cap physAvail)
        (vecU8EmplaceBackCxxAbiSlotsOut len cap slotsAvail))
      bufPtr cap cxx.deleteStackNeed)
    (Nat.le_refl _) ?_ ?_ hDel
  · intro rb
    dsimp only [vecU8FreeSpec, Mallocng.freeBlockBudgetSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, _, hne⟩ => ?_
    exact pure_sepConj_intro_left ⟨hx0, hne⟩ (Entails.refl _)
  · intro _ _
    dsimp only [vecU8FreeSpec, Mallocng.freeBlockBudgetSpec,
      vecU8EmplaceBackCxxAbiPhysOut, vecU8EmplaceBackCxxAbiSlotsOut]
    simp only [hcapNe, ↓reduceIte]
    exact Entails.refl _

private theorem cxxAbiSpec_of_slowSpec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail stackNeed : Nat)
    (hok : AbiCallOk onExit entry ctx
      (vecU8EmplaceBackSlowSpec block
        (⌜vecU8EmplaceBackCxxAbiFits bs.length cap physAvail slotsAvail⌝ ∗ heap physAvail slotsAvail)
        (heap (vecU8EmplaceBackCxxAbiPhysOut bs.length cap physAvail)
              (vecU8EmplaceBackCxxAbiSlotsOut bs.length cap slotsAvail))
        vecPtr outEndPtr valPtr bufPtr oldEndVal dqVal newByte cap bs stackNeed)) :
    AbiCallOk onExit entry ctx
      (vecU8EmplaceBackCxxAbiSpec heap block vecPtr outEndPtr valPtr bufPtr oldEndVal
        dqVal newByte cap bs physAvail slotsAvail stackNeed) := by
  refine AbiCallOk.conseq
    (spec := vecU8EmplaceBackSlowSpec block
      (⌜vecU8EmplaceBackCxxAbiFits bs.length cap physAvail slotsAvail⌝ ∗ heap physAvail slotsAvail)
      (heap (vecU8EmplaceBackCxxAbiPhysOut bs.length cap physAvail)
            (vecU8EmplaceBackCxxAbiSlotsOut bs.length cap slotsAvail))
      vecPtr outEndPtr valPtr bufPtr oldEndVal dqVal newByte cap bs stackNeed)
    (spec' := vecU8EmplaceBackCxxAbiSpec heap block vecPtr outEndPtr valPtr bufPtr oldEndVal
      dqVal newByte cap bs physAvail slotsAvail stackNeed)
    (Nat.le_refl _) ?_ ?_ hok
  · intro rb
    dsimp only [vecU8EmplaceBackCxxAbiSpec, vecU8EmplaceBackSlowSpec]
    refine pure_sepConj_elim_left fun hfits => ?_
    refine pure_sepConj_intro_left hfits.1 ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hfits (Entails.refl _)))))))
  · intro _ _
    exact Entails.refl _

private theorem cxxAbiVecAtSpec_of_cxxAbiSpec
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail stackNeed : Nat)
    (hok : AbiCallOk onExit entry ctx
      (vecU8EmplaceBackCxxAbiSpec heap block vecPtr outEndPtr valPtr bufPtr oldEndVal
        dqVal newByte cap bs physAvail slotsAvail stackNeed)) :
    AbiCallOk onExit entry ctx
      (vecU8EmplaceBackCxxAbiVecAtSpec heap block vecPtr outEndPtr valPtr bufPtr oldEndVal
        dqVal newByte cap bs physAvail slotsAvail stackNeed) := by
  refine AbiCallOk.conseq
    (spec := vecU8EmplaceBackCxxAbiSpec heap block vecPtr outEndPtr valPtr bufPtr oldEndVal
      dqVal newByte cap bs physAvail slotsAvail stackNeed)
    (spec' := vecU8EmplaceBackCxxAbiVecAtSpec heap block vecPtr outEndPtr valPtr bufPtr oldEndVal
      dqVal newByte cap bs physAvail slotsAvail stackNeed)
    (Nat.le_refl _) (fun _ => Entails.refl _) ?_ hok
  intro rb _
  dsimp only [vecU8EmplaceBackCxxAbiSpec, vecU8EmplaceBackCxxAbiVecAtSpec]
  refine sepExists_elim fun newBuf => ?_
  have hEnd : ptsToU64 outEndPtr .full (newBuf + BitVec.ofNat 64 (bs.length + 1)) ⊢
      ∃ₛ newEnd : BitVec 64, ptsToU64 outEndPtr .full newEnd :=
    sepExists_intro (fun e => ptsToU64 outEndPtr .full e)
      (newBuf + BitVec.ofNat 64 (bs.length + 1))
  have hVec : CxxVecAtPtr block 1 vecU8ElemRep vecPtr (vecU8GrowCap bs.length cap 1) newBuf
        (bs ++ [newByte]) ⊢ CxxVecAt block 1 vecU8ElemRep vecPtr (bs ++ [newByte]) :=
    Entails.trans
      (sepExists_intro (fun b => CxxVecAtPtr block 1 vecU8ElemRep vecPtr
        (vecU8GrowCap bs.length cap 1) b (bs ++ [newByte])) newBuf)
      (sepExists_intro (fun c => ∃ₛ b, CxxVecAtPtr block 1 vecU8ElemRep vecPtr c b
        (bs ++ [newByte])) (vecU8GrowCap bs.length cap 1))
  refine Entails.trans (show _ ⊢
      ptsToU64 outEndPtr .full (newBuf + BitVec.ofNat 64 (bs.length + 1)) ∗
      ptsToU64 rb.x0 .full outEndPtr ∗
      ptsToU64 (rb.x0 + 8#64) .full valPtr ∗
      ptsToU64 (rb.x0 + 16#64) .full vecPtr ∗
      ptsToU8 valPtr dqVal newByte ∗
      CxxVecAtPtr block 1 vecU8ElemRep vecPtr (vecU8GrowCap bs.length cap 1) newBuf
        (bs ++ [newByte]) ∗
      heap (vecU8EmplaceBackCxxAbiPhysOut bs.length cap physAvail)
           (vecU8EmplaceBackCxxAbiSlotsOut bs.length cap slotsAvail) by sep_perm) ?_
  exact sepConj_mono hEnd (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_left _ hVec)))))

end VerifiedLibraries.Libcxx.Vector

public section

namespace VerifiedLibraries.Libcxx.Vector

open Arm64 AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Libcxx
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.MuslRust

/-- `CxxAbiIface`-specialized `AbiCallOk` contract (`CxxVecAtPtr`) for any byte-matched
    `-fno-exceptions` `std::__1::vector<uint8_t>::emplace_back` slow-path lambda. -/
theorem libcxx_vecU8_emplace_back_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := vecU8ThrowLengthErrorSym)
    (hMatch : isVecU8EmplaceBackAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hctx_cxx : ctx ⊢ cxx.Ctx)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (memcpyStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven_new : pl.veneerAt real.id 0x60 = none)
    (hven_memcpy : pl.veneerAt real.id 0x8c = none)
    (hven_del : pl.veneerAt real.id 0xa4 = none)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecU8EmplaceBackCxxAbiSpec cxx.Heap cxx.Block vecPtr outEndPtr valPtr bufPtr oldEndVal
        dqVal newByte cap bs physAvail slotsAvail
        (vecU8EmplaceBackSlowStackNeed cxx.newStackNeed memcpyStack cxx.deleteStackNeed)) :=
  cxxAbiSpec_of_slowSpec cxx.Heap cxx.Block vecPtr outEndPtr valPtr bufPtr oldEndVal
    dqVal newByte cap bs physAvail slotsAvail
    (vecU8EmplaceBackSlowStackNeed cxx.newStackNeed memcpyStack cxx.deleteStackNeed)
    (libcxx_vecU8_emplace_back_abi_ok throwLenSym hMatch cxx.Block
      (⌜vecU8EmplaceBackCxxAbiFits bs.length cap physAvail slotsAvail⌝ ∗ cxx.Heap physAvail slotsAvail)
      (cxx.Heap
        (physAvail - Mallocng.Pure.mallocPhysCost (vecU8GrowCap bs.length cap 1))
        (slotsAvail - Mallocng.Pure.mallocSlotsCost (vecU8GrowCap bs.length cap 1)))
      (cxx.Heap
        (vecU8EmplaceBackCxxAbiPhysOut bs.length cap physAvail)
        (vecU8EmplaceBackCxxAbiSlotsOut bs.length cap slotsAvail))
      vecPtr outEndPtr valPtr bufPtr oldEndVal dqVal newByte cap bs
      cxx.newStackNeed memcpyStack cxx.deleteStackNeed
      hcode hven_new hven_memcpy hven_del
      (vecU8AllocSpec_of_cxxAbi cxx hctx_cxx bs.length cap physAvail slotsAvail)
      hmemcpy
      (fun hne => vecU8FreeSpec_of_cxxAbi cxx hctx_cxx bufPtr bs.length cap physAvail slotsAvail hne)
      (fun h0 => by
        simp only [vecU8EmplaceBackCxxAbiPhysOut, vecU8EmplaceBackCxxAbiSlotsOut, h0, ↓reduceIte,
          Nat.add_zero]
        exact Entails.refl _))

/-- `CxxAbiIface`-specialized `FnSpecAt` contract (`CxxVecAtPtr`) for any byte-matched
    `-fno-exceptions` `std::__1::vector<uint8_t>::emplace_back` slow-path lambda. -/
theorem libcxx_vecU8_emplace_back_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := vecU8ThrowLengthErrorSym)
    (hMatch : isVecU8EmplaceBackAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hctx_cxx : ctx ⊢ cxx.Ctx)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (memcpyStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven_new : pl.veneerAt real.id 0x60 = none)
    (hven_memcpy : pl.veneerAt real.id 0x8c = none)
    (hven_del : pl.veneerAt real.id 0xa4 = none)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (CallSpec.ofAbiSpec
        (.c 1 0 (vecU8EmplaceBackSlowStackNeed cxx.newStackNeed memcpyStack cxx.deleteStackNeed))
        (vecU8EmplaceBackCxxAbiSpec cxx.Heap cxx.Block vecPtr outEndPtr valPtr bufPtr oldEndVal
          dqVal newByte cap bs physAvail slotsAvail
          (vecU8EmplaceBackSlowStackNeed cxx.newStackNeed memcpyStack cxx.deleteStackNeed))) :=
  fnSpecAt_of_abiCallOk_c 1 0
    (libcxx_vecU8_emplace_back_cxxAbi_abi_ok throwLenSym hMatch cxx hctx_cxx
      vecPtr outEndPtr valPtr bufPtr oldEndVal dqVal newByte cap bs
      physAvail slotsAvail memcpyStack hcode hven_new hven_memcpy hven_del hmemcpy)

/-- `CxxAbiIface`-specialized `AbiCallOk` contract (`CxxVecAtPtr`) for any byte-matched
    `-fexceptions` `std::__1::vector<uint8_t>::emplace_back` slow-path lambda. -/
theorem libcxx_vecU8_emplace_back_eh_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := vecU8ThrowLengthErrorSym)
    (hMatch : isVecU8EmplaceBackEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hctx_cxx : ctx ⊢ cxx.Ctx)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (memcpyStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven_new : pl.veneerAt real.id 0x60 = none)
    (hven_memcpy : pl.veneerAt real.id 0x8c = none)
    (hven_del : pl.veneerAt real.id 0xa4 = none)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecU8EmplaceBackCxxAbiSpec cxx.Heap cxx.Block vecPtr outEndPtr valPtr bufPtr oldEndVal
        dqVal newByte cap bs physAvail slotsAvail
        (vecU8EmplaceBackSlowStackNeed cxx.newStackNeed memcpyStack cxx.deleteStackNeed)) :=
  cxxAbiSpec_of_slowSpec cxx.Heap cxx.Block vecPtr outEndPtr valPtr bufPtr oldEndVal
    dqVal newByte cap bs physAvail slotsAvail
    (vecU8EmplaceBackSlowStackNeed cxx.newStackNeed memcpyStack cxx.deleteStackNeed)
    (libcxx_vecU8_emplace_back_eh_abi_ok throwLenSym hMatch cxx.Block
      (⌜vecU8EmplaceBackCxxAbiFits bs.length cap physAvail slotsAvail⌝ ∗ cxx.Heap physAvail slotsAvail)
      (cxx.Heap
        (physAvail - Mallocng.Pure.mallocPhysCost (vecU8GrowCap bs.length cap 1))
        (slotsAvail - Mallocng.Pure.mallocSlotsCost (vecU8GrowCap bs.length cap 1)))
      (cxx.Heap
        (vecU8EmplaceBackCxxAbiPhysOut bs.length cap physAvail)
        (vecU8EmplaceBackCxxAbiSlotsOut bs.length cap slotsAvail))
      vecPtr outEndPtr valPtr bufPtr oldEndVal dqVal newByte cap bs
      cxx.newStackNeed memcpyStack cxx.deleteStackNeed
      hcode hven_new hven_memcpy hven_del
      (vecU8AllocSpec_of_cxxAbi cxx hctx_cxx bs.length cap physAvail slotsAvail)
      hmemcpy
      (fun hne => vecU8FreeSpec_of_cxxAbi cxx hctx_cxx bufPtr bs.length cap physAvail slotsAvail hne)
      (fun h0 => by
        simp only [vecU8EmplaceBackCxxAbiPhysOut, vecU8EmplaceBackCxxAbiSlotsOut, h0, ↓reduceIte,
          Nat.add_zero]
        exact Entails.refl _))

/-- `CxxAbiIface`-specialized `FnSpecAt` contract (`CxxVecAtPtr`) for any byte-matched
    `-fexceptions` `std::__1::vector<uint8_t>::emplace_back` slow-path lambda. -/
theorem libcxx_vecU8_emplace_back_eh_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := vecU8ThrowLengthErrorSym)
    (hMatch : isVecU8EmplaceBackEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hctx_cxx : ctx ⊢ cxx.Ctx)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (memcpyStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven_new : pl.veneerAt real.id 0x60 = none)
    (hven_memcpy : pl.veneerAt real.id 0x8c = none)
    (hven_del : pl.veneerAt real.id 0xa4 = none)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (CallSpec.ofAbiSpec
        (.c 1 0 (vecU8EmplaceBackSlowStackNeed cxx.newStackNeed memcpyStack cxx.deleteStackNeed))
        (vecU8EmplaceBackCxxAbiSpec cxx.Heap cxx.Block vecPtr outEndPtr valPtr bufPtr oldEndVal
          dqVal newByte cap bs physAvail slotsAvail
          (vecU8EmplaceBackSlowStackNeed cxx.newStackNeed memcpyStack cxx.deleteStackNeed))) :=
  fnSpecAt_of_abiCallOk_c 1 0
    (libcxx_vecU8_emplace_back_eh_cxxAbi_abi_ok throwLenSym hMatch cxx hctx_cxx
      vecPtr outEndPtr valPtr bufPtr oldEndVal dqVal newByte cap bs
      physAvail slotsAvail memcpyStack hcode hven_new hven_memcpy hven_del hmemcpy)

/-- `CxxAbiIface`-specialized `AbiCallOk` contract (`CxxVecAt` postcondition) for any byte-matched
    `-fno-exceptions` `std::__1::vector<uint8_t>::emplace_back` slow-path lambda. -/
theorem libcxx_vecU8_emplace_back_cxxAbi_vecAt_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := vecU8ThrowLengthErrorSym)
    (hMatch : isVecU8EmplaceBackAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hctx_cxx : ctx ⊢ cxx.Ctx)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (memcpyStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven_new : pl.veneerAt real.id 0x60 = none)
    (hven_memcpy : pl.veneerAt real.id 0x8c = none)
    (hven_del : pl.veneerAt real.id 0xa4 = none)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecU8EmplaceBackCxxAbiVecAtSpec cxx.Heap cxx.Block vecPtr outEndPtr valPtr bufPtr oldEndVal
        dqVal newByte cap bs physAvail slotsAvail
        (vecU8EmplaceBackSlowStackNeed cxx.newStackNeed memcpyStack cxx.deleteStackNeed)) :=
  cxxAbiVecAtSpec_of_cxxAbiSpec cxx.Heap cxx.Block vecPtr outEndPtr valPtr bufPtr oldEndVal
    dqVal newByte cap bs physAvail slotsAvail
    (vecU8EmplaceBackSlowStackNeed cxx.newStackNeed memcpyStack cxx.deleteStackNeed)
    (libcxx_vecU8_emplace_back_cxxAbi_abi_ok throwLenSym hMatch cxx hctx_cxx
      vecPtr outEndPtr valPtr bufPtr oldEndVal dqVal newByte cap bs
      physAvail slotsAvail memcpyStack hcode hven_new hven_memcpy hven_del hmemcpy)

/-- `CxxAbiIface`-specialized `FnSpecAt` contract (`CxxVecAt` postcondition) for any byte-matched
    `-fno-exceptions` `std::__1::vector<uint8_t>::emplace_back` slow-path lambda. -/
theorem libcxx_vecU8_emplace_back_cxxAbi_vecAt_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := vecU8ThrowLengthErrorSym)
    (hMatch : isVecU8EmplaceBackAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hctx_cxx : ctx ⊢ cxx.Ctx)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (memcpyStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven_new : pl.veneerAt real.id 0x60 = none)
    (hven_memcpy : pl.veneerAt real.id 0x8c = none)
    (hven_del : pl.veneerAt real.id 0xa4 = none)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (CallSpec.ofAbiSpec
        (.c 1 0 (vecU8EmplaceBackSlowStackNeed cxx.newStackNeed memcpyStack cxx.deleteStackNeed))
        (vecU8EmplaceBackCxxAbiVecAtSpec cxx.Heap cxx.Block vecPtr outEndPtr valPtr bufPtr oldEndVal
          dqVal newByte cap bs physAvail slotsAvail
          (vecU8EmplaceBackSlowStackNeed cxx.newStackNeed memcpyStack cxx.deleteStackNeed))) :=
  fnSpecAt_of_abiCallOk_c 1 0
    (libcxx_vecU8_emplace_back_cxxAbi_vecAt_abi_ok throwLenSym hMatch cxx hctx_cxx
      vecPtr outEndPtr valPtr bufPtr oldEndVal dqVal newByte cap bs
      physAvail slotsAvail memcpyStack hcode hven_new hven_memcpy hven_del hmemcpy)

/-- `CxxAbiIface`-specialized `AbiCallOk` contract (`CxxVecAt` postcondition) for any byte-matched
    `-fexceptions` `std::__1::vector<uint8_t>::emplace_back` slow-path lambda. -/
theorem libcxx_vecU8_emplace_back_eh_cxxAbi_vecAt_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := vecU8ThrowLengthErrorSym)
    (hMatch : isVecU8EmplaceBackEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hctx_cxx : ctx ⊢ cxx.Ctx)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (memcpyStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven_new : pl.veneerAt real.id 0x60 = none)
    (hven_memcpy : pl.veneerAt real.id 0x8c = none)
    (hven_del : pl.veneerAt real.id 0xa4 = none)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecU8EmplaceBackCxxAbiVecAtSpec cxx.Heap cxx.Block vecPtr outEndPtr valPtr bufPtr oldEndVal
        dqVal newByte cap bs physAvail slotsAvail
        (vecU8EmplaceBackSlowStackNeed cxx.newStackNeed memcpyStack cxx.deleteStackNeed)) :=
  cxxAbiVecAtSpec_of_cxxAbiSpec cxx.Heap cxx.Block vecPtr outEndPtr valPtr bufPtr oldEndVal
    dqVal newByte cap bs physAvail slotsAvail
    (vecU8EmplaceBackSlowStackNeed cxx.newStackNeed memcpyStack cxx.deleteStackNeed)
    (libcxx_vecU8_emplace_back_eh_cxxAbi_abi_ok throwLenSym hMatch cxx hctx_cxx
      vecPtr outEndPtr valPtr bufPtr oldEndVal dqVal newByte cap bs
      physAvail slotsAvail memcpyStack hcode hven_new hven_memcpy hven_del hmemcpy)

/-- `CxxAbiIface`-specialized `FnSpecAt` contract (`CxxVecAt` postcondition) for any byte-matched
    `-fexceptions` `std::__1::vector<uint8_t>::emplace_back` slow-path lambda. -/
theorem libcxx_vecU8_emplace_back_eh_cxxAbi_vecAt_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := vecU8ThrowLengthErrorSym)
    (hMatch : isVecU8EmplaceBackEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hctx_cxx : ctx ⊢ cxx.Ctx)
    (vecPtr outEndPtr valPtr bufPtr oldEndVal : BitVec 64)
    (dqVal : Dfrac) (newByte : BitVec 8) (cap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (memcpyStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded real pl)
    (hven_new : pl.veneerAt real.id 0x60 = none)
    (hven_memcpy : pl.veneerAt real.id 0x8c = none)
    (hven_del : pl.veneerAt real.id 0xa4 = none)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (vecU8MemcpySpec bs memcpyStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (CallSpec.ofAbiSpec
        (.c 1 0 (vecU8EmplaceBackSlowStackNeed cxx.newStackNeed memcpyStack cxx.deleteStackNeed))
        (vecU8EmplaceBackCxxAbiVecAtSpec cxx.Heap cxx.Block vecPtr outEndPtr valPtr bufPtr oldEndVal
          dqVal newByte cap bs physAvail slotsAvail
          (vecU8EmplaceBackSlowStackNeed cxx.newStackNeed memcpyStack cxx.deleteStackNeed))) :=
  fnSpecAt_of_abiCallOk_c 1 0
    (libcxx_vecU8_emplace_back_eh_cxxAbi_vecAt_abi_ok throwLenSym hMatch cxx hctx_cxx
      vecPtr outEndPtr valPtr bufPtr oldEndVal dqVal newByte cap bs
      physAvail slotsAvail memcpyStack hcode hven_new hven_memcpy hven_del hmemcpy)

end VerifiedLibraries.Libcxx.Vector

end -- public section

