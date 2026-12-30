/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.RehashPure16
import CaseStudies.Hashbrown.Proofs.X86.ReserveRehashImpl.Common
import CaseStudies.Hashbrown.Proofs.X86.ReserveRehashImpl.ResizePath
import CaseStudies.Hashbrown.Proofs.X86.ReserveRehashImpl.InPlaceConvert
import CaseStudies.Hashbrown.Generated.X86.HbReserveRehashCerts
import ProofLib.X86.Program.Tiers

/-!
# ProofLib V5 Machine-Code Proof of `RawTable::reserve_rehash` (x86-64 SSE2 16-Byte Groups)

Proves `reserveRehash_fnSpecAt` over the kernel-verified 4-shard `reserve_rehash` certificate
(`HbReserveRehashCerts`), composing:
- **Path A (`rehash_in_place`, Blocks `4..6, 26..45`)**: `ReserveRehash.{InPlaceProbe,InPlaceRelocate,InPlaceConvert}`.
- **Path B (`resize`, Blocks `2..3, 7..25, 48..49`)**: `ReserveRehash.{ResizeProbe,ResizeScan,ResizePath}`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbReserveRehashCerts
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

@[expose] public def rrCapOverflowSym : String :=
  "_RNvMNtCsdEy6oEZRVJs_9hashbrown3rawNtB2_11Fallibility17capacity_overflow"

@[expose] public def rrAllocErrSym : String :=
  "_RNvMNtCsdEy6oEZRVJs_9hashbrown3rawNtB2_11Fallibility9alloc_err"


private theorem rrEnvCtx_ext_ok
    {runCfg : X86.RunCfg} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {pl : LinkPlacement} {M : HbAllocModel} {tls : Option (BitVec 64)}
    {allocStackNeed memsetStackNeed memmoveStackNeed deallocStackNeed : Nat}
    (hCode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCst : pl.isUndefWeakTarget (.atom cst16_off0AtomId 0) = false)
    (hCapOvf : pl.isUndefWeakTarget (.sym rrCapOverflowSym false) = false)
    (_hAllocErr : pl.isUndefWeakTarget (.sym rrAllocErrSym false) = false)
    (hNoShimU : pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false)
    (hAllocU : pl.isUndefWeakTarget (.sym rustAllocSym false) = false)
    (hMemsetU : pl.isUndefWeakTarget (.sym "memset" false) = false)
    (_hMemmoveU : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (_hDeallocU : pl.isUndefWeakTarget (.sym rustDeallocSym false) = false)
    (hMemsetGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym "memset" false)) .discarded
      (AsmCore.leBytes64 (pl.targetBase (.sym "memset" false))))
    (hMemmoveGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym "memmove" false)) .discarded
      (AsmCore.leBytes64 (pl.targetBase (.sym "memmove" false))))
    (hNoShimSpec : FnSpecAt runCfg (pl.targetBase (.sym rustNoAllocShimSym false)) ctx
      (rustNoAllocShimFnSpec tls))
    (hAllocSpec : ∀ size align netBudget liveUsed liveTables sc,
      FnSpecAt runCfg (pl.targetBase (.sym rustAllocSym false)) ctx
        (rustAllocFnSpec M size align netBudget liveUsed liveTables sc allocStackNeed tls))
    (hMemsetSpec : ∀ dst b n,
      FnSpecAt runCfg (pl.targetBase (.sym "memset" false)) ctx
        (memsetUninitFnSpec dst b n memsetStackNeed tls))
    (hMemmoveSpec : ∀ dst src dstOld srcBs,
      FnSpecAt runCfg (pl.targetBase (.sym "memmove" false)) ctx
        (memmoveDisjointFnSpec dst src dstOld srcBs memmoveStackNeed tls))
    (hDeallocSpec : ∀ ptr size align netBudget liveUsed liveTables sc,
      FnSpecAt runCfg (pl.targetBase (.sym rustDeallocSym false)) ctx
        (rustDeallocFnSpec M ptr size align netBudget liveUsed liveTables sc deallocStackNeed tls))
    (hAllocStack : allocStackNeed + 80 ≤ 2560)
    (hMemsetStack : memsetStackNeed + 80 ≤ 2560)
    (hMemmoveStack : memmoveStackNeed + 80 ≤ 2560)
    (hDeallocStack : deallocStackNeed + 80 ≤ 2560) :
    let envCtx : ProofLib.X86.V4.X86EnvCtx :=
      { symAddr := fun sid =>
          if sid = 1 then pl.targetBase (.sym rrCapOverflowSym false)
          else if sid = 2 then pl.targetBase (.sym rustNoAllocShimSym false)
          else if sid = 3 then pl.targetBase (.sym rustAllocSym false)
          else if sid = 4 then pl.targetBase (.sym "memset" false)
          else if sid = 5 then pl.atomAddr cst16_off0AtomId
          else if sid = 6 then pl.targetBase (.sym "memmove" false)
          else if sid = 7 then pl.targetBase (.sym rustDeallocSym false)
          else if sid = 8 then pl.targetBase (.sym rrAllocErrSym false)
          else 0#64
        calls := fun sid ccId spec =>
          (sid = 2 ∧ ccId = ccSysv6 ∧ spec = rustNoAllocShimV4Spec) ∨
          (sid = 3 ∧ ccId = ccSysv6 ∧ ∃ sz al nb lu lt sc, spec = rustAllocV4Spec M sz al nb lu lt sc) ∨
          (sid = 4 ∧ ccId = ccSysv6 ∧ ∃ dst byte n, spec = memsetUninitV4Spec dst byte n) ∨
          (sid = 6 ∧ ccId = ccSysv6 ∧ ∃ dst src dstOld srcBs, spec = memmoveDisjointV4Spec dst src dstOld srcBs) ∨
          (sid = 7 ∧ ccId = ccSysv6 ∧ ∃ ptr sz al nb lu lt sc, spec = rustDeallocV4Spec M ptr sz al nb lu lt sc)
        callsInd := fun _ _ _ => False }
    let calleeStack : SymId → Nat := fun sid =>
      if sid = 2 then 0
      else if sid = 3 then allocStackNeed
      else if sid = 4 then memsetStackNeed
      else if sid = 6 then memmoveStackNeed
      else if sid = 7 then deallocStackNeed
      else 0
    X86AtomEnvExtOk runCfg .erased tls ctx pl envCtx calleeStack rrCert := by
  intro envCtx calleeStack
  refine
    { codeLoaded := hCode
      noExtern := hNoExt
      calleeAddrs := ?_
      calleeSound := ?_
      calleeGotSlots := ?_
      calleeStacks := ?_
      dataRefAddrs := ?_
      dataRefGotSlots := ?_
      callIndSound := by intro h; cases h
      switchTables := by
        intro sw hsw
        simp only [rrCert, rINvMs6_NtCsdEy6oEZRVJs_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCs9dx4rxz5byR_18hashbrown_verified13FxBuildHasherE0EB1FCert,
          List.not_mem_nil] at hsw }
  · intro c hc
    simp only [rrCert, rINvMs6_NtCsdEy6oEZRVJs_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCs9dx4rxz5byR_18hashbrown_verified13FxBuildHasherE0EB1FCert,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (refine ⟨by first
          | (simpa [rrCapOverflowSym] using hCapOvf)
          | (simpa [rustNoAllocShimSym] using hNoShimU)
          | (simpa [rustAllocSym] using hAllocU)
          | exact hMemsetU
          | exact hMemmoveU
          | (simpa [rustDeallocSym] using hDeallocU)
          | (simpa [rrAllocErrSym] using hAllocErr), ?_⟩;
       dsimp only [envCtx]
       simp only [rrCapOverflowSym, rrAllocErrSym, rustNoAllocShimSym, rustAllocSym, rustDeallocSym,
         show (2 = 1) = False by decide, show (3 = 1) = False by decide, show (3 = 2) = False by decide,
         show (4 = 1) = False by decide, show (4 = 2) = False by decide, show (4 = 3) = False by decide,
         show (6 = 1) = False by decide, show (6 = 2) = False by decide, show (6 = 3) = False by decide,
         show (6 = 4) = False by decide, show (6 = 5) = False by decide,
         show (7 = 1) = False by decide, show (7 = 2) = False by decide, show (7 = 3) = False by decide,
         show (7 = 4) = False by decide, show (7 = 5) = False by decide, show (7 = 6) = False by decide,
         show (8 = 1) = False by decide, show (8 = 2) = False by decide, show (8 = 3) = False by decide,
         show (8 = 4) = False by decide, show (8 = 5) = False by decide, show (8 = 6) = False by decide,
         show (8 = 7) = False by decide, ↓reduceIte]
       change _ = _ + 0#64; rw [BitVec.add_zero])
  · intro c hc cc' spec hCc hCall
    simp only [rrCert, rINvMs6_NtCsdEy6oEZRVJs_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCs9dx4rxz5byR_18hashbrown_verified13FxBuildHasherE0EB1FCert,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [envCtx] at hCall
    · simp [envCtx, ccSysv6] at hCall; subst hCall
      have hCcEq : cc' = sysv6Cc := by
        change x86CertCallConvTable.lookup ccSysv6 = some cc' at hCc
        rw [lookup_cert_sysv6Cc] at hCc; exact (Option.some.inj hCc).symm
      subst hCcEq; simpa [envCtx, calleeStack, rustNoAllocShimFnSpec] using hNoShimSpec
    · simp only [envCtx, ccSysv6, show (3 : SymId) ≠ 2 by decide, show (3 : SymId) ≠ 4 by decide,
        show (3 : SymId) ≠ 6 by decide, show (3 : SymId) ≠ 7 by decide, false_and, true_and,
        false_or, or_false] at hCall
      obtain ⟨sz, al, nb, lu, lt, sc, rfl⟩ := hCall
      have hCcEq : cc' = sysv6Cc := by
        change x86CertCallConvTable.lookup ccSysv6 = some cc' at hCc
        rw [lookup_cert_sysv6Cc] at hCc; exact (Option.some.inj hCc).symm
      subst hCcEq; simpa [envCtx, calleeStack, rustAllocFnSpec] using hAllocSpec sz al nb lu lt sc
    · simp [envCtx, ccSysv6] at hCall; obtain ⟨dst, byte, n, rfl⟩ := hCall
      have hCcEq : cc' = sysv6Cc := by
        change x86CertCallConvTable.lookup ccSysv6 = some cc' at hCc
        rw [lookup_cert_sysv6Cc] at hCc; exact (Option.some.inj hCc).symm
      subst hCcEq; simpa [envCtx, calleeStack, memsetUninitFnSpec] using hMemsetSpec dst byte n
    · simp [envCtx, ccSysv6] at hCall; obtain ⟨dst, src, dstOld, srcBs, rfl⟩ := hCall
      have hCcEq : cc' = sysv6Cc := by
        change x86CertCallConvTable.lookup ccSysv6 = some cc' at hCc
        rw [lookup_cert_sysv6Cc] at hCc; exact (Option.some.inj hCc).symm
      subst hCcEq; simpa [envCtx, calleeStack, memmoveDisjointFnSpec] using hMemmoveSpec dst src dstOld srcBs
    · simp only [envCtx, ccSysv6, show (7 : SymId) ≠ 2 by decide, show (7 : SymId) ≠ 3 by decide,
        show (7 : SymId) ≠ 4 by decide, show (7 : SymId) ≠ 6 by decide, false_and, true_and,
        false_or] at hCall
      obtain ⟨ptr, sz, al, nb, lu, lt, sc, rfl⟩ := hCall
      have hCcEq : cc' = sysv6Cc := by
        change x86CertCallConvTable.lookup ccSysv6 = some cc' at hCc
        rw [lookup_cert_sysv6Cc] at hCc; exact (Option.some.inj hCc).symm
      subst hCcEq; simpa [envCtx, calleeStack, rustDeallocFnSpec] using hDeallocSpec ptr sz al nb lu lt sc
    · simp [envCtx] at hCall
  · intro c hc hGot
    simp only [rrCert, rINvMs6_NtCsdEy6oEZRVJs_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCs9dx4rxz5byR_18hashbrown_verified13FxBuildHasherE0EB1FCert,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hGot
    · simpa [envCtx] using hMemsetGot
    · simpa [envCtx] using hMemmoveGot
  · intro c hc
    simp only [rrCert, rINvMs6_NtCsdEy6oEZRVJs_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCs9dx4rxz5byR_18hashbrown_verified13FxBuildHasherE0EB1FCert,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [calleeStack, rrCert, rINvMs6_NtCsdEy6oEZRVJs_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCs9dx4rxz5byR_18hashbrown_verified13FxBuildHasherE0EB1FCert] <;>
      omega
  · intro d hd
    simp only [rrCert, rINvMs6_NtCsdEy6oEZRVJs_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCs9dx4rxz5byR_18hashbrown_verified13FxBuildHasherE0EB1FCert,
      List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
      refine ⟨hCst, ?_⟩ <;>
      (dsimp only [envCtx, X86DataRefSite.effAddend, AtomSep.ObjLink.LinkPlacement.targetBase];
       simp only [show (5 = 1) = False by decide, show (5 = 2) = False by decide,
         show (5 = 3) = False by decide, show (5 = 4) = False by decide, ↓reduceIte];
       change pl.atomAddr cst16_off0AtomId = pl.atomAddr cst16_off0AtomId + 0#64 + 0#64;
       rw [BitVec.add_zero, BitVec.add_zero])
  · intro d hd hGot
    simp only [rrCert, rINvMs6_NtCsdEy6oEZRVJs_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCs9dx4rxz5byR_18hashbrown_verified13FxBuildHasherE0EB1FCert,
      List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> simp at hGot


private theorem tableBackingOwn_bucketMask_eq (block : BitVec 64 → Nat → X86.SepProp) (h : RawMapHdr)
    (entries : List Pure.BucketEntry) :
    TableBackingOwn block h entries ⊢
      ⌜h.bucketMask = if entries.isEmpty then 0#64 else BitVec.ofNat 64 (entries.length - 1)⌝ ∗
      TableBackingOwn block h entries := by
  unfold TableBackingOwn
  cases hEmp : entries.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine X86.pure_sepConj_elim_left fun hp => ?_
    refine X86.pure_sepConj_intro_left hp.1 ?_
    exact X86.pure_sepConj_intro_left hp X86.Entails.rfl
  · simp only [↓reduceIte]
    refine X86.pure_sepConj_elim_left fun hp => ?_
    refine X86.pure_sepConj_intro_left hp.2.1 ?_
    exact X86.pure_sepConj_intro_left hp X86.Entails.rfl

/-- Full x86-64 ProofLib V5 machine-code specification of `RawTable::reserve_rehash`
    (for `additional = 1`, `fallibility = Fallible`), verified over the 4-shard kernel certificate
    `rINvMs6_...LowerCert` covering both Path A (`rehash_in_place`) and Path B (`resize`). -/
public theorem reserveRehash_fnSpecAt
    (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (M : HbAllocModel) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (allocStackNeed memsetStackNeed memmoveStackNeed deallocStackNeed : Nat)
    (tls : Option (BitVec 64) := none)
    (hCode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCst : pl.isUndefWeakTarget (.atom cst16_off0AtomId 0) = false)
    (hCstRo : ctx ⊢ X86.ptsTo (pl.atomAddr cst16_off0AtomId) .discarded cst16_off0Atom.bytes)
    (hCstAlign : (pl.atomAddr cst16_off0AtomId).toNat % 16 = 0)
    (hCapOvf : pl.isUndefWeakTarget (.sym rrCapOverflowSym false) = false)
    (hAllocErr : pl.isUndefWeakTarget (.sym rrAllocErrSym false) = false)
    (hNoShimU : pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false)
    (hAllocU : pl.isUndefWeakTarget (.sym rustAllocSym false) = false)
    (hMemsetU : pl.isUndefWeakTarget (.sym "memset" false) = false)
    (hMemmoveU : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hDeallocU : pl.isUndefWeakTarget (.sym rustDeallocSym false) = false)
    (hMemsetGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym "memset" false)) .discarded
      (AsmCore.leBytes64 (pl.targetBase (.sym "memset" false))))
    (hMemmoveGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym "memmove" false)) .discarded
      (AsmCore.leBytes64 (pl.targetBase (.sym "memmove" false))))
    (hNoShimSpec : FnSpecAt runCfg (pl.targetBase (.sym rustNoAllocShimSym false)) ctx
      (rustNoAllocShimFnSpec tls))
    (hAllocSpec : ∀ size align nb lu lt sc',
      FnSpecAt runCfg (pl.targetBase (.sym rustAllocSym false)) ctx
        (rustAllocFnSpec M size align nb lu lt sc' allocStackNeed tls))
    (hMemsetSpec : ∀ dst b n,
      FnSpecAt runCfg (pl.targetBase (.sym "memset" false)) ctx
        (memsetUninitFnSpec dst b n memsetStackNeed tls))
    (hMemmoveSpec : ∀ dst src dstOld srcBs,
      FnSpecAt runCfg (pl.targetBase (.sym "memmove" false)) ctx
        (memmoveDisjointFnSpec dst src dstOld srcBs memmoveStackNeed tls))
    (hDeallocSpec : ∀ ptr size align nb lu lt sc',
      FnSpecAt runCfg (pl.targetBase (.sym rustDeallocSym false)) ctx
        (rustDeallocFnSpec M ptr size align nb lu lt sc' deallocStackNeed tls))
    (hAllocStack : allocStackNeed + 80 ≤ 2560)
    (hMemsetStack : memsetStackNeed + 80 ≤ 2560)
    (hMemmoveStack : memmoveStackNeed + 80 ≤ 2560)
    (hDeallocStack : deallocStackNeed + 80 ≤ 2560) :
    FnSpecAt runCfg (pl.atomAddr reserveRehashAtom.id) ctx
      (reserveRehashOneFnSpec M mapPtr entries m netBudget liveUsed sc 2560 tls) := by
  have hExt := rrEnvCtx_ext_ok (M := M) (tls := tls)
    hCode hNoExt hCst hCapOvf hAllocErr hNoShimU hAllocU hMemsetU hMemmoveU
    hDeallocU hMemsetGot hMemmoveGot hNoShimSpec hAllocSpec hMemsetSpec hMemmoveSpec hDeallocSpec
    hAllocStack hMemsetStack hMemmoveStack hDeallocStack
  dsimp only at hExt
  have hLower :=
    rINvMs6_NtCsdEy6oEZRVJs_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCs9dx4rxz5byR_18hashbrown_verified13FxBuildHasherE0EB1FLowerCert
      hExt
  refine FnSpec.of_wpFnTerm_ctx hLower fun ab args _ => ?_
  dsimp only [reserveRehashOneFnSpec, reserveRehashOneV4Spec]
  split
  · rename_i p add a2 fall a4 a5
    refine X86.Entails.trans (X86.sepConj_mono_left _ hCstRo) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜p = mapPtr ∧ add = 1#64 ∧ fall.truncate 8 = 1#8 ∧
        M.liveCost entries ≤ liveUsed ∧ liveUsed ≤ netBudget ∧
        (reserveRehashWillResize entries = true →
          entries.length ≤ 2 ^ 29 ∧
          liveUsed + M.cost (tableAllocBytes16 (reserveRehashNextBuckets entries)) ≤ netBudget)⌝ ∗
      (X86.ptsTo (pl.atomAddr cst16_off0AtomId) .discarded cst16_off0Atom.bytes ∗
       midAllocaRes x86V4Arch.logic rrFn.allocas ab ∗
       U64MapOwn M.Block mapPtr entries m ∗ M.Pool netBudget liveUsed (liveTableCount entries) sc)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hp, hadd, hfall, hLiveLe, hUsedLe, hBudResize⟩ => ?_
    subst hp; subst hadd
    have hAllocaSplit : midAllocaRes x86V4Arch.logic rrFn.allocas ab =
        (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 24) := by
      have hAl : rrFn.allocas = [{ size := 24, align := 8 }] := rfl
      rw [hAl]
      simp only [midAllocaRes, midAllocaResAux]
      change (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 24 ∗ X86.emp)) = _
      rw [X86.sepConj_emp]
    rw [hAllocaSplit]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗
      (X86.ptsTo (pl.atomAddr cst16_off0AtomId) .discarded cst16_off0Atom.bytes ∗
       X86.ptsToUninit (ab 0) 24 ∗
       U64MapOwn M.Block p entries m ∗ M.Pool netBudget liveUsed (liveTableCount entries) sc)) ?_
    refine X86.pure_sepConj_elim_left fun hab0 => ?_
    have hPureAl : (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 24) =
        X86.ptsToUninit (ab 0) 24 := by
      rw [X86.pure_eq_emp_of_true hab0, X86.emp_sepConj]
    simp only [hPureAl]
    conv => lhs; simp only [U64MapOwn]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (∃ₛ hOld : RawMapHdr,
        ⌜p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + 32 ≤ 2 ^ 64 ∧
          SwissTableInv16 entries hOld.growthLeft.toNat hOld.items.toNat ∧
          Pure.RefinesAssocMap entries m⌝ ∗
        rawMapHdrOwn p .full hOld ∗ TableBackingOwn M.Block hOld entries) ∗
      (X86.ptsTo (pl.atomAddr cst16_off0AtomId) .discarded cst16_off0Atom.bytes ∗
       X86.ptsToUninit (ab 0) 24 ∗ M.Pool netBudget liveUsed (liveTableCount entries) sc)) ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.sepExists_elim fun hOld => ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + 32 ≤ 2 ^ 64 ∧
        SwissTableInv16 entries hOld.growthLeft.toNat hOld.items.toNat ∧
        Pure.RefinesAssocMap entries m⌝ ∗
      (X86.ptsTo (pl.atomAddr cst16_off0AtomId) .discarded cst16_off0Atom.bytes ∗
       X86.ptsToUninit (ab 0) 24 ∗ rawMapHdrOwn p .full hOld ∗
       TableBackingOwn M.Block hOld entries ∗ M.Pool netBudget liveUsed (liveTableCount entries) sc)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hMapNe, hMapAlign, hMapBound, hOldInv, hOldRef⟩ => ?_
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
        (X86.sepConj_mono (tableBackingOwn_bucketMask_eq M.Block hOld entries) X86.Entails.rfl)))) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜hOld.bucketMask = if entries.isEmpty then 0#64 else BitVec.ofNat 64 (entries.length - 1)⌝ ∗
      (X86.ptsTo (pl.atomAddr cst16_off0AtomId) .discarded cst16_off0Atom.bytes ∗
       X86.ptsToUninit (ab 0) 24 ∗ rawMapHdrOwn p .full hOld ∗
       TableBackingOwn M.Block hOld entries ∗ M.Pool netBudget liveUsed (liveTableCount entries) sc)) ?_
    refine X86.pure_sepConj_elim_left fun hMaskVal => ?_
    have hItemsEq : hOld.items.toNat = entries.countP Pure.BucketEntry.isFull := by
      rcases hOldInv with ⟨rfl, _, h0⟩ | ⟨_, _, _, _, hIt, _, _, _⟩
      · simpa using h0
      · exact hIt
    have hItemsLt30 : hOld.items.toNat < 2 ^ 30 := by
      rcases hOldInv with ⟨rfl, _, h0⟩ | ⟨kOld, hkOld2, hkOld30, _, _, hCap, _, _⟩
      · omega
      · have hfc := fullCapacity_lt_pow2_16 hkOld2
        have hle30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
        omega
    have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hNoOvf : decide (2 ^ 64 ≤ (1#64 : BitVec 64).toNat + hOld.items.toNat) = false :=
      decide_eq_false (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega)
    have hAddComm : 1#64 + hOld.items = hOld.items + 1#64 := BitVec.add_comm _ _
    have hFullCapCalc :
        (if BitVec.ult hOld.bucketMask 8#64 = true then hOld.bucketMask
         else ((hOld.bucketMask + 1#64) &&& 0xfffffffffffffff8#64) -
           ((hOld.bucketMask + 1#64) >>> ((BitVec.ofNat 64 (3#8).toNat).toNat % 64))) =
        BitVec.ofNat 64 (fullCapacity entries.length) := by
      have hShr3 : (BitVec.ofNat 64 (3#8).toNat).toNat % 64 = 3 := rfl
      rw [hShr3]
      rcases hOldInv with ⟨rfl, _, _⟩ | ⟨kOld, hkOld2, hkOld30, hLen, _, _, _, _⟩
      · simp only [List.isEmpty_nil, ↓reduceIte] at hMaskVal
        rw [hMaskVal]; decide
      · have hNE : entries.isEmpty = false := by
          cases entries with
          | nil => simp at hLen; have := Nat.pow_pos (a := 2) (n := kOld) (by omega); omega
          | cons _ _ => rfl
        simp only [hNE, Bool.false_eq_true, ↓reduceIte, hLen] at hMaskVal
        rw [hMaskVal, hLen]
        have hFC := fullCapacity16_x86_mask hkOld2 hkOld30
        dsimp only at hFC
        by_cases hLt8 : BitVec.ult (BitVec.ofNat 64 (2 ^ kOld - 1)) 8#64 = true
        · have hLt : BitVec.ofNat 64 (2 ^ kOld - 1) < 8#64 := BitVec.ult_iff_lt.mp hLt8
          simp only [hLt8, ↓reduceIte]; rw [ite_eq_left hLt] at hFC; exact hFC
        · have hNLt : ¬(BitVec.ofNat 64 (2 ^ kOld - 1) < 8#64) := fun h => hLt8 (BitVec.ult_iff_lt.mpr h)
          have hF : BitVec.ult (BitVec.ofNat 64 (2 ^ kOld - 1)) 8#64 = false := by
            cases h : BitVec.ult (BitVec.ofNat 64 (2 ^ kOld - 1)) 8#64
            · rfl
            · exact False.elim (hLt8 h)
          simp only [hF, Bool.false_eq_true, ↓reduceIte]; rw [ite_eq_right hNLt] at hFC; exact hFC
    have hOldCapLt : fullCapacity entries.length < 2 ^ 64 := by
      rcases hOldInv with ⟨rfl, _, _⟩ | ⟨kOld, hkOld2, hkOld30, hLen, _, _, _, _⟩
      · decide
      · rw [hLen, fullCapacity_pow2_eq hkOld2]
        have : 2 ^ (kOld - 3) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by omega) (by omega)
        have h7 : 7 * 2 ^ 27 < 2 ^ 31 := by decide
        have h31 : 2 ^ 31 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
        split <;> omega
    have hHalfCap : BitVec.ofNat 64 (fullCapacity entries.length) >>> 1 =
        BitVec.ofNat 64 (fullCapacity entries.length / 2) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hOldCapLt, Nat.mod_eq_of_lt (by omega : fullCapacity entries.length / 2 < 2 ^ 64),
        Nat.shiftRight_eq_div_pow]
    have hItemsAdd1 : (hOld.items + 1#64).toNat = entries.countP Pure.BucketEntry.isFull + 1 := by
      rw [BitVec.toNat_add, hItemsEq, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    -- Step Block 0 (`items + 1`, no overflow) -> Block 1 (`fullCap`, `willResize` branch)!
    dsimp only [wpFnTerm]
    change _ ⊢ wpBlockTerm x86V4Arch .erased _ _ rrFn ab _ _ _ 0 _
    dsimp only [rawMapHdrOwn, X86.ptsToU64]
    prog_steps_block
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte,
      evalOvfPred, W.bits, hNoOvf, Bool.false_eq_true, ↓reduceIte, hAddComm]
    prog_steps_block
    simp only [Bool.false_eq_true, ↓reduceIte, evalBinOp, W.bits, hFullCapCalc, hHalfCap]
    have hCmpLe :
        (hOld.items + 1#64).ule (BitVec.ofNat 64 (fullCapacity entries.length / 2)) =
        decide (entries.countP Pure.BucketEntry.isFull + 1 ≤ fullCapacity entries.length / 2) := by
      simp only [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : fullCapacity entries.length / 2 < 2 ^ 64), hItemsAdd1]
    by_cases hResize : reserveRehashWillResize entries = true
    · -- Path B (`resize` -> Block 2)!
      have hNotLe : ¬(entries.countP Pure.BucketEntry.isFull + 1 ≤ fullCapacity entries.length / 2) := by
        rcases hOldInv with ⟨rfl, _, _⟩ | ⟨kOld, hkOld2, hkOld30, hLen, _, _, _, _⟩
        · simp [fullCapacity]
        · have hNE : entries.isEmpty = false := by
            cases entries with
            | nil => simp at hLen; have := Nat.pow_pos (a := 2) (n := kOld) (by omega); omega
            | cons _ _ => rfl
          simp only [reserveRehashWillResize, hNE, Bool.false_or, decide_eq_true_eq] at hResize
          omega
      have hCondF : decide (entries.countP Pure.BucketEntry.isFull + 1 ≤ fullCapacity entries.length / 2) = false :=
        decide_eq_false hNotLe
      simp only [hCmpLe, hCondF, Bool.false_eq_true, ↓reduceIte]
      refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
      refine X86.Entails.trans (by dsimp only [rawMapHdrOwn, X86.ptsToU64]; sep_perm : _ ⊢
        X86.ptsToUninit (ab 0) 24 ∗ rawMapHdrOwn p .full hOld ∗
        TableBackingOwn M.Block hOld entries ∗ M.Pool netBudget liveUsed (liveTableCount entries) sc) ?_
      have ⟨hLenLe29, hNewBudOk⟩ := hBudResize hResize
      exact rrResizePath_ok (rdxV := a2)
        (Or.inl ⟨rfl, rfl, rfl⟩)
        (fun sz al nb lu lt sc' => Or.inr (Or.inl ⟨rfl, rfl, sz, al, nb, lu, lt, sc', rfl⟩))
        (fun dst b n => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dst, b, n, rfl⟩)))
        (fun ptr sz al nb lu lt sc' => Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ptr, sz, al, nb, lu, lt, sc', rfl⟩))))
        hMapNe hMapAlign hMapBound hOldInv hOldRef hLenLe29 hResize hLiveLe hNewBudOk
    · -- Path A (`rehash_in_place` -> Block 4)!
      have hNotResize : reserveRehashWillResize entries = false := by
        cases h : reserveRehashWillResize entries
        · rfl
        · exact False.elim (hResize h)
      have hLe : entries.countP Pure.BucketEntry.isFull + 1 ≤ fullCapacity entries.length / 2 := by
        rcases hOldInv with ⟨rfl, _, _⟩ | ⟨kOld, hkOld2, hkOld30, hLen, _, _, _, _⟩
        · simp [reserveRehashWillResize] at hNotResize
        · have hNE : entries.isEmpty = false := by
            cases entries with
            | nil => simp at hLen; have := Nat.pow_pos (a := 2) (n := kOld) (by omega); omega
            | cons _ _ => rfl
          simp only [reserveRehashWillResize, hNE, Bool.false_or, decide_eq_false_iff_not, Nat.not_lt] at hNotResize
          exact hNotResize
      have hLiveCnt1 : liveTableCount entries = 1 := by
        rcases hOldInv with ⟨rfl, _, _⟩ | ⟨kOld, _, _, hLen, _, _, _, _⟩
        · simp [reserveRehashWillResize] at hNotResize
        · have hNE : entries.isEmpty = false := by
            cases entries with
            | nil => simp at hLen; have := Nat.pow_pos (a := 2) (n := kOld) (by omega); omega
            | cons _ _ => rfl
          simp [liveTableCount, hNE]
      have hCondT : decide (entries.countP Pure.BucketEntry.isFull + 1 ≤ fullCapacity entries.length / 2) = true :=
        decide_eq_true hLe
      simp only [hCmpLe, hCondT, ↓reduceIte]
      rw [hLiveCnt1]
      refine X86.Entails.trans (by dsimp only [rawMapHdrOwn, X86.ptsToU64]; sep_perm : _ ⊢
        X86.ptsTo (pl.atomAddr cst16_off0AtomId) .discarded cst16_off0Atom.bytes ∗
        X86.ptsToUninit (ab 0) 24 ∗ rawMapHdrOwn p .full hOld ∗
        TableBackingOwn M.Block hOld entries ∗ M.Pool netBudget liveUsed 1 sc) ?_
      exact rrInPlaceConvert_ok
        (by simp [show (5 = 1) = False by decide, show (5 = 2) = False by decide,
              show (5 = 3) = False by decide, show (5 = 4) = False by decide])
        hCstAlign
        (fun dst src dstOld srcBs => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dst, src, dstOld, srcBs, rfl⟩))))
        hMapNe hMapAlign hMapBound hOldInv hOldRef hNotResize
  · exact X86.Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (X86.pure_sepConj_elim_left False.elim)

end CaseStudies.Hashbrown.X86
