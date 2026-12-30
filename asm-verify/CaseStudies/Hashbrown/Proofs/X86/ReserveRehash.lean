/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.RehashPure16
import CaseStudies.Hashbrown.Proofs.X86.RehashInPlacePure16
import CaseStudies.Hashbrown.Generated.X86.HbReserveRehashCerts
import ProofLib.X86.Program.Tiers

/-!
# ProofLib V5 Machine-Code Proof of `RawTable::reserve_rehash` (x86-64 SSE2 16-Byte Groups)

Proves `reserveRehash_fnSpecAt` over the kernel-verified 4-shard `reserve_rehash` certificate
(`HbReserveRehashCerts`), covering both paths:
- **Path A (`rehash_in_place`, Blocks `4..6, 26..45`)**: converts special/full control bytes via
  SSE2 `pcmpgtb` + `por`, mirrors via disjoint GOT `memmove`, and relocates unplaced entries
  in-place using `is_in_same_group`, move-to-empty, and swap-with-deleted transitions.
- **Path B (`resize`, Blocks `2..3, 7..25, 48..49`)**: computes `capacityToBuckets`, allocates via
  `__rust_alloc`, initializes control bytes via GOT `memset`, migrates all live entries with SSE2
  16-byte group scanning, updates `RawMapHdr`, and deallocates the old backing table via
  `__rust_dealloc` when previously allocated.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbReserveRehashCerts
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

private abbrev rrCert : X86AtomCert :=
  rINvMs6_NtCsdEy6oEZRVJs_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCs9dx4rxz5byR_18hashbrown_verified13FxBuildHasherE0EB1FCert

private abbrev rrFn : V4Fn := rrCert.toMidFn.fn

@[expose] public def rrCapOverflowSym : String :=
  "_RNvMNtCsdEy6oEZRVJs_9hashbrown3rawNtB2_11Fallibility17capacity_overflow"

@[expose] public def rrAllocErrSym : String :=
  "_RNvMNtCsdEy6oEZRVJs_9hashbrown3rawNtB2_11Fallibility9alloc_err"

private theorem wpOps_pure_step {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {op : CorePureOp} {args : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {P : Prop_}
    (h : A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit rest
      (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) op (envGetList env args) :: env) k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.pure op args :: rest) env k) := by
  rw [wpOps, wpOp_pure_erased_eq]; exact h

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

private theorem rrBlk46_47_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop} :
    PostB [.int .w64 0xffffffffffffffff#64] ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 46 [] := by
  prog_steps_block
  prog_steps_block
  exact X86.Entails.rfl

private theorem rrBlk47_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {v : BitVec 64} :
    PostB [.int .w64 v] ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 47 [.int .w64 v] := by
  prog_steps_block
  exact X86.Entails.rfl

private theorem rrAlloca24_split (a : BitVec 64) :
    X86.ptsToUninit a 24 =
      (X86.ptsToUninit a 8 ∗ X86.ptsToUninit (a + 8#64) 8 ∗ X86.ptsToUninit (a + 16#64) 8) := by
  rw [show (24 : Nat) = 8 + 16 from rfl, X86.ptsToUninit_add (by omega)]
  rw [show (16 : Nat) = 8 + 8 from rfl, X86.ptsToUninit_add (by omega)]
  simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]

private theorem rrAlloca8_split4 (a : BitVec 64) :
    X86.ptsToUninit a 8 = (X86.ptsToUninit a 4 ∗ X86.ptsToUninit (a + 4#64) 4) := by
  rw [show (8 : Nat) = 4 + 4 from rfl, X86.ptsToUninit_add (by omega)]

private theorem rrAlloca_to_uninit24 (a : BitVec 64) (v0 v8 v16 : BitVec 64) :
    X86.ptsTo a .full (AsmCore.leBytes64 v0) ∗
    X86.ptsTo (a + 8#64) .full (AsmCore.leBytes64 v8) ∗
    X86.ptsTo (a + 16#64) .full (AsmCore.leBytes64 v16) ⊢
      |==> X86.ptsToUninit a 24 := by
  rw [rrAlloca24_split]
  have h0 : X86.ptsTo a .full (AsmCore.leBytes64 v0) ⊢ |==> X86.ptsToUninit a 8 := by
    simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit a (AsmCore.leBytes64 v0)
  have h8 : X86.ptsTo (a + 8#64) .full (AsmCore.leBytes64 v8) ⊢ |==> X86.ptsToUninit (a + 8#64) 8 := by
    simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (a + 8#64) (AsmCore.leBytes64 v8)
  have h16 : X86.ptsTo (a + 16#64) .full (AsmCore.leBytes64 v16) ⊢ |==> X86.ptsToUninit (a + 16#64) 8 := by
    simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (a + 16#64) (AsmCore.leBytes64 v16)
  refine X86.Entails.trans (X86.sepConj_mono h0 (X86.sepConj_mono h8 h16)) ?_
  refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.bupd_sepConj _ _)) (X86.bupd_sepConj _ _)

/-- Path B epilogue: Blocks `48 -> (49 -> 46) / 47 -> ret 0xffffffffffffffff#64`. -/
private theorem rrResizeBlk48_49_ok
    {M : HbAllocModel} {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mapPtr : BitVec 64} {oldEntries newEntries : List Pure.BucketEntry} {m : CliMap}
    {hOld : RawMapHdr} {newBase newCtrl : BitVec 64} {kNew netBudget liveUsed : Nat} {sc : Bool}
    {u0 u1 u2 : Val}
    (hDeallocCall : ∀ ptr sz al nb lu lt sc', envCtx.calls 7 ccSysv6 (rustDeallocV4Spec M ptr sz al nb lu lt sc'))
    (hMapNe : mapPtr ≠ 0#64) (hMapAlign : mapPtr.toNat % 8 = 0) (hMapBound : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hOldInv : SwissTableInv16 oldEntries hOld.growthLeft.toNat hOld.items.toNat)
    (hNewK2 : 2 ≤ kNew) (hNewK30 : kNew ≤ 30)
    (hNewLen : newEntries.length = 2 ^ kNew)
    (hNextBuckets : reserveRehashNextBuckets oldEntries = 2 ^ kNew)
    (hWillResize : reserveRehashWillResize oldEntries = true)
    (hNewNoDel : newEntries.countP Pure.BucketEntry.isDeleted = 0)
    (hNewSw : SwissTableInv16 newEntries (fullCapacity (2 ^ kNew) - hOld.items.toNat) hOld.items.toNat)
    (hNewRef : Pure.RefinesAssocMap newEntries m)
    (hOldItemsLtCap : hOld.items.toNat < fullCapacity (2 ^ kNew))
    (hNewBaseNe : newBase ≠ 0#64) (hNewBaseAlign : newBase.toNat % 16 = 0)
    (hNewCtrlEq : newCtrl = newBase + BitVec.ofNat 64 (16 * 2 ^ kNew))
    (hNewBaseVa : newBase.toNat + tableAllocBytes16 (2 ^ kNew) ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hNewBase64 : newBase.toNat + tableAllocBytes16 (2 ^ kNew) ≤ 2 ^ 64)
    (hLiveLe : M.liveCost oldEntries ≤ liveUsed)
    (hNewUsedLe : liveUsed + M.cost (tableAllocBytes16 (2 ^ kNew)) ≤ netBudget) :
    let Post := (reserveRehashOneV4Spec M mapPtr oldEntries m netBudget liveUsed sc).post
      [.int .w64 mapPtr, .int .w64 1#64, .int .w64 0#64, .int .w64 1#64, .int .w64 0#64, .int .w64 0#64]
    let PostB := fun rets => |==> (X86.ptsToUninit (ab 0) 24 ∗ Post rets)
    let newFullCap : BitVec 64 := BitVec.ofNat 64 (fullCapacity (2 ^ kNew))
    let newMask : BitVec 64 := BitVec.ofNat 64 (2 ^ kNew - 1)
    let postUsedMid := liveUsed + M.cost (tableAllocBytes16 (2 ^ kNew))
    X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
    X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
    X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
    rawMapHdrOwn mapPtr .full hOld ∗
    TableBackingOwn M.Block hOld oldEntries ∗
    M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
    TableBucketsOwn newCtrl newEntries ∗
    X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗
    M.Pool netBudget postUsedMid (liveTableCount oldEntries + 1) sc ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 48
        [u0, .int .w64 mapPtr, .int .w64 hOld.ctrl, u1, u2, .int .w64 newMask, .int .w64 hOld.bucketMask,
         .int .w64 newCtrl] := by
  intro Post PostB newFullCap newMask postUsedMid
  have hNewGr : (newFullCap - hOld.items).toNat = fullCapacity (2 ^ kNew) - hOld.items.toNat := by
    have hLe30 : 2 ^ kNew ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hNewK30
    have h30 : 2 ^ 30 = 1073741824 := by decide
    have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hCapLt : fullCapacity (2 ^ kNew) < 2 ^ kNew := fullCapacity_lt_pow2_16 hNewK2
    rw [BitVec.toNat_sub, show newFullCap = BitVec.ofNat 64 (fullCapacity (2 ^ kNew)) from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : fullCapacity (2 ^ kNew) < 2 ^ 64)]
    have hSub : 2 ^ 64 - hOld.items.toNat + fullCapacity (2 ^ kNew) =
        (fullCapacity (2 ^ kNew) - hOld.items.toNat) + 2 ^ 64 := by omega
    rw [hSub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hNewCtrlToNat : newCtrl.toNat = newBase.toNat + 16 * 2 ^ kNew := by
    have ⟨_, _, hSum⟩ := tableAllocBytes16_no_overflow hNewK30
    rw [hNewCtrlEq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 * 2 ^ kNew < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hNewBaseSub : newCtrl - BitVec.ofNat 64 (16 * 2 ^ kNew) = newBase := by
    rw [hNewCtrlEq]; bv_omega
  let h₁ : RawMapHdr :=
    { ctrl := newCtrl, bucketMask := newMask, growthLeft := newFullCap - hOld.items, items := hOld.items }
  -- Unpack `TableBackingOwn` BEFORE stepping Block 48 so both empty & non-empty cases have exact `hOld.bucketMask`!
  have hNewBacking :
      M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
      TableBucketsOwn newCtrl newEntries ∗
      X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ⊢
      TableBackingOwn M.Block h₁ newEntries := by
    have hNewNotEmp : newEntries.isEmpty = false := by
      cases newEntries with
      | nil => simp at hNewLen; have := Nat.pow_pos (a := 2) (n := kNew) (by omega); omega
      | cons _ _ => rfl
    simp only [TableBackingOwn, hNewNotEmp, Bool.false_eq_true, ↓reduceIte, hNewLen, h₁]
    rw [hNewBaseSub]
    exact X86.pure_sepConj_intro_left
      ⟨rfl, hNewBaseNe, hNewBaseAlign, hNewCtrlToNat, hNewBaseVa, hNewBase64⟩ X86.Entails.rfl
  have hNewNe : newEntries ≠ [] := by
    intro hN; subst hN; simp at hNewLen; have := Nat.pow_pos (a := 2) (n := kNew) (by omega); omega
  rcases hOldInv with ⟨rfl, _, _⟩ | ⟨kOld, hkOld2, hkOld30, hOldLenK, _, _, _, _⟩
  · -- Case 1: `oldEntries = []` (`hOld.bucketMask = 0#64`) -> Block 48 jumps to Block 47!
    simp only [TableBackingOwn, List.isEmpty_nil, liveTableCount_nil, Nat.zero_add, ↓reduceIte]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜True ∧ hOld.bucketMask = 0#64 ∧ hOld.growthLeft = 0#64 ∧ hOld.items = 0#64 ∧
        hOld.ctrl ≠ 0#64 ∧ hOld.ctrl.toNat % 16 = 0 ∧ hOld.ctrl.toNat + 16 ≤ 2 ^ 64⌝ ∗
      (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
       X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
       X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
       rawMapHdrOwn mapPtr .full hOld ∗
       X86.ptsTo hOld.ctrl .discarded (List.replicate 16 Pure.TAG_EMPTY) ∗
       M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
       TableBucketsOwn newCtrl newEntries ∗
       X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗
       M.Pool netBudget postUsedMid 1 sc)) ?_
    apply X86.pure_sepConj_elim_left; rintro ⟨_, hOldMask0, _, _, _, _, _⟩
    dsimp only [rawMapHdrOwn]
    prog_steps_block
    simp only [hOldMask0, BitVec.and_self, beq_self_eq_true, ↓reduceIte]
    refine X86.Entails.trans ?_ rrBlk47_ok
    have hBudgetEq : reserveRehashPostLiveUsed M [] liveUsed = postUsedMid := by
      simp [reserveRehashPostLiveUsed, hWillResize, hNextBuckets, HbAllocModel.liveCost, postUsedMid]
    dsimp only [PostB, Post, reserveRehashOneV4Spec]
    rw [hBudgetEq]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
        X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
        X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr)) ∗
      ((X86.ptsTo mapPtr .full (AsmCore.leBytes64 newCtrl) ∗
        X86.ptsTo (mapPtr + 8#64) .full (AsmCore.leBytes64 newMask) ∗
        X86.ptsTo (mapPtr + 16#64) .full (AsmCore.leBytes64 (newFullCap - hOld.items)) ∗
        X86.ptsTo (mapPtr + 24#64) .full (AsmCore.leBytes64 hOld.items)) ∗
       (M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
        TableBucketsOwn newCtrl newEntries ∗
        X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte))) ∗
       M.Pool netBudget postUsedMid 1 sc) ∗
      X86.ptsTo hOld.ctrl .discarded (List.replicate 16 Pure.TAG_EMPTY)) ?_
    refine X86.Entails.trans (X86.sepConj_mono (rrAlloca_to_uninit24 (ab 0) newFullCap hOld.items mapPtr)
      (X86.sepConj_elim_left _ _)) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    refine X86.sepConj_mono X86.Entails.rfl ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ newEntries)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ h₁)
    refine X86.pure_sepConj_intro_left
      ⟨rfl, by omega, hNewNe, by dsimp only [h₁]; omega, hNewNoDel, hMapNe, hMapAlign, hMapBound,
       by dsimp only [h₁]; rw [hNewGr]; exact hNewSw, hNewRef⟩ ?_
    refine X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono hNewBacking X86.Entails.rfl)
  · -- Case 2: `oldEntries.length = 2 ^ kOld` -> Block 48 -> Block 49 (`__rust_dealloc`) -> Block 46 -> 47!
    have hOldNotEmp : oldEntries.isEmpty = false := by
      cases oldEntries with
      | nil => simp at hOldLenK; have := Nat.pow_pos (a := 2) (n := kOld) (by omega); omega
      | cons _ _ => rfl
    simp only [TableBackingOwn, hOldNotEmp, liveTableCount, Bool.false_eq_true, ↓reduceIte, hOldLenK]
    let oldBase := hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)
    let oldReq := tableAllocBytes16 (2 ^ kOld)
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜hOld.bucketMask = BitVec.ofNat 64 (2 ^ kOld - 1) ∧ oldBase ≠ 0#64 ∧
        oldBase.toNat % 16 = 0 ∧ hOld.ctrl.toNat = oldBase.toNat + 16 * 2 ^ kOld ∧
        oldBase.toNat + oldReq ≤ X86.X86_USER_VA_LIMIT.toNat ∧
        oldBase.toNat + oldReq ≤ 2 ^ 64⌝ ∗
      (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
       X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
       X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
       rawMapHdrOwn mapPtr .full hOld ∗
       M.Block oldBase oldReq ∗
       TableBucketsOwn hOld.ctrl oldEntries ∗
       X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ∗
       M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
       TableBucketsOwn newCtrl newEntries ∗
       X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗
       M.Pool netBudget postUsedMid 2 sc)) ?_
    apply X86.pure_sepConj_elim_left; rintro ⟨hOldMaskEq, hOldBaseNe, _, hOldCtrlNat, _, hOldBase64⟩
    have hOldMaskNe0 : (hOld.bucketMask &&& hOld.bucketMask == 0#64) = false := by
      have hPow30 : 2 ^ 30 = 1073741824 := by decide
      have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
      have hGe4 : 4 ≤ 2 ^ kOld := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) hkOld2
        have h4 : 2 ^ 2 = 4 := by decide
        omega
      have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [BitVec.and_self, beq_eq_false_iff_ne, hOldMaskEq]
      intro h0
      have hT : (BitVec.ofNat 64 (2 ^ kOld - 1)).toNat = 0 := by rw [h0]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hT; omega
    have hOldReqDecomp := tableAllocBytes16_no_overflow hkOld30
    have hOldBucketsLe : 16 * oldEntries.length ≤ 2 ^ 64 := by
      rw [hOldLenK]; have hPow64 : 2 ^ 36 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega); omega
    have hOldToUninit :
        TableBucketsOwn hOld.ctrl oldEntries ∗
        X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ⊢
          |==> X86.ptsToUninit oldBase oldReq := by
      have hB := tableBucketsOwn_to_uninit hOld.ctrl oldEntries hOldBucketsLe
      rw [hOldLenK] at hB
      have hCLen : (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)).length = 2 ^ kOld + 16 :=
        mirrorCtrlBytes16_length (by simp [hOldLenK]) (pow2_ge_four_cases hkOld2)
      have hC : X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ⊢
          |==> X86.ptsToUninit hOld.ctrl (2 ^ kOld + 16) := by
        simpa [hCLen] using X86.ptsTo_to_uninit hOld.ctrl
          (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte))
      refine X86.Entails.trans (X86.sepConj_mono hB hC) (X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_))
      have hJoin : X86.ptsToUninit oldBase oldReq =
          (X86.ptsToUninit oldBase (16 * 2 ^ kOld) ∗ X86.ptsToUninit (oldBase + BitVec.ofNat 64 (16 * 2 ^ kOld)) (2 ^ kOld + 16)) := by
        rw [show oldReq = 16 * 2 ^ kOld + (2 ^ kOld + 16) from hOldReqDecomp.2.2.symm]
        exact X86.ptsToUninit_add (by have hPow64 : 2 ^ 36 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega); omega)
      have hAddr : oldBase + BitVec.ofNat 64 (16 * 2 ^ kOld) = hOld.ctrl := by
        dsimp only [oldBase]; bv_omega
      rw [hJoin, hAddr]; exact X86.Entails.rfl
    -- Keep `rawMapHdrOwn` folded until after the 2 alloca loads, then absorb `hOldToUninit` at Block 48's first `.store .w64`!
    prog_steps_block
    dsimp only [rawMapHdrOwn]
    refine ProofLib.V4.Tactics.wpOps_store_bupd_erased (A := x86V4Arch) (a := mapPtr)
      (F := X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
            X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
            X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
            X86.ptsTo (mapPtr + 8#64) .full (AsmCore.leBytes64 hOld.bucketMask) ∗
            X86.ptsTo (mapPtr + 16#64) .full (AsmCore.leBytes64 hOld.growthLeft) ∗
            X86.ptsTo (mapPtr + 24#64) .full (AsmCore.leBytes64 hOld.items) ∗
            M.Block oldBase oldReq ∗
            X86.ptsToUninit oldBase oldReq ∗
            M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
            TableBucketsOwn newCtrl newEntries ∗
            X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗
            M.Pool netBudget postUsedMid 2 sc)
      rfl ?_ ?_
    · have hM0 : X86.ptsTo mapPtr .full (AsmCore.leBytes64 hOld.ctrl) ⊢ |==> X86.ptsToUninit mapPtr 8 := by
        simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit mapPtr (AsmCore.leBytes64 hOld.ctrl)
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (X86.ptsTo mapPtr .full (AsmCore.leBytes64 hOld.ctrl) ∗
         (TableBucketsOwn hOld.ctrl oldEntries ∗
          X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)))) ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono
        (X86.Entails.trans (X86.sepConj_mono hM0 hOldToUninit) (X86.bupd_sepConj _ _)) X86.Entails.rfl) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
      change _ ⊢ (X86.ptsToUninit mapPtr 8 ∗ _)
      sep_perm
    · change (X86.ptsTo mapPtr .full (AsmCore.leBytes64 newCtrl) ∗ _) ⊢ _
      prog_steps_block
      rw [hOldMaskNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- Step Block 49 pure ops up to `.call 7` (`__rust_dealloc(oldBase, oldReq, 16)`)!
      prog_steps_block
      have hOldBaseCalc : hOld.ctrl - ((hOld.bucketMask + 1#64) <<< 4) = oldBase := by
        have hPow30 : 2 ^ 30 = 1073741824 := by decide
        have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
        have hGe4 : 4 ≤ 2 ^ kOld := show 2 ^ 2 ≤ 2 ^ kOld from Nat.pow_le_pow_right (by omega) hkOld2
        have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
        have hB : hOld.bucketMask + 1#64 = BitVec.ofNat 64 (2 ^ kOld) := by
          rw [hOldMaskEq]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 2 ^ kOld - 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
            Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ kOld),
            Nat.mod_eq_of_lt (by omega : 2 ^ kOld < 2 ^ 64)]
        have hS : (BitVec.ofNat 64 (2 ^ kOld) <<< 4) = BitVec.ofNat 64 (16 * 2 ^ kOld) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 2 ^ kOld < 2 ^ 64),
            Nat.shiftLeft_eq, show (2 ^ 4 : Nat) = 16 by decide, Nat.mul_comm]
        rw [hB, hS]
      have hOldReqCalc : ((hOld.bucketMask + 1#64) <<< 4) + hOld.bucketMask + 17#64 = BitVec.ofNat 64 oldReq := by
        have hPow30 : 2 ^ 30 = 1073741824 := by decide
        have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
        have hGe4 : 4 ≤ 2 ^ kOld := show 2 ^ 2 ≤ 2 ^ kOld from Nat.pow_le_pow_right (by omega) hkOld2
        have hPow64 : 2 ^ 36 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
        have hB : hOld.bucketMask + 1#64 = BitVec.ofNat 64 (2 ^ kOld) := by
          rw [hOldMaskEq]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 2 ^ kOld - 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
            Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ kOld),
            Nat.mod_eq_of_lt (by omega : 2 ^ kOld < 2 ^ 64)]
        have hS : (BitVec.ofNat 64 (2 ^ kOld) <<< 4) = BitVec.ofNat 64 (16 * 2 ^ kOld) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 2 ^ kOld < 2 ^ 64),
            Nat.shiftLeft_eq, show (2 ^ 4 : Nat) = 16 by decide, Nat.mul_comm]
        rw [hB, hS, hOldMaskEq]; apply BitVec.eq_of_toNat_eq
        have h17 : (17#64 : BitVec 64).toNat = 17 := rfl
        have h16lt : 16 * 2 ^ kOld < 2 ^ 64 := by omega
        have hMlt : 2 ^ kOld - 1 < 2 ^ 64 := by omega
        have hSum1 : 16 * 2 ^ kOld + (2 ^ kOld - 1) < 2 ^ 64 := by omega
        have hReqLt : oldReq < 2 ^ 64 := by omega
        have hSum2 : 16 * 2 ^ kOld + (2 ^ kOld - 1) + 17 < 2 ^ 64 := by omega
        rw [BitVec.toNat_add, BitVec.toNat_add, h17, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt h16lt, Nat.mod_eq_of_lt hMlt, Nat.mod_eq_of_lt hSum1,
          Nat.mod_eq_of_lt hSum2, Nat.mod_eq_of_lt hReqLt]
        omega
      have hOldReqNat : (BitVec.ofNat 64 oldReq).toNat = oldReq := by
        have hPow64 : 2 ^ 36 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hOldSwissReq : IsSwissTableReq16 oldReq := ⟨kOld, hkOld2, hkOld30, rfl⟩
      have hOldCostLeMid : M.cost oldReq ≤ postUsedMid := by
        have hLc : M.liveCost oldEntries = M.cost oldReq := by
          simp [HbAllocModel.liveCost, hOldNotEmp, hOldLenK, oldReq]
        omega
      refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
        (spec := rustDeallocV4Spec M oldBase (BitVec.ofNat 64 oldReq) 16#64 netBudget postUsedMid 2 sc)
        (F := X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
              X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
              X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
              X86.ptsTo mapPtr .full (AsmCore.leBytes64 newCtrl) ∗
              X86.ptsTo (mapPtr + 8#64) .full (AsmCore.leBytes64 newMask) ∗
              X86.ptsTo (mapPtr + 16#64) .full (AsmCore.leBytes64 (newFullCap - hOld.items)) ∗
              X86.ptsTo (mapPtr + 24#64) .full (AsmCore.leBytes64 hOld.items) ∗
              M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
              TableBucketsOwn newCtrl newEntries ∗
              X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)))
        (hDeallocCall oldBase (BitVec.ofNat 64 oldReq) 16#64 netBudget postUsedMid 2 sc) ?_ ?_
      · dsimp only [envGetList, envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, rustDeallocV4Spec]
        change _ ⊢ ((⌜_⌝ ∗ M.Block oldBase (BitVec.ofNat 64 oldReq).toNat ∗
          X86.ptsToUninit oldBase (BitVec.ofNat 64 oldReq).toNat ∗ M.Pool netBudget postUsedMid 2 sc) ∗ _)
        rw [hOldReqNat]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (M.Block oldBase oldReq ∗ X86.ptsToUninit oldBase oldReq ∗ M.Pool netBudget postUsedMid 2 sc) ∗ _) ?_
        refine X86.sepConj_mono (X86.pure_sepConj_intro_left
          ⟨by simpa [BitVec.add_assoc] using hOldBaseCalc,
           by simpa [BitVec.add_assoc] using hOldReqCalc, rfl, hOldBaseNe, rfl,
           hOldSwissReq, by omega, hOldCostLeMid, hNewUsedLe⟩ X86.Entails.rfl) (by sep_perm)
      · intro rets
        dsimp only [rustDeallocV4Spec]
        change (M.Pool netBudget (postUsedMid - M.cost (BitVec.ofNat 64 oldReq).toNat) (2 - 1) sc ∗ _) ⊢ _
        rw [hOldReqNat]
        prog_steps_block 1; prog_term
        refine X86.Entails.trans ?_ rrBlk46_47_ok
        have hBudgetEq : reserveRehashPostLiveUsed M oldEntries liveUsed =
            postUsedMid - M.cost oldReq := by
          simp [reserveRehashPostLiveUsed, hWillResize, hNextBuckets, HbAllocModel.liveCost,
            hOldNotEmp, hOldLenK, postUsedMid, oldReq]
        dsimp only [PostB, Post, reserveRehashOneV4Spec]
        rw [hBudgetEq]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
            X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
            X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr)) ∗
          ((X86.ptsTo mapPtr .full (AsmCore.leBytes64 newCtrl) ∗
            X86.ptsTo (mapPtr + 8#64) .full (AsmCore.leBytes64 newMask) ∗
            X86.ptsTo (mapPtr + 16#64) .full (AsmCore.leBytes64 (newFullCap - hOld.items)) ∗
            X86.ptsTo (mapPtr + 24#64) .full (AsmCore.leBytes64 hOld.items)) ∗
           (M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
            TableBucketsOwn newCtrl newEntries ∗
            X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte))) ∗
           M.Pool netBudget (postUsedMid - M.cost oldReq) 1 sc)) ?_
        refine X86.Entails.trans (X86.sepConj_mono (rrAlloca_to_uninit24 (ab 0) newFullCap hOld.items mapPtr)
          X86.Entails.rfl) ?_
        refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
        refine X86.sepConj_mono X86.Entails.rfl ?_
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ newEntries)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ h₁)
        refine X86.pure_sepConj_intro_left
          ⟨rfl, by omega, hNewNe, by dsimp only [h₁]; omega, hNewNoDel, hMapNe, hMapAlign, hMapBound,
           by dsimp only [h₁]; rw [hNewGr]; exact hNewSw, hNewRef⟩ ?_
        refine X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono hNewBacking X86.Entails.rfl)

/-! ### Path B helpers: low-16 bitmask, `slt 0`, `h2Tag`, and resize inner probe (Blocks 19/22/23/24/25) -/

private theorem sle_zero_iff_not_getLsbD7 (b : BitVec 8) : (0#8).sle b = !(b.getLsbD 7) := by
  revert b; decide

private theorem fxHash_shr57_trunc8_eq_h2Tag (k : BitVec 64) :
    (Pure.fxHash k >>> 57).truncate 8 = Pure.h2Tag k := by
  rw [← x86_h2Tag_eq k]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Pure.fxHash, Pure.fxState, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
  rw [BitVec.mul_comm k Pure.FX_SEED]
  by_cases h64 : 57 + i < 64
  · have hHi : (Pure.FX_SEED * k).getLsbD (32 + (57 + i)) = false :=
      BitVec.getLsbD_of_ge _ _ (by omega)
    simp [hHi]
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ 57 + i),
      BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ 32 + (57 + i))]

private theorem bvCtz32_go_low16 (v : BitVec 32) :
    ∀ (fuel i : Nat), i + fuel = 32 →
      (∃ k, i ≤ k ∧ k < 16 ∧ v.getLsbD k = true) →
      let res := bvCtz.go v i fuel
      i ≤ res ∧ res < 16 ∧ v.getLsbD res = true ∧ ∀ j, i ≤ j → j < res → v.getLsbD j = false
  | 0, i, hsum, hex => by rcases hex with ⟨k, hik, hk16, _⟩; omega
  | fuel + 1, i, hsum, hex => by
    simp only [bvCtz.go]
    split
    · rename_i ht
      rcases hex with ⟨k, hik, hk16, _⟩
      exact ⟨Nat.le_refl _, by omega, ht, fun _ h1 h2 => by omega⟩
    · rename_i hf
      have hf' : v.getLsbD i = false := by cases h : v.getLsbD i <;> simp_all
      have hex' : ∃ k, i + 1 ≤ k ∧ k < 16 ∧ v.getLsbD k = true := by
        rcases hex with ⟨k, hik, hk16, hk⟩
        by_cases hki : k = i
        · subst hki; rw [hf'] at hk; contradiction
        · exact ⟨k, by omega, hk16, hk⟩
      have ih := bvCtz32_go_low16 v fuel (i + 1) (by omega) hex'
      refine ⟨by omega, ih.2.1, ih.2.2.1, fun j hij hjr => ?_⟩
      by_cases hji : j = i
      · subst hji; exact hf'
      · exact ih.2.2.2 j (by omega) hjr

private theorem bvCtz32_of_low16_ne_zero {r : BitVec 64} (hne : r.truncate 16 ≠ 0#16) :
    let lane := bvCtz (r.truncate 32)
    lane < 16 ∧ (r.truncate 16).getLsbD lane = true ∧
      ∀ j < lane, (r.truncate 16).getLsbD j = false := by
  have hex : ∃ k, 0 ≤ k ∧ k < 16 ∧ (r.truncate 32).getLsbD k = true :=
    Classical.byContradiction fun hno => by
      apply hne; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_zero]
      have hk32 : k < 32 := by omega
      have hfalse : (r.truncate 32).getLsbD k = false := by
        cases h : (r.truncate 32).getLsbD k
        · rfl
        · exfalso; exact hno ⟨k, Nat.zero_le _, hk, h⟩
      simpa [BitVec.getLsbD_setWidth, hk, hk32] using hfalse
  have hspec := bvCtz32_go_low16 (r.truncate 32) 32 0 rfl hex
  have hLt16 : bvCtz (r.truncate 32) < 16 := hspec.2.1
  have hLt32 : bvCtz (r.truncate 32) < 32 := by omega
  refine ⟨hLt16, ?_, fun j hj => ?_⟩
  · have h1 := hspec.2.2.1
    dsimp only [bvCtz] at hLt16 hLt32 ⊢
    rw [BitVec.getLsbD_setWidth]; simp only [hLt16, decide_true, Bool.true_and]
    simpa [BitVec.getLsbD_setWidth, hLt32] using h1
  · have h2 := hspec.2.2.2 j (Nat.zero_le _) hj
    have hj16 : j < 16 := by omega
    have hj32 : j < 32 := by omega
    rw [BitVec.getLsbD_setWidth]; simp only [hj16, decide_true, Bool.true_and]
    simpa [BitVec.getLsbD_setWidth, hj32] using h2

private theorem blsr32_low16_eq {r : BitVec 64} (hne : r.truncate 16 ≠ 0#16) :
    ((((r + 0xffffffffffffffff#64).truncate 32 &&& r.truncate 32).zeroExtend 64).truncate 16) =
      (r.truncate 16) &&& ((r.truncate 16) - 1#16) := by
  have hPos : 0 < (r.truncate 16).toNat :=
    Classical.byContradiction fun h0 => by
      apply hne; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_zero]; omega
  have hSub32 : (r + 0xffffffffffffffff#64).truncate 16 = r.truncate 16 - 1#16 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_setWidth]
    have hFF : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    have h1 : (1#16 : BitVec 16).toNat = 1 := rfl
    rw [hFF, h1]
    have hMod16 : (r.toNat + (2 ^ 64 - 1)) % 2 ^ 64 % 2 ^ 16 = (r.toNat + (2 ^ 64 - 1)) % 2 ^ 16 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 64)]
    rw [hMod16]
    have h16 : (2 ^ 64 - 1) % 2 ^ 16 = 2 ^ 16 - 1 := by decide
    have hA : (r.toNat + (2 ^ 64 - 1)) % 2 ^ 16 = (r.toNat % 2 ^ 16 + (2 ^ 64 - 1) % 2 ^ 16) % 2 ^ 16 :=
      Nat.add_mod _ _ _
    have hPos' : 0 < r.toNat % 2 ^ 16 := by simpa [BitVec.toNat_setWidth] using hPos
    rw [hA, h16]; omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    hi, show i < 32 by omega, show i < 64 by omega, decide_true, Bool.true_and]
  have h1 := congrArg (fun x : BitVec 16 => x.getLsbD i) hSub32
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] at h1
  rw [h1, Bool.and_comm]

/-- Path B Block 19 -> (Block 25 if pad-wrap on `2^kNew < 16` ->) Block 20. -/
private theorem rrResizeBlk19_to_20_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {newEntries : List Pure.BucketEntry} {kNew newGr newIt step : Nat}
    {fxSeed base oldCtrlPos probeMask mapPtr remItems oldCtrl mask r9Val r10Val hash oldMask newCtrl : BitVec 64}
    (hkNew2 : 2 ≤ kNew) (hkNew30 : kNew ≤ 30)
    (hNewLen : newEntries.length = 2 ^ kNew)
    (hNewSw : SwissTableInv16 newEntries newGr newIt)
    (hNewNoDel : newEntries.countP Pure.BucketEntry.isDeleted = 0)
    (hNewGrPos : 0 < newGr)
    (hNewCtrlAlign : newCtrl.toNat % 16 = 0)
    (hStepLt : step < 2 ^ kNew)
    (hPriorNoEmpty : ∀ s < step, ∀ l < 16,
      groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) s) l ≠ Pure.TAG_EMPTY)
    (hProbeNe0 : probeMask ≠ 0#64)
    (hProbeLt16 : probeMask.toNat < 2 ^ 16)
    (hProbeBits : ∀ l < 16, probeMask.getLsbD l = true →
      (groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) step) l).getLsbD 7 = true)
    (hCont : ∀ (dstIdx : Nat) (pLane : Nat) (hDstLt : dstIdx < 2 ^ kNew),
      newEntries[dstIdx]'(by rw [hNewLen]; exact hDstLt) = .empty →
      (2 ^ kNew < 16 ∨
        (step < 2 ^ kNew ∧ pLane < 16 ∧
         (probeGroupPos16 hash (2 ^ kNew) step + pLane) % 2 ^ kNew = dstIdx ∧
         ∀ s < step, ∀ l < 16, groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) s) l ≠ Pure.TAG_EMPTY)) →
      X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 20
          [.int .w64 fxSeed, .int .w64 base, .int .w64 oldCtrlPos, .int .w64 (BitVec.ofNat 64 dstIdx),
           .int .w64 mapPtr, .int .w64 remItems, .int .w64 oldCtrl, .int .w64 mask,
           .int .w64 r9Val, .int .w64 r10Val, .int .w64 (BitVec.ofNat 64 (2 ^ kNew - 1)),
           .int .w64 oldMask, .int .w64 newCtrl]) :
    X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗ F ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 19
        [.int .w64 fxSeed, .int .w64 base, .int .w64 oldCtrlPos, .int .w64 probeMask,
         .int .w64 mapPtr, .int .w64 remItems, .int .w64 oldCtrl, .int .w64 mask,
         .int .w64 r9Val, .int .w64 r10Val, .int .w64 (BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kNew) step)),
         .int .w64 (BitVec.ofNat 64 (2 ^ kNew - 1)), .int .w64 oldMask, .int .w64 newCtrl] := by
  let mbs := mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)
  have hbNew : newEntries.length = 4 ∨ newEntries.length = 8 ∨ 16 ≤ newEntries.length := by
    rw [hNewLen]; exact pow2_ge_four_cases hkNew2
  have hMbsLen : mbs.length = 2 ^ kNew + 16 := by
    simpa [mbs, hNewLen] using mirrorCtrlBytes16_length (List.length_map _) hbNew
  have hPow2Pos : 0 < 2 ^ kNew := Nat.pow_pos (by omega)
  have hPosLt : probeGroupPos16 hash (2 ^ kNew) step < 2 ^ kNew := probeGroupPos16_lt hash hPow2Pos step
  have hCtz := bvCtz_mask16_spec hProbeNe0 hProbeLt16
  let pLane := bvCtz (probeMask.truncate 32)
  have hpLane16 : pLane < 16 := hCtz.1
  have hpLaneOn : probeMask.getLsbD pLane = true := hCtz.2.1
  have hpLaneMsb : (groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) step) pLane).getLsbD 7 = true :=
    hProbeBits pLane hpLane16 hpLaneOn
  let cand := (probeGroupPos16 hash (2 ^ kNew) step + pLane) % 2 ^ kNew
  have hCandLt : cand < 2 ^ kNew := Nat.mod_lt _ hPow2Pos
  have hCandBv :
      ((BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kNew) step) +
        (BitVec.ofNat 32 pLane).zeroExtend 64) &&& BitVec.ofNat 64 (2 ^ kNew - 1)) =
        BitVec.ofNat 64 cand := by
    have hZext : (BitVec.ofNat 32 pLane).zeroExtend 64 = BitVec.ofNat 64 pLane := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : pLane < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : pLane < 2 ^ 64)]
    rw [hZext]
    exact bucket_idx_x86_eq hkNew2 hkNew30 hPosLt hpLane16
  -- Step Block 19 up to `.load .w8` at `newCtrl + cand`
  prog_enter
  repeat prog_pure
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) (by
    simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, W.bits]
    have hNe32 := (mask16_trunc32_ne_zero_iff hProbeLt16).mpr hProbeNe0
    rwa [BitVec.and_self] at hNe32) ?_
  prog_steps_block
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte]
  have hCandAddr : (newCtrl + (((BitVec.ofNat 32 pLane).zeroExtend 64 +
      BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kNew) step)) &&& BitVec.ofNat 64 (2 ^ kNew - 1))) =
      newCtrl + BitVec.ofNat 64 cand := by
    rw [BitVec.add_comm ((BitVec.ofNat 32 pLane).zeroExtend 64), hCandBv]
  refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch)
    (base := newCtrl) (idx := cand) (bs := mbs) (F := F)
    (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, 
        Option.getD_some, Val.as64, W.bits]
      exact hCandAddr)
    (by simp only [MemW.bytes, hMbsLen]; omega) ?_
  have hByteAtCand : mbs[cand]'(by rw [hMbsLen]; omega) = (newEntries[cand]'(by omega)).ctrlByte := by
    have h0 := mirrorCtrlBytes16_getElem_groupLaneByte16 hbNew (pos := cand) (lane := 0) (by omega) (by omega)
    simp only [Nat.add_zero, hNewLen] at h0
    have hGL : groupLaneByte16 newEntries cand 0 = (newEntries[cand]'(by omega)).ctrlByte := by
      unfold groupLaneByte16
      simp only [Nat.add_zero, hNewLen, Nat.mod_eq_of_lt hCandLt]
      split
      · exfalso; rename_i hPad; omega
      · simp [List.getElem?_eq_getElem (by omega : cand < newEntries.length)]
    simpa [mbs, hGL] using h0
  have hDecCand : Val.decodeLE .w8 ((mbs.drop cand).take 1) = .int .w8 (newEntries[cand]'(by omega)).ctrlByte := by
    have hTk : (mbs.drop cand).take 1 = [(newEntries[cand]'(by omega)).ctrlByte] := by
      apply List.ext_getElem (by simp [List.length_take, List.length_drop, hMbsLen]; omega)
      intro j hj1 _
      have hj0 : j = 0 := by simp at hj1; omega
      subst hj0; simp [List.getElem_take, List.getElem_drop, hByteAtCand]
    rw [hTk]; rfl
  simp only [MemW.bytes]
  rw [hDecCand]
  prog_steps_block
  simp only [
    W.bits,
    L2.cmpPredInvert, evalCmpPred]
  rw [BitVec.add_comm ((BitVec.ofNat 32 pLane).zeroExtend 64), hCandBv]
  -- Case split on `(0#8).sle ctrlByte` i.e. `!(ctrlByte.getLsbD 7)`
  simp only [sle_zero_iff_not_getLsbD7]
  cases hMsb : (newEntries[cand]'(by omega)).ctrlByte.getLsbD 7
  · -- `ctrlByte.getLsbD 7 = false` -> `!false = true` -> Block 25!
    -- This is ONLY possible when `2 ^ kNew < 16`!
    have hSmall : 2 ^ kNew < 16 := Classical.byContradiction fun hGe => by
      have hGe16 : 16 ≤ newEntries.length := by omega
      have hNoPad : ¬ isPadLane16 newEntries.length (probeGroupPos16 hash (2 ^ kNew) step) pLane := by
        simp [isPadLane16]; omega
      have hGL : groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) step) pLane =
          (newEntries[cand]'(by omega)).ctrlByte := by
        unfold groupLaneByte16
        simp only [hNewLen, hGe, false_and, ↓reduceIte]
        rw [List.getElem?_eq_getElem (by omega : cand < newEntries.length)]
        rfl
      rw [hGL, hMsb] at hpLaneMsb; cases hpLaneMsb
    simp only [Bool.not_false, ↓reduceIte]
    -- Block 25: aligned load 16 bytes at `newCtrl + 0`, `pmovmskb`, `ctz32`!
    wp_erased_enter_l2
    repeat' wp_erased_pure
    have hAlign0 : (newCtrl &&& 15#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl,
        Nat.and_two_pow_sub_one_eq_mod _ 4]; exact hNewCtrlAlign
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) ?_ ?_
    · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
        hAlign0, beq_self_eq_true]
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch)
      (base := newCtrl) (idx := 0) (bs := mbs) (F := F)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64, BitVec.add_zero])
      (by simp only [MemW.bytes, hMbsLen]; omega) ?_
    have hSlice0Len : ((mbs.drop 0).take 16).length = 16 := by
      simp [List.length_take, hMbsLen]
    have hDec128 : Val.decodeLE .w128 ((mbs.drop 0).take 16) =
        .v128 (AsmCore.word128OfBytesLE ((mbs.drop 0).take 16) 0) := rfl
    simp only [MemW.bytes]
    rw [hDec128]
    suffices hGen0 : ∀ (mStart : BitVec 64),
        mStart = _root_.X86.computePmovmskbAux (AsmCore.word128OfBytesLE ((mbs.drop 0).take 16) 0) 16 0#64 →
        X86.ptsTo newCtrl .full mbs ∗ F ⊢ _ by
      exact hGen0 _ rfl
    intro mStart hmStartEq
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 (AsmCore.word128OfBytesLE ((mbs.drop 0).take 16) 0)]) (out := .int .w64 mStart)
      rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hmStartEq.symm)) ?_
    have hmStartLt : mStart.toNat < 2 ^ 16 := by rw [hmStartEq]; exact pmovmskb_lt_65536 _
    -- Because `0 < newGr` and `newEntries.countP isDeleted = 0`, some `eIdx < 2^kNew` is `.empty`!
    have hExEmpty : ∃ j, ∃ hj : j < 2 ^ kNew, newEntries[j]'(by rw [hNewLen]; exact hj) = .empty := by
      have hPart := countP_bucketEntry_partition16 newEntries
      have hCapLt : fullCapacity (2 ^ kNew) < 2 ^ kNew := fullCapacity_lt_pow2_16 hkNew2
      have hEmpPos : 0 < newEntries.countP Pure.BucketEntry.isEmpty := by
        rcases hNewSw with ⟨hNil, _, _⟩ | ⟨k', _, _, hLk', hSum', hCnt, _, _⟩
        · simp [hNil] at hNewLen; omega
        · have hEqB : 2 ^ k' = 2 ^ kNew := by omega
          have h1 : newIt + newGr ≤ fullCapacity (2 ^ k') := by omega
          rw [hEqB] at h1; omega
      obtain ⟨j, hj, hEmptyJ⟩ : ∃ j, ∃ hj : j < newEntries.length, (newEntries[j]'hj).isEmpty = true :=
        Classical.byContradiction fun hNo => by
          have hZero : newEntries.countP Pure.BucketEntry.isEmpty = 0 := by
            rw [List.countP_eq_zero]; intro e he
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
            intro hT; exact hNo ⟨j, hj, hT⟩
          omega
      refine ⟨j, by omega, ?_⟩
      cases hE : newEntries[j]'hj <;> simp [Pure.BucketEntry.isEmpty, hE] at hEmptyJ ⊢
    obtain ⟨jEmp, hjEmpLt, hjEmpEq⟩ := hExEmpty
    have hmStartBit : ∀ j (hj : j < 2 ^ kNew),
        mStart.getLsbD j = (newEntries[j]'(by rw [hNewLen]; exact hj)).ctrlByte.getLsbD 7 := by
      intro j hj
      have hj16 : j < 16 := by omega
      have h1 := matchEmptyOrDeletedMask16_getLsbD hSlice0Len (i := j) (by omega)
      simp only [hj16, ↓reduceDIte] at h1
      have h2 := mirrorCtrlBytes16_slice16_getElem hbNew (pos := 0) (lane := j) (by rw [hNewLen]; exact hPow2Pos) hj16
      simp only [hNewLen] at h2
      have hGL : groupLaneByte16 newEntries 0 j = (newEntries[j]'(by rw [hNewLen]; exact hj)).ctrlByte := by
        unfold groupLaneByte16
        simp only [Nat.zero_add, hNewLen, Nat.mod_eq_of_lt hj]
        split
        · exfalso; rename_i hPad; omega
        · simp [List.getElem?_eq_getElem (by omega : j < newEntries.length)]
      rw [hmStartEq, h1, h2, hGL]
    have hmStartNe0 : mStart ≠ 0#64 := by
      intro h0
      have hBit := hmStartBit jEmp hjEmpLt
      rw [h0, BitVec.getLsbD_zero, hjEmpEq] at hBit
      simp [Pure.BucketEntry.ctrlByte, Pure.TAG_EMPTY] at hBit
    have hCtz0 := bvCtz_mask16_spec hmStartNe0 hmStartLt
    let dst0 := bvCtz (mStart.truncate 32)
    have hdst0Lt : dst0 < 2 ^ kNew := Classical.byContradiction fun hGe => by
      have hFalse := hCtz0.2.2 jEmp (by omega)
      rw [hmStartBit jEmp hjEmpLt, hjEmpEq] at hFalse
      simp [Pure.BucketEntry.ctrlByte, Pure.TAG_EMPTY] at hFalse
    have hdst0Empty : newEntries[dst0]'(by rw [hNewLen]; exact hdst0Lt) = .empty := by
      have hMsb0 : (newEntries[dst0]'(by rw [hNewLen]; exact hdst0Lt)).ctrlByte.getLsbD 7 = true := by
        rw [← hmStartBit dst0 hdst0Lt]; exact hCtz0.2.1
      cases hE : newEntries[dst0]'(by rw [hNewLen]; exact hdst0Lt) with
      | empty => rfl
      | full k' v' =>
        exfalso
        have hM : (Pure.BucketEntry.full k' v').ctrlByte.getLsbD 7 = true := by simpa [hE] using hMsb0
        have hF := h2Tag_msb_false k'
        simp only [Pure.BucketEntry.ctrlByte] at hM; rw [hF] at hM; cases hM
      | deleted =>
        exfalso
        have hMem : Pure.BucketEntry.deleted ∈ newEntries := hE ▸ List.getElem_mem (by omega)
        have hPos : 0 < newEntries.countP Pure.BucketEntry.isDeleted :=
          List.countP_pos_iff.mpr ⟨.deleted, hMem, rfl⟩
        omega
    have hZext0 : (BitVec.ofNat 32 dst0).zeroExtend 64 = BitVec.ofNat 64 dst0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : dst0 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : dst0 < 2 ^ 64)]
    clear hmStartEq hSlice0Len hDec128
    repeat prog_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]
      have hNe32 := (mask16_trunc32_ne_zero_iff hmStartLt).mpr hmStartNe0
      rwa [BitVec.and_self] at hNe32) ?_
    prog_steps_block
    rw [hZext0]
    exact hCont dst0 0 hdst0Lt hdst0Empty (Or.inl hSmall)
  · -- `ctrlByte.getLsbD 7 = true` -> `!true = false` -> directly to Block 20 with `dstIdx = cand`!
    simp only [Bool.not_true]
    have hCandEmpty : newEntries[cand]'(by rw [hNewLen]; exact hCandLt) = .empty := by
      cases hE : newEntries[cand]'(by rw [hNewLen]; exact hCandLt) with
      | empty => rfl
      | full k' v' =>
        exfalso
        have hM : (Pure.BucketEntry.full k' v').ctrlByte.getLsbD 7 = true := by
          simpa [hE] using hMsb
        have hF := h2Tag_msb_false k'
        simp only [Pure.BucketEntry.ctrlByte] at hM; rw [hF] at hM; cases hM
      | deleted =>
        exfalso
        have hMem : Pure.BucketEntry.deleted ∈ newEntries := hE ▸ List.getElem_mem (by omega)
        have hPos : 0 < newEntries.countP Pure.BucketEntry.isDeleted :=
          List.countP_pos_iff.mpr ⟨.deleted, hMem, rfl⟩
        omega
    exact hCont cand pLane hCandLt hCandEmpty
      (if hS : 2 ^ kNew < 16 then Or.inl hS
       else Or.inr ⟨hStepLt, hpLane16, rfl, hPriorNoEmpty⟩)

/-- Path B inner probe loop (Block 23 -> Block 24 -> Block 23 / Block 19). -/
private theorem rrResizeProbeLoop_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {newEntries : List Pure.BucketEntry} {kNew newGr newIt sMax : Nat}
    {fxSeed base oldCtrlPos mapPtr remItems oldCtrl mask r9Val r10Val hash oldMask newCtrl : BitVec 64}
    (hkNew2 : 2 ≤ kNew) (hkNew30 : kNew ≤ 30)
    (hNewLen : newEntries.length = 2 ^ kNew)
    (hNewSw : SwissTableInv16 newEntries newGr newIt)
    (hNewNoDel : newEntries.countP Pure.BucketEntry.isDeleted = 0)
    (hNewGrPos : 0 < newGr)
    (hNewCtrlAlign : newCtrl.toNat % 16 = 0)
    (hsMaxLt : sMax < 2 ^ kNew)
    (hsMaxEmp : ∃ l < 16, groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) sMax) l = Pure.TAG_EMPTY)
    (hCont : ∀ (dstIdx : Nat) (step pLane : Nat) (hDstLt : dstIdx < 2 ^ kNew),
      newEntries[dstIdx]'(by rw [hNewLen]; exact hDstLt) = .empty →
      (2 ^ kNew < 16 ∨
        (step < 2 ^ kNew ∧ pLane < 16 ∧
         (probeGroupPos16 hash (2 ^ kNew) step + pLane) % 2 ^ kNew = dstIdx ∧
         ∀ s < step, ∀ l < 16, groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) s) l ≠ Pure.TAG_EMPTY)) →
      X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 20
          [.int .w64 fxSeed, .int .w64 base, .int .w64 oldCtrlPos, .int .w64 (BitVec.ofNat 64 dstIdx),
           .int .w64 mapPtr, .int .w64 remItems, .int .w64 oldCtrl, .int .w64 mask,
           .int .w64 r9Val, .int .w64 r10Val, .int .w64 (BitVec.ofNat 64 (2 ^ kNew - 1)),
           .int .w64 oldMask, .int .w64 newCtrl]) :
    ∀ (rem step : Nat),
      step + rem = sMax →
      1 ≤ rem →
      (∀ s ≤ step, ∀ l < 16,
        groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) s) l ≠ Pure.TAG_EMPTY) →
      X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 23
          [.int .w64 fxSeed, .int .w64 base, .int .w64 oldCtrlPos,
           .int .w64 mapPtr, .int .w64 remItems, .int .w64 oldCtrl, .int .w64 mask,
           .int .w64 r9Val, .int .w64 r10Val,
           .int .w64 (BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kNew) step)),
           .int .w64 (BitVec.ofNat 64 (2 ^ kNew - 1)), .int .w64 oldMask, .int .w64 newCtrl,
           .int .w64 (BitVec.ofNat 64 (16 * (step + 1)))] := by
  intro rem
  induction rem with
  | zero => intro _ _ hGe; omega
  | succ rem' ih =>
    intro step hSum _ hPrior
    let mbs := mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)
    have hbNew : newEntries.length = 4 ∨ newEntries.length = 8 ∨ 16 ≤ newEntries.length := by
      rw [hNewLen]; exact pow2_ge_four_cases hkNew2
    have hMbsLen : mbs.length = 2 ^ kNew + 16 := by
      simpa [mbs, hNewLen] using mirrorCtrlBytes16_length (List.length_map _) hbNew
    have hPow2Pos : 0 < 2 ^ kNew := Nat.pow_pos (by omega)
    have hStepLt : step < 2 ^ kNew := by omega
    have hNextPosBv :
        ((BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kNew) step) +
          BitVec.ofNat 64 (16 * (step + 1))) &&& BitVec.ofNat 64 (2 ^ kNew - 1)) =
          BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kNew) (step + 1)) := by
      have h16Add : BitVec.ofNat 64 (16 * (step + 1)) = BitVec.ofNat 64 (16 * step) + 16#64 := by
        rw [show 16 * (step + 1) = 16 * step + 16 by omega, BitVec.ofNat_add]
      rw [h16Add, ← BitVec.add_assoc]
      exact probeGroupPos16_succ_bv hash hkNew2 hkNew30 hStepLt
    have hNextPosLt : probeGroupPos16 hash (2 ^ kNew) (step + 1) < 2 ^ kNew :=
      probeGroupPos16_lt hash hPow2Pos (step + 1)
    prog_steps_block
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte, W.bits]
    have hLoadAddr :
        (newCtrl + ((BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kNew) step) +
          BitVec.ofNat 64 (16 * (step + 1))) &&& BitVec.ofNat 64 (2 ^ kNew - 1))) =
          newCtrl + BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kNew) (step + 1)) := by
      rw [hNextPosBv]
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch)
      (base := newCtrl) (idx := probeGroupPos16 hash (2 ^ kNew) (step + 1)) (bs := mbs) (F := F)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, Val.as64]
        exact hLoadAddr)
      (by simp only [MemW.bytes, hMbsLen]; omega) ?_
    have hSliceLen : ((mbs.drop (probeGroupPos16 hash (2 ^ kNew) (step + 1))).take 16).length = 16 := by
      simp [List.length_take, List.length_drop, hMbsLen]; omega
    have hDec128 : Val.decodeLE .w128 ((mbs.drop (probeGroupPos16 hash (2 ^ kNew) (step + 1))).take 16) =
        .v128 (AsmCore.word128OfBytesLE ((mbs.drop (probeGroupPos16 hash (2 ^ kNew) (step + 1))).take 16) 0) := rfl
    simp only [MemW.bytes]
    rw [hDec128]
    suffices hGen : ∀ (pmV : BitVec 64),
        pmV = _root_.X86.computePmovmskbAux
          (AsmCore.word128OfBytesLE ((mbs.drop (probeGroupPos16 hash (2 ^ kNew) (step + 1))).take 16) 0) 16 0#64 →
        X86.ptsTo newCtrl .full mbs ∗ F ⊢ _ by
      exact hGen _ rfl
    intro pmV hPmEq
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 (AsmCore.word128OfBytesLE ((mbs.drop (probeGroupPos16 hash (2 ^ kNew) (step + 1))).take 16) 0)])
      (out := .int .w64 pmV)
      rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hPmEq.symm)) ?_
    have hPmLt16 : pmV.toNat < 2 ^ 16 := by rw [hPmEq]; exact pmovmskb_lt_65536 _
    have hPmBits : ∀ l < 16, pmV.getLsbD l =
        (groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) (step + 1)) l).getLsbD 7 := by
      intro l hl
      have h1 := matchEmptyOrDeletedMask16_getLsbD hSliceLen (i := l) (by omega)
      simp only [hl, ↓reduceDIte] at h1
      have h2 := mirrorCtrlBytes16_slice16_getElem hbNew (pos := probeGroupPos16 hash (2 ^ kNew) (step + 1))
        (lane := l) (by rw [hNewLen]; exact hNextPosLt) hl
      simp only [hNewLen] at h2
      rw [hPmEq, h1, h2]
    clear hPmEq hSliceLen hDec128
    prog_steps_block
    simp only [
      W.bits,
      L2.cmpPredInvert, evalCmpPred]
    rw [hNextPosBv]
    have hCondIff : ((pmV.truncate 32 &&& pmV.truncate 32) != 0#32) = true ↔ pmV ≠ 0#64 :=
      mask16_trunc32_ne_zero_iff hPmLt16
    by_cases hPm0 : pmV = 0#64
    · have hCondF : ((pmV.truncate 32 &&& pmV.truncate 32) != 0#32) = false := by
        cases h : ((pmV.truncate 32 &&& pmV.truncate 32) != 0#32)
        · rfl
        · exact absurd (hCondIff.mp h) (by simp [hPm0])
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
      -- All lanes at `step + 1` have MSB = false, hence != TAG_EMPTY!
      have hNoEmpNext : ∀ l < 16,
          groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) (step + 1)) l ≠ Pure.TAG_EMPTY := by
        intro l hl hEq
        have hb := hPmBits l hl
        rw [hPm0, BitVec.getLsbD_zero, hEq] at hb
        simp [Pure.TAG_EMPTY] at hb
      -- Contradiction if `rem' = 0` (`step + 1 = sMax`)!
      rcases rem' with _ | rem''
      · exfalso
        rcases hsMaxEmp with ⟨l, hl, hEq⟩
        exact hNoEmpNext l hl (by simpa [show step + 1 = sMax by omega] using hEq)
      · -- Step Block 24 -> Block 23 via IH!
        prog_steps_block
        have hStrideNext : BitVec.ofNat 64 (16 * (step + 1)) + 16#64 = BitVec.ofNat 64 (16 * (step + 1 + 1)) := by
          apply BitVec.eq_of_toNat_eq
          have hPow30 : 2 ^ 30 = 1073741824 := by decide
          have hLe30 : 2 ^ kNew ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkNew30
          have hPow64 : 2 ^ 36 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hStrideNext]
        exact ih (step + 1) (by omega) (by omega) fun s hs l hl =>
          if hEqS : s = step + 1 then hEqS ▸ hNoEmpNext l hl else hPrior s (by omega) l hl
    · have hCondT : ((pmV.truncate 32 &&& pmV.truncate 32) != 0#32) = true := hCondIff.mpr hPm0
      simp only [hCondT, ↓reduceIte]
      exact rrResizeBlk19_to_20_ok hkNew2 hkNew30 hNewLen hNewSw hNewNoDel hNewGrPos hNewCtrlAlign
        (by omega) (fun s hs l hl => hPrior s (by omega) l hl) hPm0 hPmLt16
        (fun l hl hOn => by rw [← hPmBits l hl]; exact hOn)
        (fun dstIdx pLane hDstLt hDstEmp hPr => hCont dstIdx (step + 1) pLane hDstLt hDstEmp hPr)

private theorem ffff32_getLsbD_lt16 (l : Nat) (hl : l < 16) : (0xffff#32 : BitVec 32).getLsbD l = true := by
  revert l hl; decide

private theorem ffff32_getLsbD_ge16 (i : Nat) (hi32 : i < 32) (hi : 16 ≤ i) : (0xffff#32 : BitVec 32).getLsbD i = false := by
  revert i hi32 hi; decide

/-- Path B group-advance loop (Block 17 -> Block 17 / Block 18). -/
private theorem rrResizeBlk17_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {oldEntries newEntries : List Pure.BucketEntry} {kOld kNew remItems newGr newIt : Nat}
    {mapPtr oldCtrl newCtrl : BitVec 64}
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (hOldLen : oldEntries.length = 2 ^ kOld)
    (hOldCtrlAlign : oldCtrl.toNat % 16 = 0)
    (hRemPos : 0 < remItems)
    (hCont18 : ∀ (base' : Nat) (maskV : BitVec 64),
      base' < 2 ^ kOld →
      base' % 16 = 0 →
      maskV.truncate 16 ≠ 0#16 →
      ResizeScanInv16 oldEntries newEntries base' remItems newGr newIt (maskV.truncate 16) →
      X86.ptsTo oldCtrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 18
          [.int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 base'),
           .int .w64 (oldCtrl + BitVec.ofNat 64 base'), .int .w64 mapPtr,
           .int .w64 (BitVec.ofNat 64 remItems), .int .w64 oldCtrl, .int .w64 maskV,
           .int .w64 (BitVec.ofNat 64 (2 ^ kNew - 1)), .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 newCtrl]) :
    ∀ (remG base : Nat),
      base + 16 * remG = 2 ^ kOld →
      base % 16 = 0 →
      ResizeScanInv16 oldEntries newEntries base remItems newGr newIt 0#16 →
      X86.ptsTo oldCtrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 17
          [.int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 base),
           .int .w64 (oldCtrl + BitVec.ofNat 64 base), .int .w64 mapPtr,
           .int .w64 (BitVec.ofNat 64 remItems), .int .w64 oldCtrl,
           .int .w64 (BitVec.ofNat 64 (2 ^ kNew - 1)), .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 newCtrl] := by
  intro remG
  induction remG with
  | zero =>
    intro base hSum _ hScan
    exfalso
    have hNext := resizeScanInv16_next_base_lt hScan hRemPos
    omega
  | succ remG' ih =>
    intro base hSum hMod16 hScan
    let oldMbs := mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)
    have hbOld : oldEntries.length = 4 ∨ oldEntries.length = 8 ∨ 16 ≤ oldEntries.length := by
      rw [hOldLen]; exact pow2_ge_four_cases hkOld2
    have hOldMbsLen : oldMbs.length = 2 ^ kOld + 16 := by
      simpa [oldMbs, hOldLen] using mirrorCtrlBytes16_length (List.length_map _) hbOld
    have hNextLt : base + 16 < 2 ^ kOld := by
      have := resizeScanInv16_next_base_lt hScan hRemPos; omega
    have hBase16Add : BitVec.ofNat 64 base + 16#64 = BitVec.ofNat 64 (base + 16) := by
      rw [BitVec.ofNat_add]
    have hAlignNext : ((oldCtrl + BitVec.ofNat 64 base) + 16#64) &&& 15#64 = 0#64 := by
      rw [BitVec.add_assoc, hBase16Add]
      apply BitVec.eq_of_toNat_eq
      have hPow30 : 2 ^ 30 = 1073741824 := by decide
      have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
      have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl,
        Nat.and_two_pow_sub_one_eq_mod _ 4, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : base + 16 < 2 ^ 64),
        Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64), BitVec.toNat_zero]
      omega
    wp_erased_enter_l2
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) ?_ ?_
    · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
        hAlignNext, beq_self_eq_true]
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch)
      (base := oldCtrl) (idx := base + 16) (bs := oldMbs) (F := F)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64]
        rw [BitVec.add_assoc, hBase16Add])
      (by simp only [MemW.bytes, hOldMbsLen]; omega) ?_
    have hSliceLen : ((oldMbs.drop (base + 16)).take 16).length = 16 := by
      simp [List.length_take, List.length_drop, hOldMbsLen]; omega
    have hDec128 : Val.decodeLE .w128 ((oldMbs.drop (base + 16)).take 16) =
        .v128 (AsmCore.word128OfBytesLE ((oldMbs.drop (base + 16)).take 16) 0) := rfl
    simp only [MemW.bytes]
    rw [hDec128]
    prog_steps_block
    suffices hGen : ∀ (pmV : BitVec 64),
        pmV = _root_.X86.computePmovmskbAux
          (AsmCore.word128OfBytesLE ((oldMbs.drop (base + 16)).take 16) 0) 16 0#64 →
        X86.ptsTo oldCtrl .full oldMbs ∗ F ⊢ _ by
      exact hGen _ rfl
    intro pmV hPmEq
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 (AsmCore.word128OfBytesLE ((oldMbs.drop (base + 16)).take 16) 0)])
      (out := .int .w64 pmV)
      rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hPmEq.symm)) ?_
    have hPmLt16 : pmV.toNat < 2 ^ 16 := by rw [hPmEq]; exact pmovmskb_lt_65536 _
    have hFullBits : ∀ l < 16,
        (((pmV.truncate 32 ^^^ 0xffff#32).zeroExtend 64).truncate 16).getLsbD l = true ↔
          (base + 16 + l < oldEntries.length ∧ ∃ k v, oldEntries[base + 16 + l]? = some (Pure.BucketEntry.full k v)) := by
      intro l hl
      have hG := groupFullMask16_getLsbD hkOld2 hOldLen (by omega : base + 16 < oldEntries.length) (by omega)
      have hGl := hG l hl
      have hBit : (((pmV.truncate 32 ^^^ 0xffff#32).zeroExtend 64).truncate 16).getLsbD l = !(pmV.getLsbD l) := by
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hl, show l < 32 by omega,
          show l < 64 by omega, decide_true, Bool.true_and, ffff32_getLsbD_lt16 l hl, Bool.xor_true]
      have hNotBit : (~~~pmV.truncate 16).getLsbD l = !(pmV.getLsbD l) := by
        simp only [BitVec.getLsbD_not, BitVec.getLsbD_setWidth, hl, decide_true, Bool.true_and]
      rw [hBit, ← hNotBit, hPmEq]
      simpa [oldMbs, hOldLen] using hGl
    let fullMask64 : BitVec 64 := (pmV.truncate 32 ^^^ 0xffff#32).zeroExtend 64
    have hFullLt16 : fullMask64.toNat < 2 ^ 16 := by
      have hGe : ∀ i, 16 ≤ i → i < 32 → (pmV.truncate 32 ^^^ 0xffff#32).getLsbD i = false := by
        intro i hi hi32
        have hPmHi : pmV.getLsbD i = false := by
          rw [BitVec.getLsbD_eq_getElem (by omega : i < 64), BitVec.getElem_eq_testBit_toNat,
            Nat.testBit_eq_decide_div_mod_eq]
          have hPow : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
          have hDiv : pmV.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hPmLt16 hPow)
          simp [hDiv]
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, hi32, decide_true, Bool.true_and,
          hPmHi, ffff32_getLsbD_ge16 i hi32 hi, Bool.xor_self]
      have hEq16 : (pmV.truncate 32 ^^^ 0xffff#32) = ((pmV.truncate 32 ^^^ 0xffff#32).truncate 16).zeroExtend 32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases hi16 : i < 16
        · simp only [BitVec.getLsbD_setWidth, hi, hi16, decide_true, Bool.true_and]
        · rw [hGe i (by omega) hi]
          simp only [BitVec.getLsbD_setWidth, hi, hi16, decide_true, decide_false, Bool.true_and, Bool.false_and]
      have hXorLt : (pmV.truncate 32 ^^^ 0xffff#32).toNat < 2 ^ 16 := by
        rw [hEq16, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_trans ((pmV.truncate 32 ^^^ 0xffff#32).truncate 16).isLt (by decide : 2 ^ 16 < 2 ^ 32))]
        exact ((pmV.truncate 32 ^^^ 0xffff#32).truncate 16).isLt
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hXorLt (by decide : 2 ^ 16 < 2 ^ 64))]
      exact hXorLt
    clear hPmEq hSliceLen hDec128 hPmLt16
    prog_steps_block
    wp_erased_term
    have hAdv := resizeScanInv16_advance hScan hFullBits
    have hCtrlAdd : oldCtrl + BitVec.ofNat 64 base + 16#64 = oldCtrl + BitVec.ofNat 64 (base + 16) := by
      rw [BitVec.add_assoc, hBase16Add]
    rw [hCtrlAdd, hBase16Add]
    by_cases hM0 : fullMask64.truncate 16 = 0#16
    · have hF0 : fullMask64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        have h16 := congrArg BitVec.toNat hM0
        rw [BitVec.toNat_setWidth, BitVec.toNat_zero, Nat.mod_eq_of_lt hFullLt16] at h16
        simpa using h16
      have hCondT : ((fullMask64.truncate 32 &&& fullMask64.truncate 32) == 0#32) = true :=
        (mask16_trunc32_and_self_eq_zero_iff hFullLt16).mpr hF0
      have hCondT'' : ((pmV.truncate 32 ^^^ 0xffff#32) == 0#32) = true := by
        simpa [fullMask64, BitVec.and_self] using hCondT
      simp only [hCondT'', ↓reduceIte]
      rw [hM0] at hAdv
      exact ih (base + 16) (by omega) (by omega) hAdv
    · have hFNe0 : fullMask64 ≠ 0#64 := by
        intro h0; apply hM0; rw [h0]; rfl
      have hCondF : ((fullMask64.truncate 32 &&& fullMask64.truncate 32) == 0#32) = false := by
        cases h : ((fullMask64.truncate 32 &&& fullMask64.truncate 32) == 0#32)
        · rfl
        · exact absurd ((mask16_trunc32_and_self_eq_zero_iff hFullLt16).mp h) hFNe0
      have hCondF'' : ((pmV.truncate 32 ^^^ 0xffff#32) == 0#32) = false := by
        simpa [fullMask64, BitVec.and_self] using hCondF
      simp only [hCondF'', Bool.false_eq_true, ↓reduceIte]
      exact hCont18 (base + 16) fullMask64 hNextLt (by omega) hM0 hAdv

/-- Path B outer+inner rehash loop (Blocks 15 -> 16/17 -> 18 -> 22/23/19/25 -> 20 -> 15/21 -> 48). -/
private theorem rrResizeScanLoop_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {mapPtr newBase newCtrl : BitVec 64}
    {oldEntries : List Pure.BucketEntry} {hOld : RawMapHdr} {m : CliMap}
    {netBudget liveUsed kOld kNew : Nat} {sc : Bool}
    (hDeallocCall : ∀ ptr sz al nb lu lt sc', envCtx.calls 7 ccSysv6 (rustDeallocV4Spec M ptr sz al nb lu lt sc'))
    (hMapNe : mapPtr ≠ 0#64) (hMapAlign : mapPtr.toNat % 8 = 0)
    (hMapBound : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hOldInv : SwissTableInv16 oldEntries hOld.growthLeft.toNat hOld.items.toNat)
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30) (hOldLen : oldEntries.length = 2 ^ kOld)
    (hOldRef : Pure.RefinesAssocMap oldEntries m)
    (hOldItemsEq : hOld.items.toNat = oldEntries.countP Pure.BucketEntry.isFull)
    (hOldCtrlAlign : hOld.ctrl.toNat % 16 = 0)
    (hOldMaskEq : hOld.bucketMask = BitVec.ofNat 64 (2 ^ kOld - 1))
    (hOldBaseNe : hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld) ≠ 0#64)
    (hOldBaseAlign : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat % 16 = 0)
    (hOldCtrlNat : hOld.ctrl.toNat = (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + 16 * 2 ^ kOld)
    (hOldBaseVa : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hOldBase64 : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ 2 ^ 64)
    (hkNew2 : 2 ≤ kNew) (hkNew30 : kNew ≤ 30)
    (hNextBuckets : reserveRehashNextBuckets oldEntries = 2 ^ kNew)
    (hWillResize : reserveRehashWillResize oldEntries = true)
    (hOldItemsLtCap : hOld.items.toNat < fullCapacity (2 ^ kNew))
    (hNewBaseNe : newBase ≠ 0#64) (hNewBaseAlign : newBase.toNat % 16 = 0)
    (hNewCtrlEq : newCtrl = newBase + BitVec.ofNat 64 (16 * 2 ^ kNew))
    (hNewBaseVa : newBase.toNat + tableAllocBytes16 (2 ^ kNew) ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hNewBase64 : newBase.toNat + tableAllocBytes16 (2 ^ kNew) ≤ 2 ^ 64)
    (hLiveLe : M.liveCost oldEntries ≤ liveUsed)
    (hNewUsedLe : liveUsed + M.cost (tableAllocBytes16 (2 ^ kNew)) ≤ netBudget) :
    let Post := (reserveRehashOneV4Spec M mapPtr oldEntries m netBudget liveUsed sc).post
      [.int .w64 mapPtr, .int .w64 1#64, .int .w64 0#64, .int .w64 1#64, .int .w64 0#64, .int .w64 0#64]
    let PostB : List Val → X86.SepProp := fun rets => |==> (X86.ptsToUninit (ab 0) 24 ∗ Post rets)
    let newFullCap : BitVec 64 := BitVec.ofNat 64 (fullCapacity (2 ^ kNew))
    let newMask : BitVec 64 := BitVec.ofNat 64 (2 ^ kNew - 1)
    let postUsedMid := liveUsed + M.cost (tableAllocBytes16 (2 ^ kNew))
    ∀ (remItems base newGr newIt : Nat) (newEntries : List Pure.BucketEntry) (maskV : BitVec 64),
      1 ≤ remItems →
      remItems + newIt = hOld.items.toNat →
      newGr + newIt = fullCapacity (2 ^ kNew) →
      base < 2 ^ kOld →
      base % 16 = 0 →
      ResizeScanInv16 oldEntries newEntries base remItems newGr newIt (maskV.truncate 16) →
      X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
      X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
      X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
      rawMapHdrOwn mapPtr .full hOld ∗
      M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
      TableBucketsOwn hOld.ctrl oldEntries ∗
      X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ∗
      M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
      TableBucketsOwn newCtrl newEntries ∗
      X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗
      M.Pool netBudget postUsedMid (liveTableCount oldEntries + 1) sc ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 15
          [.int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 base),
           .int .w64 (hOld.ctrl + BitVec.ofNat 64 base), .int .w64 mapPtr,
           .int .w64 (BitVec.ofNat 64 remItems), .int .w64 hOld.ctrl, .int .w64 maskV,
           .int .w64 newMask, .int .w64 hOld.bucketMask, .int .w64 newCtrl] := by
  intro Post PostB newFullCap newMask postUsedMid remItems
  have hNewCtrlAlign : newCtrl.toNat % 16 = 0 := by
    have ⟨_, _, hSum⟩ := tableAllocBytes16_no_overflow hkNew30
    rw [hNewCtrlEq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 * 2 ^ kNew < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newBase.toNat + 16 * 2 ^ kNew < 2 ^ 64)]
    omega
  have hOldNotEmp : oldEntries.isEmpty = false := by
    cases oldEntries with
    | nil => simp at hOldLen; have := Nat.pow_pos (a := 2) (n := kOld) (by omega); omega
    | cons _ _ => rfl
  have hOldNodup : (oldEntries.filterMap Pure.BucketEntry.key?).Nodup := by
    rcases hOldInv with ⟨hNil, _, _⟩ | ⟨_, _, _, _, _, _, hNd, _⟩
    · simp [hNil] at hOldNotEmp
    · exact hNd
  have hOldBacking :
      M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
      TableBucketsOwn hOld.ctrl oldEntries ∗
      X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ⊢
      TableBackingOwn M.Block hOld oldEntries := by
    simp only [TableBackingOwn, hOldNotEmp, Bool.false_eq_true, ↓reduceIte, hOldLen]
    exact X86.pure_sepConj_intro_left
      ⟨hOldMaskEq, hOldBaseNe, hOldBaseAlign, hOldCtrlNat, hOldBaseVa, hOldBase64⟩ X86.Entails.rfl
  induction remItems with
  | zero => intro _ _ _ _ _ hPos; omega
  | succ remItems' ih =>
    intro base newGr newIt newEntries maskV _ hRemSum hGrSum hBaseLt hBaseMod16 hScan
    -- Step from Block 18 (given nonempty `maskV'`) through probe + Block 20 -> Block 15/21 -> 48!
    have hBlk18 : ∀ (b18 : Nat) (m18 : BitVec 64),
        b18 < 2 ^ kOld →
        b18 % 16 = 0 →
        m18.truncate 16 ≠ 0#16 →
        ResizeScanInv16 oldEntries newEntries b18 (remItems' + 1) newGr newIt (m18.truncate 16) →
        X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
        X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
        X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
        rawMapHdrOwn mapPtr .full hOld ∗
        M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
        TableBucketsOwn hOld.ctrl oldEntries ∗
        X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ∗
        M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
        TableBucketsOwn newCtrl newEntries ∗
        X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗
        M.Pool netBudget postUsedMid (liveTableCount oldEntries + 1) sc ⊢
          wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 18
            [.int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 b18),
             .int .w64 (hOld.ctrl + BitVec.ofNat 64 b18), .int .w64 mapPtr,
             .int .w64 (BitVec.ofNat 64 (remItems' + 1)), .int .w64 hOld.ctrl, .int .w64 m18,
             .int .w64 newMask, .int .w64 hOld.bucketMask, .int .w64 newCtrl] := by
      intro b18 m18 hb18Lt hb18Mod16 hm18Ne0 hScan18
      have hNewSw : SwissTableInv16 newEntries newGr newIt := hScan18.2.2.2.2.1
      have hNewNoDel : newEntries.countP Pure.BucketEntry.isDeleted = 0 := hScan18.2.2.2.1
      have hNewLen : newEntries.length = 2 ^ kNew := by
        have hPow2Pos : 0 < 2 ^ kNew := Nat.pow_pos (by omega)
        rcases hNewSw with ⟨hNil, hGr0, hIt0⟩ | ⟨k', _, _, hLk', hSum', _, _, _⟩
        · have hCapPos : 0 < fullCapacity (2 ^ kNew) := by
            rw [fullCapacity_pow2_eq hkNew2]
            split
            · omega
            · have := Nat.pow_pos (a := 2) (n := kNew - 3) (by omega); omega
          omega
        · have h1 : fullCapacity (2 ^ k') = fullCapacity (2 ^ kNew) := by omega
          have hEqK : k' = kNew := by
            by_cases hk'2 : k' = 2
            · subst hk'2
              by_cases hkn2 : kNew = 2
              · exact hkn2.symm
              · rw [fullCapacity_pow2_eq (by omega : 2 ≤ 2), fullCapacity_pow2_eq hkNew2] at h1
                simp only [↓reduceIte, hkn2] at h1
                have hP : 1 ≤ 2 ^ (kNew - 3) := Nat.pow_pos (by omega)
                omega
            · by_cases hkn2 : kNew = 2
              · subst hkn2
                rw [fullCapacity_pow2_eq (by omega : 2 ≤ k'), fullCapacity_pow2_eq (by omega : 2 ≤ 2)] at h1
                simp only [↓reduceIte, hk'2] at h1
                have hP : 1 ≤ 2 ^ (k' - 3) := Nat.pow_pos (by omega)
                omega
              · rw [fullCapacity_pow2_eq (by omega : 2 ≤ k'), fullCapacity_pow2_eq hkNew2] at h1
                simp only [hk'2, hkn2, ↓reduceIte] at h1
                have hEqP : 2 ^ (k' - 3) = 2 ^ (kNew - 3) := by omega
                have hInj := (Nat.pow_right_inj (by omega : 1 < 2)).mp hEqP
                omega
          rw [hLk', hEqK]
      have hNewGrPos : 0 < newGr := by omega
      have hCtz := bvCtz32_of_low16_ne_zero hm18Ne0
      let lane := bvCtz (m18.truncate 32)
      have hLane16 : lane < 16 := hCtz.1
      have hLaneOn : (m18.truncate 16).getLsbD lane = true := hCtz.2.1
      have hOldSlot : b18 + lane < oldEntries.length ∧
          ∃ k v, oldEntries[b18 + lane]? = some (Pure.BucketEntry.full k v) :=
        hScan18.1 lane hLane16 hLaneOn
      rcases hOldSlot with ⟨hIdxOldLt, k, v, hOldAtIdx⟩
      let idxOld := b18 + lane
      have hIdxOldEq : oldEntries[idxOld]'hIdxOldLt = Pure.BucketEntry.full k v := by
        rw [List.getElem?_eq_getElem hIdxOldLt] at hOldAtIdx; exact Option.some.inj hOldAtIdx
      have hIdxOld30 : idxOld < 2 ^ 30 := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) hkOld30; omega
      have hIdxOldBv : (BitVec.ofNat 32 lane).zeroExtend 64 + BitVec.ofNat 64 b18 = BitVec.ofNat 64 idxOld := by
        apply BitVec.eq_of_toNat_eq
        have hPow30 : 2 ^ 30 = 1073741824 := by decide
        have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : lane < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : lane < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : b18 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : lane + b18 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : idxOld < 2 ^ 64)]
        omega
      -- Focus `oldEntries[idxOld] = .full k v` via `tableBucketsOwn_focus_ro`!
      refine X86.Entails.trans (by sep_perm : _ ⊢ TableBucketsOwn hOld.ctrl oldEntries ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono (tableBucketsOwn_focus_ro hOld.ctrl oldEntries hIdxOldLt) X86.Entails.rfl) ?_
      rw [hIdxOldEq]; dsimp only [BucketSlotOwn]
      let OldRest := BucketSlotOwn (bucketSlotAddr hOld.ctrl idxOld) (Pure.BucketEntry.full k v) -∗ TableBucketsOwn hOld.ctrl oldEntries
      -- Step Block 18 pure ops up to `.load .w64` of `k` at `bucketSlotAddr hOld.ctrl idxOld`
      prog_enter
      repeat prog_pure
      refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) (by
        simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ↓reduceDIte, W.bits, bne_iff_ne]
        intro h0; apply hm18Ne0
        have := congrArg (BitVec.truncate 16) h0
        simpa [BitVec.truncate, BitVec.setWidth_setWidth_of_le] using this) ?_
      prog_steps_block
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, W.bits]
      have hKeyAddr : (hOld.ctrl - (((BitVec.ofNat 32 lane).zeroExtend 64 + BitVec.ofNat 64 b18) <<< 4)) +
          0xfffffffffffffff0#64 = bucketSlotAddr hOld.ctrl idxOld := by
        rw [hIdxOldBv]; exact bucketSlotAddr_x86_key hOld.ctrl hIdxOld30
      refine X86.Entails.trans (by sep_perm : _ ⊢
        X86.ptsTo (bucketSlotAddr hOld.ctrl idxOld) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) ∗ _) ?_
      refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w64)
        (base := bucketSlotAddr hOld.ctrl idxOld) (idx := 0) (bs := AsmCore.leBytes64 k ++ AsmCore.leBytes64 v)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, Val.as64, BitVec.add_zero]
          exact hKeyAddr)
        (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
      rw [val_decodeLE_w64_leBytes64_fst]
      -- Step Block 18 fxHash + initial group load at `newCtrl + pos0`
      prog_steps_block
      simp only [
        W.bits]
      let h1 := Pure.fxHash k
      have hHashEq : ((k * Pure.FX_SEED) >>> 32) ^^^ (k * Pure.FX_SEED) = h1 := by
        rw [BitVec.mul_comm k Pure.FX_SEED]; exact x86_fxHash_eq k
      let newMbs := mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)
      have hbNew : newEntries.length = 4 ∨ newEntries.length = 8 ∨ 16 ≤ newEntries.length := by
        rw [hNewLen]; exact pow2_ge_four_cases hkNew2
      have hNewMbsLen : newMbs.length = 2 ^ kNew + 16 := by
        simpa [newMbs, hNewLen] using mirrorCtrlBytes16_length (List.length_map _) hbNew
      have hPow2NewPos : 0 < 2 ^ kNew := Nat.pow_pos (by omega)
      have hPos0Bv : (h1 &&& newMask) = BitVec.ofNat 64 (probeGroupPos16 h1 (2 ^ kNew) 0) := by
        apply BitVec.eq_of_toNat_eq
        have hPow30 : 2 ^ 30 = 1073741824 := by decide
        have hLe30 : 2 ^ kNew ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkNew30
        have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
        have hP0 := probeGroupPos16_zero h1 (k := kNew) (by omega)
        have hP0Lt := probeGroupPos16_lt h1 hPow2NewPos 0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : probeGroupPos16 h1 (2 ^ kNew) 0 < 2 ^ 64)]
        exact hP0
      have hPos0Lt : probeGroupPos16 h1 (2 ^ kNew) 0 < 2 ^ kNew := probeGroupPos16_lt h1 hPow2NewPos 0
      -- Put `X86.ptsTo newCtrl .full newMbs` in front for `.load .w128`
      change (X86.ptsTo (bucketSlotAddr hOld.ctrl idxOld) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) ∗ _) ⊢ _
      refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo newCtrl .full newMbs ∗ _) ?_
      refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
        (base := newCtrl) (idx := probeGroupPos16 h1 (2 ^ kNew) 0) (bs := newMbs)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, Val.as64, Bool.false_eq_true, ↓reduceIte, evalBinOp,
            show (32#8 : BitVec 8).toNat = 32 from rfl,
            show (32#64 : BitVec 64).toNat % 64 = 32 from rfl]
          rw [hHashEq, hPos0Bv])
        (by simp only [MemW.bytes, hNewMbsLen]; omega) ?_
      have hSlice0Len : ((newMbs.drop (probeGroupPos16 h1 (2 ^ kNew) 0)).take 16).length = 16 := by
        simp only [List.length_take, List.length_drop, hNewMbsLen]
        exact Nat.min_eq_left (by omega)
      have hDec128 : Val.decodeLE .w128 ((newMbs.drop (probeGroupPos16 h1 (2 ^ kNew) 0)).take 16) =
          .v128 (AsmCore.word128OfBytesLE ((newMbs.drop (probeGroupPos16 h1 (2 ^ kNew) 0)).take 16) 0) := rfl
      simp only [MemW.bytes]
      rw [hDec128]
      suffices hGen0 : ∀ (pm0 : BitVec 64),
          pm0 = _root_.X86.computePmovmskbAux
            (AsmCore.word128OfBytesLE ((newMbs.drop (probeGroupPos16 h1 (2 ^ kNew) 0)).take 16) 0) 16 0#64 →
          X86.ptsTo newCtrl .full newMbs ∗ _ ⊢ _ by
        exact hGen0 _ rfl
      intro pm0 hPm0Eq
      refine wpOps_isaRaw_eval (A := x86V4Arch)
        (vs := [.v128 (AsmCore.word128OfBytesLE ((newMbs.drop (probeGroupPos16 h1 (2 ^ kNew) 0)).take 16) 0)])
        (out := .int .w64 pm0)
        rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hPm0Eq.symm)) ?_
      have hPm0Lt16 : pm0.toNat < 2 ^ 16 := by rw [hPm0Eq]; exact pmovmskb_lt_65536 _
      have hPm0Bits : ∀ l < 16, pm0.getLsbD l =
          (groupLaneByte16 newEntries (probeGroupPos16 h1 (2 ^ kNew) 0) l).getLsbD 7 := by
        intro l hl
        have h1' := matchEmptyOrDeletedMask16_getLsbD hSlice0Len (i := l) (by omega)
        simp only [hl, ↓reduceDIte] at h1'
        have h2' := mirrorCtrlBytes16_slice16_getElem hbNew (pos := probeGroupPos16 h1 (2 ^ kNew) 0)
          (lane := l) (by rw [hNewLen]; exact hPos0Lt) hl
        simp only [hNewLen] at h2'
        rw [hPm0Eq, h1', h2']
      clear hPm0Eq hSlice0Len hDec128
      prog_steps_block
      simp only [
        W.bits,
        Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, evalBinOp,
        show (32#8 : BitVec 8).toNat = 32 from rfl,
        show (32#64 : BitVec 64).toNat % 64 = 32 from rfl]
      rw [hHashEq, hPos0Bv]
      -- Continuation at Block 20 once we have an empty `dstIdx < 2^kNew`!
      -- Note `r9` is `oldSlotEnd` and `r10` is `k * FX_SEED` (`fxState`)!
      have hBlk20 : ∀ (dstIdx step pLane : Nat) (hDstLt : dstIdx < 2 ^ kNew),
          newEntries[dstIdx]'(by rw [hNewLen]; exact hDstLt) = .empty →
          (2 ^ kNew < 16 ∨
            (step < 2 ^ kNew ∧ pLane < 16 ∧
             (probeGroupPos16 h1 (2 ^ kNew) step + pLane) % 2 ^ kNew = dstIdx ∧
             ∀ s < step, ∀ l < 16, groupLaneByte16 newEntries (probeGroupPos16 h1 (2 ^ kNew) s) l ≠ Pure.TAG_EMPTY)) →
          X86.ptsTo newCtrl .full newMbs ∗
          (X86.ptsTo (bucketSlotAddr hOld.ctrl idxOld) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) ∗
           OldRest ∗
           X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
           X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
           X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
           rawMapHdrOwn mapPtr .full hOld ∗
           M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
           X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ∗
           M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
           TableBucketsOwn newCtrl newEntries ∗
           M.Pool netBudget postUsedMid (liveTableCount oldEntries + 1) sc) ⊢
            wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 20
              [.int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 b18),
               .int .w64 (hOld.ctrl + BitVec.ofNat 64 b18), .int .w64 (BitVec.ofNat 64 dstIdx),
               .int .w64 mapPtr, .int .w64 (BitVec.ofNat 64 (remItems' + 1)), .int .w64 hOld.ctrl,
               .int .w64 m18,
               .int .w64 (hOld.ctrl - (((BitVec.ofNat 32 lane).zeroExtend 64 + BitVec.ofNat 64 b18) <<< 4)),
               .int .w64 (k * Pure.FX_SEED),
               .int .w64 newMask, .int .w64 hOld.bucketMask, .int .w64 newCtrl] := by
        intro dstIdx step pLane hDstLt hDstEmp hProbeNew
        let eFull := Pure.BucketEntry.full k v
        let newEntries' := newEntries.set dstIdx eFull
        let mOff := mirrorWriteOffset16 (2 ^ kNew) dstIdx
        have hMOffLt : mOff < 2 ^ kNew + 16 := by
          dsimp only [mOff, mirrorWriteOffset16]
          have := Nat.mod_lt (dstIdx + 2 ^ kNew - 16 % 2 ^ kNew) hPow2NewPos; omega
        have hH2Eq : ((k * Pure.FX_SEED) >>> 57).truncate 8 = Pure.h2Tag k := by
          rw [BitVec.mul_comm k Pure.FX_SEED]; exact x86_h2Tag_eq k
        -- Step Block 20 through the first `.store .w8` at `newCtrl + dstIdx` up to the mirror `.store .w8`
        prog_steps_block
        have hStore1 :
            List.take dstIdx newMbs ++
              [BitVec.truncate 8 (evalBinOp (if false = true then BinOp.ashr else BinOp.lshr)
                W.w64 (k * Pure.FX_SEED) (BitVec.ofNat 64 (57#8).toNat))] ++
              List.drop (dstIdx + 1) newMbs =
            newMbs.set dstIdx eFull.ctrlByte := by
          have hb : BitVec.truncate 8 (evalBinOp (if false = true then BinOp.ashr else BinOp.lshr)
              W.w64 (k * Pure.FX_SEED) (BitVec.ofNat 64 (57#8).toNat)) = eFull.ctrlByte := by
            simp only [Bool.false_eq_true, ↓reduceIte, evalBinOp, W.bits,
              show (0x39#8 : BitVec 8).toNat = 57 from rfl,
              show (57#64 : BitVec 64).toNat % 64 = 57 from rfl, hH2Eq, eFull, Pure.BucketEntry.ctrlByte]
          rw [hb]
          apply List.ext_getElem (by rw [List.length_append, List.length_append, List.length_take,
            List.length_singleton, List.length_drop, List.length_set]; rw [hNewMbsLen] at *; omega)
          intro i hi1 hi2
          rw [List.getElem_set]
          by_cases hlt : i < dstIdx
          · rw [List.getElem_append_left (by simp [List.length_take]; omega),
              List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
            simp [Nat.ne_of_gt hlt]
          · by_cases heq : i = dstIdx
            · subst i
              rw [List.getElem_append_left (by simp [List.length_take]; omega),
                List.getElem_append_right (by simp [List.length_take]; omega)]
              simp [Nat.min_eq_left (by rw [hNewMbsLen]; omega : dstIdx ≤ newMbs.length)]
            · rw [List.getElem_append_right (by simp [List.length_take]; omega), List.getElem_drop]
              simp only [Nat.min_eq_left (by rw [hNewMbsLen]; omega : dstIdx ≤ newMbs.length),
                List.length_append, List.length_take, List.length_singleton,
                show dstIdx + 1 + (i - (dstIdx + 1)) = i by omega, ite_eq_right (Ne.symm heq)]
        change (X86.ptsTo newCtrl .full (List.take dstIdx newMbs ++
            [BitVec.truncate 8 (evalBinOp (if false = true then BinOp.ashr else BinOp.lshr)
              W.w64 (k * Pure.FX_SEED) (BitVec.ofNat 64 (57#8).toNat))] ++
            List.drop (dstIdx + 1) newMbs) ∗ _) ⊢ _
        rw [hStore1]
        have hPrevPos := prevGroupPos16_eq hkNew2 hkNew30 hDstLt
        refine wpOps_store_slice_u8_erased (A := x86V4Arch)
          (base := newCtrl) (bs := newMbs.set dstIdx eFull.ctrlByte) (off := mOff) (b := eFull.ctrlByte)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, Val.as64]
            have hMOffBv : BitVec.ofNat 64 mOff = BitVec.ofNat 64 (groupBeforeOffset16 (2 ^ kNew) dstIdx) + 16#64 := by
              dsimp only [mOff, mirrorWriteOffset16, groupBeforeOffset16]; rw [BitVec.ofNat_add]
            rw [hMOffBv, ← BitVec.add_assoc, ← hPrevPos])
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, W.bits,
                Bool.false_eq_true, ↓reduceIte,
                show (0x39#8 : BitVec 8).toNat = 57 from rfl,
                show (57#64 : BitVec 64).toNat % 64 = 57 from rfl,
                hH2Eq, eFull, Pure.BucketEntry.ctrlByte, Val.encodeLE, Val.asInt, ↓reduceDIte])
          (by rw [List.length_set, hNewMbsLen]; omega) ?_
        have hMbsSet : (newMbs.set dstIdx eFull.ctrlByte).set mOff eFull.ctrlByte =
            mirrorCtrlBytes16 (2 ^ kNew) (newEntries'.map Pure.BucketEntry.ctrlByte) := by
          simpa [newMbs, mOff, newEntries', hNewLen] using
            mirrorCtrlBytes16_set_ctrl (entries := newEntries) (idx := dstIdx) (e' := eFull) hbNew (by rw [hNewLen]; exact hDstLt)
        rw [hMbsSet]
        change (X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries'.map Pure.BucketEntry.ctrlByte)) ∗ _) ⊢ _
        prog_steps_block
        -- Restore `TableBucketsOwn hOld.ctrl oldEntries` via `OldRest`!
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (OldRest ∗ X86.ptsTo (bucketSlotAddr hOld.ctrl idxOld) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v)) ∗ _) ?_
        refine X86.Entails.trans (X86.sepConj_mono (X86.sepImp_elim X86.Entails.rfl) X86.Entails.rfl) ?_
        -- Focus `newEntries[dstIdx] = .empty` (`ptsToUninit (bucketSlotAddr newCtrl dstIdx) 16`)!
        refine X86.Entails.trans (by sep_perm : _ ⊢ TableBucketsOwn newCtrl newEntries ∗ _) ?_
        refine X86.Entails.trans (X86.sepConj_mono
          (tableBucketsOwn_focus newCtrl newEntries (by rw [hNewLen]; exact hDstLt)) X86.Entails.rfl) ?_
        have hEmpSlot : BucketSlotOwn (bucketSlotAddr newCtrl dstIdx) .empty =
            X86.ptsToUninit (bucketSlotAddr newCtrl dstIdx) 16 := rfl
        rw [hDstEmp, hEmpSlot]
        let NewRest := ∀ₛ e' : Pure.BucketEntry,
          BucketSlotOwn (bucketSlotAddr newCtrl dstIdx) e' -∗ TableBucketsOwn newCtrl (newEntries.set dstIdx e')
        refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToUninit (bucketSlotAddr newCtrl dstIdx) 16 ∗ _) ?_
        repeat' wp_erased_pure
        have hDst30 : dstIdx < 2 ^ 30 := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) hkNew30; omega
        have hDstAddr : (newCtrl + -(BitVec.ofNat 64 dstIdx <<< 4)) + 0xfffffffffffffff0#64 =
            bucketSlotAddr newCtrl dstIdx := by
          have hSub : newCtrl + -(BitVec.ofNat 64 dstIdx <<< 4) = newCtrl - (BitVec.ofNat 64 dstIdx <<< 4) := by
            bv_omega
          rw [hSub]; exact bucketSlotAddr_x86_key newCtrl hDst30
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w128)
          (a := bucketSlotAddr newCtrl dstIdx)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, 
              Option.getD_some, Val.as64]
            exact hDstAddr) ?_
        have hEncKv : Val.encodeLE .w128 (Val.decodeLE .w128 (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v)) =
            AsmCore.leBytes64 k ++ AsmCore.leBytes64 v :=
          Val.encodeLE_decodeLE .w128 (by simp [AsmCore.leBytes64, MemW.bytes])
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, hEncKv]
        -- Restore `TableBucketsOwn newCtrl newEntries'`!
        change (X86.ptsTo (bucketSlotAddr newCtrl dstIdx) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) ∗ _) ⊢ _
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (NewRest ∗ X86.ptsTo (bucketSlotAddr newCtrl dstIdx) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v)) ∗ _) ?_
        refine X86.Entails.trans (X86.sepConj_mono
          (X86.Entails.trans (X86.sepConj_mono (X86.sepForall_elim _ eFull) X86.Entails.rfl)
            (X86.sepImp_elim X86.Entails.rfl)) X86.Entails.rfl) ?_
        -- Finish Block 20 pure ops and branch on `remItems' != 0`!
        prog_steps_block
        simp only [
          W.bits,
          L2.cmpPredInvert, evalCmpPred]
        have hRemSub : BitVec.ofNat 64 (remItems' + 1) - 1#64 = BitVec.ofNat 64 remItems' := by
          have hPow30 : 2 ^ 30 = 1073741824 := by decide
          have hLe30 : 2 ^ kNew ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkNew30
          have hCapLt : fullCapacity (2 ^ kNew) < 2 ^ kNew := fullCapacity_lt_pow2_16 hkNew2
          have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : remItems' + 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : remItems' < 2 ^ 64)]
          have hEq : 2 ^ 64 - 1 + (remItems' + 1) = remItems' + 2 ^ 64 := by omega
          rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hRemSub]
        have hScanNext := (resizeScanInv16_step hScan18 hOldNodup hNewGrPos hLane16 hLaneOn hOldAtIdx
          (by rw [hNewLen]; exact hDstLt) hDstEmp
          (by simpa [hNewLen, h1] using hProbeNew) hCtz.2.2).2
        have hNextMask16 :
            ((((m18 + 0xffffffffffffffff#64).truncate 32 &&& m18.truncate 32).zeroExtend 64).truncate 16) =
              (m18.truncate 16) &&& ((m18.truncate 16) - 1#16) := blsr32_low16_eq hm18Ne0
        rcases remItems' with _ | remItems''
        · -- `remItems' = 0`: branch to Block 21 -> Block 48 -> `rrResizeBlk48_49_ok`!
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          have hFin := resizeScanInv16_finish hScanNext hOldRef
          have hNewItEq : newIt + 1 = hOld.items.toNat := by omega
          have hNewGrEq : newGr - 1 = fullCapacity (2 ^ kNew) - hOld.items.toNat := by omega
          have hNewSwFin : SwissTableInv16 newEntries' (fullCapacity (2 ^ kNew) - hOld.items.toNat) hOld.items.toNat := by
            simpa [hNewItEq, hNewGrEq] using hFin.1
          have hNewNoDelFin : newEntries'.countP Pure.BucketEntry.isDeleted = 0 := hScanNext.2.2.2.1
          refine X86.Entails.trans (by sep_perm : _ ⊢
            X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
            X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
            X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
            rawMapHdrOwn mapPtr .full hOld ∗
            (M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
             TableBucketsOwn hOld.ctrl oldEntries ∗
             X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte))) ∗
            M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
            TableBucketsOwn newCtrl newEntries' ∗
            X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries'.map Pure.BucketEntry.ctrlByte)) ∗
            M.Pool netBudget postUsedMid (liveTableCount oldEntries + 1) sc) ?_
          refine X86.Entails.trans
            (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
              (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
                (X86.sepConj_mono hOldBacking X86.Entails.rfl))))) ?_
          exact rrResizeBlk48_49_ok hDeallocCall hMapNe hMapAlign hMapBound hOldInv hkNew2 hkNew30
            (by rw [List.length_set, hNewLen]) hNextBuckets hWillResize hNewNoDelFin hNewSwFin hFin.2.2
            hOldItemsLtCap hNewBaseNe hNewBaseAlign hNewCtrlEq hNewBaseVa hNewBase64 hLiveLe hNewUsedLe
        · -- `remItems' = remItems'' + 1 > 0`: loop back to Block 15 via `ih`!
          have hRemNe0 : (BitVec.ofNat 64 (remItems'' + 1) != 0#64) = true := by
            rw [bne_iff_ne]
            intro h0
            have hPow30 : 2 ^ 30 = 1073741824 := by decide
            have hLe30 : 2 ^ kNew ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkNew30
            have hCapLt : fullCapacity (2 ^ kNew) < 2 ^ kNew := fullCapacity_lt_pow2_16 hkNew2
            have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
            have hTo := congrArg BitVec.toNat h0
            rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : remItems'' + 1 < 2 ^ 64)] at hTo
            omega
          simp only [hRemNe0, ↓reduceIte]
          have hScanIH : ResizeScanInv16 oldEntries newEntries' b18 (remItems'' + 1) (newGr - 1) (newIt + 1)
              ((((m18 + 0xffffffffffffffff#64).truncate 32 &&& m18.truncate 32).zeroExtend 64).truncate 16) := by
            rw [hNextMask16]; exact hScanNext
          refine X86.Entails.trans (by sep_perm : _ ⊢
            X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
            X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
            X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
            rawMapHdrOwn mapPtr .full hOld ∗
            M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
            TableBucketsOwn hOld.ctrl oldEntries ∗
            X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ∗
            M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
            TableBucketsOwn newCtrl newEntries' ∗
            X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries'.map Pure.BucketEntry.ctrlByte)) ∗
            M.Pool netBudget postUsedMid (liveTableCount oldEntries + 1) sc) ?_
          exact ih b18 (newGr - 1) (newIt + 1) newEntries'
            (((m18 + 0xffffffffffffffff#64).truncate 32 &&& m18.truncate 32).zeroExtend 64)
            (by omega) (by omega) (by omega) hb18Lt hb18Mod16 hScanIH
      -- Now dispatch Block 18 on `pm0 == 0` (Block 22 -> Block 23 loop) vs `pm0 != 0` (Block 19)!
      by_cases hPm0 : pm0 = 0#64
      · have hCondT : ((pm0.truncate 32 &&& pm0.truncate 32) == 0#32) = true :=
          (mask16_trunc32_and_self_eq_zero_iff hPm0Lt16).mpr hPm0
        simp only [hCondT, ↓reduceIte]
        have hNewNe : newEntries ≠ [] := by
          intro hN; rw [hN] at hNewLen; simp at hNewLen; omega
        obtain ⟨sMax, hsMaxLt, hPriorMax, hEmpMax⟩ :=
          probe_first_empty16_exists hNewSw hNewNe hNewNoDel h1
        rw [hNewLen] at hsMaxLt hPriorMax hEmpMax
        have hNoEmp0 : ∀ l < 16, groupLaneByte16 newEntries (probeGroupPos16 h1 (2 ^ kNew) 0) l ≠ Pure.TAG_EMPTY := by
          intro l hl hEq
          have hb := hPm0Bits l hl
          rw [hPm0, BitVec.getLsbD_zero, hEq] at hb; simp [Pure.TAG_EMPTY] at hb
        have hsMaxPos : 1 ≤ sMax := by
          rcases Nat.eq_zero_or_pos sMax with h0 | hp
          · exfalso; subst h0; rcases hEmpMax with ⟨l, hl, hEq⟩; exact hNoEmp0 l hl hEq
          · exact hp
        -- Step Block 22 (`r15 = 16#64`) -> Block 23 (`rrResizeProbeLoop_ok`)!
        prog_steps_block
        exact rrResizeProbeLoop_ok hkNew2 hkNew30 hNewLen hNewSw hNewNoDel hNewGrPos hNewCtrlAlign
          hsMaxLt hEmpMax hBlk20 sMax 0 (by omega) hsMaxPos
          (fun s hs l hl => (Nat.eq_zero_of_le_zero hs) ▸ hNoEmp0 l hl)
      · have hCondF : ((pm0.truncate 32 &&& pm0.truncate 32) == 0#32) = false := by
          cases h : ((pm0.truncate 32 &&& pm0.truncate 32) == 0#32)
          · rfl
          · exact absurd ((mask16_trunc32_and_self_eq_zero_iff hPm0Lt16).mp h) hPm0
        simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
        exact rrResizeBlk19_to_20_ok hkNew2 hkNew30 hNewLen hNewSw hNewNoDel hNewGrPos hNewCtrlAlign
          hPow2NewPos (fun s hs => by omega) hPm0 hPm0Lt16
          (fun l hl hOn => by rw [← hPm0Bits l hl]; exact hOn)
          (fun dstIdx pLane hDstLt hDstEmp hPr => hBlk20 dstIdx 0 pLane hDstLt hDstEmp hPr)
    -- Step Block 15 (`test r8w, r8w`): nonzero -> Block 18; zero -> Block 16 -> Block 17 (`rrResizeBlk17_ok`)!
    prog_steps_block
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, W.bits,
      L2.cmpPredInvert, evalCmpPred, ↓reduceDIte]
    by_cases hm0 : maskV.truncate 16 = 0#16
    · have hCondF : ((maskV.truncate 16 &&& maskV.truncate 16) != 0#16) = false := by
        rw [hm0]; rfl
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
      -- Block 16 -> Block 17
      prog_steps_block
      have hRemG : base + 16 * ((2 ^ kOld - base) / 16) = 2 ^ kOld := by
        have hDvd : 16 ∣ 2 ^ kOld := by
          have hGe16 : 16 ≤ 2 ^ kOld := by
            have := resizeScanInv16_next_base_lt (hm0 ▸ hScan) (by omega)
            omega
          have hk4 : 4 ≤ kOld := by
            by_cases h2 : kOld = 2
            · subst h2; simp at hGe16
            · by_cases h3 : kOld = 3
              · subst h3; simp at hGe16
              · omega
          refine ⟨2 ^ (kOld - 4), ?_⟩
          rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add, Nat.add_sub_of_le hk4]
        rcases hDvd with ⟨q, hq⟩; omega
      let F17 :=
        X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
        X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
        X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
        rawMapHdrOwn mapPtr .full hOld ∗
        M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
        TableBucketsOwn hOld.ctrl oldEntries ∗
        M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
        TableBucketsOwn newCtrl newEntries ∗
        X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗
        M.Pool netBudget postUsedMid (liveTableCount oldEntries + 1) sc
      refine X86.Entails.trans (by dsimp only [F17]; sep_perm : _ ⊢
        X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ∗ F17) ?_
      rw [hOldMaskEq]
      exact rrResizeBlk17_ok (F := F17) hkOld2 hkOld30 hOldLen hOldCtrlAlign (by omega)
        (fun b18 m18 hb18Lt hb18Mod hm18Ne hS18 => by
          rw [← hOldMaskEq]
          refine X86.Entails.trans ?_ (hBlk18 b18 m18 hb18Lt hb18Mod hm18Ne hS18)
          dsimp only [F17]; sep_perm)
        ((2 ^ kOld - base) / 16) base hRemG hBaseMod16 (hm0 ▸ hScan)
    · have hCondT : ((maskV.truncate 16 &&& maskV.truncate 16) != 0#16) = true := by
        rw [BitVec.and_self, bne_iff_ne]; exact hm0
      simp only [hCondT, ↓reduceIte]
      exact hBlk18 base maskV hBaseLt hBaseMod16 hm0 hScan

/-- Path B allocation, memset, and scan-init (Blocks 10 -> 12 -> 13 -> 14/48). -/
private theorem rrResizeBlk10_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {mapPtr raxV rsiV rdiV r8V r9V : BitVec 64} {rdxV : Val}
    {oldEntries : List Pure.BucketEntry} {hOld : RawMapHdr} {m : CliMap}
    {netBudget liveUsed kNew : Nat} {sc : Bool}
    (hNoShimCall : envCtx.calls 2 ccSysv6 rustNoAllocShimV4Spec)
    (hAllocCall : ∀ sz al nb lu lt sc', envCtx.calls 3 ccSysv6 (rustAllocV4Spec M sz al nb lu lt sc'))
    (hMemsetCall : ∀ dst b n, envCtx.calls 4 ccSysv6 (memsetUninitV4Spec dst b n))
    (hDeallocCall : ∀ ptr sz al nb lu lt sc', envCtx.calls 7 ccSysv6 (rustDeallocV4Spec M ptr sz al nb lu lt sc'))
    (hMapNe : mapPtr ≠ 0#64) (hMapAlign : mapPtr.toNat % 8 = 0)
    (hMapBound : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hOldInv : SwissTableInv16 oldEntries hOld.growthLeft.toNat hOld.items.toNat)
    (hOldRef : Pure.RefinesAssocMap oldEntries m)
    (hkNew2 : 2 ≤ kNew) (hkNew30 : kNew ≤ 30)
    (hNextBuckets : reserveRehashNextBuckets oldEntries = 2 ^ kNew)
    (hWillResize : reserveRehashWillResize oldEntries = true)
    (hOldItemsLtCap : hOld.items.toNat < fullCapacity (2 ^ kNew))
    (hLiveLe : M.liveCost oldEntries ≤ liveUsed)
    (hBudgetOk : liveUsed + M.cost (tableAllocBytes16 (2 ^ kNew)) ≤ netBudget) :
    let Post := (reserveRehashOneV4Spec M mapPtr oldEntries m netBudget liveUsed sc).post
      [.int .w64 mapPtr, .int .w64 1#64, .int .w64 0#64, .int .w64 1#64, .int .w64 0#64, .int .w64 0#64]
    let PostB : List Val → X86.SepProp := fun rets => |==> (X86.ptsToUninit (ab 0) 24 ∗ Post rets)
    X86.ptsToUninit (ab 0) 8 ∗
    X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
    X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
    rawMapHdrOwn mapPtr .full hOld ∗
    TableBackingOwn M.Block hOld oldEntries ∗
    M.Pool netBudget liveUsed (liveTableCount oldEntries) sc ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 10
        [.int .w64 raxV, rdxV, .int .w64 (BitVec.ofNat 64 (2 ^ kNew)),
         .int .w64 rsiV, .int .w64 rdiV, .int .w64 r8V, .int .w64 r9V,
         .int .w64 hOld.bucketMask] := by
  intro Post PostB
  let req := tableAllocBytes16 (2 ^ kNew)
  have hReqDecomp := tableAllocBytes16_no_overflow hkNew30
  have hPow30 : 2 ^ 30 = 1073741824 := by decide
  have hLe30 : 2 ^ kNew ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkNew30
  have hGe4 : 4 ≤ 2 ^ kNew := show 2 ^ 2 ≤ 2 ^ kNew from Nat.pow_le_pow_right (by omega) hkNew2
  have hPow64 : 2 ^ 36 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hMax7f : (0x7ffffffffffffff0#64 : BitVec 64).toNat = 2 ^ 63 - 16 := by decide
  have hPow63 : 2 ^ 36 < 2 ^ 63 - 16 := by
    have h36 : 2 ^ 36 = 68719476736 := by decide
    have h63 : 2 ^ 63 = 9223372036854775808 := by decide
    omega
  have hShl16 : BitVec.ofNat 64 (2 ^ kNew) <<< 4 = BitVec.ofNat 64 (16 * 2 ^ kNew) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 ^ kNew < 2 ^ 64),
      Nat.shiftLeft_eq, show (2 ^ 4 : Nat) = 16 by decide, Nat.mul_comm]
  have hAdd16 : BitVec.ofNat 64 (2 ^ kNew) + 16#64 = BitVec.ofNat 64 (2 ^ kNew + 16) := by
    rw [BitVec.ofNat_add]
  have hReqBv : BitVec.ofNat 64 (2 ^ kNew + 16) + BitVec.ofNat 64 (16 * 2 ^ kNew) = BitVec.ofNat 64 req := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  have hNoAddU : BitVec.uaddOverflow (BitVec.ofNat 64 (2 ^ kNew + 16)) (BitVec.ofNat 64 (16 * 2 ^ kNew)) = false := by
    rw [BitVec.uaddOverflow, decide_eq_false_iff_not]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ kNew + 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * 2 ^ kNew < 2 ^ 64)]
    omega
  have hNotUlt : (0x7ffffffffffffff0#64 : BitVec 64).ult (BitVec.ofNat 64 req) = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, hMax7f, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : req < 2 ^ 64)]
    omega
  have hNoOvf : evalOvfPred .addU W.w64 (BitVec.ofNat 64 (2 ^ kNew + 16)) (BitVec.ofNat 64 (16 * 2 ^ kNew)) = false := by
    dsimp only [evalOvfPred, W.bits]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ kNew + 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * 2 ^ kNew < 2 ^ 64), decide_eq_false_iff_not]
    omega
  -- Step Block 10 -> Block 12!
  prog_steps_block
  simp only [
    W.bits,
    L2.cmpPredInvert, evalCmpPred, hAdd16, hShl16, hReqBv,
    hNotUlt, hNoOvf, Bool.false_eq_true, ↓reduceIte]
  simp only [show (BitVec.truncate 8 (0#64 : BitVec 64) ||| BitVec.truncate 8 (0#64 : BitVec 64) == 0#8) = true by decide,
    ↓reduceIte]
  -- Block 12: split `ptsToUninit (ab 0) 8`, store `.w32`, call 2 (`no_alloc_shim`), call 3 (`__rust_alloc`)!
  rw [rrAlloca8_split4 (ab 0)]
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.ptsToUninit (ab 0) 4 ∗
    (X86.ptsToUninit (ab 0 + 4#64) 4 ∗
     X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
     X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
     rawMapHdrOwn mapPtr .full hOld ∗
     TableBackingOwn M.Block hOld oldEntries ∗
     M.Pool netBudget liveUsed (liveTableCount oldEntries) sc)) ?_
  prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt]
  -- `.call 2` (`__rust_no_alloc_shim_is_unstable_v2`)
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (spec := rustNoAllocShimV4Spec)
    (F := X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (r9V.truncate 32)) ∗
          X86.ptsToUninit (ab 0 + 4#64) 4 ∗
          X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
          X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
          rawMapHdrOwn mapPtr .full hOld ∗
          TableBackingOwn M.Block hOld oldEntries ∗
          M.Pool netBudget liveUsed (liveTableCount oldEntries) sc)
    hNoShimCall
    (by dsimp only [rustNoAllocShimV4Spec]; change _ ⊢ (X86.emp ∗ _); sep_perm)
    (fun rets => by
      dsimp only [rustNoAllocShimV4Spec]
      apply X86.pure_sepConj_elim_left; rintro ⟨_, rfl⟩
      prog_steps_block
      -- `.call 3` (`__rust_alloc(req, 16)`)
      have hReqNat : (BitVec.ofNat 64 req).toNat = req := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hNewSwissReq : IsSwissTableReq16 req := ⟨kNew, hkNew2, hkNew30, rfl⟩
      have hLt2 : liveTableCount oldEntries < 2 := by
        unfold liveTableCount; split <;> omega
      refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
        (spec := rustAllocV4Spec M (BitVec.ofNat 64 req) 16#64 netBudget liveUsed (liveTableCount oldEntries) sc)
        (F := X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (r9V.truncate 32)) ∗
              X86.ptsToUninit (ab 0 + 4#64) 4 ∗
              X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
              X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
              rawMapHdrOwn mapPtr .full hOld ∗
              TableBackingOwn M.Block hOld oldEntries)
        (hAllocCall (BitVec.ofNat 64 req) 16#64 netBudget liveUsed (liveTableCount oldEntries) sc)
        (by
          dsimp only [envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, rustAllocV4Spec]
          rw [hReqNat]
          change _ ⊢ ((⌜_⌝ ∗ M.Pool netBudget liveUsed (liveTableCount oldEntries) sc) ∗ _)
          refine X86.Entails.trans (by sep_perm : _ ⊢ M.Pool netBudget liveUsed (liveTableCount oldEntries) sc ∗ _) ?_
          refine X86.sepConj_mono (X86.pure_sepConj_intro_left
            ⟨rfl, rfl, rfl, hNewSwissReq, hLt2, hBudgetOk⟩
            X86.Entails.rfl) (by sep_perm))
        (fun rets3 => by
          change (_ ∗ _) ⊢ _
          dsimp only [rustAllocV4Spec]
          rw [hReqNat]
          refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
          refine X86.sepExists_elim fun newBase => ?_
          refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
          apply X86.pure_sepConj_elim_left
          rintro ⟨rfl, hNewBaseNe, hNewBaseAlign, hNewBaseVa, hNewBase64⟩
          prog_steps_block
          have hBaseNe0 : (newBase &&& newBase == 0#64) = false := by
            rw [BitVec.and_self, beq_eq_false_iff_ne]; exact hNewBaseNe
          simp only [hBaseNe0, Bool.false_eq_true, ↓reduceIte]
          -- Block 13! Compute `newFullCap`, absorb 4-byte `ptsTo` + 4-byte `ptsToUninit` into `ptsToUninit (ab 0) 8` at `.store .w64`!
          let newMask : BitVec 64 := BitVec.ofNat 64 (2 ^ kNew - 1)
          let newFullCap : BitVec 64 := BitVec.ofNat 64 (fullCapacity (2 ^ kNew))
          let newCtrl : BitVec 64 := newBase + BitVec.ofNat 64 (16 * 2 ^ kNew)
          have hNewMaskCalc : BitVec.ofNat 64 (2 ^ kNew) + 0xffffffffffffffff#64 = newMask := by
            apply BitVec.eq_of_toNat_eq
            have hFF : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
            dsimp only [newMask]
            rw [BitVec.toNat_add, hFF, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 2 ^ kNew < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 ^ kNew - 1 < 2 ^ 64)]
            have hEq : 2 ^ kNew + (2 ^ 64 - 1) = (2 ^ kNew - 1) + 2 ^ 64 := by omega
            rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hFullCapCalc :
              (if (BitVec.ofNat 64 (2 ^ kNew)).ult 9#64 = true then newMask
               else (BitVec.ofNat 64 (2 ^ kNew) &&& 0xfffffffffffffff8#64) - (BitVec.ofNat 64 (2 ^ kNew) >>> 3)) =
                newFullCap := by
            have hFC := fullCapacity16_x86_mask hkNew2 hkNew30
            have hB : newMask + 1#64 = BitVec.ofNat 64 (2 ^ kNew) := by
              apply BitVec.eq_of_toNat_eq
              dsimp only [newMask]
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : 2 ^ kNew - 1 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
                Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ kNew),
                Nat.mod_eq_of_lt (by omega : 2 ^ kNew < 2 ^ 64)]
            have hUltEq : (BitVec.ofNat 64 (2 ^ kNew)).ult 9#64 = decide (2 ^ kNew < 9) := by
              rw [BitVec.ult, BitVec.toNat_ofNat, show (9#64 : BitVec 64).toNat = 9 from rfl,
                Nat.mod_eq_of_lt (by omega : 2 ^ kNew < 2 ^ 64)]
            have hLt8 : (BitVec.ofNat 64 (2 ^ kNew)).ult 9#64 = (newMask.ult 8#64) := by
              rw [hUltEq, BitVec.ult, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
                Nat.mod_eq_of_lt (by omega : 2 ^ kNew - 1 < 2 ^ 64)]
              by_cases h : 2 ^ kNew < 9 <;> simp [h] <;> omega
            rw [hLt8]
            have hFC' :
                (if newMask.ult 8#64 = true then newMask
                 else ((newMask + 1#64) &&& 0xfffffffffffffff8#64) - ((newMask + 1#64) >>> 3)) =
                newFullCap := by
              simpa [BitVec.lt_def, BitVec.ult, newMask, newFullCap] using hFC
            rw [hB] at hFC'
            exact hFC'
          -- Step Block 13 pure + undef ops up to `.store .w64` at `ab 0 + 0`!
          wp_erased_enter_l2
          repeat' (first | wp_erased_pure | refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun _ _ => ?_)
          refine ProofLib.V4.Tactics.wpOps_store_bupd_erased (A := x86V4Arch) (w := .w64) (a := ab 0)
            (F := X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
                  X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
                  rawMapHdrOwn mapPtr .full hOld ∗
                  TableBackingOwn M.Block hOld oldEntries ∗
                  M.Block newBase req ∗
                  X86.ptsToUninit newBase req ∗
                  M.Pool netBudget (liveUsed + M.cost req) (liveTableCount oldEntries + 1) sc)
            ?_ ?_ ?_
          · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, Val.as64]
          · have h4 : X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (r9V.truncate 32)) ⊢ |==> X86.ptsToUninit (ab 0) 4 := by
              simpa [AsmCore.leBytes32] using X86.ptsTo_to_uninit (ab 0) (AsmCore.leBytes32 (r9V.truncate 32))
            have hJoin8 : X86.ptsToUninit (ab 0) 4 ∗ X86.ptsToUninit (ab 0 + 4#64) 4 ⊢ X86.ptsToUninit (ab 0) 8 := by
              rw [show (8 : Nat) = 4 + 4 by decide, X86.ptsToUninit_add (by decide)]
              exact X86.Entails.rfl
            refine X86.Entails.trans (by sep_perm : _ ⊢
              (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (r9V.truncate 32)) ∗ X86.ptsToUninit (ab 0 + 4#64) 4) ∗ _) ?_
            refine X86.Entails.trans (X86.sepConj_mono (X86.sepConj_mono h4 X86.Entails.rfl) X86.Entails.rfl) ?_
            refine X86.Entails.trans (X86.sepConj_mono (X86.bupd_frame_r _ _) X86.Entails.rfl) ?_
            refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
            refine X86.sepConj_mono hJoin8 (by sep_perm)
          · -- Split `ptsToUninit newBase req` into buckets (`16 * 2^kNew`) + ctrl (`2^kNew + 16`)!
            have hSplitNew : X86.ptsToUninit newBase req ⊢
                TableBucketsOwn newCtrl (List.replicate (2 ^ kNew) Pure.BucketEntry.empty) ∗
                X86.ptsToUninit newCtrl (2 ^ kNew + 16) := by
              rw [show req = 16 * 2 ^ kNew + (2 ^ kNew + 16) from hReqDecomp.2.2.symm,
                X86.ptsToUninit_add (by omega)]
              have hSubCtrl : newCtrl - BitVec.ofNat 64 (16 * 2 ^ kNew) = newBase := by
                dsimp only [newCtrl]; bv_omega
              refine X86.sepConj_mono ?_ X86.Entails.rfl
              unfold TableBucketsOwn
              rw [List.length_replicate, ← hSubCtrl]
              exact tableBucketsPrefixOwn_of_uninit newCtrl (2 ^ kNew) (2 ^ kNew) (by omega)
            change (X86.ptsTo (ab 0) .full _ ∗ _) ⊢ _
            simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, Val.encodeLE, Val.asInt, Val.as64, Val.asBool, evalCorePureOp,
              ↓reduceDIte, W.bits, Bool.false_eq_true, ↓reduceIte, evalBinOp,
              show (3#8 : BitVec 8).toNat = 3 from rfl,
              show (3#64 : BitVec 64).toNat % 64 = 3 from rfl,
              hNewMaskCalc]
            have hSelCapEq : ∀ (b : Bool),
                (if b = true then Val.int W.w64 newMask
                 else Val.int W.w64 ((BitVec.ofNat 64 (2 ^ kNew) &&& 0xfffffffffffffff8#64) - BitVec.ofNat 64 (2 ^ kNew) >>> 3)).ty = Ty.int W.w64 := by
              intro b; cases b <;> rfl
            simp only [hSelCapEq, ↓reduceIte]
            have hIfCap : (if (BitVec.ofNat 64 (2 ^ kNew)).ult 9#64 = true then Val.int W.w64 newMask
                else Val.int W.w64 ((BitVec.ofNat 64 (2 ^ kNew) &&& 0xfffffffffffffff8#64) - BitVec.ofNat 64 (2 ^ kNew) >>> 3)) =
                Val.int W.w64 newFullCap := by
              by_cases hU : (BitVec.ofNat 64 (2 ^ kNew)).ult 9#64 = true
              · simp only [hU, ↓reduceIte]; exact congrArg (Val.int W.w64) (by simpa [hU] using hFullCapCalc)
              · simp only [hU]; exact congrArg (Val.int W.w64) (by simpa [hU] using hFullCapCalc)
            rw [hIfCap]; dsimp only
            refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToUninit newBase req ∗ _) ?_
            refine X86.Entails.trans (X86.sepConj_mono hSplitNew X86.Entails.rfl) ?_
            prog_steps_block
            refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
              (spec := memsetUninitV4Spec newCtrl Pure.TAG_EMPTY (2 ^ kNew + 16))
              (F := TableBucketsOwn newCtrl (List.replicate (2 ^ kNew) Pure.BucketEntry.empty) ∗
                    X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
                    X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
                    X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
                    rawMapHdrOwn mapPtr .full hOld ∗
                    TableBackingOwn M.Block hOld oldEntries ∗
                    M.Block newBase req ∗
                    M.Pool netBudget (liveUsed + M.cost req) (liveTableCount oldEntries + 1) sc)
              (hMemsetCall newCtrl Pure.TAG_EMPTY (2 ^ kNew + 16))
              (by
                dsimp only [envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                  Option.getD_some, memsetUninitV4Spec]
                change _ ⊢ ((⌜_⌝ ∗ X86.ptsToUninit newCtrl (2 ^ kNew + 16)) ∗ _)
                refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToUninit newCtrl (2 ^ kNew + 16) ∗ _) ?_
                have hkNewLe30 : 2 ^ kNew ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkNew30
                refine X86.sepConj_mono (X86.pure_sepConj_intro_left
                  ⟨rfl, rfl, by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                      (Nat.lt_of_le_of_lt (Nat.add_le_add_right hkNewLe30 16) (by decide))]⟩
                  X86.Entails.rfl) (by sep_perm))
              (fun rets4 => by
                dsimp only [memsetUninitV4Spec]
                change ((⌜_⌝ ∗ X86.ptsTo newCtrl .full (List.replicate (2 ^ kNew + 16) Pure.TAG_EMPTY)) ∗ _) ⊢ _
                have hRepMirror : List.replicate (2 ^ kNew + 16) Pure.TAG_EMPTY =
                    mirrorCtrlBytes16 (2 ^ kNew) ((List.replicate (2 ^ kNew) Pure.BucketEntry.empty).map Pure.BucketEntry.ctrlByte) := by
                  rw [List.map_replicate, Pure.BucketEntry.ctrlByte]
                  exact (mirrorCtrlBytes16_replicate_empty (pow2_ge_four_cases hkNew2)).symm
                rw [hRepMirror]
                refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜rets4 = [.int .w64 newCtrl]⌝ ∗ _) ?_
                apply X86.pure_sepConj_elim_left; rintro rfl
                -- Step Block 13 tail: load `mapPtr` from `ab 0 + 16`, load `oldCtrl` from `mapPtr + 0`, load `oldItems` from `ab 0 + 8`!
                dsimp only [rawMapHdrOwn]
                prog_steps_block
                wp_erased_term
                by_cases hIt0 : hOld.items = 0#64
                · -- `oldItems = 0`: jump directly to Block 48 (`rrResizeBlk48_49_ok`)!
                  simp only [hIt0, beq_self_eq_true, ↓reduceIte]
                  have hIt0Nat : hOld.items.toNat = 0 := by rw [hIt0]; rfl
                  have hM0 : m = [] := SwissTableInv16_clear_empty_items (hIt0Nat ▸ hOldInv) hOldRef
                  have hNewSw0 : SwissTableInv16 (List.replicate (2 ^ kNew) Pure.BucketEntry.empty)
                      (fullCapacity (2 ^ kNew) - hOld.items.toNat) hOld.items.toNat := by
                    rw [hIt0Nat, Nat.sub_zero]; exact SwissTableInv16_replicate_empty hkNew2 hkNew30
                  have hNewRef0 : Pure.RefinesAssocMap (List.replicate (2 ^ kNew) Pure.BucketEntry.empty) m := by
                    rw [hM0]; exact RefinesAssocMap_replicate_empty (2 ^ kNew)
                  have hNewNoDel0 : (List.replicate (2 ^ kNew) Pure.BucketEntry.empty).countP Pure.BucketEntry.isDeleted = 0 := by
                    simp [Pure.BucketEntry.isDeleted]
                  refine X86.Entails.trans (by
                    dsimp only [rawMapHdrOwn, req]; rw [hIt0]; sep_perm : _ ⊢
                    X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
                    X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
                    X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
                    rawMapHdrOwn mapPtr .full hOld ∗
                    TableBackingOwn M.Block hOld oldEntries ∗
                    M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
                    TableBucketsOwn newCtrl (List.replicate (2 ^ kNew) Pure.BucketEntry.empty) ∗
                    X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) ((List.replicate (2 ^ kNew) Pure.BucketEntry.empty).map Pure.BucketEntry.ctrlByte)) ∗
                    M.Pool netBudget (liveUsed + M.cost (tableAllocBytes16 (2 ^ kNew))) (liveTableCount oldEntries + 1) sc) ?_
                  exact rrResizeBlk48_49_ok hDeallocCall hMapNe hMapAlign hMapBound hOldInv hkNew2 hkNew30
                    (List.length_replicate) hNextBuckets hWillResize hNewNoDel0 hNewSw0 hNewRef0
                    hOldItemsLtCap hNewBaseNe hNewBaseAlign rfl hNewBaseVa hNewBase64 hLiveLe hBudgetOk
                · -- `oldItems != 0`: jump to Block 14 -> Block 15 (`rrResizeScanLoop_ok`)!
                  have hItNeF : (hOld.items == 0#64) = false := beq_false_of_ne hIt0
                  simp only [hItNeF, Bool.false_eq_true, ↓reduceIte]
                  have hItPos : 0 < hOld.items.toNat := Classical.byContradiction fun h0 => by
                    apply hIt0; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_zero]; omega
                  have hOldInvKeep := hOldInv
                  rcases hOldInv with ⟨rfl, _, hItNil⟩ | ⟨kOld, hkOld2, hkOld30, hOldLenK, hOldItemsEq, hOldCnt, _, _⟩
                  · omega
                  have hOldNotEmp : oldEntries.isEmpty = false := by
                    cases oldEntries with
                    | nil => simp at hOldLenK; have := Nat.pow_pos (a := 2) (n := kOld) (by omega); omega
                    | cons _ _ => rfl
                  simp only [TableBackingOwn, hOldNotEmp, Bool.false_eq_true, ↓reduceIte, hOldLenK]
                  refine X86.Entails.trans (by sep_perm : _ ⊢
                    ⌜hOld.bucketMask = BitVec.ofNat 64 (2 ^ kOld - 1) ∧
                      hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld) ≠ 0#64 ∧
                      (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat % 16 = 0 ∧
                      hOld.ctrl.toNat = (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + 16 * 2 ^ kOld ∧
                      (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ X86.X86_USER_VA_LIMIT.toNat ∧
                      (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ 2 ^ 64⌝ ∗ _) ?_
                  apply X86.pure_sepConj_elim_left
                  rintro ⟨hOldMaskEq, hOldBaseNe, hOldBaseAlign, hOldCtrlNat, hOldBaseVa, hOldBase64⟩
                  have hOldCtrlAlign : hOld.ctrl.toNat % 16 = 0 := by omega
                  have hOldAlign0 : (hOld.ctrl &&& 15#64) = 0#64 := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl,
                      Nat.and_two_pow_sub_one_eq_mod _ 4]; exact hOldCtrlAlign
                  let oldMbs := mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)
                  have hbOld : oldEntries.length = 4 ∨ oldEntries.length = 8 ∨ 16 ≤ oldEntries.length := by
                    rw [hOldLenK]; exact pow2_ge_four_cases hkOld2
                  have hOldMbsLen : oldMbs.length = 2 ^ kOld + 16 := by
                    simpa [oldMbs, hOldLenK] using mirrorCtrlBytes16_length (List.length_map _) hbOld
                  -- Step Block 14: aligned load 16 bytes at `hOld.ctrl + 0`, `pmovmskb`, `~mask`, load `oldItems`!
                  refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo hOld.ctrl .full oldMbs ∗ _) ?_
                  wp_erased_enter_l2
                  repeat' wp_erased_pure
                  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) ?_ ?_
                  · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
                      hOldAlign0, beq_self_eq_true]
                  refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
                    (base := hOld.ctrl) (idx := 0) (bs := oldMbs)
                    (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                          Option.getD_some, Val.as64, BitVec.add_zero])
                    (by simp only [MemW.bytes, hOldMbsLen]; omega) ?_
                  have hDec14 : Val.decodeLE .w128 ((oldMbs.drop 0).take 16) =
                      .v128 (AsmCore.word128OfBytesLE ((oldMbs.drop 0).take 16) 0) := rfl
                  simp only [MemW.bytes]
                  rw [hDec14]
                  suffices hGen14 : ∀ (pm14 : BitVec 64),
                      pm14 = _root_.X86.computePmovmskbAux (AsmCore.word128OfBytesLE ((oldMbs.drop 0).take 16) 0) 16 0#64 →
                      X86.ptsTo hOld.ctrl .full oldMbs ∗ _ ⊢ _ by
                    exact hGen14 _ rfl
                  intro pm14 hPm14Eq
                  refine wpOps_isaRaw_eval (A := x86V4Arch)
                    (vs := [.v128 (AsmCore.word128OfBytesLE ((oldMbs.drop 0).take 16) 0)]) (out := .int .w64 pm14)
                    rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hPm14Eq.symm)) ?_
                  have hMask14Bits : ∀ l < 16,
                      (((~~~pm14.truncate 32).zeroExtend 64).truncate 16).getLsbD l = true ↔
                        (l < oldEntries.length ∧ ∃ k v, oldEntries[l]? = some (Pure.BucketEntry.full k v)) := by
                    intro l hl
                    have hG := groupFullMask16_getLsbD hkOld2 hOldLenK (by omega : 0 < oldEntries.length) rfl
                    have hGl := hG l hl
                    have hBit : (((~~~pm14.truncate 32).zeroExtend 64).truncate 16).getLsbD l =
                        (~~~pm14.truncate 16).getLsbD l := by
                      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_not, hl,
                        show l < 32 by omega, show l < 64 by omega, decide_true, Bool.true_and]
                    rw [hBit, hPm14Eq]
                    simpa [oldMbs, hOldLenK] using hGl
                  clear hPm14Eq hDec14
                  change (X86.ptsTo hOld.ctrl .full oldMbs ∗ _) ⊢ _
                  prog_steps_block
                  wp_erased_term
                  have hScanInit := resizeScanInv16_init hOldInvKeep hkOld2 hOldLenK hkNew2 hkNew30 hMask14Bits
                  have hItemsOfNat : BitVec.ofNat 64 hOld.items.toNat = hOld.items :=
                    BitVec.eq_of_toNat_eq (by simp)
                  refine X86.Entails.trans (by
                    dsimp only [rawMapHdrOwn, req]; sep_perm : _ ⊢
                    X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
                    X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
                    X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
                    rawMapHdrOwn mapPtr .full hOld ∗
                    M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
                    TableBucketsOwn hOld.ctrl oldEntries ∗
                    X86.ptsTo hOld.ctrl .full oldMbs ∗
                    M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
                    TableBucketsOwn newCtrl (List.replicate (2 ^ kNew) Pure.BucketEntry.empty) ∗
                    X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) ((List.replicate (2 ^ kNew) Pure.BucketEntry.empty).map Pure.BucketEntry.ctrlByte)) ∗
                    M.Pool netBudget (liveUsed + M.cost (tableAllocBytes16 (2 ^ kNew))) (liveTableCount oldEntries + 1) sc) ?_
                  simpa [hItemsOfNat, Pure.FX_SEED, BitVec.add_zero] using
                    rrResizeScanLoop_ok hDeallocCall hMapNe hMapAlign hMapBound hOldInvKeep hkOld2 hkOld30 hOldLenK
                      hOldRef hOldItemsEq hOldCtrlAlign hOldMaskEq hOldBaseNe hOldBaseAlign hOldCtrlNat hOldBaseVa hOldBase64
                      hkNew2 hkNew30 hNextBuckets hWillResize hOldItemsLtCap hNewBaseNe hNewBaseAlign rfl hNewBaseVa hNewBase64
                      hLiveLe hBudgetOk
                      hOld.items.toNat 0 (fullCapacity (2 ^ kNew)) 0 (List.replicate (2 ^ kNew) Pure.BucketEntry.empty)
                      ((~~~pm14.truncate 32).zeroExtend 64)
                      (by omega) (by omega) (by omega) (Nat.pow_pos (by omega)) rfl hScanInit)))

private theorem capacityToBuckets_small_pow2 {c : Nat} (hPos : 0 < c) (hLt15 : c < 15) :
    ∃ k : Nat, 2 ≤ k ∧ k ≤ 4 ∧ capacityToBuckets c = 2 ^ k ∧ c ≤ fullCapacity (2 ^ k) := by
  have hAll : ∀ m : Fin 15, 0 < m.val →
      (capacityToBuckets m.val = 4 ∧ m.val ≤ fullCapacity 4) ∨
      (capacityToBuckets m.val = 8 ∧ m.val ≤ fullCapacity 8) ∨
      (capacityToBuckets m.val = 16 ∧ m.val ≤ fullCapacity 16) := by decide
  rcases hAll ⟨c, hLt15⟩ hPos with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨2, by omega, by omega, h1, h2⟩
  · exact ⟨3, by omega, by omega, h1, h2⟩
  · exact ⟨4, by omega, by omega, h1, h2⟩

private theorem bit8_64_ge32 {i : Nat} (hi : i < 64) (hge : ¬(i < 32)) :
    (8#64 : BitVec 64).getLsbD i = false := by
  have hAll : ∀ j : Fin 64, ¬(j.val < 32) → (8#64 : BitVec 64).getLsbD j.val = false := by decide
  exact hAll ⟨i, hi⟩ hge

private theorem bv_sub_one_of_add_one {a b : BitVec 64} (h : a + 1#64 = b) : a = b - 1#64 := by
  rw [← h, BitVec.add_sub_cancel]

private theorem magic_const_toNat :
    (0x2492492492492493#64 : BitVec 64).toNat = 0x2492492492492493 := by
  have h232 : 2 ^ 32 = 4294967296 := by decide
  have h264 : 2 ^ 64 = 18446744073709551616 := by
    rw [show (64 : Nat) = 32 + 32 from rfl, Nat.pow_add, h232]
  rw [BitVec.toNat_ofNat, h264, Nat.mod_eq_of_lt (by omega)]

private theorem rrBlk8_shl3 {newCap : Nat} (hLt : newCap < 2 ^ 30) :
    BitVec.ofNat 64 newCap <<< 3 = BitVec.ofNat 64 (8 * newCap) := by
  have hPow64 : 2 ^ 33 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h30_33 : 8 * 2 ^ 30 = 2 ^ 33 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * newCap < 2 ^ 64),
    Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt (by omega : 8 * newCap < 2 ^ 64)]

private theorem rrBlk8_div7_step {x mulHiN : Nat} (hx : x < 2 ^ 33) (hmul : mulHiN ≤ x) :
    (((BitVec.ofNat 64 x - BitVec.ofNat 64 mulHiN) >>> 1) + BitVec.ofNat 64 mulHiN) >>> 2 =
    BitVec.ofNat 64 ((((x - mulHiN) / 2) + mulHiN) / 4) := by
  have hPow64 : 2 ^ 33 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hSubBv : BitVec.ofNat 64 x - BitVec.ofNat 64 mulHiN = BitVec.ofNat 64 (x - mulHiN) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : mulHiN < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : x - mulHiN < 2 ^ 64)]
    have : 2 ^ 64 - mulHiN + x = (x - mulHiN) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hShr1 : BitVec.ofNat 64 (x - mulHiN) >>> 1 = BitVec.ofNat 64 ((x - mulHiN) / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  have hAddBv : BitVec.ofNat 64 ((x - mulHiN) / 2) + BitVec.ofNat 64 mulHiN =
      BitVec.ofNat 64 ((x - mulHiN) / 2 + mulHiN) := by rw [← BitVec.ofNat_add]
  have hShr2 : BitVec.ofNat 64 ((x - mulHiN) / 2 + mulHiN) >>> 2 =
      BitVec.ofNat 64 (((x - mulHiN) / 2 + mulHiN) / 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  rw [hSubBv, hShr1, hAddBv, hShr2]

/-- Part 1 of Block 8 arithmetic: `(8 * newCap) / 7` via magic multiplier `0x2492492492492493`. -/
private theorem rrBlk8_div7 {newCap : Nat} (hNewCapLe : newCap ≤ 7 * 2 ^ 27) :
    (((BitVec.ofNat 64 newCap <<< 3 -
        BitVec.ofNat 64 ((BitVec.ofNat 64 newCap <<< 3).toNat * (0x2492492492492493#64 : BitVec 64).toNat / 2 ^ 64)) >>> 1) +
      BitVec.ofNat 64 ((BitVec.ofNat 64 newCap <<< 3).toNat * (0x2492492492492493#64 : BitVec 64).toNat / 2 ^ 64)) >>> 2 =
    BitVec.ofNat 64 ((8 * newCap) / 7) := by
  have hPow64 : 2 ^ 33 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h7_30 : 7 * 2 ^ 27 < 2 ^ 30 := by decide
  have h30_33 : 8 * 2 ^ 30 = 2 ^ 33 := by decide
  have hShl3 := rrBlk8_shl3 (newCap := newCap) (by omega)
  have hToNat8 : (BitVec.ofNat 64 (8 * newCap)).toNat = 8 * newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * newCap < 2 ^ 64)]
  rw [hShl3, hToNat8, magic_const_toNat]
  have hMulHiLe : (8 * newCap * 0x2492492492492493) / 2 ^ 64 ≤ 8 * newCap := by
    have h232 : 2 ^ 32 = 4294967296 := by decide
    have h264 : 2 ^ 64 = 18446744073709551616 := by
      rw [show (64 : Nat) = 32 + 32 from rfl, Nat.pow_add, h232]
    have hM : 0x2492492492492493 ≤ 2 ^ 64 := by rw [h264]; omega
    have hMul := Nat.mul_le_mul_left (8 * newCap) hM
    rw [Nat.mul_comm (8 * newCap) (2 ^ 64)] at hMul
    exact Nat.div_le_of_le_mul hMul
  rw [rrBlk8_div7_step (by omega) hMulHiLe, magic_div7_eq (x := 8 * newCap) (by omega)]

/-- Part 2 of Block 8 arithmetic: `bsr` + `0xffffffffffffffff >>> ~bsr = 2^kNew - 1`. -/
private theorem rrBlk8_bsr {qNat kNew : Nat} (fallback : BitVec 64)
    (hqGe2 : 2 ≤ qNat) (hqLt : qNat < 2 ^ 33)
    (hkNew5 : 5 ≤ kNew) (hkNew30 : kNew ≤ 30)
    (hLo : 2 ^ (kNew - 1) ≤ qNat - 1) (hHi : qNat - 1 < 2 ^ kNew) :
    (0xffffffffffffffff#64 : BitVec 64) >>>
      ((BitVec.zeroExtend 64
          (~~~BitVec.truncate 32
              (if (BitVec.ofNat 64 qNat == 1#64) = true then fallback
               else 63#64 - BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 qNat - 1#64))))).toNat % 64) =
    BitVec.ofNat 64 (2 ^ kNew - 1) := by
  have hPow64 : 2 ^ 33 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hDiv7Sub1 : BitVec.ofNat 64 qNat - 1#64 = BitVec.ofNat 64 (qNat - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : qNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : qNat - 1 < 2 ^ 64)]
    have : 2 ^ 64 - 1 + qNat = (qNat - 1) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hDiv7Ne1 : (BitVec.ofNat 64 qNat == 1#64) = false := by
    have hNe : BitVec.ofNat 64 qNat ≠ 1#64 := fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl] at this
      omega
    simp [hNe]
  have hyNatToNat : (BitVec.ofNat 64 (qNat - 1)).toNat = qNat - 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hBsr := bsr64_shift_pow2 (y := BitVec.ofNat 64 (qNat - 1)) (h := kNew - 1)
    (by omega) (by omega)
    (by rw [hyNatToNat]; exact hLo)
    (by rw [hyNatToNat, Nat.sub_add_cancel (by omega)]; exact hHi)
  dsimp only at hBsr
  rw [Nat.sub_add_cancel (by omega)] at hBsr
  have hAnd63 : ∀ cl : BitVec 64,
      (0xffffffffffffffff#64 : BitVec 64) >>> (cl.toNat % 64) =
      (0xffffffffffffffff#64 : BitVec 64) >>> (cl &&& 63#64) := by
    intro cl
    have hEqShift : (0xffffffffffffffff#64 : BitVec 64) >>> (cl &&& 63#64) =
        (0xffffffffffffffff#64 : BitVec 64) >>> (cl &&& 63#64).toNat := rfl
    rw [hEqShift]; congr 1
    rw [BitVec.toNat_and, show (63#64 : BitVec 64).toNat = 63 from rfl,
      Nat.and_two_pow_sub_one_eq_mod _ 6]
  rw [hDiv7Ne1, ite_eq_right Bool.false_ne_true, hDiv7Sub1, hAnd63, bv_sub_one_of_add_one hBsr]
  have hPowPos : 1 ≤ 2 ^ kNew := Nat.pow_pos (by omega)
  have hLe30 : 2 ^ kNew ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkNew30
  have hPow30 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 ^ kNew < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 ^ kNew - 1 < 2 ^ 64)]
  have : 2 ^ 64 - 1 + 2 ^ kNew = (2 ^ kNew - 1) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Resize path entry (Blocks `2 -> 3/7/8/9 -> 10`): spills `mapPtr` and `hOld.items` to stack
    alloca, computes `newCap = max (oldFullCap + 1) (oldItems + 1)` and `2 ^ kNew =
    capacityToBuckets newCap`, then enters `rrResizeBlk10_ok`. -/
private theorem rrResizePath_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {mapPtr fallib oldBucketsBv rcx32 : BitVec 64} {rdxV : Val}
    {hOld : RawMapHdr} {oldEntries : List Pure.BucketEntry} {m : CliMap}
    {netBudget liveUsed : Nat} {sc : Bool}
    (hNoShimCall : envCtx.calls 2 ccSysv6 rustNoAllocShimV4Spec)
    (hAllocCall : ∀ sz al nb lu lt sc', envCtx.calls 3 ccSysv6 (rustAllocV4Spec M sz al nb lu lt sc'))
    (hMemsetCall : ∀ dst b n, envCtx.calls 4 ccSysv6 (memsetUninitV4Spec dst b n))
    (hDeallocCall : ∀ ptr sz al nb lu lt sc', envCtx.calls 7 ccSysv6 (rustDeallocV4Spec M ptr sz al nb lu lt sc'))
    (hMapNe : mapPtr ≠ 0#64) (hMapAlign : mapPtr.toNat % 8 = 0)
    (hMapBound : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hOldInv : SwissTableInv16 oldEntries hOld.growthLeft.toNat hOld.items.toNat)
    (hOldRef : Pure.RefinesAssocMap oldEntries m)
    (hLenLe29 : oldEntries.length ≤ 2 ^ 29)
    (hWillResize : reserveRehashWillResize oldEntries = true)
    (hLiveLe : M.liveCost oldEntries ≤ liveUsed)
    (hBudgetOk : liveUsed + M.cost (tableAllocBytes16 (reserveRehashNextBuckets oldEntries)) ≤ netBudget) :
    let Post := (reserveRehashOneV4Spec M mapPtr oldEntries m netBudget liveUsed sc).post
      [.int .w64 mapPtr, .int .w64 1#64, .int .w64 0#64, .int .w64 1#64, .int .w64 0#64, .int .w64 0#64]
    let PostB : List Val → X86.SepProp := fun rets => |==> (X86.ptsToUninit (ab 0) 24 ∗ Post rets)
    let oldFullCap : Nat := fullCapacity oldEntries.length
    X86.ptsToUninit (ab 0) 24 ∗
    rawMapHdrOwn mapPtr .full hOld ∗
    TableBackingOwn M.Block hOld oldEntries ∗
    M.Pool netBudget liveUsed (liveTableCount oldEntries) sc ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 2
        [.int .w64 fallib, rdxV, .int .w64 mapPtr, .int .w64 hOld.items,
         .int .w64 (hOld.items + 1#64), .int .w64 mapPtr, .int .w64 oldBucketsBv,
         .int .w64 rcx32, .int .w64 hOld.bucketMask, .int .w64 (BitVec.ofNat 64 oldFullCap)] := by
  intro Post PostB oldFullCap
  have hPow64 : 2 ^ 33 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h7_27 : 7 * 2 ^ 27 < 2 ^ 33 := by omega
  have h7_26 : 7 * 2 ^ 26 = 469762048 := by omega
  have h7_27_val : 7 * 2 ^ 27 = 939524096 := by omega
  -- Establish `hOldItemsEq`, `hOldCapLe`, `newCap = oldFullCap + 1 ≤ 7 * 2 ^ 27`, and `reserveRehashNextBuckets`.
  have hCapBounds :
      hOld.items.toNat = oldEntries.countP Pure.BucketEntry.isFull ∧
      hOld.items.toNat ≤ oldFullCap ∧
      oldFullCap + 1 ≤ 7 * 2 ^ 27 ∧
      reserveRehashNextBuckets oldEntries = capacityToBuckets (oldFullCap + 1) := by
    rcases hOldInv with ⟨rfl, _, hIt0⟩ | ⟨kOld, hkOld2, hkOld30, hLen, hItEq, hCnt, _, _⟩
    · refine ⟨by simpa using hIt0, by simp [oldFullCap, hIt0], by simp [oldFullCap, fullCapacity], ?_⟩
      simp [reserveRehashNextBuckets, oldFullCap, fullCapacity, capacityToBuckets]
    · have hNotEmp : oldEntries.isEmpty = false := by
        cases oldEntries with
        | nil => simp at hLen; have := Nat.pow_pos (a := 2) (n := kOld) (by omega); omega
        | cons _ _ => rfl
      have hHalfLt : fullCapacity oldEntries.length / 2 < oldEntries.countP Pure.BucketEntry.isFull + 1 := by
        simp only [reserveRehashWillResize, hNotEmp, Bool.false_or, decide_eq_true_eq] at hWillResize
        exact hWillResize
      have hkOld29 : kOld ≤ 29 := by
        by_cases h30 : kOld = 30
        · subst h30
          rw [hLen] at hLenLe29
          have h29lt30 : 2 ^ 29 < 2 ^ 30 := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        · omega
      have hOldCapEq : oldFullCap = fullCapacity (2 ^ kOld) := by simp [oldFullCap, hLen]
      have hOldCapLe : oldFullCap ≤ 7 * 2 ^ 26 := by
        rw [hOldCapEq, fullCapacity_pow2_eq hkOld2]
        split
        · omega
        · have hPowLe : 2 ^ (kOld - 3) ≤ 2 ^ 26 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      refine ⟨hItEq, by omega, by omega, ?_⟩
      simp only [reserveRehashNextBuckets, hNotEmp, ↓reduceIte,
        show ¬(oldEntries.countP Pure.BucketEntry.isFull + 1 ≤ fullCapacity oldEntries.length / 2) by omega]
      exact congrArg capacityToBuckets (Nat.max_eq_left (by omega))
  rcases hCapBounds with ⟨hItEq, hItLeCap, hNewCapLe, hNextEq⟩
  let newCap : Nat := oldFullCap + 1
  have hNewCapPos : 0 < newCap := by omega
  have hOldCapAdd1 : BitVec.ofNat 64 oldFullCap + 1#64 = BitVec.ofNat 64 newCap := by
    rw [← BitVec.ofNat_add]
  have hItemsAdd1 : hOld.items + 1#64 = BitVec.ofNat 64 (hOld.items.toNat + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : hOld.items.toNat + 1 < 2 ^ 64)]
  -- Split `ab 0` into `ab 0` (8B) + `ab 0 + 8` (8B) + `ab 0 + 16` (8B).
  rw [rrAlloca24_split (ab 0)]
  wp_erased_enter_l2
  repeat' wp_erased_pure
  -- Store `mapPtr` at `ab 0 + 16`
  refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToUninit (ab 0 + 16#64) 8 ∗ _) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64)
    (a := ab 0 + 16#64)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, Val.as64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.encodeLE, Val.as64]
  repeat' wp_erased_pure
  -- Store `hOld.items` at `ab 0 + 8`
  refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToUninit (ab 0 + 8#64) 8 ∗ _) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64)
    (a := ab 0 + 8#64)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, Val.as64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.encodeLE, Val.as64]
  change (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗ _) ⊢ _
  prog_steps_block
  wp_erased_term
  -- Collapse the `select` choosing `max (oldFullCap + 1) (hOld.items + 1) = BitVec.ofNat 64 newCap`.
  have hNewCapSel :
      (if (BitVec.ofNat 64 oldFullCap + 1#64).ule (hOld.items + 1#64) = true
       then hOld.items + 1#64 else BitVec.ofNat 64 oldFullCap + 1#64) = BitVec.ofNat 64 newCap := by
    rw [hOldCapAdd1, hItemsAdd1]
    by_cases hUle : (BitVec.ofNat 64 newCap).ule (BitVec.ofNat 64 (hOld.items.toNat + 1)) = true
    · rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : hOld.items.toNat + 1 < 2 ^ 64)] at hUle
      simp only [show (BitVec.ofNat 64 newCap).ule (BitVec.ofNat 64 (hOld.items.toNat + 1)) = true by
        rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hUle, ↓reduceIte]
      exact congrArg (BitVec.ofNat 64) (by omega)
    · simp only [hUle]; rfl
  simp only [hNewCapSel, L2.cmpPredInvert, evalCmpPred]
  -- Now branch on `newCap ≥ 15` (`15#64 ≤ newCap`, i.e., `uge` -> Block 7 if `15 ≤ newCap`, Block 3 if `newCap < 15`).
  have hUge15 : (BitVec.ofNat 64 newCap).ule 15#64 = decide (newCap ≤ 15) := by
    rw [BitVec.ule]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64),
      show (15#64 : BitVec 64).toNat = 15 from rfl]
  have hUlt15 : (BitVec.ofNat 64 newCap).ult 15#64 = decide (newCap < 15) := by
    rw [BitVec.ult]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64),
      show (15#64 : BitVec 64).toNat = 15 from rfl]
  have hUge15' : (15#64 : BitVec 64).ule (BitVec.ofNat 64 newCap) = decide (15 ≤ newCap) := by
    rw [BitVec.ule]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64),
      show (15#64 : BitVec 64).toNat = 15 from rfl]
  simp only [hUge15']
  by_cases hLt15 : newCap < 15
  · -- Small capacity (`newCap < 15`): Block 3 -> Block 10!
    simp only [show ¬(15 ≤ newCap) by omega, decide_false, 
      Bool.false_eq_true, ↓reduceIte]
    rcases capacityToBuckets_small_pow2 hNewCapPos hLt15 with ⟨kNew, hkNew2, hkNew4, hCapPow, hCapLe⟩
    have hNextPow : reserveRehashNextBuckets oldEntries = 2 ^ kNew := hNextEq.trans hCapPow
    have hNewCapToNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hSmall := capacityToBuckets_small_x86 (c := BitVec.ofNat 64 newCap) (by omega) (by omega)
    dsimp only at hSmall
    rw [hNewCapToNat, hCapPow] at hSmall
    have hSmallIte :
        (if (4#64 : BitVec 64).ule (BitVec.ofNat 64 newCap) = true
         then ((((BitVec.ofNat 64 newCap).truncate 32 &&& 8#32).zeroExtend 64) + 8#64)
         else 4#64) = BitVec.ofNat 64 (2 ^ kNew) := by
      have hAnd8 : (((BitVec.ofNat 64 newCap).truncate 32 &&& 8#32).zeroExtend 64) =
          ((BitVec.ofNat 64 newCap).truncate 32).zeroExtend 64 &&& 8#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
        by_cases hi32 : i < 32
        · simp only [hi32, decide_true, Bool.true_and, BitVec.getLsbD_ofNat, hi]
        · simp [hi32, bit8_64_ge32 hi hi32]
      rw [hAnd8]
      by_cases hLt4 : BitVec.ofNat 64 newCap < 4#64
      · have hUleF : (4#64 : BitVec 64).ule (BitVec.ofNat 64 newCap) = false := by
          rw [BitVec.ule, decide_eq_false_iff_not]
          have : (BitVec.ofNat 64 newCap).toNat < (4#64 : BitVec 64).toNat := hLt4; omega
        simp only [hUleF, Bool.false_eq_true, ↓reduceIte]
        simpa [hLt4] using hSmall
      · have hUleT : (4#64 : BitVec 64).ule (BitVec.ofNat 64 newCap) = true := by
          rw [BitVec.ule, decide_eq_true_eq]
          have : ¬((BitVec.ofNat 64 newCap).toNat < (4#64 : BitVec 64).toNat) := hLt4; omega
        simp only [hUleT, ↓reduceIte]
        simpa [hLt4] using hSmall
    prog_steps_block
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
      List.getElem?_cons_zero, Option.getD_some,
      ↓reduceDIte, W.bits, L2.cmpPredInvert, evalCmpPred, hSmallIte]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      X86.ptsToUninit (ab 0) 8 ∗
      X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
      X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
      rawMapHdrOwn mapPtr .full hOld ∗
      TableBackingOwn M.Block hOld oldEntries ∗
      M.Pool netBudget liveUsed (liveTableCount oldEntries) sc) ?_
    exact rrResizeBlk10_ok hNoShimCall hAllocCall hMemsetCall hDeallocCall
      hMapNe hMapAlign hMapBound hOldInv hOldRef hkNew2 (by omega) hNextPow hWillResize
      (by omega) hLiveLe (by simpa [hNextPow] using hBudgetOk)
  · -- Large capacity (`15 ≤ newCap ≤ 7 * 2 ^ 27`): Block 7 -> Block 8 -> Block 9 -> Block 10!
    simp only [show 15 ≤ newCap by omega, decide_true, ↓reduceIte]
    rcases capacityToBuckets_large_pow2 (by omega) hNewCapLe with
      ⟨kNew, hkNew5, hkNew30, hCapPow, hCapLe, hLo, hHi⟩
    have hNextPow : reserveRehashNextBuckets oldEntries = 2 ^ kNew := hNextEq.trans hCapPow
    -- Block 7 -> Block 8
    prog_steps_block
    have hUlt7 : ((0x1ffffffffffffffe#64 + 1#64 : BitVec 64).ult (BitVec.ofNat 64 newCap)) = false := by
      rw [BitVec.ult, decide_eq_false_iff_not]
      have hMax : (0x1ffffffffffffffe#64 + 1#64 : BitVec 64).toNat = 0x1fffffffffffffff := rfl
      rw [hMax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    simp only [L2.cmpPredInvert, evalCmpPred, hUlt7, Bool.false_eq_true, ↓reduceIte]
    -- Block 8: compute `8 * newCap / 7 - 1`, `bsr`, `0xffffffffffffffff >>> (~bsr)` -> Block 9 -> Block 10!
    have hDiv7Eq := rrBlk8_div7 (newCap := newCap) hNewCapLe
    have hBsrEq := fun fb => rrBlk8_bsr (qNat := (8 * newCap) / 7) fb (by omega) (by omega) hkNew5 hkNew30 hLo hHi
    prog_steps_block
    simp only [Bool.false_eq_true, ↓reduceIte, evalBinOp, W.bits, L2.cmpPredInvert, evalCmpPred,
      
      
      show (2#8 : BitVec 8).toNat = 2 from rfl,
      show (2#64 : BitVec 64).toNat % 64 = 2 from rfl]
    rw [hDiv7Eq, hBsrEq]
    have hNoOv8 : ((0xffffffffffffffe#64 : BitVec 64).ult (BitVec.ofNat 64 (2 ^ kNew - 1))) = false := by
      have hLe30 : 2 ^ kNew ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkNew30
      have h30Lt : 2 ^ 30 < 0xffffffffffffffe := by omega
      have h30Lt64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
      have hMax8 : (0xffffffffffffffe#64 : BitVec 64).toNat = 0xffffffffffffffe := rfl
      rw [BitVec.ult, decide_eq_false_iff_not, hMax8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [hNoOv8, Bool.false_eq_true, ↓reduceIte]
    -- Block 9: increment `BitVec.ofNat 64 (2 ^ kNew - 1)` by `1#64` -> `BitVec.ofNat 64 (2 ^ kNew)` -> Block 10!
    prog_steps_block
    have hInc9 : BitVec.ofNat 64 (2 ^ kNew - 1) + 1#64 = BitVec.ofNat 64 (2 ^ kNew) := by
      have hPowPos : 1 ≤ 2 ^ kNew := Nat.pow_pos (by omega)
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel hPowPos]
    rw [hInc9]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      X86.ptsToUninit (ab 0) 8 ∗
      X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
      X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
      rawMapHdrOwn mapPtr .full hOld ∗
      TableBackingOwn M.Block hOld oldEntries ∗
      M.Pool netBudget liveUsed (liveTableCount oldEntries) sc) ?_
    exact rrResizeBlk10_ok hNoShimCall hAllocCall hMemsetCall hDeallocCall
      hMapNe hMapAlign hMapBound hOldInv hOldRef (by omega) hkNew30 hNextPow hWillResize
      (by omega) hLiveLe (by simpa [hNextPow] using hBudgetOk)

/-! ## 5. Path A (`rehash_in_place`): Relocation Loop & Conversion (Blocks `4..6, 26..45`) -/

private theorem ssubOverflow_zero_eight (b : BitVec 8) :
    decide ((0#8 : BitVec 8).toInt - b.toInt < -((2 ^ (8 - 1) : Nat) : Int) ∨
      ((2 ^ (8 - 1) : Nat) : Int) ≤ (0#8 : BitVec 8).toInt - b.toInt) = (b == Pure.TAG_DELETED) := by
  have hAll : ∀ x : BitVec 8,
      decide ((0#8 : BitVec 8).toInt - x.toInt < -((2 ^ (8 - 1) : Nat) : Int) ∨
        ((2 ^ (8 - 1) : Nat) : Int) ≤ (0#8 : BitVec 8).toInt - x.toInt) = (x == Pure.TAG_DELETED) := by decide
  exact hAll b

private theorem not_shl4_eq_slotAddr (ctrl : BitVec 64) (i : Nat) :
    ctrl + ((~~~BitVec.ofNat 64 i) <<< 4) = bucketSlotAddr ctrl i := by
  unfold bucketSlotAddr
  have hNot : ~~~BitVec.ofNat 64 i = -(BitVec.ofNat 64 i + 1#64) := by bv_omega
  have hMul16 : ∀ x : BitVec 64, x <<< 4 = x * 16#64 := fun x => by bv_omega
  rw [hNot, hMul16]
  have hOfNat : BitVec.ofNat 64 (16 * (i + 1)) = (BitVec.ofNat 64 i + 1#64) * 16#64 := by
    rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.mul_comm]
  rw [hOfNat]; bv_omega

private theorem sub_shl4_sub16_eq_slotAddr (ctrl : BitVec 64) (i : Nat) :
    (ctrl - (BitVec.ofNat 64 i <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl i := by
  unfold bucketSlotAddr
  have hMul16 : BitVec.ofNat 64 i <<< 4 = BitVec.ofNat 64 i * 16#64 := by bv_omega
  have hOfNat : BitVec.ofNat 64 (16 * (i + 1)) = (BitVec.ofNat 64 i + 1#64) * 16#64 := by
    rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.mul_comm]
  rw [hMul16, hOfNat]; bv_omega

private theorem neg_shl4_add_sub16_eq_slotAddr (ctrl : BitVec 64) (i : Nat) :
    (ctrl + -(BitVec.ofNat 64 i <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl i := by
  rw [← sub_shl4_sub16_eq_slotAddr ctrl i]; bv_omega

private theorem is_in_same_group16_of_masked {kPow step lane i newI : Nat} {h1 : BitVec 64}
    (hk4 : 4 ≤ kPow) (hk30 : kPow ≤ 30) (hLane16 : lane < 16) (hiLt : i < 2 ^ kPow)
    (hNewI : newI = (probeGroupPos16 h1 (2 ^ kPow) step + lane) % 2 ^ kPow)
    (hSame : ((((BitVec.ofNat 64 i - (h1 &&& BitVec.ofNat 64 (2 ^ kPow - 1))) ^^^
               (BitVec.ofNat 64 newI - (h1 &&& BitVec.ofNat 64 (2 ^ kPow - 1)))) &&&
              BitVec.ofNat 64 (2 ^ kPow - 1)).toNat < 16)) :
    ∃ lI < 16, (probeGroupPos16 h1 (2 ^ kPow) step + lI) % 2 ^ kPow = i := by
  apply is_in_same_group16 hk4 hk30 hLane16 hiLt hNewI
  have hEq : (((BitVec.ofNat 64 i - h1) ^^^ (BitVec.ofNat 64 newI - h1)) &&& BitVec.ofNat 64 (2 ^ kPow - 1)) =
      (((BitVec.ofNat 64 i - (h1 &&& BitVec.ofNat 64 (2 ^ kPow - 1))) ^^^
        (BitVec.ofNat 64 newI - (h1 &&& BitVec.ofNat 64 (2 ^ kPow - 1)))) &&&
       BitVec.ofNat 64 (2 ^ kPow - 1)) := by
    have hModSub : ∀ a : BitVec 64,
        (a - (h1 &&& BitVec.ofNat 64 (2 ^ kPow - 1))) &&& BitVec.ofNat 64 (2 ^ kPow - 1) =
        (a - h1) &&& BitVec.ofNat 64 (2 ^ kPow - 1) := by
      intro a
      have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
      have hLe30 : 2 ^ kPow ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
      have hPos : 1 ≤ 2 ^ kPow := Nat.pow_pos (by omega)
      have hMaskToNat : (BitVec.ofNat 64 (2 ^ kPow - 1)).toNat = 2 ^ kPow - 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hAndMod : ∀ x : BitVec 64, (x &&& BitVec.ofNat 64 (2 ^ kPow - 1)).toNat = x.toNat % 2 ^ kPow := by
        intro x; rw [BitVec.toNat_and, hMaskToNat, Nat.and_two_pow_sub_one_eq_mod]
      apply BitVec.eq_of_toNat_eq
      rw [hAndMod, hAndMod, BitVec.toNat_sub, BitVec.toNat_sub, hAndMod]
      have hDvd : 2 ^ kPow ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      rw [Nat.mod_mod_of_dvd _ hDvd, Nat.mod_mod_of_dvd _ hDvd]
      have hDiv : 2 ^ 64 = (2 ^ (64 - kPow)) * 2 ^ kPow := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hStep1 : (2 ^ 64 - h1.toNat % 2 ^ kPow + a.toNat) % 2 ^ kPow =
          (2 ^ kPow - h1.toNat % 2 ^ kPow + a.toNat) % 2 ^ kPow := by
        have hP : 2 ^ kPow ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
        have hRemLt : h1.toNat % 2 ^ kPow < 2 ^ kPow := Nat.mod_lt _ (by omega)
        have hEq1 : 2 ^ 64 - h1.toNat % 2 ^ kPow + a.toNat =
            (2 ^ kPow - h1.toNat % 2 ^ kPow + a.toNat) + (2 ^ (64 - kPow) - 1) * 2 ^ kPow := by
          have hGe1 : 1 ≤ 2 ^ (64 - kPow) := Nat.pow_pos (by omega)
          have hSub : (2 ^ (64 - kPow) - 1) * 2 ^ kPow + 2 ^ kPow = 2 ^ 64 := by
            rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (by rw [← hDiv]; exact hP), ← hDiv]
          omega
        rw [hEq1, Nat.add_mul_mod_self_right]
      have hStep2 : (2 ^ 64 - h1.toNat + a.toNat) % 2 ^ kPow =
          (2 ^ kPow - h1.toNat % 2 ^ kPow + a.toNat) % 2 ^ kPow := by
        have h1Lt : h1.toNat < 2 ^ 64 := h1.isLt
        have hQ : h1.toNat = (h1.toNat / 2 ^ kPow) * 2 ^ kPow + h1.toNat % 2 ^ kPow := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod h1.toNat (2 ^ kPow)).symm
        have hRemLt : h1.toNat % 2 ^ kPow < 2 ^ kPow := Nat.mod_lt _ (by omega)
        have hQLe : h1.toNat / 2 ^ kPow + 1 ≤ 2 ^ (64 - kPow) := by
          have : (h1.toNat / 2 ^ kPow) * 2 ^ kPow < 2 ^ (64 - kPow) * 2 ^ kPow := by omega
          have hLt := Nat.lt_of_mul_lt_mul_right this
          omega
        have hEq2 : 2 ^ 64 - h1.toNat + a.toNat =
            (2 ^ kPow - h1.toNat % 2 ^ kPow + a.toNat) +
            (2 ^ (64 - kPow) - (h1.toNat / 2 ^ kPow + 1)) * 2 ^ kPow := by
          have hSub : (2 ^ (64 - kPow) - (h1.toNat / 2 ^ kPow + 1)) * 2 ^ kPow +
              (h1.toNat / 2 ^ kPow + 1) * 2 ^ kPow = 2 ^ 64 := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hQLe, ← hDiv]
          have hExpand : (h1.toNat / 2 ^ kPow + 1) * 2 ^ kPow = (h1.toNat / 2 ^ kPow) * 2 ^ kPow + 2 ^ kPow := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [hEq2, Nat.add_mul_mod_self_right]
      rw [hStep1, hStep2]
    have hXorAnd : ∀ a b c : BitVec 64, (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
      intro a b c; apply BitVec.eq_of_getLsbD_eq; intro idx hidx
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases a.getLsbD idx <;> cases b.getLsbD idx <;> cases c.getLsbD idx <;> rfl
    rw [hXorAnd, hXorAnd, hModSub, hModSub]
  rw [hEq]; exact hSame

private theorem list_take_one_drop {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) :
    (xs.drop i).take 1 = [xs[i]'hi] := by
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    have hj0 : j = 0 := by simp at hj2; omega
    subst hj0; simp

/-- Path A exit (Block `45 -> 46 -> 47`): stores `growthLeft = fullCapacity - items` and returns `-1`. -/
private theorem rrInPlaceBlk45_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {mapPtr : BitVec 64} {hOld : RawMapHdr}
    {oldEntries slots : List Pure.BucketEntry} {ctrlBytes : List (BitVec 8)} {m : CliMap}
    {netBudget liveUsed kOld : Nat} {sc : Bool}
    (hMapNe : mapPtr ≠ 0#64) (hMapAlign : mapPtr.toNat % 8 = 0)
    (hMapBound : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (_hOldLen : oldEntries.length = 2 ^ kOld)
    (hNotResize : reserveRehashWillResize oldEntries = false)
    (hNextEq : reserveRehashNextBuckets oldEntries = 2 ^ kOld)
    (hItemsEq : hOld.items.toNat = m.length)
    (hItemsLtCap : m.length < fullCapacity (2 ^ kOld))
    (hMaskEq : hOld.bucketMask = BitVec.ofNat 64 (2 ^ kOld - 1))
    (hBaseNe : hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld) ≠ 0#64)
    (hBaseAlign : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat % 16 = 0)
    (hCtrlNat : hOld.ctrl.toNat = (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + 16 * 2 ^ kOld)
    (hBaseVa : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hBase64 : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ 2 ^ 64)
    (hFinish : RehashInPlaceInv16 kOld (2 ^ kOld) ctrlBytes slots m) :
    let Post := (reserveRehashOneV4Spec M mapPtr oldEntries m netBudget liveUsed sc).post
      [.int .w64 mapPtr, .int .w64 1#64, .int .w64 0#64, .int .w64 1#64, .int .w64 0#64, .int .w64 0#64]
    let PostB : List Val → X86.SepProp := fun rets => |==> (X86.ptsToUninit (ab 0) 24 ∗ Post rets)
    X86.ptsToUninit (ab 0) 24 ∗
    rawMapHdrOwn mapPtr .full hOld ∗
    M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
    TableBucketsOwn hOld.ctrl slots ∗
    X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes) ∗
    M.Pool netBudget liveUsed 1 sc ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 45
        [.int .w64 mapPtr, .int .w64 hOld.items, .int .w64 (BitVec.ofNat 64 (fullCapacity (2 ^ kOld)))] := by
  intro Post PostB
  have hFin := rehashInPlaceInv16_finish hFinish
  rcases hFin with ⟨hCtrlEq, hNoDel, hSw, hRef⟩
  have hSlotsLen : slots.length = 2 ^ kOld := hFinish.2.2.2.2.1
  have hSlotsNe : slots ≠ [] := by
    intro h; rw [h] at hSlotsLen; simp at hSlotsLen
    have := Nat.pow_pos (a := 2) (n := kOld) (by omega); omega
  have hNotEmp : slots.isEmpty = false := by
    cases slots with | nil => exact False.elim (hSlotsNe rfl) | cons _ _ => rfl
  have hCapLe30 : fullCapacity (2 ^ kOld) ≤ 2 ^ 30 := by
    rw [fullCapacity_pow2_eq hkOld2]
    split
    · decide
    · have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : kOld - 3 ≤ 27)
      have : 7 * 2 ^ 27 ≤ 2 ^ 30 := by decide
      omega
  have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  let grNew : BitVec 64 := BitVec.ofNat 64 (fullCapacity (2 ^ kOld)) - hOld.items
  have hGrToNat : grNew.toNat = fullCapacity (2 ^ kOld) - m.length := by
    simp only [grNew, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : fullCapacity (2 ^ kOld) < 2 ^ 64), hItemsEq]
    have : 2 ^ 64 - m.length + fullCapacity (2 ^ kOld) = (fullCapacity (2 ^ kOld) - m.length) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  dsimp only [rawMapHdrOwn]
  prog_steps_block
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, W.bits]
  refine X86.Entails.trans ?_ (rrBlk46_47_ok (PostB := PostB))
  dsimp only [PostB, X86.ptsToU64]
  refine X86.Entails.trans ?_ (X86.bupd_intro _)
  refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToUninit (ab 0) 24 ∗ _) ?_
  refine X86.sepConj_mono X86.Entails.rfl ?_
  dsimp only [Post, reserveRehashOneV4Spec]
  let h₁ : RawMapHdr := { hOld with growthLeft := grNew }
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ slots)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ h₁)
  have hPostBud : reserveRehashPostLiveUsed M oldEntries liveUsed = liveUsed := by
    simp [reserveRehashPostLiveUsed, hNotResize]
  rw [hPostBud]
  refine X86.pure_sepConj_intro_left ?_ ?_
  · exact ⟨rfl, by omega, hSlotsNe, by dsimp only [h₁]; omega, hNoDel, hMapNe, hMapAlign, hMapBound,
      by simpa [h₁, hGrToNat, hItemsEq] using hSw, hRef⟩
  · simp only [TableBackingOwn, hNotEmp, Bool.false_eq_true, ↓reduceIte, hSlotsLen, h₁, rawMapHdrOwn, hCtrlEq, X86.ptsToU64]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsTo mapPtr .full (AsmCore.leBytes64 hOld.ctrl) ∗
       X86.ptsTo (mapPtr + 8#64) .full (AsmCore.leBytes64 hOld.bucketMask) ∗
       X86.ptsTo (mapPtr + 16#64) .full (AsmCore.leBytes64 grNew) ∗
       X86.ptsTo (mapPtr + 24#64) .full (AsmCore.leBytes64 hOld.items)) ∗
      (M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
       TableBucketsOwn hOld.ctrl slots ∗
       X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (slots.map Pure.BucketEntry.ctrlByte))) ∗
      M.Pool netBudget liveUsed 1 sc) ?_
    refine X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono ?_ X86.Entails.rfl)
    refine X86.pure_sepConj_intro_left ⟨hMaskEq, hBaseNe, hBaseAlign, hCtrlNat, hBaseVa, hBase64⟩ X86.Entails.rfl

/-- Path A probe hit resolution (Blocks `32 -> (39 ->) 33`): resolves `ctz pm` into a valid
    special slot `newI < 2^kOld` (falling back to aligned group 0 at Block 39 on pad-wrap when
    `2^kOld < 16`) and delivers it to `Cont33`. -/
private theorem rrInPlaceBlk32_to_33_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {ctrl mapPtr itemsV fullCap fxState hash : BitVec 64}
    {ctrlBytes : List (BitVec 8)} {kOld i step : Nat} {pm : BitVec 64}
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (hCtrlAlign0 : (ctrl &&& 15#64) = 0#64)
    (hCLen : ctrlBytes.length = 2 ^ kOld)
    (_hStepLt : step < 2 ^ kOld)
    (_hNoSpecBefore : ∀ s < step, ∀ l < 16,
      rawGroupLaneByte16 ctrlBytes (probeGroupPos16 hash (2 ^ kOld) s) l ≠ Pure.TAG_EMPTY ∧
      rawGroupLaneByte16 ctrlBytes (probeGroupPos16 hash (2 ^ kOld) s) l ≠ Pure.TAG_DELETED)
    (hHasSpec0 : ∃ j, ∃ (hj : j < 2 ^ kOld), (ctrlBytes[j]'(hCLen ▸ hj)).getLsbD 7 = true)
    (hPmEq : pm = _root_.X86.computePmovmskbAux
      (AsmCore.word128OfBytesLE
        (((mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes).drop
            (probeGroupPos16 hash (2 ^ kOld) step)).take 16) 0) 16 0#64)
    (hPmNe0 : pm ≠ 0#64)
    (hCont33 : ∀ (newI lane : Nat) (hNewLt : newI < 2 ^ kOld),
      lane < 16 →
      (ctrlBytes[newI]'(hCLen ▸ hNewLt)).getLsbD 7 = true →
      (2 ^ kOld < 16 ∨ (probeGroupPos16 hash (2 ^ kOld) step + lane) % 2 ^ kOld = newI) →
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 33
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 (bucketSlotAddr ctrl i),
           .int .w64 mapPtr, .int .w64 itemsV, .int .w64 (ctrl - (BitVec.ofNat 64 i <<< 4)),
           .int .w64 fxState, .int .w64 (hash &&& BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 (BitVec.ofNat 64 newI), .int .w64 Pure.FX_SEED,
           .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)), .int .w64 fullCap, .int .w64 ctrl]) :
    X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes) ∗ F ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 32
        [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 (bucketSlotAddr ctrl i),
         .int .w64 mapPtr, .int .w64 itemsV, .int .w64 (ctrl - (BitVec.ofNat 64 i <<< 4)),
         .int .w64 fxState, .int .w64 (hash &&& BitVec.ofNat 64 (2 ^ kOld - 1)),
         .int .w64 pm, .int .w64 (BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kOld) step)),
         .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
         .int .w64 fullCap, .int .w64 ctrl] := by
  have hPosB : 0 < 2 ^ kOld := Nat.pow_pos (by omega)
  have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
  have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hbOld : ctrlBytes.length = 4 ∨ ctrlBytes.length = 8 ∨ 16 ≤ ctrlBytes.length := by
    rw [hCLen]; exact pow2_ge_four_cases hkOld2
  let mbs := mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes
  have hMbsLen : mbs.length = 2 ^ kOld + 16 := by
    simpa [mbs, hCLen] using mirrorCtrlBytes16_length rfl hbOld
  have hPmLt : pm.toNat < 2 ^ 16 := by rw [hPmEq]; exact pmovmskb_lt_65536 _
  have hCtzSpec := bvCtz_mask16_spec hPmNe0 hPmLt
  dsimp only at hCtzSpec
  rcases hCtzSpec with ⟨hLaneLt16, hPmBitOn, _⟩
  let lane : Nat := bvCtz (pm.truncate 32)
  let pos := probeGroupPos16 hash (2 ^ kOld) step
  have hPosLt : pos < 2 ^ kOld := probeGroupPos16_lt hash hPosB step
  let cand := (pos + lane) % 2 ^ kOld
  have hCandLt : cand < 2 ^ kOld := Nat.mod_lt _ hPosB
  have hCandBv : (((BitVec.ofNat 32 (bvCtz (pm.truncate 32))).zeroExtend 64 + BitVec.ofNat 64 pos) &&&
      BitVec.ofNat 64 (2 ^ kOld - 1)) = BitVec.ofNat 64 cand := by
    have hZext : (BitVec.ofNat 32 (bvCtz (pm.truncate 32))).zeroExtend 64 = BitVec.ofNat 64 lane := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, lane,
        Nat.mod_eq_of_lt (by omega : bvCtz (pm.truncate 32) < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : bvCtz (pm.truncate 32) < 2 ^ 64)]
    rw [hZext, BitVec.add_comm, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pos + lane < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 ^ kOld - 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cand < 2 ^ 64),
      Nat.and_two_pow_sub_one_eq_mod]
  -- Step Block 32: load `mbs[cand]`, check `(0#8).sle mbs[cand]` (pad-wrap vs valid special byte).
  dsimp only [pos] at hCandBv
  wp_erased_enter_l2
  repeat' wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) (by
    simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, W.bits]
    have hNe32 := (mask16_trunc32_ne_zero_iff hPmLt).mpr hPmNe0
    rwa [BitVec.and_self] at hNe32) ?_
  repeat' wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w8)
    (base := ctrl) (idx := cand) (bs := mbs)
    (by simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ↓reduceDIte, Val.as64, evalUnOp, W.bits, hCandBv])
    (by simp only [MemW.bytes, hMbsLen]; omega) ?_
  have hSliceAt : (mbs.drop cand).take 1 = [ctrlBytes[cand]'(hCLen ▸ hCandLt)] := by
    have hTake1 : (mbs.drop cand).take 1 = [mbs[cand]'(by omega)] :=
      list_take_one_drop mbs (by omega)
    rw [hTake1]
    congr 1
    have hM := mirrorCtrlBytes16_raw_getElem hbOld (hCLen ▸ hCandLt) (by omega : 0 < 16)
    simp only [hCLen, Nat.add_zero] at hM
    rw [hM]
    unfold rawGroupLaneByte16
    simp only [hCLen, Nat.add_zero, show ¬(2 ^ kOld < 16 ∧ 2 ^ kOld ≤ cand ∧ cand < 16) by omega,
      ↓reduceIte, Nat.mod_eq_of_lt hCandLt, List.getElem?_eq_getElem (hCLen ▸ hCandLt),
      Option.getD_some]
  have hDec8 : Val.decodeLE .w8 ((mbs.drop cand).take 1) = .int .w8 (ctrlBytes[cand]'(hCLen ▸ hCandLt)) := by
    rw [hSliceAt]; rfl
  simp only [MemW.bytes]
  rw [hDec8]
  change (X86.ptsTo ctrl .full mbs ∗ F) ⊢ _
  prog_steps_block
  wp_erased_term
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte,
    L2.cmpPredInvert, evalCmpPred, evalUnOp, W.bits, hCandBv, sle_zero_iff_not_getLsbD7]
  -- Evaluate what `pm` bit `lane` tells us about `rawGroupLaneByte16 ctrlBytes pos lane`:
  have hLaneSpec : (rawGroupLaneByte16 ctrlBytes pos lane).getLsbD 7 = true := by
    have hSliceLen : ((mbs.drop pos).take 16).length = 16 := by
      simp only [List.length_take, List.length_drop, hMbsLen]; exact Nat.min_eq_left (by omega)
    have hG := matchEmptyOrDeletedMask16_getLsbD hSliceLen (i := lane) (by omega)
    rw [← hPmEq] at hG
    have hLaneLt16' : lane < 16 := hLaneLt16
    simp only [hLaneLt16', ↓reduceDIte] at hG
    rw [hPmBitOn] at hG
    have hElem := mirrorCtrlBytes16_raw_slice16_getElem hbOld (hCLen ▸ hPosLt) hLaneLt16
    simp only [hCLen] at hElem
    rw [← hElem]
    exact hG.symm
  by_cases hCandMsb : (ctrlBytes[cand]'(hCLen ▸ hCandLt)).getLsbD 7 = true
  · -- Valid special slot at `cand`: go directly to Block 33!
    simp only [hCandMsb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hCont33 cand lane hCandLt hLaneLt16 hCandMsb (Or.inr rfl)
  · -- Pad-wrap hit! Must have `2 ^ kOld < 16`; step Block 39 (aligned load at `ctrl + 0`, `pmovmskb`, `ctz`)!
    have hSmall : 2 ^ kOld < 16 := by
      by_cases hGe16 : 16 ≤ 2 ^ kOld
      · exfalso
        have hEqRaw : rawGroupLaneByte16 ctrlBytes pos lane = ctrlBytes[cand]'(hCLen ▸ hCandLt) := by
          unfold rawGroupLaneByte16
          simp only [hCLen, show ¬(2 ^ kOld < 16 ∧ 2 ^ kOld ≤ pos + lane ∧ pos + lane < 16) by omega,
            ↓reduceIte, show (pos + lane) % 2 ^ kOld = cand from rfl,
            List.getElem?_eq_getElem (hCLen ▸ hCandLt), Option.getD_some]
        rw [hEqRaw] at hLaneSpec; exact hCandMsb hLaneSpec
      · omega
    have hCandMsbF : (ctrlBytes[cand]'(by omega)).getLsbD 7 = false := by
      cases h : (ctrlBytes[cand]'(by omega)).getLsbD 7
      · rfl
      · exact False.elim (hCandMsb h)
    simp only [hCandMsbF, Bool.not_false, ↓reduceIte]
    -- Block 39: aligned load 16B at `ctrl + 0`, `pmovmskb`, `ctz` -> Block 33!
    wp_erased_enter_l2
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) ?_ ?_
    · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
        hCtrlAlign0, beq_self_eq_true]
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
      (base := ctrl) (idx := 0) (bs := mbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64, BitVec.add_zero])
      (by simp only [MemW.bytes, hMbsLen]; omega) ?_
    have hDec39 : Val.decodeLE .w128 ((mbs.drop 0).take 16) =
        .v128 (AsmCore.word128OfBytesLE ((mbs.drop 0).take 16) 0) := rfl
    simp only [MemW.bytes]
    rw [hDec39]
    suffices hGen39 : ∀ (pm39 : BitVec 64),
        pm39 = _root_.X86.computePmovmskbAux (AsmCore.word128OfBytesLE ((mbs.drop 0).take 16) 0) 16 0#64 →
        X86.ptsTo ctrl .full mbs ∗ F ⊢ _ by
      exact hGen39 _ rfl
    intro pm39 hPm39Eq
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 (AsmCore.word128OfBytesLE ((mbs.drop 0).take 16) 0)]) (out := .int .w64 pm39)
      rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hPm39Eq.symm)) ?_
    have hSlice39Len : ((mbs.drop 0).take 16).length = 16 := by
      simp only [List.length_take, List.length_drop, hMbsLen]; exact Nat.min_eq_left (by omega)
    have hPm39Lt : pm39.toNat < 2 ^ 16 := by rw [hPm39Eq]; exact pmovmskb_lt_65536 _
    rcases hHasSpec0 with ⟨j0, hj0Lt, hj0Spec⟩
    have hPm39BitJ0 : pm39.getLsbD j0 = true := by
      have hG := matchEmptyOrDeletedMask16_getLsbD hSlice39Len (i := j0) (by omega)
      rw [← hPm39Eq] at hG
      simp only [show j0 < 16 by omega, ↓reduceDIte] at hG
      have hEl := mirrorCtrlBytes16_raw_slice16_getElem hbOld (pos := 0) (lane := j0) (by omega) (by omega)
      simp only [hCLen] at hEl
      rw [hG, hEl]
      unfold rawGroupLaneByte16
      simp only [hCLen, Nat.zero_add, show ¬(2 ^ kOld < 16 ∧ 2 ^ kOld ≤ j0 ∧ j0 < 16) by omega,
        ↓reduceIte, Nat.mod_eq_of_lt hj0Lt, List.getElem?_eq_getElem (by omega : j0 < ctrlBytes.length),
        Option.getD_some]
      exact hj0Spec
    have hPm39Ne0 : pm39 ≠ 0#64 := fun h0 => by rw [h0, BitVec.getLsbD_zero] at hPm39BitJ0; cases hPm39BitJ0
    have hCtz39Spec := bvCtz_mask16_spec hPm39Ne0 hPm39Lt
    dsimp only at hCtz39Spec
    rcases hCtz39Spec with ⟨hL39Lt16, hL39On, hL39Min⟩
    let l39 : Nat := bvCtz (pm39.truncate 32)
    have hL39LtB : l39 < 2 ^ kOld := by
      by_cases hGe : 2 ^ kOld ≤ l39
      · have := hL39Min j0 (by omega); rw [hPm39BitJ0] at this; cases this
      · omega
    have hL39Spec : (ctrlBytes[l39]'(hCLen ▸ hL39LtB)).getLsbD 7 = true := by
      have hG := matchEmptyOrDeletedMask16_getLsbD hSlice39Len (i := l39) (by omega)
      rw [← hPm39Eq] at hG
      have hL39Lt16' : l39 < 16 := hL39Lt16
      simp only [hL39Lt16', ↓reduceDIte] at hG
      have hEl := mirrorCtrlBytes16_raw_slice16_getElem hbOld (pos := 0) (lane := l39) (by omega) hL39Lt16
      simp only [hCLen] at hEl
      rw [hL39On] at hG
      rw [hEl] at hG
      unfold rawGroupLaneByte16 at hG
      simp only [hCLen, Nat.zero_add, show ¬(2 ^ kOld < 16 ∧ 2 ^ kOld ≤ l39 ∧ l39 < 16) by omega,
        ↓reduceIte, Nat.mod_eq_of_lt hL39LtB, List.getElem?_eq_getElem (hCLen ▸ hL39LtB),
        Option.getD_some] at hG
      exact hG.symm
    have hZext39 : (BitVec.ofNat 32 l39).zeroExtend 64 = BitVec.ofNat 64 l39 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : l39 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : l39 < 2 ^ 64)]
    clear hPm39Eq hDec39
    change (X86.ptsTo ctrl .full mbs ∗ F) ⊢ _
    repeat prog_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]
      have hNe32 := (mask16_trunc32_ne_zero_iff hPm39Lt).mpr hPm39Ne0
      rwa [BitVec.and_self] at hNe32) ?_
    prog_steps_block 1; prog_term
    dsimp only [l39] at hZext39
    simp only [hZext39]
    exact hCont33 l39 l39 hL39LtB hL39Lt16 hL39Spec (Or.inl hSmall)

/-- Path A quadratic probe loop (Blocks `37 -> 38 -> 37 / 32`). -/
private theorem rrInPlaceProbeLoop_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {ctrl mapPtr itemsV fullCap fxState hash : BitVec 64}
    {ctrlBytes : List (BitVec 8)} {kOld i targetStep : Nat}
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (hCtrlAlign0 : (ctrl &&& 15#64) = 0#64)
    (hCLen : ctrlBytes.length = 2 ^ kOld)
    (hTargetLt : targetStep < 2 ^ kOld)
    (hNoSpecBefore : ∀ s < targetStep, ∀ l < 16,
      rawGroupLaneByte16 ctrlBytes (probeGroupPos16 hash (2 ^ kOld) s) l ≠ Pure.TAG_EMPTY ∧
      rawGroupLaneByte16 ctrlBytes (probeGroupPos16 hash (2 ^ kOld) s) l ≠ Pure.TAG_DELETED)
    (hHasTarget : ∃ l < 16,
      (rawGroupLaneByte16 ctrlBytes (probeGroupPos16 hash (2 ^ kOld) targetStep) l).getLsbD 7 = true)
    (hHasSpec0 : ∃ j, ∃ (hj : j < 2 ^ kOld), (ctrlBytes[j]'(hCLen ▸ hj)).getLsbD 7 = true)
    (hSpecOnly : ∀ j (hj : j < 2 ^ kOld),
      (ctrlBytes[j]'(hCLen ▸ hj)).getLsbD 7 = true →
      ctrlBytes[j]'(hCLen ▸ hj) = Pure.TAG_EMPTY ∨ ctrlBytes[j]'(hCLen ▸ hj) = Pure.TAG_DELETED)
    (hCont33 : ∀ (newI lane : Nat) (hNewLt : newI < 2 ^ kOld),
      lane < 16 →
      (ctrlBytes[newI]'(hCLen ▸ hNewLt)).getLsbD 7 = true →
      (2 ^ kOld < 16 ∨ (probeGroupPos16 hash (2 ^ kOld) targetStep + lane) % 2 ^ kOld = newI) →
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 33
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 (bucketSlotAddr ctrl i),
           .int .w64 mapPtr, .int .w64 itemsV, .int .w64 (ctrl - (BitVec.ofNat 64 i <<< 4)),
           .int .w64 fxState, .int .w64 (hash &&& BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 (BitVec.ofNat 64 newI), .int .w64 Pure.FX_SEED,
           .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)), .int .w64 fullCap, .int .w64 ctrl]) :
    ∀ (rem step : Nat),
      step < targetStep → targetStep - step = rem →
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 37
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 (bucketSlotAddr ctrl i),
           .int .w64 mapPtr, .int .w64 itemsV, .int .w64 (ctrl - (BitVec.ofNat 64 i <<< 4)),
           .int .w64 fxState, .int .w64 (hash &&& BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 (BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kOld) step)),
           .int .w64 (BitVec.ofNat 64 ((step + 1) * 16)),
           .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 fullCap, .int .w64 ctrl] := by
  intro rem
  induction rem with
  | zero => intro step hlt hrem; omega
  | succ rem' ih =>
    intro step hlt hrem
    have hPosB : 0 < 2 ^ kOld := Nat.pow_pos (by omega)
    have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
    have hPow64 : 2 ^ 35 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have h30_35 : 32 * 2 ^ 30 = 2 ^ 35 := by decide
    have hbOld : ctrlBytes.length = 4 ∨ ctrlBytes.length = 8 ∨ 16 ≤ ctrlBytes.length := by
      rw [hCLen]; exact pow2_ge_four_cases hkOld2
    let mbs := mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes
    have hMbsLen : mbs.length = 2 ^ kOld + 16 := by
      simpa [mbs, hCLen] using mirrorCtrlBytes16_length rfl hbOld
    let nextPos := probeGroupPos16 hash (2 ^ kOld) (step + 1)
    have hNextPosLt : nextPos < 2 ^ kOld := probeGroupPos16_lt hash hPosB (step + 1)
    have hStepPos :
        ((BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kOld) step) +
          BitVec.ofNat 64 ((step + 1) * 16)) &&& BitVec.ofNat 64 (2 ^ kOld - 1)) =
        BitVec.ofNat 64 nextPos := by
      have h16Add : BitVec.ofNat 64 ((step + 1) * 16) = BitVec.ofNat 64 (16 * step) + 16#64 := by
        rw [show (step + 1) * 16 = 16 * step + 16 by omega, BitVec.ofNat_add]
      rw [h16Add, ← BitVec.add_assoc]
      exact probeGroupPos16_succ_bv hash hkOld2 hkOld30 (by omega)
    have hStrideNext : BitVec.ofNat 64 ((step + 1) * 16) + 16#64 = BitVec.ofNat 64 ((step + 1 + 1) * 16) := by
      rw [Nat.add_mul (step + 1) 1 16, Nat.one_mul, BitVec.ofNat_add]
    -- Step Block 37: unaligned load 16B at `ctrl + nextPos`, `pmovmskb`, check `!= 0`!
    prog_steps_block
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte, W.bits]
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
      (base := ctrl) (idx := nextPos) (bs := mbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, Val.as64, hStepPos])
      (by simp only [MemW.bytes, hMbsLen]; omega) ?_
    have hDec37 : Val.decodeLE .w128 ((mbs.drop nextPos).take 16) =
        .v128 (AsmCore.word128OfBytesLE ((mbs.drop nextPos).take 16) 0) := rfl
    simp only [MemW.bytes]
    rw [hDec37]
    suffices hGen37 : ∀ (pm37 : BitVec 64),
        pm37 = _root_.X86.computePmovmskbAux (AsmCore.word128OfBytesLE ((mbs.drop nextPos).take 16) 0) 16 0#64 →
        X86.ptsTo ctrl .full mbs ∗ F ⊢ _ by
      exact hGen37 _ rfl
    intro pm37 hPm37Eq
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 (AsmCore.word128OfBytesLE ((mbs.drop nextPos).take 16) 0)]) (out := .int .w64 pm37)
      rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hPm37Eq.symm)) ?_
    have hSlice37Len : ((mbs.drop nextPos).take 16).length = 16 := by
      simp only [List.length_take, List.length_drop, hMbsLen]; exact Nat.min_eq_left (by omega)
    have hPm37Lt : pm37.toNat < 2 ^ 16 := by rw [hPm37Eq]; exact pmovmskb_lt_65536 _
    clear hDec37
    change (X86.ptsTo ctrl .full mbs ∗ F) ⊢ _
    prog_steps_block
    simp only [L2.cmpPredInvert, evalCmpPred, W.bits, BitVec.and_self]
    by_cases hHit : step + 1 = targetStep
    · -- Hit targetStep: `pm37 != 0`, branch to Block 32!
      subst hHit
      rcases hHasTarget with ⟨lT, hlT16, hSpecT⟩
      have hPmBitT : pm37.getLsbD lT = true := by
        have hG := matchEmptyOrDeletedMask16_getLsbD hSlice37Len (i := lT) (by omega)
        rw [← hPm37Eq] at hG
        simp only [hlT16, ↓reduceDIte] at hG
        have hEl := mirrorCtrlBytes16_raw_slice16_getElem hbOld (pos := nextPos) (lane := lT) (by omega) hlT16
        simp only [hCLen] at hEl
        rw [hG, hEl]; exact hSpecT
      have hPmNe0 : pm37 ≠ 0#64 := fun h0 => by rw [h0, BitVec.getLsbD_zero] at hPmBitT; cases hPmBitT
      have hCondT : (pm37.truncate 32 != 0#32) = true := by
        rw [bne_iff_ne]; intro h0; apply hPmNe0; apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_setWidth, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : pm37.toNat < 2 ^ 32)] at this
        exact this
      simp only [hCondT, ↓reduceIte, hStepPos]
      exact rrInPlaceBlk32_to_33_ok hkOld2 hkOld30 hCtrlAlign0 hCLen hTargetLt hNoSpecBefore hHasSpec0
        hPm37Eq hPmNe0 hCont33
    · -- Still before targetStep: all 16 lanes non-special (`pm37 = 0`), step Block 38 -> Block 37!
      have hPmEq0 : pm37 = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        rw [BitVec.getLsbD_zero]
        have hG := matchEmptyOrDeletedMask16_getLsbD hSlice37Len (i := j) hj
        rw [← hPm37Eq] at hG
        rw [hG]
        split
        · rename_i hj16
          have hEl := mirrorCtrlBytes16_raw_slice16_getElem hbOld (pos := nextPos) (lane := j) (by omega) hj16
          simp only [hCLen] at hEl
          rw [hEl]
          have hNS : rawGroupLaneByte16 ctrlBytes nextPos j ≠ Pure.TAG_EMPTY ∧
              rawGroupLaneByte16 ctrlBytes nextPos j ≠ Pure.TAG_DELETED :=
            hNoSpecBefore (step + 1) (by omega) j hj16
          cases hb7 : (rawGroupLaneByte16 ctrlBytes nextPos j).getLsbD 7
          · rfl
          · exfalso
            unfold rawGroupLaneByte16 at hb7 hNS
            simp only [hCLen] at hb7 hNS
            split at hb7
            · rename_i hPad; simp only [hPad] at hNS; exact hNS.1 rfl
            · rename_i hNotPad
              simp only [hNotPad, ↓reduceIte] at hNS
              have hModLt : (nextPos + j) % 2 ^ kOld < 2 ^ kOld := Nat.mod_lt _ hPosB
              simp only [List.getElem?_eq_getElem (by omega : (nextPos + j) % 2 ^ kOld < ctrlBytes.length),
                Option.getD_some] at hb7 hNS
              rcases hSpecOnly ((nextPos + j) % 2 ^ kOld) hModLt hb7 with hE | hD
              · exact hNS.1 hE
              · exact hNS.2 hD
        · rfl
      have hCondF : (pm37.truncate 32 != 0#32) = false := by rw [hPmEq0]; rfl
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte, hStepPos, hStrideNext]
      prog_steps_block
      exact ih (step + 1) (by omega) (by omega)

/-- Path A single-index relocation loop (Blocks `31 -> 36/37/38/32/39 -> 33 -> (40 | 34 -> (44 | 35 -> 31))`),
    terminating at Block 41 by induction on `unplacedCount16 ctrlBytes`. -/
private theorem rrInPlaceBlk31_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {ctrl mapPtr itemsV fullCap : BitVec 64}
    {m : CliMap} {kOld i : Nat}
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (hCtrlAlign0 : (ctrl &&& 15#64) = 0#64)
    (hiLt : i < 2 ^ kOld)
    (hCont41 : ∀ (ctrlBytes' : List (BitVec 8)) (slots' : List Pure.BucketEntry),
      RehashInPlaceInv16 kOld (i + 1) ctrlBytes' slots' m →
      TableBucketsOwn ctrl slots' ∗
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes') ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 41
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 mapPtr, .int .w64 itemsV,
           .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 fullCap, .int .w64 ctrl]) :
    ∀ (u : Nat) (ctrlBytes : List (BitVec 8)) (slots : List Pure.BucketEntry),
      unplacedCount16 ctrlBytes = u →
      RehashInPlaceInv16 kOld i ctrlBytes slots m →
      ctrlBytes[i]? = some Pure.TAG_DELETED →
      TableBucketsOwn ctrl slots ∗
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 31
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 (bucketSlotAddr ctrl i),
           .int .w64 mapPtr, .int .w64 itemsV, .int .w64 (ctrl - (BitVec.ofNat 64 i <<< 4)),
           .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 fullCap, .int .w64 ctrl] := by
  intro u
  induction u with
  | zero =>
    intro ctrlBytes slots hu _ hDel
    exfalso
    have hPos : 0 < unplacedCount16 ctrlBytes := by
      unfold unplacedCount16
      have hMem : Pure.TAG_DELETED ∈ ctrlBytes := List.mem_of_getElem? hDel
      have hAux : ∀ xs : List (BitVec 8), Pure.TAG_DELETED ∈ xs → 0 < xs.countP (· == Pure.TAG_DELETED) := by
        intro xs; induction xs with
        | nil => intro h; simp at h
        | cons a tl ih =>
          intro h; rcases List.mem_cons.mp h with rfl | htl
          · simp
          · simp only [List.countP_cons]; have := ih htl; split <;> omega
      exact hAux ctrlBytes hMem
    omega
  | succ u' ih =>
    intro ctrlBytes slots hu hInv hDel
    have hPosB : 0 < 2 ^ kOld := Nat.pow_pos (by omega)
    have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
    have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hCLen : ctrlBytes.length = 2 ^ kOld := hInv.2.2.2.1
    have hSLen : slots.length = 2 ^ kOld := hInv.2.2.2.2.1
    have hbOld : ctrlBytes.length = 4 ∨ ctrlBytes.length = 8 ∨ 16 ≤ ctrlBytes.length := by
      rw [hCLen]; exact pow2_ge_four_cases hkOld2
    have hSlotCond := hInv.2.2.2.2.2.2.2.2.2.2
    -- From `hDel` and `hSlotCond`, slot `i` holds `.full k v`!
    have hSpecOnly : ∀ j (hj : j < 2 ^ kOld),
        (ctrlBytes[j]'(hCLen ▸ hj)).getLsbD 7 = true →
        ctrlBytes[j]'(hCLen ▸ hj) = Pure.TAG_EMPTY ∨ ctrlBytes[j]'(hCLen ▸ hj) = Pure.TAG_DELETED := by
      intro j hj hMsb
      by_cases hE : ctrlBytes[j]'(hCLen ▸ hj) = Pure.TAG_EMPTY
      · exact Or.inl hE
      · by_cases hD : ctrlBytes[j]'(hCLen ▸ hj) = Pure.TAG_DELETED
        · exact Or.inr hD
        · exfalso
          have hC := (hSlotCond j (ctrlBytes[j]'(hCLen ▸ hj)) hj (List.getElem?_eq_getElem (hCLen ▸ hj))).2.2 hE hD
          rcases hC with ⟨kj, _, _, hH2, _⟩
          rw [hH2, h2Tag_msb_false] at hMsb; cases hMsb
    have hSlotIFull : ∃ k v, slots[i]? = some (Pure.BucketEntry.full k v) :=
      ((hSlotCond i Pure.TAG_DELETED hiLt hDel).2.1 rfl).2
    rcases hSlotIFull with ⟨k, v, hSlotI⟩
    have hSlotIVal : slots[i]'(by omega) = Pure.BucketEntry.full k v := by
      rw [List.getElem?_eq_getElem (by omega : i < slots.length)] at hSlotI; exact Option.some.inj hSlotI
    have hHasSpec0 : ∃ j, ∃ (hj : j < 2 ^ kOld), (ctrlBytes[j]'(hCLen ▸ hj)).getLsbD 7 = true := by
      refine ⟨i, hiLt, ?_⟩
      rw [List.getElem?_eq_getElem (hCLen ▸ hiLt)] at hDel
      rw [Option.some.inj hDel]; rfl
    rcases rehashInPlace_probe_exists hInv (Pure.fxHash k) with ⟨targetStep, hTargetLt, hNoSpecBefore, hHasTarget⟩
    let mbs := mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes
    have hMbsLen : mbs.length = 2 ^ kOld + 16 := by
      simpa [mbs, hCLen] using mirrorCtrlBytes16_length rfl hbOld
    let pos0 := probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) 0
    have hPos0Lt : pos0 < 2 ^ kOld := probeGroupPos16_lt (Pure.fxHash k) hPosB 0
    have hPos0Bv : (Pure.fxHash k &&& BitVec.ofNat 64 (2 ^ kOld - 1)) = BitVec.ofNat 64 pos0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 2 ^ kOld - 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : pos0 < 2 ^ 64),
        Nat.and_two_pow_sub_one_eq_mod]
      simp [pos0, probeGroupPos16]
    have hFxStateMul : k * Pure.FX_SEED = Pure.FX_SEED * k := BitVec.mul_comm _ _
    have hFxHashCalc : (((k * Pure.FX_SEED) >>> 32) ^^^ (k * Pure.FX_SEED)) = Pure.fxHash k := by
      rw [hFxStateMul]; exact x86_fxHash_eq k
    have hH2Calc : ((k * Pure.FX_SEED) >>> 57).truncate 8 = Pure.h2Tag k := by
      rw [hFxStateMul]; exact x86_h2Tag_eq k
    -- Build Block 33 continuation `hCont33` (dispatches to Block 40, Block 34 -> 44, or Block 34 -> 35 -> `ih`)!
    have hCont33 : ∀ (newI lane : Nat) (hNewLt : newI < 2 ^ kOld),
        lane < 16 →
        (ctrlBytes[newI]'(hCLen ▸ hNewLt)).getLsbD 7 = true →
        (2 ^ kOld < 16 ∨ (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) targetStep + lane) % 2 ^ kOld = newI) →
        X86.ptsTo ctrl .full mbs ∗ (TableBucketsOwn ctrl slots ∗ F) ⊢
          wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 33
            [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 (bucketSlotAddr ctrl i),
             .int .w64 mapPtr, .int .w64 itemsV, .int .w64 (ctrl - (BitVec.ofNat 64 i <<< 4)),
             .int .w64 (k * Pure.FX_SEED), .int .w64 (Pure.fxHash k &&& BitVec.ofNat 64 (2 ^ kOld - 1)),
             .int .w64 (BitVec.ofNat 64 newI), .int .w64 Pure.FX_SEED,
             .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)), .int .w64 fullCap, .int .w64 ctrl] := by
      intro newI lane hNewLt hLane16 hNewSpec hProbeDisj
      -- Step Block 33: test `(((newI - pos0) ^^^ (i - pos0)) &&& mask) < 16`!
      prog_steps_block
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, W.bits]
      let sameExpr : BitVec 64 :=
        (((BitVec.ofNat 64 newI - (Pure.fxHash k &&& BitVec.ofNat 64 (2 ^ kOld - 1))) ^^^
          (BitVec.ofNat 64 i - (Pure.fxHash k &&& BitVec.ofNat 64 (2 ^ kOld - 1)))) &&&
         BitVec.ofNat 64 (2 ^ kOld - 1))
      by_cases hSame : sameExpr.ult 16#64 = true
      · -- SAME GROUP -> Block 40: write `h2Tag k` at `i` and mirror `mOff(i)` -> Block 41!
        have hSameUnf := hSame
        dsimp only [sameExpr] at hSameUnf
        simp only [hSameUnf, ↓reduceIte]
        have hSameProp : 2 ^ kOld < 16 ∨
            (targetStep < 2 ^ kOld ∧ ∃ lI < 16,
              (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) targetStep + lI) % 2 ^ kOld = i ∧
              ∀ s < targetStep, ∀ l < 16,
                rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) s) l ≠ Pure.TAG_EMPTY ∧
                rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) s) l ≠ Pure.TAG_DELETED) := by
          by_cases hSm : 2 ^ kOld < 16
          · exact Or.inl hSm
          · right
            have hk4 : 4 ≤ kOld := by
              by_cases h2 : kOld = 2
              · subst h2; omega
              · by_cases h3 : kOld = 3
                · subst h3; omega
                · omega
            rcases hProbeDisj with hSm' | hNewEq
            · exact False.elim (hSm hSm')
            · have hUltNat : sameExpr.toNat < 16 := BitVec.ult_iff_lt.mp hSame
              rw [show sameExpr = (((BitVec.ofNat 64 i - (Pure.fxHash k &&& BitVec.ofNat 64 (2 ^ kOld - 1))) ^^^
                    (BitVec.ofNat 64 newI - (Pure.fxHash k &&& BitVec.ofNat 64 (2 ^ kOld - 1)))) &&&
                    BitVec.ofNat 64 (2 ^ kOld - 1)) by dsimp only [sameExpr]; rw [BitVec.xor_comm]] at hUltNat
              rcases is_in_same_group16_of_masked hk4 hkOld30 hLane16 hiLt hNewEq.symm hUltNat with ⟨lI, hlI16, hlIEq⟩
              exact ⟨hTargetLt, lI, hlI16, hlIEq, hNoSpecBefore⟩
        have hInvSame : RehashInPlaceInv16 kOld (i + 1) (ctrlBytes.set i (Pure.h2Tag k)) slots m := by
          rcases hSameProp with hSm | ⟨hT, lI, hlI16, hlIEq, hNS⟩
          · exact (rehashInPlaceInv16_same_group (step := 0) (lane := 0) hInv hiLt hDel hSlotI (Or.inl hSm)).2
          · exact (rehashInPlaceInv16_same_group (step := targetStep) (lane := lI) hInv hiLt hDel hSlotI (Or.inr ⟨hT, hlI16, hlIEq, hNS⟩)).2
        let mOffI := mirrorWriteOffset16 (2 ^ kOld) i
        have hMOffILt : mOffI < 2 ^ kOld + 16 := by
          dsimp only [mOffI, mirrorWriteOffset16]
          have := Nat.mod_lt (i + 2 ^ kOld - 16 % 2 ^ kOld) hPosB; omega
        -- Step Block 40: store `h2Tag k` at `ctrl + i` and `ctrl + mOffI`!
        wp_erased_enter_l2
        repeat' wp_erased_pure
        refine wpOps_store_slice_u8_erased (A := x86V4Arch)
          (base := ctrl) (bs := mbs) (off := i) (b := Pure.h2Tag k) ?_ ?_ ?_ ?_
        · simp only [envGet, 
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            ↓reduceDIte, evalCorePureOp, Val.asInt, Val.as64]
        · simp only [envGet, 
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            ↓reduceDIte, evalCorePureOp, W.bits, Bool.false_eq_true, ↓reduceIte, evalBinOp,
            show (57#8 : BitVec 8).toNat = 57 from rfl,
            show (BitVec.ofNat 64 57).toNat % 64 = 57 from rfl,
            hH2Calc, Val.encodeLE, Val.asInt]
        · rw [hMbsLen]; omega
        change (X86.ptsTo ctrl .full (mbs.set i (Pure.h2Tag k)) ∗ _) ⊢ _
        repeat' wp_erased_pure
        have hPrevPosI := prevGroupPos16_eq hkOld2 hkOld30 hiLt
        refine wpOps_store_slice_u8_erased (A := x86V4Arch)
          (base := ctrl) (bs := mbs.set i (Pure.h2Tag k)) (off := mOffI) (b := Pure.h2Tag k) ?_ ?_ ?_ ?_
        · simp only [envGet, 
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            ↓reduceDIte, evalCorePureOp, Val.asInt, Val.as64]
          have hMOffBv : BitVec.ofNat 64 mOffI = BitVec.ofNat 64 (groupBeforeOffset16 (2 ^ kOld) i) + 16#64 := by
            dsimp only [mOffI, mirrorWriteOffset16, groupBeforeOffset16]; rw [BitVec.ofNat_add]
          rw [hMOffBv, ← BitVec.add_assoc, ← hPrevPosI]
        · simp only [envGet, 
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            ↓reduceDIte, evalCorePureOp, W.bits, Bool.false_eq_true, ↓reduceIte, evalBinOp,
            show (57#8 : BitVec 8).toNat = 57 from rfl,
            show (BitVec.ofNat 64 57).toNat % 64 = 57 from rfl,
            hH2Calc, Val.encodeLE, Val.asInt]
        · rw [List.length_set, hMbsLen]; omega
        have hMirEq : (mbs.set i (Pure.h2Tag k)).set mOffI (Pure.h2Tag k) =
            mirrorCtrlBytes16 (2 ^ kOld) (ctrlBytes.set i (Pure.h2Tag k)) := by
          simpa [mbs, mOffI, hCLen] using mirrorCtrlBytes16_set_raw (b := Pure.h2Tag k) hbOld (by omega : i < ctrlBytes.length)
        rw [hMirEq]
        change (X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (ctrlBytes.set i (Pure.h2Tag k))) ∗ (TableBucketsOwn ctrl slots ∗ F)) ⊢ _
        prog_steps_block
        wp_erased_term
        refine X86.Entails.trans (by sep_perm : _ ⊢
          TableBucketsOwn ctrl slots ∗ X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (ctrlBytes.set i (Pure.h2Tag k))) ∗ F) ?_
        exact hCont41 (ctrlBytes.set i (Pure.h2Tag k)) slots hInvSame
      · -- DIFFERENT GROUP -> Block 34!
        have hSameF : sameExpr.ult 16#64 = false := by
          cases h : sameExpr.ult 16#64
          · rfl
          · exact False.elim (hSame h)
        have hSameFUnf := hSameF
        dsimp only [sameExpr] at hSameFUnf
        simp only [hSameFUnf, Bool.false_eq_true, ↓reduceIte]
        have hNewNeI : newI ≠ i := by
          intro hEq; subst hEq
          have h0 : sameExpr = 0#64 := by
            dsimp only [sameExpr]; rw [BitVec.xor_self, BitVec.zero_and]
          have hT : sameExpr.ult 16#64 = true := by rw [h0]; rfl
          exact hSame hT
        have hProbeNew : 2 ^ kOld < 16 ∨
            (targetStep < 2 ^ kOld ∧ lane < 16 ∧
             (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) targetStep + lane) % 2 ^ kOld = newI ∧
             ∀ s < targetStep, ∀ l < 16,
               rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) s) l ≠ Pure.TAG_EMPTY ∧
               rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) s) l ≠ Pure.TAG_DELETED) := by
          rcases hProbeDisj with hSm | hEq
          · exact Or.inl hSm
          · exact Or.inr ⟨hTargetLt, hLane16, hEq, hNoSpecBefore⟩
        let oldNewB : BitVec 8 := ctrlBytes[newI]'(by omega)
        let mOffNew := mirrorWriteOffset16 (2 ^ kOld) newI
        have hMOffNewLt : mOffNew < 2 ^ kOld + 16 := by
          dsimp only [mOffNew, mirrorWriteOffset16]
          have := Nat.mod_lt (newI + 2 ^ kOld - 16 % 2 ^ kOld) hPosB; omega
        -- Step Block 34: load `ctrl[newI]` (`oldNewB`), store `h2Tag k` at `newI` and `mOffNew`, branch on `oldNewB == 0xff`!
        wp_erased_enter_l2
        repeat' wp_erased_pure
        refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w8)
          (base := ctrl) (idx := newI) (bs := mbs) ?_ ?_ ?_
        · simp only [envGet, 
            List.getD, List.getElem?_cons_zero, Option.getD_some,
            Val.as64, BitVec.add_comm _ ctrl]
        · simp only [MemW.bytes, hMbsLen]; omega
        have hSliceNew : (mbs.drop newI).take 1 = [oldNewB] := by
          rw [list_take_one_drop mbs (by omega)]
          congr 1
          have hM := mirrorCtrlBytes16_raw_getElem hbOld (by omega : newI < ctrlBytes.length) (by omega : 0 < 16)
          simp only [hCLen, Nat.add_zero] at hM
          rw [hM]; unfold rawGroupLaneByte16
          simp only [hCLen, Nat.add_zero, show ¬(2 ^ kOld < 16 ∧ 2 ^ kOld ≤ newI ∧ newI < 16) by omega,
            ↓reduceIte, Nat.mod_eq_of_lt hNewLt, List.getElem?_eq_getElem (by omega : newI < ctrlBytes.length),
            Option.getD_some]; rfl
        have hDecNew : Val.decodeLE .w8 ((mbs.drop newI).take 1) = .int .w8 oldNewB := by
          rw [hSliceNew]; rfl
        simp only [MemW.bytes]
        rw [hDecNew]
        repeat' wp_erased_pure
        refine wpOps_store_slice_u8_erased (A := x86V4Arch)
          (base := ctrl) (bs := mbs) (off := newI) (b := Pure.h2Tag k) ?_ ?_ ?_ ?_
        · simp only [envGet, 
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            ↓reduceDIte, evalCorePureOp, Val.asInt, Val.as64, BitVec.add_comm _ ctrl]
        · simp only [envGet, 
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            ↓reduceDIte, evalCorePureOp, W.bits, Bool.false_eq_true, ↓reduceIte, evalBinOp,
            show (57#8 : BitVec 8).toNat = 57 from rfl,
            show (BitVec.ofNat 64 57).toNat % 64 = 57 from rfl,
            hH2Calc, Val.encodeLE, Val.asInt]
        · rw [hMbsLen]; omega
        repeat' wp_erased_pure
        have hPrevPosNew := prevGroupPos16_eq hkOld2 hkOld30 hNewLt
        refine wpOps_store_slice_u8_erased (A := x86V4Arch)
          (base := ctrl) (bs := mbs.set newI (Pure.h2Tag k)) (off := mOffNew) (b := Pure.h2Tag k) ?_ ?_ ?_ ?_
        · simp only [envGet, 
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            ↓reduceDIte, evalCorePureOp, Val.asInt, Val.as64]
          have hMOffBv : BitVec.ofNat 64 mOffNew = BitVec.ofNat 64 (groupBeforeOffset16 (2 ^ kOld) newI) + 16#64 := by
            dsimp only [mOffNew, mirrorWriteOffset16, groupBeforeOffset16]; rw [BitVec.ofNat_add]
          rw [hMOffBv, ← BitVec.add_assoc, ← hPrevPosNew]
        · simp only [envGet, 
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            ↓reduceDIte, evalCorePureOp, W.bits, Bool.false_eq_true, ↓reduceIte, evalBinOp,
            show (57#8 : BitVec 8).toNat = 57 from rfl,
            show (BitVec.ofNat 64 57).toNat % 64 = 57 from rfl,
            hH2Calc, Val.encodeLE, Val.asInt]
        · rw [List.length_set, hMbsLen]; omega
        let ctrl1 := ctrlBytes.set newI (Pure.h2Tag k)
        let mbs1 := mirrorCtrlBytes16 (2 ^ kOld) ctrl1
        have hMirN : (mbs.set newI (Pure.h2Tag k)).set mOffNew (Pure.h2Tag k) = mbs1 := by
          simpa [mbs, mbs1, ctrl1, mOffNew, hCLen] using
            mirrorCtrlBytes16_set_raw (b := Pure.h2Tag k) hbOld (by omega : newI < ctrlBytes.length)
        rw [hMirN]
        change (X86.ptsTo ctrl .full mbs1 ∗ (TableBucketsOwn ctrl slots ∗ F)) ⊢ _
        prog_steps_block
        wp_erased_term
        simp only [
          
          
          
          BitVec.add_comm _ ctrl, neg_shl4_add_sub16_eq_slotAddr]
        rcases hSpecOnly newI hNewLt hNewSpec with hNewEmp | hNewDel
        · -- `oldNewB = TAG_EMPTY` -> Block 44: write `TAG_EMPTY` at `i` & mirror, move 16B `slotI -> slotNewI`, -> Block 41!
          have hEqFF : (oldNewB == 0xff#8) = true := by change (ctrlBytes[newI]'(by omega) == Pure.TAG_EMPTY) = true; rw [hNewEmp]; rfl
          have hNewEmpOpt : ctrlBytes[newI]? = some Pure.TAG_EMPTY := by
            rw [List.getElem?_eq_getElem (by omega : newI < ctrlBytes.length), hNewEmp]
          have hSlotNewEmp : slots[newI]'(by omega) = Pure.BucketEntry.empty := by
            have hEmp := (hSlotCond newI Pure.TAG_EMPTY hNewLt hNewEmpOpt).1 rfl
            rw [List.getElem?_eq_getElem (by omega : newI < slots.length)] at hEmp; exact Option.some.inj hEmp
          simp only [hEqFF, ↓reduceIte]
          have hInvMove := (rehashInPlaceInv16_move_empty hInv hiLt hNewLt hDel hSlotI hNewEmpOpt hProbeNew).2.2
          let mOffI := mirrorWriteOffset16 (2 ^ kOld) i
          have hMbs1Len : mbs1.length = 2 ^ kOld + 16 := by
            have hC1Len : ctrl1.length = 2 ^ kOld := by simp [ctrl1, hCLen]
            have hC1Cases : ctrl1.length = 4 ∨ ctrl1.length = 8 ∨ 16 ≤ ctrl1.length := by simpa [hC1Len, hCLen] using hbOld
            simpa [mbs1, hC1Len] using mirrorCtrlBytes16_length rfl hC1Cases
          have hMOffILt : mOffI < 2 ^ kOld + 16 := by
            dsimp only [mOffI, mirrorWriteOffset16]
            have := Nat.mod_lt (i + 2 ^ kOld - 16 % 2 ^ kOld) hPosB; omega
          -- Focus both `slotI` (`.full k v`) and `slotNewI` (`.empty`)!
          refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl
            (X86.sepConj_mono (tableBucketsOwn_focus2 ctrl slots (by omega) (by omega) (Ne.symm hNewNeI)) X86.Entails.rfl)) ?_
          rw [hSlotIVal, hSlotNewEmp]
          have hEmpSlot : BucketSlotOwn (bucketSlotAddr ctrl newI) .empty =
              X86.ptsToUninit (bucketSlotAddr ctrl newI) 16 := rfl
          have hFullSlot : BucketSlotOwn (bucketSlotAddr ctrl i) (.full k v) =
              X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) := rfl
          rw [hEmpSlot, hFullSlot]
          -- Step Block 44: store `0xff` at `i` and `mOffI`, load 16B from `slotI`, store 16B to `slotNewI`!
          wp_erased_enter_l2
          repeat' wp_erased_pure
          refine wpOps_store_slice_u8_erased (A := x86V4Arch)
            (base := ctrl) (bs := mbs1) (off := i) (b := Pure.TAG_EMPTY)
            (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                  Option.getD_some, Val.as64])
            (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, 
                  Val.encodeLE, Val.asInt, ↓reduceDIte]; rfl)
            (by rw [hMbs1Len]; omega) ?_
          repeat' wp_erased_pure
          have hPrevPosI := prevGroupPos16_eq hkOld2 hkOld30 hiLt
          refine wpOps_store_slice_u8_erased (A := x86V4Arch)
            (base := ctrl) (bs := mbs1.set i Pure.TAG_EMPTY) (off := mOffI) (b := Pure.TAG_EMPTY)
            (by
              simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.getD_some, Val.as64]
              have hMOffBv : BitVec.ofNat 64 mOffI = BitVec.ofNat 64 (groupBeforeOffset16 (2 ^ kOld) i) + 16#64 := by
                dsimp only [mOffI, mirrorWriteOffset16, groupBeforeOffset16]; rw [BitVec.ofNat_add]
              rw [hMOffBv, ← BitVec.add_assoc, ← hPrevPosI])
            (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, 
                  Val.encodeLE, Val.asInt, ↓reduceDIte]; rfl)
            (by rw [List.length_set, hMbs1Len]; omega) ?_
          let ctrl2 := ctrl1.set i Pure.TAG_EMPTY
          have hMir2 : (mbs1.set i Pure.TAG_EMPTY).set mOffI Pure.TAG_EMPTY =
              mirrorCtrlBytes16 (2 ^ kOld) ctrl2 := by
            have hb1 : ctrl1.length = 4 ∨ ctrl1.length = 8 ∨ 16 ≤ ctrl1.length := by simpa [ctrl1] using hbOld
            simpa [mbs1, ctrl2, mOffI, ctrl1, hCLen] using
              mirrorCtrlBytes16_set_raw (b := Pure.TAG_EMPTY) hb1 (by simp [ctrl1, hCLen]; omega)
          rw [hMir2]
          -- Load 16B from `slotI`, then store 16B to `slotNewI` (using `wpOps_store_uninit_erased`!)
          repeat' wp_erased_pure
          refine X86.Entails.trans (by sep_perm : _ ⊢
            X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) ∗ _) ?_
          refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
            (base := bucketSlotAddr ctrl i) (idx := 0) (bs := AsmCore.leBytes64 k ++ AsmCore.leBytes64 v)
            (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
                  Option.getD_some, Val.as64, BitVec.add_zero])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          have hDropTake16 : ((AsmCore.leBytes64 k ++ AsmCore.leBytes64 v).drop 0).take 16 =
              AsmCore.leBytes64 k ++ AsmCore.leBytes64 v := by
            simp [AsmCore.leBytes64]
          simp only [MemW.bytes, hDropTake16]
          repeat' wp_erased_pure
          refine ProofLib.V4.Tactics.wpOps_store_bupd_erased (A := x86V4Arch) (w := .w128)
            (a := bucketSlotAddr ctrl newI)
            (F := BucketSlotOwn (bucketSlotAddr ctrl i) .empty ∗
                  (∀ₛ (ei ej : Pure.BucketEntry),
                    BucketSlotOwn (bucketSlotAddr ctrl i) ei -∗
                    BucketSlotOwn (bucketSlotAddr ctrl newI) ej -∗
                    TableBucketsOwn ctrl ((slots.set i ei).set newI ej)) ∗
                  X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrl2) ∗ F)
            (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
                  Option.getD_some, Val.as64]) ?_ ?_
          · have hSlotIToEmp : X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) ⊢
                |==> BucketSlotOwn (bucketSlotAddr ctrl i) .empty := by
              rw [← hFullSlot]; exact bucketSlotOwn_to_uninit (bucketSlotAddr ctrl i) (.full k v)
            refine X86.Entails.trans (by sep_perm : _ ⊢
              X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) ∗ _) ?_
            refine X86.Entails.trans (X86.sepConj_mono hSlotIToEmp X86.Entails.rfl) ?_
            refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
            change _ ⊢ (X86.ptsToUninit (bucketSlotAddr ctrl newI) 16 ∗ _)
            sep_perm
          · have hRoundTrip16 : Val.encodeLE .w128 (Val.decodeLE .w128 (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v)) =
                AsmCore.leBytes64 k ++ AsmCore.leBytes64 v := by
              simp only [Val.decodeLE, Val.encodeLE]
              exact leBytes128_word128OfBytesLE (by simp [AsmCore.leBytes64])
            simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, hRoundTrip16]
            change (X86.ptsTo (bucketSlotAddr ctrl newI) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) ∗ _) ⊢ _
            prog_steps_block
            wp_erased_term
            -- Reconstruct `TableBucketsOwn ctrl ((slots.set i .empty).set newI (.full k v))`!
            have hSlotNewFull : X86.ptsTo (bucketSlotAddr ctrl newI) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) =
                BucketSlotOwn (bucketSlotAddr ctrl newI) (.full k v) := rfl
            rw [hSlotNewFull]
            refine X86.Entails.trans (by sep_perm : _ ⊢
              (((∀ₛ (ei ej : Pure.BucketEntry),
                  BucketSlotOwn (bucketSlotAddr ctrl i) ei -∗
                  BucketSlotOwn (bucketSlotAddr ctrl newI) ej -∗
                  TableBucketsOwn ctrl ((slots.set i ei).set newI ej)) ∗
                BucketSlotOwn (bucketSlotAddr ctrl i) .empty) ∗
               BucketSlotOwn (bucketSlotAddr ctrl newI) (.full k v)) ∗
              (X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrl2) ∗ F)) ?_
            refine X86.Entails.trans (X86.sepConj_mono
              (X86.sepConj_mono (X86.sepConj_mono (X86.sepForall_elim _ .empty) X86.Entails.rfl) X86.Entails.rfl)
              X86.Entails.rfl) ?_
            refine X86.Entails.trans (X86.sepConj_mono
              (X86.sepConj_mono (X86.sepConj_mono (X86.sepForall_elim _ (.full k v)) X86.Entails.rfl) X86.Entails.rfl)
              X86.Entails.rfl) ?_
            refine X86.Entails.trans (X86.sepConj_mono
              (X86.sepConj_mono (X86.sepImp_mp _ _) X86.Entails.rfl) X86.Entails.rfl) ?_
            refine X86.Entails.trans (X86.sepConj_mono (X86.sepImp_mp _ _) X86.Entails.rfl) ?_
            exact hCont41 ctrl2 ((slots.set i .empty).set newI (.full k v)) hInvMove
        · -- `oldNewB = TAG_DELETED` -> Block 35: swap 16B `slotI <-> slotNewI` -> Block 31 (`ih` with `u'`)!
          have hNeFF : (oldNewB == 0xff#8) = false := by
            change (ctrlBytes[newI]'(by omega) == Pure.TAG_EMPTY) = false; rw [hNewDel]; rfl
          have hNewDelOpt : ctrlBytes[newI]? = some Pure.TAG_DELETED := by
            rw [List.getElem?_eq_getElem (by omega : newI < ctrlBytes.length), hNewDel]
          have hSlotNewFull : ∃ k2 v2, slots[newI]? = some (Pure.BucketEntry.full k2 v2) :=
            ((hSlotCond newI Pure.TAG_DELETED hNewLt hNewDelOpt).2.1 rfl).2
          rcases hSlotNewFull with ⟨k2, v2, hSlotNew⟩
          have hSlotNewVal : slots[newI]'(by omega) = Pure.BucketEntry.full k2 v2 := by
            rw [List.getElem?_eq_getElem (by omega : newI < slots.length)] at hSlotNew; exact Option.some.inj hSlotNew
          simp only [hNeFF, Bool.false_eq_true, ↓reduceIte]
          rcases rehashInPlaceInv16_swap_deleted hInv hiLt hNewLt hNewNeI hDel hSlotI hNewDelOpt hSlotNew hProbeNew with
            ⟨hDropU, hInvSwap⟩
          -- Focus both `slotI` (`.full k v`) and `slotNewI` (`.full k2 v2`), swap their two 64-bit words in Block 35!
          refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl
            (X86.sepConj_mono (tableBucketsOwn_focus2 ctrl slots (by omega) (by omega) (Ne.symm hNewNeI)) X86.Entails.rfl)) ?_
          rw [hSlotIVal, hSlotNewVal]
          have hSI : BucketSlotOwn (bucketSlotAddr ctrl i) (.full k v) =
              X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k) ∗
              X86.ptsTo (bucketSlotAddr ctrl i + 8#64) .full (AsmCore.leBytes64 v) := by
            dsimp only [BucketSlotOwn]; rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]; simp [AsmCore.leBytes64]
          have hSN : BucketSlotOwn (bucketSlotAddr ctrl newI) (.full k2 v2) =
              X86.ptsTo (bucketSlotAddr ctrl newI) .full (AsmCore.leBytes64 k2) ∗
              X86.ptsTo (bucketSlotAddr ctrl newI + 8#64) .full (AsmCore.leBytes64 v2) := by
            dsimp only [BucketSlotOwn]; rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]; simp [AsmCore.leBytes64]
          rw [hSI, hSN]
          prog_steps_block
          -- Reconstruct `TableBucketsOwn ctrl ((slots.set i (.full k2 v2)).set newI (.full k v))`!
          have hSI' : X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k2) ∗
              X86.ptsTo (bucketSlotAddr ctrl i + 8#64) .full (AsmCore.leBytes64 v2) =
              BucketSlotOwn (bucketSlotAddr ctrl i) (.full k2 v2) := by
            dsimp only [BucketSlotOwn]; rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]; simp [AsmCore.leBytes64]
          have hSN' : X86.ptsTo (bucketSlotAddr ctrl newI) .full (AsmCore.leBytes64 k) ∗
              X86.ptsTo (bucketSlotAddr ctrl newI + 8#64) .full (AsmCore.leBytes64 v) =
              BucketSlotOwn (bucketSlotAddr ctrl newI) (.full k v) := by
            dsimp only [BucketSlotOwn]; rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]; simp [AsmCore.leBytes64]
          refine X86.Entails.trans (by sep_perm : _ ⊢
            (((∀ₛ (ei ej : Pure.BucketEntry),
                BucketSlotOwn (bucketSlotAddr ctrl i) ei -∗
                BucketSlotOwn (bucketSlotAddr ctrl newI) ej -∗
                TableBucketsOwn ctrl ((slots.set i ei).set newI ej)) ∗
              (X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k2) ∗
               X86.ptsTo (bucketSlotAddr ctrl i + 8#64) .full (AsmCore.leBytes64 v2))) ∗
             (X86.ptsTo (bucketSlotAddr ctrl newI) .full (AsmCore.leBytes64 k) ∗
              X86.ptsTo (bucketSlotAddr ctrl newI + 8#64) .full (AsmCore.leBytes64 v))) ∗
            (X86.ptsTo ctrl .full mbs1 ∗ F)) ?_
          rw [hSI', hSN']
          refine X86.Entails.trans (X86.sepConj_mono
            (X86.sepConj_mono (X86.sepConj_mono (X86.sepForall_elim _ (.full k2 v2)) X86.Entails.rfl) X86.Entails.rfl)
            X86.Entails.rfl) ?_
          refine X86.Entails.trans (X86.sepConj_mono
            (X86.sepConj_mono (X86.sepConj_mono (X86.sepForall_elim _ (.full k v)) X86.Entails.rfl) X86.Entails.rfl)
            X86.Entails.rfl) ?_
          refine X86.Entails.trans (X86.sepConj_mono
            (X86.sepConj_mono (X86.sepImp_mp _ _) X86.Entails.rfl) X86.Entails.rfl) ?_
          refine X86.Entails.trans (X86.sepConj_mono (X86.sepImp_mp _ _) X86.Entails.rfl) ?_
          have hDelStill : ctrl1[i]? = some Pure.TAG_DELETED := by
            dsimp only [ctrl1]; rw [List.getElem?_set_ne hNewNeI]; exact hDel
          exact ih ctrl1 ((slots.set i (.full k2 v2)).set newI (.full k v)) (by dsimp only [ctrl1]; omega) hInvSwap hDelStill
    -- Step Block 31: read `k` from `slotI`, compute `fxHash k`, `pos0`, load 16B at `ctrl + pos0`, `pmovmskb`!
    refine X86.Entails.trans (X86.sepConj_mono (tableBucketsOwn_focus_ro ctrl slots (idx := i) (hSLen ▸ hiLt)) X86.Entails.rfl) ?_
    have hSlotIRo : BucketSlotOwn (bucketSlotAddr ctrl i) (.full k v) =
        X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k) ∗
        X86.ptsTo (bucketSlotAddr ctrl i + 8#64) .full (AsmCore.leBytes64 v) := by
      dsimp only [BucketSlotOwn]; rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]; simp [AsmCore.leBytes64]
    have hSlotIEq : slots[i]'(hSLen ▸ hiLt) = Pure.BucketEntry.full k v := hSlotIVal
    rw [hSlotIEq]
    refine X86.Entails.trans (X86.sepConj_mono (X86.sepConj_mono (by rw [hSlotIRo]; exact X86.Entails.rfl) X86.Entails.rfl) X86.Entails.rfl) ?_
    wp_erased_enter_l2
    repeat' wp_erased_pure
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k) ∗ _) ?_
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w64)
      (base := bucketSlotAddr ctrl i) (idx := 0) (bs := AsmCore.leBytes64 k)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, Val.as64, sub_shl4_sub16_eq_slotAddr, BitVec.add_zero])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    have hDropTake8 : ((AsmCore.leBytes64 k).drop 0).take 8 = AsmCore.leBytes64 k := by
      simp [AsmCore.leBytes64]
    have hDecK : Val.decodeLE .w64 (AsmCore.leBytes64 k) = .int .w64 k := by
      simp [Val.decodeLE]
    simp only [MemW.bytes, hDropTake8, hDecK]
    change (X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k) ∗ _) ⊢ _
    -- Re-close `TableBucketsOwn ctrl slots` immediately!
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ((BucketSlotOwn (bucketSlotAddr ctrl i) (.full k v) -∗ TableBucketsOwn ctrl slots) ∗
        (X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k) ∗
         X86.ptsTo (bucketSlotAddr ctrl i + 8#64) .full (AsmCore.leBytes64 v))) ∗
      (X86.ptsTo ctrl .full mbs ∗ F)) ?_
    rw [← hSlotIRo]
    refine X86.Entails.trans (X86.sepConj_mono (X86.sepImp_mp _ _) X86.Entails.rfl) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo ctrl .full mbs ∗ (TableBucketsOwn ctrl slots ∗ F)) ?_
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
      (base := ctrl) (idx := pos0) (bs := mbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, evalCorePureOp, Val.asInt, Val.as64, ↓reduceDIte,
            Bool.false_eq_true, ↓reduceIte, evalBinOp, W.bits,
            show (32#8 : BitVec 8).toNat = 32 from rfl,
            
            show (32#64 : BitVec 64).toNat % 64 = 32 from rfl,
            hFxHashCalc, hPos0Bv])
      (by simp only [MemW.bytes, hMbsLen]; omega) ?_
    have hDec31 : Val.decodeLE .w128 ((mbs.drop pos0).take 16) =
        .v128 (AsmCore.word128OfBytesLE ((mbs.drop pos0).take 16) 0) := rfl
    simp only [MemW.bytes]
    rw [hDec31]
    suffices hGen31 : ∀ (pm31 : BitVec 64),
        pm31 = _root_.X86.computePmovmskbAux (AsmCore.word128OfBytesLE ((mbs.drop pos0).take 16) 0) 16 0#64 →
        X86.ptsTo ctrl .full mbs ∗ (TableBucketsOwn ctrl slots ∗ F) ⊢ _ by
      exact hGen31 _ rfl
    intro pm31 hPm31Eq
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 (AsmCore.word128OfBytesLE ((mbs.drop pos0).take 16) 0)]) (out := .int .w64 pm31)
      rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hPm31Eq.symm)) ?_
    have hSlice31Len : ((mbs.drop pos0).take 16).length = 16 := by
      simp only [List.length_take, List.length_drop, hMbsLen]; exact Nat.min_eq_left (by omega)
    have hPm31Lt : pm31.toNat < 2 ^ 16 := by rw [hPm31Eq]; exact pmovmskb_lt_65536 _
    clear hDec31 hDecK
    change (X86.ptsTo ctrl .full mbs ∗ (TableBucketsOwn ctrl slots ∗ F)) ⊢ _
    prog_steps_block
    wp_erased_term
    simp only [evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.asInt, ↓reduceDIte, BitVec.and_self,
      Bool.false_eq_true, ↓reduceIte, evalBinOp, W.bits,
      show (32#8 : BitVec 8).toNat = 32 from rfl,
      show (32#64 : BitVec 64).toNat % 64 = 32 from rfl,
      hFxHashCalc]
    by_cases hStep0 : targetStep = 0
    · subst hStep0
      rcases hHasTarget with ⟨lT, hlT16, hSpecT⟩
      have hPmBitT : pm31.getLsbD lT = true := by
        have hG := matchEmptyOrDeletedMask16_getLsbD hSlice31Len (i := lT) (by omega)
        rw [← hPm31Eq] at hG
        simp only [hlT16, ↓reduceDIte] at hG
        have hEl := mirrorCtrlBytes16_raw_slice16_getElem hbOld (pos := pos0) (lane := lT) (by omega) hlT16
        simp only [hCLen] at hEl
        rw [hG, hEl]; exact hSpecT
      have hPmNe0 : pm31 ≠ 0#64 := fun h0 => by rw [h0, BitVec.getLsbD_zero] at hPmBitT; cases hPmBitT
      have hCondF : (pm31.truncate 32 == 0#32) = false := by
        rw [beq_eq_false_iff_ne]; intro h0; apply hPmNe0; apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_setWidth, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : pm31.toNat < 2 ^ 32)] at this
        exact this
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
      have hEqPos : Pure.fxHash k &&& BitVec.ofNat 64 (2 ^ kOld - 1) =
          BitVec.ofNat 64 (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) 0) := hPos0Bv
      simpa only [← hEqPos] using
        rrInPlaceBlk32_to_33_ok hkOld2 hkOld30 hCtrlAlign0 hCLen hTargetLt hNoSpecBefore hHasSpec0
          hPm31Eq hPmNe0 hCont33
    · -- `0 < targetStep`: `pm31 = 0` -> Block 36 -> Block 37 (`rrInPlaceProbeLoop_ok`)!
      have hPmEq0 : pm31 = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        rw [BitVec.getLsbD_zero]
        have hG := matchEmptyOrDeletedMask16_getLsbD hSlice31Len (i := j) hj
        rw [← hPm31Eq] at hG
        rw [hG]
        split
        · rename_i hj16
          have hEl := mirrorCtrlBytes16_raw_slice16_getElem hbOld (pos := pos0) (lane := j) (by omega) hj16
          simp only [hCLen] at hEl
          rw [hEl]
          have hNS : rawGroupLaneByte16 ctrlBytes pos0 j ≠ Pure.TAG_EMPTY ∧
              rawGroupLaneByte16 ctrlBytes pos0 j ≠ Pure.TAG_DELETED := hNoSpecBefore 0 (by omega) j hj16
          cases hb7 : (rawGroupLaneByte16 ctrlBytes pos0 j).getLsbD 7
          · rfl
          · exfalso
            unfold rawGroupLaneByte16 at hb7 hNS
            simp only [hCLen] at hb7 hNS
            split at hb7
            · rename_i hPad; simp only [hPad] at hNS; exact hNS.1 rfl
            · rename_i hNotPad
              simp only [hNotPad, ↓reduceIte] at hNS
              have hModLt : (pos0 + j) % 2 ^ kOld < 2 ^ kOld := Nat.mod_lt _ hPosB
              simp only [List.getElem?_eq_getElem (by omega : (pos0 + j) % 2 ^ kOld < ctrlBytes.length),
                Option.getD_some] at hb7 hNS
              rcases hSpecOnly ((pos0 + j) % 2 ^ kOld) hModLt hb7 with hE | hD
              · exact hNS.1 hE
              · exact hNS.2 hD
        · rfl
      have hCondT : (pm31.truncate 32 == 0#32) = true := by rw [hPmEq0]; rfl
      simp only [hCondT, ↓reduceIte]
      -- Block 36 -> Block 37
      prog_steps_block
      have hEqPos : Pure.fxHash k &&& BitVec.ofNat 64 (2 ^ kOld - 1) =
          BitVec.ofNat 64 (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) 0) := hPos0Bv
      have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 ((0 + 1) * 16) := rfl
      simpa only [← hEqPos, ← h16] using
        rrInPlaceProbeLoop_ok hkOld2 hkOld30 hCtrlAlign0 hCLen hTargetLt hNoSpecBefore hHasTarget hHasSpec0 hSpecOnly
          hCont33 targetStep 0 (by omega) (by omega)

/-- Path A outer bucket scan loop (Blocks `42 -> 41/43 -> 31..44 -> 41 -> 45 -> 46 -> 47`). -/
private theorem rrInPlaceBlk42_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {mapPtr : BitVec 64} {hOld : RawMapHdr}
    {oldEntries : List Pure.BucketEntry} {m : CliMap}
    {netBudget liveUsed kOld : Nat} {sc : Bool}
    (hMapNe : mapPtr ≠ 0#64) (hMapAlign : mapPtr.toNat % 8 = 0)
    (hMapBound : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (hOldLen : oldEntries.length = 2 ^ kOld)
    (hNotResize : reserveRehashWillResize oldEntries = false)
    (hNextEq : reserveRehashNextBuckets oldEntries = 2 ^ kOld)
    (hItemsEq : hOld.items.toNat = m.length)
    (hItemsLtCap : m.length < fullCapacity (2 ^ kOld))
    (hCtrlAlign0 : (hOld.ctrl &&& 15#64) = 0#64)
    (hMaskEq : hOld.bucketMask = BitVec.ofNat 64 (2 ^ kOld - 1))
    (hBaseNe : hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld) ≠ 0#64)
    (hBaseAlign : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat % 16 = 0)
    (hCtrlNat : hOld.ctrl.toNat = (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + 16 * 2 ^ kOld)
    (hBaseVa : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hBase64 : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ 2 ^ 64) :
    let Post := (reserveRehashOneV4Spec M mapPtr oldEntries m netBudget liveUsed sc).post
      [.int .w64 mapPtr, .int .w64 1#64, .int .w64 0#64, .int .w64 1#64, .int .w64 0#64, .int .w64 0#64]
    let PostB : List Val → X86.SepProp := fun rets => |==> (X86.ptsToUninit (ab 0) 24 ∗ Post rets)
    ∀ (rem i : Nat) (ctrlBytes : List (BitVec 8)) (slots : List Pure.BucketEntry),
      i < 2 ^ kOld → 2 ^ kOld - i = rem →
      RehashInPlaceInv16 kOld i ctrlBytes slots m →
      X86.ptsToUninit (ab 0) 24 ∗
      rawMapHdrOwn mapPtr .full hOld ∗
      M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
      TableBucketsOwn hOld.ctrl slots ∗
      X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes) ∗
      M.Pool netBudget liveUsed 1 sc ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 42
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 mapPtr, .int .w64 hOld.items,
           .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 (BitVec.ofNat 64 (fullCapacity (2 ^ kOld))), .int .w64 hOld.ctrl] := by
  intro Post PostB rem
  induction rem with
  | zero => intro i _ _ hi hrem; omega
  | succ rem' ih =>
    intro i ctrlBytes slots hiLt hrem hInv
    have hPosB : 0 < 2 ^ kOld := Nat.pow_pos (by omega)
    have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
    have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hCLen : ctrlBytes.length = 2 ^ kOld := hInv.2.2.2.1
    have hbOld : ctrlBytes.length = 4 ∨ ctrlBytes.length = 8 ∨ 16 ≤ ctrlBytes.length := by
      rw [hCLen]; exact pow2_ge_four_cases hkOld2
    let mbs := mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes
    have hMbsLen : mbs.length = 2 ^ kOld + 16 := by
      simpa [mbs, hCLen] using mirrorCtrlBytes16_length rfl hbOld
    let F42 : X86.SepProp :=
      X86.ptsToUninit (ab 0) 24 ∗
      rawMapHdrOwn mapPtr .full hOld ∗
      M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
      M.Pool netBudget liveUsed 1 sc
    -- Build Block 41 continuation: if `i == 2^kOld - 1` -> Block 45, else `i + 1` -> `ih`!
    have hCont41 : ∀ (ctrlBytes' : List (BitVec 8)) (slots' : List Pure.BucketEntry),
        RehashInPlaceInv16 kOld (i + 1) ctrlBytes' slots' m →
        TableBucketsOwn hOld.ctrl slots' ∗
        X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes') ∗ F42 ⊢
          wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 41
            [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 mapPtr, .int .w64 hOld.items,
             .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
             .int .w64 (BitVec.ofNat 64 (fullCapacity (2 ^ kOld))), .int .w64 hOld.ctrl] := by
      intro ctrlBytes' slots' hInv'
      prog_steps_block
      by_cases hLast : i + 1 = 2 ^ kOld
      · have hEqMask : (BitVec.ofNat 64 i == BitVec.ofNat 64 (2 ^ kOld - 1)) = true := by
          have : i = 2 ^ kOld - 1 := by omega
          subst this; exact beq_self_eq_true _
        simp only [hEqMask, ↓reduceIte]
        rw [hLast] at hInv'
        refine X86.Entails.trans (by dsimp only [F42]; sep_perm : _ ⊢
          X86.ptsToUninit (ab 0) 24 ∗
          rawMapHdrOwn mapPtr .full hOld ∗
          M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
          TableBucketsOwn hOld.ctrl slots' ∗
          X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes') ∗
          M.Pool netBudget liveUsed 1 sc) ?_
        exact rrInPlaceBlk45_ok hMapNe hMapAlign hMapBound hkOld2 hkOld30 hOldLen hNotResize hNextEq
          hItemsEq hItemsLtCap hMaskEq hBaseNe hBaseAlign hCtrlNat hBaseVa hBase64 hInv'
      · have hNeMask : (BitVec.ofNat 64 i == BitVec.ofNat 64 (2 ^ kOld - 1)) = false := by
          rw [beq_eq_false_iff_ne]; intro hEq
          have := congrArg BitVec.toNat hEq
          simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 2 ^ kOld - 1 < 2 ^ 64)] at this
          omega
        have hAdd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [← BitVec.ofNat_add]
        simp only [hNeMask, Bool.false_eq_true, ↓reduceIte, hAdd1]
        refine X86.Entails.trans (by dsimp only [F42]; sep_perm : _ ⊢
          X86.ptsToUninit (ab 0) 24 ∗
          rawMapHdrOwn mapPtr .full hOld ∗
          M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
          TableBucketsOwn hOld.ctrl slots' ∗
          X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes') ∗
          M.Pool netBudget liveUsed 1 sc) ?_
        exact ih (i + 1) ctrlBytes' slots' (by omega) (by omega) hInv'
    -- Step Block 42: load `ctrlBytes[i]`, check `!(BitVec.ssubOverflow 0#8 ctrlBytes[i])`!
    refine X86.Entails.trans (by dsimp only [F42]; sep_perm : _ ⊢
      X86.ptsTo hOld.ctrl .full mbs ∗ (TableBucketsOwn hOld.ctrl slots ∗ F42)) ?_
    wp_erased_enter_l2
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w8)
      (base := hOld.ctrl) (idx := i) (bs := mbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, Val.as64])
      (by simp only [MemW.bytes, hMbsLen]; omega) ?_
    have hSliceI : (mbs.drop i).take 1 = [ctrlBytes[i]'(by omega)] := by
      rw [list_take_one_drop mbs (by omega)]
      congr 1
      have hM := mirrorCtrlBytes16_raw_getElem hbOld (by omega : i < ctrlBytes.length) (by omega : 0 < 16)
      simp only [hCLen, Nat.add_zero] at hM
      rw [hM]; unfold rawGroupLaneByte16
      simp only [hCLen, Nat.add_zero, show ¬(2 ^ kOld < 16 ∧ 2 ^ kOld ≤ i ∧ i < 16) by omega,
        ↓reduceIte, Nat.mod_eq_of_lt hiLt, List.getElem?_eq_getElem (by omega : i < ctrlBytes.length),
        Option.getD_some]
    have hDecI : Val.decodeLE .w8 ((mbs.drop i).take 1) = .int .w8 (ctrlBytes[i]'(by omega)) := by
      rw [hSliceI]; rfl
    simp only [MemW.bytes]
    rw [hDecI]
    change (X86.ptsTo hOld.ctrl .full mbs ∗ (TableBucketsOwn hOld.ctrl slots ∗ F42)) ⊢ _
    prog_steps_block
    wp_erased_term
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, W.bits,
      show (0#64 : BitVec 64).truncate 8 = 0#8 from rfl,
      evalOvfPred, ssubOverflow_zero_eight]
    by_cases hIsDel : ctrlBytes[i]'(by omega) = Pure.TAG_DELETED
    · -- `ctrlBytes[i] = TAG_DELETED` -> Block 43 -> Block 31 (`rrInPlaceBlk31_ok`)!
      simp only [hIsDel, beq_self_eq_true, ↓reduceIte]
      have hDelOpt : ctrlBytes[i]? = some Pure.TAG_DELETED := by
        rw [List.getElem?_eq_getElem (by omega : i < ctrlBytes.length), hIsDel]
      prog_steps_block
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte,
        W.bits,
        
        BitVec.add_comm _ hOld.ctrl, not_shl4_eq_slotAddr]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        TableBucketsOwn hOld.ctrl slots ∗ X86.ptsTo hOld.ctrl .full mbs ∗ F42) ?_
      exact rrInPlaceBlk31_ok hkOld2 hkOld30 hCtrlAlign0 hiLt hCont41 (unplacedCount16 ctrlBytes)
        ctrlBytes slots rfl hInv hDelOpt
    · -- `ctrlBytes[i] ≠ TAG_DELETED` -> Block 41 directly (`rehashInPlaceInv16_skip`)!
      have hBeqF : (ctrlBytes[i]'(by omega) == Pure.TAG_DELETED) = false := by
        rw [beq_eq_false_iff_ne]; exact hIsDel
      simp only [hBeqF, Bool.false_eq_true, ↓reduceIte]
      have hNotDelOpt : ctrlBytes[i]? ≠ some Pure.TAG_DELETED := by
        rw [List.getElem?_eq_getElem (by omega : i < ctrlBytes.length)]
        intro h; exact hIsDel (Option.some.inj h)
      have hInvSkip := rehashInPlaceInv16_skip hInv hiLt hNotDelOpt
      refine X86.Entails.trans (by sep_perm : _ ⊢
        TableBucketsOwn hOld.ctrl slots ∗ X86.ptsTo hOld.ctrl .full mbs ∗ F42) ?_
      exact hCont41 ctrlBytes slots hInvSkip

/-! ## 5. Path A Control-Byte Conversion (`pcmpgtb` + `por` + `memmove`) & Entry (`reserveRehash_fnSpecAt`) -/

private theorem cst16_off0_word128 :
    AsmCore.word128OfBytesLE cst16_off0Atom.bytes 0 = broadcastByte16 Pure.TAG_DELETED := by
  decide

private theorem cst16_off0_len : cst16_off0Atom.bytes.length = 16 := rfl

private theorem list_replace_slice_conv16 (bs : List (BitVec 8)) (off : Nat) (hBnd : off + 16 ≤ bs.length) :
    (bs.take off).map convertSpecialCtrlByte ++
      ((bs.drop off).take 16).map convertSpecialCtrlByte ++
      bs.drop (off + 16) =
    (bs.take (off + 16)).map convertSpecialCtrlByte ++ bs.drop (off + 16) := by
  rw [← List.map_append]
  congr 2
  have hTakeSplit : bs.take (off + 16) = bs.take off ++ (bs.drop off).take 16 := by
    apply List.ext_getElem (by simp; omega)
    intro j h1 h2
    simp only [List.getElem_take, List.getElem_append, List.length_take, Nat.min_eq_left (by omega : off ≤ bs.length)]
    by_cases hj : j < off
    · simp [hj]
    · simp only [hj, ↓reduceDIte, List.getElem_drop]
      congr 1; omega
  exact hTakeSplit.symm

/-- Path A Block 30: disjoint `memmove` mirroring converted control bytes into the trailing mirror
    region, followed by entering the relocation scan loop `rrInPlaceBlk42_ok` at `i = 0`. -/
private theorem rrInPlaceBlk30_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {mapPtr rcxV rcx32 : BitVec 64} {hOld : RawMapHdr}
    {oldEntries : List Pure.BucketEntry} {m : CliMap}
    {netBudget liveUsed kOld : Nat} {sc : Bool}
    (hMemmoveCall : ∀ dst src dstOld srcBs, envCtx.calls 6 ccSysv6 (memmoveDisjointV4Spec dst src dstOld srcBs))
    (hMapNe : mapPtr ≠ 0#64) (hMapAlign : mapPtr.toNat % 8 = 0)
    (hMapBound : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (hOldLen : oldEntries.length = 2 ^ kOld)
    (hOldInv : SwissTableInv16 oldEntries hOld.growthLeft.toNat hOld.items.toNat)
    (hOldRef : Pure.RefinesAssocMap oldEntries m)
    (hNotResize : reserveRehashWillResize oldEntries = false)
    (hNextEq : reserveRehashNextBuckets oldEntries = 2 ^ kOld)
    (hItemsEq : hOld.items.toNat = m.length)
    (hItemsLtCap : m.length < fullCapacity (2 ^ kOld))
    (hCtrlAlign0 : (hOld.ctrl &&& 15#64) = 0#64)
    (hMaskEq : hOld.bucketMask = BitVec.ofNat 64 (2 ^ kOld - 1))
    (hBaseNe : hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld) ≠ 0#64)
    (hBaseAlign : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat % 16 = 0)
    (hCtrlNat : hOld.ctrl.toNat = (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + 16 * 2 ^ kOld)
    (hBaseVa : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hBase64 : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ 2 ^ 64) :
    let Post := (reserveRehashOneV4Spec M mapPtr oldEntries m netBudget liveUsed sc).post
      [.int .w64 mapPtr, .int .w64 1#64, .int .w64 0#64, .int .w64 1#64, .int .w64 0#64, .int .w64 0#64]
    let PostB : List Val → X86.SepProp := fun rets => |==> (X86.ptsToUninit (ab 0) 24 ∗ Post rets)
    let origMbs := mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)
    let prefLen := max (2 ^ kOld) 16
    let convMbs := (origMbs.take prefLen).map convertSpecialCtrlByte ++ origMbs.drop prefLen
    X86.ptsToUninit (ab 0) 24 ∗
    rawMapHdrOwn mapPtr .full hOld ∗
    M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
    TableBucketsOwn hOld.ctrl oldEntries ∗
    X86.ptsTo hOld.ctrl .full convMbs ∗
    M.Pool netBudget liveUsed 1 sc ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 30
        [.int .w64 rcxV, .int .w64 mapPtr, .int .w64 hOld.items,
         .int .w64 (BitVec.ofNat 64 (2 ^ kOld)), .int .w64 rcx32,
         .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
         .int .w64 (BitVec.ofNat 64 (fullCapacity (2 ^ kOld))), .int .w64 hOld.ctrl] := by
  intro Post PostB origMbs prefLen convMbs
  have hPosB : 0 < 2 ^ kOld := Nat.pow_pos (by omega)
  have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
  have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hPrimLen : (oldEntries.map Pure.BucketEntry.ctrlByte).length = 2 ^ kOld := by simp [hOldLen]
  have hbOld : (oldEntries.map Pure.BucketEntry.ctrlByte).length = 4 ∨
      (oldEntries.map Pure.BucketEntry.ctrlByte).length = 8 ∨
      16 ≤ (oldEntries.map Pure.BucketEntry.ctrlByte).length := by
    rw [hPrimLen]; exact pow2_ge_four_cases hkOld2
  have hOrigLen : origMbs.length = 2 ^ kOld + 16 := by
    simpa [origMbs, hPrimLen] using mirrorCtrlBytes16_length rfl hbOld
  let copyLen := min (2 ^ kOld) 16
  have hSumLen : prefLen + copyLen = 2 ^ kOld + 16 := by dsimp only [prefLen, copyLen]; omega
  let convPrefix := (origMbs.take prefLen).map convertSpecialCtrlByte
  have hConvPrefLen : convPrefix.length = prefLen := by
    simp only [convPrefix, List.length_map, List.length_take, hOrigLen]; exact Nat.min_eq_left (by omega)
  let tailOld := origMbs.drop prefLen
  have hTailLen : tailOld.length = copyLen := by
    simp only [tailOld, List.length_drop, hOrigLen]; omega
  have hCopyLePref : copyLen ≤ prefLen := by dsimp only [prefLen, copyLen]; omega
  -- Split `convMbs` into `srcBs (copyLen)` ++ `midBs (prefLen - copyLen)` ++ `tailOld (copyLen)`!
  let srcBs := convPrefix.take copyLen
  let midBs := convPrefix.drop copyLen
  have hSrcLen : srcBs.length = copyLen := by
    simp only [srcBs, List.length_take, hConvPrefLen]; exact Nat.min_eq_left hCopyLePref
  have hMidLen : midBs.length = prefLen - copyLen := by
    simp only [midBs, List.length_drop, hConvPrefLen]
  have hConvSplit : convMbs = srcBs ++ midBs ++ tailOld := by
    change convPrefix ++ tailOld = convPrefix.take copyLen ++ convPrefix.drop copyLen ++ tailOld
    rw [List.take_append_drop]
  have hPtsSplit : X86.ptsTo hOld.ctrl .full convMbs =
      (X86.ptsTo hOld.ctrl .full srcBs ∗
       X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 copyLen) .full midBs ∗
       X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 prefLen) .full tailOld) := by
    rw [hConvSplit, List.append_assoc,
      X86.ptsTo_append (by simp only [List.length_append, hSrcLen, hMidLen, hTailLen]; omega),
      X86.ptsTo_append (by simp only [hMidLen, hTailLen]; omega),
      hSrcLen, hMidLen, BitVec.add_assoc, ← BitVec.ofNat_add,
      show copyLen + (prefLen - copyLen) = prefLen by omega]
  have hPtsJoin :
      (X86.ptsTo hOld.ctrl .full srcBs ∗
       X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 copyLen) .full midBs ∗
       X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 prefLen) .full srcBs) =
      X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ((oldEntries.map Pure.BucketEntry.ctrlByte).map convertSpecialCtrlByte)) := by
    have hEq := convertSpecial16_mirror_eq hkOld2 hPrimLen
    dsimp only at hEq
    rw [← hEq]
    change (X86.ptsTo hOld.ctrl .full srcBs ∗
       X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 copyLen) .full midBs ∗
       X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 prefLen) .full srcBs) =
      X86.ptsTo hOld.ctrl .full (convPrefix ++ srcBs)
    have hPrefSplit : convPrefix = srcBs ++ midBs := (List.take_append_drop copyLen convPrefix).symm
    rw [hPrefSplit, List.append_assoc,
      X86.ptsTo_append (by simp only [List.length_append, hSrcLen, hMidLen]; omega),
      X86.ptsTo_append (by simp only [hMidLen, hSrcLen]; omega),
      hSrcLen, hMidLen, BitVec.add_assoc, ← BitVec.ofNat_add,
      show copyLen + (prefLen - copyLen) = prefLen by omega]
  have hSelCopyBv :
      (if (BitVec.ofNat 64 (2 ^ kOld)).ult 16#64 = true then
        BitVec.ofNat 64 (2 ^ kOld) else 16#64) =
      BitVec.ofNat 64 copyLen := by
    have hUlt : BitVec.ult (BitVec.ofNat 64 (2 ^ kOld)) 16#64 = decide (2 ^ kOld < 16) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ kOld < 2 ^ 64),
        show (16#64 : BitVec 64).toNat = 16 from rfl]
    rw [hUlt]
    rcases pow2_ge_four_cases hkOld2 with h4 | h8 | h16
    · simp [copyLen, h4]
    · simp [copyLen, h8]
    · simp [copyLen, show ¬(2 ^ kOld < 16) by omega, Nat.min_eq_right h16]
  have hSelPrefBv :
      (if evalCmpPred (L2.cmpPredInvert CmpPred.ult) W.w64 (BitVec.ofNat 64 (2 ^ kOld)) 17#64 = true then
        BitVec.ofNat 64 (2 ^ kOld) else 16#64) =
      BitVec.ofNat 64 prefLen := by
    simp only [L2.cmpPredInvert, evalCmpPred, W.bits]
    have hUge : BitVec.ule 17#64 (BitVec.ofNat 64 (2 ^ kOld)) = decide (17 ≤ 2 ^ kOld) := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ kOld < 2 ^ 64),
        show (17#64 : BitVec 64).toNat = 17 from rfl]
    simp only [hUge, decide_eq_true_eq]
    rcases pow2_ge_four_cases hkOld2 with h4 | h8 | h16
    · simp [prefLen, h4]
    · simp [prefLen, h8]
    · by_cases hEq16 : 2 ^ kOld = 16
      · simp [prefLen, hEq16]
      · have hGe17 : 17 ≤ 2 ^ kOld := by omega
        simp [prefLen, hGe17, Nat.max_eq_left h16]
  rw [hPtsSplit]
  -- Step Block 30 up to `.call 6` (`memmove(ctrl + prefLen, ctrl, copyLen)`)!
  prog_steps_block
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (spec := memmoveDisjointV4Spec (hOld.ctrl + BitVec.ofNat 64 prefLen) hOld.ctrl tailOld srcBs)
    (F := X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 copyLen) .full midBs ∗
          X86.ptsToUninit (ab 0) 24 ∗
          rawMapHdrOwn mapPtr .full hOld ∗
          M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
          TableBucketsOwn hOld.ctrl oldEntries ∗
          M.Pool netBudget liveUsed 1 sc)
    (hMemmoveCall _ _ _ _) ?_ ?_
  · dsimp only [memmoveDisjointV4Spec, envGetList, List.map, envGet, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      evalCorePureOp, argAt, Val.asInt, Val.as64, ↓reduceDIte,
      L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil]
    rw [hSelCopyBv, hSelPrefBv]
    have hCopyToNat : (BitVec.ofNat 64 copyLen).toNat = copyLen := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : copyLen < 2 ^ 64)]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 prefLen) .full tailOld ∗ X86.ptsTo hOld.ctrl .full srcBs) ∗ _) ?_
    refine X86.sepConj_mono ?_ (by sep_perm)
    exact X86.pure_sepConj_intro_left
      ⟨BitVec.add_comm (BitVec.ofNat 64 prefLen) hOld.ctrl, rfl, by rw [hCopyToNat, hSrcLen], by rw [hTailLen, hSrcLen]⟩
      X86.Entails.rfl
  · intro rets
    dsimp only [memmoveDisjointV4Spec]
    change ((⌜rets = [.int .w64 (hOld.ctrl + BitVec.ofNat 64 prefLen)]⌝ ∗
      X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 prefLen) .full srcBs ∗
      X86.ptsTo hOld.ctrl .full srcBs) ∗ _) ⊢ _
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜rets = [.int .w64 (hOld.ctrl + BitVec.ofNat 64 prefLen)]⌝ ∗
       (X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 prefLen) .full srcBs ∗
        X86.ptsTo hOld.ctrl .full srcBs ∗
        X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 copyLen) .full midBs ∗
        X86.ptsToUninit (ab 0) 24 ∗
        rawMapHdrOwn mapPtr .full hOld ∗
        M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
        TableBucketsOwn hOld.ctrl oldEntries ∗
        M.Pool netBudget liveUsed 1 sc))) ?_
    refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ((X86.ptsTo hOld.ctrl .full srcBs ∗
        X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 copyLen) .full midBs ∗
        X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 prefLen) .full srcBs) ∗
       (X86.ptsToUninit (ab 0) 24 ∗
        rawMapHdrOwn mapPtr .full hOld ∗
        M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
        TableBucketsOwn hOld.ctrl oldEntries ∗
        M.Pool netBudget liveUsed 1 sc))) ?_
    rw [hPtsJoin]
    prog_steps_block 1; prog_term
    have hInvInit := rehashInPlaceInv16_init hOldInv hOldRef hkOld2 hkOld30 hOldLen
    refine X86.Entails.trans (by sep_perm : _ ⊢
      TableBucketsOwn hOld.ctrl oldEntries ∗
      (X86.ptsToUninit (ab 0) 24 ∗
       rawMapHdrOwn mapPtr .full hOld ∗
       M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
       X86.ptsTo hOld.ctrl .full
         (mirrorCtrlBytes16 (2 ^ kOld) ((oldEntries.map Pure.BucketEntry.ctrlByte).map convertSpecialCtrlByte)) ∗
       M.Pool netBudget liveUsed 1 sc)) ?_
    refine X86.Entails.trans (X86.sepConj_mono (tableBucketsOwn_stripDeleted hOld.ctrl oldEntries) X86.Entails.rfl) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      X86.ptsToUninit (ab 0) 24 ∗
      rawMapHdrOwn mapPtr .full hOld ∗
      M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
      TableBucketsOwn hOld.ctrl (oldEntries.map stripDeletedSlot) ∗
      X86.ptsTo hOld.ctrl .full
        (mirrorCtrlBytes16 (2 ^ kOld) ((oldEntries.map Pure.BucketEntry.ctrlByte).map convertSpecialCtrlByte)) ∗
      M.Pool netBudget liveUsed 1 sc) ?_
    exact rrInPlaceBlk42_ok hMapNe hMapAlign hMapBound hkOld2 hkOld30 hOldLen hNotResize hNextEq
      hItemsEq hItemsLtCap hCtrlAlign0 hMaskEq hBaseNe hBaseAlign hCtrlNat hBaseVa hBase64
      (2 ^ kOld) 0 ((oldEntries.map Pure.BucketEntry.ctrlByte).map convertSpecialCtrlByte)
      (oldEntries.map stripDeletedSlot) hPosB (by omega) hInvInit

/-- Path A Block 27 2×-unrolled 32-byte SSE2 conversion loop for `kOld ≥ 5` (`2^kOld ≥ 32`),
    followed by Block 28 (`nGroups &&& 1 == 0`, always true) and Block 30 (`rrInPlaceBlk30_ok`). -/
private theorem rrInPlaceBlk27Loop_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {ctrl mapPtr itemsV rcx32 fullCap : BitVec 64}
    {origMbs : List (BitVec 8)} {kOld : Nat}
    (hkOld5 : 5 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (hCtrlAlign0 : (ctrl &&& 15#64) = 0#64)
    (hOrigLen : origMbs.length = 2 ^ kOld + 16)
    (hCont30 : ∀ rcxV,
      X86.ptsTo ctrl .full ((origMbs.take (2 ^ kOld)).map convertSpecialCtrlByte ++ origMbs.drop (2 ^ kOld)) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 30
          [.int .w64 rcxV, .int .w64 mapPtr, .int .w64 itemsV,
           .int .w64 (BitVec.ofNat 64 (2 ^ kOld)), .int .w64 rcx32,
           .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)), .int .w64 fullCap, .int .w64 ctrl]) :
    ∀ (remPairs donePairs : Nat),
      0 < remPairs →
      32 * (donePairs + remPairs) = 2 ^ kOld →
      X86.ptsTo ctrl .full ((origMbs.take (32 * donePairs)).map convertSpecialCtrlByte ++ origMbs.drop (32 * donePairs)) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 27
          [.int .w64 (BitVec.ofNat 64 (2 ^ (kOld - 4))),
           .int .w64 (BitVec.ofNat 64 (32 * donePairs)),
           .int .w64 (BitVec.ofNat 64 (2 * remPairs)),
           .int .w64 mapPtr, .int .w64 itemsV,
           .int .w64 (BitVec.ofNat 64 (2 ^ kOld)), .int .w64 rcx32,
           .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)), .int .w64 fullCap,
           .int .w64 ctrl, .v128 (broadcastByte16 Pure.TAG_DELETED)] := by
  intro remPairs
  induction remPairs with
  | zero => intro _ hPos; omega
  | succ rem' ih =>
    intro donePairs _ hSum
    have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
    have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    let off := 32 * donePairs
    let curMbs := (origMbs.take off).map convertSpecialCtrlByte ++ origMbs.drop off
    have hCurLen : curMbs.length = 2 ^ kOld + 16 := by
      simp only [curMbs, List.length_append, List.length_map, List.length_take, List.length_drop, hOrigLen]
      omega
    have hAlignOff : (ctrl + BitVec.ofNat 64 off) &&& 15#64 = 0#64 := by
      have hOff16 : BitVec.ofNat 64 off &&& 15#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (15#64 : BitVec 64).toNat = 15 from rfl,
          Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.and_two_pow_sub_one_eq_mod _ 4]
        simp only [BitVec.toNat_zero]; omega
      have hAdd := congrArg BitVec.toNat (show (ctrl &&& 15#64) = 0#64 from hCtrlAlign0)
      have hOffM := congrArg BitVec.toNat hOff16
      rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 4,
        BitVec.toNat_zero] at hAdd hOffM
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 4,
        BitVec.toNat_add, BitVec.toNat_zero]
      have hMod : (ctrl.toNat + (BitVec.ofNat 64 off).toNat) % 2 ^ 64 % 16 =
          (ctrl.toNat + (BitVec.ofNat 64 off).toNat) % 16 := by
        have hDiv : 16 ∣ 2 ^ 64 := ⟨2 ^ 60, by rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]⟩
        exact Nat.mod_mod_of_dvd _ hDiv
      rw [hMod]; omega
    have hAlignOff16 : (ctrl + BitVec.ofNat 64 off + 16#64) &&& 15#64 = 0#64 := by
      have hA := congrArg BitVec.toNat hAlignOff
      rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 4,
        BitVec.toNat_zero] at hA
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 4,
        BitVec.toNat_add, BitVec.toNat_zero]
      have hDiv : 16 ∣ 2 ^ 64 := ⟨2 ^ 60, by rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]⟩
      rw [Nat.mod_mod_of_dvd _ hDiv, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega
    have hDropCur0 : curMbs.drop off = origMbs.drop off := by
      dsimp only [curMbs]
      rw [List.drop_append_of_le_length (by simp [hOrigLen]; omega)]
      simp
    let slice0 := (origMbs.drop off).take 16
    have hSlice0Len : slice0.length = 16 := by
      simp only [slice0, List.length_take, List.length_drop, hOrigLen]; exact Nat.min_eq_left (by omega)
    -- Step 1st 16B chunk (`[off, off + 16)`): assert align, load 128, pcmpgtb, por, assert align, store 128!
    have hAlignOff' : (ctrl + BitVec.ofNat 64 (32 * donePairs)) &&& 15#64 = 0#64 := hAlignOff
    have hAlignOff16' : (ctrl + BitVec.ofNat 64 (32 * donePairs) + 16#64) &&& 15#64 = 0#64 := hAlignOff16
    prog_steps_block 1
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            hAlignOff']; rfl) ?_
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
      (base := ctrl) (idx := off) (bs := curMbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64]; rfl)
      (by simp only [MemW.bytes, hCurLen]; dsimp only [off]; omega) ?_
    simp only [MemW.bytes, hDropCur0]
    have hDec0 : Val.decodeLE .w128 slice0 = .v128 (AsmCore.word128OfBytesLE slice0 0) := rfl
    change (X86.ptsTo ctrl .full curMbs ∗ F) ⊢ _
    rw [show Val.decodeLE .w128 ((origMbs.drop off).take 16) = .v128 (AsmCore.word128OfBytesLE slice0 0) from hDec0]
    let gt0 := _root_.X86.computePackedInt (.pcmpgt .b8) 0#128 (AsmCore.word128OfBytesLE slice0 0)
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 0#128, .v128 (AsmCore.word128OfBytesLE slice0 0)]) (out := .v128 gt0)
      rfl rfl (fun _ hr _ => hr) ?_
    let conv0 := gt0 ||| broadcastByte16 Pure.TAG_DELETED
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 gt0, .v128 (broadcastByte16 Pure.TAG_DELETED)]) (out := .v128 conv0)
      rfl rfl (fun _ hr _ => hr) ?_
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            hAlignOff']; rfl) ?_
    refine ProofLib.V4.Tactics.wpOps_store_slice_erased (A := x86V4Arch) (w := .w128)
      (base := ctrl) (idx := off) (bs := curMbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64]; rfl)
      (by simp only [MemW.bytes, hCurLen]; dsimp only [off]; omega) ?_
    have hEnc0 : Val.encodeLE .w128 (.v128 conv0) = slice0.map convertSpecialCtrlByte :=
      convertSpecial16_leBytes128 hSlice0Len
    have hTakeCur0 : curMbs.take off = (origMbs.take off).map convertSpecialCtrlByte := by
      dsimp only [curMbs]
      rw [List.take_left' (by simp [hOrigLen]; dsimp only [off]; omega)]
    have hDropCur16 : curMbs.drop (off + 16) = origMbs.drop (off + 16) := by
      dsimp only [curMbs]
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp only [List.length_map, List.length_take]; omega),
        List.nil_append, List.drop_drop]
      simp only [List.length_map, List.length_take, hOrigLen,
        Nat.min_eq_left (by dsimp only [off]; omega : off ≤ 2 ^ kOld + 16)]
      congr 1; omega
    simp only [MemW.bytes, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, hEnc0, hTakeCur0, hDropCur16]
    rw [list_replace_slice_conv16 origMbs off (by dsimp only [off]; omega)]
    -- Step `pxor v, v = 0#128`, then 2nd 16B chunk (`[off + 16, off + 32)`):
    let midMbs := (origMbs.take (off + 16)).map convertSpecialCtrlByte ++ origMbs.drop (off + 16)
    have hMidLen : midMbs.length = 2 ^ kOld + 16 := by
      simp only [midMbs, List.length_append, List.length_map, List.length_take, List.length_drop, hOrigLen]
      dsimp only [off]; omega
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 conv0, .v128 conv0]) (out := .v128 0#128)
      rfl rfl (fun _ hr _ => by
        simp only [x86V4Arch, x86V4ArchWith, x86IslandSpec, x86RawRel, rawPxor, argAt, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as128, BitVec.xor_self] at hr
        exact hr) ?_
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            hAlignOff16']; rfl) ?_
    have hOff16Bv : BitVec.ofNat 64 (32 * donePairs) + 16#64 = BitVec.ofNat 64 (off + 16) := by
      dsimp only [off]; rw [BitVec.ofNat_add]
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
      (base := ctrl) (idx := off + 16) (bs := midMbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64, 
            BitVec.add_assoc, hOff16Bv])
      (by simp only [MemW.bytes, hMidLen]; dsimp only [off]; omega) ?_
    have hDropMid16 : midMbs.drop (off + 16) = origMbs.drop (off + 16) := by
      dsimp only [midMbs]
      rw [List.drop_append_of_le_length (by simp [hOrigLen]; dsimp only [off]; omega)]
      simp
    simp only [MemW.bytes, hDropMid16]
    let slice1 := (origMbs.drop (off + 16)).take 16
    have hSlice1Len : slice1.length = 16 := by
      simp only [slice1, List.length_take, List.length_drop, hOrigLen]; exact Nat.min_eq_left (by dsimp only [off]; omega)
    have hDec1 : Val.decodeLE .w128 slice1 = .v128 (AsmCore.word128OfBytesLE slice1 0) := rfl
    rw [show Val.decodeLE .w128 ((origMbs.drop (off + 16)).take 16) = .v128 (AsmCore.word128OfBytesLE slice1 0) from hDec1]
    let gt1 := _root_.X86.computePackedInt (.pcmpgt .b8) 0#128 (AsmCore.word128OfBytesLE slice1 0)
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 0#128, .v128 (AsmCore.word128OfBytesLE slice1 0)]) (out := .v128 gt1)
      rfl rfl (fun _ hr _ => hr) ?_
    let conv1 := gt1 ||| broadcastByte16 Pure.TAG_DELETED
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 gt1, .v128 (broadcastByte16 Pure.TAG_DELETED)]) (out := .v128 conv1)
      rfl rfl (fun _ hr _ => hr) ?_
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            hAlignOff16']; rfl) ?_
    refine ProofLib.V4.Tactics.wpOps_store_slice_erased (A := x86V4Arch) (w := .w128)
      (base := ctrl) (idx := off + 16) (bs := midMbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64, 
            BitVec.add_assoc, hOff16Bv])
      (by simp only [MemW.bytes, hMidLen]; dsimp only [off]; omega) ?_
    have hEnc1 : Val.encodeLE .w128 (.v128 conv1) = slice1.map convertSpecialCtrlByte :=
      convertSpecial16_leBytes128 hSlice1Len
    have hTakeMid16 : midMbs.take (off + 16) = (origMbs.take (off + 16)).map convertSpecialCtrlByte := by
      dsimp only [midMbs]
      rw [List.take_left' (by simp [hOrigLen]; dsimp only [off]; omega)]
    have hDropMid32 : midMbs.drop (off + 16 + 16) = origMbs.drop (off + 16 + 16) := by
      dsimp only [midMbs]
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp only [List.length_map, List.length_take]; omega),
        List.nil_append, List.drop_drop]
      simp only [List.length_map, List.length_take, hOrigLen,
        Nat.min_eq_left (by dsimp only [off]; omega : off + 16 ≤ 2 ^ kOld + 16)]
      congr 1; omega
    simp only [MemW.bytes, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, hEnc1, hTakeMid16, hDropMid32]
    rw [list_replace_slice_conv16 origMbs (off + 16) (by dsimp only [off]; omega),
      show off + 16 + 16 = 32 * (donePairs + 1) by dsimp only [off]; omega]
    change (X86.ptsTo ctrl .full
      ((origMbs.take (32 * (donePairs + 1))).map convertSpecialCtrlByte ++
        origMbs.drop (32 * (donePairs + 1))) ∗ F) ⊢ _
    have hOffNext : BitVec.ofNat 64 (32 * donePairs) + 32#64 = BitVec.ofNat 64 (32 * (donePairs + 1)) := by
      rw [show 32 * (donePairs + 1) = 32 * donePairs + 32 by omega, BitVec.ofNat_add]
    have hRemNext : BitVec.ofNat 64 (2 * (rem' + 1)) + 0xfffffffffffffffe#64 = BitVec.ofNat 64 (2 * rem') := by
      rw [show 2 * (rem' + 1) = 2 * rem' + 2 by omega, BitVec.ofNat_add]; bv_omega
    prog_steps_block
    simp only [L2.cmpPredInvert, evalCmpPred, W.bits, hOffNext, hRemNext]
    cases rem' with
    | zero =>
      -- `remNext = 0`: exit loop to Block 28 -> Block 30!
      simp only [Nat.mul_zero, show (BitVec.ofNat 64 0 != 0#64) = false by rfl, Bool.false_eq_true, ↓reduceIte]
      have hDoneEq : 32 * (donePairs + 1) = 2 ^ kOld := by omega
      rw [hDoneEq]
      prog_steps_block
      have hEven : (BitVec.truncate 8 (BitVec.ofNat 64 (2 ^ (kOld - 4))) &&& 1#8 == 0#8) = true := by
        rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          show (1#8 : BitVec 8).toNat = 1 from rfl, show (0#8 : BitVec 8).toNat = 0 from rfl,
          Nat.and_two_pow_sub_one_eq_mod _ 1]
        have hPow2 : 2 ^ (kOld - 4) = 2 * 2 ^ (kOld - 5) := by
          rw [show kOld - 4 = (kOld - 5) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        have hLt64 : 2 ^ (kOld - 4) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hPow64
        rw [Nat.mod_eq_of_lt hLt64, Nat.mod_mod_of_dvd _ ⟨128, by decide⟩, hPow2]; omega
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte,
        W.bits, hEven, ↓reduceIte]
      exact hCont30 (BitVec.ofNat 64 (2 ^ kOld))
    | succ rem'' =>
      have hNe0 : (BitVec.ofNat 64 (2 * (rem'' + 1)) != 0#64) = true := by
        rw [bne_iff_ne]; intro h0
        have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * (rem'' + 1) < 2 ^ 64), BitVec.toNat_zero] at this
        omega
      simp only [hNe0, ↓reduceIte]
      exact ih (donePairs + 1) (by omega) (by omega)

/-- Path A conversion entry (Blocks `4 -> 5 -> (6 -> 29 -> 30 | 26 -> 27 -> 28 -> 30)`). -/
private theorem rrInPlaceConvert_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {mapPtr rcx32 cstAddr : BitVec 64} {hOld : RawMapHdr}
    {oldEntries : List Pure.BucketEntry} {m : CliMap}
    {netBudget liveUsed : Nat} {sc : Bool}
    (hSym5 : envCtx.symAddr 5 = cstAddr)
    (hCstAlign : cstAddr.toNat % 16 = 0)
    (hMemmoveCall : ∀ dst src dstOld srcBs, envCtx.calls 6 ccSysv6 (memmoveDisjointV4Spec dst src dstOld srcBs))
    (hMapNe : mapPtr ≠ 0#64) (hMapAlign : mapPtr.toNat % 8 = 0)
    (hMapBound : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hOldInv : SwissTableInv16 oldEntries hOld.growthLeft.toNat hOld.items.toNat)
    (hOldRef : Pure.RefinesAssocMap oldEntries m)
    (hNotResize : reserveRehashWillResize oldEntries = false) :
    let Post := (reserveRehashOneV4Spec M mapPtr oldEntries m netBudget liveUsed sc).post
      [.int .w64 mapPtr, .int .w64 1#64, .int .w64 0#64, .int .w64 1#64, .int .w64 0#64, .int .w64 0#64]
    let PostB : List Val → X86.SepProp := fun rets => |==> (X86.ptsToUninit (ab 0) 24 ∗ Post rets)
    let oldFullCap : Nat := fullCapacity oldEntries.length
    X86.ptsTo cstAddr .discarded cst16_off0Atom.bytes ∗
    X86.ptsToUninit (ab 0) 24 ∗
    rawMapHdrOwn mapPtr .full hOld ∗
    TableBackingOwn M.Block hOld oldEntries ∗
    M.Pool netBudget liveUsed 1 sc ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 4
        [.int .w64 mapPtr, .int .w64 hOld.items,
         .int .w64 (hOld.bucketMask + 1#64), .int .w64 rcx32,
         .int .w64 hOld.bucketMask, .int .w64 (BitVec.ofNat 64 oldFullCap)] := by
  intro Post PostB oldFullCap
  -- Since `reserveRehashWillResize = false`, `oldEntries` MUST be non-empty (`2 ^ kOld`, `2 ≤ kOld ≤ 30`)!
  rcases hOldInv with ⟨rfl, _, _⟩ | ⟨kOld, hkOld2, hkOld30, hOldLen, hOldItemsEq, hOldItemsLe, hNodupOld, hProbeOld⟩
  · simp [reserveRehashWillResize] at hNotResize
  have hPosB : 0 < 2 ^ kOld := Nat.pow_pos (by omega)
  have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
  have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hNotEmp : oldEntries.isEmpty = false := by
    cases oldEntries with | nil => simp at hOldLen; omega | cons _ _ => rfl
  have hItemsLtHalf : oldEntries.countP Pure.BucketEntry.isFull + 1 ≤ fullCapacity (2 ^ kOld) / 2 := by
    simp only [reserveRehashWillResize, hNotEmp, hOldLen, Bool.false_or, decide_eq_false_iff_not, Nat.not_lt] at hNotResize
    exact hNotResize
  have hNextEq : reserveRehashNextBuckets oldEntries = 2 ^ kOld := by
    simp only [reserveRehashNextBuckets, hNotEmp, Bool.false_eq_true, ↓reduceIte, hOldLen,
      hItemsLtHalf]
  have hRefLen : oldEntries.countP Pure.BucketEntry.isFull = m.length := hOldRef.2.1
  have hItemsEq : hOld.items.toNat = m.length := hOldItemsEq.trans hRefLen
  have hItemsLtCap : m.length < fullCapacity (2 ^ kOld) := by omega
  have hCstAlign0 : cstAddr &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl,
      Nat.and_two_pow_sub_one_eq_mod _ 4, BitVec.toNat_zero]; omega
  -- Unpack `TableBackingOwn M.Block hOld oldEntries` (non-empty branch!).
  conv => lhs; unfold TableBackingOwn
  simp only [hNotEmp, Bool.false_eq_true, ↓reduceIte, hOldLen]
  refine X86.Entails.trans (by sep_perm : _ ⊢
    ⌜hOld.bucketMask = BitVec.ofNat 64 (2 ^ kOld - 1) ∧
      hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld) ≠ 0#64 ∧
      (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat % 16 = 0 ∧
      hOld.ctrl.toNat = (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + 16 * 2 ^ kOld ∧
      (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ X86.X86_USER_VA_LIMIT.toNat ∧
      (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ 2 ^ 64⌝ ∗
    (X86.ptsTo cstAddr .discarded cst16_off0Atom.bytes ∗
     X86.ptsToUninit (ab 0) 24 ∗ rawMapHdrOwn mapPtr .full hOld ∗
     M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
     TableBucketsOwn hOld.ctrl oldEntries ∗
     X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ∗
     M.Pool netBudget liveUsed 1 sc)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨hMaskE, hBaseNe', hBaseAl', hCtrlNat', hBaseVa', hBase64'⟩ => ?_
  have hCtrlAlign0 : hOld.ctrl &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl,
      Nat.and_two_pow_sub_one_eq_mod _ 4, BitVec.toNat_zero, hCtrlNat']; omega
  have hBucketsBv : hOld.bucketMask + 1#64 = BitVec.ofNat 64 (2 ^ kOld) := by
    rw [hMaskE, ← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]
  have hBucketsNe0 : (BitVec.ofNat 64 (2 ^ kOld) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ kOld < 2 ^ 64), BitVec.toNat_zero] at this
    omega
  rw [hBucketsBv, hMaskE, show oldFullCap = fullCapacity (2 ^ kOld) by simp [oldFullCap, hOldLen]]
  -- Step Block 4 (`buckets ≠ 0` -> Block 5)!
  prog_steps_block
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte,
    BitVec.and_self, hBucketsNe0, Bool.false_eq_true, ↓reduceIte]
  -- Step Block 5: load `hOld.ctrl` from `mapPtr`, compute `nGroups = if kOld ≤ 4 then 1 else 2^(kOld - 4)`!
  dsimp only [rawMapHdrOwn]
  prog_steps_block
  have hOldInv' : SwissTableInv16 oldEntries hOld.growthLeft.toNat hOld.items.toNat :=
    Or.inr ⟨kOld, hkOld2, hkOld30, hOldLen, hOldItemsEq, hOldItemsLe, hNodupOld, hProbeOld⟩
  have hPrimLen : (oldEntries.map Pure.BucketEntry.ctrlByte).length = 2 ^ kOld := by simp [hOldLen]
  have hbOld : (oldEntries.map Pure.BucketEntry.ctrlByte).length = 4 ∨
      (oldEntries.map Pure.BucketEntry.ctrlByte).length = 8 ∨
      16 ≤ (oldEntries.map Pure.BucketEntry.ctrlByte).length := by
    rw [hPrimLen]; exact pow2_ge_four_cases hkOld2
  let origMbs := mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)
  have hOrigLen : origMbs.length = 2 ^ kOld + 16 := by
    simpa [origMbs, hPrimLen] using mirrorCtrlBytes16_length rfl hbOld
  have hNGroups :
      (BitVec.ofNat 64 (2 ^ kOld) >>> ((BitVec.ofNat 64 (4#8).toNat).toNat % 64) - 0xffffffffffffffff#64 -
        BitVec.ofNat 64 (if BitVec.ult (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (2 ^ kOld)) &&& 15#32)) 1#64 = true
          then 1 else 0)) =
      BitVec.ofNat 64 (if kOld ≤ 4 then 1 else 2 ^ (kOld - 4)) := by
    have hShr4 : (BitVec.ofNat 64 (4#8).toNat).toNat % 64 = 4 := rfl
    rw [hShr4]
    by_cases hLe4 : kOld ≤ 4
    · have hCases : kOld = 2 ∨ kOld = 3 ∨ kOld = 4 := by omega
      rcases hCases with rfl | rfl | rfl <;> decide
    · have hGe5 : 5 ≤ kOld := by omega
      have hDiv16 : 2 ^ kOld = 16 * 2 ^ (kOld - 4) := by
        rw [show kOld = (kOld - 4) + 4 by omega, Nat.pow_add, Nat.mul_comm]; rfl
      have hAnd0 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (2 ^ kOld)) &&& 15#32) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        have hLt32 : 2 ^ kOld < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          show (15#32 : BitVec 32).toNat = 15 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 4,
          Nat.mod_eq_of_lt (by omega : 2 ^ kOld < 2 ^ 64), Nat.mod_eq_of_lt hLt32, hDiv16]
        simp only [BitVec.toNat_zero]
        have hMod16 : (16 * 2 ^ (kOld - 4)) % 16 = 0 := Nat.mul_mod_right 16 _
        rw [hMod16]
      have hShrVal : BitVec.ofNat 64 (2 ^ kOld) >>> 4 = BitVec.ofNat 64 (2 ^ (kOld - 4)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 2 ^ kOld < 2 ^ 64),
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hPow64),
          Nat.shiftRight_eq_div_pow, hDiv16]
        have : 16 * 2 ^ (kOld - 4) / 2 ^ 4 = 2 ^ (kOld - 4) := by omega
        exact this
      rw [hShrVal, hAnd0, show BitVec.ult (0#64 : BitVec 64) 1#64 = true from rfl,
        ite_eq_left rfl, ite_eq_right hLe4]
      bv_omega
  simp only [L2.cmpPredInvert, evalCmpPred, evalSbb, evalBinOp, W.bits, Bool.false_eq_true, ↓reduceIte, hNGroups]
  by_cases hkLe4 : kOld ≤ 4
  · -- Small table (`kOld ∈ {2, 3, 4}`): `nGroups = 1` -> Block 6 -> Block 29 -> Block 30!
    simp only [hkLe4, ↓reduceIte, show (BitVec.ofNat 64 1 != 1#64) = false by rfl, Bool.false_eq_true]
    -- Block 6 -> Block 29: aligned 16B load at `ctrl`, pcmpgtb, aligned 16B load `cst16_off0`, por, aligned 16B store at `ctrl`!
    prog_steps_block
    wp_erased_enter_l2
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            hCtrlAlign0]; rfl) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo hOld.ctrl .full origMbs ∗ _) ?_
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
      (base := hOld.ctrl) (idx := 0) (bs := origMbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64, 
            BitVec.add_zero])
      (by simp only [MemW.bytes, hOrigLen]; omega) ?_
    let slice0 := origMbs.take 16
    have hSlice0Len : slice0.length = 16 := by
      simp only [slice0, List.length_take, hOrigLen]; exact Nat.min_eq_left (by omega)
    simp only [MemW.bytes, List.drop_zero]
    rw [show Val.decodeLE .w128 (origMbs.take 16) = .v128 (AsmCore.word128OfBytesLE slice0 0) from rfl]
    let gt0 := _root_.X86.computePackedInt (.pcmpgt .b8) 0#128 (AsmCore.word128OfBytesLE slice0 0)
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 0#128, .v128 (AsmCore.word128OfBytesLE slice0 0)]) (out := .v128 gt0)
      rfl rfl (fun _ hr _ => hr) ?_
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            x86V4Arch, x86V4ArchWith, hSym5, hCstAlign0]; rfl) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo cstAddr .discarded cst16_off0Atom.bytes ∗ _) ?_
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
      (base := cstAddr) (idx := 0) (bs := cst16_off0Atom.bytes)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64, 
            x86V4Arch, x86V4ArchWith, hSym5, BitVec.add_zero])
      (by simp [MemW.bytes, cst16_off0_len]) ?_
    have hDecCst : Val.decodeLE .w128 ((cst16_off0Atom.bytes.drop 0).take 16) =
        .v128 (broadcastByte16 Pure.TAG_DELETED) := by
      simp only [List.drop_zero, List.take_of_length_le (by rw [cst16_off0_len]; omega : cst16_off0Atom.bytes.length ≤ 16),
        Val.decodeLE, cst16_off0_word128]
    simp only [MemW.bytes, hDecCst]
    let conv0 := gt0 ||| broadcastByte16 Pure.TAG_DELETED
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 gt0, .v128 (broadcastByte16 Pure.TAG_DELETED)]) (out := .v128 conv0)
      rfl rfl (fun _ hr _ => hr) ?_
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            hCtrlAlign0]; rfl) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo hOld.ctrl .full origMbs ∗ _) ?_
    refine ProofLib.V4.Tactics.wpOps_store_slice_erased (A := x86V4Arch) (w := .w128)
      (base := hOld.ctrl) (idx := 0) (bs := origMbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64, 
            BitVec.add_zero])
      (by simp only [MemW.bytes, hOrigLen]; omega) ?_
    have hEnc0 : Val.encodeLE .w128 (.v128 conv0) = slice0.map convertSpecialCtrlByte :=
      convertSpecial16_leBytes128 hSlice0Len
    have hMax16 : max (2 ^ kOld) 16 = 16 := by
      have : 2 ^ kOld ≤ 16 := Nat.pow_le_pow_right (by omega) hkLe4; omega
    simp only [MemW.bytes, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, hEnc0, List.take_zero, List.nil_append, Nat.zero_add]
    change (X86.ptsTo hOld.ctrl .full (slice0.map convertSpecialCtrlByte ++ origMbs.drop 16) ∗ _) ⊢ _
    prog_steps_block
    have hPerm : (X86.ptsTo hOld.ctrl .full (slice0.map convertSpecialCtrlByte ++ origMbs.drop 16) ∗
        X86.ptsToUninit (ab 0) 24 ∗
        X86.ptsToU64 mapPtr .full hOld.ctrl ∗
        X86.ptsToU64 (mapPtr + 8#64) .full hOld.bucketMask ∗
        X86.ptsToU64 (mapPtr + 16#64) .full hOld.growthLeft ∗
        X86.ptsToU64 (mapPtr + 24#64) .full hOld.items ∗
        M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
        TableBucketsOwn hOld.ctrl oldEntries ∗ M.Pool netBudget liveUsed 1 sc) ⊢
      (X86.ptsToUninit (ab 0) 24 ∗
       rawMapHdrOwn mapPtr .full hOld ∗
       M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
       TableBucketsOwn hOld.ctrl oldEntries ∗
       X86.ptsTo hOld.ctrl .full ((origMbs.take (max (2 ^ kOld) 16)).map convertSpecialCtrlByte ++ origMbs.drop (max (2 ^ kOld) 16)) ∗
       M.Pool netBudget liveUsed 1 sc) := by
      dsimp only [rawMapHdrOwn, slice0]; rw [hMax16]; sep_perm
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo cstAddr .discarded cst16_off0Atom.bytes ∗ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.Entails.trans hPerm ?_))
    exact rrInPlaceBlk30_ok hMemmoveCall hMapNe hMapAlign hMapBound hkOld2 hkOld30 hOldLen hOldInv' hOldRef
      hNotResize hNextEq hItemsEq hItemsLtCap hCtrlAlign0 hMaskE
      hBaseNe' hBaseAl' hCtrlNat' hBaseVa' hBase64'
  · -- Large table (`5 ≤ kOld`): `nGroups = 2^(kOld - 4) ≥ 2` -> Block 26 -> Block 27 loop -> Block 28 -> Block 30!
    have hkOld5 : 5 ≤ kOld := by omega
    have hPowGe2 : 2 ≤ 2 ^ (kOld - 4) := by
      have : 2 ^ 1 ≤ 2 ^ (kOld - 4) := Nat.pow_le_pow_right (by omega) (by omega); simpa using this
    have hNgNe1 : (BitVec.ofNat 64 (2 ^ (kOld - 4)) != 1#64) = true := by
      rw [bne_iff_ne]; intro h1
      have := congrArg BitVec.toNat h1
      rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hPow64),
        show (1#64 : BitVec 64).toNat = 1 from rfl] at this
      omega
    simp only [hkLe4, ↓reduceIte, hNgNe1]
    -- Step Block 26: mask even `nGroups &&& 0x1ffffffffffffffe = nGroups`, load `cst16_off0` -> Block 27!
    prog_steps_block 1
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            x86V4Arch, x86V4ArchWith, hSym5,
            hCstAlign0]; rfl) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo cstAddr .discarded cst16_off0Atom.bytes ∗ _) ?_
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
      (base := cstAddr) (idx := 0) (bs := cst16_off0Atom.bytes)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64, 
            x86V4Arch, x86V4ArchWith, hSym5, BitVec.add_zero])
      (by simp [MemW.bytes, cst16_off0_len]) ?_
    have hDecCst : Val.decodeLE .w128 ((cst16_off0Atom.bytes.drop 0).take 16) =
        .v128 (broadcastByte16 Pure.TAG_DELETED) := by
      simp only [List.drop_zero, List.take_of_length_le (by rw [cst16_off0_len]; omega : cst16_off0Atom.bytes.length ≤ 16),
        Val.decodeLE, cst16_off0_word128]
    simp only [MemW.bytes, hDecCst]
    change (X86.ptsTo cstAddr .discarded cst16_off0Atom.bytes ∗ _) ⊢ _
    prog_steps_block 1; prog_term
    have hMaskEven : (0x1ffffffffffffffe#64 : BitVec 64) &&& BitVec.ofNat 64 (2 ^ (kOld - 4)) =
        BitVec.ofNat 64 (2 * 2 ^ (kOld - 5)) := by
      have hEq2 : 2 ^ (kOld - 4) = 2 * 2 ^ (kOld - 5) := by
        rw [show kOld - 4 = (kOld - 5) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hBits64 : ∀ j : Fin 64,
          (0x1ffffffffffffffe#64 : BitVec 64).getLsbD j.val = decide (1 ≤ j.val ∧ j.val < 61) := by
        decide
      have hLt61 : 2 ^ (kOld - 4) < 2 ^ 61 := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [← hEq2]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_and, hBits64 ⟨j, hj⟩, BitVec.getLsbD_ofNat]
      by_cases hj0 : j = 0
      · subst hj0; rw [hEq2]; simp [Nat.testBit_zero]
      · by_cases hj61 : j < 61
        · simp [show 1 ≤ j ∧ j < 61 by omega]
        · have hZero : (2 ^ (kOld - 4)).testBit j = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLt61 (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [hZero]
    rw [hMaskEven]
    have hMaxB : max (2 ^ kOld) 16 = 2 ^ kOld := by
      have : 16 ≤ 2 ^ kOld := by
        have : 2 ^ 4 ≤ 2 ^ kOld := Nat.pow_le_pow_right (by omega) (by omega); simpa using this
      omega
    have h32Eq : 32 * (0 + 2 ^ (kOld - 5)) = 2 ^ kOld := by
      rw [Nat.zero_add, show (32 : Nat) = 2 ^ 5 from rfl, ← Nat.pow_add]; congr 1; omega
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.Entails.trans (X86.sepConj_elim_right _ _) ?_)
    have hPerm26 :
        (X86.ptsToUninit (ab 0) 24 ∗
          X86.ptsToU64 mapPtr .full hOld.ctrl ∗
          X86.ptsToU64 (mapPtr + 8#64) .full hOld.bucketMask ∗
          X86.ptsToU64 (mapPtr + 16#64) .full hOld.growthLeft ∗
          X86.ptsToU64 (mapPtr + 24#64) .full hOld.items ∗
          M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
          TableBucketsOwn hOld.ctrl oldEntries ∗
          X86.ptsTo hOld.ctrl .full origMbs ∗ M.Pool netBudget liveUsed 1 sc) ⊢
        (X86.ptsTo hOld.ctrl .full
          ((origMbs.take (32 * 0)).map convertSpecialCtrlByte ++ origMbs.drop (32 * 0)) ∗
         (X86.ptsToUninit (ab 0) 24 ∗ rawMapHdrOwn mapPtr .full hOld ∗
          M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
          TableBucketsOwn hOld.ctrl oldEntries ∗ M.Pool netBudget liveUsed 1 sc)) := by
      dsimp only [rawMapHdrOwn]
      simp only [Nat.mul_zero, List.take_zero, List.map_nil, List.nil_append, List.drop_zero]
      sep_perm
    refine X86.Entails.trans hPerm26 ?_
    exact rrInPlaceBlk27Loop_ok hkOld5 hkOld30 hCtrlAlign0 hOrigLen
      (fun rcxV => by
        refine X86.Entails.trans (?_ : _ ⊢
          X86.ptsToUninit (ab 0) 24 ∗ rawMapHdrOwn mapPtr .full hOld ∗
          M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
          TableBucketsOwn hOld.ctrl oldEntries ∗
          X86.ptsTo hOld.ctrl .full
            ((origMbs.take (max (2 ^ kOld) 16)).map convertSpecialCtrlByte ++ origMbs.drop (max (2 ^ kOld) 16)) ∗
          M.Pool netBudget liveUsed 1 sc) ?_
        · rw [hMaxB]; sep_perm
        exact rrInPlaceBlk30_ok hMemmoveCall hMapNe hMapAlign hMapBound hkOld2 hkOld30 hOldLen hOldInv' hOldRef
          hNotResize hNextEq hItemsEq hItemsLtCap hCtrlAlign0 hMaskE
          hBaseNe' hBaseAl' hCtrlNat' hBaseVa' hBase64')
      (2 ^ (kOld - 5)) 0 (Nat.pow_pos (by omega)) h32Eq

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
