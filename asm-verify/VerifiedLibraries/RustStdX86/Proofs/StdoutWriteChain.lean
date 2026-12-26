/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.FmtLeaves
public import VerifiedLibraries.RustStdX86.Proofs.RuntimeLeaves

import ProofLib.Core.V4.Tactics.Call
import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers
import VerifiedLibraries.RustStdX86.Generated.RustStdX86MemrchrCerts
import VerifiedLibraries.RustStdX86.Generated.RustStdX86StdoutCerts
import VerifiedLibraries.RustStdX86.Generated.RustStdX86PrintTightCerts
import VerifiedLibraries.RustStdX86.Proofs.OnceLeaves

/-!
# Verified Stdout Write Chain (`VerifiedLibraries.RustStdX86.Proofs.StdoutWriteChain`)

Placement-generic tight-stack ProofLib V5 proofs for the x86-64 `Stdout` write pipeline:
1. Pure reverse-byte search (`findLastByte`, 16-byte SWAR soundness) and `LineWriter` transition
   model (`LineWriterBufInv`, `lineWriterStep`).
2. `core::slice::memchr::memrchr` (`memrchr_fnSpecAt`, `stackNeed = 128`).
3. `std::sys::stdio::unix::Stdout::write_all` (`unixStdoutWriteAll_fnSpecAt`).
4. `BufWriter<StdoutRaw>::flush_buf` (`bufWriterFlushBuf_fnSpecAt`).
5. Tight-stack `BufWriter<StdoutRaw>::write_all_cold` (`bufWriterWriteAllCold_tight_fnSpecAt`).
6. `<StdoutLock as Write>::write_all` (`stdoutLockWriteAll_fnSpecAt`).
7. Tight-stack `<StdoutLock as fmt::Write>::write_str` (`stdoutLockFmtWriteStr_tight_fnSpecAt`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Generated.RustStdX86MemrchrCerts
open VerifiedLibraries.RustStdX86.Generated.RustStdX86StdoutCerts
open VerifiedLibraries.RustStdX86.Generated.RustStdX86PrintTightCerts
open scoped X86.SepNotation

private theorem lookup_ccSysv6_swc :
    x86CertCallConvTable.lookup ccSysv6 = some sysv6Cc := rfl

private theorem lookup_ccSysv6Ret2_swc :
    x86CertCallConvTable.lookup ccSysv6Ret2 = some sysv6Ret2Cc := rfl

private theorem gotSlot_to_ptsTo_swc {pl : LinkPlacement} {ctx : X86.SepProp}
    {sym : String} {addr : BitVec 64}
    (hGot : ctx ⊢ GotSlotFrozen pl (.sym sym false)) (hEq : pl.symAddr sym = addr) :
    ctx ⊢ X86.ptsTo (pl.gotSlot (.sym sym false)) .discarded (AsmCore.leBytes64 addr) := by
  have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym sym false)) = AsmCore.leBytes64 addr := by
    rw [← hEq]; rfl
  have h1 : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym sym false)) .discarded
      (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym sym false))) := hGot
  rwa [hBytes] at h1

private theorem encodeLE_w64_len_swc (v : Val) (h : v.ty = .int .w64) :
    (Val.encodeLE .w64 v).length = 8 := by
  cases v with
  | int w _ => cases w <;> simp_all [Val.ty, Val.encodeLE, AsmCore.leBytes64]
  | _ => simp_all [Val.ty]

private theorem fnSpecAt_sysv6_to_ret2_swc {runCfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} {s : FnSpec} (hCc : s.cc = sysv6Cc)
    (h : FnSpecAt runCfg addr ctx s) :
    FnSpecAt runCfg addr ctx
      { cc := sysv6Ret2Cc
        stackNeed := s.stackNeed
        lm := s.lm
        tls := s.tls
        spec :=
          { cc := ccSysv6Ret2
            pre := s.spec.pre
            post := fun args rets =>
              match rets with
              | [r0, _] => s.spec.post args [r0]
              | _ => ⌜False⌝ } } := by
  intro rb retAddr cap hSp hDf hCap
  have hRun := h rb retAddr cap hSp hDf hCap
  rw [hCc] at hRun
  have hArgs : readCallConvArgs sysv6Ret2Cc rb = readCallConvArgs sysv6Cc rb := rfl
  rw [hArgs]
  refine X86.Reaches.mono_post (fun pc' => ?_) hRun
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
  refine X86.pure_sepConj_elim_left fun hPres => ?_
  have hPres2 : SysvPreserved sysv6Ret2Cc rb rb' := hPres
  refine X86.pure_sepConj_intro_left hPres2 ?_
  have hRets1 : readCallConvRets sysv6Cc rb' = [.int .w64 (rb'.readReg64 .rax)] := rfl
  have hRets2 : readCallConvRets sysv6Ret2Cc rb' =
      [.int .w64 (rb'.readReg64 .rax), .int .w64 (rb'.readReg64 .rdx)] := rfl
  rw [hRets1, hRets2]
  exact X86.Entails.rfl

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, evalBinOp, evalCmpPred, L2.cmpPredInvert])

public section

-- ═════════════════════════════════════════════════════════════════════════════
-- 1. Pure Reverse Byte Search & `LineWriter` Model
-- ═════════════════════════════════════════════════════════════════════════════

/-- Reverse search in `bs[0..bound)` returning the largest index `< min bound bs.length`
    where `bs[idx] = needle`, or `none`. -/
@[expose] def findLastByteUpTo (bs : List (BitVec 8)) (needle : BitVec 8) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    if hk : k < bs.length then
      if bs[k]'hk = needle then some k else findLastByteUpTo bs needle k
    else
      findLastByteUpTo bs needle k

/-- Largest index in `bs` equal to `needle`, or `none`. -/
@[expose] def findLastByte (bs : List (BitVec 8)) (needle : BitVec 8) : Option Nat :=
  findLastByteUpTo bs needle bs.length

theorem findLastByteUpTo_zero (bs : List (BitVec 8)) (needle : BitVec 8) :
    findLastByteUpTo bs needle 0 = none := rfl

theorem findLastByteUpTo_succ_eq {bs : List (BitVec 8)} {needle : BitVec 8} {k : Nat}
    (hk : k < bs.length) (heq : bs[k]'hk = needle) :
    findLastByteUpTo bs needle (k + 1) = some k := by
  simp [findLastByteUpTo, hk, heq]

theorem findLastByteUpTo_succ_ne {bs : List (BitVec 8)} {needle : BitVec 8} {k : Nat}
    (hk : k < bs.length) (hne : bs[k]'hk ≠ needle) :
    findLastByteUpTo bs needle (k + 1) = findLastByteUpTo bs needle k := by
  simp [findLastByteUpTo, hk, hne]

theorem findLastByteUpTo_step_block {bs : List (BitVec 8)} {needle : BitVec 8} {lo n : Nat}
    (hbnd : lo + n ≤ bs.length)
    (hno : ∀ j (hj : j < bs.length), lo ≤ j → j < lo + n → bs[j]'hj ≠ needle) :
    findLastByteUpTo bs needle (lo + n) = findLastByteUpTo bs needle lo := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show lo + (m + 1) = (lo + m) + 1 by omega]
    rw [findLastByteUpTo_succ_ne (by omega) (hno (lo + m) (by omega) (by omega) (by omega))]
    exact ih (by omega) (fun j hj h1 h2 => hno j hj h1 (by omega))

theorem findLastByteUpTo_some_props {bs : List (BitVec 8)} {needle : BitVec 8} {bound idx : Nat}
    (hbnd : bound ≤ bs.length) (h : findLastByteUpTo bs needle bound = some idx) :
    ∃ hlt : idx < bound, bs[idx]'(by omega) = needle ∧
      ∀ j (hj : j < bound), idx < j → bs[j]'(by omega) ≠ needle := by
  induction bound with
  | zero => simp [findLastByteUpTo] at h
  | succ k ih =>
    have hk : k < bs.length := by omega
    simp only [findLastByteUpTo, hk, ↓reduceDIte] at h
    by_cases heq : bs[k]'hk = needle
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨by omega, heq, fun j hj hgt => by omega⟩
    · simp only [heq, ↓reduceIte] at h
      obtain ⟨hlt, hhit, hrest⟩ := ih (by omega) h
      refine ⟨by omega, hhit, fun j hj hgt => ?_⟩
      by_cases hjk : j = k
      · subst hjk; exact heq
      · exact hrest j (by omega) hgt

theorem findLastByte_some_props {bs : List (BitVec 8)} {needle : BitVec 8} {idx : Nat}
    (h : findLastByte bs needle = some idx) :
    ∃ hlt : idx < bs.length, bs[idx]'hlt = needle ∧
      ∀ j (hj : j < bs.length), idx < j → bs[j]'hj ≠ needle :=
  findLastByteUpTo_some_props (Nat.le_refl _) h

theorem findLastByte_none_props {bs : List (BitVec 8)} {needle : BitVec 8}
    (h : findLastByte bs needle = none) :
    ∀ j (hj : j < bs.length), bs[j]'hj ≠ needle := by
  suffices ∀ bound, (hbnd : bound ≤ bs.length) → findLastByteUpTo bs needle bound = none →
      ∀ j (hj : j < bound), bs[j]'(by omega) ≠ needle from
    this bs.length (Nat.le_refl _) h
  intro bound hbnd hnone
  induction bound with
  | zero => intro j hj; omega
  | succ k ih =>
    have hk : k < bs.length := by omega
    simp only [findLastByteUpTo, hk, ↓reduceDIte] at hnone
    by_cases heq : bs[k]'hk = needle
    · simp [heq] at hnone
    · simp only [heq, ↓reduceIte] at hnone
      intro j hj
      by_cases hjk : j = k
      · subst hjk; exact heq
      · exact ih (by omega) hnone j (by omega)

/-- Newline byte (`'\n' = 0x0a`). -/
@[expose] def NEWLINE_BYTE : BitVec 8 := 0x0a#8

/-- Invariant for `LineWriter<StdoutRaw>`'s internal buffer: length bounded by `cap`, no `'\n'`. -/
@[expose] def LineWriterBufInv (cap : Nat) (bufBytes : List (BitVec 8)) : Prop :=
  bufBytes.length ≤ cap ∧ ∀ b ∈ bufBytes, b ≠ NEWLINE_BYTE

theorem LineWriterBufInv_init (cap : Nat) : LineWriterBufInv cap [] :=
  ⟨Nat.zero_le _, fun _ h => nomatch h⟩

/-- Pure `LineWriter` state step `(outBytes, bufBytes) ↦ (outBytes', bufBytes')`. -/
@[expose] def lineWriterStep (outBytes bufBytes bs : List (BitVec 8)) :
    List (BitVec 8) × List (BitVec 8) :=
  match findLastByte bs NEWLINE_BYTE with
  | some idx => (outBytes ++ (bufBytes ++ bs.take (idx + 1)), bs.drop (idx + 1))
  | none => (outBytes, bufBytes ++ bs)

theorem lineWriterStep_of_some {outBytes bufBytes bs : List (BitVec 8)} {idx : Nat}
    (h : findLastByte bs NEWLINE_BYTE = some idx) :
    lineWriterStep outBytes bufBytes bs =
      (outBytes ++ (bufBytes ++ bs.take (idx + 1)), bs.drop (idx + 1)) := by
  simp [lineWriterStep, h]

theorem lineWriterStep_of_none {outBytes bufBytes bs : List (BitVec 8)}
    (h : findLastByte bs NEWLINE_BYTE = none) :
    lineWriterStep outBytes bufBytes bs = (outBytes, bufBytes ++ bs) := by
  simp [lineWriterStep, h]

-- ═════════════════════════════════════════════════════════════════════════════
-- 2. Tight-Stack `BufWriter<StdoutRaw>::write_all_cold` & `StdoutLock::write_str`
-- ═════════════════════════════════════════════════════════════════════════════

set_option maxRecDepth 4000 in
/-- Tight-stack ProofLib V5 proof of `BufWriter<StdoutRaw>::write_all_cold`. -/
theorem bufWriterWriteAllCold_tight_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (selfPtr cap bufPtr len len1 dataPtr dataLen : BitVec 64) (panicked : BitVec 8)
    (P Pmid Q : X86.SepProp)
    (flushStackNeed memcpyStackNeed writeStackNeed stackNeed : Nat)
    (hLenCap : len.toNat ≤ cap.toNat)
    (hStackMin : 256 ≤ stackNeed)
    (hFlushStack : flushStackNeed + 48 ≤ stackNeed)
    (hMemcpyStack : memcpyStackNeed + 48 ≤ stackNeed)
    (hWriteStack : writeStackNeed + 48 ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hMemcpyGot : ctx ⊢ GotSlotFrozen pl (.sym "memcpy" false))
    (hNoFlush : dataLen.toNat ≤ cap.toNat - len.toNat → len1 = len ∧ (P ⊢ Pmid))
    (hFlush : cap.toNat - len.toNat < dataLen.toNat →
      FnSpecAt runCfg
        (pl.atomAddr rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtomId) ctx
        (flushBufOkFnSpec selfPtr
          (X86.ptsToU64 selfPtr .full cap ∗ X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
           X86.ptsToU64 (selfPtr + 0x10#64) .full len ∗
           X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ P)
          (X86.ptsToU64 selfPtr .full cap ∗ X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
           X86.ptsToU64 (selfPtr + 0x10#64) .full len1 ∗
           X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ Pmid)
          flushStackNeed tls))
    (hMemcpy : dataLen.toNat < cap.toNat →
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        (memcpyGenericFnSpec (bufPtr + len1) dataPtr dataLen Pmid Q memcpyStackNeed tls))
    (hDirect : cap.toNat ≤ dataLen.toNat →
      FnSpecAt runCfg
        (pl.atomAddr rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtomId) ctx
        (stdoutRawWriteAllOkFnSpec dataPtr dataLen Pmid Q writeStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaAtomId) ctx
      (bufWriterWriteAllColdOkFnSpec selfPtr cap bufPtr len
        (if dataLen.toNat < cap.toNat then len1 + dataLen else len1)
        dataPtr dataLen panicked P Q stackNeed tls) := by
  let cert := { rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert with
    stackNeed := stackNeed }
  have hCertOk : checkX86AtomCert cert .erased = true :=
    checkX86AtomCert_mono_stackNeed
      rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert_ok
      hStackMin
  let flushSpec := (flushBufOkFnSpec selfPtr
    (X86.ptsToU64 selfPtr .full cap ∗ X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
     X86.ptsToU64 (selfPtr + 0x10#64) .full len ∗
     X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ P)
    (X86.ptsToU64 selfPtr .full cap ∗ X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
     X86.ptsToU64 (selfPtr + 0x10#64) .full len1 ∗
     X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ Pmid)
    flushStackNeed tls).spec
  let flushRet2Spec : V4CallSpec X86.SepProp :=
    { cc := ccSysv6Ret2
      pre := flushSpec.pre
      post := fun args rets => match rets with | [r0, _] => flushSpec.post args [r0] | _ => ⌜False⌝ }
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaAtomId
        else if s = 1 then
          pl.atomAddr rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtomId
        else if s = 2 then pl.symAddr "memcpy"
        else
          pl.atomAddr rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtomId
      calls := fun s cId sp =>
        (s = 1 ∧ cId = ccSysv6Ret2 ∧ cap.toNat - len.toNat < dataLen.toNat ∧ sp = flushRet2Spec) ∨
        (s = 2 ∧ cId = ccSysv6 ∧ dataLen.toNat < cap.toNat ∧
          sp = (memcpyGenericFnSpec (bufPtr + len1) dataPtr dataLen Pmid Q memcpyStackNeed tls).spec) ∨
        (s = 3 ∧ cId = ccSysv6 ∧ cap.toNat ≤ dataLen.toNat ∧
          sp = (stdoutRawWriteAllOkFnSpec dataPtr dataLen Pmid Q writeStackNeed tls).spec)
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s =>
        if s = 0 then stackNeed else if s = 1 then flushStackNeed else if s = 2 then memcpyStackNeed else writeStackNeed
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0 cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6_swc
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, hGt, rfl⟩ | ⟨rfl, rfl, hLt, rfl⟩ | ⟨rfl, rfl, hGe, rfl⟩
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6Ret2_swc] at hLk
        cases hLk; exact fnSpecAt_sysv6_to_ret2_swc rfl (hFlush hGt)
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6_swc] at hLk
        cases hLk; exact hMemcpy hLt
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6_swc] at hLk
        cases hLk; exact hDirect hGe
    · exact x86LowerCert_of_check_ext (cert := cert) (cc := sysv6Cc) lookup_ccSysv6_swc hCertOk
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [cert, rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · exact ⟨rfl, by rw [hSym]; simp [env]⟩
            · exact ⟨hMemcpyDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨rfl, by rw [hSym]; simp [env]⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc hGotFlag => by
            simp only [cert, rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · simp at hGotFlag
            · have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym "memcpy" false)) =
                  AsmCore.leBytes64 (envCtx.symAddr 2) := by
                rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
              have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym "memcpy" false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym "memcpy" false))) := hMemcpyGot
              rw [hBytes] at hGot; exact hGot
            · simp at hGotFlag
          calleeStacks := fun c hc => by
            simp only [cert, rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · simpa [env, cert,
                rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert] using hFlushStack
            · simpa [env, cert,
                rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert] using hMemcpyStack
            · simpa [env, cert,
                rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert] using hWriteStack
          dataRefAddrs := fun _ hd => by
            simp [cert, rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert] at hd
          dataRefGotSlots := fun _ hd _ => by
            simp [cert, rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert] at hd
          callIndSound := fun hCI => by cases hCI
          switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6_swc fun args => ?_
  dsimp only [bufWriterWriteAllColdOkFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2, hLenCap'⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl; rcases h2.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    have hAllocas : cert.toMidFn.fn.allocas = [{ size := 8, align := 8 }] := rfl
    rw [hAllocas]
    dsimp only [midAllocaRes, midAllocaResAux]
    change ((X86.ptsToU64 selfPtr .full cap ∗ X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
             X86.ptsToU64 (selfPtr + 0x10#64) .full len ∗
             X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ P) ∗
            (⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 8 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗
       (X86.ptsToU64 selfPtr .full cap ∗ X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
        X86.ptsToU64 (selfPtr + 0x10#64) .full len ∗
        X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ P ∗
        X86.ptsToUninit (ab 0) 8))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    let postFn : List Val → X86.SepProp := fun rets =>
      |==> ((⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 8 ∗ X86.emp)) ∗
        (⌜rets = [.int .w64 0#64]⌝ ∗
         X86.ptsToU64 selfPtr .full cap ∗
         X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
         X86.ptsToU64 (selfPtr + 0x10#64) .full (if dataLen.toNat < cap.toNat then len1 + dataLen else len1) ∗
         X86.ptsTo (selfPtr + 0x18#64) .full [if dataLen.toNat < cap.toNat then panicked else 0#8] ∗ Q))
    have hBlk3 : ∀ (slotBs : List (BitVec 8)) (_hSlotLen : slotBs.length = 8) (p1 p2 p5 p6 : Val),
        (X86.ptsTo selfPtr .full (AsmCore.leBytes64 cap) ∗
         X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
         X86.ptsTo (selfPtr + 0x10#64) .full (AsmCore.leBytes64 len1) ∗
         X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ Pmid ∗
         X86.ptsTo (ab 0) .full slotBs) ⊢
        wpBlockTerm (progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
          .erased env.toV4 env.callCfg cert.toMidFn.fn
          ab postFn postFn (fun o _ => runCfg.onExit o) 3
          [.int .w64 cap, p1, p2, .int .w64 selfPtr, .int .w64 dataPtr, p5, p6, .int .w64 dataLen] := by
      intro slotBs hSlotLen p1 p2 p5 p6
      have hReclaim : ∀ (R : X86.SepProp),
          (X86.ptsTo (ab 0) .full slotBs ∗ R) ⊢
          |==> ((⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 8 ∗ X86.emp)) ∗ R) := by
        intro R
        have hUn : X86.ptsTo (ab 0) .full slotBs ⊢ |==> X86.ptsToUninit (ab 0) 8 := by
          have h := X86.ptsTo_to_uninit (ab 0) slotBs
          rwa [hSlotLen] at h
        refine X86.Entails.trans (X86.sepConj_mono_left R hUn) ?_
        refine X86.Entails.trans (X86.bupd_frame_r _ R) ?_
        refine X86.bupd_mono ?_
        rw [X86.sepConj_emp]
        refine X86.Entails.trans (X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl) ?_
        sep_perm
      prog_steps; norm_l2
      by_cases hLt : dataLen.toNat < cap.toNat
      · have hGeF : (cap.ule dataLen) = false := by
          simp only [BitVec.ule, decide_eq_false_iff_not]; omega
        simp only [hGeF, Bool.false_eq_true, ↓reduceIte]
        prog_steps
        refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
          (sym := 2) (cc := ccSysv6)
          (spec := (memcpyGenericFnSpec (bufPtr + len1) dataPtr dataLen Pmid Q memcpyStackNeed tls).spec)
          (F := X86.ptsTo selfPtr .full (AsmCore.leBytes64 cap) ∗
                X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
                X86.ptsTo (selfPtr + 0x10#64) .full (AsmCore.leBytes64 len1) ∗
                X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
                X86.ptsTo (ab 0) .full slotBs)
          (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
          (Or.inr (Or.inl ⟨rfl, rfl, hLt, rfl⟩)) ?_ ?_
        · change _ ⊢ (_ ∗ _)
          dsimp only [memcpyGenericFnSpec, envGetList, envGet]
          simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          refine X86.Entails.trans (by sep_perm : _ ⊢
            (Pmid ∗ (X86.ptsTo selfPtr .full (AsmCore.leBytes64 cap) ∗
                     X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
                     X86.ptsTo (selfPtr + 0x10#64) .full (AsmCore.leBytes64 len1) ∗
                     X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
                     X86.ptsTo (ab 0) .full slotBs))) ?_
          refine X86.sepConj_mono_left _ ?_
          exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial⟩ X86.Entails.rfl
        · intro rets
          change (_ ∗ _) ⊢ _
          dsimp only [memcpyGenericFnSpec]
          refine X86.Entails.trans (by sep_perm : _ ⊢
            (⌜rets = [.int .w64 (bufPtr + len1)]⌝ ∗
             (Q ∗ X86.ptsTo selfPtr .full (AsmCore.leBytes64 cap) ∗
              X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
              X86.ptsTo (selfPtr + 0x10#64) .full (AsmCore.leBytes64 len1) ∗
              X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
              X86.ptsTo (ab 0) .full slotBs))) ?_
          refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
          prog_steps
          dsimp only [postFn]
          simp only [hLt, ↓reduceIte]
          unfold X86.ptsToU64
          refine X86.Entails.trans ?_ (hReclaim _)
          refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo (ab 0) .full slotBs ∗ _)) ?_
          exact X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left rfl (by sep_perm))
      · have hGe : cap.toNat ≤ dataLen.toNat := Nat.le_of_not_lt hLt
        have hGeT : (cap.ule dataLen) = true := by
          simp only [BitVec.ule, decide_eq_true_eq]; omega
        simp only [hGeT, ↓reduceIte]
        prog_steps
        refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
          (sym := 3) (cc := ccSysv6)
          (spec := (stdoutRawWriteAllOkFnSpec dataPtr dataLen Pmid Q writeStackNeed tls).spec)
          (F := X86.ptsTo selfPtr .full (AsmCore.leBytes64 cap) ∗
                X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
                X86.ptsTo (selfPtr + 0x10#64) .full (AsmCore.leBytes64 len1) ∗
                X86.ptsTo (selfPtr + 0x18#64) .full [1#8] ∗
                X86.ptsTo (ab 0) .full slotBs)
          (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
          (Or.inr (Or.inr ⟨rfl, rfl, hGe, rfl⟩)) ?_ ?_
        · change _ ⊢ (_ ∗ _)
          dsimp only [stdoutRawWriteAllOkFnSpec, envGetList, envGet]
          simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          refine X86.Entails.trans (by sep_perm : _ ⊢
            (Pmid ∗ (X86.ptsTo selfPtr .full (AsmCore.leBytes64 cap) ∗
                     X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
                     X86.ptsTo (selfPtr + 0x10#64) .full (AsmCore.leBytes64 len1) ∗
                     X86.ptsTo (selfPtr + 0x18#64) .full [1#8] ∗
                     X86.ptsTo (ab 0) .full slotBs))) ?_
          refine X86.sepConj_mono_left _ ?_
          exact X86.pure_sepConj_intro_left ⟨trivial, trivial⟩ X86.Entails.rfl
        · intro rets
          change (_ ∗ _) ⊢ _
          dsimp only [stdoutRawWriteAllOkFnSpec]
          refine X86.Entails.trans (by sep_perm : _ ⊢
            (⌜rets = [.int .w64 0#64]⌝ ∗
             (Q ∗ X86.ptsTo selfPtr .full (AsmCore.leBytes64 cap) ∗
              X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
              X86.ptsTo (selfPtr + 0x10#64) .full (AsmCore.leBytes64 len1) ∗
              X86.ptsTo (selfPtr + 0x18#64) .full [1#8] ∗
              X86.ptsTo (ab 0) .full slotBs))) ?_
          refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
          prog_steps
          dsimp only [postFn]
          simp only [hLt, ↓reduceIte]
          unfold X86.ptsToU64
          refine X86.Entails.trans ?_ (hReclaim _)
          refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo (ab 0) .full slotBs ∗ _)) ?_
          exact X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left rfl (by sep_perm))
    unfold X86.ptsToU64
    prog_steps
    rename_i slotVal hSlotTy
    by_cases hFits : dataLen.toNat ≤ cap.toNat - len.toNat
    · have hCond : (BitVec.ule dataLen (cap - len)) = true := by
        simp only [BitVec.ule, BitVec.toNat_sub, decide_eq_true_eq]
        have hSub : (2 ^ 64 - len.toNat + cap.toNat) % 2 ^ 64 = cap.toNat - len.toNat := by
          have h1 : 2 ^ 64 - len.toNat + cap.toNat = 2 ^ 64 + (cap.toNat - len.toNat) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [hCond, ↓reduceIte]
      rcases hNoFlush hFits with ⟨hLenEq, hEnt⟩
      rw [← hLenEq]
      refine X86.Entails.trans (by sep_perm : _ ⊢ (P ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hEnt) ?_
      refine X86.Entails.trans ?_
        (hBlk3 _ (encodeLE_w64_len_swc _ ‹_›) _ _ _ _)
      sep_perm
    · have hNeedFlush : cap.toNat - len.toNat < dataLen.toNat := Nat.lt_of_not_ge hFits
      have hCond : (BitVec.ule dataLen (cap - len)) = false := by
        simp only [BitVec.ule, BitVec.toNat_sub, decide_eq_false_iff_not]
        have hSub : (2 ^ 64 - len.toNat + cap.toNat) % 2 ^ 64 = cap.toNat - len.toNat := by
          have h1 : 2 ^ 64 - len.toNat + cap.toNat = 2 ^ 64 + (cap.toNat - len.toNat) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      prog_steps
      refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
        (sym := 1) (cc := ccSysv6Ret2) (spec := flushRet2Spec)
        (F := X86.ptsTo (ab 0) .full (Val.encodeLE MemW.w64 slotVal))
        (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
        (Or.inl ⟨rfl, rfl, hNeedFlush, rfl⟩) ?_ ?_
      · change _ ⊢ (_ ∗ _)
        dsimp only [flushRet2Spec, flushSpec, flushBufOkFnSpec, envGetList, envGet]
        norm_l2
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine X86.Entails.trans (by unfold X86.ptsToU64; sep_perm : _ ⊢
          ((X86.ptsToU64 selfPtr .full cap ∗ X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
            X86.ptsToU64 (selfPtr + 0x10#64) .full len ∗
            X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ P) ∗
           X86.ptsTo (ab 0) .full (Val.encodeLE MemW.w64 slotVal))) ?_
        refine X86.sepConj_mono_left _ ?_
        exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
      · intro rets
        change (_ ∗ _) ⊢ _
        dsimp only [flushRet2Spec, flushSpec, flushBufOkFnSpec]
        match rets with
        | [r0, _] =>
          dsimp only
          refine X86.Entails.trans (by sep_perm : _ ⊢
            (⌜[r0] = [.int .w64 0#64]⌝ ∗
             (X86.ptsToU64 selfPtr .full cap ∗ X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
              X86.ptsToU64 (selfPtr + 0x10#64) .full len1 ∗
              X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ Pmid ∗
              X86.ptsTo (ab 0) .full (Val.encodeLE MemW.w64 slotVal)))) ?_
          refine X86.pure_sepConj_elim_left fun hRets => ?_; injection hRets with hR0; subst hR0
          unfold X86.ptsToU64
          prog_steps
          simp only [L2.Fact.stepOp, L2.opMapVars, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
            List.length_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, ↓reduceDIte, evalCmpPred, L2.cmpPredInvert, BitVec.and_self,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          refine X86.Entails.trans ?_
            (hBlk3 _ (encodeLE_w64_len_swc slotVal hSlotTy) _ _ _ _)
          sep_perm
        | [] | [_] | _ :: _ :: _ :: _ =>
          exact X86.pure_sepConj_elim_left False.elim
  · exact X86.pure_elim False.elim

/-- `FnSpec` for `<StdoutLock as fmt::Write>::write_str` (`Ok` path, parametric stack). -/
@[expose] def stdoutLockFmtWriteStrFnSpec (holderPtr lockPtr strPtr strLen : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec :=
  adapterStdoutLockWriteStrFnSpec holderPtr lockPtr strPtr strLen P Q stackNeed tls

set_option maxRecDepth 4000 in
/-- Tight-stack ProofLib V5 proof of `<StdoutLock as fmt::Write>::write_str` (`Ok` path). -/
theorem stdoutLockFmtWriteStr_tight_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (holderPtr lockPtr strPtr strLen : BitVec 64)
    (P Q : X86.SepProp) (writeStackNeed stackNeed : Nat)
    (hStackMin : 256 ≤ stackNeed)
    (hWriteStack : writeStackNeed + 48 ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hWriteDef : pl.isUndefWeakTarget (.sym stdoutLockWriteAllSym false) = false)
    (hWriteGot : ctx ⊢ GotSlotFrozen pl (.sym stdoutLockWriteAllSym false))
    (hDropDef : pl.isUndefWeakTarget (.sym customOwnerDropSym false) = false)
    (hDropGot : ctx ⊢ GotSlotFrozen pl (.sym customOwnerDropSym false))
    (hWrite : FnSpecAt runCfg (pl.symAddr stdoutLockWriteAllSym) ctx
      (writeAllOkFnSpec lockPtr strPtr strLen P Q writeStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6AtomId) ctx
      (stdoutLockFmtWriteStrFnSpec holderPtr lockPtr strPtr strLen P Q stackNeed tls) := by
  let cert := { rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert with
    stackNeed := stackNeed }
  have hCertOk : checkX86AtomCert cert .erased = true :=
    checkX86AtomCert_mono_stackNeed
      rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert_ok
      hStackMin
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6AtomId
        else if s = 1 then pl.symAddr stdoutLockWriteAllSym
        else pl.symAddr customOwnerDropSym
      calls := fun s cId sp =>
        s = 1 ∧ cId = ccSysv6 ∧ sp = (writeAllOkFnSpec lockPtr strPtr strLen P Q writeStackNeed tls).spec
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then stackNeed else if s = 1 then writeStackNeed else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0 cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6_swc
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, rfl⟩
      rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6_swc] at hLk
      cases hLk; exact hWrite
    · exact x86LowerCert_of_check_ext (cert := cert) (cc := sysv6Cc) lookup_ccSysv6_swc hCertOk
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [cert, rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact ⟨hWriteDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hDropDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc hGotFlag => by
            simp only [cert, rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym stdoutLockWriteAllSym false)) =
                  AsmCore.leBytes64 (envCtx.symAddr 1) := by
                rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
              have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym stdoutLockWriteAllSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym stdoutLockWriteAllSym false))) := hWriteGot
              rw [hBytes] at hGot; exact hGot
            · have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false)) =
                  AsmCore.leBytes64 (envCtx.symAddr 2) := by
                rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
              have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym customOwnerDropSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false))) := hDropGot
              rw [hBytes] at hGot; exact hGot
          calleeStacks := fun c hc => by
            simp only [cert, rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · simpa [env, cert,
                rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert] using hWriteStack
            · simp [env, cert,
                rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert]; omega
          dataRefAddrs := fun _ hd => by
            simp [cert, rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert] at hd
          dataRefGotSlots := fun _ hd _ => by
            simp [cert, rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert] at hd
          callIndSound := fun hCI => by cases hCI
          switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6_swc fun args => ?_
  dsimp only [stdoutLockFmtWriteStrFnSpec, adapterStdoutLockWriteStrFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl; rcases h2.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    let allocaR : X86.SepProp := midAllocaRes x86V4Arch.logic cert.toMidFn.fn.allocas ab
    unfold X86.ptsToU64
    prog_steps
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 1) (cc := ccSysv6)
      (spec := (writeAllOkFnSpec lockPtr strPtr strLen P Q writeStackNeed tls).spec)
      (F := X86.ptsTo holderPtr .full (AsmCore.leBytes64 lockPtr) ∗ allocaR)
      (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
      ⟨rfl, rfl, rfl⟩ ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [writeAllOkFnSpec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (P ∗ (X86.ptsTo holderPtr .full (AsmCore.leBytes64 lockPtr) ∗ allocaR))) ?_
      refine X86.sepConj_mono_left _ ?_
      exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial⟩ X86.Entails.rfl
    · intro rets
      change (_ ∗ _) ⊢ _
      dsimp only [writeAllOkFnSpec]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜rets = [.int .w64 0#64]⌝ ∗
         (Q ∗ X86.ptsTo holderPtr .full (AsmCore.leBytes64 lockPtr) ∗ allocaR))) ?_
      refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
      prog_steps
      simp only [BitVec.and_self]
      refine X86.Entails.trans ?_ (X86.bupd_intro _)
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (allocaR ∗ (X86.ptsTo holderPtr .full (AsmCore.leBytes64 lockPtr) ∗ Q))) ?_
      refine X86.sepConj_mono_right _ ?_
      exact X86.pure_sepConj_intro_left (by decide) X86.Entails.rfl
  · exact X86.pure_elim False.elim

-- ═════════════════════════════════════════════════════════════════════════════
-- 3. `std::sys::stdio::unix::Stdout::write_all` & `BufWriter::flush_buf`
-- ═════════════════════════════════════════════════════════════════════════════

/-- Generic `FnSpec` for POSIX `write(1, ptr, len)` returning `1 ≤ n ≤ len` bytes written. -/
@[expose] def posixWriteStdoutFnSpec (ptr len : BitVec 64)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, _, _, _] =>
          ⌜a0 = 1#64 ∧ a1 = ptr ∧ a2 = len ∧ 0 < len.toNat⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ n : BitVec 64,
          ⌜rets = [.int .w64 n] ∧ 1 ≤ n.toNat ∧ n.toNat ≤ len.toNat⌝ ∗ Q n }

/-- Generic `FnSpec` for zero-length `memmove(dst, src, 0)` (no-op returning `dst`). -/
@[expose] def memmoveZeroFnSpec (dst src : BitVec 64)
    (P : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, _, _, _] =>
          ⌜a0 = dst ∧ a1 = src ∧ a2 = 0#64⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 dst]⌝ ∗ P }

/-- Placement-generic ProofLib V5 proof of `std::sys::stdio::unix::Stdout::write_all`
    handling arbitrary POSIX partial writes (`1 ≤ n ≤ rem`). -/
theorem unixStdoutWriteAll_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (dataPtr dataLen : BitVec 64)
    (Inv : Nat → X86.SepProp)
    (writeStackNeed stackNeed : Nat)
    (hLenNeNeg : dataLen ≠ 0xffffffffffffffff#64)
    (hStackMin : 256 ≤ stackNeed)
    (hWriteStack : writeStackNeed + 80 ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hWriteDef : pl.isUndefWeakTarget (.sym "write" false) = false)
    (hWriteGot : ctx ⊢ GotSlotFrozen pl (.sym "write" false))
    (hErrnoDef : pl.isUndefWeakTarget (.sym "__errno_location" false) = false)
    (hErrnoGot : ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false))
    (hOsFnDef : pl.isUndefWeakTarget (.sym "_RNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions12OS_FUNCTIONS" false) = false)
    (hOsFnGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions12OS_FUNCTIONS" false))
    (hGetOsDef : pl.isUndefWeakTarget (.sym "_RNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions16get_os_functions" false) = false)
    (hGetOsGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions16get_os_functions" false))
    (hSetOsDef : pl.isUndefWeakTarget (.sym "_RNvNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions13set_functions19set_functions_inner" false) = false)
    (hSetOsGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions13set_functions19set_functions_inner" false))
    (hIdxDef : pl.isUndefWeakTarget (.sym "_RNvNtNtCs9L9tuJX2du2_4core5slice5index16slice_index_fail" false) = false)
    (hIdxGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtCs9L9tuJX2du2_4core5slice5index16slice_index_fail" false))
    (hUnwDef : pl.isUndefWeakTarget (.sym "_Unwind_Resume" false) = false)
    (hPanDef : pl.isUndefWeakTarget (.sym "_RNvNtCs9L9tuJX2du2_4core9panicking16panic_in_cleanup" false) = false)
    (hPanGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtCs9L9tuJX2du2_4core9panicking16panic_in_cleanup" false))
    (hWrite : ∀ (k : Nat), k < dataLen.toNat →
      FnSpecAt runCfg (pl.symAddr "write") ctx
        (posixWriteStdoutFnSpec (dataPtr + BitVec.ofNat 64 k) (dataLen - BitVec.ofNat 64 k)
          (Inv k) (fun n => Inv (k + n.toNat)) writeStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtomId) ctx
      (stdoutRawWriteAllOkFnSpec dataPtr dataLen (Inv 0) (Inv dataLen.toNat) stackNeed tls) := by
  let cert := { rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaCert with
    stackNeed := stackNeed }
  have hCertOk : checkX86AtomCert cert .erased = true :=
    checkX86AtomCert_mono_stackNeed
      rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaCert_ok
      hStackMin
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtomId
        else if s = 1 then pl.symAddr "write"
        else if s = 2 then pl.symAddr "__errno_location"
        else if s = 3 then pl.symAddr "_RNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions12OS_FUNCTIONS"
        else if s = 4 then pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_71AtomId
        else if s = 5 then pl.symAddr "_RNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions16get_os_functions"
        else if s = 6 then pl.symAddr "_RNvNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions13set_functions19set_functions_inner"
        else if s = 7 then pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_381AtomId
        else if s = 8 then pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_861AtomId
        else if s = 9 then pl.symAddr "_RNvNtNtCs9L9tuJX2du2_4core5slice5index16slice_index_fail"
        else if s = 10 then pl.atomAddr rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiaXzZB6mOEP_3stdAtomId
        else if s = 11 then pl.symAddr "_Unwind_Resume"
        else pl.symAddr "_RNvNtCs9L9tuJX2du2_4core9panicking16panic_in_cleanup"
      calls := fun _ _ _ => False
      callsInd := fun addr cId sp =>
        addr = pl.symAddr "write" ∧ cId = ccSysv6Ret2 ∧
        ∃ (k : Nat), k < dataLen.toNat ∧
          let base := (posixWriteStdoutFnSpec (dataPtr + BitVec.ofNat 64 k) (dataLen - BitVec.ofNat 64 k)
            (Inv k) (fun n => Inv (k + n.toNat)) writeStackNeed tls).spec
          sp = { cc := ccSysv6Ret2, pre := base.pre,
                 post := fun args rets => match rets with | [r0, _] => base.post args [r0] | _ => ⌜False⌝ }
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then stackNeed else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0 cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun _ _ _ _ hCall _ => False.elim hCall) lookup_ccSysv6_swc
      (fun envCtx hSym hIndEq hCal => ?_)
    exact x86LowerCert_of_check_ext (cert := cert) (cc := sysv6Cc) lookup_ccSysv6_swc hCertOk
      (calleeStack := env.stackOf)
      { codeLoaded := hCode, noExtern := hNoExt
        calleeAddrs := fun c hc => by
          simp only [cert, rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaCert,
            List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨hErrnoDef, by rw [hSym]; simp [env]; rfl⟩
          · exact ⟨hGetOsDef, by rw [hSym]; simp [env]; rfl⟩
          · exact ⟨hSetOsDef, by rw [hSym]; simp [env]; rfl⟩
          · exact ⟨hIdxDef, by rw [hSym]; simp [env]; rfl⟩
          · exact ⟨rfl, by rw [hSym]; simp [env]⟩
          · exact ⟨hUnwDef, by rw [hSym]; simp [env]; rfl⟩
          · exact ⟨hPanDef, by rw [hSym]; simp [env]; rfl⟩
        calleeSound := fun c _ cc' sp hLk hCall => by
          rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
        calleeGotSlots := fun c hc hGotFlag => by
          simp only [cert, rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaCert,
            List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact gotSlot_to_ptsTo_swc hErrnoGot (by rw [hSym]; simp [env])
          · exact gotSlot_to_ptsTo_swc hGetOsGot (by rw [hSym]; simp [env])
          · exact gotSlot_to_ptsTo_swc hSetOsGot (by rw [hSym]; simp [env])
          · exact gotSlot_to_ptsTo_swc hIdxGot (by rw [hSym]; simp [env])
          · simp at hGotFlag
          · simp at hGotFlag
          · exact gotSlot_to_ptsTo_swc hPanGot (by rw [hSym]; simp [env])
        calleeStacks := fun c hc => by
          simp only [cert, rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaCert,
            List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp [env, cert, rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaCert]; omega)
        dataRefAddrs := fun d hd => by
          simp only [cert, rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaCert,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨hWriteDef, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
          · exact ⟨hOsFnDef, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
          · exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
          · exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
          · exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
          · exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
        dataRefGotSlots := fun d hd hGotFlag => by
          simp only [cert, rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaCert,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
          · exact gotSlot_to_ptsTo_swc hWriteGot (by rw [hSym]; simp [env])
          · exact gotSlot_to_ptsTo_swc hOsFnGot (by rw [hSym]; simp [env])
          · simp at hGotFlag
          · simp at hGotFlag
          · simp at hGotFlag
          · simp at hGotFlag
        callIndSound := fun _ addr cId cc' sp hLk hInd => by
          rw [hIndEq] at hInd
          rcases hInd with ⟨rfl, rfl, k, hk, rfl⟩
          rw [lookup_ccSysv6Ret2_swc] at hLk
          cases hLk
          refine ⟨writeStackNeed, by simp [cert, rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaCert]; omega, ?_⟩
          exact fnSpecAt_sysv6_to_ret2_swc rfl (hWrite k hk)
        switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6_swc fun args => ?_
  dsimp only [stdoutRawWriteAllOkFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    let allocaR : X86.SepProp := midAllocaRes x86V4Arch.logic cert.toMidFn.fn.allocas ab
    let postFn : List Val → X86.SepProp := fun rets =>
      x86V4Arch.logic.bupd (x86V4Arch.logic.sepConj allocaR (⌜rets = [.int .w64 0#64]⌝ ∗ Inv dataLen.toNat))
    have hLoop : ∀ (rem : Nat), ∀ (k : Nat), k + rem = dataLen.toNat → 0 < rem →
        ∀ (p0 p2 p3 p4 : Val),
          (Inv k ∗ allocaR) ⊢
          wpBlockTerm (progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
            .erased env.toV4 env.callCfg cert.toMidFn.fn ab postFn postFn
            (fun o _ => runCfg.onExit o) 3
            [p0, .int .w64 (pl.symAddr "write"), p2, p3, p4,
             .int .w64 (dataPtr + BitVec.ofNat 64 k), .int .w64 (dataLen - BitVec.ofNat 64 k)] := by
      intro rem
      induction rem using Nat.strongRecOn with
      | _ rem ih =>
        intro k hSum hPos p0 p2 p3 p4
        have hkLt : k < dataLen.toNat := by omega
        let baseSpec := (posixWriteStdoutFnSpec (dataPtr + BitVec.ofNat 64 k)
          (dataLen - BitVec.ofNat 64 k) (Inv k) (fun n => Inv (k + n.toNat)) writeStackNeed tls).spec
        let ret2Spec : V4CallSpec X86.SepProp :=
          { cc := ccSysv6Ret2, pre := baseSpec.pre,
            post := fun args rets => match rets with | [r0, _] => baseSpec.post args [r0] | _ => ⌜False⌝ }
        prog_steps
        refine ProofLib.V4.Tactics.wpOps_callInd_erased_rule
          (A := progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
          (envCtx := env.toV4) (cfg := env.callCfg) (ab := ab)
          (onExit := fun o _ => runCfg.onExit o)
          (spec := ret2Spec) (F := allocaR)
          (by
            change env.callsInd (pl.symAddr "write") ccSysv6Ret2 ret2Spec
            exact ⟨rfl, rfl, k, hkLt, rfl⟩)
          ?_ ?_
        · change _ ⊢ (_ ∗ _)
          dsimp only [ret2Spec, baseSpec, posixWriteStdoutFnSpec, envGetList, envGet]
          simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          refine X86.sepConj_mono_left _ ?_
          have hSubPos : 0 < (dataLen - BitVec.ofNat 64 k).toNat := by
            have hlt : k < 2 ^ 64 := Nat.lt_trans hkLt dataLen.isLt
            have hOfNat : (BitVec.ofNat 64 k).toNat = k := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hOfNat]; omega)), hOfNat]; omega
          exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial, hSubPos⟩ X86.Entails.rfl
        · intro rets
          change (_ ∗ _) ⊢ _
          dsimp only [ret2Spec, baseSpec, posixWriteStdoutFnSpec]
          match rets with
          | [r0, r1] =>
            dsimp only
            refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
            refine X86.sepExists_elim fun n => ?_
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (⌜[r0] = [.int .w64 n] ∧ 1 ≤ n.toNat ∧ n.toNat ≤ (dataLen - BitVec.ofNat 64 k).toNat⌝ ∗
                   (Inv (k + n.toNat) ∗ allocaR))) ?_
            refine X86.pure_sepConj_elim_left fun ⟨hR0, hN1, hNLe⟩ => ?_
            injection hR0 with hR0'; subst hR0'
            have hSubNat : (dataLen - BitVec.ofNat 64 k).toNat = rem := by
              have hlt : k < 2 ^ 64 := Nat.lt_trans hkLt dataLen.isLt
              have hOfNat : (BitVec.ofNat 64 k).toNat = k := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hOfNat]; omega)), hOfNat]; omega
            have hNLeRem : n.toNat ≤ rem := hSubNat ▸ hNLe
            have hNNeNeg : n ≠ 0xffffffffffffffff#64 := by
              intro heq; subst heq
              have hDataLt : dataLen.toNat < (0xffffffffffffffff#64 : BitVec 64).toNat := by
                have h1 : dataLen.toNat < 2 ^ 64 := dataLen.isLt
                have h2 : dataLen.toNat ≠ (0xffffffffffffffff#64 : BitVec 64).toNat :=
                  fun h => hLenNeNeg (BitVec.eq_of_toNat_eq h)
                have h3 : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
                omega
              omega
            have hNNeZero : n ≠ 0#64 := by intro heq; subst heq; simp at hN1
            prog_steps
            have hCmpNeg : (n == 0xffffffffffffffff#64) = false := beq_false_of_ne hNNeNeg
            have hCmpZero : (n == 0#64) = false := beq_false_of_ne hNNeZero
            have hUltF : (BitVec.ult (dataLen - BitVec.ofNat 64 k) n) = false := by
              simp only [BitVec.ult, decide_eq_false_iff_not]; omega
            simp only [hCmpNeg, Bool.false_eq_true, ↓reduceIte]
            prog_steps
            change _ ⊢ if ((n &&& n == 0#64) = true) then _ else _
            simp only [BitVec.and_self, hCmpZero, Bool.false_eq_true, ↓reduceIte]
            prog_steps
            change _ ⊢ if ((dataLen - BitVec.ofNat 64 k).ult n = true) then _ else _
            simp only [hUltF, Bool.false_eq_true, ↓reduceIte]
            prog_steps
            change _ ⊢ if ((((dataLen - BitVec.ofNat 64 k) - n) &&& ((dataLen - BitVec.ofNat 64 k) - n) == 0#64) = true) then _ else _
            by_cases hDone : n.toNat = rem
            · have hSub0 : (dataLen - BitVec.ofNat 64 k) - n = 0#64 := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]; simp [hSubNat, hDone]
              have hKEq : k + n.toNat = dataLen.toNat := by omega
              simp only [hSub0, BitVec.and_self, beq_self_eq_true, ↓reduceIte]
              prog_steps
              rw [hKEq]
              refine X86.Entails.trans ?_ (X86.bupd_intro _)
              refine X86.Entails.trans (by sep_perm : _ ⊢ (allocaR ∗ Inv dataLen.toNat)) ?_
              exact X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left rfl X86.Entails.rfl)
            · have hRem'Pos : 0 < rem - n.toNat := by omega
              have hSubNz : ((dataLen - BitVec.ofNat 64 k) - n &&& (dataLen - BitVec.ofNat 64 k) - n == 0#64) = false := by
                rw [BitVec.and_self]; apply beq_false_of_ne; intro heq
                have h0 : ((dataLen - BitVec.ofNat 64 k) - n).toNat = 0 := by rw [heq]; rfl
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))] at h0; omega
              simp only [hSubNz, Bool.false_eq_true, ↓reduceIte]
              have hPtrEq : dataPtr + BitVec.ofNat 64 k + n = dataPtr + BitVec.ofNat 64 (k + n.toNat) := by
                rw [BitVec.add_assoc]; congr 1
                apply BitVec.eq_of_toNat_eq
                have hlt1 : k < 2 ^ 64 := Nat.lt_trans hkLt dataLen.isLt
                have hlt2 : k + n.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) dataLen.isLt
                simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
              have hLenEq : (dataLen - BitVec.ofNat 64 k) - n = dataLen - BitVec.ofNat 64 (k + n.toNat) := by
                apply BitVec.eq_of_toNat_eq
                have hlt2 : k + n.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) dataLen.isLt
                have hOf2 : (BitVec.ofNat 64 (k + n.toNat)).toNat = k + n.toNat := by
                  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hSubNat]; omega)), hSubNat,
                  BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hOf2]; omega)), hOf2]; omega
              change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 3
                [_, Val.int W.w64 (pl.symAddr "write"), _, _, _,
                 Val.int W.w64 (dataPtr + BitVec.ofNat 64 k + n),
                 Val.int W.w64 ((dataLen - BitVec.ofNat 64 k) - n)]
              rw [hPtrEq, hLenEq]
              exact ih (rem - n.toNat) (by omega) (k + n.toNat) (by omega) hRem'Pos _ _ _ _
          | [] | [_] | _ :: _ :: _ :: _ =>
            exact X86.pure_sepConj_elim_left False.elim
    prog_steps
    by_cases hZero : dataLen = 0#64
    · subst hZero
      simp only [BitVec.and_self, beq_self_eq_true, ↓reduceIte]
      prog_steps
      refine X86.Entails.trans ?_ (X86.bupd_intro _)
      refine X86.Entails.trans (by sep_perm : _ ⊢ (allocaR ∗ Inv 0)) ?_
      exact X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left rfl X86.Entails.rfl)
    · have hNz : (dataLen &&& dataLen == 0#64) = false := by
        rw [BitVec.and_self]; exact beq_false_of_ne hZero
      simp only [hNz, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hPos : 0 < dataLen.toNat :=
        Nat.pos_of_ne_zero fun h0 => hZero (BitVec.eq_of_toNat_eq (by simpa using h0))
      have hSym1 : (progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o)).symAddr env.toV4 1 =
          pl.symAddr "write" := rfl
      rw [hSym1]
      have hLoop0 := hLoop dataLen.toNat 0 (by omega) hPos
      simp only [BitVec.add_zero, BitVec.sub_zero] at hLoop0
      exact hLoop0 _ _ _ _
  · exact X86.pure_elim False.elim

end

end VerifiedLibraries.RustStdX86
