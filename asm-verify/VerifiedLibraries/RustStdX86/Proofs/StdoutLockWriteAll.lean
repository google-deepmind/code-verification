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
public import VerifiedLibraries.RustStdX86.Proofs.StdoutWriteChain
public import VerifiedLibraries.RustStdX86.Proofs.StdoutWriteChain2

import ProofLib.Core.V4.Tactics.Call
import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.Core.V4.WP.Algebra
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers
import VerifiedLibraries.RustStdX86.Generated.RustStdX86StdoutCerts
import VerifiedLibraries.RustStdX86.Proofs.MemchrLeaves
import VerifiedLibraries.RustStdX86.Proofs.OnceLeaves
import VerifiedLibraries.RustStdX86.Proofs.StepCommon

/-!
# Verified `<StdoutLock as Write>::write_all` (`VerifiedLibraries.RustStdX86.Proofs.StdoutLockWriteAll`)

Placement-generic tight-stack ProofLib V5 proof of `<std::io::stdio::StdoutLock as Write>::write_all`
(`stdoutLockWriteAll_fnSpecAt`), plus turnkey composition (`stdoutLockWriteAll_end_to_end_fnSpecAt`
and `stdoutLockFmtWriteStr_end_to_end_fnSpecAt`) wiring `memrchr`, `BufWriter::flush_buf`,
`unix::Stdout::write_all`, `BufWriter::write_all_cold`, and `memcpy`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Generated.RustStdX86StdoutCerts
open scoped X86.SepNotation

private theorem lookup_ccSysv6_slwa :
    x86CertCallConvTable.lookup ccSysv6 = some sysv6Cc := rfl

private theorem lookup_ccSysv6Ret2_slwa :
    x86CertCallConvTable.lookup ccSysv6Ret2 = some sysv6Ret2Cc := rfl

private theorem gotSlot_to_ptsTo_slwa {pl : LinkPlacement} {ctx : X86.SepProp}
    {sym : String} {addr : BitVec 64}
    (hGot : ctx ⊢ GotSlotFrozen pl (.sym sym false)) (hEq : pl.symAddr sym = addr) :
    ctx ⊢ X86.ptsTo (pl.gotSlot (.sym sym false)) .discarded (AsmCore.leBytes64 addr) := by
  have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym sym false)) = AsmCore.leBytes64 addr := by
    rw [← hEq]; rfl
  rw [← hBytes]; exact hGot

private theorem sep_ite_true_slwa {b : Bool} {P A B : X86.SepProp}
    (hb : b = true) (h : P ⊢ A) : P ⊢ (if b = true then A else B) := by
  rw [hb]; simpa using h

private theorem sep_ite_false_slwa {b : Bool} {P A B : X86.SepProp}
    (hb : b = false) (h : P ⊢ B) : P ⊢ (if b = true then A else B) := by
  rw [hb]; simpa using h

private theorem encodeLE_w64_len_slwa (v : Val) (hty : v.ty = .int .w64) :
    (Val.encodeLE .w64 v).length = 8 := by
  cases v with
  | int w bv => cases hty; simp [Val.encodeLE, AsmCore.leBytes64]
  | bool _ | v128 _ => simp [Val.ty] at hty

private theorem wpOps_rmwAtm_add_w64_slwa
    {A : V4Arch X86.SepProp} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {aIdx vIdx : VarId} {ops : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {P : X86.SepProp}
    {addr oldVal delta : BitVec 64}
    (hAddr : (envGet env aIdx).as64 = addr)
    (hVal : envGet env vIdx = .int .w64 delta)
    (hK : (X86.ptsTo addr .full (AsmCore.leBytes64 (oldVal + delta)) ∗ P) ⊢
      wpOps A .erased envCtx cfg ab onExit ops (.int .w64 oldVal :: env) k)
    (hLogic : A.logic = x86V4Arch.logic) :
    (X86.ptsTo addr .full (AsmCore.leBytes64 oldVal) ∗ P) ⊢
      wpOps A .erased envCtx cfg ab onExit (.rmwAtm .add .w64 .seqCst aIdx vIdx :: ops) env k := by
  have hStep : wpOps A .erased envCtx cfg ab onExit (.rmwAtm .add .w64 .seqCst aIdx vIdx :: ops) env k =
      wpOp A .erased envCtx cfg ab onExit (.rmwAtm .add .w64 .seqCst aIdx vIdx) env
        (fun env' => wpOps A .erased envCtx cfg ab onExit ops env' k) := rfl
  rw [hStep, wpOp_rmwAtm_erased_eq]
  dsimp only
  rw [hAddr, hVal]
  change (X86.ptsTo addr .full (AsmCore.leBytes64 oldVal) ∗ P) ⊢
    A.logic.sepExistsT (fun bs : List (BitVec 8) =>
      A.logic.sepConj (A.logic.pure (bs.length = 8))
        (A.logic.sepConj (A.logic.ptsTo addr .full bs)
          (A.logic.sepImp
            (A.logic.ptsTo addr .full (Val.encodeLE .w64 (evalRmwVal .add .w64 (Val.decodeLE .w64 bs) (.int .w64 delta))))
            (wpOps A .erased envCtx cfg ab onExit ops (Val.decodeLE .w64 bs :: env) k))))
  rw [hLogic]
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (AsmCore.leBytes64 oldVal))
  have hLen : (AsmCore.leBytes64 oldVal).length = 8 := by simp [AsmCore.leBytes64]
  have hDec : Val.decodeLE .w64 (AsmCore.leBytes64 oldVal) = .int .w64 oldVal :=
    Val.decodeLE_encodeLE (w := .w64) (v := .int .w64 oldVal) rfl
  have hEnc : Val.encodeLE .w64 (evalRmwVal .add .w64 (.int .w64 oldVal) (.int .w64 delta)) =
      AsmCore.leBytes64 (oldVal + delta) := rfl
  rw [hDec, hEnc]
  refine X86.pure_sepConj_intro_left hLen ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.sepImp_intro ?_
  change (P ∗ X86.ptsTo addr .full (AsmCore.leBytes64 (oldVal + delta))) ⊢ _
  exact X86.Entails.trans (by sep_perm) hK

private theorem ptsTo_split_prefix_slwa {addr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {k : Nat} (hk : k ≤ bs.length) (hLt64 : bs.length ≤ 2 ^ 64) :
    X86.ptsTo addr dq bs =
      (X86.ptsTo addr dq (bs.take k) ∗
       X86.ptsTo (addr + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  have hLen : (bs.take k).length = k := by simp [List.length_take, Nat.min_eq_left hk]
  have h := X86.ptsTo_append (addr := addr) (q := dq) (bs1 := bs.take k) (bs2 := bs.drop k)
    (by simp [List.length_take, List.length_drop]; omega)
  rw [List.take_append_drop, hLen] at h
  exact h

private theorem ptsTo_split_window_slwa {addr : BitVec 64} {dq : Dfrac}
    {raw : List (BitVec 8)} {off len : Nat}
    (hBnd : off + len ≤ raw.length) (hLt64 : raw.length ≤ 2 ^ 64) :
    X86.ptsTo addr dq raw =
      (X86.ptsTo addr dq (raw.take off) ∗
       X86.ptsTo (addr + BitVec.ofNat 64 off) dq ((raw.drop off).take len) ∗
       X86.ptsTo (addr + BitVec.ofNat 64 (off + len)) dq (raw.drop (off + len))) := by
  rw [ptsTo_split_prefix_slwa (k := off) (by omega) hLt64]
  rw [ptsTo_split_prefix_slwa (addr := addr + BitVec.ofNat 64 off) (bs := raw.drop off) (k := len)
    (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega)]
  rw [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add]

public section

-- ═════════════════════════════════════════════════════════════════════════════
-- 1. Pure `BufWriter` / `LineWriter` Capacity-Aware Step Model
-- ═════════════════════════════════════════════════════════════════════════════

/-- Pure capacity-aware step of `BufWriter<StdoutRaw>::write_all`. -/
@[expose] def bufWriterStep (cap : Nat) (outBytes bufBytes bs : List (BitVec 8)) :
    List (BitVec 8) × List (BitVec 8) :=
  if bs.length ≤ cap - bufBytes.length then
    if bs.length < cap then (outBytes, bufBytes ++ bs)
    else (outBytes ++ bs, [])
  else if bs.length < cap then (outBytes ++ bufBytes, bs)
  else (outBytes ++ bufBytes ++ bs, [])

/-- Pure capacity-aware step of `LineWriter<StdoutRaw>::write_all`: flushes through the
    last `'\n'` (if any) and buffers or directly writes the remaining bytes under capacity `cap`. -/
@[expose] def lineWriterStepCap (cap : Nat) (outBytes bufBytes bs : List (BitVec 8)) :
    List (BitVec 8) × List (BitVec 8) :=
  match findLastByte bs NEWLINE_BYTE with
  | some idx =>
    bufWriterStep cap (outBytes ++ bufBytes ++ bs.take (idx + 1)) [] (bs.drop (idx + 1))
  | none =>
    bufWriterStep cap outBytes bufBytes bs

theorem bufWriterStep_concat (cap : Nat) (outBytes bufBytes bs : List (BitVec 8))
    (hBufLe : bufBytes.length ≤ cap) :
    (bufWriterStep cap outBytes bufBytes bs).1 ++ (bufWriterStep cap outBytes bufBytes bs).2 =
      outBytes ++ bufBytes ++ bs := by
  unfold bufWriterStep
  by_cases h1 : bs.length ≤ cap - bufBytes.length
  · simp only [h1, ↓reduceIte]
    by_cases h2 : bs.length < cap
    · simp [h2, List.append_assoc]
    · simp only [h2, ↓reduceIte]
      have hEmpty : bufBytes = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hEmpty; simp
  · simp only [h1, ↓reduceIte]
    by_cases h3 : bs.length < cap
    · simp [h3, List.append_assoc]
    · simp [h3, List.append_assoc]

theorem lineWriterStepCap_concat (cap : Nat) (outBytes bufBytes bs : List (BitVec 8))
    (hBufLe : bufBytes.length ≤ cap) :
    (lineWriterStepCap cap outBytes bufBytes bs).1 ++
      (lineWriterStepCap cap outBytes bufBytes bs).2 =
      outBytes ++ bufBytes ++ bs := by
  unfold lineWriterStepCap
  cases hFind : findLastByte bs NEWLINE_BYTE with
  | none => exact bufWriterStep_concat cap outBytes bufBytes bs hBufLe
  | some idx =>
    have h := bufWriterStep_concat cap (outBytes ++ bufBytes ++ bs.take (idx + 1)) []
      (bs.drop (idx + 1)) (Nat.zero_le _)
    simpa [List.append_assoc, List.take_append_drop] using h

theorem lineWriterStepCap_inv (cap : Nat) (outBytes bufBytes bs : List (BitVec 8))
    (hInv : LineWriterBufInv cap bufBytes) :
    LineWriterBufInv cap (lineWriterStepCap cap outBytes bufBytes bs).2 := by
  rcases hInv with ⟨hLen, hNoNl⟩
  unfold lineWriterStepCap
  cases hFind : findLastByte bs NEWLINE_BYTE with
  | none =>
    have hNoBs : ∀ b ∈ bs, b ≠ NEWLINE_BYTE := by
      intro b hb
      rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩
      exact findLastByte_none_props hFind i hi
    unfold bufWriterStep
    by_cases h1 : bs.length ≤ cap - bufBytes.length
    · simp only [h1, ↓reduceIte]
      by_cases h2 : bs.length < cap
      · simp only [h2, ↓reduceIte]
        refine ⟨by simp; omega, fun b hb => ?_⟩
        rcases List.mem_append.mp hb with h | h
        · exact hNoNl b h
        · exact hNoBs b h
      · simp only [h2, ↓reduceIte]; exact LineWriterBufInv_init cap
    · simp only [h1, ↓reduceIte]
      by_cases h3 : bs.length < cap
      · simp only [h3, ↓reduceIte]; exact ⟨by omega, hNoBs⟩
      · simp only [h3, ↓reduceIte]; exact LineWriterBufInv_init cap
  | some idx =>
    obtain ⟨hIdxLt, _, hAfter⟩ := findLastByte_some_props hFind
    have hNoDrop : ∀ b ∈ bs.drop (idx + 1), b ≠ NEWLINE_BYTE := by
      intro b hb
      rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩
      rw [List.getElem_drop]
      exact hAfter (idx + 1 + i) (by simp [List.length_drop] at hi; omega) (by omega)
    unfold bufWriterStep
    by_cases h1 : (bs.drop (idx + 1)).length ≤ cap - ([] : List (BitVec 8)).length
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (bs.drop (idx + 1)).length < cap
      · simp only [h2, ↓reduceIte]
        exact ⟨by simp only [List.nil_append]; exact Nat.le_of_lt h2, fun b hb => by simpa using hNoDrop b hb⟩
      · simp only [h2, ↓reduceIte]; exact LineWriterBufInv_init cap
    · simp only [h1, ↓reduceIte]
      by_cases h3 : (bs.drop (idx + 1)).length < cap
      · simp only [h3, ↓reduceIte]; exact ⟨Nat.le_of_lt h3, hNoDrop⟩
      · simp only [h3, ↓reduceIte]; exact LineWriterBufInv_init cap

-- ═════════════════════════════════════════════════════════════════════════════
-- 2. `StdoutLock` Buffer + Output Stream State Resource
-- ═════════════════════════════════════════════════════════════════════════════

/-- Backing memory of a `cap`-byte buffer at `bufPtr` whose active prefix is `bufBytes`. -/
@[expose] def stdoutBufMem (bufPtr : BitVec 64) (cap : Nat) (bufBytes : List (BitVec 8)) :
    X86.SepProp :=
  ∃ₛ raw : List (BitVec 8), ⌜raw.length = cap ∧ raw.take bufBytes.length = bufBytes⌝ ∗
    X86.ptsTo bufPtr .full raw

/-- Combined `RefCell<LineWriter<StdoutRaw>>` + backing buffer + stdout stream state. -/
@[expose] def stdoutLockBufState (lockPtr cap bufPtr : BitVec 64)
    (Out : List (BitVec 8) → X86.SepProp) (outBytes bufBytes : List (BitVec 8)) : X86.SepProp :=
  X86.ptsToU64 (lockPtr + 0x10#64) .full 0#64 ∗
  X86.ptsToU64 (lockPtr + 0x18#64) .full cap ∗
  X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
  X86.ptsToU64 (lockPtr + 0x28#64) .full (BitVec.ofNat 64 bufBytes.length) ∗
  X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
  stdoutBufMem bufPtr cap.toNat bufBytes ∗
  Out outBytes

/-- Symbol name for `BufWriter<StdoutRaw>::write_all_cold`. -/
@[expose] def stdoutWriteAllColdSym : String :=
  "_RNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBa_"

end

-- ═════════════════════════════════════════════════════════════════════════════
-- 3. ProofLib V5 Proof of `<StdoutLock as Write>::write_all`
-- ═════════════════════════════════════════════════════════════════════════════

private theorem val_eq_int_w64_slwa {v : Val} (h : v.ty = .int .w64) :
    ∃ bv : BitVec 64, v = .int .w64 bv := by
  cases v with
  | int w bv => cases h; exact ⟨bv, rfl⟩
  | bool _ | v128 _ => simp [Val.ty] at h

private abbrev slwaFn : V4Fn :=
  L2.raiseFn .erased rNvXsi_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allL1Fn {}

private def slwaPostFn (ab : AllocaId → BitVec 64)
    (holderPtr lockPtr cap bufPtr dataPtr : BitVec 64) (dqData : Dfrac)
    (Out : List (BitVec 8) → X86.SepProp) (bs : List (BitVec 8))
    (step : List (BitVec 8) × List (BitVec 8)) : List Val → X86.SepProp :=
  fun rets =>
    |==> ((⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 8 ∗ X86.emp)) ∗
      (⌜rets = [.int .w64 0#64]⌝ ∗
       X86.ptsToU64 holderPtr .full lockPtr ∗
       stdoutLockBufState lockPtr cap bufPtr Out step.1 step.2 ∗
       X86.ptsTo dataPtr dqData bs))

private theorem slwa_l2_cc :
    slwaFn.cc = ccSysv6 :=
  (L2.raiseFn_meta .erased
    rNvXsi_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allL1Fn {}).1

private theorem slwa_l2_entry :
    slwaFn.entry = 0 :=
  (L2.raiseFn_meta .erased
    rNvXsi_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allL1Fn {}).2.1

private theorem slwa_l2_allocas :
    slwaFn.allocas = [{ size := 8, align := 8 }] :=
  (L2.raiseFn_meta .erased
    rNvXsi_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allL1Fn {}).2.2

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, evalBinOp, evalCmpPred, L2.cmpPredInvert])

/-- Local helper: split `stdoutBufMem` to update bytes `[off .. off + chunk.length]` via `memcpy`. -/
private theorem stdoutBufMem_write_slice {bufPtr : BitVec 64} {cap : Nat}
    {bufBytes chunk : List (BitVec 8)}
    (hFit : bufBytes.length + chunk.length ≤ cap) (hCap64 : cap ≤ 2 ^ 64) :
    stdoutBufMem bufPtr cap bufBytes ⊢
      ∃ₛ pre dstOld suf : List (BitVec 8),
        ⌜pre.length = bufBytes.length ∧ pre = bufBytes ∧
         dstOld.length = chunk.length ∧
         suf.length = cap - (bufBytes.length + chunk.length)⌝ ∗
        X86.ptsTo bufPtr .full pre ∗
        X86.ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full dstOld ∗
        X86.ptsTo (bufPtr + BitVec.ofNat 64 (bufBytes.length + chunk.length)) .full suf := by
  unfold stdoutBufMem
  refine X86.sepExists_elim fun raw => ?_
  refine X86.pure_sepConj_elim_left fun ⟨hRawLen, hTake⟩ => ?_
  rw [ptsTo_split_window_slwa (off := bufBytes.length) (len := chunk.length) (by omega) (by omega)]
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (raw.take bufBytes.length))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ ((raw.drop bufBytes.length).take chunk.length))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (raw.drop (bufBytes.length + chunk.length)))
  refine X86.pure_sepConj_intro_left ?_ X86.Entails.rfl
  refine ⟨by simp [List.length_take, Nat.min_eq_left (by omega : bufBytes.length ≤ raw.length)],
    hTake,
    by simp [List.length_take, List.length_drop, Nat.min_eq_left (by omega : chunk.length ≤ raw.length - bufBytes.length)],
    by simp [List.length_drop]; omega⟩

private theorem stdoutBufMem_recombine_slice {bufPtr : BitVec 64} {cap : Nat}
    {bufBytes chunk suf : List (BitVec 8)}
    (hFit : bufBytes.length + chunk.length ≤ cap) (hCap64 : cap ≤ 2 ^ 64)
    (hSufLen : suf.length = cap - (bufBytes.length + chunk.length)) :
    (X86.ptsTo bufPtr .full bufBytes ∗
     X86.ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full chunk ∗
     X86.ptsTo (bufPtr + BitVec.ofNat 64 (bufBytes.length + chunk.length)) .full suf) ⊢
      stdoutBufMem bufPtr cap (bufBytes ++ chunk) := by
  unfold stdoutBufMem
  let raw' := bufBytes ++ chunk ++ suf
  have hLen' : raw'.length = cap := by simp [raw', hSufLen]; omega
  have hTake' : raw'.take (bufBytes ++ chunk).length = bufBytes ++ chunk := by
    dsimp only [raw']; exact List.take_left
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ raw')
  refine X86.pure_sepConj_intro_left ⟨hLen', hTake'⟩ ?_
  have hSplit := ptsTo_split_window_slwa (addr := bufPtr) (dq := .full) (raw := raw')
    (off := bufBytes.length) (len := chunk.length) (by omega) (by omega)
  have h1 : raw'.take bufBytes.length = bufBytes := by
    simp [raw', List.append_assoc]
  have h2 : (raw'.drop bufBytes.length).take chunk.length = chunk := by
    simp [raw', List.append_assoc]
  have h3 : raw'.drop (bufBytes.length + chunk.length) = suf := by
    rw [show bufBytes.length + chunk.length = (bufBytes ++ chunk).length by simp]
    simp [raw']
  rw [h1, h2, h3] at hSplit
  rw [hSplit]
  exact X86.Entails.rfl

private theorem stdoutBufMem_reset_empty {bufPtr : BitVec 64} {cap : Nat}
    {bufBytes : List (BitVec 8)} :
    stdoutBufMem bufPtr cap bufBytes ⊢ stdoutBufMem bufPtr cap [] := by
  unfold stdoutBufMem
  refine X86.sepExists_elim fun raw => ?_
  refine X86.pure_sepConj_elim_left fun ⟨hLen, _⟩ => ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ raw)
  exact X86.pure_sepConj_intro_left ⟨hLen, rfl⟩ X86.Entails.rfl

private theorem stdoutBufMem_read_last {bufPtr : BitVec 64} {cap : Nat}
    {bufBytes : List (BitVec 8)} (hPos : 0 < bufBytes.length) (hLe : bufBytes.length ≤ cap)
    (hCap64 : cap ≤ 2 ^ 64) :
    stdoutBufMem bufPtr cap bufBytes ⊢
      ∃ₛ pre suf : List (BitVec 8),
        ⌜pre.length = bufBytes.length - 1 ∧
         X86.ptsTo bufPtr .full (pre ++ [bufBytes[bufBytes.length - 1]'(by omega)] ++ suf) =
           (X86.ptsTo bufPtr .full pre ∗
            X86.ptsTo (bufPtr + BitVec.ofNat 64 (bufBytes.length - 1)) .full
              [bufBytes[bufBytes.length - 1]'(by omega)] ∗
            X86.ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full suf) ∧
         (pre ++ [bufBytes[bufBytes.length - 1]'(by omega)] ++ suf).length = cap ∧
         (pre ++ [bufBytes[bufBytes.length - 1]'(by omega)] ++ suf).take bufBytes.length = bufBytes⌝ ∗
        X86.ptsTo bufPtr .full pre ∗
        X86.ptsTo (bufPtr + BitVec.ofNat 64 (bufBytes.length - 1)) .full
          [bufBytes[bufBytes.length - 1]'(by omega)] ∗
        X86.ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full suf := by
  unfold stdoutBufMem
  refine X86.sepExists_elim fun raw => ?_
  refine X86.pure_sepConj_elim_left fun ⟨hRawLen, hTake⟩ => ?_
  have hWin := ptsTo_split_window_slwa (addr := bufPtr) (dq := .full) (raw := raw)
    (off := bufBytes.length - 1) (len := 1) (by omega) (by omega)
  have hEqIdx : bufBytes.length - 1 + 1 = bufBytes.length := by omega
  have hByteEq : (raw.drop (bufBytes.length - 1)).take 1 = [bufBytes[bufBytes.length - 1]'(by omega)] := by
    have hLt : bufBytes.length - 1 < raw.length := by omega
    have h1 : (raw.drop (bufBytes.length - 1)).take 1 = [raw[bufBytes.length - 1]'hLt] := by
      have hDropPos : 0 < (raw.drop (bufBytes.length - 1)).length := by simp [List.length_drop]; omega
      have hGet : (raw.drop (bufBytes.length - 1))[0]? = some (raw[bufBytes.length - 1]'hLt) := by
        simp [List.getElem?_drop, hLt]
      cases hD : raw.drop (bufBytes.length - 1) with
      | nil => simp [hD] at hDropPos
      | cons b rest =>
        rw [hD] at hGet; simp at hGet; simp [hGet]
    have h2 : raw[bufBytes.length - 1]'hLt = bufBytes[bufBytes.length - 1]'(by omega) := by
      have hTk : (raw.take bufBytes.length)[bufBytes.length - 1]'(by rw [hTake]; omega) =
          raw[bufBytes.length - 1]'hLt := List.getElem_take
      rw [← hTk]; congr 1
    rw [h1, h2]
  rw [hEqIdx, hByteEq] at hWin
  have hReEq : raw.take (bufBytes.length - 1) ++ [bufBytes[bufBytes.length - 1]'(by omega)] ++
      raw.drop bufBytes.length = raw := by
    rw [← hByteEq, List.append_assoc]
    have h0 := List.take_append_drop 1 (raw.drop (bufBytes.length - 1))
    rw [List.drop_drop, hEqIdx] at h0
    rw [h0, List.take_append_drop]
  rw [hWin]
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (raw.take (bufBytes.length - 1)))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (raw.drop bufBytes.length))
  refine X86.pure_sepConj_intro_left ?_ X86.Entails.rfl
  refine ⟨by simp [List.length_take, Nat.min_eq_left (by omega : bufBytes.length - 1 ≤ raw.length)],
    by rw [hReEq]; exact hWin, by rw [hReEq]; exact hRawLen, by rw [hReEq]; exact hTake⟩

private def memrchrFnSpecRelaxed (needle dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (stackNeed : Nat) (tls : Option (BitVec 64)) : FnSpec :=
  let s := memrchrFnSpec needle dataPtr dq bs stackNeed tls
  { s with spec := { s.spec with
      pre := fun args => match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, _, _, _] =>
            ⌜a0 = needle ∧ a1 = dataPtr ∧ a2 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 64⌝ ∗
            X86.ptsTo dataPtr dq bs
        | _ => ⌜False⌝ } }

private theorem memrchrFnSpec_relax {runCfg : X86.RunCfg} {addr : BitVec 64} {ctx : X86.SepProp}
    {needle dataPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {stackNeed : Nat} {tls : Option (BitVec 64)}
    (h : FnSpecAt runCfg addr ctx (memrchrFnSpec needle dataPtr dq bs stackNeed tls)) :
    FnSpecAt runCfg addr ctx (memrchrFnSpecRelaxed needle dataPtr dq bs stackNeed tls) := by
  intro rb retAddr cap hAlign hDf hCap
  exact h rb retAddr cap hAlign hDf hCap

private theorem slwa_blk22 {runCfg : X86.RunCfg} {prog : MidProg}
    {env : ProofLib.X86.Program.X86EnvCtx} {ab : AllocaId → BitVec 64}
    {holderPtr lockPtr cap bufPtr dataPtr : BitVec 64} {dqData : Dfrac}
    {Out : List (BitVec 8) → X86.SepProp} {bs : List (BitVec 8)}
    {step : List (BitVec 8) × List (BitVec 8)}
    (hAbBd : (ab 0).toNat + 8 ≤ 2 ^ 64)
    (slotBs : List (BitVec 8)) (hSlotLen : slotBs.length = 8) :
    (X86.ptsToU64 holderPtr .full lockPtr ∗
     X86.ptsToU64 (lockPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
     X86.ptsToU64 (lockPtr + 0x18#64) .full cap ∗
     X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
     X86.ptsToU64 (lockPtr + 0x28#64) .full (BitVec.ofNat 64 step.2.length) ∗
     X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
     stdoutBufMem bufPtr cap.toNat step.2 ∗ Out step.1 ∗
     X86.ptsTo dataPtr dqData bs ∗ X86.ptsTo (ab 0) .full slotBs) ⊢
      wpBlockTerm (progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
        .erased env.toV4 env.callCfg slwaFn ab
        (slwaPostFn ab holderPtr lockPtr cap bufPtr dataPtr dqData Out bs step)
        (slwaPostFn ab holderPtr lockPtr cap bufPtr dataPtr dqData Out bs step)
        (fun o _ => runCfg.onExit o) 22 [.int .w64 0#64, .int .w64 lockPtr] := by
  prog_steps
  unfold X86.ptsToU64
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (lockPtr + 0x10#64) .full (AsmCore.leBytes64 0xffffffffffffffff#64) ∗ _)) ?_
  refine wpOps_rmwAtm_add_w64_slwa (addr := lockPtr + 0x10#64) (oldVal := 0xffffffffffffffff#64)
    (delta := 1#64) rfl rfl ?_ rfl
  rw [show (0xffffffffffffffff#64 : BitVec 64) + 1#64 = 0#64 by decide]
  prog_steps
  dsimp only [slwaPostFn, stdoutLockBufState]
  unfold X86.ptsToU64
  have hU : X86.ptsTo (ab 0) .full slotBs ⊢ |==> X86.ptsToUninit (ab 0) 8 := by
    simpa [hSlotLen] using X86.ptsTo_to_uninit (addr := ab 0) (bs := slotBs)
  refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo (ab 0) .full slotBs ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hU) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  rw [X86.sepConj_emp]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToUninit (ab 0) 8 ∗
         (X86.ptsTo holderPtr .full (AsmCore.leBytes64 lockPtr) ∗
          X86.ptsTo (lockPtr + 0x10#64) .full (AsmCore.leBytes64 0#64) ∗
          X86.ptsTo (lockPtr + 0x18#64) .full (AsmCore.leBytes64 cap) ∗
          X86.ptsTo (lockPtr + 0x20#64) .full (AsmCore.leBytes64 bufPtr) ∗
          X86.ptsTo (lockPtr + 0x28#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 step.2.length)) ∗
          X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
          stdoutBufMem bufPtr cap.toNat step.2 ∗ Out step.1 ∗
          X86.ptsTo dataPtr dqData bs))) ?_
  refine X86.sepConj_mono (X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl) ?_
  exact X86.pure_sepConj_intro_left rfl (by sep_perm)

private theorem slwa_blk21 {runCfg : X86.RunCfg} {prog : MidProg}
    {env : ProofLib.X86.Program.X86EnvCtx} {ab : AllocaId → BitVec 64}
    {holderPtr lockPtr cap bufPtr dataPtr : BitVec 64} {dqData : Dfrac}
    {Out : List (BitVec 8) → X86.SepProp} {bs : List (BitVec 8)}
    {step : List (BitVec 8) × List (BitVec 8)}
    (hAbBd : (ab 0).toNat + 8 ≤ 2 ^ 64)
    (slotBs : List (BitVec 8)) (hSlotLen : slotBs.length = 8) :
    (X86.ptsToU64 holderPtr .full lockPtr ∗
     X86.ptsToU64 (lockPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
     X86.ptsToU64 (lockPtr + 0x18#64) .full cap ∗
     X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
     X86.ptsToU64 (lockPtr + 0x28#64) .full (BitVec.ofNat 64 step.2.length) ∗
     X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
     stdoutBufMem bufPtr cap.toNat step.2 ∗ Out step.1 ∗
     X86.ptsTo dataPtr dqData bs ∗ X86.ptsTo (ab 0) .full slotBs) ⊢
      wpBlockTerm (progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
        .erased env.toV4 env.callCfg slwaFn ab
        (slwaPostFn ab holderPtr lockPtr cap bufPtr dataPtr dqData Out bs step)
        (slwaPostFn ab holderPtr lockPtr cap bufPtr dataPtr dqData Out bs step)
        (fun o _ => runCfg.onExit o) 21 [.int .w64 lockPtr] := by
  prog_steps_block
  exact slwa_blk22 hAbBd slotBs hSlotLen

private theorem slwa_blk28 {runCfg : X86.RunCfg} {tls : Option (BitVec 64)} {prog : MidProg}
    {env : ProofLib.X86.Program.X86EnvCtx} {ab : AllocaId → BitVec 64}
    {holderPtr lockPtr cap bufPtr dataPtr : BitVec 64} {dqData : Dfrac}
    {Out : List (BitVec 8) → X86.SepProp} {bs : List (BitVec 8)}
    {step : List (BitVec 8) × List (BitVec 8)} {coldStackNeed : Nat}
    (hAbBd : (ab 0).toNat + 8 ≤ 2 ^ 64)
    (hNoCold : prog.fns 7 = none)
    (hCallCold : ∀ (chunkPtr : BitVec 64) (outCur bufCur chunk : List (BitVec 8)),
      bufCur.length ≤ cap.toNat → chunk.length < 2 ^ 64 →
      let res := bufWriterStep cap.toNat outCur bufCur chunk
      env.calls 7 ccSysv6
        (bufWriterWriteAllColdOkFnSpec (lockPtr + 0x18#64) cap bufPtr
          (BitVec.ofNat 64 bufCur.length) (BitVec.ofNat 64 res.2.length)
          chunkPtr (BitVec.ofNat 64 chunk.length) 0#8
          (stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur ∗ X86.ptsTo chunkPtr dqData chunk)
          (stdoutBufMem bufPtr cap.toNat res.2 ∗ Out res.1 ∗ X86.ptsTo chunkPtr dqData chunk)
          coldStackNeed tls).spec)
    (slotBs : List (BitVec 8)) (chunkPtr : BitVec 64)
    (outCur bufCur chunk : List (BitVec 8)) (RData : X86.SepProp) (p0 : Val)
    (hp0 : p0.ty = .int .w64) (hSlotLen : slotBs.length = 8)
    (hCurLe : bufCur.length ≤ cap.toNat) (hChLt : chunk.length < 2 ^ 64)
    (hStepEq : bufWriterStep cap.toNat outCur bufCur chunk = step)
    (hReData : (X86.ptsTo chunkPtr dqData chunk ∗ RData) ⊢ X86.ptsTo dataPtr dqData bs) :
    (X86.ptsToU64 holderPtr .full lockPtr ∗
     X86.ptsToU64 (lockPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
     X86.ptsToU64 (lockPtr + 0x18#64) .full cap ∗
     X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
     X86.ptsToU64 (lockPtr + 0x28#64) .full (BitVec.ofNat 64 bufCur.length) ∗
     X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
     stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur ∗
     X86.ptsTo chunkPtr dqData chunk ∗ RData ∗ X86.ptsTo (ab 0) .full slotBs) ⊢
      wpBlockTerm (progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
        .erased env.toV4 env.callCfg slwaFn ab
        (slwaPostFn ab holderPtr lockPtr cap bufPtr dataPtr dqData Out bs step)
        (slwaPostFn ab holderPtr lockPtr cap bufPtr dataPtr dqData Out bs step)
        (fun o _ => runCfg.onExit o) 28
        [p0, .int .w64 (BitVec.ofNat 64 chunk.length), .int .w64 lockPtr,
         .int .w64 chunkPtr, .int .w64 (lockPtr + 0x18#64)] := by
  obtain ⟨p0bv, rfl⟩ := val_eq_int_w64_slwa hp0
  prog_steps
  rename_i uA huA uB huB
  obtain ⟨uAbv, rfl⟩ := val_eq_int_w64_slwa huA
  obtain ⟨uBbv, rfl⟩ := val_eq_int_w64_slwa huB
  let res := bufWriterStep cap.toNat outCur bufCur chunk
  refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
    (sym := 7) (cc := ccSysv6)
    (spec := (bufWriterWriteAllColdOkFnSpec (lockPtr + 0x18#64) cap bufPtr
      (BitVec.ofNat 64 bufCur.length) (BitVec.ofNat 64 res.2.length)
      chunkPtr (BitVec.ofNat 64 chunk.length) 0#8
      (stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur ∗ X86.ptsTo chunkPtr dqData chunk)
      (stdoutBufMem bufPtr cap.toNat res.2 ∗ Out res.1 ∗ X86.ptsTo chunkPtr dqData chunk)
      coldStackNeed tls).spec)
    (F := X86.ptsToU64 holderPtr .full lockPtr ∗
          X86.ptsToU64 (lockPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
          RData ∗ X86.ptsTo (ab 0) .full slotBs)
    hNoCold (hCallCold chunkPtr outCur bufCur chunk hCurLe hChLt) ?_ ?_
  · change _ ⊢ (_ ∗ _)
    dsimp only [bufWriterWriteAllColdOkFnSpec, envGetList, envGet]
    simp only [
      List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    have hCurOf : (BitVec.ofNat 64 bufCur.length).toNat ≤ cap.toNat := by
      have hlt : bufCur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hCurLe cap.isLt
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hCurLe]
    rw [bv64_add_add_const lockPtr 0x18#64 8#64 0x20#64,
      bv64_add_add_const lockPtr 0x18#64 0x10#64 0x28#64,
      bv64_add_add_const lockPtr 0x18#64 0x18#64 0x30#64]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (lockPtr + 0x18#64) .full cap ∗
            X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
            X86.ptsToU64 (lockPtr + 0x28#64) .full (BitVec.ofNat 64 bufCur.length) ∗
            X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
            stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur ∗ X86.ptsTo chunkPtr dqData chunk) ∗
           (X86.ptsToU64 holderPtr .full lockPtr ∗
            X86.ptsToU64 (lockPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
            RData ∗ X86.ptsTo (ab 0) .full slotBs))) ?_
    refine X86.sepConj_mono_left _ ?_
    exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial, hCurOf⟩ X86.Entails.rfl
  · intro rets
    change (_ ∗ _) ⊢ _
    dsimp only [bufWriterWriteAllColdOkFnSpec]
    rw [bv64_add_add_const lockPtr 0x18#64 8#64 0x20#64,
      bv64_add_add_const lockPtr 0x18#64 0x10#64 0x28#64,
      bv64_add_add_const lockPtr 0x18#64 0x18#64 0x30#64,
      show (if (BitVec.ofNat 64 chunk.length).toNat < cap.toNat then (0#8 : BitVec 8) else 0#8) = 0#8 by
        by_cases h : (BitVec.ofNat 64 chunk.length).toNat < cap.toNat <;> simp]
    refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜rets = [.int .w64 0#64]⌝ ∗ _)) ?_
    refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
    prog_steps 1
    have hRes1 : res.1 = step.1 := congrArg Prod.fst hStepEq
    have hRes2 : res.2 = step.2 := congrArg Prod.snd hStepEq
    rw [hRes1, hRes2]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo chunkPtr dqData chunk ∗ RData) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hReData) ?_
    refine X86.Entails.trans (by sep_perm) (slwa_blk22 hAbBd slotBs hSlotLen)

private theorem slwa_blk19 {runCfg : X86.RunCfg} {tls : Option (BitVec 64)} {prog : MidProg}
    {env : ProofLib.X86.Program.X86EnvCtx} {ab : AllocaId → BitVec 64}
    {holderPtr lockPtr cap bufPtr dataPtr : BitVec 64} {dqData : Dfrac}
    {Out : List (BitVec 8) → X86.SepProp} {outBytes bufBytes bs : List (BitVec 8)}
    {memcpyStackNeed coldStackNeed : Nat}
    (hBsLt : bs.length < 2 ^ 64)
    (hAbBd : (ab 0).toNat + 8 ≤ 2 ^ 64)
    (hNoMemcpy : prog.fns 2 = none)
    (hNoCold : prog.fns 7 = none)
    (hCallMemcpy : ∀ (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8)),
      dstOld.length = srcBs.length → srcBs.length < 2 ^ 64 →
      env.calls 2 ccSysv6
        (memcpyGenericFnSpec dst src (BitVec.ofNat 64 srcBs.length)
          (X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dqData srcBs)
          (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src dqData srcBs)
          memcpyStackNeed tls).spec)
    (hCallCold : ∀ (chunkPtr : BitVec 64) (outCur bufCur chunk : List (BitVec 8)),
      bufCur.length ≤ cap.toNat → chunk.length < 2 ^ 64 →
      let res := bufWriterStep cap.toNat outCur bufCur chunk
      env.calls 7 ccSysv6
        (bufWriterWriteAllColdOkFnSpec (lockPtr + 0x18#64) cap bufPtr
          (BitVec.ofNat 64 bufCur.length) (BitVec.ofNat 64 res.2.length)
          chunkPtr (BitVec.ofNat 64 chunk.length) 0#8
          (stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur ∗ X86.ptsTo chunkPtr dqData chunk)
          (stdoutBufMem bufPtr cap.toNat res.2 ∗ Out res.1 ∗ X86.ptsTo chunkPtr dqData chunk)
          coldStackNeed tls).spec)
    (slotBs : List (BitVec 8)) (idx : Nat) (p0 : Val)
    (hp0 : p0.ty = .int .w64) (hSlotLen : slotBs.length = 8)
    (hFind : findLastByte bs NEWLINE_BYTE = some idx) :
    (X86.ptsToU64 holderPtr .full lockPtr ∗
     X86.ptsToU64 (lockPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
     X86.ptsToU64 (lockPtr + 0x18#64) .full cap ∗
     X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
     X86.ptsToU64 (lockPtr + 0x28#64) .full 0#64 ∗
     X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
     stdoutBufMem bufPtr cap.toNat [] ∗
     Out (outBytes ++ bufBytes ++ bs.take (idx + 1)) ∗
     X86.ptsTo dataPtr dqData bs ∗ X86.ptsTo (ab 0) .full slotBs) ⊢
      wpBlockTerm (progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
        .erased env.toV4 env.callCfg slwaFn ab
        (slwaPostFn ab holderPtr lockPtr cap bufPtr dataPtr dqData Out bs
          (lineWriterStepCap cap.toNat outBytes bufBytes bs))
        (slwaPostFn ab holderPtr lockPtr cap bufPtr dataPtr dqData Out bs
          (lineWriterStepCap cap.toNat outBytes bufBytes bs))
        (fun o _ => runCfg.onExit o) 19
        [p0, .int .w64 (BitVec.ofNat 64 (bs.length - (idx + 1))),
         .int .w64 (BitVec.ofNat 64 (idx + 1)),
         .int .w64 lockPtr, .int .w64 dataPtr] := by
  let step := lineWriterStepCap cap.toNat outBytes bufBytes bs
  obtain ⟨hIdxLt, _, _⟩ := findLastByte_some_props hFind
  let outMid := outBytes ++ bufBytes ++ bs.take (idx + 1)
  let remBs := bs.drop (idx + 1)
  have hRemLen : remBs.length = bs.length - (idx + 1) := List.length_drop
  have hRemLt64 : remBs.length < 2 ^ 64 := by omega
  have hStepEq : bufWriterStep cap.toNat outMid [] remBs = step := by
    simp [step, lineWriterStepCap, hFind, outMid, remBs]
  unfold X86.ptsToU64
  prog_steps; try norm_l2
  rw [show Val.decodeLE .w64 (List.take 8 (List.drop 0 (AsmCore.leBytes64 0#64))) = .int .w64 0#64 from rfl]
  simp only [↓reduceDIte, BitVec.sub_zero]
  by_cases hLt : remBs.length < cap.toNat
  · have hUleF : BitVec.ule cap (BitVec.ofNat 64 (bs.length - (idx + 1))) = false := by
      have hOf : (BitVec.ofNat 64 (bs.length - (idx + 1))).toNat = remBs.length := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length - (idx + 1) < 2 ^ 64), hRemLen]
      simp only [BitVec.ule, hOf, decide_eq_false_iff_not]; omega
    refine sep_ite_false_slwa hUleF ?_
    prog_steps
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (stdoutBufMem bufPtr cap.toNat [] ∗ X86.ptsTo dataPtr dqData bs ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _
      (stdoutBufMem_write_slice (bufBytes := []) (chunk := remBs) (by simp; omega) (Nat.le_of_lt cap.isLt))) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun pre => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun dstOld => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun suf => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨_, hPreNil, hDstLen, hSufLen⟩ => ?_
    subst hPreNil
    rw [ptsTo_split_prefix_slwa (addr := dataPtr) (bs := bs) (k := idx + 1) (by omega) (Nat.le_of_lt hBsLt)]
    rw [show bufPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length = bufPtr by simp]
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 2) (cc := ccSysv6)
      (spec := (memcpyGenericFnSpec bufPtr (dataPtr + BitVec.ofNat 64 (idx + 1))
        (BitVec.ofNat 64 remBs.length)
        (X86.ptsTo bufPtr .full dstOld ∗ X86.ptsTo (dataPtr + BitVec.ofNat 64 (idx + 1)) dqData remBs)
        (X86.ptsTo bufPtr .full remBs ∗ X86.ptsTo (dataPtr + BitVec.ofNat 64 (idx + 1)) dqData remBs)
        memcpyStackNeed tls).spec)
      (F := X86.ptsTo bufPtr .full [] ∗
            X86.ptsTo (bufPtr + BitVec.ofNat 64 (0 + remBs.length)) .full suf ∗
            X86.ptsTo dataPtr dqData (bs.take (idx + 1)) ∗
            X86.ptsTo holderPtr .full (AsmCore.leBytes64 lockPtr) ∗
            X86.ptsTo (lockPtr + 0x10#64) .full (AsmCore.leBytes64 0xffffffffffffffff#64) ∗
            X86.ptsTo (lockPtr + 0x18#64) .full (AsmCore.leBytes64 cap) ∗
            X86.ptsTo (lockPtr + 0x20#64) .full (AsmCore.leBytes64 bufPtr) ∗
            X86.ptsTo (lockPtr + 0x28#64) .full (AsmCore.leBytes64 0#64) ∗
            X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
            Out outMid ∗ X86.ptsTo (ab 0) .full slotBs)
      hNoMemcpy (hCallMemcpy bufPtr (dataPtr + BitVec.ofNat 64 (idx + 1)) dstOld remBs hDstLen hRemLt64) ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [memcpyGenericFnSpec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo bufPtr .full dstOld ∗
              X86.ptsTo (dataPtr + BitVec.ofNat 64 (idx + 1)) dqData remBs) ∗ _)) ?_
      refine X86.sepConj_mono_left _ ?_
      exact X86.pure_sepConj_intro_left ⟨trivial, trivial, by rw [hRemLen]⟩ X86.Entails.rfl
    · intro rets
      change (_ ∗ _) ⊢ _
      dsimp only [memcpyGenericFnSpec]
      refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜rets = [.int .w64 bufPtr]⌝ ∗ _)) ?_
      refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
      refine X86.pure_sepConj_elim_left fun _ => ?_
      prog_steps_block
      have hStepVal : step = (outMid, remBs) := by
        rw [← hStepEq]; unfold bufWriterStep
        simp [hLt, show remBs.length ≤ cap.toNat by omega]
      have hStep1 : step.1 = outMid := congrArg Prod.fst hStepVal
      have hStep2 : step.2 = remBs := congrArg Prod.snd hStepVal
      dsimp only [step] at hStep1 hStep2
      rw [← hRemLen]
      have hReBuf := stdoutBufMem_recombine_slice (bufPtr := bufPtr) (cap := cap.toNat)
        (bufBytes := []) (chunk := remBs) (suf := suf) (by simp; omega) (Nat.le_of_lt cap.isLt) (by simpa using hSufLen)
      simp only [List.length_nil, BitVec.add_zero, List.nil_append] at hReBuf
      have hReData : (X86.ptsTo dataPtr dqData (bs.take (idx + 1)) ∗
          X86.ptsTo (dataPtr + BitVec.ofNat 64 (idx + 1)) dqData remBs) ⊢
          X86.ptsTo dataPtr dqData bs := by
        rw [← ptsTo_split_prefix_slwa (addr := dataPtr) (bs := bs) (k := idx + 1) (by omega) (Nat.le_of_lt hBsLt)]
        exact X86.Entails.rfl
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo bufPtr .full [] ∗ X86.ptsTo bufPtr .full remBs ∗
              X86.ptsTo (bufPtr + BitVec.ofNat 64 (0 + remBs.length)) .full suf) ∗
             (X86.ptsTo dataPtr dqData (bs.take (idx + 1)) ∗
              X86.ptsTo (dataPtr + BitVec.ofNat 64 (idx + 1)) dqData remBs) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono hReBuf (X86.sepConj_mono_left _ hReData)) ?_
      refine X86.Entails.trans (by
        rw [hStep1, hStep2]
        unfold X86.ptsToU64; dsimp only [Val.encodeLE, Val.asInt, Val.as64]; sep_perm) (slwa_blk21 hAbBd slotBs hSlotLen)
  · have hGe : cap.toNat ≤ remBs.length := Nat.le_of_not_lt hLt
    have hUleT : BitVec.ule cap (BitVec.ofNat 64 (bs.length - (idx + 1))) = true := by
      have hOf : (BitVec.ofNat 64 (bs.length - (idx + 1))).toNat = remBs.length := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length - (idx + 1) < 2 ^ 64), hRemLen]
      simp only [BitVec.ule, hOf, decide_eq_true_eq]; exact hGe
    refine sep_ite_true_slwa hUleT ?_
    prog_steps_block
    rw [← hRemLen]
    rw [ptsTo_split_prefix_slwa (addr := dataPtr) (bs := bs) (k := idx + 1) (by omega) (Nat.le_of_lt hBsLt)]
    refine X86.Entails.trans (by unfold X86.ptsToU64; sep_perm)
      (slwa_blk28 hAbBd hNoCold hCallCold slotBs (dataPtr + BitVec.ofNat 64 (idx + 1)) outMid [] remBs
        (X86.ptsTo dataPtr dqData (bs.take (idx + 1))) _ ‹_›
        hSlotLen (Nat.zero_le _) hRemLt64 hStepEq
        (by
          rw [ptsTo_split_prefix_slwa (addr := dataPtr) (bs := bs) (k := idx + 1) (by omega) (Nat.le_of_lt hBsLt)]
          sep_perm))

private theorem slwa_blk13 {runCfg : X86.RunCfg} {tls : Option (BitVec 64)} {prog : MidProg}
    {env : ProofLib.X86.Program.X86EnvCtx} {ab : AllocaId → BitVec 64}
    {holderPtr lockPtr cap bufPtr dataPtr : BitVec 64} {dqData : Dfrac}
    {Out : List (BitVec 8) → X86.SepProp} {outBytes bufBytes bs : List (BitVec 8)}
    {memcpyStackNeed coldStackNeed : Nat}
    (hBufLe : bufBytes.length ≤ cap.toNat)
    (hBufOfNat : (BitVec.ofNat 64 bufBytes.length).toNat = bufBytes.length)
    (hBsLt : bs.length < 2 ^ 64)
    (hBsOfNat : (BitVec.ofNat 64 bs.length).toNat = bs.length)
    (hAbBd : (ab 0).toNat + 8 ≤ 2 ^ 64)
    (hNoMemcpy : prog.fns 2 = none)
    (hNoCold : prog.fns 7 = none)
    (hCallMemcpy : ∀ (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8)),
      dstOld.length = srcBs.length → srcBs.length < 2 ^ 64 →
      env.calls 2 ccSysv6
        (memcpyGenericFnSpec dst src (BitVec.ofNat 64 srcBs.length)
          (X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dqData srcBs)
          (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src dqData srcBs)
          memcpyStackNeed tls).spec)
    (hCallCold : ∀ (chunkPtr : BitVec 64) (outCur bufCur chunk : List (BitVec 8)),
      bufCur.length ≤ cap.toNat → chunk.length < 2 ^ 64 →
      let res := bufWriterStep cap.toNat outCur bufCur chunk
      env.calls 7 ccSysv6
        (bufWriterWriteAllColdOkFnSpec (lockPtr + 0x18#64) cap bufPtr
          (BitVec.ofNat 64 bufCur.length) (BitVec.ofNat 64 res.2.length)
          chunkPtr (BitVec.ofNat 64 chunk.length) 0#8
          (stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur ∗ X86.ptsTo chunkPtr dqData chunk)
          (stdoutBufMem bufPtr cap.toNat res.2 ∗ Out res.1 ∗ X86.ptsTo chunkPtr dqData chunk)
          coldStackNeed tls).spec)
    (slotBs : List (BitVec 8)) (hSlotLen : slotBs.length = 8)
    (hFind : findLastByte bs NEWLINE_BYTE = none) :
    (X86.ptsToU64 holderPtr .full lockPtr ∗
     X86.ptsToU64 (lockPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
     X86.ptsToU64 (lockPtr + 0x18#64) .full cap ∗
     X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
     X86.ptsToU64 (lockPtr + 0x28#64) .full (BitVec.ofNat 64 bufBytes.length) ∗
     X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
     stdoutBufMem bufPtr cap.toNat bufBytes ∗ Out outBytes ∗
     X86.ptsTo dataPtr dqData bs ∗ X86.ptsTo (ab 0) .full slotBs) ⊢
      wpBlockTerm (progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
        .erased env.toV4 env.callCfg slwaFn ab
        (slwaPostFn ab holderPtr lockPtr cap bufPtr dataPtr dqData Out bs
          (lineWriterStepCap cap.toNat outBytes bufBytes bs))
        (slwaPostFn ab holderPtr lockPtr cap bufPtr dataPtr dqData Out bs
          (lineWriterStepCap cap.toNat outBytes bufBytes bs))
        (fun o _ => runCfg.onExit o) 13
        [.int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.ofNat 64 bufBytes.length), .int .w64 lockPtr,
         .int .w64 dataPtr, .int .w64 (lockPtr + 0x18#64)] := by
  let step := lineWriterStepCap cap.toNat outBytes bufBytes bs
  have hStepEq : bufWriterStep cap.toNat outBytes bufBytes bs = step := by
    simp [step, lineWriterStepCap, hFind]
  have hSubNat : (cap - BitVec.ofNat 64 bufBytes.length).toNat = cap.toNat - bufBytes.length := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hBufOfNat]; exact hBufLe)), hBufOfNat]
  unfold X86.ptsToU64
  prog_steps; try norm_l2
  by_cases hLt : bs.length < cap.toNat - bufBytes.length
  · have hUleF : BitVec.ule (cap - BitVec.ofNat 64 bufBytes.length) (BitVec.ofNat 64 bs.length) = false := by
      simp only [BitVec.ule, hSubNat, hBsOfNat, decide_eq_false_iff_not]; omega
    refine sep_ite_false_slwa hUleF ?_
    prog_steps
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (stdoutBufMem bufPtr cap.toNat bufBytes ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _
      (stdoutBufMem_write_slice (bufBytes := bufBytes) (chunk := bs) (by omega) (Nat.le_of_lt cap.isLt))) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun pre => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun dstOld => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun suf => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨_, hPreEq, hDstLen, hSufLen⟩ => ?_
    rcases hPreEq.symm with rfl
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 2) (cc := ccSysv6)
      (spec := (memcpyGenericFnSpec (bufPtr + BitVec.ofNat 64 bufBytes.length) dataPtr
        (BitVec.ofNat 64 bs.length)
        (X86.ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full dstOld ∗ X86.ptsTo dataPtr dqData bs)
        (X86.ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full bs ∗ X86.ptsTo dataPtr dqData bs)
        memcpyStackNeed tls).spec)
      (F := X86.ptsTo bufPtr .full bufBytes ∗
            X86.ptsTo (bufPtr + BitVec.ofNat 64 (bufBytes.length + bs.length)) .full suf ∗
            X86.ptsTo holderPtr .full (AsmCore.leBytes64 lockPtr) ∗
            X86.ptsTo (lockPtr + 0x10#64) .full (AsmCore.leBytes64 0xffffffffffffffff#64) ∗
            X86.ptsTo (lockPtr + 0x18#64) .full (AsmCore.leBytes64 cap) ∗
            X86.ptsTo (lockPtr + 0x20#64) .full (AsmCore.leBytes64 bufPtr) ∗
            X86.ptsTo (lockPtr + 0x28#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 bufBytes.length)) ∗
            X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
            Out outBytes ∗ X86.ptsTo (ab 0) .full slotBs)
      hNoMemcpy (hCallMemcpy (bufPtr + BitVec.ofNat 64 bufBytes.length) dataPtr dstOld bs hDstLen hBsLt) ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [memcpyGenericFnSpec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full dstOld ∗
              X86.ptsTo dataPtr dqData bs) ∗ _)) ?_
      refine X86.sepConj_mono_left _ ?_
      exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial⟩ X86.Entails.rfl
    · intro rets
      change (_ ∗ _) ⊢ _
      dsimp only [memcpyGenericFnSpec]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (⌜rets = [.int .w64 (bufPtr + BitVec.ofNat 64 bufBytes.length)]⌝ ∗ _)) ?_
      refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
      refine X86.pure_sepConj_elim_left fun _ => ?_
      prog_steps_block
      have hStepVal : step = (outBytes, bufBytes ++ bs) := by
        rw [← hStepEq]; unfold bufWriterStep
        simp [show bs.length ≤ cap.toNat - bufBytes.length by omega,
          show bs.length < cap.toNat by omega]
      have hStep1 : step.1 = outBytes := congrArg Prod.fst hStepVal
      have hStep2 : step.2 = bufBytes ++ bs := congrArg Prod.snd hStepVal
      dsimp only [step] at hStep1 hStep2
      have hLenAdd : BitVec.ofNat 64 bufBytes.length + BitVec.ofNat 64 bs.length =
          BitVec.ofNat 64 (lineWriterStepCap cap.toNat outBytes bufBytes bs).2.length := by
        rw [hStep2, List.length_append, BitVec.ofNat_add]
      rw [hLenAdd]
      have hReBuf := stdoutBufMem_recombine_slice (bufPtr := bufPtr) (cap := cap.toNat)
        (bufBytes := bufBytes) (chunk := bs) (suf := suf) (by omega) (Nat.le_of_lt cap.isLt) hSufLen
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo bufPtr .full bufBytes ∗
              X86.ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full bs ∗
              X86.ptsTo (bufPtr + BitVec.ofNat 64 (bufBytes.length + bs.length)) .full suf) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hReBuf) ?_
      refine X86.Entails.trans (by
        rw [hStep1, hStep2]
        unfold X86.ptsToU64; dsimp only [Val.encodeLE, Val.asInt, Val.as64]; sep_perm) (slwa_blk21 hAbBd slotBs hSlotLen)
  · have hGe : cap.toNat - bufBytes.length ≤ bs.length := Nat.le_of_not_lt hLt
    have hUleT : BitVec.ule (cap - BitVec.ofNat 64 bufBytes.length) (BitVec.ofNat 64 bs.length) = true := by
      simp only [BitVec.ule, hSubNat, hBsOfNat, decide_eq_true_eq]; exact hGe
    refine sep_ite_true_slwa hUleT ?_
    refine X86.Entails.trans (by unfold X86.ptsToU64; sep_perm)
      (slwa_blk28 hAbBd hNoCold hCallCold slotBs dataPtr outBytes bufBytes bs X86.emp _ ‹_›
        hSlotLen hBufLe hBsLt hStepEq (by rw [X86.sepConj_emp]; exact X86.Entails.rfl))

private theorem slwa_blk6 {runCfg : X86.RunCfg} {tls : Option (BitVec 64)} {prog : MidProg}
    {env : ProofLib.X86.Program.X86EnvCtx} {ab : AllocaId → BitVec 64}
    {holderPtr lockPtr cap bufPtr dataPtr : BitVec 64} {dqData : Dfrac}
    {Out : List (BitVec 8) → X86.SepProp} {outBytes bufBytes bs : List (BitVec 8)}
    {memcpyStackNeed flushStackNeed coldStackNeed : Nat}
    (hBsLt : bs.length < 2 ^ 64)
    (hAbBd : (ab 0).toNat + 8 ≤ 2 ^ 64)
    (hNoMemcpy : prog.fns 2 = none)
    (hNoFlush : prog.fns 3 = none)
    (hNoCold : prog.fns 7 = none)
    (hCallMemcpy : ∀ (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8)),
      dstOld.length = srcBs.length → srcBs.length < 2 ^ 64 →
      env.calls 2 ccSysv6
        (memcpyGenericFnSpec dst src (BitVec.ofNat 64 srcBs.length)
          (X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dqData srcBs)
          (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src dqData srcBs)
          memcpyStackNeed tls).spec)
    (hCallFlush : ∀ (outCur bufCur : List (BitVec 8)),
      bufCur.length ≤ cap.toNat →
      env.calls 3 ccSysv6
        (flushBufOkFnSpec (lockPtr + 0x18#64)
          (X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
           X86.ptsToU64 (lockPtr + 0x28#64) .full (BitVec.ofNat 64 bufCur.length) ∗
           X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
           stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur)
          (X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
           X86.ptsToU64 (lockPtr + 0x28#64) .full 0#64 ∗
           X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
           stdoutBufMem bufPtr cap.toNat [] ∗ Out (outCur ++ bufCur))
          flushStackNeed tls).spec)
    (hCallCold : ∀ (chunkPtr : BitVec 64) (outCur bufCur chunk : List (BitVec 8)),
      bufCur.length ≤ cap.toNat → chunk.length < 2 ^ 64 →
      let res := bufWriterStep cap.toNat outCur bufCur chunk
      env.calls 7 ccSysv6
        (bufWriterWriteAllColdOkFnSpec (lockPtr + 0x18#64) cap bufPtr
          (BitVec.ofNat 64 bufCur.length) (BitVec.ofNat 64 res.2.length)
          chunkPtr (BitVec.ofNat 64 chunk.length) 0#8
          (stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur ∗ X86.ptsTo chunkPtr dqData chunk)
          (stdoutBufMem bufPtr cap.toNat res.2 ∗ Out res.1 ∗ X86.ptsTo chunkPtr dqData chunk)
          coldStackNeed tls).spec)
    (slotBs : List (BitVec 8)) (idx : Nat) (outCur bufCur : List (BitVec 8))
    (hSlotLen : slotBs.length = 8) (hFind : findLastByte bs NEWLINE_BYTE = some idx)
    (hCurLe : bufCur.length ≤ cap.toNat)
    (hCatEq : outCur ++ bufCur = outBytes ++ bufBytes ++ bs.take (idx + 1)) :
    (X86.ptsToU64 holderPtr .full lockPtr ∗
     X86.ptsToU64 (lockPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
     X86.ptsToU64 (lockPtr + 0x18#64) .full cap ∗
     X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
     X86.ptsToU64 (lockPtr + 0x28#64) .full (BitVec.ofNat 64 bufCur.length) ∗
     X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
     stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur ∗
     X86.ptsTo dataPtr dqData bs ∗ X86.ptsTo (ab 0) .full slotBs) ⊢
      wpBlockTerm (progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
        .erased env.toV4 env.callCfg slwaFn ab
        (slwaPostFn ab holderPtr lockPtr cap bufPtr dataPtr dqData Out bs
          (lineWriterStepCap cap.toNat outBytes bufBytes bs))
        (slwaPostFn ab holderPtr lockPtr cap bufPtr dataPtr dqData Out bs
          (lineWriterStepCap cap.toNat outBytes bufBytes bs))
        (fun o _ => runCfg.onExit o) 6
        [.int .w64 (BitVec.ofNat 64 (bs.length - (idx + 1))),
         .int .w64 (lockPtr + 0x18#64),
         .int .w64 (BitVec.ofNat 64 (idx + 1)),
         .int .w64 lockPtr, .int .w64 dataPtr] := by
  prog_steps
  refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
    (sym := 3) (cc := ccSysv6)
    (spec := (flushBufOkFnSpec (lockPtr + 0x18#64)
      (X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
       X86.ptsToU64 (lockPtr + 0x28#64) .full (BitVec.ofNat 64 bufCur.length) ∗
       X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
       stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur)
      (X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
       X86.ptsToU64 (lockPtr + 0x28#64) .full 0#64 ∗
       X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
       stdoutBufMem bufPtr cap.toNat [] ∗ Out (outCur ++ bufCur))
      flushStackNeed tls).spec)
    (F := X86.ptsToU64 holderPtr .full lockPtr ∗
          X86.ptsToU64 (lockPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
          X86.ptsToU64 (lockPtr + 0x18#64) .full cap ∗
          X86.ptsTo dataPtr dqData bs ∗ X86.ptsTo (ab 0) .full slotBs)
    hNoFlush (hCallFlush outCur bufCur hCurLe) ?_ ?_
  · change _ ⊢ (_ ∗ _)
    dsimp only [flushBufOkFnSpec, envGetList, envGet]
    simp only [
      List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
            X86.ptsToU64 (lockPtr + 0x28#64) .full (BitVec.ofNat 64 bufCur.length) ∗
            X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
            stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur) ∗ _)) ?_
    refine X86.sepConj_mono_left _ ?_
    exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
  · intro rets
    change (_ ∗ _) ⊢ _
    dsimp only [flushBufOkFnSpec]
    refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜rets = [.int .w64 0#64]⌝ ∗ _)) ?_
    refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
    prog_steps_block
    prog_steps_block
    rw [hCatEq]
    refine X86.Entails.trans (by sep_perm)
      (slwa_blk19 hBsLt hAbBd hNoMemcpy hNoCold hCallMemcpy hCallCold slotBs idx _ ‹_› hSlotLen hFind)

public section

/-- Placement-generic tight-stack ProofLib V5 proof of
    `<std::io::stdio::StdoutLock as Write>::write_all(holderPtr, dataPtr, bs.length)`. -/
theorem stdoutLockWriteAll_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (holderPtr lockPtr cap bufPtr dataPtr : BitVec 64)
    (dqData : Dfrac) (Out : List (BitVec 8) → X86.SepProp)
    (outBytes bufBytes bs : List (BitVec 8))
    (memrchrStackNeed memcpyStackNeed flushStackNeed unixWriteStackNeed coldStackNeed stackNeed : Nat)
    (hInv : LineWriterBufInv cap.toNat bufBytes)
    (hBsLt : bs.length < 2 ^ 64)
    (hStackMin : 256 ≤ stackNeed)
    (hMemrchrStack : memrchrStackNeed + 64 ≤ stackNeed)
    (hMemcpyStack : memcpyStackNeed + 64 ≤ stackNeed)
    (hFlushStack : flushStackNeed + 64 ≤ stackNeed)
    (hUnixWriteStack : unixWriteStackNeed + 64 ≤ stackNeed)
    (hColdStack : coldStackNeed + 64 ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvXsi_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hMemrchrDef : pl.isUndefWeakTarget (.sym memrchrSym false) = false)
    (hMemrchrGot : ctx ⊢ GotSlotFrozen pl (.sym memrchrSym false))
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hMemcpyGot : ctx ⊢ GotSlotFrozen pl (.sym "memcpy" false))
    (hPanicBorrowDef : pl.isUndefWeakTarget (.sym "_RNvNtCs9L9tuJX2du2_4core4cell22panic_already_borrowed" false) = false)
    (hPanicBorrowGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtCs9L9tuJX2du2_4core4cell22panic_already_borrowed" false))
    (hColdDef : pl.isUndefWeakTarget (.sym stdoutWriteAllColdSym false) = false)
    (hColdGot : ctx ⊢ GotSlotFrozen pl (.sym stdoutWriteAllColdSym false))
    (hMemrchr : FnSpecAt runCfg (pl.symAddr memrchrSym) ctx
      (memrchrFnSpec 0x0a#64 dataPtr dqData bs memrchrStackNeed tls))
    (hMemcpy : ∀ (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8)),
      dstOld.length = srcBs.length → srcBs.length < 2 ^ 64 →
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        (memcpyGenericFnSpec dst src (BitVec.ofNat 64 srcBs.length)
          (X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dqData srcBs)
          (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src dqData srcBs)
          memcpyStackNeed tls))
    (hFlush : ∀ (outCur bufCur : List (BitVec 8)),
      bufCur.length ≤ cap.toNat →
      FnSpecAt runCfg
        (pl.atomAddr rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtomId) ctx
        (flushBufOkFnSpec (lockPtr + 0x18#64)
          (X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
           X86.ptsToU64 (lockPtr + 0x28#64) .full (BitVec.ofNat 64 bufCur.length) ∗
           X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
           stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur)
          (X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
           X86.ptsToU64 (lockPtr + 0x28#64) .full 0#64 ∗
           X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
           stdoutBufMem bufPtr cap.toNat [] ∗ Out (outCur ++ bufCur))
          flushStackNeed tls))
    (hUnixWrite : ∀ (chunkPtr : BitVec 64) (outCur chunk : List (BitVec 8)),
      chunk.length < 2 ^ 64 →
      FnSpecAt runCfg
        (pl.atomAddr rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtomId) ctx
        (stdoutRawWriteAllOkFnSpec chunkPtr (BitVec.ofNat 64 chunk.length)
          (Out outCur ∗ X86.ptsTo chunkPtr dqData chunk)
          (Out (outCur ++ chunk) ∗ X86.ptsTo chunkPtr dqData chunk)
          unixWriteStackNeed tls))
    (hCold : ∀ (chunkPtr : BitVec 64) (outCur bufCur chunk : List (BitVec 8)),
      bufCur.length ≤ cap.toNat → chunk.length < 2 ^ 64 →
      let res := bufWriterStep cap.toNat outCur bufCur chunk
      FnSpecAt runCfg (pl.symAddr stdoutWriteAllColdSym) ctx
        (bufWriterWriteAllColdOkFnSpec (lockPtr + 0x18#64) cap bufPtr
          (BitVec.ofNat 64 bufCur.length) (BitVec.ofNat 64 res.2.length)
          chunkPtr (BitVec.ofNat 64 chunk.length) 0#8
          (stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur ∗ X86.ptsTo chunkPtr dqData chunk)
          (stdoutBufMem bufPtr cap.toNat res.2 ∗ Out res.1 ∗ X86.ptsTo chunkPtr dqData chunk)
          coldStackNeed tls)) :
    let step := lineWriterStepCap cap.toNat outBytes bufBytes bs
    FnSpecAt runCfg
      (pl.atomAddr rNvXsi_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtomId) ctx
      (writeAllOkFnSpec holderPtr dataPtr (BitVec.ofNat 64 bs.length)
        (X86.ptsToU64 holderPtr .full lockPtr ∗
         stdoutLockBufState lockPtr cap bufPtr Out outBytes bufBytes ∗
         X86.ptsTo dataPtr dqData bs)
        (X86.ptsToU64 holderPtr .full lockPtr ∗
         stdoutLockBufState lockPtr cap bufPtr Out step.1 step.2 ∗
         X86.ptsTo dataPtr dqData bs)
        stackNeed tls) := by
  intro step
  let cert := { rNvXsi_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allCert with
    stackNeed := stackNeed }
  have hCertOk : checkX86AtomCert cert .erased = true :=
    checkX86AtomCert_mono_stackNeed
      rNvXsi_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allCert_ok
      hStackMin
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rNvXsi_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtomId
        else if s = 1 then pl.symAddr memrchrSym
        else if s = 2 then pl.symAddr "memcpy"
        else if s = 3 then
          pl.atomAddr rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtomId
        else if s = 4 then
          pl.atomAddr rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtomId
        else if s = 5 then pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_810AtomId
        else if s = 6 then pl.symAddr "_RNvNtCs9L9tuJX2du2_4core4cell22panic_already_borrowed"
        else pl.symAddr stdoutWriteAllColdSym
      calls := fun s cId sp =>
        (s = 1 ∧ cId = ccSysv6Ret2 ∧
          sp = (memrchrFnSpecRelaxed 0x0a#64 dataPtr dqData bs memrchrStackNeed tls).spec) ∨
        (s = 2 ∧ cId = ccSysv6 ∧ ∃ dst src dstOld srcBs,
          dstOld.length = srcBs.length ∧ srcBs.length < 2 ^ 64 ∧
          sp = (memcpyGenericFnSpec dst src (BitVec.ofNat 64 srcBs.length)
            (X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dqData srcBs)
            (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src dqData srcBs)
            memcpyStackNeed tls).spec) ∨
        (s = 3 ∧ cId = ccSysv6 ∧ ∃ outCur bufCur,
          bufCur.length ≤ cap.toNat ∧
          sp = (flushBufOkFnSpec (lockPtr + 0x18#64)
            (X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
             X86.ptsToU64 (lockPtr + 0x28#64) .full (BitVec.ofNat 64 bufCur.length) ∗
             X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
             stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur)
            (X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
             X86.ptsToU64 (lockPtr + 0x28#64) .full 0#64 ∗
             X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
             stdoutBufMem bufPtr cap.toNat [] ∗ Out (outCur ++ bufCur))
            flushStackNeed tls).spec) ∨
        (s = 4 ∧ cId = ccSysv6 ∧ ∃ chunkPtr outCur chunk,
          chunk.length < 2 ^ 64 ∧
          sp = (stdoutRawWriteAllOkFnSpec chunkPtr (BitVec.ofNat 64 chunk.length)
            (Out outCur ∗ X86.ptsTo chunkPtr dqData chunk)
            (Out (outCur ++ chunk) ∗ X86.ptsTo chunkPtr dqData chunk)
            unixWriteStackNeed tls).spec) ∨
        (s = 7 ∧ cId = ccSysv6 ∧ ∃ chunkPtr outCur bufCur chunk,
          bufCur.length ≤ cap.toNat ∧ chunk.length < 2 ^ 64 ∧
          let res := bufWriterStep cap.toNat outCur bufCur chunk
          sp = (bufWriterWriteAllColdOkFnSpec (lockPtr + 0x18#64) cap bufPtr
            (BitVec.ofNat 64 bufCur.length) (BitVec.ofNat 64 res.2.length)
            chunkPtr (BitVec.ofNat 64 chunk.length) 0#8
            (stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur ∗ X86.ptsTo chunkPtr dqData chunk)
            (stdoutBufMem bufPtr cap.toNat res.2 ∗ Out res.1 ∗ X86.ptsTo chunkPtr dqData chunk)
            coldStackNeed tls).spec)
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx
      ctxPers := inferInstance
      stackOf := fun s =>
        if s = 0 then stackNeed
        else if s = 1 then memrchrStackNeed
        else if s = 2 then memcpyStackNeed
        else if s = 3 then flushStackNeed
        else if s = 4 then unixWriteStackNeed
        else if s = 7 then coldStackNeed
        else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0 cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId cc sp hCall hLk => ?_) lookup_ccSysv6_slwa
      (fun envCtx hSym hIndEq hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, dst, src, dstOld, srcBs, hEq, hLt, rfl⟩ |
        ⟨rfl, rfl, outCur, bufCur, hLe, rfl⟩ | ⟨rfl, rfl, chunkPtr, outCur, chunk, hLt, rfl⟩ |
        ⟨rfl, rfl, chunkPtr, outCur, bufCur, chunk, hLe, hLt, rfl⟩
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6Ret2_slwa] at hLk
        cases hLk; exact memrchrFnSpec_relax hMemrchr
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6_slwa] at hLk
        cases hLk; exact hMemcpy dst src dstOld srcBs hEq hLt
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6_slwa] at hLk
        cases hLk; exact hFlush outCur bufCur hLe
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6_slwa] at hLk
        cases hLk; exact hUnixWrite chunkPtr outCur chunk hLt
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6_slwa] at hLk
        cases hLk; exact hCold chunkPtr outCur bufCur chunk hLe hLt
    · exact x86LowerCert_of_check_ext (cert := cert) (cc := sysv6Cc) lookup_ccSysv6_slwa hCertOk
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [cert, rNvXsi_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨hMemrchrDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hMemcpyDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨rfl, by rw [hSym]; simp [env]⟩
            · exact ⟨rfl, by rw [hSym]; simp [env]⟩
            · exact ⟨hMemcpyDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨rfl, by rw [hSym]; simp [env]⟩
            · exact ⟨hMemcpyDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hPanicBorrowDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hColdDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hColdDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc hGotFlag => by
            simp only [cert, rNvXsi_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact gotSlot_to_ptsTo_slwa hMemrchrGot (by rw [hSym]; simp [env])
            · exact gotSlot_to_ptsTo_slwa hMemcpyGot (by rw [hSym]; simp [env])
            · simp at hGotFlag
            · simp at hGotFlag
            · exact gotSlot_to_ptsTo_slwa hMemcpyGot (by rw [hSym]; simp [env])
            · simp at hGotFlag
            · exact gotSlot_to_ptsTo_slwa hMemcpyGot (by rw [hSym]; simp [env])
            · exact gotSlot_to_ptsTo_slwa hPanicBorrowGot (by rw [hSym]; simp [env])
            · exact gotSlot_to_ptsTo_slwa hColdGot (by rw [hSym]; rfl)
            · exact gotSlot_to_ptsTo_slwa hColdGot (by rw [hSym]; rfl)
          calleeStacks := fun c hc => by
            simp only [cert, rNvXsi_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (simp [env, cert,
                rNvXsi_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allCert]; omega)
          dataRefAddrs := fun d hd => by
            simp only [cert, rNvXsi_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allCert,
              List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl
            exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
          dataRefGotSlots := fun d hd hGotFlag => by
            simp only [cert, rNvXsi_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allCert,
              List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl; simp at hGotFlag
          callIndSound := fun hCI => by cases hCI
          switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6_slwa fun args => ?_
  dsimp only [writeAllOkFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl; rcases h2.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) slwa_l2_cc fun ab _ => ?_
    have hFnEq : cert.toMidFn.fn = slwaFn := rfl
    rw [hFnEq, slwa_l2_allocas]
    dsimp only [midAllocaRes, midAllocaResAux, wpFnTerm]
    change ((X86.ptsToU64 holderPtr .full lockPtr ∗
             stdoutLockBufState lockPtr cap bufPtr Out outBytes bufBytes ∗
             X86.ptsTo dataPtr dqData bs) ∗
            (⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 8 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp, slwa_l2_entry]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗
           (X86.ptsToU64 holderPtr .full lockPtr ∗
            stdoutLockBufState lockPtr cap bufPtr Out outBytes bufBytes ∗
            X86.ptsTo dataPtr dqData bs ∗
            X86.ptsToUninit (ab 0) 8))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    change _ ⊢ wpBlockTerm
      (progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
      .erased env.toV4 env.callCfg slwaFn ab
      (slwaPostFn ab holderPtr lockPtr cap bufPtr dataPtr dqData Out bs step)
      (slwaPostFn ab holderPtr lockPtr cap bufPtr dataPtr dqData Out bs step)
      (fun o _ => runCfg.onExit o) 0 _
    have hBufLe : bufBytes.length ≤ cap.toNat := hInv.1
    have hBufLt64 : bufBytes.length < 2 ^ 64 := Nat.lt_of_le_of_lt hBufLe cap.isLt
    have hBufOfNat : (BitVec.ofNat 64 bufBytes.length).toNat = bufBytes.length := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBufLt64]
    have hBsOfNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBsLt]
    have hNoMemcpy : prog.fns 2 = none := by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty]
    have hNoFlush : prog.fns 3 = none := by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty]
    have hNoCold : prog.fns 7 = none := by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty]
    have hCallMemcpy : ∀ (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8)),
        dstOld.length = srcBs.length → srcBs.length < 2 ^ 64 →
        env.calls 2 ccSysv6
          (memcpyGenericFnSpec dst src (BitVec.ofNat 64 srcBs.length)
            (X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dqData srcBs)
            (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src dqData srcBs)
            memcpyStackNeed tls).spec :=
      fun dst src dstOld srcBs hEq hLt => Or.inr (Or.inl ⟨rfl, rfl, dst, src, dstOld, srcBs, hEq, hLt, rfl⟩)
    have hCallFlush : ∀ (outCur bufCur : List (BitVec 8)),
        bufCur.length ≤ cap.toNat →
        env.calls 3 ccSysv6
          (flushBufOkFnSpec (lockPtr + 0x18#64)
            (X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
             X86.ptsToU64 (lockPtr + 0x28#64) .full (BitVec.ofNat 64 bufCur.length) ∗
             X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
             stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur)
            (X86.ptsToU64 (lockPtr + 0x20#64) .full bufPtr ∗
             X86.ptsToU64 (lockPtr + 0x28#64) .full 0#64 ∗
             X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
             stdoutBufMem bufPtr cap.toNat [] ∗ Out (outCur ++ bufCur))
            flushStackNeed tls).spec :=
      fun outCur bufCur hLe => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, outCur, bufCur, hLe, rfl⟩))
    have hCallCold : ∀ (chunkPtr : BitVec 64) (outCur bufCur chunk : List (BitVec 8)),
        bufCur.length ≤ cap.toNat → chunk.length < 2 ^ 64 →
        let res := bufWriterStep cap.toNat outCur bufCur chunk
        env.calls 7 ccSysv6
          (bufWriterWriteAllColdOkFnSpec (lockPtr + 0x18#64) cap bufPtr
            (BitVec.ofNat 64 bufCur.length) (BitVec.ofNat 64 res.2.length)
            chunkPtr (BitVec.ofNat 64 chunk.length) 0#8
            (stdoutBufMem bufPtr cap.toNat bufCur ∗ Out outCur ∗ X86.ptsTo chunkPtr dqData chunk)
            (stdoutBufMem bufPtr cap.toNat res.2 ∗ Out res.1 ∗ X86.ptsTo chunkPtr dqData chunk)
            coldStackNeed tls).spec :=
      fun chunkPtr outCur bufCur chunk hLe hLt =>
        Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, chunkPtr, outCur, bufCur, chunk, hLe, hLt, rfl⟩)))
    -- Block 0 -> Block 1: borrow RefCell (`0 -> -1`) and call `memrchr(0x0a, dataPtr, bs.length)`
    dsimp only [stdoutLockBufState]
    unfold X86.ptsToU64
    prog_steps
    rename_i slotVal hSlotTy
    have hSlotLen : (Val.encodeLE .w64 slotVal).length = 8 := encodeLE_w64_len_slwa _ hSlotTy
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 1) (cc := ccSysv6Ret2)
      (spec := (memrchrFnSpecRelaxed 0x0a#64 dataPtr dqData bs memrchrStackNeed tls).spec)
      (F := X86.ptsTo holderPtr .full (AsmCore.leBytes64 lockPtr) ∗
            X86.ptsTo (lockPtr + 0x10#64) .full (AsmCore.leBytes64 0xffffffffffffffff#64) ∗
            X86.ptsTo (lockPtr + 0x18#64) .full (AsmCore.leBytes64 cap) ∗
            X86.ptsTo (lockPtr + 0x20#64) .full (AsmCore.leBytes64 bufPtr) ∗
            X86.ptsTo (lockPtr + 0x28#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 bufBytes.length)) ∗
            X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
            stdoutBufMem bufPtr cap.toNat bufBytes ∗ Out outBytes ∗
            X86.ptsTo (ab 0) .full (Val.encodeLE .w64 slotVal))
      (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
      (Or.inl ⟨rfl, rfl, rfl⟩) ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [memrchrFnSpecRelaxed, memrchrFnSpec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo dataPtr dqData bs ∗ _)) ?_
      refine X86.sepConj_mono ?_ (by sep_perm)
      exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial, hBsLt⟩ X86.Entails.rfl
    · intro rets
      change (_ ∗ _) ⊢ _
      dsimp only [memrchrFnSpecRelaxed, memrchrFnSpec]
      match rets with
      | [r0, r1] =>
        dsimp only
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
        refine X86.pure_sepConj_elim_left fun hMemPost => ?_
        cases hFind : findLastByte bs NEWLINE_BYTE with
        | none =>
          have hFind' : findLastByte bs 0x0a#8 = none := hFind
          have hR0 : r0 = .int .w64 0#64 := by simpa [hFind'] using hMemPost
          subst hR0
          -- Block 8: no newline in `bs`
          prog_steps; try norm_l2
          by_cases hBufZ : bufBytes.length = 0
          · have hCondT : (BitVec.ofNat 64 bufBytes.length == 0#64) = true := by simp [hBufZ]
            refine sep_ite_true_slwa hCondT ?_
            prog_steps_block
            have h13 := slwa_blk13 (runCfg := runCfg) (holderPtr := holderPtr) (dataPtr := dataPtr)
              (outBytes := outBytes) hBufLe hBufOfNat hBsLt hBsOfNat hAbBd
              hNoMemcpy hNoCold hCallMemcpy hCallCold (Val.encodeLE .w64 slotVal) hSlotLen hFind
            unfold X86.ptsToU64 at h13
            rw [show BitVec.ofNat 64 bufBytes.length = 0#64 by simp [hBufZ]] at h13
            rw [show BitVec.ofNat 64 bufBytes.length = 0#64 by simp [hBufZ]]
            exact X86.Entails.trans (by sep_perm) h13
          · have hBufPos : 0 < bufBytes.length := Nat.pos_of_ne_zero hBufZ
            have hCondF : (BitVec.ofNat 64 bufBytes.length == 0#64) = false := by
              apply beq_false_of_ne; intro hEq
              have hN := congrArg BitVec.toNat hEq
              rw [hBufOfNat] at hN; exact hBufZ hN
            refine sep_ite_false_slwa hCondF ?_
            prog_steps 1; prog_pure_n 10; prog_steps 1; prog_pure_n 10
            -- Read last byte `[bufPtr + bufBytes.length - 1]` and verify `≠ 0x0a`
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (stdoutBufMem bufPtr cap.toNat bufBytes ∗ _)) ?_
            refine X86.Entails.trans (X86.sepConj_mono_left _
              (stdoutBufMem_read_last hBufPos hBufLe (Nat.le_of_lt cap.isLt))) ?_
            refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
            refine X86.sepExists_elim fun pre => ?_
            refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
            refine X86.sepExists_elim fun suf => ?_
            refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
            refine X86.pure_sepConj_elim_left fun ⟨_, hWinEq, hRawLen', hRawTake'⟩ => ?_
            have hAddrLast : bufPtr + BitVec.ofNat 64 bufBytes.length + 0xffffffffffffffff#64 =
                bufPtr + BitVec.ofNat 64 (bufBytes.length - 1) := by
              have hk : BitVec.ofNat 64 bufBytes.length =
                  BitVec.ofNat 64 (bufBytes.length - 1) + 1#64 := by
                rw [← BitVec.ofNat_add, show bufBytes.length - 1 + 1 = bufBytes.length by omega]
              rw [BitVec.add_assoc, hk, BitVec.add_assoc,
                show (1#64 : BitVec 64) + 0xffffffffffffffff#64 = 0#64 from rfl, BitVec.add_zero]
            rw [hAddrLast]
            prog_steps
            have hLastNe : bufBytes[bufBytes.length - 1]'(by omega) ≠ NEWLINE_BYTE :=
              hInv.2 _ (List.getElem_mem _)
            have hCmpF : (bufBytes[bufBytes.length - 1]'(by omega) == 0x0a#8) = false :=
              beq_false_of_ne hLastNe
            refine sep_ite_true_slwa
              (by simp [bne, hCmpF]) ?_
            have hReBuf : (X86.ptsTo bufPtr .full pre ∗
                X86.ptsTo (bufPtr + BitVec.ofNat 64 (bufBytes.length - 1)) .full
                  [bufBytes[bufBytes.length - 1]'(by omega)] ∗
                X86.ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full suf) ⊢
                stdoutBufMem bufPtr cap.toNat bufBytes := by
              unfold stdoutBufMem
              rw [← hWinEq]
              refine X86.Entails.trans ?_
                (X86.sepExists_intro _ (pre ++ [bufBytes[bufBytes.length - 1]'(by omega)] ++ suf))
              exact X86.pure_sepConj_intro_left ⟨hRawLen', hRawTake'⟩ X86.Entails.rfl
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ ((X86.ptsTo bufPtr .full pre ∗
                    X86.ptsTo (bufPtr + BitVec.ofNat 64 (bufBytes.length - 1)) .full
                      [bufBytes[bufBytes.length - 1]'(by omega)] ∗
                    X86.ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full suf) ∗ _)) ?_
            refine X86.Entails.trans (X86.sepConj_mono_left _ hReBuf) ?_
            have h13 := slwa_blk13 (runCfg := runCfg) (holderPtr := holderPtr) (dataPtr := dataPtr)
              (outBytes := outBytes) hBufLe hBufOfNat hBsLt hBsOfNat hAbBd
              hNoMemcpy hNoCold hCallMemcpy hCallCold (Val.encodeLE .w64 slotVal) hSlotLen hFind
            unfold X86.ptsToU64 at h13
            exact X86.Entails.trans (by sep_perm) h13
        | some idx =>
          have hFind' : findLastByte bs 0x0a#8 = some idx := hFind
          rcases (by simpa [hFind'] using hMemPost :
              r0 = .int .w64 1#64 ∧ r1 = .int .w64 (BitVec.ofNat 64 idx)) with ⟨hR0, hR1⟩
          subst hR0; subst hR1
          obtain ⟨hIdxLt, _, _⟩ := findLastByte_some_props hFind
          have hPrefLt64 : idx + 1 < 2 ^ 64 := by omega
          have hPrefOfNat : (BitVec.ofNat 64 (idx + 1)).toNat = idx + 1 := by
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPrefLt64]
          have hIncIdx : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
            rw [BitVec.ofNat_add]
          have hSubRem : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 (idx + 1) =
              BitVec.ofNat 64 (bs.length - (idx + 1)) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hPrefOfNat, hBsOfNat]; omega)),
              hBsOfNat, hPrefOfNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : bs.length - (idx + 1) < 2 ^ 64)]
          have hUltF : BitVec.ult (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 (idx + 1)) = false := by
            simp only [BitVec.ult, hBsOfNat, hPrefOfNat, decide_eq_false_iff_not]; omega
          -- Block 2: `r12 = idx + 1`, `rbx = bs.length - (idx + 1)`
          prog_steps; try norm_l2
          rw [hIncIdx]
          refine sep_ite_false_slwa hUltF ?_
          rw [hSubRem]
          -- Block 3: check `bufLen == 0`
          prog_steps; try norm_l2
          by_cases hBufZ : bufBytes.length = 0
          · have hBufNil : bufBytes = [] := List.eq_nil_of_length_eq_zero hBufZ
            subst hBufNil
            have hCondT : (BitVec.ofNat 64 0 == 0#64) = true := rfl
            refine sep_ite_true_slwa hCondT ?_
            -- Block 15: direct `unixStdoutWriteAll(dataPtr, idx + 1)` -> Block 19
            prog_steps
            refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo dataPtr dqData bs ∗ _)) ?_
            refine X86.Entails.trans (X86.sepConj_mono_left _
              (X86.Entails.of_eq (ptsTo_split_prefix_slwa (addr := dataPtr) (bs := bs) (k := idx + 1) (by omega) (Nat.le_of_lt hBsLt)))) ?_
            have hTakeLen : (bs.take (idx + 1)).length = idx + 1 := by
              simp [List.length_take, Nat.min_eq_left (by omega : idx + 1 ≤ bs.length)]
            refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
              (sym := 4) (cc := ccSysv6)
              (spec := (stdoutRawWriteAllOkFnSpec dataPtr (BitVec.ofNat 64 (bs.take (idx + 1)).length)
                (Out outBytes ∗ X86.ptsTo dataPtr dqData (bs.take (idx + 1)))
                (Out (outBytes ++ bs.take (idx + 1)) ∗ X86.ptsTo dataPtr dqData (bs.take (idx + 1)))
                unixWriteStackNeed tls).spec)
              (F := X86.ptsTo (dataPtr + BitVec.ofNat 64 (idx + 1)) dqData (bs.drop (idx + 1)) ∗
                    X86.ptsTo holderPtr .full (AsmCore.leBytes64 lockPtr) ∗
                    X86.ptsTo (lockPtr + 0x10#64) .full (AsmCore.leBytes64 0xffffffffffffffff#64) ∗
                    X86.ptsTo (lockPtr + 0x18#64) .full (AsmCore.leBytes64 cap) ∗
                    X86.ptsTo (lockPtr + 0x20#64) .full (AsmCore.leBytes64 bufPtr) ∗
                    X86.ptsTo (lockPtr + 0x28#64) .full (AsmCore.leBytes64 0#64) ∗
                    X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
                    stdoutBufMem bufPtr cap.toNat [] ∗
                    X86.ptsTo (ab 0) .full (Val.encodeLE .w64 slotVal))
              (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dataPtr, outBytes, bs.take (idx + 1), by omega, rfl⟩)))) ?_ ?_
            · change _ ⊢ (_ ∗ _)
              dsimp only [stdoutRawWriteAllOkFnSpec, envGetList, envGet]
              simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ ((Out outBytes ∗ X86.ptsTo dataPtr dqData (bs.take (idx + 1))) ∗ _)) ?_
              refine X86.sepConj_mono ?_ (by sep_perm)
              exact X86.pure_sepConj_intro_left ⟨trivial, by rw [hTakeLen]⟩ X86.Entails.rfl
            · intro rets
              change (_ ∗ _) ⊢ _
              dsimp only [stdoutRawWriteAllOkFnSpec]
              refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜rets = [.int .w64 0#64]⌝ ∗ _)) ?_
              refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
              prog_steps_block
              have hReData : (X86.ptsTo dataPtr dqData (bs.take (idx + 1)) ∗
                  X86.ptsTo (dataPtr + BitVec.ofNat 64 (idx + 1)) dqData (bs.drop (idx + 1))) ⊢
                  X86.ptsTo dataPtr dqData bs := by
                rw [← ptsTo_split_prefix_slwa (addr := dataPtr) (bs := bs) (k := idx + 1) (by omega) (Nat.le_of_lt hBsLt)]
                exact X86.Entails.rfl
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ ((X86.ptsTo dataPtr dqData (bs.take (idx + 1)) ∗
                      X86.ptsTo (dataPtr + BitVec.ofNat 64 (idx + 1)) dqData (bs.drop (idx + 1))) ∗ _)) ?_
              refine X86.Entails.trans (X86.sepConj_mono_left _ hReData) ?_
              have h19 := slwa_blk19 (runCfg := runCfg) (holderPtr := holderPtr) (dataPtr := dataPtr)
                (outBytes := outBytes) (bufBytes := []) hBsLt hAbBd hNoMemcpy hNoCold hCallMemcpy hCallCold
                (Val.encodeLE .w64 slotVal) idx _ ‹_› hSlotLen hFind
              unfold X86.ptsToU64 at h19
              rw [List.append_nil] at h19
              exact X86.Entails.trans (by sep_perm) h19
          · have hCondF : (BitVec.ofNat 64 bufBytes.length == 0#64) = false := by
              apply beq_false_of_ne; intro hEq
              have hN := congrArg BitVec.toNat hEq
              rw [hBufOfNat] at hN; exact hBufZ hN
            refine sep_ite_false_slwa hCondF ?_
            -- Block 4: `bufBytes ≠ []`, check `(idx + 1) < cap - bufBytes.length`
            prog_steps; try norm_l2
            have hSubNat : (cap - BitVec.ofNat 64 bufBytes.length).toNat = cap.toNat - bufBytes.length := by
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hBufOfNat]; exact hBufLe)), hBufOfNat]
            have hTakeLen : (bs.take (idx + 1)).length = idx + 1 := by
              simp [List.length_take, Nat.min_eq_left (by omega : idx + 1 ≤ bs.length)]
            by_cases hPrefLt : idx + 1 < cap.toNat - bufBytes.length
            · have hUleF : BitVec.ule (cap - BitVec.ofNat 64 bufBytes.length) (BitVec.ofNat 64 (idx + 1)) = false := by
                simp only [BitVec.ule, hSubNat, hPrefOfNat, decide_eq_false_iff_not]; omega
              refine sep_ite_false_slwa hUleF ?_
              -- Block 5: `memcpy(bufPtr + bufLen, dataPtr, idx + 1)` -> Block 6 (`flush_buf`)
              prog_steps
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ (stdoutBufMem bufPtr cap.toNat bufBytes ∗ _)) ?_
              refine X86.Entails.trans (X86.sepConj_mono_left _
                (stdoutBufMem_write_slice (bufBytes := bufBytes) (chunk := bs.take (idx + 1)) (by omega) (Nat.le_of_lt cap.isLt))) ?_
              refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
              refine X86.sepExists_elim fun pre => ?_
              refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
              refine X86.sepExists_elim fun dstOld => ?_
              refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
              refine X86.sepExists_elim fun suf => ?_
              refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
              refine X86.pure_sepConj_elim_left fun ⟨_, hPreEq, hDstLen, hSufLen⟩ => ?_
              rcases hPreEq.symm with rfl
              refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo dataPtr dqData bs ∗ _)) ?_
              refine X86.Entails.trans (X86.sepConj_mono_left _
                (X86.Entails.of_eq (ptsTo_split_prefix_slwa (addr := dataPtr) (bs := bs) (k := idx + 1) (by omega) (Nat.le_of_lt hBsLt)))) ?_
              refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
                (sym := 2) (cc := ccSysv6)
                (spec := (memcpyGenericFnSpec (bufPtr + BitVec.ofNat 64 bufBytes.length) dataPtr
                  (BitVec.ofNat 64 (bs.take (idx + 1)).length)
                  (X86.ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full dstOld ∗
                   X86.ptsTo dataPtr dqData (bs.take (idx + 1)))
                  (X86.ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full (bs.take (idx + 1)) ∗
                   X86.ptsTo dataPtr dqData (bs.take (idx + 1)))
                  memcpyStackNeed tls).spec)
                (F := X86.ptsTo bufPtr .full bufBytes ∗
                      X86.ptsTo (bufPtr + BitVec.ofNat 64 (bufBytes.length + (bs.take (idx + 1)).length)) .full suf ∗
                      X86.ptsTo (dataPtr + BitVec.ofNat 64 (idx + 1)) dqData (bs.drop (idx + 1)) ∗
                      X86.ptsTo holderPtr .full (AsmCore.leBytes64 lockPtr) ∗
                      X86.ptsTo (lockPtr + 0x10#64) .full (AsmCore.leBytes64 0xffffffffffffffff#64) ∗
                      X86.ptsTo (lockPtr + 0x18#64) .full (AsmCore.leBytes64 cap) ∗
                      X86.ptsTo (lockPtr + 0x20#64) .full (AsmCore.leBytes64 bufPtr) ∗
                      X86.ptsTo (lockPtr + 0x28#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 bufBytes.length)) ∗
                      X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
                      Out outBytes ∗ X86.ptsTo (ab 0) .full (Val.encodeLE .w64 slotVal))
                (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
                (Or.inr (Or.inl ⟨rfl, rfl, bufPtr + BitVec.ofNat 64 bufBytes.length, dataPtr, dstOld,
                  bs.take (idx + 1), hDstLen, by omega, rfl⟩)) ?_ ?_
              · change _ ⊢ (_ ∗ _)
                dsimp only [memcpyGenericFnSpec, envGetList, envGet]
                simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                refine X86.Entails.trans (by sep_perm :
                  _ ⊢ ((X86.ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full dstOld ∗
                        X86.ptsTo dataPtr dqData (bs.take (idx + 1))) ∗ _)) ?_
                refine X86.sepConj_mono ?_ (by sep_perm)
                exact X86.pure_sepConj_intro_left ⟨trivial, trivial, by rw [hTakeLen]⟩ X86.Entails.rfl
              · intro rets
                change (_ ∗ _) ⊢ _
                dsimp only [memcpyGenericFnSpec]
                refine X86.Entails.trans (by sep_perm :
                  _ ⊢ (⌜rets = [.int .w64 (bufPtr + BitVec.ofNat 64 bufBytes.length)]⌝ ∗ _)) ?_
                refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
                refine X86.pure_sepConj_elim_left fun _ => ?_
                prog_steps_block
                have hLenAdd : BitVec.ofNat 64 bufBytes.length + BitVec.ofNat 64 (idx + 1) =
                    BitVec.ofNat 64 (bufBytes ++ bs.take (idx + 1)).length := by
                  rw [List.length_append, hTakeLen]; simp [BitVec.ofNat_add]
                rw [hLenAdd]
                have hReBuf := stdoutBufMem_recombine_slice (bufPtr := bufPtr) (cap := cap.toNat)
                  (bufBytes := bufBytes) (chunk := bs.take (idx + 1)) (suf := suf) (by omega) (Nat.le_of_lt cap.isLt) hSufLen
                have hReData : (X86.ptsTo dataPtr dqData (bs.take (idx + 1)) ∗
                    X86.ptsTo (dataPtr + BitVec.ofNat 64 (idx + 1)) dqData (bs.drop (idx + 1))) ⊢
                    X86.ptsTo dataPtr dqData bs := by
                  rw [← ptsTo_split_prefix_slwa (addr := dataPtr) (bs := bs) (k := idx + 1) (by omega) (Nat.le_of_lt hBsLt)]
                  exact X86.Entails.rfl
                refine X86.Entails.trans (by sep_perm :
                  _ ⊢ ((X86.ptsTo bufPtr .full bufBytes ∗
                        X86.ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full (bs.take (idx + 1)) ∗
                        X86.ptsTo (bufPtr + BitVec.ofNat 64 (bufBytes.length + (bs.take (idx + 1)).length)) .full suf) ∗
                       (X86.ptsTo dataPtr dqData (bs.take (idx + 1)) ∗
                        X86.ptsTo (dataPtr + BitVec.ofNat 64 (idx + 1)) dqData (bs.drop (idx + 1))) ∗ _)) ?_
                refine X86.Entails.trans (X86.sepConj_mono hReBuf (X86.sepConj_mono_left _ hReData)) ?_
                have h6 := slwa_blk6 (runCfg := runCfg) (holderPtr := holderPtr) (dataPtr := dataPtr)
                  (outBytes := outBytes) (bufBytes := bufBytes)
                  hBsLt hAbBd hNoMemcpy hNoFlush hNoCold
                  hCallMemcpy hCallFlush hCallCold
                  (Val.encodeLE .w64 slotVal) idx outBytes (bufBytes ++ bs.take (idx + 1))
                  hSlotLen hFind (by simp; omega) (by simp [List.append_assoc])
                unfold X86.ptsToU64 at h6
                exact X86.Entails.trans (by dsimp only [Val.encodeLE, Val.asInt]; sep_perm) h6
            · have hPrefGe : cap.toNat - bufBytes.length ≤ idx + 1 := Nat.le_of_not_lt hPrefLt
              have hUleT : BitVec.ule (cap - BitVec.ofNat 64 bufBytes.length) (BitVec.ofNat 64 (idx + 1)) = true := by
                simp only [BitVec.ule, hSubNat, hPrefOfNat, decide_eq_true_eq]; exact hPrefGe
              refine sep_ite_true_slwa hUleT ?_
              -- Block 25: `write_all_cold(lockPtr + 0x18, dataPtr, idx + 1)` -> Block 26 -> Block 6
              prog_steps
              rename_i uA hUA uB hUB uC hUC
              obtain ⟨_, rfl⟩ := val_eq_int_w64_slwa hUA
              obtain ⟨_, rfl⟩ := val_eq_int_w64_slwa hUB
              obtain ⟨_, rfl⟩ := val_eq_int_w64_slwa hUC
              refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo dataPtr dqData bs ∗ _)) ?_
              refine X86.Entails.trans (X86.sepConj_mono_left _
                (X86.Entails.of_eq (ptsTo_split_prefix_slwa (addr := dataPtr) (bs := bs) (k := idx + 1) (by omega) (Nat.le_of_lt hBsLt)))) ?_
              let resP := bufWriterStep cap.toNat outBytes bufBytes (bs.take (idx + 1))
              refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
                (sym := 7) (cc := ccSysv6)
                (spec := (bufWriterWriteAllColdOkFnSpec (lockPtr + 0x18#64) cap bufPtr
                  (BitVec.ofNat 64 bufBytes.length) (BitVec.ofNat 64 resP.2.length)
                  dataPtr (BitVec.ofNat 64 (bs.take (idx + 1)).length) 0#8
                  (stdoutBufMem bufPtr cap.toNat bufBytes ∗ Out outBytes ∗
                   X86.ptsTo dataPtr dqData (bs.take (idx + 1)))
                  (stdoutBufMem bufPtr cap.toNat resP.2 ∗ Out resP.1 ∗
                   X86.ptsTo dataPtr dqData (bs.take (idx + 1)))
                  coldStackNeed tls).spec)
                (F := X86.ptsTo (dataPtr + BitVec.ofNat 64 (idx + 1)) dqData (bs.drop (idx + 1)) ∗
                      X86.ptsTo holderPtr .full (AsmCore.leBytes64 lockPtr) ∗
                      X86.ptsTo (lockPtr + 0x10#64) .full (AsmCore.leBytes64 0xffffffffffffffff#64) ∗
                      X86.ptsTo (ab 0) .full (Val.encodeLE .w64 slotVal))
                (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
                (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, dataPtr, outBytes, bufBytes,
                  bs.take (idx + 1), hBufLe, by omega, rfl⟩)))) ?_ ?_
              · change _ ⊢ (_ ∗ _)
                dsimp only [bufWriterWriteAllColdOkFnSpec, envGetList, envGet]
                simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                rw [bv64_add_add_const lockPtr 0x18#64 8#64 0x20#64,
                  bv64_add_add_const lockPtr 0x18#64 0x10#64 0x28#64,
                  bv64_add_add_const lockPtr 0x18#64 0x18#64 0x30#64]
                unfold X86.ptsToU64
                refine X86.Entails.trans (by sep_perm :
                  _ ⊢ ((X86.ptsTo (lockPtr + 0x18#64) .full (AsmCore.leBytes64 cap) ∗
                        X86.ptsTo (lockPtr + 0x20#64) .full (AsmCore.leBytes64 bufPtr) ∗
                        X86.ptsTo (lockPtr + 0x28#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 bufBytes.length)) ∗
                        X86.ptsTo (lockPtr + 0x30#64) .full [0#8] ∗
                        stdoutBufMem bufPtr cap.toNat bufBytes ∗ Out outBytes ∗
                        X86.ptsTo dataPtr dqData (bs.take (idx + 1))) ∗ _)) ?_
                refine X86.sepConj_mono ?_ (by sep_perm)
                exact X86.pure_sepConj_intro_left ⟨trivial, trivial, by rw [hTakeLen], by rw [hBufOfNat]; exact hBufLe⟩
                  X86.Entails.rfl
              · intro rets
                change (_ ∗ _) ⊢ _
                dsimp only [bufWriterWriteAllColdOkFnSpec]
                rw [bv64_add_add_const lockPtr 0x18#64 8#64 0x20#64,
                  bv64_add_add_const lockPtr 0x18#64 0x10#64 0x28#64,
                  bv64_add_add_const lockPtr 0x18#64 0x18#64 0x30#64,
                  show (if (BitVec.ofNat 64 (bs.take (idx + 1)).length).toNat < cap.toNat then (0#8 : BitVec 8) else 0#8) = 0#8 by
                    by_cases h : (BitVec.ofNat 64 (bs.take (idx + 1)).length).toNat < cap.toNat <;> simp []]
                refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜rets = [.int .w64 0#64]⌝ ∗ _)) ?_
                refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
                prog_steps_block
                prog_steps_block
                have hResPLen : resP.2.length ≤ cap.toNat := by
                  dsimp only [resP, bufWriterStep]
                  split
                  · split <;> simp <;> omega
                  · split <;> simp <;> omega
                have hResPCat : resP.1 ++ resP.2 = outBytes ++ bufBytes ++ bs.take (idx + 1) :=
                  bufWriterStep_concat cap.toNat outBytes bufBytes (bs.take (idx + 1)) hBufLe
                have hReData : (X86.ptsTo dataPtr dqData (bs.take (idx + 1)) ∗
                    X86.ptsTo (dataPtr + BitVec.ofNat 64 (idx + 1)) dqData (bs.drop (idx + 1))) ⊢
                    X86.ptsTo dataPtr dqData bs := by
                  rw [← ptsTo_split_prefix_slwa (addr := dataPtr) (bs := bs) (k := idx + 1) (by omega) (Nat.le_of_lt hBsLt)]
                  exact X86.Entails.rfl
                refine X86.Entails.trans (by sep_perm :
                  _ ⊢ ((X86.ptsTo dataPtr dqData (bs.take (idx + 1)) ∗
                        X86.ptsTo (dataPtr + BitVec.ofNat 64 (idx + 1)) dqData (bs.drop (idx + 1))) ∗ _)) ?_
                refine X86.Entails.trans (X86.sepConj_mono_left _ hReData) ?_
                have h6 := slwa_blk6 (runCfg := runCfg) (holderPtr := holderPtr) (dataPtr := dataPtr)
                  (outBytes := outBytes) (bufBytes := bufBytes)
                  hBsLt hAbBd hNoMemcpy hNoFlush hNoCold
                  hCallMemcpy hCallFlush hCallCold
                  (Val.encodeLE .w64 slotVal) idx resP.1 resP.2
                  hSlotLen hFind hResPLen hResPCat
                unfold X86.ptsToU64 at h6 ⊢
                exact X86.Entails.trans (by sep_perm) h6
      | [] | [_] | _ :: _ :: _ :: _ =>
        exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
          (X86.pure_sepConj_elim_left False.elim)
  · exact X86.pure_elim False.elim

end

end VerifiedLibraries.RustStdX86
