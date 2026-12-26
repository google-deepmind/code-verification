/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Syntax -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptFinishEval -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Lib.Avl
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptPostRoEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigCallWrapEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval

/-!
# `SigAcceptEval` — Evaluator Correctness for `sigHandleAcceptFn`

Proves `EvalOk` for `sigHandleAcceptFn` (`SigProg.lean`), covering header validation,
replay-triple rejection, KOSK sender check (`findHonestPrin` / `isAdvReg`), principal/SPK/OPK
lookups, seen-Kyber + canonical + X25519 non-zero + KEM decapsulation checks, and delegation to
`sigAcceptFinishFn` (`SigAcceptFinishEval.eval_sigAcceptFinishFn`).
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptEval

open OracleComp
open _root_.SignalPqxdh (PrimQuery SigQuery DdhQuery Bytes Setup QueryBudget HandshakeHdr
  PrincipalEntry SpkBundleEntry OpkEntry SessionId KeyIndResponse primSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FEnv FVar FStmt FProg FCost OracleHandler evalFStmt mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (seqList)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (optToFVal idPrimIsCanonical idPrimX25519 idPrimKemDecaps)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle DdhCostBounded primSigDdhInstalled_primFn primSigDdhOverhead eval_primSigDdhFn_ok)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId idHasTriple idFindHonestPrin idIsAdvReg idFindSpkByKey idFindOpkByKey idHasSeenKyber mkRespNone handshakeHdrToFVal keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded primCapBound prinEntryToFVal spkEntryToFVal opkEntryToFVal tripleToFVal seenKyberToFVal hdrBytesLe primCap_le_of_inputs1 primCap_le_of_inputs2 shortAns_x25519_len shortAns_kemDecaps_len)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (evalFStmt_call_pure eval_hasTripleFn eval_findPrinByIdFn eval_findSpkByKeyFn eval_findOpkByKeyFn eval_hasSeenKyberFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort primUnitStep primUnitBulk primUnitHeap mul_primCapBound_le findHonestPrinSpec isAdvRegSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptPostRoEval (opkOptToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (idSigFindPrinById idSigAcceptFinish sigHandleAcceptFn sigFProg sigFProg_primSigDdhInstalled)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase (EnvAgrees RegMap SigVMState sigVMStateToFVal SigVMInv SigVMStructInv envAgrees_mkCalleeEnv evalOk_block evalOk_peel linEq_sound linLe_sound ls lv nat_le_ble rmGet rmSet sigFProg_get_hasTriple sigFProg_get_findPrinById sigFProg_get_findSpkByKey sigFProg_get_findOpkByKey sigFProg_get_hasSeenKyber sigFProg_get_acceptFinish)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval (fcost_add_steps_eq fcost_add_bulk_eq fcost_add_q_eq fcost_add_heap_eq)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval (ddhUnitStep ddhUnitBulk ddhUnitHeap)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigCallWrapEval (primUnitStep_mono primUnitHeap_mono eval_call_findHonestPrin_sig eval_call_isAdvReg_sig eval_call_kemDecaps_sig)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval (evalOk_seq_pureStmt)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptFinishEval (SigRespUsedInv sigAcceptFinishSpec eval_sigAcceptFinishFn)

public section

/-! ## 1. Specifications (`sigAcceptHdrOk`, `sigAcceptOpkLookup`, `sigHandleAcceptSpec`) -/

/-- Header well-formedness check performed at entry to `sigHandleAcceptFn`. -/
@[expose] def sigAcceptHdrOk (isOpk : Bool) (j thirdVal : Nat) (hdr : HandshakeHdr) : Bool :=
  hdr.spkId == UInt32.ofNat j && hdr.pqspkId == UInt32.ofNat j &&
  (if isOpk then hdr.opkId? == some (UInt32.ofNat thirdVal) else hdr.opkId? == none) &&
  hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32

/-- Optional OPK lookup and unconsumed check performed by `sigHandleAcceptFn`. -/
@[expose] def sigAcceptOpkLookup {S : Setup} (vs : SigVMState S) (isOpk : Bool)
    (k j thirdVal : Nat) : Option (Option OpkEntry) :=
  if isOpk then
    match vs.st.inner.fg.base.opkEntries.find? fun p => p.1 == (k, j, thirdVal) with
    | none => none
    | some (_, oEntry) => if oEntry.consumed then none else some (some oEntry)
  else some none

/-- Post-lookup DH/KEM check and finish phase of `sigHandleAcceptFn`. -/
@[expose] def sigHandleAcceptPostLookupSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (vs : SigVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat)
    (sid : SessionId S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (oEntry? : Option OpkEntry) (hdr : HandshakeHdr) (senderHonest : Bool) :
    OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) :=
  let replayOk := !decide ((k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∈ vs.st.inner.fg.base.seenKyberBaseKeys)
  let zeros := List.replicate 32 (0 : UInt8)
  emitPrim (.isCanonical hdr.ekAPk) >>= fun isCanon =>
  emitPrim (.x25519 zeros hdr.ikAPk) >>= fun dh1Zero =>
  emitPrim (.x25519 zeros hdr.ekAPk) >>= fun dh2Zero =>
  (match oEntry? with | some oe => emitPrim (.x25519 oe.opkSk hdr.ekAPk) | none => pure []) >>= fun dh4Check =>
  emitPrim (.kemDecaps bEntry.pqspkSk hdr.kemCt) >>= fun ss? =>
  let dh4Ok := if isOpk then !(dh4Check == zeros) else true
  if replayOk && isCanon && !(dh1Zero == zeros) && !(dh2Zero == zeros) && dh4Ok then
    match ss? with
    | some ss => sigAcceptFinishSpec emitPrim emitDdh vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr senderHonest dh4Check ss
    | none => pure (vs, .noneResp)
  else pure (vs, .noneResp)

/-- Complete `FunVM` specification for `sigHandleAcceptFn` (`idSigHandleAccept`). -/
@[expose] def sigHandleAcceptSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (vs : SigVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat)
    (sid : SessionId S) (hdr : HandshakeHdr) :
    OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) :=
  if !sigAcceptHdrOk isOpk j.val thirdVal hdr then pure (vs, .noneResp)
  else if (if isOpk then vs.st.inner.fg.base.usedRecvOPK else vs.st.inner.fg.base.usedRecvNoOPK).contains (k.val, j.val, thirdVal) then
    pure (vs, .noneResp)
  else
    findHonestPrinSpec emitPrim vs.st.inner.fg.base.principals hdr.ikAPk >>= fun p? =>
    let senderHonest := p?.isSome
    (if senderHonest then pure true
     else isAdvRegSpec emitPrim (vs.st.inner.fg.advKeyPows.map fun p => (p.2, p.1)) hdr.ikAPk) >>= fun koskOk =>
    if !koskOk then pure (vs, .noneResp)
    else match vs.st.inner.fg.base.principals.find? fun p => p.1 == k.val with
    | none => pure (vs, .noneResp)
    | some (_, kEntry) =>
      match vs.st.inner.fg.base.spkBundles.find? fun p => p.1 == (k.val, j.val) with
      | none => pure (vs, .noneResp)
      | some (_, bEntry) =>
        match sigAcceptOpkLookup vs isOpk k.val j.val thirdVal with
        | none => pure (vs, .noneResp)
        | some oEntry? =>
          sigHandleAcceptPostLookupSpec emitPrim emitDdh vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr senderHonest

/-! ## 2. Compact Zero-`omega` Helpers & Prim Wrappers -/

private theorem uint32_beq_ofNat_eq {x : UInt32} {n : Nat} (hn : n < 2 ^ 32) :
    (x == UInt32.ofNat n) = (x.toNat == n) := by
  have hOf : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt hn
  cases h : (x.toNat == n)
  · simp only [beq_eq_false_iff_ne] at h ⊢; intro heq; apply h; rw [heq, hOf]
  · simp only [beq_iff_eq] at h ⊢; exact UInt32.toNat_inj.mp (h.trans hOf.symm)

private theorem option_uint32_beq_some_ofNat {o? : Option UInt32} {n : Nat} (hn : n < 2 ^ 32) :
    (o? == some (UInt32.ofNat n)) = match o? with | some x => x.toNat == n | none => false := by
  cases o? with | none => rfl | some x => exact uint32_beq_ofNat_eq hn

private theorem list_contains_eq_decide {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (a : α) :
    xs.contains a = decide (a ∈ xs) := by
  cases h : decide (a ∈ xs)
  · simp only [decide_eq_false_iff_not] at h; exact Bool.eq_false_iff.mpr fun hc => h (List.mem_of_elem_eq_true hc)
  · simp only [decide_eq_true_eq] at h; exact List.elem_eq_true_of_mem h

private theorem find_eq_some_fst {κ α : Type} [BEq κ] [LawfulBEq κ] :
    ∀ {xs : List (κ × α)} {k : κ} {e : κ × α}, xs.find? (fun p => p.1 == k) = some e → e.1 = k ∧ e ∈ xs
  | [], _, _, h => by simp at h
  | x :: xs, k, e, h => by
    simp only [List.find?] at h
    cases hx : (x.1 == k)
    · rw [hx] at h; obtain ⟨h1, h2⟩ := find_eq_some_fst h; exact ⟨h1, List.mem_cons_of_mem x h2⟩
    · rw [hx] at h; cases h; exact ⟨beq_iff_eq.mp hx, List.mem_cons_self⟩

private theorem evalOk_seq_cps {ι : Type} {W : OracleSpec ι} {α β : Type}
    {oracleSem : OracleHandler W} {p : FProg} {fuel : Nat}
    {s1 s2 : FStmt} {e : FEnv} {m1 : OracleComp (unifSpec + W) α} {m2 : α → OracleComp (unifSpec + W) β}
    {P1 : α → FEnv → FCost → Prop} {post : β → FEnv → FCost → Prop}
    (h1 : EvalOk oracleSem p fuel s1 e m1 P1)
    (h2 : ∀ a e1 c1, P1 a e1 c1 → EvalOk oracleSem p fuel s2 e1 (m2 a) (fun b e2 c2 => post b e2 (c1 + c2))) :
    EvalOk oracleSem p fuel (.seq s1 s2) e (m1 >>= m2) post :=
  (EvalOk.seq (post2 := fun _ _ c1 b e2 c2 => post b e2 (c1 + c2)) h1 h2).conseq rfl
    (by rintro b e2 c ⟨a, e1, c1, c2, _, hp, rfl⟩; exact hp)

private theorem evalOk_seq_unit {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s1 s2 : FStmt} {e : FEnv} {α : Type}
    {m : OracleComp (unifSpec + W) α} {P1 : Unit → FEnv → FCost → Prop} {post : α → FEnv → FCost → Prop}
    (h1 : EvalOk oracleSem p fuel s1 e (pure ()) P1)
    (h2 : ∀ u e1 c1, P1 u e1 c1 → EvalOk oracleSem p fuel s2 e1 m (fun a e2 c2 => post a e2 (c1 + c2))) :
    EvalOk oracleSem p fuel (.seq s1 s2) e m post :=
  (evalOk_seq_cps h1 h2).conseq (pure_bind () fun _ => m) (fun _ _ _ h => h)

section AcceptSection

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat}

private theorem eval_and26 {p : FProg} {fuel : Nat} {e : FEnv} {m : RegMap}
    {bCur bAdd : Bool} {src : FVar}
    (hA : EnvAgrees e m) (h26 : rmGet m 26 = some (.bool bCur))
    (hSrc : rmGet m src = some (.bool bAdd)) :
    EvalOk oracleSem p fuel (.ifTrue 26 (.mov 26 src) .skip) e (pure ())
      (fun _ e' c' => EnvAgrees e' (rmSet m 26 (.bool (bCur && bAdd))) ∧
        c'.q = 0 ∧ c'.bulk = 0 ∧ c'.steps ≤ 2 ∧ c'.heap = 0) := by
  cases bCur
  · refine EvalOk.ifTrue_false (hA.get 26 h26) (evalOk_block hA rfl rfl fun e' hA' =>
      ⟨hA'.rebind 26 (.bool false) (hA'.get 26 h26), rfl, rfl, nat_le_ble rfl, rfl⟩)
  · refine EvalOk.ifTrue_true (hA.get 26 h26) (evalOk_block (m' := rmSet m 26 (.bool bAdd)) (c := { steps := 1 }) hA
      (by simp only [SigEvalBase.runBlock, SigEvalBase.runAtom, SigEvalBase.rmBind, hSrc]) rfl
      fun e' hA' => ⟨hA', rfl, rfl, nat_le_ble rfl, rfl⟩)

/-- Unified postcondition for `sigHandleAcceptFn` and its internal stages. -/
private def AccPost {S : Setup} (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (cS cB cH mOn mOff : Nat) (vs : SigVMState S) (hdr : HandshakeHdr)
    (qM qC sP sM sC bP bM bC hP hM hC : Nat)
    (r : SigVMState S × KeyIndResponse) (e' : FEnv) (c : FCost) : Prop :=
  e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
  r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
  r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
  SigVMStructInv S (mOn + 1) mOff r.1 ∧ SigRespUsedInv r.1 ∧
  c.q ≤ qM * mOn + 4 * (mOff + mOn) + qC ∧
  ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
    SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2 ∧
    c.steps ≤ sP * primUnitStep (cS + 2) maxB + sM * mOn + (mOff + mOn) * (4 * ddhUnitStep cS + 68) + sC ∧
    c.bulk ≤ bP * primUnitBulk cB maxB + bM * (mOn * maxB) + (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) + bC ∧
    c.heap ≤ hP * primUnitHeap (cH + 3) maxB + hM * mOn + (mOff + mOn) * (4 * ddhUnitHeap cH + 34) + hC

private theorem AccPost.of_eq {S : Setup} {cS cB cH mOn mOff qM qC sP sM sC bP bM bC hP hM hC : Nat}
    {vs : SigVMState S} {hdr : HandshakeHdr} {r : SigVMState S × KeyIndResponse} {e' : FEnv} {c1 c2 : FCost}
    (h : AccPost emitPrim cS cB cH mOn mOff vs hdr qM qC sP sM sC bP bM bC hP hM hC r e' c1)
    (hq : c2.q = c1.q) (hs : c2.steps = c1.steps) (hb : c2.bulk = c1.bulk) (hh : c2.heap = c1.heap) :
    AccPost emitPrim cS cB cH mOn mOff vs hdr qM qC sP sM sC bP bM bC hP hM hC r e' c2 := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hq ▸ h.2.2.2.2.2.1, fun hSh hMB hInv hHdr => ?_⟩
  obtain ⟨a, b, s, bu, he⟩ := h.2.2.2.2.2.2 hSh hMB hInv hHdr
  exact ⟨a, b, hs ▸ s, hb ▸ bu, hh ▸ he⟩

private theorem eval_accNone_post {p : FProg} {S : Setup} {mOn mOff fuel : Nat}
    {vs : SigVMState S} {hdr : HandshakeHdr} {env : FEnv} {cPre : FCost}
    {qM qC sP sM sC bP bM bC hP hM hC : Nat}
    (hSt : SigVMStructInv S mOn mOff vs) (hRU : SigRespUsedInv vs) (h0 : env 0 = sigVMStateToFVal vs)
    (hq : cPre.q ≤ qM * mOn + 4 * (mOff + mOn) + qC)
    (hBnd : ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
      cPre.steps + 5 ≤ sP * primUnitStep (cS + 2) maxB + sM * mOn + (mOff + mOn) * (4 * ddhUnitStep cS + 68) + sC ∧
      cPre.bulk ≤ bP * primUnitBulk cB maxB + bM * (mOn * maxB) + (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) + bC ∧
      cPre.heap + 8 ≤ hP * primUnitHeap (cH + 3) maxB + hM * mOn + (mOff + mOn) * (4 * ddhUnitHeap cH + 34) + hC) :
    EvalOk oracleSem p fuel (mkRespNone 0 0 27 28) env (pure (vs, KeyIndResponse.noneResp))
      (fun r e' c => AccPost emitPrim cS cB cH mOn mOff vs hdr qM qC sP sM sC bP bM bC hP hM hC r e' (cPre + c)) := by
  refine evalOk_block (.cons h0 .nil) rfl rfl fun e' hA' =>
    ⟨hA'.get 0 rfl, rfl, rfl, hSt.mono (Nat.le_succ _) (Nat.le_refl _), hRU,
     by simp only [fcost_add_q_eq, Nat.add_zero]; exact hq, fun hSh hMB hInv hHdr => ?_⟩
  obtain ⟨hs, hb, hh⟩ := hBnd hSh hMB hInv hHdr
  exact ⟨hInv.mono (Nat.le_succ _) (Nat.le_refl _), trivial,
    by simp only [fcost_add_steps_eq]; exact hs,
    by simp only [fcost_add_bulk_eq, Nat.add_zero]; exact hb,
    by simp only [fcost_add_heap_eq]; exact hh⟩

private theorem prim_call_cost_le {cS cB cH maxB cap k oS oH : Nat} {c : FCost}
    (hB : 2 ^ 17 ≤ maxB) (hk : k ≤ 4) (hoS : oS ≤ 18) (hoH : oH ≤ 50) (hCap : cap ≤ primCapBound maxB)
    (hs : c.steps ≤ oS + cS * cap) (hb : c.bulk ≤ cB * cap) (hh : c.heap ≤ oH + cH * cap) :
    (({ steps := k } : FCost) + c).steps ≤ primUnitStep (cS + 2) maxB ∧
    (({ steps := k } : FCost) + c).bulk ≤ primUnitBulk cB maxB ∧
    (({ steps := k } : FCost) + c).heap ≤ primUnitHeap (cH + 3) maxB := by
  refine ⟨Nat.le_trans ?_ (primUnitStep_mono (Nat.le_add_right cS 2)),
    by simp only [fcost_add_bulk_eq, Nat.zero_add, primUnitBulk]
       exact Nat.le_trans hb (Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left cB hCap) (mul_primCapBound_le hB)) (Nat.le_add_right _ _)),
    Nat.le_trans ?_ (primUnitHeap_mono (Nat.le_add_right cH 3))⟩
  · simp only [fcost_add_steps_eq, primUnitStep]
    have h1 := Nat.add_le_add_left hs k
    rw [← Nat.add_assoc, Nat.add_comm (k + oS)] at h1
    exact Nat.le_trans h1 (Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left cS hCap) (mul_primCapBound_le hB))
      (Nat.le_trans (Nat.add_le_add hk hoS) (nat_le_ble rfl)))
  · simp only [fcost_add_heap_eq, Nat.zero_add, primUnitHeap]; rw [Nat.add_comm] at hh
    exact Nat.le_trans hh (Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left cH hCap) (mul_primCapBound_le hB))
      (Nat.le_trans hoH (nat_le_ble rfl)))

private theorem eval_call_isCanonical_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst arg : FVar) (env : FEnv) (pk : Bytes) (hArg : env arg = .bytes pk) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1) (.call dst (cryptoBaseId + idPrimIsCanonical) [arg]) env (emitPrim (.isCanonical pk))
      (fun ok e' c => e' = Function.update env dst (.bool ok) ∧ ok ∈ support (emitPrim (.isCanonical pk)) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → pk.length ≤ maxB →
          c.steps ≤ primUnitStep (cS + 2) maxB ∧ c.bulk ≤ primUnitBulk cB maxB ∧ c.heap ≤ primUnitHeap (cH + 3) maxB) := by
  refine EvalOk.call (primSigDdhInstalled_primFn (sigFProg_primSigDdhInstalled tO S b) (.isCanonical pk)) rfl ?_
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, hArg]
  refine (eval_primSigDdhFn_ok hO hC (sigFProg tO S b) fuel (.isCanonical pk)).conseq rfl
    fun ok e' c ⟨he0, hMem, hq, hs, hb, hh⟩ => ?_
  dsimp only [primSigDdhOverhead] at hs hh
  exact ⟨by rw [he0]; rfl, hMem, by simpa [fcost_add_q_eq] using hq, fun hB hPk =>
    prim_call_cost_le hB (nat_le_ble rfl) (nat_le_ble rfl) (nat_le_ble rfl)
      (primCap_le_of_inputs1 (q := .isCanonical pk) rfl rfl hPk) hs hb hh⟩

private theorem eval_call_x25519_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst v1 v2 : FVar) (env : FEnv) (sk pk : Bytes) (h1 : env v1 = .bytes sk) (h2 : env v2 = .bytes pk) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1) (.call dst (cryptoBaseId + idPrimX25519) [v1, v2]) env (emitPrim (.x25519 sk pk))
      (fun dh e' c => e' = Function.update env dst (.bytes dh) ∧ dh ∈ support (emitPrim (.x25519 sk pk)) ∧ c.q ≤ 1 ∧
        ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → sk.length ≤ maxB → pk.length ≤ maxB →
          c.steps ≤ primUnitStep (cS + 2) maxB ∧ c.bulk ≤ primUnitBulk cB maxB ∧ c.heap ≤ primUnitHeap (cH + 3) maxB) := by
  refine EvalOk.call (primSigDdhInstalled_primFn (sigFProg_primSigDdhInstalled tO S b) (.x25519 sk pk)) rfl ?_
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, h1, h2]
  refine (eval_primSigDdhFn_ok hO hC (sigFProg tO S b) fuel (.x25519 sk pk)).conseq rfl
    fun dh e' c ⟨he0, hMem, hq, hs, hb, hh⟩ => ?_
  dsimp only [primSigDdhOverhead] at hs hh
  exact ⟨by rw [he0]; rfl, hMem, by simpa [fcost_add_q_eq] using hq, fun hB hSk hPk =>
    prim_call_cost_le hB (nat_le_ble rfl) (nat_le_ble rfl) (nat_le_ble rfl)
      (primCap_le_of_inputs2 (q := .x25519 sk pk) rfl rfl hSk hPk) hs hb hh⟩

/-! ## 3. Pure Stage Lemmas (Header, Used-Recv, OPK Lookup) -/

private abbrev accBaseMap {S : Setup} (vs : SigVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv)
    (thirdVal : Nat) (hdr : HandshakeHdr) : RegMap :=
  [(0, sigVMStateToFVal vs), (1, .bool isOpk), (2, .nat k.val), (3, .nat j.val), (4, .nat thirdVal),
   (5, handshakeHdrToFVal hdr), (6, .bytes hdr.ikAPk), (7, .bytes hdr.ekAPk),
   (8, .nat hdr.spkId.toNat), (10, .nat hdr.pqspkId.toNat), (11, .bytes hdr.kemCt)]

private theorem eval_hdr_check_stage (p : FProg) (fuel : Nat) {S : Setup}
    (vs : SigVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv)
    (thirdVal : Nat) (hdr : HandshakeHdr)
    (hj32 : j.val < 2 ^ 32) (ht32 : isOpk = true → thirdVal < 2 ^ 32) :
    let env0 := mkCalleeEnv [sigVMStateToFVal vs, .bool isOpk, .nat k.val, .nat j.val,
      .nat thirdVal, handshakeHdrToFVal hdr]
    let sHdr := seqList [
      .getField 6 5 0, .getField 12 5 1, .getField 7 12 0, .getField 12 12 1,
      .getField 8 12 0, .getField 12 12 1, .getField 9 12 0, .getField 12 12 1,
      .getField 10 12 0, .getField 11 12 1, .natOp 13 .eq 8 3,
      .ifTrue 13 (.natOp 13 .eq 10 3) .skip,
      .ifTrue 13 (seqList [
        .getTag 14 9, .constNat 15 1, .natOp 16 .eq 14 15,
        .ifTrue 1 (seqList [.ifTrue 16 (seqList [.getPay 14 9, .natOp 13 .eq 14 4])
          (.constBool 13 false)]) (.boolNot 13 16) ]) .skip,
      .ifTrue 13 (seqList [.bytesLen 14 6, .constNat 15 32, .natOp 13 .eq 14 15]) .skip,
      .ifTrue 13 (seqList [.bytesLen 14 7, .constNat 15 32, .natOp 13 .eq 14 15]) .skip ]
    EvalOk oracleSem p fuel sHdr env0 (pure ()) (fun _ e1 c1 =>
      EnvAgrees e1 ((13, .bool (sigAcceptHdrOk isOpk j.val thirdVal hdr)) :: accBaseMap vs isOpk k j thirdVal hdr) ∧
      c1.q = 0 ∧ c1.bulk = 0 ∧ c1.steps ≤ 32 ∧ c1.heap ≤ 32) := by
  intro env0 sHdr
  dsimp only [sHdr, seqList]
  refine evalOk_peel (n := 11) (envAgrees_mkCalleeEnv _) rfl fun ea hAa => ?_
  have hAa' := hAa.rebind 13 (.bool (hdr.spkId.toNat == j.val)) (by rw [hAa.get 13 rfl]; rfl)
  set b12 : Bool := (hdr.spkId.toNat == j.val) && (hdr.pqspkId.toNat == j.val)
  set opkOk : Bool := if isOpk then (match hdr.opkId? with | some x => x.toNat == thirdVal | none => false) else hdr.opkId? == none
  have hB1 : EvalOk oracleSem p fuel (.ifTrue 13 (.natOp 13 .eq 10 3) .skip) ea (pure ())
      (fun _ eb cb => EnvAgrees eb ((13, .bool b12) :: (9, optToFVal (fun x : UInt32 => FVal.nat x.toNat) hdr.opkId?) :: accBaseMap vs isOpk k j thirdVal hdr) ∧
        cb.q = 0 ∧ cb.bulk = 0 ∧ cb.steps ≤ 2 ∧ cb.heap ≤ 2) := by
    have hMk : ∀ (e : FEnv) (m : RegMap), EnvAgrees e m →
        rmGet m 0 = some (sigVMStateToFVal vs) → rmGet m 1 = some (.bool isOpk) → rmGet m 2 = some (.nat k.val) →
        rmGet m 3 = some (.nat j.val) → rmGet m 4 = some (.nat thirdVal) → rmGet m 5 = some (handshakeHdrToFVal hdr) →
        rmGet m 6 = some (.bytes hdr.ikAPk) → rmGet m 7 = some (.bytes hdr.ekAPk) → rmGet m 8 = some (.nat hdr.spkId.toNat) →
        rmGet m 9 = some (optToFVal (fun x : UInt32 => FVal.nat x.toNat) hdr.opkId?) →
        rmGet m 10 = some (.nat hdr.pqspkId.toNat) → rmGet m 11 = some (.bytes hdr.kemCt) →
        e 13 = .bool b12 →
        EnvAgrees e ((13, .bool b12) :: (9, optToFVal (fun x : UInt32 => FVal.nat x.toNat) hdr.opkId?) :: accBaseMap vs isOpk k j thirdVal hdr) :=
      fun _ _ h h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 =>
        .cons h13 (.cons (h.get 9 h9) (.cons (h.get 0 h0) (.cons (h.get 1 h1) (.cons (h.get 2 h2) (.cons (h.get 3 h3)
        (.cons (h.get 4 h4) (.cons (h.get 5 h5) (.cons (h.get 6 h6) (.cons (h.get 7 h7) (.cons (h.get 8 h8)
        (.cons (h.get 10 h10) (.cons (h.get 11 h11) .nil))))))))))))
    cases hb1 : (hdr.spkId.toNat == j.val) <;>
      · have hAa1 := hAa'.rebind 13 (.bool _) (by rw [hAa'.get 13 rfl, hb1])
        refine evalOk_block hAa1 rfl rfl fun eb hAb =>
          ⟨hMk eb _ hAb rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (by rw [hAb.get 13 rfl]; simp only [b12, hb1]; rfl),
           rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
  refine evalOk_seq_unit hB1 fun _ eb cb ⟨hAb, hcbq, hcbb, hcbs, hcbh⟩ => ?_
  have hB2 : EvalOk oracleSem p fuel (.ifTrue 13 (seqList [.getTag 14 9, .constNat 15 1, .natOp 16 .eq 14 15,
        .ifTrue 1 (seqList [.ifTrue 16 (seqList [.getPay 14 9, .natOp 13 .eq 14 4]) (.constBool 13 false)]) (.boolNot 13 16)]) .skip)
      eb (pure ()) (fun _ ec cc => EnvAgrees ec ((13, .bool (b12 && opkOk)) :: accBaseMap vs isOpk k j thirdVal hdr) ∧
        cc.q = 0 ∧ cc.bulk = 0 ∧ cc.steps ≤ 8 ∧ cc.heap ≤ 10) := by
    have pack : ∀ {e : FEnv} {m : RegMap} {isOpk' b' : Bool}, EnvAgrees e m →
        rmGet m 0 = some (sigVMStateToFVal vs) → rmGet m 1 = some (.bool isOpk') → rmGet m 2 = some (.nat k.val) →
        rmGet m 3 = some (.nat j.val) → rmGet m 4 = some (.nat thirdVal) → rmGet m 5 = some (handshakeHdrToFVal hdr) →
        rmGet m 6 = some (.bytes hdr.ikAPk) → rmGet m 7 = some (.bytes hdr.ekAPk) → rmGet m 8 = some (.nat hdr.spkId.toNat) →
        rmGet m 10 = some (.nat hdr.pqspkId.toNat) → rmGet m 11 = some (.bytes hdr.kemCt) →
        e 13 = .bool b' →
        EnvAgrees e ((13, .bool b') :: accBaseMap vs isOpk' k j thirdVal hdr) :=
      fun h h0 h1 h2 h3 h4 h5 h6 h7 h8 h10 h11 h13 =>
        .cons h13 (.cons (h.get 0 h0) (.cons (h.get 1 h1) (.cons (h.get 2 h2) (.cons (h.get 3 h3)
        (.cons (h.get 4 h4) (.cons (h.get 5 h5) (.cons (h.get 6 h6) (.cons (h.get 7 h7) (.cons (h.get 8 h8)
        (.cons (h.get 10 h10) (.cons (h.get 11 h11) .nil)))))))))))
    cases h12 : b12 with
    | false =>
      have hAb' := hAb.rebind 13 (.bool false) (by rw [hAb.get 13 rfl, h12])
      exact evalOk_block hAb' rfl rfl fun ec hAc =>
        ⟨pack hAc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by rw [hAc.get 13 rfl]; rfl),
         rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
    | true =>
      have hAb' := hAb.rebind 13 (.bool true) (by rw [hAb.get 13 rfl, h12])
      cases hIs : isOpk <;> cases hOp : hdr.opkId? <;>
        · have hAb'' := (hAb'.rebind 1 (.bool _) (by rw [hAb'.get 1 rfl, hIs])).rebind 9
            (optToFVal (fun x : UInt32 => FVal.nat x.toNat) _) (by rw [hAb'.get 9 rfl, hOp])
          refine evalOk_block hAb'' rfl rfl fun ec hAc =>
            ⟨pack hAc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (by rw [hAc.get 13 rfl]; simp only [opkOk, hIs, hOp]; rfl),
             rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
  refine evalOk_seq_unit hB2 fun _ ec cc ⟨hAc, hccq, hccb, hccs, hcch⟩ => ?_
  have evalLenCheck : ∀ (e : FEnv) (bCur : Bool) (vB : FVar) (bs : Bytes),
      EnvAgrees e ((13, .bool bCur) :: accBaseMap vs isOpk k j thirdVal hdr) →
      rmGet ((13, .bool bCur) :: accBaseMap vs isOpk k j thirdVal hdr) vB = some (.bytes bs) →
      EvalOk oracleSem p fuel (.ifTrue 13 (seqList [.bytesLen 14 vB, .constNat 15 32, .natOp 13 .eq 14 15]) .skip) e (pure ())
        (fun _ e' c' => EnvAgrees e' ((13, .bool (bCur && (bs.length == 32))) :: accBaseMap vs isOpk k j thirdVal hdr) ∧
          c'.q = 0 ∧ c'.bulk = 0 ∧ c'.steps ≤ 4 ∧ c'.heap ≤ 6) := by
    intro e bCur vB bs hA hvB
    cases bCur with
    | false => exact evalOk_block hA rfl rfl fun _ hA' => ⟨hA', rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
    | true =>
      refine evalOk_block hA (by simp only [seqList, SigEvalBase.runBlock, SigEvalBase.runAtom,
          SigEvalBase.rmBind, SigEvalBase.rmBind2, SigEvalBase.rmBool, SigEvalBase.rmBytes, hvB]; rfl) rfl fun e' hA' =>
        ⟨.cons (by rw [hA'.get 13 rfl]; rfl) (.cons (hA'.get 0 rfl) (.cons (hA'.get 1 rfl) (.cons (hA'.get 2 rfl)
          (.cons (hA'.get 3 rfl) (.cons (hA'.get 4 rfl) (.cons (hA'.get 5 rfl) (.cons (hA'.get 6 rfl)
          (.cons (hA'.get 7 rfl) (.cons (hA'.get 8 rfl) (.cons (hA'.get 10 rfl) (.cons (hA'.get 11 rfl) .nil))))))))))),
         rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
  refine evalOk_seq_unit (evalLenCheck ec (b12 && opkOk) 6 hdr.ikAPk hAc rfl) fun _ ed cd ⟨hAd, hcdq, hcdb, hcds, hcdh⟩ => ?_
  refine (evalLenCheck ed (b12 && opkOk && (hdr.ikAPk.length == 32)) 7 hdr.ekAPk hAd rfl).conseq rfl
    fun _ ee ce ⟨hAe, hceq, hceb, hces, hceh⟩ => ?_
  have hHdrEq : (b12 && opkOk && (hdr.ikAPk.length == 32) && (hdr.ekAPk.length == 32)) = sigAcceptHdrOk isOpk j.val thirdVal hdr := by
    simp only [sigAcceptHdrOk, b12, opkOk, uint32_beq_ofNat_eq hj32]
    cases isOpk
    · rfl
    · simp only [↓reduceIte, option_uint32_beq_some_ofNat (ht32 rfl)]
  refine ⟨hHdrEq ▸ hAe,
    by simp only [fcost_add_q_eq, hcbq, hccq, hcdq, hceq, Nat.zero_add],
    by simp only [fcost_add_bulk_eq, hcbb, hccb, hcdb, hceb, Nat.zero_add], ?_, ?_⟩
  · simp only [fcost_add_steps_eq, Nat.reduceAdd]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hcbs (Nat.add_le_add hccs (Nat.add_le_add hcds hces))) 11) (nat_le_ble rfl)
  · simp only [fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hcbh (Nat.add_le_add hcch (Nat.add_le_add hcdh hceh))) 2) (nat_le_ble rfl)

private theorem eval_used_check_stage (tO : Nat) {S : Setup} (b : QueryBudget)
    {mOn mOff fuel : Nat} (hFuel : mOn + 1 ≤ fuel) (vs : SigVMState S)
    (hSt : SigVMStructInv S mOn mOff vs) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv)
    (thirdVal : Nat) (hdr : HandshakeHdr) (e1 : FEnv)
    (hA1 : EnvAgrees e1 (accBaseMap vs isOpk k j thirdVal hdr)) :
    let sUsed := seqList [.ifTrue 1 (.getField 14 0 6) (.getField 14 0 7), .call 15 idHasTriple [14, 2, 3, 4], .boolNot 15 15]
    let usedList := if isOpk then vs.st.inner.fg.base.usedRecvOPK else vs.st.inner.fg.base.usedRecvNoOPK
    EvalOk oracleSem (sigFProg tO S b) fuel sUsed e1 (pure ()) (fun _ e2 c2 =>
      EnvAgrees e2 ((15, .bool (!usedList.contains (k.val, j.val, thirdVal))) :: accBaseMap vs isOpk k j thirdVal hdr) ∧
      c2.q = 0 ∧ c2.bulk = 0 ∧ c2.steps ≤ 18 * mOn + 20 ∧ c2.heap ≤ 20 * mOn + 14) := by
  intro sUsed usedList
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 :=
    ⟨fuel - 1, (Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left 1 mOn) hFuel)).symm⟩
  have hLen : usedList.length ≤ mOn := by cases isOpk; exact hSt.usedNoOpk_len; exact hSt.usedOpk_len
  dsimp only [sUsed, seqList]
  have hIf : EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) (.ifTrue 1 (.getField 14 0 6) (.getField 14 0 7)) e1 (pure ())
      (fun _ e1' c1' => EnvAgrees e1' ((14, .list (usedList.map tripleToFVal)) :: accBaseMap vs isOpk k j thirdVal hdr) ∧
        c1' = { steps := 2 }) := by
    cases isOpk with
    | false => exact EvalOk.ifTrue_false (hA1.get 1 rfl) (evalOk_block hA1 rfl rfl fun _ hA' => ⟨hA', rfl⟩)
    | true => exact EvalOk.ifTrue_true (hA1.get 1 rfl) (evalOk_block hA1 rfl rfl fun _ hA' => ⟨hA', rfl⟩)
  refine evalOk_seq_unit hIf fun _ e1' c1' ⟨hA1', hc1'⟩ => ?_
  obtain ⟨eT, cT, hTBody, heT0, hTS, hTB, hTQ, hTH⟩ :=
    eval_hasTripleFn (oracleSem := oracleSem) (p := sigFProg tO S b) usedList k.val j.val thirdVal (Nat.le_trans hLen (Nat.le_of_succ_le_succ hFuel))
  have hCall : evalFStmt oracleSem (sigFProg tO S b) (fuel' + 1) (.call 15 idHasTriple [14, 2, 3, 4]) e1' =
      pure (some (Function.update e1' 15 (eT 0), { steps := 6 } + cT)) := by
    have h := evalFStmt_call_pure (oracleSem := oracleSem) (sigFProg_get_hasTriple tO S b) rfl (env := e1') (dst := 15) (args := [14, 2, 3, 4])
      (by simpa only [List.map_cons, List.map_nil, hA1'.get 14 rfl, hA1'.get 2 rfl, hA1'.get 3 rfl, hA1'.get 4 rfl] using hTBody)
    simpa only [List.length_cons, List.length_nil] using h
  refine evalOk_seq_pureStmt hCall ?_
  have hA2 := (hA1'.update 15 (eT 0)).rebind 15 (.bool (usedList.contains (k.val, j.val, thirdVal)))
    (by rw [Function.update_self, heT0, list_contains_eq_decide])
  refine evalOk_block hA2 rfl rfl fun e2 hA2' =>
    ⟨.cons (hA2'.get 15 rfl) (.cons (hA2'.get 0 rfl) (.cons (hA2'.get 1 rfl) (.cons (hA2'.get 2 rfl)
      (.cons (hA2'.get 3 rfl) (.cons (hA2'.get 4 rfl) (.cons (hA2'.get 5 rfl) (.cons (hA2'.get 6 rfl)
      (.cons (hA2'.get 7 rfl) (.cons (hA2'.get 8 rfl) (.cons (hA2'.get 10 rfl) (.cons (hA2'.get 11 rfl) .nil))))))))))),
     by simp only [fcost_add_q_eq, hc1', hTQ], by simp only [fcost_add_bulk_eq, hc1', hTB], ?_, ?_⟩
  · simp only [fcost_add_steps_eq, hc1']
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.le_trans hTS (Nat.add_le_add_right (Nat.mul_le_mul_left 18 hLen) 10)) 6) 1) 2)
      (linLe_sound [mOn] (2 + (6 + (ls 18 0 + 10) + 1)) (ls 18 0 + 20) rfl)
  · simp only [fcost_add_heap_eq, hc1', Nat.zero_add]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hTH (Nat.add_le_add_right (Nat.mul_le_mul_left 20 hLen) 12)) 2)
      (linLe_sound [mOn] (ls 20 0 + 12 + 2) (ls 20 0 + 14) rfl)

private theorem eval_opk_lookup_stage (tO : Nat) {S : Setup} (b : QueryBudget)
    {mOn mOff fuel : Nat} (hFuel : mOn ≤ fuel) (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (hdr : HandshakeHdr)
    (senderHonest : Bool) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (e6' : FEnv)
    (hA6' : EnvAgrees e6' ((19, .nat 1) :: (20, .bool senderHonest) :: (22, prinEntryToFVal k.val kEntry) ::
      (23, .bool true) :: (24, .tagged 1 (spkEntryToFVal (k.val, j.val) bEntry)) :: accBaseMap vs isOpk k j thirdVal hdr)) :
    let sOpk := seqList [.getPay 24 24, .ifTrue 1 (seqList [
      .getField 16 0 3, .call 25 idFindOpkByKey [16, 2, 3, 4], .getTag 18 25, .natOp 23 .eq 18 19,
      .ifTrue 23 (seqList [.getPay 25 25, .getField 18 25 5, .boolNot 23 18]) .skip]) (.constUnit 25)]
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1) sOpk e6' (pure ()) (fun _ e7 c7 =>
      EnvAgrees e7 ((19, .nat 1) :: (20, .bool senderHonest) :: (22, prinEntryToFVal k.val kEntry) ::
        (24, spkEntryToFVal (k.val, j.val) bEntry) :: accBaseMap vs isOpk k j thirdVal hdr) ∧
      (match sigAcceptOpkLookup vs isOpk k.val j.val thirdVal with
       | none => e7 23 = .bool false
       | some oe? => e7 23 = .bool true ∧ e7 25 = opkOptToFVal k.val j.val thirdVal oe? ∧
           (isOpk = true → ∃ oe, oe? = some oe ∧ ((k.val, j.val, thirdVal), oe) ∈ vs.st.inner.fg.base.opkEntries) ∧
           (isOpk = false → oe? = none)) ∧
      c7.q = 0 ∧ c7.bulk = 0 ∧ c7.steps ≤ 18 * mOn + 26 ∧ c7.heap ≤ 20 * mOn + 18) := by
  intro sOpk
  dsimp only [sOpk, seqList]
  refine evalOk_peel (n := 1) hA6' rfl fun e6'' hA6'' => ?_
  have pack : ∀ {e : FEnv} {m : RegMap}, EnvAgrees e m →
      rmGet m 19 = some (.nat 1) → rmGet m 20 = some (.bool senderHonest) →
      rmGet m 22 = some (prinEntryToFVal k.val kEntry) → rmGet m 24 = some (spkEntryToFVal (k.val, j.val) bEntry) →
      rmGet m 0 = some (sigVMStateToFVal vs) → rmGet m 1 = some (.bool isOpk) → rmGet m 2 = some (.nat k.val) →
      rmGet m 3 = some (.nat j.val) → rmGet m 4 = some (.nat thirdVal) → rmGet m 5 = some (handshakeHdrToFVal hdr) →
      rmGet m 6 = some (.bytes hdr.ikAPk) → rmGet m 7 = some (.bytes hdr.ekAPk) → rmGet m 8 = some (.nat hdr.spkId.toNat) →
      rmGet m 10 = some (.nat hdr.pqspkId.toNat) → rmGet m 11 = some (.bytes hdr.kemCt) →
      EnvAgrees e ((19, .nat 1) :: (20, .bool senderHonest) :: (22, prinEntryToFVal k.val kEntry) ::
        (24, spkEntryToFVal (k.val, j.val) bEntry) :: accBaseMap vs isOpk k j thirdVal hdr) :=
    fun h h19 h20 h22 h24 h0 h1 h2 h3 h4 h5 h6 h7 h8 h10 h11 =>
      .cons (h.get 19 h19) (.cons (h.get 20 h20) (.cons (h.get 22 h22) (.cons (h.get 24 h24)
      (.cons (h.get 0 h0) (.cons (h.get 1 h1) (.cons (h.get 2 h2) (.cons (h.get 3 h3)
      (.cons (h.get 4 h4) (.cons (h.get 5 h5) (.cons (h.get 6 h6) (.cons (h.get 7 h7)
      (.cons (h.get 8 h8) (.cons (h.get 10 h10) (.cons (h.get 11 h11) .nil))))))))))))))
  cases isOpk with
  | false =>
    refine EvalOk.ifTrue_false (hA6''.get 1 rfl) (evalOk_block hA6'' rfl rfl fun e7 hA7 =>
      ⟨pack hA7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
       ⟨hA7.get 23 rfl, hA7.get 25 rfl, (fun h => nomatch h), fun _ => rfl⟩,
       rfl, rfl, Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 26 _), Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 18 _)⟩)
  | true =>
    refine EvalOk.ifTrue_true (hA6''.get 1 rfl) (evalOk_peel (n := 1) hA6'' rfl fun eO1 hAO1 => ?_)
    obtain ⟨eO, cO, hOBody, heO0, hOS, hOB, hOQ, hOH⟩ :=
      eval_findOpkByKeyFn (oracleSem := oracleSem) (p := sigFProg tO S b) vs.st.inner.fg.base.opkEntries k.val j.val thirdVal (Nat.le_trans hSt.opk_len_on hFuel)
    have hCallO : evalFStmt oracleSem (sigFProg tO S b) (fuel + 1) (.call 25 idFindOpkByKey [16, 2, 3, 4]) eO1 =
        pure (some (Function.update eO1 25 (eO 0), { steps := 6 } + cO)) := by
      have h := evalFStmt_call_pure (oracleSem := oracleSem) (sigFProg_get_findOpkByKey tO S b) rfl (env := eO1) (dst := 25) (args := [16, 2, 3, 4])
        (by simpa only [List.map_cons, List.map_nil, hAO1.get 16 rfl, hAO1.get 2 rfl, hAO1.get 3 rfl, hAO1.get 4 rfl] using hOBody)
      simpa only [List.length_cons, List.length_nil] using h
    refine evalOk_seq_pureStmt hCallO ?_
    have hOS' := Nat.le_trans hOS (Nat.add_le_add_right (Nat.mul_le_mul_left 18 hSt.opk_len_on) 10)
    have hOH' := Nat.le_trans hOH (Nat.add_le_add_right (Nat.mul_le_mul_left 20 hSt.opk_len_on) 12)
    cases hFindO : vs.st.inner.fg.base.opkEntries.find? (fun e => e.1 == (k.val, j.val, thirdVal)) with
    | none =>
      have hAO2 := (hAO1.update 25 (eO 0)).rebind 25 (.tagged 0 .unit) (by rw [Function.update_self, heO0, hFindO]; rfl)
      refine evalOk_block hAO2 rfl rfl fun eO3 hAO3 =>
        ⟨pack hAO3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
         by simp only [sigAcceptOpkLookup, ↓reduceIte, hFindO]; exact hAO3.get 23 rfl,
         by simp only [fcost_add_q_eq, hOQ], by simp only [fcost_add_bulk_eq, hOB], ?_, ?_⟩
      · simp only [fcost_add_steps_eq, Nat.add_zero]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hOS' 6) _) 1) 1) 1)
          (linLe_sound [mOn] (1 + (1 + (1 + (6 + (ls 18 0 + 10) + (1 + (1 + 1)))))) (ls 18 0 + 26) rfl)
      · simp only [fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]
        exact Nat.le_trans (Nat.add_le_add_right hOH' _) (linLe_sound [mOn] (ls 20 0 + 12 + (2 + 2)) (ls 20 0 + 18) rfl)
    | some opkPair =>
      obtain ⟨hOpkFst, hOpkMem⟩ := find_eq_some_fst hFindO
      rcases opkPair with ⟨opkKey, oe⟩; dsimp only at hOpkFst; subst hOpkFst
      have hAO2 := (hAO1.update 25 (eO 0)).rebind 25 (.tagged 1 (opkEntryToFVal (k.val, j.val, thirdVal) oe))
        (by rw [Function.update_self, heO0, hFindO]; rfl)
      refine evalOk_block hAO2 rfl rfl fun eO4 hAO4 =>
        ⟨pack hAO4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_,
         by simp only [fcost_add_q_eq, hOQ], by simp only [fcost_add_bulk_eq, hOB], ?_, ?_⟩
      · simp only [sigAcceptOpkLookup, ↓reduceIte, hFindO]
        cases hC : oe.consumed
        · refine ⟨by rw [hAO4.get 23 rfl, hC]; rfl, hAO4.get 25 rfl, fun _ => ⟨oe, rfl, hOpkMem⟩, fun h => nomatch h⟩
        · rw [hAO4.get 23 rfl, hC]; rfl
      · simp only [fcost_add_steps_eq]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hOS' 6) _) 1) 1) 1)
          (linLe_sound [mOn] (1 + (1 + (1 + (6 + (ls 18 0 + 10) + (1 + (1 + (1 + (1 + (1 + 1))))))))) (ls 18 0 + 26) rfl)
      · simp only [fcost_add_heap_eq, Nat.zero_add]
        exact Nat.le_trans (Nat.add_le_add_right hOH' _) (linLe_sound [mOn] (ls 20 0 + 12 + (2 + (2 + 2))) (ls 20 0 + 18) rfl)

/-! ## 4. KOSK Sender Check Stage -/

private theorem eval_kosk_sender_stage
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (tO : Nat) {S : Setup} (b : QueryBudget)
    {mOn mOff fuel : Nat} (hFuel : mOn + 3 ≤ fuel) (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (hdr : HandshakeHdr)
    (env : FEnv) (hA : EnvAgrees env (accBaseMap vs isOpk k j thirdVal hdr)) :
    let sKosk := seqList [.getField 16 0 1, .call 17 idFindHonestPrin [16, 6],
      .getTag 18 17, .constNat 19 1, .natOp 20 .eq 18 19,
      .ifTrue 20 (.constBool 21 true) (seqList [.getField 22 0 10, .call 21 idIsAdvReg [22, 6]])]
    let comp := findHonestPrinSpec emitPrim vs.st.inner.fg.base.principals hdr.ikAPk >>= fun p? =>
      let senderHonest := p?.isSome
      (if senderHonest then pure true else isAdvRegSpec emitPrim (vs.st.inner.fg.advKeyPows.map fun p => (p.2, p.1)) hdr.ikAPk) >>=
      fun koskOk => pure (senderHonest, koskOk)
    EvalOk oracleSem (sigFProg tO S b) fuel sKosk env comp
      (fun r e' c =>
        EnvAgrees e' ((16, .list (vs.st.inner.fg.base.principals.map fun e => prinEntryToFVal e.1 e.2)) ::
          (19, .nat 1) :: (20, .bool r.1) :: (21, .bool r.2) :: accBaseMap vs isOpk k j thirdVal hdr) ∧
        c.q ≤ 2 * mOn + 1 ∧
        ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
          c.steps ≤ (2 * mOn + 1) * primUnitStep (cS + 2) maxB + 30 * mOn + 50 ∧
          c.bulk ≤ (2 * mOn + 1) * primUnitBulk cB maxB + 2 * (mOn * maxB) ∧
          c.heap ≤ (2 * mOn + 1) * primUnitHeap (cH + 3) maxB + 32 * mOn + 52) := by
  intro sKosk comp
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 :=
    ⟨fuel - 1, (Nat.sub_add_cancel (Nat.le_trans (nat_le_ble rfl) (Nat.le_trans (Nat.le_add_left 3 mOn) hFuel))).symm⟩
  have hF' : mOn + 2 ≤ fuel' := Nat.le_of_succ_le_succ hFuel
  dsimp only [sKosk, seqList]
  refine evalOk_peel (n := 1) hA rfl fun e1 hA1 => ?_
  refine evalOk_seq_cps (eval_call_findHonestPrin_sig hO hC tO S b (fuel := fuel') 17 16 6 e1
    vs.st.inner.fg.base.principals hdr.ikAPk (hA1.get 16 rfl) (hA1.get 6 rfl)
    (Nat.le_trans (Nat.add_le_add_right hSt.prin_len_on 2) hF')) fun p? e2 c2 ⟨he2Eq, _, hq2, hB2⟩ => ?_
  have hA2 := he2Eq ▸ hA1.update 17 (optToFVal (fun (e : Nat × PrincipalEntry) => prinEntryToFVal e.1 e.2) p?)
  have hFin : ∀ (ok : Bool) (c4 : FCost), c4.q ≤ 1 →
      (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
        c4.steps ≤ primUnitStep (cS + 2) maxB + 10 * mOn + 26 ∧ c4.bulk ≤ primUnitBulk cB maxB + mOn * maxB ∧
        c4.heap ≤ primUnitHeap (cH + 3) maxB + 12 * mOn + 20) →
      ({ steps := 1 } + (c2 + ({ steps := 3, heap := 6 } + c4))).q ≤ 2 * mOn + 1 ∧
      ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
        ({ steps := 1 } + (c2 + ({ steps := 3, heap := 6 } + c4))).steps ≤ (2 * mOn + 1) * primUnitStep (cS + 2) maxB + 30 * mOn + 50 ∧
        ({ steps := 1 } + (c2 + ({ steps := 3, heap := 6 } + c4))).bulk ≤ (2 * mOn + 1) * primUnitBulk cB maxB + 2 * (mOn * maxB) ∧
        ({ steps := 1 } + (c2 + ({ steps := 3, heap := 6 } + c4))).heap ≤ (2 * mOn + 1) * primUnitHeap (cH + 3) maxB + 32 * mOn + 52 := by
    intro _ c4 hq4 hB4
    refine ⟨by simp only [fcost_add_q_eq, Nat.zero_add]; exact Nat.add_le_add (Nat.le_trans hq2 (Nat.mul_le_mul_left 2 hSt.prin_len_on)) hq4,
      fun {maxB} hSh hMB hInv hHdr => ?_⟩
    obtain ⟨hs2, hb2, hh2⟩ := hB2 hSh hMB hHdr.1 (fun e he => (hInv.prin_bytes e he).2)
    obtain ⟨hs4, hb4, hh4⟩ := hB4 hSh hMB hInv hHdr
    have hs2' := Nat.le_trans hs2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.prin_len_on) 16)
    have hb2' := Nat.le_trans hb2 (Nat.mul_le_mul_right _ hSt.prin_len_on)
    have hh2' := Nat.le_trans hh2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.prin_len_on) 12)
    simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, Nat.zero_add]
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.mul_add mOn, ← Nat.mul_assoc mOn 2, Nat.mul_comm mOn 2, Nat.mul_assoc 2 mOn, Nat.mul_comm mOn 20] at hs2'
      rw [Nat.add_mul (2 * mOn) 1, Nat.mul_assoc 2 mOn, Nat.one_mul]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hs2' (Nat.add_le_add_left hs4 3)) 1)
        (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn]
          (1 + (ls 2 0 + ls 20 2 + 16 + (3 + (lv 1 + ls 10 2 + 26)))) (ls 2 0 + lv 1 + ls 30 2 + 50) rfl)
    · rw [Nat.mul_add mOn, ← Nat.mul_assoc mOn 2, Nat.mul_comm mOn 2, Nat.mul_assoc 2 mOn] at hb2'
      rw [Nat.add_mul (2 * mOn) 1, Nat.mul_assoc 2 mOn, Nat.one_mul]
      exact Nat.le_trans (Nat.add_le_add hb2' hb4)
        (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB]
          (ls 2 0 + lv 2 + (lv 1 + lv 2)) (ls 2 0 + lv 1 + ls 2 2) rfl)
    · rw [Nat.mul_add mOn, ← Nat.mul_assoc mOn 2, Nat.mul_comm mOn 2, Nat.mul_assoc 2 mOn, Nat.mul_comm mOn 20] at hh2'
      rw [Nat.add_mul (2 * mOn) 1, Nat.mul_assoc 2 mOn, Nat.one_mul]
      exact Nat.le_trans (Nat.add_le_add hh2' (Nat.add_le_add_left hh4 6))
        (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn]
          (ls 2 0 + ls 20 2 + 12 + (6 + (lv 1 + ls 12 2 + 20))) (ls 2 0 + lv 1 + ls 32 2 + 52) rfl)
  have pack : ∀ {e : FEnv} {m : RegMap} {b1 b2 : Bool}, EnvAgrees e m →
      rmGet m 16 = some (.list (vs.st.inner.fg.base.principals.map fun e => prinEntryToFVal e.1 e.2)) →
      rmGet m 19 = some (.nat 1) → rmGet m 20 = some (.bool b1) → rmGet m 21 = some (.bool b2) →
      rmGet m 0 = some (sigVMStateToFVal vs) → rmGet m 1 = some (.bool isOpk) → rmGet m 2 = some (.nat k.val) →
      rmGet m 3 = some (.nat j.val) → rmGet m 4 = some (.nat thirdVal) → rmGet m 5 = some (handshakeHdrToFVal hdr) →
      rmGet m 6 = some (.bytes hdr.ikAPk) → rmGet m 7 = some (.bytes hdr.ekAPk) → rmGet m 8 = some (.nat hdr.spkId.toNat) →
      rmGet m 10 = some (.nat hdr.pqspkId.toNat) → rmGet m 11 = some (.bytes hdr.kemCt) →
      EnvAgrees e ((16, .list (vs.st.inner.fg.base.principals.map fun e => prinEntryToFVal e.1 e.2)) ::
        (19, .nat 1) :: (20, .bool b1) :: (21, .bool b2) :: accBaseMap vs isOpk k j thirdVal hdr) :=
    fun h h16 h19 h20 h21 h0 h1 h2 h3 h4 h5 h6 h7 h8 h10 h11 =>
      .cons (h.get 16 h16) (.cons (h.get 19 h19) (.cons (h.get 20 h20) (.cons (h.get 21 h21)
      (.cons (h.get 0 h0) (.cons (h.get 1 h1) (.cons (h.get 2 h2) (.cons (h.get 3 h3)
      (.cons (h.get 4 h4) (.cons (h.get 5 h5) (.cons (h.get 6 h6) (.cons (h.get 7 h7)
      (.cons (h.get 8 h8) (.cons (h.get 10 h10) (.cons (h.get 11 h11) .nil))))))))))))))
  cases p? with
  | none =>
    refine evalOk_peel (n := 3) hA2 rfl fun e3 hA3 => ?_
    refine EvalOk.ifTrue_false (hA3.get 20 rfl) (evalOk_peel (n := 1) hA3 rfl fun e4 hA4 => ?_)
    have hAR := eval_call_isAdvReg_sig hO hC tO S b (fuel := fuel') 21 22 6 e4
      (vs.st.inner.fg.advKeyPows.map fun p => (p.2, p.1)) hdr.ikAPk
      (by rw [hA4.get 22 rfl]; simp only [List.map_map, Function.comp_def]) (hA4.get 6 rfl)
      (by rw [List.length_map]; exact Nat.le_trans (Nat.add_le_add_right hSt.advKeyPows_len 1) (Nat.le_trans (Nat.add_le_add_left (nat_le_ble rfl) mOn) hF'))
    refine (hAR.map_comp (fun ok => (false, ok)) fun ok e5 c5 ⟨he5Eq, hq5, hB5⟩ => ?_).conseq
      (by simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; rw [map_eq_bind_pure_comp]; rfl) (fun _ _ _ h => h)
    have hA5 := he5Eq ▸ hA4.update 21 (.bool ok)
    refine ⟨pack hA5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
    simpa only [fcost_add_q_eq, fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, Nat.zero_add, Nat.add_zero] using
      hFin ok ({ steps := 1 } + ({ steps := 1 } + c5)) (by simpa [fcost_add_q_eq] using hq5)
      (fun {maxB} hSh hMB _ hHdr => by
        obtain ⟨hs5, hb5, hh5⟩ := hB5 hSh hMB hHdr.1; rw [List.length_map] at hs5 hb5 hh5
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, Nat.zero_add]
        exact ⟨Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_trans hs5
              (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 10 hSt.advKeyPows_len) _) 24)) 1) 1)
            (linLe_sound [primUnitStep (cS + 2) maxB, mOn] (1 + (1 + (lv 0 + ls 10 1 + 24))) (lv 0 + ls 10 1 + 26) rfl),
          Nat.le_trans hb5 (Nat.add_le_add_left (Nat.mul_le_mul_right maxB hSt.advKeyPows_len) _),
          Nat.le_trans hh5 (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 12 hSt.advKeyPows_len) _) 20)⟩)
  | some pe =>
    refine evalOk_peel (n := 3) hA2 rfl fun e3 hA3 => ?_
    refine EvalOk.ifTrue_true (hA3.get 20 rfl)
      (evalOk_block (a := (true, true)) hA3 rfl (by simp only [Option.isSome_some, ↓reduceIte, pure_bind]) fun e4 hA4 =>
        ⟨pack hA4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩)
    simpa only [fcost_add_q_eq, fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, Nat.zero_add, Nat.add_zero] using
      hFin true (({ steps := 1 } : FCost) + ({ steps := 1, heap := 2 } : FCost)) (Nat.zero_le 1)
      (fun _ _ _ _ => ⟨Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 26 _), Nat.zero_le _,
        Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 20 _)⟩)

/-! ## 5. Post-Lookup Stage (Seen-Kyber, Canonical, X25519 Non-Zero, KEM, Finish) -/

private abbrev accPostMap {S : Setup} (vs : SigVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv)
    (thirdVal : Nat) (hdr : HandshakeHdr) (senderHonest : Bool) (kEntry : PrincipalEntry)
    (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry) : RegMap :=
  (19, .nat 1) :: (20, .bool senderHonest) :: (22, prinEntryToFVal k.val kEntry) ::
  (24, spkEntryToFVal (k.val, j.val) bEntry) :: (25, opkOptToFVal k.val j.val thirdVal oEntry?) ::
  accBaseMap vs isOpk k j thirdVal hdr

private theorem eval_post_lookup_stage
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) {S : Setup} (b : QueryBudget) {mOn mOff fuel : Nat} (hFuel : mOff + mOn + 5 ≤ fuel)
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (hRU : SigRespUsedInv vs)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (hdr : HandshakeHdr) (senderHonest : Bool)
    (hKMem : (k.val, kEntry) ∈ vs.st.inner.fg.base.principals)
    (hBMem : ((k.val, j.val), bEntry) ∈ vs.st.inner.fg.base.spkBundles)
    (hOMem : isOpk = true → ∃ oe, oEntry? = some oe ∧ ((k.val, j.val, thirdVal), oe) ∈ vs.st.inner.fg.base.opkEntries)
    (hSidInfo :
      (isOpk = true → ∃ (o : Fin S.N_opk) (oe : OpkEntry),
        thirdVal = o.val ∧ sid = .recvOPK k j o ∧ oEntry? = some oe ∧ (k.val, j.val, o.val) ∉ vs.st.inner.fg.base.usedRecvOPK) ∧
      (isOpk = false → ∃ (l : Fin S.N_no_opk),
        thirdVal = l.val ∧ sid = .recvNoOPK k j l ∧ oEntry? = none ∧ (k.val, j.val, l.val) ∉ vs.st.inner.fg.base.usedRecvNoOPK))
    (env : FEnv)
    (hA : EnvAgrees env (accPostMap vs isOpk k j thirdVal hdr senderHonest kEntry bEntry oEntry?)) :
    let sChecks := seqList [
      .getField 16 0 8, .call 26 idHasSeenKyber [16, 2, 10, 8, 7], .boolNot 26 26,
      .call 27 (cryptoBaseId + idPrimIsCanonical) [7], .constNat 18 32, .constZeroBytes 18 18,
      .call 28 (cryptoBaseId + idPrimX25519) [18, 6], .bytesEq 28 28 18, .boolNot 28 28,
      .ifTrue 26 (.mov 26 27) .skip, .ifTrue 26 (.mov 26 28) .skip,
      .call 28 (cryptoBaseId + idPrimX25519) [18, 7], .bytesEq 28 28 18, .boolNot 28 28,
      .ifTrue 26 (.mov 26 28) .skip,
      .ifTrue 1 (seqList [.getField 27 25 3, .call 27 (cryptoBaseId + idPrimX25519) [27, 7],
        .bytesEq 28 27 18, .boolNot 28 28, .ifTrue 26 (.mov 26 28) .skip]) (.constBytesLit 27 []),
      .getField 18 24 4, .call 28 (cryptoBaseId + idPrimKemDecaps) [18, 11]]
    let sFin := .ifTrue 26 (seqList [.getTag 18 28, .natOp 18 .eq 18 19,
      .ifTrue 18 (seqList [.getPay 28 28, .mkTuple 12 [2, 3, 4], .mkTuple 14 [22, 24, 25], .mkTuple 15 [27, 28],
        .call 0 idSigAcceptFinish [0, 1, 12, 5, 14, 20, 15]]) (mkRespNone 0 0 27 28)]) (mkRespNone 0 0 27 28)
    EvalOk oracleSem (sigFProg tO S b) fuel (.seq sChecks sFin) env
      (sigHandleAcceptPostLookupSpec emitPrim emitDdh vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr senderHonest)
      (AccPost emitPrim cS cB cH mOn mOff vs hdr 8 12 (8 * mOn + 12) 149 750 (8 * mOn + 12) 9 320 (8 * mOn + 12) 151 840) := by
  intro sChecks sFin
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 :=
    ⟨fuel - 1, (Nat.sub_add_cancel (Nat.le_trans (nat_le_ble rfl) (Nat.le_trans (Nat.le_add_left 5 _) hFuel))).symm⟩
  have hF' : mOff + mOn + 4 ≤ fuel' := Nat.le_of_succ_le_succ hFuel
  have hFOn : mOn ≤ fuel' := Nat.le_trans (Nat.le_add_left mOn mOff) (Nat.le_trans (Nat.le_add_right _ 4) hF')
  set replayOk : Bool := !decide ((k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∈ vs.st.inner.fg.base.seenKyberBaseKeys)
  set zeros : Bytes := List.replicate 32 (0 : UInt8)
  let checksComp :=
    emitPrim (.isCanonical hdr.ekAPk) >>= fun isCanon =>
    emitPrim (.x25519 zeros hdr.ikAPk) >>= fun dh1Zero =>
    emitPrim (.x25519 zeros hdr.ekAPk) >>= fun dh2Zero =>
    (match oEntry? with | some oe => emitPrim (.x25519 oe.opkSk hdr.ekAPk) | none => pure []) >>= fun dh4Check =>
    (fun ss? => (isCanon, dh1Zero, dh2Zero, dh4Check, ss?)) <$> emitPrim (.kemDecaps bEntry.pqspkSk hdr.kemCt)
  have hBind : (checksComp >>= fun (isCanon, dh1Zero, dh2Zero, dh4Check, ss?) =>
      let dh4Ok := if isOpk then !(dh4Check == zeros) else true
      if replayOk && isCanon && !(dh1Zero == zeros) && !(dh2Zero == zeros) && dh4Ok then
        match ss? with
        | some ss => sigAcceptFinishSpec emitPrim emitDdh vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr senderHonest dh4Check ss
        | none => pure (vs, .noneResp)
      else pure (vs, .noneResp)) =
      sigHandleAcceptPostLookupSpec emitPrim emitDdh vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr senderHonest := by
    dsimp only [checksComp, sigHandleAcceptPostLookupSpec, replayOk, zeros]
    simp only [bind_assoc]
    congr 1; funext isCanon; congr 1; funext dh1Zero; congr 1; funext dh2Zero; congr 1; funext dh4Check
    rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp, pure_bind]
  rw [← hBind]
  have packPost : ∀ {e : FEnv} {m : RegMap}, EnvAgrees e m →
      rmGet m 19 = some (.nat 1) → rmGet m 20 = some (.bool senderHonest) →
      rmGet m 22 = some (prinEntryToFVal k.val kEntry) → rmGet m 24 = some (spkEntryToFVal (k.val, j.val) bEntry) →
      rmGet m 25 = some (opkOptToFVal k.val j.val thirdVal oEntry?) →
      rmGet m 0 = some (sigVMStateToFVal vs) → rmGet m 1 = some (.bool isOpk) → rmGet m 2 = some (.nat k.val) →
      rmGet m 3 = some (.nat j.val) → rmGet m 4 = some (.nat thirdVal) → rmGet m 5 = some (handshakeHdrToFVal hdr) →
      rmGet m 6 = some (.bytes hdr.ikAPk) → rmGet m 7 = some (.bytes hdr.ekAPk) → rmGet m 8 = some (.nat hdr.spkId.toNat) →
      rmGet m 10 = some (.nat hdr.pqspkId.toNat) → rmGet m 11 = some (.bytes hdr.kemCt) →
      EnvAgrees e (accPostMap vs isOpk k j thirdVal hdr senderHonest kEntry bEntry oEntry?) :=
    fun h h19 h20 h22 h24 h25 h0 h1 h2 h3 h4 h5 h6 h7 h8 h10 h11 =>
      .cons (h.get 19 h19) (.cons (h.get 20 h20) (.cons (h.get 22 h22) (.cons (h.get 24 h24) (.cons (h.get 25 h25)
      (.cons (h.get 0 h0) (.cons (h.get 1 h1) (.cons (h.get 2 h2) (.cons (h.get 3 h3) (.cons (h.get 4 h4)
      (.cons (h.get 5 h5) (.cons (h.get 6 h6) (.cons (h.get 7 h7) (.cons (h.get 8 h8) (.cons (h.get 10 h10)
      (.cons (h.get 11 h11) .nil)))))))))))))))
  have hChecks : EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) sChecks env checksComp
      (fun r eC cC =>
        let (isCanon, dh1Zero, dh2Zero, dh4Check, ss?) := r
        EnvAgrees eC ((26, .bool (replayOk && isCanon && !(dh1Zero == zeros) && !(dh2Zero == zeros) &&
            (if isOpk then !(dh4Check == zeros) else true))) :: (27, .bytes dh4Check) ::
            (28, optToFVal FVal.bytes ss?) :: accPostMap vs isOpk k j thirdVal hdr senderHonest kEntry bEntry oEntry?) ∧
        (isOpk = true → EmitShort emitPrim → dh4Check.length ≤ 2 ^ 14) ∧
        (∀ ss, ss? = some ss → EmitShort emitPrim → ss.length ≤ 2 ^ 14) ∧ cC.q ≤ 5 ∧
        ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
          cC.steps ≤ 5 * primUnitStep (cS + 2) maxB + 22 * mOn + 80 ∧
          cC.bulk ≤ 5 * primUnitBulk cB maxB + 1 * (mOn * maxB) + 110 ∧
          cC.heap ≤ 5 * primUnitHeap (cH + 3) maxB + 24 * mOn + 100) := by
    dsimp only [sChecks, seqList, checksComp]
    refine evalOk_peel (n := 1) hA rfl fun e0' hA0' => ?_
    obtain ⟨eC, cC, hCBody, heC0, hCS, hCB, hCQ, hCH⟩ :=
      eval_hasSeenKyberFn (oracleSem := oracleSem) (p := sigFProg tO S b) vs.st.inner.fg.base.seenKyberBaseKeys
        k.val hdr.pqspkId hdr.spkId hdr.ekAPk (Nat.le_trans hSt.seenKyber_len hFOn)
    have hCallSeen : evalFStmt oracleSem (sigFProg tO S b) (fuel' + 1) (.call 26 idHasSeenKyber [16, 2, 10, 8, 7]) e0' =
        pure (some (Function.update e0' 26 (eC 0), { steps := 7 } + cC)) := by
      have h := evalFStmt_call_pure (oracleSem := oracleSem) (sigFProg_get_hasSeenKyber tO S b) rfl (env := e0') (dst := 26) (args := [16, 2, 10, 8, 7])
        (by simpa only [List.map_cons, List.map_nil, hA0'.get 16 rfl, hA0'.get 2 rfl, hA0'.get 10 rfl, hA0'.get 8 rfl, hA0'.get 7 rfl] using hCBody)
      simpa only [List.length_cons, List.length_nil] using h
    refine evalOk_seq_pureStmt hCallSeen ?_
    have hA0'' := (hA0'.update 26 (eC 0)).rebind 26 (.bool (decide ((k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∈ vs.st.inner.fg.base.seenKyberBaseKeys)))
      (by rw [Function.update_self, heC0])
    refine evalOk_peel (n := 1) hA0'' rfl fun eS1 hAS1 => ?_
    have hAS1' := hAS1.rebind 26 (.bool replayOk) (hAS1.get 26 rfl)
    refine evalOk_seq_cps (eval_call_isCanonical_sig hO hC tO S b (fuel := fuel') 27 7 eS1 hdr.ekAPk (hAS1'.get 7 rfl))
      fun isCanon e2 c2 ⟨he2Eq, _, hq2, hB2⟩ => ?_
    have hA2 := he2Eq ▸ hAS1'.update 27 (.bool isCanon)
    refine evalOk_peel (n := 2) hA2 rfl fun e3 hA3 => ?_
    have hA3' := hA3.rebind 18 (.bytes zeros) (hA3.get 18 rfl)
    refine evalOk_seq_cps (eval_call_x25519_sig hO hC tO S b (fuel := fuel') 28 18 6 e3 zeros hdr.ikAPk (hA3'.get 18 rfl) (hA3'.get 6 rfl))
      fun dh1Zero e4 c4 ⟨he4Eq, _, hq4, hB4⟩ => ?_
    have hA4 := he4Eq ▸ hA3'.update 28 (.bytes dh1Zero)
    refine evalOk_peel (n := 2) hA4 rfl fun e5 hA5 => ?_
    refine evalOk_seq_unit (eval_and26 hA5 rfl rfl) fun _ e6 c6 ⟨hA6, hc6q, hc6b, hc6s, hc6h⟩ => ?_
    refine evalOk_seq_unit (eval_and26 hA6 rfl rfl) fun _ e7 c7 ⟨hA7, hc7q, hc7b, hc7s, hc7h⟩ => ?_
    refine evalOk_seq_cps (eval_call_x25519_sig hO hC tO S b (fuel := fuel') 28 18 7 e7 zeros hdr.ekAPk (hA7.get 18 rfl) (hA7.get 7 rfl))
      fun dh2Zero e8 c8 ⟨he8Eq, _, hq8, hB8⟩ => ?_
    have hA8 := he8Eq ▸ hA7.update 28 (.bytes dh2Zero)
    refine evalOk_peel (n := 2) hA8 rfl fun e9 hA9 => ?_
    refine evalOk_seq_unit (eval_and26 hA9 rfl rfl) fun _ e10 c10 ⟨hA10, hc10q, hc10b, hc10s, hc10h⟩ => ?_
    have hDh4 : EvalOk oracleSem (sigFProg tO S b) (fuel' + 1)
        (.ifTrue 1 (seqList [.getField 27 25 3, .call 27 (cryptoBaseId + idPrimX25519) [27, 7],
          .bytesEq 28 27 18, .boolNot 28 28, .ifTrue 26 (.mov 26 28) .skip]) (.constBytesLit 27 [])) e10
        (match oEntry? with | some oe => emitPrim (.x25519 oe.opkSk hdr.ekAPk) | none => pure [])
        (fun dh4Check e11 c11 =>
          EnvAgrees e11 ((26, .bool (replayOk && isCanon && !(dh1Zero == zeros) && !(dh2Zero == zeros) &&
            (if isOpk then !(dh4Check == zeros) else true))) :: (27, .bytes dh4Check) ::
            accPostMap vs isOpk k j thirdVal hdr senderHonest kEntry bEntry oEntry?) ∧
          (isOpk = true → EmitShort emitPrim → dh4Check.length ≤ 2 ^ 14) ∧ c11.q ≤ 1 ∧
          ∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
            c11.steps ≤ primUnitStep (cS + 2) maxB + 7 ∧ c11.bulk ≤ primUnitBulk cB maxB + 32 ∧ c11.heap ≤ primUnitHeap (cH + 3) maxB + 6) := by
      cases isOpk with
      | false =>
        obtain ⟨_, _, _, hONone, _⟩ := hSidInfo.2 rfl; subst hONone
        refine EvalOk.ifTrue_false (hA10.get 1 rfl) (evalOk_block hA10 rfl rfl fun e11 hA11 =>
          ⟨.cons (by rw [hA11.get 26 rfl]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true]) (.cons (hA11.get 27 rfl)
            (packPost hA11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)),
           (fun h => nomatch h), Nat.zero_le _,
           fun _ _ _ => ⟨Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 7 _), Nat.zero_le _, Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 6 _)⟩⟩)
      | true =>
        obtain ⟨oe, hOSome, hOIn⟩ := hOMem rfl; subst hOSome
        refine EvalOk.ifTrue_true (hA10.get 1 rfl) (evalOk_peel (n := 1) hA10 rfl fun eD1 hAD1 => ?_)
        dsimp only; rw [← bind_pure (emitPrim (.x25519 oe.opkSk hdr.ekAPk))]
        refine evalOk_seq_cps (eval_call_x25519_sig hO hC tO S b (fuel := fuel') 27 27 7 eD1 oe.opkSk hdr.ekAPk (hAD1.get 27 rfl) (hAD1.get 7 rfl))
          fun dh4Check eD2 cD2 ⟨heD2Eq, hDh4Mem, hqD2, hBD2⟩ => ?_
        have hAD2 := heD2Eq ▸ hAD1.update 27 (.bytes dh4Check)
        refine evalOk_peel (n := 2) hAD2 rfl fun eD3 hAD3 => ?_
        refine ((eval_and26 (src := 28) hAD3 rfl rfl).map_comp (fun _ => dh4Check) fun _ eD4 cD4 ⟨hAD4, hcD4q, hcD4b, hcD4s, hcD4h⟩ =>
          ⟨.cons (hAD4.get 26 rfl) (.cons (hAD4.get 27 rfl)
            (packPost hAD4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)),
           fun _ hSh => shortAns_x25519_len (hSh _ _ hDh4Mem),
           by simp only [fcost_add_q_eq, hcD4q, Nat.zero_add, Nat.add_zero]; exact hqD2,
           fun {maxB} hMB hInv hHdr => ?_⟩).conseq (by simp only [map_pure]) (fun _ _ _ h => h)
        obtain ⟨hsD, hbD, hhD⟩ := hBD2 hMB (hInv.opk_bytes _ hOIn).1 hHdr.2.1
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, hcD4b, hcD4h, Nat.zero_add, Nat.add_zero]
        exact ⟨Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hsD (Nat.add_le_add_left hcD4s (1 + 1))) 1) 1)
            (linLe_sound [primUnitStep (cS + 2) maxB] (1 + (1 + (lv 0 + (1 + 1 + 2)))) (lv 0 + 7) rfl),
          Nat.add_le_add hbD (Nat.min_le_right _ 32),
          Nat.le_trans (Nat.add_le_add_right hhD _) (linLe_sound [primUnitHeap (cH + 3) maxB] (lv 0 + (2 + 2)) (lv 0 + 6) rfl)⟩
    refine evalOk_seq_cps hDh4 fun dh4Check e11 c11 ⟨hA11, hDh4L, hq11, hB11⟩ => ?_
    refine evalOk_peel (n := 1) hA11 rfl fun eK hAK => ?_
    have hKem := eval_call_kemDecaps_sig hO hC tO S b (fuel := fuel') 28 18 11 eK bEntry.pqspkSk hdr.kemCt (hAK.get 18 rfl) (hAK.get 11 rfl)
    refine (hKem.map_comp (fun ss? => (isCanon, dh1Zero, dh2Zero, dh4Check, ss?)) fun ss? e12 c12 ⟨he12Eq, hSsMem, hq12, hB12⟩ => ?_).conseq rfl (fun _ _ _ h => h)
    have hA12 := he12Eq ▸ hAK.update 28 (optToFVal FVal.bytes ss?)
    refine ⟨.cons (hA12.get 26 rfl) (.cons (hA12.get 27 rfl) (.cons (hA12.get 28 rfl)
        (packPost hA12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))),
      hDh4L, fun ss hEq hSh => by dsimp only at hEq; exact shortAns_kemDecaps_len (hSh _ _ (hEq ▸ hSsMem)),
      by simp only [fcost_add_q_eq, hCQ, hc6q, hc7q, hc10q, Nat.zero_add, Nat.add_zero]
         exact Nat.le_trans (Nat.add_le_add hq2 (Nat.add_le_add hq4 (Nat.add_le_add hq8 (Nat.add_le_add hq11 hq12)))) (nat_le_ble rfl),
      fun {maxB} hSh hMB hInv hHdr => ?_⟩
    have hZLe : zeros.length ≤ maxB := by rw [List.length_replicate]; exact Nat.le_trans (nat_le_ble rfl) hMB
    obtain ⟨hs2, hb2, hh2⟩ := hB2 hMB hHdr.2.1
    obtain ⟨hs4, hb4, hh4⟩ := hB4 hMB hZLe hHdr.1
    obtain ⟨hs8, hb8, hh8⟩ := hB8 hMB hZLe hHdr.2.1
    obtain ⟨hs11, hb11, hh11⟩ := hB11 hMB hInv hHdr
    obtain ⟨hs12, hb12, hh12⟩ := hB12 hMB (hInv.spk_bytes _ hBMem).2.2.1 hHdr.2.2
    have hCS' := Nat.le_trans hCS (Nat.add_le_add_right (Nat.mul_le_mul_left 22 hSt.seenKyber_len) 10)
    have hCB' := Nat.le_trans hCB (Nat.mul_le_mul hSt.seenKyber_len hHdr.2.1)
    have hCH' := Nat.le_trans hCH (Nat.add_le_add_right (Nat.mul_le_mul_left 24 hSt.seenKyber_len) 12)
    have hs12' := Nat.le_trans hs12 (primUnitStep_mono (Nat.le_add_right cS 2))
    have hh12' := Nat.le_trans hh12 (primUnitHeap_mono (Nat.le_add_right cH 3))
    simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, hc6b, hc7b, hc10b, hc6h, hc7h, hc10h,
      Nat.zero_add, Nat.add_zero, Nat.reduceAdd]
    refine ⟨?_, ?_, ?_⟩
    · exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hCS' 7)
          (Nat.add_le_add_left (Nat.add_le_add hs2 (Nat.add_le_add_left (Nat.add_le_add hs4
            (Nat.add_le_add_left (Nat.add_le_add hc6s (Nat.add_le_add hc7s (Nat.add_le_add hs8
              (Nat.add_le_add_left (Nat.add_le_add hc10s (Nat.add_le_add hs11 (Nat.add_le_add_left hs12' 1))) 2)))) 2)) _)) 1)) 1)
        (linLe_sound [primUnitStep (cS + 2) maxB, mOn]
          (1 + (7 + (ls 22 1 + 10) + (1 + (lv 0 + (34 + (lv 0 + (2 + (2 + (2 + (lv 0 + (2 + (2 + (lv 0 + 7 + (1 + lv 0))))))))))))))
          (ls 5 0 + ls 22 1 + 80) rfl)
    · exact Nat.le_trans (Nat.add_le_add hCB' (Nat.add_le_add hb2 (Nat.add_le_add hb4
          (Nat.add_le_add (Nat.min_le_right _ 32) (Nat.add_le_add hb8 (Nat.add_le_add (Nat.min_le_right _ 32) (Nat.add_le_add hb11 hb12)))))))
        (linLe_sound [primUnitBulk cB maxB, mOn * maxB]
          (lv 1 + (lv 0 + (lv 0 + (32 + (lv 0 + (32 + (lv 0 + 32 + lv 0))))))) (ls 5 0 + ls 1 1 + 110) rfl)
    · exact Nat.le_trans (Nat.add_le_add hCH' (Nat.add_le_add_left (Nat.add_le_add hh2
          (Nat.add_le_add_left (Nat.add_le_add hh4 (Nat.add_le_add_left (Nat.add_le_add hh8
            (Nat.add_le_add_left (Nat.add_le_add hh11 hh12') _)) _)) _)) 2))
        (linLe_sound [primUnitHeap (cH + 3) maxB, mOn]
          (ls 24 1 + 12 + (2 + (lv 0 + (36 + (lv 0 + (4 + (lv 0 + (4 + (lv 0 + 6 + lv 0)))))))))
          (ls 5 0 + ls 24 1 + 100) rfl)
  refine evalOk_seq_cps hChecks fun ⟨isCanon, dh1Zero, dh2Zero, dh4Check, ss?⟩ eC cPre ⟨hAC, hDh4L, hSsL, hqP, hBP⟩ => ?_
  dsimp only
  cases hOk : (replayOk && isCanon && !(dh1Zero == zeros) && !(dh2Zero == zeros) && (if isOpk then !(dh4Check == zeros) else true)) with
  | false =>
    dsimp only [sFin, Bool.false_eq_true, ↓reduceIte]
    refine EvalOk.ifTrue_false (by rw [hAC.get 26 rfl, hOk]) ?_
    refine (eval_accNone_post (qM := 8) (qC := 12) (sP := 8 * mOn + 12) (sM := 149) (sC := 750)
      (bP := 8 * mOn + 12) (bM := 9) (bC := 320) (hP := 8 * mOn + 12) (hM := 151) (hC := 840)
      (cPre := cPre + { steps := 1 }) hSt hRU (hAC.get 0 rfl)
      (by simp only [fcost_add_q_eq, Nat.add_zero]
          exact Nat.le_trans hqP (linLe_sound [mOn, mOff + mOn] 5 (ls 8 0 + ls 4 1 + 12) rfl))
      (fun {maxB} hSh hMB hInv hHdr => by
        obtain ⟨hsP, hbP, hhP⟩ := hBP hSh hMB hInv hHdr
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, Nat.add_zero]
        refine ⟨?_, ?_, ?_⟩
        · rw [Nat.add_mul (8 * mOn) 12, Nat.mul_assoc 8 mOn]
          exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hsP 1) 5)
            (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
              (ls 5 1 + ls 22 2 + 80 + 1 + 5) (ls 8 0 + ls 12 1 + ls 149 2 + lv 3 + 750) rfl)
        · rw [Nat.add_mul (8 * mOn) 12, Nat.mul_assoc 8 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528]
          exact Nat.le_trans hbP
            (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB, (mOff + mOn) * (278528 + 4 * ddhUnitBulk cB)]
              (ls 5 1 + ls 1 2 + 110) (ls 8 0 + ls 12 1 + ls 9 2 + lv 3 + 320) rfl)
        · rw [Nat.add_mul (8 * mOn) 12, Nat.mul_assoc 8 mOn]
          exact Nat.le_trans (Nat.add_le_add_right hhP 8)
            (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
              (ls 5 1 + ls 24 2 + 100 + 8) (ls 8 0 + ls 12 1 + ls 151 2 + lv 3 + 840) rfl))).conseq rfl
      (fun r e c hp => by simpa only [AccPost, fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.add_assoc] using hp)
  | true =>
    dsimp only [sFin, ↓reduceIte]
    refine EvalOk.ifTrue_true (by rw [hAC.get 26 rfl, hOk]) ?_
    cases ss? with
    | none =>
      refine evalOk_peel (n := 2) hAC rfl fun eT hAT => ?_
      refine EvalOk.ifTrue_false (hAT.get 18 rfl) ?_
      refine (eval_accNone_post (qM := 8) (qC := 12) (sP := 8 * mOn + 12) (sM := 149) (sC := 750)
        (bP := 8 * mOn + 12) (bM := 9) (bC := 320) (hP := 8 * mOn + 12) (hM := 151) (hC := 840)
        (cPre := cPre + ({ steps := 1 } + ({ steps := 2, heap := 4 } + { steps := 1 }))) hSt hRU (hAT.get 0 rfl)
        (by simp only [fcost_add_q_eq, Nat.add_zero]
            exact Nat.le_trans hqP (linLe_sound [mOn, mOff + mOn] 5 (ls 8 0 + ls 4 1 + 12) rfl))
        (fun {maxB} hSh hMB hInv hHdr => by
          obtain ⟨hsP, hbP, hhP⟩ := hBP hSh hMB hInv hHdr
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]
          refine ⟨?_, ?_, ?_⟩
          · rw [Nat.add_mul (8 * mOn) 12, Nat.mul_assoc 8 mOn]
            exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hsP _) 5)
              (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
                (ls 5 1 + ls 22 2 + 80 + (1 + (2 + 1)) + 5) (ls 8 0 + ls 12 1 + ls 149 2 + lv 3 + 750) rfl)
          · rw [Nat.add_mul (8 * mOn) 12, Nat.mul_assoc 8 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528]
            exact Nat.le_trans hbP
              (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB, (mOff + mOn) * (278528 + 4 * ddhUnitBulk cB)]
                (ls 5 1 + ls 1 2 + 110) (ls 8 0 + ls 12 1 + ls 9 2 + lv 3 + 320) rfl)
          · rw [Nat.add_mul (8 * mOn) 12, Nat.mul_assoc 8 mOn]
            exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hhP 4) 8)
              (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
                (ls 5 1 + ls 24 2 + 100 + 4 + 8) (ls 8 0 + ls 12 1 + ls 151 2 + lv 3 + 840) rfl))).conseq rfl
        (fun r e c hp => hp.of_eq
          (by simp only [fcost_add_q_eq, Nat.zero_add, Nat.add_zero])
          (by simp only [fcost_add_steps_eq, Nat.zero_add, Nat.reduceAdd]; exact linEq_sound [cPre.steps, c.steps] (lv 0 + (1 + (2 + (1 + lv 1)))) (lv 0 + 4 + lv 1) rfl)
          (by simp only [fcost_add_bulk_eq, Nat.zero_add, Nat.add_zero])
          (by simp only [fcost_add_heap_eq, Nat.zero_add, Nat.add_zero, Nat.reduceAdd]; exact linEq_sound [cPre.heap, c.heap] (lv 0 + (4 + lv 1)) (lv 0 + 4 + lv 1) rfl))
    | some ss =>
      refine evalOk_peel (n := 2) hAC rfl fun eT hAT => ?_
      refine EvalOk.ifTrue_true (hAT.get 18 rfl) (evalOk_peel (n := 4) hAT rfl fun eP hAP => ?_)
      refine EvalOk.call (sigFProg_get_acceptFinish tO S b) rfl ?_
      simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
        hAP.get 0 rfl, hAP.get 1 rfl, hAP.get 12 rfl, hAP.get 5 rfl, hAP.get 14 rfl, hAP.get 20 rfl, hAP.get 15 rfl]
      refine (eval_sigAcceptFinishFn hO hC hDdh tO b hF' vs hSt hRU isOpk k j thirdVal sid kEntry bEntry oEntry? hdr senderHonest dh4Check ss hSidInfo).conseq rfl
        fun r eF cF ⟨heF0, hTp, hSb, hSt', hRU', hqF, hBF⟩ =>
        ⟨by simp only [Function.update_self, heF0], hTp, hSb, hSt', hRU', ?_, fun {maxB} hSh hMB hInv hHdr => ?_⟩
      · simp only [fcost_add_q_eq, Nat.zero_add]
        exact Nat.le_trans (Nat.add_le_add hqP hqF)
          (linLe_sound [mOn, mOff + mOn] (5 + (ls 8 0 + ls 4 1 + 7)) (ls 8 0 + ls 4 1 + 12) rfl)
      · obtain ⟨hsP, hbP, hhP⟩ := hBP hSh hMB hInv hHdr
        obtain ⟨hKSk, hKPk⟩ := hInv.prin_bytes _ hKMem
        obtain ⟨hBSk, hBPk, _, hBPqPk⟩ := hInv.spk_bytes _ hBMem
        have hOPk : ∀ oe, oEntry? = some oe → oe.opkPk.length ≤ maxB := fun oe hOe => by
          cases isOpk
          · obtain ⟨_, _, _, hNone, _⟩ := hSidInfo.2 rfl; rw [hNone] at hOe; cases hOe
          · obtain ⟨oe', hSome, hIn⟩ := hOMem rfl; rw [hSome] at hOe; cases hOe; exact (hInv.opk_bytes _ hIn).2
        obtain ⟨hInv', hResp', hsF, hbF, hhF⟩ := hBF hSh hMB hInv hHdr hKSk hKPk hBSk hBPk hBPqPk hOPk (fun hIs => hDh4L hIs hSh) (hSsL ss rfl hSh)
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, Nat.zero_add, Nat.add_zero, Nat.reduceAdd]
        refine ⟨hInv', hResp', ?_, ?_, ?_⟩
        · rw [Nat.add_mul (8 * mOn) 7, Nat.mul_assoc 8 mOn] at hsF
          rw [Nat.add_mul (8 * mOn) 12, Nat.mul_assoc 8 mOn]
          exact Nat.le_trans (Nat.add_le_add hsP (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hsF _) _) _) _) _))
            (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
              (ls 5 1 + ls 22 2 + 80 + (1 + (2 + (1 + (12 + (9 + (ls 8 0 + ls 7 1 + ls 127 2 + lv 3 + 600)))))))
              (ls 8 0 + ls 12 1 + ls 149 2 + lv 3 + 750) rfl)
        · rw [Nat.add_mul (8 * mOn) 7, Nat.mul_assoc 8 mOn, Nat.mul_assoc 8 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528] at hbF
          rw [Nat.add_mul (8 * mOn) 12, Nat.mul_assoc 8 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528]
          exact Nat.le_trans (Nat.add_le_add hbP hbF)
            (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB, (mOff + mOn) * (278528 + 4 * ddhUnitBulk cB)]
              (ls 5 1 + ls 1 2 + 110 + (ls 8 0 + ls 7 1 + ls 8 2 + lv 3 + 180))
              (ls 8 0 + ls 12 1 + ls 9 2 + lv 3 + 320) rfl)
        · rw [Nat.add_mul (8 * mOn) 7, Nat.mul_assoc 8 mOn] at hhF
          rw [Nat.add_mul (8 * mOn) 12, Nat.mul_assoc 8 mOn]
          exact Nat.le_trans (Nat.add_le_add hhP (Nat.add_le_add_left (Nat.add_le_add_left hhF _) _))
            (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
              (ls 5 1 + ls 24 2 + 100 + (4 + (14 + (ls 8 0 + ls 7 1 + ls 127 2 + lv 3 + 650))))
              (ls 8 0 + ls 12 1 + ls 151 2 + lv 3 + 840) rfl)

/-! ## 6. Main Theorem: `eval_sigHandleAcceptFn` -/

/-- Evaluator correctness for `sigHandleAcceptFn` (`idSigHandleAccept`). -/
theorem eval_sigHandleAcceptFn {S : Setup} (hS : SetupFits32 S)
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel : Nat} (hFuel : mOff + mOn + 5 ≤ fuel)
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (hRU : SigRespUsedInv vs)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S) (hdr : HandshakeHdr)
    (hSid : (isOpk = true → ∃ o : Fin S.N_opk, thirdVal = o.val ∧ sid = .recvOPK k j o) ∧
            (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l)) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigHandleAcceptFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, .bool isOpk, .nat k.val, .nat j.val, .nat thirdVal, handshakeHdrToFVal hdr])
      (sigHandleAcceptSpec emitPrim emitDdh vs isOpk k j thirdVal sid hdr)
      (fun r e' c =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧ r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
        SigVMStructInv S (mOn + 1) mOff r.1 ∧ SigRespUsedInv r.1 ∧
        c.q ≤ 10 * mOn + 4 * (mOff + mOn) + 13 ∧
        ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
          SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2 ∧
          c.steps ≤ (10 * mOn + 13) * primUnitStep (cS + 2) maxB + 240 * mOn + (mOff + mOn) * (4 * ddhUnitStep cS + 68) + 950 ∧
          c.bulk ≤ (10 * mOn + 13) * primUnitBulk cB maxB + 11 * mOn * maxB + (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) + 400 ∧
          c.heap ≤ (10 * mOn + 13) * primUnitHeap (cH + 3) maxB + 252 * mOn + (mOff + mOn) * (4 * ddhUnitHeap cH + 34) + 1050) := by
  have hj32 : j.val < 2 ^ 32 := Nat.lt_of_lt_of_le j.isLt hS.2.1
  have ht32 : isOpk = true → thirdVal < 2 ^ 32 := fun hIs => by obtain ⟨o, hEq, _⟩ := hSid.1 hIs; rw [hEq]; exact Nat.lt_of_lt_of_le o.isLt hS.2.2.1
  have hFuelOn1 : mOn + 1 ≤ fuel := Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left mOn mOff) 1) (Nat.le_trans (Nat.add_le_add_left (nat_le_ble rfl) _) hFuel)
  have hFuelOn3 : mOn + 3 ≤ fuel := Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left mOn mOff) 3) (Nat.le_trans (Nat.add_le_add_left (nat_le_ble rfl) _) hFuel)
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 :=
    ⟨fuel - 1, (Nat.sub_add_cancel (Nat.le_trans (nat_le_ble rfl) (Nat.le_trans (Nat.le_add_left 5 _) hFuel))).symm⟩
  have hFOn : mOn ≤ fuel' := Nat.le_trans (Nat.le_add_left mOn mOff) (Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_of_succ_le_succ hFuel))
  suffices hTop : EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) sigHandleAcceptFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, .bool isOpk, .nat k.val, .nat j.val, .nat thirdVal, handshakeHdrToFVal hdr])
      (sigHandleAcceptSpec emitPrim emitDdh vs isOpk k j thirdVal sid hdr)
      (AccPost emitPrim cS cB cH mOn mOff vs hdr 10 13 (10 * mOn + 13) 240 950 (10 * mOn + 13) 11 400 (10 * mOn + 13) 252 1050) by
    exact hTop.conseq rfl (fun r e c hp => by simpa only [AccPost, Nat.mul_assoc] using hp)
  dsimp only [sigHandleAcceptFn, sigHandleAcceptSpec]
  refine evalOk_seq_unit (eval_hdr_check_stage (sigFProg tO S b) (fuel' + 1) vs isOpk k j thirdVal hdr hj32 ht32)
    fun _ e1 c1 ⟨hA1, hc1q, hc1b, hc1s, hc1h⟩ => ?_
  cases hOk : sigAcceptHdrOk isOpk j.val thirdVal hdr with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    refine EvalOk.ifTrue_false (by rw [hA1.get 13 rfl, hOk]) ?_
    refine (eval_accNone_post (cPre := c1 + { steps := 1 }) hSt hRU (hA1.get 0 rfl) (by simp only [fcost_add_q_eq, hc1q]; exact Nat.zero_le _)
      (fun _ _ _ _ => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, hc1b, Nat.add_zero]
        exact ⟨Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hc1s 1) 5) (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 950 _)),
          Nat.zero_le _, Nat.le_trans (Nat.add_le_add_right hc1h 8) (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 1050 _))⟩)).conseq rfl
      (fun r e c hp => by simpa only [AccPost, fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.add_assoc] using hp)
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine EvalOk.ifTrue_true (by rw [hA1.get 13 rfl, hOk]) ?_
    have hA1b : EnvAgrees e1 (accBaseMap vs isOpk k j thirdVal hdr) :=
      .cons (hA1.get 0 rfl) (.cons (hA1.get 1 rfl) (.cons (hA1.get 2 rfl) (.cons (hA1.get 3 rfl)
      (.cons (hA1.get 4 rfl) (.cons (hA1.get 5 rfl) (.cons (hA1.get 6 rfl) (.cons (hA1.get 7 rfl)
      (.cons (hA1.get 8 rfl) (.cons (hA1.get 10 rfl) (.cons (hA1.get 11 rfl) .nil))))))))))
    refine evalOk_seq_unit (eval_used_check_stage tO b hFuelOn1 vs hSt isOpk k j thirdVal hdr e1 hA1b)
      fun _ e2 c2 ⟨hA2, hc2q, hc2b, hc2s, hc2h⟩ => ?_
    cases hUsed : (if isOpk then vs.st.inner.fg.base.usedRecvOPK else vs.st.inner.fg.base.usedRecvNoOPK).contains (k.val, j.val, thirdVal) with
    | true =>
      simp only [↓reduceIte]
      refine EvalOk.ifTrue_false (by rw [hA2.get 15 rfl, hUsed]; rfl) ?_
      refine (eval_accNone_post (cPre := c1 + ({ steps := 1 } + (c2 + { steps := 1 }))) hSt hRU (hA2.get 0 rfl)
        (by simp only [fcost_add_q_eq, hc1q, hc2q]; exact Nat.zero_le _)
        (fun {maxB} _ _ _ _ => by
          simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, hc1b, hc2b, Nat.zero_add, Nat.add_zero]
          refine ⟨?_, Nat.zero_le _, ?_⟩
          · exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hc1s (Nat.add_le_add_left (Nat.add_le_add_right hc2s 1) 1)) 5)
              (linLe_sound [(10 * mOn + 13) * primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
                (32 + (1 + (ls 18 1 + 20 + 1)) + 5) (lv 0 + ls 240 1 + lv 2 + 950) rfl)
          · exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hc1h hc2h) 8)
              (linLe_sound [(10 * mOn + 13) * primUnitHeap (cH + 3) maxB, mOn, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
                (32 + (ls 20 1 + 14) + 8) (lv 0 + ls 252 1 + lv 2 + 1050) rfl))).conseq rfl
        (fun r e c hp => by simpa only [AccPost, fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.add_assoc] using hp)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hNotUsed : (k.val, j.val, thirdVal) ∉ (if isOpk then vs.st.inner.fg.base.usedRecvOPK else vs.st.inner.fg.base.usedRecvNoOPK) := by
        rw [list_contains_eq_decide] at hUsed; exact of_decide_eq_false hUsed
      refine EvalOk.ifTrue_true (by rw [hA2.get 15 rfl, hUsed]; rfl) ?_
      have hA2b : EnvAgrees e2 (accBaseMap vs isOpk k j thirdVal hdr) :=
        .cons (hA2.get 0 rfl) (.cons (hA2.get 1 rfl) (.cons (hA2.get 2 rfl) (.cons (hA2.get 3 rfl)
        (.cons (hA2.get 4 rfl) (.cons (hA2.get 5 rfl) (.cons (hA2.get 6 rfl) (.cons (hA2.get 7 rfl)
        (.cons (hA2.get 8 rfl) (.cons (hA2.get 10 rfl) (.cons (hA2.get 11 rfl) .nil))))))))))
      let afterKosk : Bool × Bool → OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) := fun rk =>
        if !rk.2 then pure (vs, .noneResp)
        else match vs.st.inner.fg.base.principals.find? fun p => p.1 == k.val with
        | none => pure (vs, .noneResp)
        | some (_, kEntry) => match vs.st.inner.fg.base.spkBundles.find? fun p => p.1 == (k.val, j.val) with
          | none => pure (vs, .noneResp)
          | some (_, bEntry) => match sigAcceptOpkLookup vs isOpk k.val j.val thirdVal with
            | none => pure (vs, .noneResp)
            | some oEntry? => sigHandleAcceptPostLookupSpec emitPrim emitDdh vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr rk.1
      have hBindEq : ((findHonestPrinSpec emitPrim vs.st.inner.fg.base.principals hdr.ikAPk >>= fun p? =>
          let senderHonest := p?.isSome
          (if senderHonest then pure true else isAdvRegSpec emitPrim (vs.st.inner.fg.advKeyPows.map fun p => (p.2, p.1)) hdr.ikAPk) >>=
          fun koskOk => pure (senderHonest, koskOk)) >>= afterKosk) =
          (findHonestPrinSpec emitPrim vs.st.inner.fg.base.principals hdr.ikAPk >>= fun p? =>
          let senderHonest := p?.isSome
          (if senderHonest then pure true else isAdvRegSpec emitPrim (vs.st.inner.fg.advKeyPows.map fun p => (p.2, p.1)) hdr.ikAPk) >>=
          fun koskOk => afterKosk (senderHonest, koskOk)) := by simp only [bind_assoc, pure_bind]
      rw [← hBindEq]
      refine evalOk_seq_cps (eval_kosk_sender_stage hO hC tO b hFuelOn3 vs hSt isOpk k j thirdVal hdr e2 hA2b)
        fun ⟨senderHonest, koskOk⟩ e3 c3 ⟨hA3, hq3, hB3⟩ => ?_
      have mkKNone : ∀ (eN : FEnv) (cL : FCost), eN 0 = sigVMStateToFVal vs →
          cL.q = 0 → cL.bulk = 0 → cL.steps ≤ 60 * mOn + 80 → cL.heap ≤ 60 * mOn + 80 →
          EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) (mkRespNone 0 0 27 28) eN (pure (vs, KeyIndResponse.noneResp))
            (fun r e' c => AccPost emitPrim cS cB cH mOn mOff vs hdr 10 13 (10 * mOn + 13) 240 950 (10 * mOn + 13) 11 400 (10 * mOn + 13) 252 1050
              r e' (c1 + ({ steps := 1 } + (c2 + ({ steps := 1 } + (c3 + (cL + c))))))) := by
        intro eN cL heN0 hqL hbL hsL hhL
        refine (eval_accNone_post (qM := 10) (qC := 13) (sP := 10 * mOn + 13) (sM := 240) (sC := 950)
          (bP := 10 * mOn + 13) (bM := 11) (bC := 400) (hP := 10 * mOn + 13) (hM := 252) (hC := 1050)
          (cPre := c1 + ({ steps := 1 } + (c2 + ({ steps := 1 } + (c3 + cL))))) hSt hRU heN0
          (by simp only [fcost_add_q_eq, hc1q, hc2q, hqL, Nat.zero_add, Nat.add_zero]
              exact Nat.le_trans hq3 (linLe_sound [mOn, mOff + mOn] (ls 2 0 + 1) (ls 10 0 + ls 4 1 + 13) rfl))
          (fun {maxB} hSh hMB hInv hHdr => by
            obtain ⟨hs3, hb3, hh3⟩ := hB3 hSh hMB hInv hHdr
            simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, hc1b, hc2b, hbL, Nat.zero_add, Nat.add_zero]
            refine ⟨?_, ?_, ?_⟩
            · rw [Nat.add_mul (2 * mOn) 1, Nat.mul_assoc 2 mOn, Nat.one_mul] at hs3
              rw [Nat.add_mul (10 * mOn) 13, Nat.mul_assoc 10 mOn]
              exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hc1s (Nat.add_le_add_left (Nat.add_le_add hc2s
                  (Nat.add_le_add_left (Nat.add_le_add hs3 hsL) 1)) 1)) 5)
                (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
                  (32 + (1 + (ls 18 2 + 20 + (1 + (ls 2 0 + lv 1 + ls 30 2 + 50 + (ls 60 2 + 80))))) + 5)
                  (ls 10 0 + ls 13 1 + ls 240 2 + lv 3 + 950) rfl)
            · rw [Nat.add_mul (2 * mOn) 1, Nat.mul_assoc 2 mOn, Nat.one_mul] at hb3
              rw [Nat.add_mul (10 * mOn) 13, Nat.mul_assoc 10 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528]
              exact Nat.le_trans hb3
                (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB, (mOff + mOn) * (278528 + 4 * ddhUnitBulk cB)]
                  (ls 2 0 + lv 1 + ls 2 2) (ls 10 0 + ls 13 1 + ls 11 2 + lv 3 + 400) rfl)
            · rw [Nat.add_mul (2 * mOn) 1, Nat.mul_assoc 2 mOn, Nat.one_mul] at hh3
              rw [Nat.add_mul (10 * mOn) 13, Nat.mul_assoc 10 mOn]
              exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hc1h (Nat.add_le_add hc2h (Nat.add_le_add hh3 hhL))) 8)
                (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
                  (32 + (ls 20 2 + 14 + (ls 2 0 + lv 1 + ls 32 2 + 52 + (ls 60 2 + 80))) + 8)
                  (ls 10 0 + ls 13 1 + ls 252 2 + lv 3 + 1050) rfl))).conseq rfl
          (fun r e c hp => by simpa only [AccPost, fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.add_assoc] using hp)
      cases koskOk with
      | false =>
        dsimp only [afterKosk, Bool.not_false, ↓reduceIte]
        refine EvalOk.ifTrue_false (hA3.get 21 rfl) ?_
        exact mkKNone e3 { steps := 1 } (hA3.get 0 rfl) rfl rfl (Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 80 _)) (Nat.zero_le _)
      | true =>
        dsimp only [afterKosk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine EvalOk.ifTrue_true (hA3.get 21 rfl) ?_
        obtain ⟨eP, cP, hPBody, heP0, hPS, hPB, hPQ, hPH⟩ :=
          eval_findPrinByIdFn (oracleSem := oracleSem) (p := sigFProg tO S b) vs.st.inner.fg.base.principals k.val (Nat.le_trans hSt.prin_len_on hFOn)
        have hCallP : evalFStmt oracleSem (sigFProg tO S b) (fuel' + 1) (.call 22 idSigFindPrinById [16, 2]) e3 =
            pure (some (Function.update e3 22 (eP 0), { steps := 4 } + cP)) := by
          have h := evalFStmt_call_pure (oracleSem := oracleSem) (sigFProg_get_findPrinById tO S b) rfl (env := e3) (dst := 22) (args := [16, 2])
            (by simpa only [List.map_cons, List.map_nil, hA3.get 16 rfl, hA3.get 2 rfl] using hPBody)
          simpa only [List.length_cons, List.length_nil] using h
        refine evalOk_seq_pureStmt hCallP ?_
        have hPS' := Nat.le_trans hPS (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hSt.prin_len_on) 10)
        have hPH' := Nat.le_trans hPH (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hSt.prin_len_on) 12)
        cases hFindP : vs.st.inner.fg.base.principals.find? (fun e => e.1 == k.val) with
        | none =>
          have hA4 := (hA3.update 22 (eP 0)).rebind 22 (.tagged 0 .unit) (by rw [Function.update_self, heP0, hFindP]; rfl)
          refine evalOk_peel (n := 2) hA4 rfl fun e4' hA4' => EvalOk.ifTrue_false (hA4'.get 23 rfl) ?_
          refine (mkKNone e4' ({ steps := 1 } + (({ steps := 4 } + cP) + ({ steps := 2, heap := 4 } + { steps := 1 })))
            (hA4'.get 0 rfl) (by simp only [fcost_add_q_eq, hPQ]) (by simp only [fcost_add_bulk_eq, hPB]) ?_ ?_).conseq rfl
            (fun r e c hp => hp.of_eq
              (by simp only [fcost_add_q_eq, Nat.zero_add, Nat.add_zero])
              (by
                simp only [fcost_add_steps_eq, Nat.zero_add, Nat.reduceAdd]
                exact linEq_sound [c1.steps, c2.steps, c3.steps, cP.steps, c.steps]
                  (lv 0 + (1 + (lv 1 + (1 + (lv 2 + (1 + (4 + lv 3 + (2 + (1 + lv 4)))))))))
                  (lv 0 + (1 + (lv 1 + (1 + (lv 2 + (1 + (4 + lv 3 + 3) + lv 4)))))) rfl)
              (by simp only [fcost_add_bulk_eq, Nat.zero_add, Nat.add_zero])
              (by simp only [fcost_add_heap_eq, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.add_assoc]))
          · simp only [fcost_add_steps_eq]
            exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hPS' 4) _) 1)
              (linLe_sound [mOn] (1 + (4 + (ls 10 0 + 10) + (2 + 1))) (ls 60 0 + 80) rfl)
          · simp only [fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]
            exact Nat.le_trans (Nat.add_le_add_right hPH' 4) (linLe_sound [mOn] (ls 12 0 + 12 + 4) (ls 60 0 + 80) rfl)
        | some kPair =>
          obtain ⟨hKFst, hKMem⟩ := find_eq_some_fst hFindP
          rcases kPair with ⟨kKey, kEntry⟩; dsimp only at hKFst; subst hKFst
          have hA4 := (hA3.update 22 (eP 0)).rebind 22 (.tagged 1 (prinEntryToFVal k.val kEntry))
            (by rw [Function.update_self, heP0, hFindP]; rfl)
          refine evalOk_peel (n := 2) hA4 rfl fun e4' hA4' => EvalOk.ifTrue_true (hA4'.get 23 rfl) ?_
          refine evalOk_peel (n := 2) hA4' rfl fun e5 hA5 => ?_
          obtain ⟨eS, cS', hSBody, heS0, hSS, hSB, hSQ, hSH⟩ :=
            eval_findSpkByKeyFn (oracleSem := oracleSem) (p := sigFProg tO S b) vs.st.inner.fg.base.spkBundles k.val j.val (Nat.le_trans hSt.spk_len_on hFOn)
          have hCallS : evalFStmt oracleSem (sigFProg tO S b) (fuel' + 1) (.call 24 idFindSpkByKey [16, 2, 3]) e5 =
              pure (some (Function.update e5 24 (eS 0), { steps := 5 } + cS')) := by
            have h := evalFStmt_call_pure (oracleSem := oracleSem) (sigFProg_get_findSpkByKey tO S b) rfl (env := e5) (dst := 24) (args := [16, 2, 3])
              (by simpa only [List.map_cons, List.map_nil, hA5.get 16 rfl, hA5.get 2 rfl, hA5.get 3 rfl] using hSBody)
            simpa only [List.length_cons, List.length_nil] using h
          refine evalOk_seq_pureStmt hCallS ?_
          have hSS' := Nat.le_trans hSS (Nat.add_le_add_right (Nat.mul_le_mul_left 14 hSt.spk_len_on) 10)
          have hSH' := Nat.le_trans hSH (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hSt.spk_len_on) 12)
          cases hFindS : vs.st.inner.fg.base.spkBundles.find? (fun e => e.1 == (k.val, j.val)) with
          | none =>
            have hA6 := (hA5.update 24 (eS 0)).rebind 24 (.tagged 0 .unit) (by rw [Function.update_self, heS0, hFindS]; rfl)
            refine evalOk_peel (n := 2) hA6 rfl fun e6' hA6' => EvalOk.ifTrue_false (hA6'.get 23 rfl) ?_
            refine (mkKNone e6' ({ steps := 1 } + (({ steps := 4 } + cP) + ({ steps := 2, heap := 4 } + ({ steps := 1 } + ({ steps := 2 } + (({ steps := 5 } + cS') + ({ steps := 2, heap := 4 } + { steps := 1 })))))))
              (hA6'.get 0 rfl) (by simp only [fcost_add_q_eq, hPQ, hSQ]) (by simp only [fcost_add_bulk_eq, hPB, hSB]) ?_ ?_).conseq rfl
              (fun r e c hp => hp.of_eq
                (by simp only [fcost_add_q_eq, Nat.zero_add, Nat.add_zero, Nat.add_assoc])
                (by
                  simp only [fcost_add_steps_eq, Nat.zero_add, Nat.reduceAdd]
                  exact linEq_sound [c1.steps, c2.steps, c3.steps, cP.steps, cS'.steps, c.steps]
                    (lv 0 + (1 + (lv 1 + (1 + (lv 2 + (1 + (4 + lv 3 + (2 + (1 + (2 + (5 + lv 4 + (2 + (1 + lv 5)))))))))))))
                    (lv 0 + (1 + (lv 1 + (1 + (lv 2 + (1 + (4 + lv 3 + (2 + (1 + (2 + (5 + lv 4 + 3))))) + lv 5)))))) rfl)
                (by simp only [fcost_add_bulk_eq, Nat.zero_add, Nat.add_zero, Nat.add_assoc])
                (by simp only [fcost_add_heap_eq, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.add_assoc]))
            · simp only [fcost_add_steps_eq]
              exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hPS' 4)
                  (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hSS' 5) _) 2) 1) 2)) 1)
                (linLe_sound [mOn] (1 + (4 + (ls 10 0 + 10) + (2 + (1 + (2 + (5 + (ls 14 0 + 10) + (2 + 1))))))) (ls 60 0 + 80) rfl)
            · simp only [fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]
              exact Nat.le_trans (Nat.add_le_add hPH' (Nat.add_le_add_left (Nat.add_le_add_right hSH' 4) 4))
                (linLe_sound [mOn] (ls 12 0 + 12 + (4 + (ls 16 0 + 12 + 4))) (ls 60 0 + 80) rfl)
          | some bPair =>
            obtain ⟨hBFst, hBMem⟩ := find_eq_some_fst hFindS
            rcases bPair with ⟨bKey, bEntry⟩; dsimp only at hBFst; subst hBFst
            have hA6 := (hA5.update 24 (eS 0)).rebind 24 (.tagged 1 (spkEntryToFVal (k.val, j.val) bEntry))
              (by rw [Function.update_self, heS0, hFindS]; rfl)
            refine evalOk_peel (n := 2) hA6 rfl fun e6' hA6' => EvalOk.ifTrue_true (hA6'.get 23 rfl) ?_
            have hA6'p : EnvAgrees e6' ((19, .nat 1) :: (20, .bool senderHonest) :: (22, prinEntryToFVal k.val kEntry) ::
                (23, .bool true) :: (24, .tagged 1 (spkEntryToFVal (k.val, j.val) bEntry)) :: accBaseMap vs isOpk k j thirdVal hdr) :=
              .cons (hA6'.get 19 rfl) (.cons (hA6'.get 20 rfl) (.cons (hA6'.get 22 rfl) (.cons (hA6'.get 23 rfl)
              (.cons (hA6'.get 24 rfl) (.cons (hA6'.get 0 rfl) (.cons (hA6'.get 1 rfl) (.cons (hA6'.get 2 rfl)
              (.cons (hA6'.get 3 rfl) (.cons (hA6'.get 4 rfl) (.cons (hA6'.get 5 rfl) (.cons (hA6'.get 6 rfl)
              (.cons (hA6'.get 7 rfl) (.cons (hA6'.get 8 rfl) (.cons (hA6'.get 10 rfl) (.cons (hA6'.get 11 rfl) .nil)))))))))))))))
            refine evalOk_seq_unit (eval_opk_lookup_stage tO b hFOn vs hSt isOpk k j thirdVal hdr senderHonest kEntry bEntry e6' hA6'p)
              fun _ e7 c7 ⟨hA7, hOpkPost, hc7q, hc7b, hc7s, hc7h⟩ => ?_
            cases hOpk : sigAcceptOpkLookup vs isOpk k.val j.val thirdVal with
            | none =>
              rw [hOpk] at hOpkPost; refine EvalOk.ifTrue_false hOpkPost ?_
              refine (mkKNone e7 ({ steps := 1 } + (({ steps := 4 } + cP) + ({ steps := 2, heap := 4 } + ({ steps := 1 } + ({ steps := 2 } + (({ steps := 5 } + cS') + ({ steps := 2, heap := 4 } + ({ steps := 1 } + (c7 + { steps := 1 })))))))))
                (hA7.get 0 rfl) (by simp only [fcost_add_q_eq, hPQ, hSQ, hc7q]) (by simp only [fcost_add_bulk_eq, hPB, hSB, hc7b]) ?_ ?_).conseq rfl
                (fun r e c hp => hp.of_eq
                  (by simp only [fcost_add_q_eq, Nat.zero_add, Nat.add_zero, Nat.add_assoc])
                  (by
                    simp only [fcost_add_steps_eq, Nat.zero_add, Nat.reduceAdd]
                    exact linEq_sound [c1.steps, c2.steps, c3.steps, cP.steps, cS'.steps, c7.steps, c.steps]
                      (lv 0 + (1 + (lv 1 + (1 + (lv 2 + (1 + (4 + lv 3 + (2 + (1 + (2 + (5 + lv 4 + (2 + (1 + (lv 5 + (1 + lv 6)))))))))))))))
                      (lv 0 + (1 + (lv 1 + (1 + (lv 2 + (1 + (4 + lv 3 + (2 + (1 + (2 + (5 + lv 4 + (2 + (1 + (lv 5 + 1)))))))) + lv 6)))))) rfl)
                  (by simp only [fcost_add_bulk_eq, Nat.zero_add, Nat.add_zero, Nat.add_assoc])
                  (by simp only [fcost_add_heap_eq, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.add_assoc]))
              · simp only [fcost_add_steps_eq]
                exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hPS' 4)
                    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hSS' 5)
                      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hc7s 1) 1) 2)) 2) 1) 2)) 1)
                  (linLe_sound [mOn] (1 + (4 + (ls 10 0 + 10) + (2 + (1 + (2 + (5 + (ls 14 0 + 10) + (2 + (1 + (ls 18 0 + 26 + 1))))))))) (ls 60 0 + 80) rfl)
              · simp only [fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]
                exact Nat.le_trans (Nat.add_le_add hPH' (Nat.add_le_add_left (Nat.add_le_add hSH' (Nat.add_le_add_left hc7h 4)) 4))
                  (linLe_sound [mOn] (ls 12 0 + 12 + (4 + (ls 16 0 + 12 + (4 + (ls 20 0 + 18))))) (ls 60 0 + 80) rfl)
            | some oEntry? =>
              rw [hOpk] at hOpkPost; obtain ⟨he7_23, he7_25, hOMem, hONone⟩ := hOpkPost
              refine EvalOk.ifTrue_true he7_23 ?_
              have hSidInfo :
                  (isOpk = true → ∃ (o : Fin S.N_opk) (oe : OpkEntry), thirdVal = o.val ∧ sid = .recvOPK k j o ∧ oEntry? = some oe ∧ (k.val, j.val, o.val) ∉ vs.st.inner.fg.base.usedRecvOPK) ∧
                  (isOpk = false → ∃ (l : Fin S.N_no_opk), thirdVal = l.val ∧ sid = .recvNoOPK k j l ∧ oEntry? = none ∧ (k.val, j.val, l.val) ∉ vs.st.inner.fg.base.usedRecvNoOPK) :=
                ⟨fun hIs => by obtain ⟨o, hEq, hSId⟩ := hSid.1 hIs; obtain ⟨oe, hOE, _⟩ := hOMem hIs; exact ⟨o, oe, hEq, hSId, hOE, by rw [← hEq]; simpa [hIs] using hNotUsed⟩,
                 fun hIs => by obtain ⟨l, hEq, hSId⟩ := hSid.2 hIs; exact ⟨l, hEq, hSId, hONone hIs, by rw [← hEq]; simpa [hIs] using hNotUsed⟩⟩
              have hA7p : EnvAgrees e7 (accPostMap vs isOpk k j thirdVal hdr senderHonest kEntry bEntry oEntry?) :=
                .cons (hA7.get 19 rfl) (.cons (hA7.get 20 rfl) (.cons (hA7.get 22 rfl) (.cons (hA7.get 24 rfl)
                (.cons he7_25 (.cons (hA7.get 0 rfl) (.cons (hA7.get 1 rfl) (.cons (hA7.get 2 rfl)
                (.cons (hA7.get 3 rfl) (.cons (hA7.get 4 rfl) (.cons (hA7.get 5 rfl) (.cons (hA7.get 6 rfl)
                (.cons (hA7.get 7 rfl) (.cons (hA7.get 8 rfl) (.cons (hA7.get 10 rfl) (.cons (hA7.get 11 rfl) .nil)))))))))))))))
              refine (eval_post_lookup_stage hO hC hDdh tO b hFuel vs hSt hRU isOpk k j thirdVal sid
                kEntry bEntry oEntry? hdr senderHonest hKMem hBMem hOMem hSidInfo e7 hA7p).conseq rfl
                fun r eOut cFin ⟨he0, hTp, hSb, hSt', hRU', hqFin, hBFin⟩ =>
                ⟨he0, hTp, hSb, hSt', hRU', ?_, fun {maxB} hSh hMB hInv hHdr => ?_⟩
              · simp only [fcost_add_q_eq, hc1q, hc2q, hPQ, hSQ, hc7q, Nat.zero_add]
                exact Nat.le_trans (Nat.add_le_add hq3 hqFin)
                  (linLe_sound [mOn, mOff + mOn] (ls 2 0 + 1 + (ls 8 0 + ls 4 1 + 12)) (ls 10 0 + ls 4 1 + 13) rfl)
              · obtain ⟨hs3, hb3, hh3⟩ := hB3 hSh hMB hInv hHdr
                obtain ⟨hInv', hResp', hsFin, hbFin, hhFin⟩ := hBFin hSh hMB hInv hHdr
                simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, hc1b, hc2b, hPB, hSB, hc7b, Nat.zero_add, Nat.add_zero, Nat.reduceAdd]
                refine ⟨hInv', hResp', ?_, ?_, ?_⟩
                · rw [Nat.add_mul (2 * mOn) 1, Nat.mul_assoc 2 mOn, Nat.one_mul] at hs3
                  rw [Nat.add_mul (8 * mOn) 12, Nat.mul_assoc 8 mOn] at hsFin
                  rw [Nat.add_mul (10 * mOn) 13, Nat.mul_assoc 10 mOn]
                  exact Nat.le_trans (Nat.add_le_add hc1s (Nat.add_le_add_left (Nat.add_le_add hc2s
                      (Nat.add_le_add_left (Nat.add_le_add hs3 (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hPS' 4)
                        (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hSS' 5)
                          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hc7s (Nat.add_le_add_left hsFin 1)) 1) 2)) 2) 1) 2)) 1)) 1)) 1))
                    (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
                      (32 + (1 + (ls 18 2 + 20 + (1 + (ls 2 0 + lv 1 + ls 30 2 + 50 + (1 + (4 + (ls 10 2 + 10) +
                        (2 + (1 + (2 + (5 + (ls 14 2 + 10) + (2 + (1 + (ls 18 2 + 26 + (1 + (ls 8 0 + ls 12 1 + ls 149 2 + lv 3 + 750))))))))))))))))
                      (ls 10 0 + ls 13 1 + ls 240 2 + lv 3 + 950) rfl)
                · rw [Nat.add_mul (2 * mOn) 1, Nat.mul_assoc 2 mOn, Nat.one_mul] at hb3
                  rw [Nat.add_mul (8 * mOn) 12, Nat.mul_assoc 8 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528] at hbFin
                  rw [Nat.add_mul (10 * mOn) 13, Nat.mul_assoc 10 mOn, Nat.add_comm (4 * ddhUnitBulk cB) 278528]
                  exact Nat.le_trans (Nat.add_le_add hb3 hbFin)
                    (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB, (mOff + mOn) * (278528 + 4 * ddhUnitBulk cB)]
                      (ls 2 0 + lv 1 + ls 2 2 + (ls 8 0 + ls 12 1 + ls 9 2 + lv 3 + 320))
                      (ls 10 0 + ls 13 1 + ls 11 2 + lv 3 + 400) rfl)
                · rw [Nat.add_mul (2 * mOn) 1, Nat.mul_assoc 2 mOn, Nat.one_mul] at hh3
                  rw [Nat.add_mul (8 * mOn) 12, Nat.mul_assoc 8 mOn] at hhFin
                  rw [Nat.add_mul (10 * mOn) 13, Nat.mul_assoc 10 mOn]
                  exact Nat.le_trans (Nat.add_le_add hc1h (Nat.add_le_add hc2h (Nat.add_le_add hh3
                      (Nat.add_le_add hPH' (Nat.add_le_add_left (Nat.add_le_add hSH' (Nat.add_le_add_left (Nat.add_le_add hc7h hhFin) 4)) 4)))))
                    (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
                      (32 + (ls 20 2 + 14 + (ls 2 0 + lv 1 + ls 32 2 + 52 + (ls 12 2 + 12 + (4 + (ls 16 2 + 12 + (4 + (ls 20 2 + 18 + (ls 8 0 + ls 12 1 + ls 151 2 + lv 3 + 840)))))))))
                      (ls 10 0 + ls 13 1 + ls 252 2 + lv 3 + 1050) rfl)

end AcceptSection

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptEval
