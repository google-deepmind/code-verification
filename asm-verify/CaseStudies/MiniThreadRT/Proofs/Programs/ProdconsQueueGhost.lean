/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Ghost
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueMemSteps
public import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueDefs
import ProofLib.Arm64.Concurrent.Lib.Ipm

/-!
# Ghost State Protocol & Atomic Transitions for `prodcons_queue`

Uses only `MtStdExtra` cameras (`GhostVarUR Nat`, `AuthSetUR Nat`, `ExclTokUR`) and
is completely independent of `Runtime.Impl`.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueue

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open Iris Iris.BI
open CaseStudies.MiniThreadRT.Proofs.Pure

/-! ## 1. Ghost Names & Helper Lemmas -/

public structure ProdconsGhosts where
  γRem    : GName
  γPush0  : GName
  γPush1  : GName
  γPDone0 : GName
  γPDone1 : GName
  γPop0   : GName
  γPop1   : GName
  γAcc0   : GName
  γAcc1   : GName
  γAllPop : GName

@[expose] public def γPushOf (g : ProdconsGhosts) (pid : Fin 2) : GName :=
  if pid.val = 0 then g.γPush0 else g.γPush1

@[expose] public def γPDoneOf (g : ProdconsGhosts) (pid : Fin 2) : GName :=
  if pid.val = 0 then g.γPDone0 else g.γPDone1

@[expose] public def γPopOf (g : ProdconsGhosts) (cid : Fin 2) : GName :=
  if cid.val = 0 then g.γPop0 else g.γPop1

@[expose] public def γAccOf (g : ProdconsGhosts) (cid : Fin 2) : GName :=
  if cid.val = 0 then g.γAcc0 else g.γAcc1

section GhostHelpers

variable {Extra : Nat → Iris.GFunctor}

private theorem mtOrL {P Q : MtIPropFor Extra} : P ⊢ iprop(P ∨ Q) := BI.or_intro_l
private theorem mtOrR {P Q : MtIPropFor Extra} : Q ⊢ iprop(P ∨ Q) := BI.or_intro_r

private theorem sepBigMt_append {l1 l2 : List (MtIPropFor Extra)} :
    sepBigMt (l1 ++ l2) ⊣⊢ iprop(sepBigMt l1 ∗ sepBigMt l2) := by
  induction l1 with
  | nil => simp only [List.nil_append, sepBigMt_nil]; exact BI.emp_sep.symm
  | cons p ps ih =>
    simp only [List.cons_append, sepBigMt_cons]
    exact (BI.sep_congr .rfl ih).trans BI.sep_assoc.symm

private theorem dfrac_quarter_op_quarter :
    (DFrac.own Qp.quarter • DFrac.own Qp.quarter : DFrac) = DFrac.own (Qp.half 1) := by
  change DFrac.own (Qp.quarter + Qp.quarter) = DFrac.own (Qp.half 1)
  congr 1; apply Subtype.ext; change (1 / 4 : Rat) + (1 / 4 : Rat) = 1 / 2; grind

private theorem ghostVar_split_hqq [InConstG Extra (GhostVarUR Nat)] (γ : GName) (v : Nat) :
    ghostVar (Extra := Extra) γ (.own 1) v ⊢
      iprop(ghostHalf γ v ∗ ghostVar γ (.own Qp.quarter) v ∗ ghostVar γ (.own Qp.quarter) v) := by
  refine (ghostHalf_split γ v).trans (sep_mono .rfl ?_)
  have h := ghostVar_split (Extra := Extra) γ (.own Qp.quarter) (.own Qp.quarter) v
  rw [dfrac_quarter_op_quarter] at h
  exact h

private theorem ghostHalf_update_agree [InConstG Extra (GhostVarUR Nat)] (γ : GName) (a1 a2 b : Nat) :
    iprop(ghostHalf (Extra := Extra) γ a1 ∗ ghostHalf γ a2) ⊢
      |==> iprop(⌜a1 = a2⌝ ∗ ghostHalf γ b ∗ ghostHalf γ b) := by
  have hag : iprop(ghostHalf (Extra := Extra) γ a1 ∗ ghostHalf γ a2) ⊢ ⌜a1 = a2⌝ :=
    ghostHalf_agree γ a1 a2
  refine (BI.and_intro hag .rfl).trans (BI.persistent_and_sep.mp.trans ?_)
  mt_start as ⟨%heq, ⟨h1, h2⟩⟩
  subst heq
  mt_apply (bupd_cut (ghostHalf_update γ a1 a1 b))
  mt_splitl [h1, h2]; · mt_frame
  mt_intro ⟨hb1, hb2⟩
  mt_modintro
  mt_splitl []; · mt_pure; rfl
  mt_frame

private theorem ghostVar_update_3 [InConstG Extra (GhostVarUR Nat)] (γ : GName) (a1 a2 a3 b : Nat) :
    iprop(ghostHalf (Extra := Extra) γ a1 ∗ ghostVar γ (.own Qp.quarter) a2 ∗
          ghostVar γ (.own Qp.quarter) a3) ⊢
      |==> iprop(⌜a1 = a2 ∧ a2 = a3⌝ ∗ ghostHalf γ b ∗
        ghostVar γ (.own Qp.quarter) b ∗ ghostVar γ (.own Qp.quarter) b) := by
  have hag : iprop(ghostHalf (Extra := Extra) γ a1 ∗ ghostVar γ (.own Qp.quarter) a2 ∗
      ghostVar γ (.own Qp.quarter) a3) ⊢ ⌜a1 = a2 ∧ a2 = a3⌝ := by
    refine (BI.and_intro ?_ ?_).trans BI.pure_and.mp
    · refine Entails.trans ?_ (ghostVar_agree γ (.own (Qp.half 1)) (.own Qp.quarter) a1 a2)
      mt_start as ⟨h1, ⟨h2, _⟩⟩; mt_frame
    · refine Entails.trans ?_ (ghostVar_agree γ (.own Qp.quarter) (.own Qp.quarter) a2 a3)
      mt_start as ⟨_, ⟨h2, h3⟩⟩; mt_frame
  refine (BI.and_intro hag .rfl).trans (BI.persistent_and_sep.mp.trans ?_)
  mt_start as ⟨%heq, ⟨h1, ⟨h2, h3⟩⟩⟩
  rcases heq with ⟨rfl, rfl⟩
  have hcomb : iprop(ghostVar (Extra := Extra) γ (.own Qp.quarter) a1 ∗
      ghostVar γ (.own Qp.quarter) a1) ⊢ ghostHalf γ a1 := by
    have := ghostVar_combine (Extra := Extra) γ (.own Qp.quarter) (.own Qp.quarter) a1
    rwa [dfrac_quarter_op_quarter] at this
  have hsp : ghostHalf (Extra := Extra) γ b ⊢
      iprop(ghostVar γ (.own Qp.quarter) b ∗ ghostVar γ (.own Qp.quarter) b) := by
    have := ghostVar_split (Extra := Extra) γ (.own Qp.quarter) (.own Qp.quarter) b
    rwa [dfrac_quarter_op_quarter] at this
  have hstep : iprop(ghostHalf (Extra := Extra) γ a1 ∗ ghostVar γ (.own Qp.quarter) a1 ∗
      ghostVar γ (.own Qp.quarter) a1) ⊢
      |==> iprop(ghostHalf γ b ∗ ghostVar γ (.own Qp.quarter) b ∗ ghostVar γ (.own Qp.quarter) b) :=
    (sep_mono .rfl hcomb).trans ((ghostHalf_update γ a1 a1 b).trans (bupd_mono (sep_mono .rfl hsp)))
  mt_apply (bupd_cut hstep)
  mt_splitl [h1, h2, h3]; · mt_frame
  mt_intro ⟨hb1, ⟨hb2, hb3⟩⟩
  mt_modintro
  mt_splitl []; · mt_pure; exact ⟨rfl, rfl⟩
  mt_frame

private theorem ghostHalf_agree_keep [InConstG Extra (GhostVarUR Nat)]
    (γ : GName) (dq1 dq2 : DFrac) (a1 a2 : Nat) :
    iprop(ghostVar (Extra := Extra) γ dq1 a1 ∗ ghostVar γ dq2 a2) ⊢
      iprop(⌜a1 = a2⌝ ∗ ghostVar γ dq1 a1 ∗ ghostVar γ dq2 a2) :=
  (BI.and_intro (ghostVar_agree γ dq1 dq2 a1 a2) .rfl).trans BI.persistent_and_sep.mp

private theorem setAuth_elem_mem_keep [InConstG Extra (AuthSetUR Nat)]
    (γ : GName) (S : Nat → Prop) (k : Nat) :
    iprop(setAuth (Extra := Extra) γ S ∗ setElem γ k) ⊢
      iprop(⌜S k⌝ ∗ setAuth γ S ∗ setElem γ k) :=
  (BI.and_intro (setAuth_elem_mem γ S k) .rfl).trans BI.persistent_and_sep.mp

private theorem setAuth_alloc_range [InConstG Extra (AuthSetUR Nat)] (E : CoPset) (n : Nat) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |={E, E}=> iprop(∃ γ : GName, setAuth (Extra := Extra) γ (fun idx => idx < n) ∗
        sepBigMt ((prodIndicesFrom n 0).map (fun idx => setElem (Extra := Extra) γ idx)) ∗
        sepBigMt ((prodIndicesFrom n 1).map (fun idx => setElem (Extra := Extra) γ idx))) := by
  have hbuild : ∀ (γ : GName) (d m : Nat), m + d = n →
      setAuth (Extra := Extra) γ (fun idx => idx < m) ⊢
        |==> iprop(setAuth γ (fun idx => idx < n) ∗
          sepBigMt ((prodIndicesFrom n m).map (fun idx => setElem γ idx)) ∗
          sepBigMt ((prodIndicesFrom n (m + 1)).map (fun idx => setElem γ idx))) := by
    intro γ d
    induction d with
    | zero =>
      intro m hmn
      have hmeq : m = n := by omega
      subst hmeq
      rw [prodIndicesFrom_eq_nil (by omega), prodIndicesFrom_eq_nil (by omega)]
      simp only [List.map_nil, sepBigMt_nil]
      mt_start as hs; mt_modintro
      mt_splitl [hs]; · mt_exact hs
      mt_splitl []; · mt_frame
      mt_frame
    | succ d ih =>
      intro m hmn
      have hlt : m < n := by omega
      have hins : setAuth (Extra := Extra) γ (fun idx => idx < m) ⊢
          |==> iprop(setAuth γ (fun idx => idx < m + 1) ∗ setElem γ m) := by
        refine (setAuth_insert γ (S := fun idx => idx < m) (k := m) (by omega)).trans ?_
        apply bupd_mono
        refine sep_mono ?_ .rfl
        rw [setAuth_congr (Extra := Extra) (α := Nat) γ (S2 := fun idx => idx < m + 1) (fun x => by omega)]
      mt_start as hs
      mt_apply (bupd_cut hins); mt_splitl [hs]; · mt_exact hs
      mt_intro ⟨hs1, hel⟩
      mt_apply (bupd_cut (ih (m + 1) (by omega))); mt_splitl [hs1]; · mt_exact hs1
      mt_intro ⟨hsn, ⟨hodd, heven⟩⟩
      mt_modintro
      rw [prodIndicesFrom_eq_cons hlt, List.map_cons, sepBigMt_cons]
      mt_frame
  mt_start
  mt_apply (fupd_alloc_cut ((setAuth_alloc (Extra := Extra) (α := Nat) (fun _ => False)).trans bupd_fupd))
  mt_intro h0; mt_cases h0 as ⟨%γ, hs0⟩
  have hs0' : setAuth (Extra := Extra) (α := Nat) γ (fun _ => False) ⊢ setAuth γ (fun idx => idx < 0) := by
    rw [setAuth_congr (Extra := Extra) (α := Nat) γ (S2 := fun idx => idx < 0) (fun x => by simp)]
  mt_apply (fupd_bupd_cut (hs0'.trans (hbuild γ n 0 (by omega))))
  mt_splitl [hs0]; · mt_exact hs0
  mt_intro ⟨hsn, ⟨h0, h1⟩⟩
  mt_modintro; mt_exists γ; mt_frame

end GhostHelpers

/-! ## 2. Invariants & Postconditions -/

section ProtocolDefs

variable {Extra : Nat → Iris.GFunctor}
variable [InConstG Extra (GhostVarUR Nat)]
variable [InConstG Extra (AuthSetUR Nat)]
variable [InConstG Extra ExclTokUR]

/-- Persistent frozen totals once all `nchunks` chunks have been accumulated in `g_res_mu`. -/
public def TotalsFrozen (dataBytes : List (BitVec 8)) : MtIPropFor Extra :=
  iprop(ptsTo64 gTotChunksAddr .discard (BitVec.ofNat 64 ((dataBytes.length + 255) / 256)) ∗
        ptsTo64 gTotBytesAddr  .discard (BitVec.ofNat 64 dataBytes.length) ∗
        ptsTo64 gTotSumAddr    .discard (sumBytes dataBytes) ∗
        ptsTo64 gTotXorAddr    .discard (xorBytes dataBytes))

omit [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR] in
public instance instPersistentTotalsFrozen (dataBytes : List (BitVec 8)) :
    Persistent (TotalsFrozen (Extra := Extra) dataBytes) := by
  unfold TotalsFrozen; infer_instance

omit [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR] in
public instance instTimelessTotalsFrozen (dataBytes : List (BitVec 8)) :
    Timeless (TotalsFrozen (Extra := Extra) dataBytes) := by
  unfold TotalsFrozen; infer_instance

omit [InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR] in
public theorem totalsFrozen_open (dataBytes : List (BitVec 8)) :
    TotalsFrozen (Extra := Extra) dataBytes ⊢
      iprop(ptsTo64 gTotChunksAddr .discard (BitVec.ofNat 64 ((dataBytes.length + 255) / 256)) ∗
            ptsTo64 gTotBytesAddr  .discard (BitVec.ofNat 64 dataBytes.length) ∗
            ptsTo64 gTotSumAddr    .discard (sumBytes dataBytes) ∗
            ptsTo64 gTotXorAddr    .discard (xorBytes dataBytes)) := by
  unfold TotalsFrozen; exact .rfl

/-- Shared Iris invariant coupling popped/accumulated counts and releasing `TotalsFrozen`
    to `c_main` after `mt_wg_wait` without locking `g_res_mu`. -/
public def FinalInv (g : ProdconsGhosts) (dataBytes : List (BitVec 8)) : MtIPropFor Extra :=
  iprop(∃ (p0 p1 a0 a1 : Nat) (allPopped : Bool),
    ghostVar g.γPop0 (.own Qp.quarter) p0 ∗
    ghostVar g.γPop1 (.own Qp.quarter) p1 ∗
    ghostVar g.γAcc0 (.own Qp.quarter) a0 ∗
    ghostVar g.γAcc1 (.own Qp.quarter) a1 ∗
    ((⌜allPopped = false⌝ ∗ ghostHalf g.γAllPop 0) ∨
     (⌜allPopped = true ∧ p0 + p1 = (dataBytes.length + 255) / 256⌝ ∗ ghostVar g.γAllPop .discard 1)) ∗
    ((⌜a0 + a1 < (dataBytes.length + 255) / 256⌝) ∨
     (⌜a0 + a1 = (dataBytes.length + 255) / 256⌝ ∗ TotalsFrozen dataBytes)))

public instance instTimelessFinalInv (g : ProdconsGhosts) (dataBytes : List (BitVec 8)) :
    Timeless (FinalInv (Extra := Extra) g dataBytes) := by
  unfold FinalInv; infer_instance

omit [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR] in
private theorem finalInv_open (g : ProdconsGhosts) (dataBytes : List (BitVec 8)) :
    FinalInv (Extra := Extra) g dataBytes ⊢
      iprop(∃ (p0 p1 a0 a1 : Nat) (allPopped : Bool),
        ghostVar g.γPop0 (.own Qp.quarter) p0 ∗
        ghostVar g.γPop1 (.own Qp.quarter) p1 ∗
        ghostVar g.γAcc0 (.own Qp.quarter) a0 ∗
        ghostVar g.γAcc1 (.own Qp.quarter) a1 ∗
        ((⌜allPopped = false⌝ ∗ ghostHalf g.γAllPop 0) ∨
         (⌜allPopped = true ∧ p0 + p1 = (dataBytes.length + 255) / 256⌝ ∗ ghostVar g.γAllPop .discard 1)) ∗
        ((⌜a0 + a1 < (dataBytes.length + 255) / 256⌝) ∨
         (⌜a0 + a1 = (dataBytes.length + 255) / 256⌝ ∗ TotalsFrozen dataBytes))) := by
  unfold FinalInv; exact .rfl

/-- Ring-buffer slot correspondence: every index in `q` is `< nchunks` and matches `arr`. -/
@[expose] public def RingQueueMatches (len nchunks head : Nat)
    (arr : Fin 8 → BitVec 64 × BitVec 64) (q : List Nat) : Prop :=
  ∀ (j : Nat) (hj : j < q.length),
    let idx := q[j]'hj
    idx < nchunks ∧
    arr ⟨(head + j) % 8, by omega⟩ =
      (gDataAddr + BitVec.ofNat 64 (chunkOff idx), BitVec.ofNat 64 (chunkLen len idx))

/-- Mutex invariant for `g_q_mu`. -/
public def QInv (g : ProdconsGhosts) (len nchunks : Nat) : MtIPropFor Extra :=
  iprop(∃ (head tail : Nat) (arr : Fin 8 → BitVec 64 × BitVec 64) (q : List Nat)
          (done0 done1 : Bool) (p0 p1 c0 c1 : Nat),
    ⌜head < 8 ∧ tail < 8 ∧ q.length ≤ 8 ∧ tail = (head + q.length) % 8 ∧
      RingQueueMatches len nchunks head arr q ∧
      p0 + p1 = c0 + c1 + q.length⌝ ∗
    ptsTo32 gQHeadAddr (.own 1) (BitVec.ofNat 32 head) ∗
    ptsTo32 gQTailAddr (.own 1) (BitVec.ofNat 32 tail) ∗
    ptsTo32 gQCountAddr (.own 1) (BitVec.ofNat 32 q.length) ∗
    ptsTo32 gProdDoneAddr (.own 1)
      (BitVec.ofNat 32 ((if done0 then 1 else 0) + (if done1 then 1 else 0))) ∗
    ptsToRing arr ∗
    sepBigMt (q.map (fun idx => setElem g.γRem idx)) ∗
    ghostHalf g.γPush0 p0 ∗ ghostHalf g.γPush1 p1 ∗
    ghostVar g.γPop0 (.own Qp.quarter) c0 ∗ ghostVar g.γPop1 (.own Qp.quarter) c1 ∗
    (if done0 then iprop(exclTok g.γPDone0 ∗ ⌜p0 = prodCount ⟨0, by omega⟩ nchunks⌝) else iprop(emp)) ∗
    (if done1 then iprop(exclTok g.γPDone1 ∗ ⌜p1 = prodCount ⟨1, by omega⟩ nchunks⌝) else iprop(emp)) ∗
    (ghostHalf g.γAllPop 0 ∨
     (⌜done0 = true ∧ done1 = true ∧ q = []⌝ ∗ ghostVar g.γAllPop .discard 1)))

public theorem qInv_open (g : ProdconsGhosts) (len nchunks : Nat) :
    QInv (Extra := Extra) g len nchunks ⊢
      iprop(∃ (head tail : Nat) (arr : Fin 8 → BitVec 64 × BitVec 64) (q : List Nat)
              (done0 done1 : Bool) (p0 p1 c0 c1 : Nat),
        ⌜head < 8 ∧ tail < 8 ∧ q.length ≤ 8 ∧ tail = (head + q.length) % 8 ∧
          RingQueueMatches len nchunks head arr q ∧
          p0 + p1 = c0 + c1 + q.length⌝ ∗
        ptsTo32 gQHeadAddr (.own 1) (BitVec.ofNat 32 head) ∗
        ptsTo32 gQTailAddr (.own 1) (BitVec.ofNat 32 tail) ∗
        ptsTo32 gQCountAddr (.own 1) (BitVec.ofNat 32 q.length) ∗
        ptsTo32 gProdDoneAddr (.own 1)
          (BitVec.ofNat 32 ((if done0 then 1 else 0) + (if done1 then 1 else 0))) ∗
        ptsToRing arr ∗
        sepBigMt (q.map (fun idx => setElem g.γRem idx)) ∗
        ghostHalf g.γPush0 p0 ∗ ghostHalf g.γPush1 p1 ∗
        ghostVar g.γPop0 (.own Qp.quarter) c0 ∗ ghostVar g.γPop1 (.own Qp.quarter) c1 ∗
        (if done0 then iprop(exclTok g.γPDone0 ∗ ⌜p0 = prodCount ⟨0, by omega⟩ nchunks⌝) else iprop(emp)) ∗
        (if done1 then iprop(exclTok g.γPDone1 ∗ ⌜p1 = prodCount ⟨1, by omega⟩ nchunks⌝) else iprop(emp)) ∗
        (ghostHalf g.γAllPop 0 ∨
         (⌜done0 = true ∧ done1 = true ∧ q = []⌝ ∗ ghostVar g.γAllPop .discard 1))) := by
  unfold QInv; exact .rfl

public theorem qInv_close (g : ProdconsGhosts) (len nchunks : Nat)
    {head tail : Nat} {arr : Fin 8 → BitVec 64 × BitVec 64} {q : List Nat}
    {done0 done1 : Bool} {p0 p1 c0 c1 : Nat}
    (hpure : head < 8 ∧ tail < 8 ∧ q.length ≤ 8 ∧ tail = (head + q.length) % 8 ∧
      RingQueueMatches len nchunks head arr q ∧ p0 + p1 = c0 + c1 + q.length) :
    iprop(ptsTo32 (Extra := Extra) gQHeadAddr (.own 1) (BitVec.ofNat 32 head) ∗
          ptsTo32 gQTailAddr (.own 1) (BitVec.ofNat 32 tail) ∗
          ptsTo32 gQCountAddr (.own 1) (BitVec.ofNat 32 q.length) ∗
          ptsTo32 gProdDoneAddr (.own 1)
            (BitVec.ofNat 32 ((if done0 then 1 else 0) + (if done1 then 1 else 0))) ∗
          ptsToRing arr ∗
          sepBigMt (q.map (fun idx => setElem g.γRem idx)) ∗
          ghostHalf g.γPush0 p0 ∗ ghostHalf g.γPush1 p1 ∗
          ghostVar g.γPop0 (.own Qp.quarter) c0 ∗ ghostVar g.γPop1 (.own Qp.quarter) c1 ∗
          (if done0 then iprop(exclTok g.γPDone0 ∗ ⌜p0 = prodCount ⟨0, by omega⟩ nchunks⌝) else iprop(emp)) ∗
          (if done1 then iprop(exclTok g.γPDone1 ∗ ⌜p1 = prodCount ⟨1, by omega⟩ nchunks⌝) else iprop(emp)) ∗
          (ghostHalf g.γAllPop 0 ∨
           (⌜done0 = true ∧ done1 = true ∧ q = []⌝ ∗ ghostVar g.γAllPop .discard 1))) ⊢
      QInv g len nchunks := by
  mt_start as ⟨a1, ⟨a2, ⟨a3, ⟨a4, ⟨a5, ⟨a6, ⟨a7, ⟨a8, ⟨a9, ⟨a10, ⟨a11, ⟨a12, a13⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  unfold QInv
  mt_exists head, tail, arr, q, done0, done1, p0, p1, c0, c1
  mt_splitl []; · mt_pure; exact hpure
  mt_frame

/-- Mutex invariant for `g_res_mu`. -/
public def ResInv (g : ProdconsGhosts) (dataBytes : List (BitVec 8)) : MtIPropFor Extra :=
  iprop(∃ (D : List Nat) (a0 a1 : Nat),
    ⌜D.Nodup ∧ (∀ x ∈ D, x < (dataBytes.length + 255) / 256) ∧ D.length = a0 + a1⌝ ∗
    setAuth g.γRem (fun idx => idx < (dataBytes.length + 255) / 256 ∧ idx ∉ D) ∗
    ghostVar g.γAcc0 (.own Qp.quarter) a0 ∗
    ghostVar g.γAcc1 (.own Qp.quarter) a1 ∗
    ((⌜D.length < (dataBytes.length + 255) / 256⌝ ∗
      ptsTo64 gTotChunksAddr (.own 1) (BitVec.ofNat 64 D.length) ∗
      ptsTo64 gTotBytesAddr  (.own 1) (BitVec.ofNat 64 (listBytesLen dataBytes D)) ∗
      ptsTo64 gTotSumAddr    (.own 1) (listBytesSum dataBytes D) ∗
      ptsTo64 gTotXorAddr    (.own 1) (listBytesXor dataBytes D)) ∨
     ⌜D.length = (dataBytes.length + 255) / 256⌝))

/-- WaitGroup postconditions for the 4 workers (`0, 1` producers; `2, 3` consumers). -/
public def WorkerPost (g : ProdconsGhosts) : Fin 4 → MtIPropFor Extra
  | ⟨0, _⟩ => iprop(emp)
  | ⟨1, _⟩ => iprop(emp)
  | ⟨2, _⟩ => iprop(∃ k : Nat, ghostHalf g.γPop0 k ∗ ghostHalf g.γAcc0 k ∗ ghostVar g.γAllPop .discard 1)
  | ⟨3, _⟩ => iprop(∃ k : Nat, ghostHalf g.γPop1 k ∗ ghostHalf g.γAcc1 k ∗ ghostVar g.γAllPop .discard 1)

omit [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR] in
public theorem workerPost_prod (g : ProdconsGhosts) (pid : Fin 2) :
    (iprop(emp) : MtIPropFor Extra) ⊢ WorkerPost g ⟨pid.val, by omega⟩ := by
  rcases pid with ⟨p, hp⟩
  have h01 : p = 0 ∨ p = 1 := by omega
  rcases h01 with rfl | rfl <;> (unfold WorkerPost; exact .rfl)

omit [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR] in
public theorem workerPost_cons (g : ProdconsGhosts) (cid : Fin 2) (k : Nat) :
    iprop(ghostHalf (Extra := Extra) (γPopOf g cid) k ∗ ghostHalf (γAccOf g cid) k ∗
          ghostVar g.γAllPop .discard 1) ⊢ WorkerPost g ⟨2 + cid.val, by omega⟩ := by
  rcases cid with ⟨c, hc⟩
  have h01 : c = 0 ∨ c = 1 := by omega
  rcases h01 with rfl | rfl
  · change iprop(ghostHalf g.γPop0 k ∗ ghostHalf g.γAcc0 k ∗ ghostVar g.γAllPop .discard 1) ⊢
      iprop(∃ k : Nat, ghostHalf g.γPop0 k ∗ ghostHalf g.γAcc0 k ∗ ghostVar g.γAllPop .discard 1)
    mt_start as ⟨h1, ⟨h2, h3⟩⟩; mt_exists k; mt_frame
  · change iprop(ghostHalf g.γPop1 k ∗ ghostHalf g.γAcc1 k ∗ ghostVar g.γAllPop .discard 1) ⊢
      iprop(∃ k : Nat, ghostHalf g.γPop1 k ∗ ghostHalf g.γAcc1 k ∗ ghostVar g.γAllPop .discard 1)
    mt_start as ⟨h1, ⟨h2, h3⟩⟩; mt_exists k; mt_frame

omit [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR] in
public theorem workerPost_cons_open (g : ProdconsGhosts) (cid : Fin 2) :
    WorkerPost (Extra := Extra) g ⟨2 + cid.val, by omega⟩ ⊢
      iprop(∃ k : Nat, ghostHalf (γPopOf g cid) k ∗ ghostHalf (γAccOf g cid) k ∗
            ghostVar g.γAllPop .discard 1) := by
  rcases cid with ⟨c, hc⟩
  have h01 : c = 0 ∨ c = 1 := by omega
  rcases h01 with rfl | rfl <;> (unfold WorkerPost; exact .rfl)

/-! ## 3. Ghost State Transition Lemmas -/

public theorem ringQueueMatches_push {len nchunks head idx : Nat}
    {arr : Fin 8 → BitVec 64 × BitVec 64} {q : List Nat}
    (hqlen : q.length < 8) (hidx : idx < nchunks)
    (hm : RingQueueMatches len nchunks head arr q) :
    RingQueueMatches len nchunks head
      (ringUpdate arr ⟨(head + q.length) % 8, by omega⟩
        (gDataAddr + BitVec.ofNat 64 (chunkOff idx), BitVec.ofNat 64 (chunkLen len idx)))
      (q ++ [idx]) := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < q.length
  · have hne : (⟨(head + j) % 8, by omega⟩ : Fin 8) ≠ ⟨(head + q.length) % 8, by omega⟩ := by
      intro heq; injection heq with hval; omega
    have hget : (q ++ [idx])[j] = q[j] := List.getElem_append_left hlt
    simp only [hget, ringUpdate_ne _ _ hne]
    exact hm j hlt
  · have hjeq : j = q.length := by omega
    subst hjeq
    have hget : (q ++ [idx])[q.length] = idx := by simp
    simp only [hget, ringUpdate_self]
    exact ⟨hidx, trivial⟩

public theorem ringQueueMatches_pop {len nchunks head idx : Nat}
    {arr : Fin 8 → BitVec 64 × BitVec 64} {q' : List Nat}
    (hhead : head < 8) (hm : RingQueueMatches len nchunks head arr (idx :: q')) :
    idx < nchunks ∧
    arr ⟨head, hhead⟩ = (gDataAddr + BitVec.ofNat 64 (chunkOff idx), BitVec.ofNat 64 (chunkLen len idx)) ∧
    RingQueueMatches len nchunks ((head + 1) % 8) arr q' := by
  have h0 := hm 0 (by simp)
  have hfin : (⟨(head + 0) % 8, by omega⟩ : Fin 8) = ⟨head, hhead⟩ := Fin.ext (by dsimp only; omega)
  refine ⟨h0.1, ?_, ?_⟩
  · rw [← hfin]; exact h0.2
  · intro j hj
    have hsucc := hm (j + 1) (by simp; omega)
    have hfin' : (⟨((head + 1) % 8 + j) % 8, by omega⟩ : Fin 8) =
        ⟨(head + (j + 1)) % 8, by omega⟩ := Fin.ext (by dsimp only; omega)
    exact ⟨hsucc.1, by rw [hfin']; exact hsucc.2⟩

/-- Allocate all ghost state, split chunk tokens across producers 0 & 1, allocate
    `inv nFin (FinalInv ...)`, and build initial `QInv` and `ResInv`. -/
public theorem prodcons_alloc_ghosts (dataBytes : List (BitVec 8))
    {arr : Fin 8 → BitVec 64 × BitVec 64} :
    let nchunks := (dataBytes.length + 255) / 256
    iprop(ptsTo32 (Extra := Extra) gQHeadAddr (.own 1) 0#32 ∗ ptsTo32 gQTailAddr (.own 1) 0#32 ∗
          ptsTo32 gQCountAddr (.own 1) 0#32 ∗ ptsTo32 gProdDoneAddr (.own 1) 0#32 ∗
          ptsToRing arr ∗
          ptsTo64 gTotChunksAddr (.own 1) 0#64 ∗ ptsTo64 gTotBytesAddr (.own 1) 0#64 ∗
          ptsTo64 gTotSumAddr (.own 1) 0#64 ∗ ptsTo64 gTotXorAddr (.own 1) 0#64) ⊢
      |={⊤, ⊤}=> iprop(∃ g : ProdconsGhosts,
        inv nFin.mask (FinalInv g dataBytes) ∗
        QInv g dataBytes.length nchunks ∗
        ResInv g dataBytes ∗
        (ghostHalf g.γPush0 0 ∗ exclTok g.γPDone0 ∗
          sepBigMt ((prodIndicesFrom nchunks 0).map (fun idx => setElem g.γRem idx))) ∗
        (ghostHalf g.γPush1 0 ∗ exclTok g.γPDone1 ∗
          sepBigMt ((prodIndicesFrom nchunks 1).map (fun idx => setElem g.γRem idx))) ∗
        (ghostHalf g.γPop0 0 ∗ ghostHalf g.γAcc0 0) ∗
        (ghostHalf g.γPop1 0 ∗ ghostHalf g.γAcc1 0)) := by
  intro nchunks
  mt_start as ⟨hqh, ⟨hqt, ⟨hqc, ⟨hpd, ⟨harr, ⟨htc, ⟨htb, ⟨hts, htx⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (fupd_alloc_cut (setAuth_alloc_range (Extra := Extra) ⊤ nchunks))
  mt_intro h; mt_cases h as ⟨%γRem, ⟨hremAuth, ⟨htok0, htok1⟩⟩⟩
  mt_apply (fupd_alloc_cut (ghostHalf_alloc_fupd (Extra := Extra) ⊤ 0))
  mt_intro h; mt_cases h as ⟨%γPush0, ⟨hp0A, hp0B⟩⟩
  mt_apply (fupd_alloc_cut (ghostHalf_alloc_fupd (Extra := Extra) ⊤ 0))
  mt_intro h; mt_cases h as ⟨%γPush1, ⟨hp1A, hp1B⟩⟩
  mt_apply (fupd_alloc_cut (exclTok_alloc_fupd (Extra := Extra) ⊤))
  mt_intro h; mt_cases h as ⟨%γPDone0, hpd0⟩
  mt_apply (fupd_alloc_cut (exclTok_alloc_fupd (Extra := Extra) ⊤))
  mt_intro h; mt_cases h as ⟨%γPDone1, hpd1⟩
  mt_apply (fupd_alloc_cut (ghostVar_alloc_fupd (Extra := Extra) ⊤ 0))
  mt_intro h; mt_cases h as ⟨%γPop0, hpop0⟩
  mt_apply (fupd_alloc_cut (ghostVar_alloc_fupd (Extra := Extra) ⊤ 0))
  mt_intro h; mt_cases h as ⟨%γPop1, hpop1⟩
  mt_apply (fupd_alloc_cut (ghostVar_alloc_fupd (Extra := Extra) ⊤ 0))
  mt_intro h; mt_cases h as ⟨%γAcc0, hacc0⟩
  mt_apply (fupd_alloc_cut (ghostVar_alloc_fupd (Extra := Extra) ⊤ 0))
  mt_intro h; mt_cases h as ⟨%γAcc1, hacc1⟩
  mt_apply (fupd_alloc_cut (ghostHalf_alloc_fupd (Extra := Extra) ⊤ 0))
  mt_intro h; mt_cases h as ⟨%γAllPop, ⟨hallA, hallB⟩⟩
  let g : ProdconsGhosts :=
    ⟨γRem, γPush0, γPush1, γPDone0, γPDone1, γPop0, γPop1, γAcc0, γAcc1, γAllPop⟩
  mt_apply (entails_cut (ghostVar_split_hqq (Extra := Extra) γPop0 0))
  mt_splitl [hpop0]; · mt_exact hpop0
  mt_intro ⟨hpop0C, ⟨hpop0Q, hpop0F⟩⟩
  mt_apply (entails_cut (ghostVar_split_hqq (Extra := Extra) γPop1 0))
  mt_splitl [hpop1]; · mt_exact hpop1
  mt_intro ⟨hpop1C, ⟨hpop1Q, hpop1F⟩⟩
  mt_apply (entails_cut (ghostVar_split_hqq (Extra := Extra) γAcc0 0))
  mt_splitl [hacc0]; · mt_exact hacc0
  mt_intro ⟨hacc0C, ⟨hacc0R, hacc0F⟩⟩
  mt_apply (entails_cut (ghostVar_split_hqq (Extra := Extra) γAcc1 0))
  mt_splitl [hacc1]; · mt_exact hacc1
  mt_intro ⟨hacc1C, ⟨hacc1R, hacc1F⟩⟩
  have hQ : iprop(ptsTo32 (Extra := Extra) gQHeadAddr (.own 1) 0#32 ∗
      ptsTo32 gQTailAddr (.own 1) 0#32 ∗ ptsTo32 gQCountAddr (.own 1) 0#32 ∗
      ptsTo32 gProdDoneAddr (.own 1) 0#32 ∗ ptsToRing arr ∗
      ghostHalf g.γPush0 0 ∗ ghostHalf g.γPush1 0 ∗
      ghostVar g.γPop0 (.own Qp.quarter) 0 ∗ ghostVar g.γPop1 (.own Qp.quarter) 0 ∗
      ghostHalf g.γAllPop 0) ⊢ QInv g dataBytes.length nchunks := by
    mt_start as ⟨x1, ⟨x2, ⟨x3, ⟨x4, ⟨x5, ⟨x6, ⟨x7, ⟨x8, ⟨x9, x10⟩⟩⟩⟩⟩⟩⟩⟩⟩
    unfold QInv
    mt_exists 0, 0, arr, ([] : List Nat), false, false, 0, 0, 0, 0
    mt_splitl []
    · mt_pure; exact ⟨by omega, by omega, by simp, by simp, fun j hj => by simp at hj, by simp⟩
    · simp only [List.length_nil, List.map_nil, sepBigMt_nil, Bool.false_eq_true, ↓reduceIte]
      mt_splitl [x1]; · mt_exact x1
      mt_splitl [x2]; · mt_exact x2
      mt_splitl [x3]; · mt_exact x3
      mt_splitl [x4]; · mt_exact x4
      mt_splitl [x5]; · mt_exact x5
      mt_splitl []; · mt_frame
      mt_splitl [x6]; · mt_exact x6
      mt_splitl [x7]; · mt_exact x7
      mt_splitl [x8]; · mt_exact x8
      mt_splitl [x9]; · mt_exact x9
      mt_splitl []; · mt_frame
      mt_splitl []; · mt_frame
      mt_apply mtOrL; mt_exact x10
  have hAuthConv : setAuth (Extra := Extra) γRem (fun idx => idx < nchunks) ⊢
      setAuth γRem (fun idx => idx < (dataBytes.length + 255) / 256 ∧ idx ∉ ([] : List Nat)) := by
    rw [setAuth_congr (Extra := Extra) (α := Nat) γRem
      (S2 := fun idx => idx < (dataBytes.length + 255) / 256 ∧ idx ∉ ([] : List Nat))
      (fun x => by simp [nchunks])]
  by_cases hnc : nchunks = 0
  · have hlen0 : dataBytes.length = 0 := by omega
    have hbs : dataBytes = [] := List.eq_nil_of_length_eq_zero hlen0
    have hsum0 : sumBytes dataBytes = 0#64 := by subst hbs; rfl
    have hxor0 : xorBytes dataBytes = 0#64 := by subst hbs; rfl
    have hnc0 : (dataBytes.length + 255) / 256 = 0 := hnc
    mt_apply (fupd_bupd_cut (ptsTo64_persist gTotChunksAddr (.own 1) 0#64))
    mt_splitl [htc]; · mt_exact htc
    mt_intro htcD
    mt_apply (fupd_bupd_cut (ptsTo64_persist gTotBytesAddr (.own 1) 0#64))
    mt_splitl [htb]; · mt_exact htb
    mt_intro htbD
    mt_apply (fupd_bupd_cut (ptsTo64_persist gTotSumAddr (.own 1) 0#64))
    mt_splitl [hts]; · mt_exact hts
    mt_intro htsD
    mt_apply (fupd_bupd_cut (ptsTo64_persist gTotXorAddr (.own 1) 0#64))
    mt_splitl [htx]; · mt_exact htx
    mt_intro htxD
    have hinv_alloc : iprop(ghostVar (Extra := Extra) g.γPop0 (.own Qp.quarter) 0 ∗
        ghostVar g.γPop1 (.own Qp.quarter) 0 ∗ ghostVar g.γAcc0 (.own Qp.quarter) 0 ∗
        ghostVar g.γAcc1 (.own Qp.quarter) 0 ∗ ghostHalf g.γAllPop 0 ∗
        ptsTo64 gTotChunksAddr .discard 0#64 ∗ ptsTo64 gTotBytesAddr .discard 0#64 ∗
        ptsTo64 gTotSumAddr .discard 0#64 ∗ ptsTo64 gTotXorAddr .discard 0#64) ⊢
        |={⊤, ⊤}=> inv nFin.mask (FinalInv g dataBytes) := by
      refine Entails.trans ?_ (inv_alloc_ns nFin ⊤ (FinalInv g dataBytes))
      refine Entails.trans ?_ BI.later_intro
      mt_start as ⟨p0, ⟨p1, ⟨a0, ⟨a1, ⟨ha, ⟨c1, ⟨c2, ⟨c3, c4⟩⟩⟩⟩⟩⟩⟩⟩
      unfold FinalInv TotalsFrozen
      rw [hnc0, hlen0, hsum0, hxor0]
      mt_exists 0, 0, 0, 0, false
      mt_splitl [p0]; · mt_exact p0
      mt_splitl [p1]; · mt_exact p1
      mt_splitl [a0]; · mt_exact a0
      mt_splitl [a1]; · mt_exact a1
      mt_splitl [ha]
      · mt_apply mtOrL; mt_splitl []; · mt_pure; rfl
        mt_exact ha
      · mt_apply mtOrR; mt_splitl []; · mt_pure; rfl
        mt_frame
    mt_apply (fupd_cut hinv_alloc)
    mt_splitl [hpop0F, hpop1F, hacc0F, hacc1F, hallB, htcD, htbD, htsD, htxD]; · mt_frame
    mt_intro #hInv
    mt_modintro; mt_exists g
    mt_splitl []; · mt_exact hInv
    mt_splitl [hqh, hqt, hqc, hpd, harr, hp0A, hp1A, hpop0Q, hpop1Q, hallA]
    · mt_apply hQ; mt_frame
    · mt_splitl [hremAuth, hacc0R, hacc1R]
      · unfold ResInv
        mt_exists ([] : List Nat), 0, 0
        mt_splitl []; · mt_pure; simp
        mt_splitl [hremAuth]; · mt_apply hAuthConv; mt_exact hremAuth
        mt_splitl [hacc0R]; · mt_exact hacc0R
        mt_splitl [hacc1R]; · mt_exact hacc1R
        mt_apply mtOrR; mt_pure; simp [hnc0]
      · mt_frame
  · have hpos : 0 < nchunks := by omega
    have hinv_alloc : iprop(ghostVar (Extra := Extra) g.γPop0 (.own Qp.quarter) 0 ∗
        ghostVar g.γPop1 (.own Qp.quarter) 0 ∗ ghostVar g.γAcc0 (.own Qp.quarter) 0 ∗
        ghostVar g.γAcc1 (.own Qp.quarter) 0 ∗ ghostHalf g.γAllPop 0) ⊢
        |={⊤, ⊤}=> inv nFin.mask (FinalInv g dataBytes) := by
      refine Entails.trans ?_ (inv_alloc_ns nFin ⊤ (FinalInv g dataBytes))
      refine Entails.trans ?_ BI.later_intro
      mt_start as ⟨p0, ⟨p1, ⟨a0, ⟨a1, ha⟩⟩⟩⟩
      unfold FinalInv
      mt_exists 0, 0, 0, 0, false
      mt_splitl [p0]; · mt_exact p0
      mt_splitl [p1]; · mt_exact p1
      mt_splitl [a0]; · mt_exact a0
      mt_splitl [a1]; · mt_exact a1
      mt_splitl [ha]
      · mt_apply mtOrL; mt_splitl []; · mt_pure; rfl
        mt_exact ha
      · mt_apply mtOrL; mt_pure; exact hpos
    mt_apply (fupd_cut hinv_alloc)
    mt_splitl [hpop0F, hpop1F, hacc0F, hacc1F, hallB]; · mt_frame
    mt_intro #hInv
    mt_modintro; mt_exists g
    mt_splitl []; · mt_exact hInv
    mt_splitl [hqh, hqt, hqc, hpd, harr, hp0A, hp1A, hpop0Q, hpop1Q, hallA]
    · mt_apply hQ; mt_frame
    · mt_splitl [hremAuth, hacc0R, hacc1R, htc, htb, hts, htx]
      · unfold ResInv
        mt_exists ([] : List Nat), 0, 0
        mt_splitl []; · mt_pure; simp
        mt_splitl [hremAuth]; · mt_apply hAuthConv; mt_exact hremAuth
        mt_splitl [hacc0R]; · mt_exact hacc0R
        mt_splitl [hacc1R]; · mt_exact hacc1R
        mt_apply mtOrL
        mt_splitl []; · mt_pure; exact hpos
        simp only [List.length_nil, listBytesLen, listBytesSum, listBytesXor]
        mt_frame
      · mt_frame

/-- Producer `pid` pushes chunk `idx` into `g_q`. -/
public theorem prod_push_ghost (g : ProdconsGhosts) (pid : Fin 2) (len nchunks idx k : Nat)
    {head tail : Nat} {arr : Fin 8 → BitVec 64 × BitVec 64} {q : List Nat}
    {done0 done1 : Bool} {p0 p1 c0 c1 : Nat}
    (hhead : head < 8) (htail : tail < 8) (hqlt : q.length < 8) (hteq : tail = (head + q.length) % 8)
    (hm : RingQueueMatches len nchunks head arr q) (hbal : p0 + p1 = c0 + c1 + q.length)
    (hidx : idx < nchunks) :
    iprop(ptsTo32 (Extra := Extra) gQHeadAddr (.own 1) (BitVec.ofNat 32 head) ∗
          ptsTo32 gQTailAddr (.own 1) (BitVec.ofNat 32 ((tail + 1) % 8)) ∗
          ptsTo32 gQCountAddr (.own 1) (BitVec.ofNat 32 (q.length + 1)) ∗
          ptsTo32 gProdDoneAddr (.own 1)
            (BitVec.ofNat 32 ((if done0 then 1 else 0) + (if done1 then 1 else 0))) ∗
          ptsToRing (ringUpdate arr ⟨tail, htail⟩
            (gDataAddr + BitVec.ofNat 64 (chunkOff idx), BitVec.ofNat 64 (chunkLen len idx))) ∗
          sepBigMt (q.map (fun i => setElem g.γRem i)) ∗ setElem g.γRem idx ∗
          ghostHalf g.γPush0 p0 ∗ ghostHalf g.γPush1 p1 ∗
          ghostVar g.γPop0 (.own Qp.quarter) c0 ∗ ghostVar g.γPop1 (.own Qp.quarter) c1 ∗
          (if done0 then iprop(exclTok g.γPDone0 ∗ ⌜p0 = prodCount ⟨0, by omega⟩ nchunks⌝) else iprop(emp)) ∗
          (if done1 then iprop(exclTok g.γPDone1 ∗ ⌜p1 = prodCount ⟨1, by omega⟩ nchunks⌝) else iprop(emp)) ∗
          (ghostHalf g.γAllPop 0 ∨
            (⌜done0 = true ∧ done1 = true ∧ q = []⌝ ∗ ghostVar g.γAllPop .discard 1)) ∗
          ghostHalf (γPushOf g pid) k ∗ exclTok (γPDoneOf g pid)) ⊢
      |==> iprop(QInv g len nchunks ∗ ghostHalf (γPushOf g pid) (k + 1) ∗ exclTok (γPDoneOf g pid)) := by
  have hqapp : iprop(sepBigMt (Extra := Extra) (q.map (fun i => setElem g.γRem i)) ∗ setElem g.γRem idx) ⊢
      sepBigMt ((q ++ [idx]).map (fun i => setElem g.γRem i)) := by
    rw [List.map_append, List.map_singleton]
    refine Entails.trans ?_ sepBigMt_append.mpr
    simp only [sepBigMt_cons, sepBigMt_nil]
    mt_start as ⟨a, b⟩; mt_frame
  have hfinTail : (⟨tail, htail⟩ : Fin 8) = ⟨(head + q.length) % 8, by omega⟩ := Fin.ext hteq
  have hm' := ringQueueMatches_push hqlt hidx hm
  rw [← hfinTail] at hm'
  rcases pid with ⟨p, hp⟩
  have h01 : p = 0 ∨ p = 1 := by omega
  rcases h01 with rfl | rfl
  · simp only [γPushOf, γPDoneOf, ↓reduceIte]
    cases done0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      mt_start as ⟨hqh, ⟨hqt, ⟨hqc, ⟨hpd, ⟨harr, ⟨hqs, ⟨hel, ⟨hp0, ⟨hp1, ⟨hc0, ⟨hc1,
        ⟨_, ⟨hd1, ⟨hall, ⟨hpk, htok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      mt_cases hall as (hall0 | hbot)
      · mt_apply (bupd_cut (ghostHalf_update_agree g.γPush0 p0 k (k + 1)))
        mt_splitl [hp0, hpk]; · mt_frame
        mt_intro ⟨%heq, ⟨hp0', hpk'⟩⟩
        mt_modintro
        mt_splitr [hpk', htok]
        · unfold QInv
          mt_exists head, (tail + 1) % 8,
            ringUpdate arr ⟨tail, htail⟩
              (gDataAddr + BitVec.ofNat 64 (chunkOff idx), BitVec.ofNat 64 (chunkLen len idx)),
            q ++ [idx], false, done1, k + 1, p1, c0, c1
          simp only [List.length_append, List.length_singleton, Bool.false_eq_true, ↓reduceIte]
          mt_splitl []
          · mt_pure; exact ⟨hhead, by omega, by omega, by omega, hm', by omega⟩
          · mt_splitl [hqh]; · mt_exact hqh
            mt_splitl [hqt]; · mt_exact hqt
            mt_splitl [hqc]; · mt_exact hqc
            mt_splitl [hpd]; · mt_exact hpd
            mt_splitl [harr]; · mt_exact harr
            mt_splitl [hqs, hel]; · mt_apply hqapp; mt_frame
            mt_splitl [hp0']; · mt_exact hp0'
            mt_splitl [hp1]; · mt_exact hp1
            mt_splitl [hc0]; · mt_exact hc0
            mt_splitl [hc1]; · mt_exact hc1
            mt_splitl []; · mt_frame
            mt_splitl [hd1]; · mt_exact hd1
            mt_apply mtOrL; mt_exact hall0
        · mt_frame
      · mt_cases hbot as ⟨%hf, _⟩; exact False.elim hf.1
    · simp only [↓reduceIte]
      mt_start as ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_,
        ⟨⟨htok', _⟩, ⟨_, ⟨_, ⟨_, htok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      mt_apply (entails_cut (exclTok_exclusive (Extra := Extra) g.γPDone0))
      mt_splitl [htok, htok']; · mt_frame
      mt_intro %hbot; exact False.elim hbot
  · simp only [γPushOf, γPDoneOf, Nat.one_ne_zero, ↓reduceIte]
    cases done1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      mt_start as ⟨hqh, ⟨hqt, ⟨hqc, ⟨hpd, ⟨harr, ⟨hqs, ⟨hel, ⟨hp0, ⟨hp1, ⟨hc0, ⟨hc1,
        ⟨hd0, ⟨_, ⟨hall, ⟨hpk, htok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      mt_cases hall as (hall0 | hbot)
      · mt_apply (bupd_cut (ghostHalf_update_agree g.γPush1 p1 k (k + 1)))
        mt_splitl [hp1, hpk]; · mt_frame
        mt_intro ⟨%heq, ⟨hp1', hpk'⟩⟩
        mt_modintro
        mt_splitr [hpk', htok]
        · unfold QInv
          mt_exists head, (tail + 1) % 8,
            ringUpdate arr ⟨tail, htail⟩
              (gDataAddr + BitVec.ofNat 64 (chunkOff idx), BitVec.ofNat 64 (chunkLen len idx)),
            q ++ [idx], done0, false, p0, k + 1, c0, c1
          simp only [List.length_append, List.length_singleton, Bool.false_eq_true, ↓reduceIte]
          mt_splitl []
          · mt_pure; exact ⟨hhead, by omega, by omega, by omega, hm', by omega⟩
          · mt_splitl [hqh]; · mt_exact hqh
            mt_splitl [hqt]; · mt_exact hqt
            mt_splitl [hqc]; · mt_exact hqc
            mt_splitl [hpd]; · mt_exact hpd
            mt_splitl [harr]; · mt_exact harr
            mt_splitl [hqs, hel]; · mt_apply hqapp; mt_frame
            mt_splitl [hp0]; · mt_exact hp0
            mt_splitl [hp1']; · mt_exact hp1'
            mt_splitl [hc0]; · mt_exact hc0
            mt_splitl [hc1]; · mt_exact hc1
            mt_splitl [hd0]; · mt_exact hd0
            mt_splitl []; · mt_frame
            mt_apply mtOrL; mt_exact hall0
        · mt_frame
      · mt_cases hbot as ⟨%hf, _⟩; exact False.elim hf.2.1
    · simp only [↓reduceIte]
      mt_start as ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_,
        ⟨_, ⟨⟨htok', _⟩, ⟨_, ⟨_, htok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      mt_apply (entails_cut (exclTok_exclusive (Extra := Extra) g.γPDone1))
      mt_splitl [htok, htok']; · mt_frame
      mt_intro %hbot; exact False.elim hbot

/-- Producer `pid` marks itself done (increments `g_prod_done` and transfers `exclTok (γPDoneOf g pid)`
    into `QInv`). -/
public theorem prod_finish_ghost (g : ProdconsGhosts) (pid : Fin 2) (len nchunks : Nat)
    {head tail : Nat} {arr : Fin 8 → BitVec 64 × BitVec 64} {q : List Nat}
    {done0 done1 : Bool} {p0 p1 c0 c1 : Nat}
    (hhead : head < 8) (htail : tail < 8) (hqle : q.length ≤ 8) (hteq : tail = (head + q.length) % 8)
    (hm : RingQueueMatches len nchunks head arr q) (hbal : p0 + p1 = c0 + c1 + q.length) :
    iprop(ptsTo32 (Extra := Extra) gQHeadAddr (.own 1) (BitVec.ofNat 32 head) ∗
          ptsTo32 gQTailAddr (.own 1) (BitVec.ofNat 32 tail) ∗
          ptsTo32 gQCountAddr (.own 1) (BitVec.ofNat 32 q.length) ∗
          ptsTo32 gProdDoneAddr (.own 1)
            (BitVec.ofNat 32 ((if done0 then 1 else 0) + (if done1 then 1 else 0)) + 1#32) ∗
          ptsToRing arr ∗
          sepBigMt (q.map (fun i => setElem g.γRem i)) ∗
          ghostHalf g.γPush0 p0 ∗ ghostHalf g.γPush1 p1 ∗
          ghostVar g.γPop0 (.own Qp.quarter) c0 ∗ ghostVar g.γPop1 (.own Qp.quarter) c1 ∗
          (if done0 then iprop(exclTok g.γPDone0 ∗ ⌜p0 = prodCount ⟨0, by omega⟩ nchunks⌝) else iprop(emp)) ∗
          (if done1 then iprop(exclTok g.γPDone1 ∗ ⌜p1 = prodCount ⟨1, by omega⟩ nchunks⌝) else iprop(emp)) ∗
          (ghostHalf g.γAllPop 0 ∨
            (⌜done0 = true ∧ done1 = true ∧ q = []⌝ ∗ ghostVar g.γAllPop .discard 1)) ∗
          ghostHalf (γPushOf g pid) (prodCount pid nchunks) ∗ exclTok (γPDoneOf g pid)) ⊢
      QInv g len nchunks := by
  rcases pid with ⟨p, hp⟩
  have h01 : p = 0 ∨ p = 1 := by omega
  rcases h01 with rfl | rfl
  · simp only [γPushOf, γPDoneOf, ↓reduceIte]
    cases done0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpdEq : BitVec.ofNat 32 (0 + if done1 = true then 1 else 0) + 1#32 =
          BitVec.ofNat 32 ((if true then 1 else 0) + (if done1 = true then 1 else 0)) := by
        cases done1 <;> decide
      rw [hpdEq]
      mt_start as ⟨hqh, ⟨hqt, ⟨hqc, ⟨hpd, ⟨harr, ⟨hqs, ⟨hp0, ⟨hp1, ⟨hc0, ⟨hc1,
        ⟨_, ⟨hd1, ⟨hall, ⟨hpk, htok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      mt_cases hall as (hall0 | hbot)
      · mt_apply (entails_cut (ghostHalf_agree_keep g.γPush0 (.own (Qp.half 1)) (.own (Qp.half 1))
            p0 (prodCount ⟨0, by omega⟩ nchunks)))
        mt_splitl [hp0, hpk]; · mt_frame
        mt_intro ⟨%heq, ⟨hp0', _⟩⟩
        unfold QInv
        mt_exists head, tail, arr, q, true, done1, p0, p1, c0, c1
        simp only [↓reduceIte]
        mt_splitl []; · mt_pure; exact ⟨hhead, htail, hqle, hteq, hm, hbal⟩
        mt_splitl [hqh]; · mt_exact hqh
        mt_splitl [hqt]; · mt_exact hqt
        mt_splitl [hqc]; · mt_exact hqc
        mt_splitl [hpd]; · mt_exact hpd
        mt_splitl [harr]; · mt_exact harr
        mt_splitl [hqs]; · mt_exact hqs
        mt_splitl [hp0']; · mt_exact hp0'
        mt_splitl [hp1]; · mt_exact hp1
        mt_splitl [hc0]; · mt_exact hc0
        mt_splitl [hc1]; · mt_exact hc1
        mt_splitl [htok]
        · mt_splitl [htok]; · mt_exact htok
          mt_pure; exact heq
        · mt_splitl [hd1]; · mt_exact hd1
          mt_apply mtOrL; mt_exact hall0
      · mt_cases hbot as ⟨%hf, _⟩; exact False.elim hf.1
    · simp only [↓reduceIte]
      mt_start as ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_,
        ⟨⟨htok', _⟩, ⟨_, ⟨_, ⟨_, htok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      mt_apply (entails_cut (exclTok_exclusive (Extra := Extra) g.γPDone0))
      mt_splitl [htok, htok']; · mt_frame
      mt_intro %hbot; exact False.elim hbot
  · simp only [γPushOf, γPDoneOf, Nat.one_ne_zero, ↓reduceIte]
    cases done1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpdEq : BitVec.ofNat 32 ((if done0 = true then 1 else 0) + 0) + 1#32 =
          BitVec.ofNat 32 ((if done0 = true then 1 else 0) + (if true then 1 else 0)) := by
        cases done0 <;> decide
      rw [hpdEq]
      mt_start as ⟨hqh, ⟨hqt, ⟨hqc, ⟨hpd, ⟨harr, ⟨hqs, ⟨hp0, ⟨hp1, ⟨hc0, ⟨hc1,
        ⟨hd0, ⟨_, ⟨hall, ⟨hpk, htok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      mt_cases hall as (hall0 | hbot)
      · mt_apply (entails_cut (ghostHalf_agree_keep g.γPush1 (.own (Qp.half 1)) (.own (Qp.half 1))
            p1 (prodCount ⟨1, by omega⟩ nchunks)))
        mt_splitl [hp1, hpk]; · mt_frame
        mt_intro ⟨%heq, ⟨hp1', _⟩⟩
        unfold QInv
        mt_exists head, tail, arr, q, done0, true, p0, p1, c0, c1
        simp only [↓reduceIte]
        mt_splitl []; · mt_pure; exact ⟨hhead, htail, hqle, hteq, hm, hbal⟩
        mt_splitl [hqh]; · mt_exact hqh
        mt_splitl [hqt]; · mt_exact hqt
        mt_splitl [hqc]; · mt_exact hqc
        mt_splitl [hpd]; · mt_exact hpd
        mt_splitl [harr]; · mt_exact harr
        mt_splitl [hqs]; · mt_exact hqs
        mt_splitl [hp0]; · mt_exact hp0
        mt_splitl [hp1']; · mt_exact hp1'
        mt_splitl [hc0]; · mt_exact hc0
        mt_splitl [hc1]; · mt_exact hc1
        mt_splitl [hd0]; · mt_exact hd0
        mt_splitl [htok]
        · mt_splitl [htok]; · mt_exact htok
          mt_pure; exact heq
        · mt_apply mtOrL; mt_exact hall0
      · mt_cases hbot as ⟨%hf, _⟩; exact False.elim hf.2.1
    · simp only [↓reduceIte]
      mt_start as ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_,
        ⟨_, ⟨⟨htok', _⟩, ⟨_, ⟨_, htok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      mt_apply (entails_cut (exclTok_exclusive (Extra := Extra) g.γPDone1))
      mt_splitl [htok, htok']; · mt_frame
      mt_intro %hbot; exact False.elim hbot

/-- Consumer `cid` pops head `idx` from non-empty `q = idx :: q'`. -/
public theorem cons_pop_ghost (g : ProdconsGhosts) (dataBytes : List (BitVec 8))
    (cid : Fin 2) (k idx : Nat)
    {head tail : Nat} {arr : Fin 8 → BitVec 64 × BitVec 64} {q' : List Nat}
    {done0 done1 : Bool} {p0 p1 c0 c1 : Nat}
    (hhead : head < 8) (htail : tail < 8) (hqle : (idx :: q').length ≤ 8)
    (hteq : tail = (head + (idx :: q').length) % 8)
    (hm : RingQueueMatches dataBytes.length ((dataBytes.length + 255) / 256) head arr (idx :: q'))
    (hbal : p0 + p1 = c0 + c1 + (idx :: q').length) :
    let nchunks := (dataBytes.length + 255) / 256
    iprop(inv nFin.mask (FinalInv (Extra := Extra) g dataBytes) ∗
          ptsTo32 gQHeadAddr (.own 1) (BitVec.ofNat 32 ((head + 1) % 8)) ∗
          ptsTo32 gQTailAddr (.own 1) (BitVec.ofNat 32 tail) ∗
          ptsTo32 gQCountAddr (.own 1) (BitVec.ofNat 32 q'.length) ∗
          ptsTo32 gProdDoneAddr (.own 1)
            (BitVec.ofNat 32 ((if done0 then 1 else 0) + (if done1 then 1 else 0))) ∗
          ptsToRing arr ∗
          sepBigMt ((idx :: q').map (fun i => setElem g.γRem i)) ∗
          ghostHalf g.γPush0 p0 ∗ ghostHalf g.γPush1 p1 ∗
          ghostVar g.γPop0 (.own Qp.quarter) c0 ∗ ghostVar g.γPop1 (.own Qp.quarter) c1 ∗
          (if done0 then iprop(exclTok g.γPDone0 ∗ ⌜p0 = prodCount ⟨0, by omega⟩ nchunks⌝) else iprop(emp)) ∗
          (if done1 then iprop(exclTok g.γPDone1 ∗ ⌜p1 = prodCount ⟨1, by omega⟩ nchunks⌝) else iprop(emp)) ∗
          (ghostHalf g.γAllPop 0 ∨
            (⌜done0 = true ∧ done1 = true ∧ idx :: q' = []⌝ ∗ ghostVar g.γAllPop .discard 1)) ∗
          ghostHalf (γPopOf g cid) k) ⊢
      |={⊤, ⊤}=> iprop(QInv g dataBytes.length nchunks ∗
        ghostHalf (γPopOf g cid) (k + 1) ∗ setElem g.γRem idx) := by
  intro nchunks
  have hpop := ringQueueMatches_pop hhead hm
  have htail' : tail = ((head + 1) % 8 + q'.length) % 8 := by
    simp only [List.length_cons] at hteq; omega
  simp only [List.map_cons, sepBigMt_cons]
  rcases cid with ⟨c, hc⟩
  have h01 : c = 0 ∨ c = 1 := by omega
  rcases h01 with rfl | rfl
  · simp only [γPopOf, ↓reduceIte]
    mt_start as ⟨#hInv, ⟨hqh, ⟨hqt, ⟨hqc, ⟨hpd, ⟨harr, ⟨⟨hel, hqs'⟩, ⟨hp0, ⟨hp1, ⟨hc0, ⟨hc1,
      ⟨hd0, ⟨hd1, ⟨hall, hck⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_cases hall as (hall0 | hbot)
    · mt_inv hInv as hF, hClose
      mt_apply (entails_cut (finalInv_open g dataBytes))
      mt_splitl [hF]; · mt_exact hF
      mt_intro hF
      mt_cases hF as ⟨%fp0, hF⟩; mt_cases hF as ⟨%fp1, hF⟩
      mt_cases hF as ⟨%fa0, hF⟩; mt_cases hF as ⟨%fa1, hF⟩
      mt_cases hF as ⟨%allP, ⟨hfp0, ⟨hfp1, ⟨hfa0, ⟨hfa1, ⟨hallF, htotF⟩⟩⟩⟩⟩⟩
      mt_cases hallF as (hallF0 | hallF1)
      · mt_apply (fupd_bupd_cut (ghostVar_update_3 g.γPop0 k c0 fp0 (k + 1)))
        mt_splitl [hck, hc0, hfp0]; · mt_frame
        mt_intro ⟨%heqs, ⟨hck', ⟨hc0', hfp0'⟩⟩⟩
        have hClose' : iprop(ghostVar (Extra := Extra) g.γPop0 (.own Qp.quarter) (k + 1) ∗
            ghostVar g.γPop1 (.own Qp.quarter) fp1 ∗
            ghostVar g.γAcc0 (.own Qp.quarter) fa0 ∗
            ghostVar g.γAcc1 (.own Qp.quarter) fa1 ∗
            (⌜allP = false⌝ ∗ ghostHalf g.γAllPop 0) ∗
            (⌜fa0 + fa1 < nchunks⌝ ∨ ⌜fa0 + fa1 = nchunks⌝ ∗ TotalsFrozen dataBytes)) ⊢
            FinalInv g dataBytes := by
          mt_start as ⟨a1, ⟨a2, ⟨a3, ⟨a4, ⟨a5, a6⟩⟩⟩⟩⟩
          unfold FinalInv
          mt_exists k + 1, fp1, fa0, fa1, allP
          mt_splitl [a1]; · mt_exact a1
          mt_splitl [a2]; · mt_exact a2
          mt_splitl [a3]; · mt_exact a3
          mt_splitl [a4]; · mt_exact a4
          mt_splitl [a5]; · mt_apply mtOrL; mt_exact a5
          mt_exact a6
        mt_apply (entails_cut hClose')
        mt_splitl [hfp0', hfp1, hfa0, hfa1, hallF0, htotF]; · mt_frame
        mt_intro hFinNew
        mt_specialize hClose with hFinNew
        mt_mod hClose as hClosed
        mt_modintro
        mt_splitr [hck', hel]
        · unfold QInv
          mt_exists (head + 1) % 8, tail, arr, q', done0, done1, p0, p1, k + 1, c1
          mt_splitl []
          · mt_pure
            simp only [List.length_cons] at hqle hbal
            exact ⟨by omega, htail, by omega, htail', hpop.2.2, by omega⟩
          · mt_splitl [hqh]; · mt_exact hqh
            mt_splitl [hqt]; · mt_exact hqt
            mt_splitl [hqc]; · mt_exact hqc
            mt_splitl [hpd]; · mt_exact hpd
            mt_splitl [harr]; · mt_exact harr
            mt_splitl [hqs']; · mt_exact hqs'
            mt_splitl [hp0]; · mt_exact hp0
            mt_splitl [hp1]; · mt_exact hp1
            mt_splitl [hc0']; · mt_exact hc0'
            mt_splitl [hc1]; · mt_exact hc1
            mt_splitl [hd0]; · mt_exact hd0
            mt_splitl [hd1]; · mt_exact hd1
            mt_apply mtOrL; mt_exact hall0
        · mt_frame
      · mt_cases hallF1 as ⟨_, hallD⟩
        mt_apply (entails_cut (ghostVar_agree (Extra := Extra) g.γAllPop (.own (Qp.half 1)) .discard 0 1))
        mt_splitl [hall0, hallD]; · mt_frame
        mt_intro %hbot; exact False.elim (by omega)
    · mt_cases hbot as ⟨%hf, _⟩; cases hf.2.2
  · simp only [γPopOf, Nat.one_ne_zero, ↓reduceIte]
    mt_start as ⟨#hInv, ⟨hqh, ⟨hqt, ⟨hqc, ⟨hpd, ⟨harr, ⟨⟨hel, hqs'⟩, ⟨hp0, ⟨hp1, ⟨hc0, ⟨hc1,
      ⟨hd0, ⟨hd1, ⟨hall, hck⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_cases hall as (hall0 | hbot)
    · mt_inv hInv as hF, hClose
      mt_apply (entails_cut (finalInv_open g dataBytes))
      mt_splitl [hF]; · mt_exact hF
      mt_intro hF
      mt_cases hF as ⟨%fp0, hF⟩; mt_cases hF as ⟨%fp1, hF⟩
      mt_cases hF as ⟨%fa0, hF⟩; mt_cases hF as ⟨%fa1, hF⟩
      mt_cases hF as ⟨%allP, ⟨hfp0, ⟨hfp1, ⟨hfa0, ⟨hfa1, ⟨hallF, htotF⟩⟩⟩⟩⟩⟩
      mt_cases hallF as (hallF0 | hallF1)
      · mt_apply (fupd_bupd_cut (ghostVar_update_3 g.γPop1 k c1 fp1 (k + 1)))
        mt_splitl [hck, hc1, hfp1]; · mt_frame
        mt_intro ⟨%heqs, ⟨hck', ⟨hc1', hfp1'⟩⟩⟩
        have hClose' : iprop(ghostVar (Extra := Extra) g.γPop0 (.own Qp.quarter) fp0 ∗
            ghostVar g.γPop1 (.own Qp.quarter) (k + 1) ∗
            ghostVar g.γAcc0 (.own Qp.quarter) fa0 ∗
            ghostVar g.γAcc1 (.own Qp.quarter) fa1 ∗
            (⌜allP = false⌝ ∗ ghostHalf g.γAllPop 0) ∗
            (⌜fa0 + fa1 < nchunks⌝ ∨ ⌜fa0 + fa1 = nchunks⌝ ∗ TotalsFrozen dataBytes)) ⊢
            FinalInv g dataBytes := by
          mt_start as ⟨a1, ⟨a2, ⟨a3, ⟨a4, ⟨a5, a6⟩⟩⟩⟩⟩
          unfold FinalInv
          mt_exists fp0, k + 1, fa0, fa1, allP
          mt_splitl [a1]; · mt_exact a1
          mt_splitl [a2]; · mt_exact a2
          mt_splitl [a3]; · mt_exact a3
          mt_splitl [a4]; · mt_exact a4
          mt_splitl [a5]; · mt_apply mtOrL; mt_exact a5
          mt_exact a6
        mt_apply (entails_cut hClose')
        mt_splitl [hfp0, hfp1', hfa0, hfa1, hallF0, htotF]; · mt_frame
        mt_intro hFinNew
        mt_specialize hClose with hFinNew
        mt_mod hClose as hClosed
        mt_modintro
        mt_splitr [hck', hel]
        · unfold QInv
          mt_exists (head + 1) % 8, tail, arr, q', done0, done1, p0, p1, c0, k + 1
          mt_splitl []
          · mt_pure
            simp only [List.length_cons] at hqle hbal
            exact ⟨by omega, htail, by omega, htail', hpop.2.2, by omega⟩
          · mt_splitl [hqh]; · mt_exact hqh
            mt_splitl [hqt]; · mt_exact hqt
            mt_splitl [hqc]; · mt_exact hqc
            mt_splitl [hpd]; · mt_exact hpd
            mt_splitl [harr]; · mt_exact harr
            mt_splitl [hqs']; · mt_exact hqs'
            mt_splitl [hp0]; · mt_exact hp0
            mt_splitl [hp1]; · mt_exact hp1
            mt_splitl [hc0]; · mt_exact hc0
            mt_splitl [hc1']; · mt_exact hc1'
            mt_splitl [hd0]; · mt_exact hd0
            mt_splitl [hd1]; · mt_exact hd1
            mt_apply mtOrL; mt_exact hall0
        · mt_frame
      · mt_cases hallF1 as ⟨_, hallD⟩
        mt_apply (entails_cut (ghostVar_agree (Extra := Extra) g.γAllPop (.own (Qp.half 1)) .discard 0 1))
        mt_splitl [hall0, hallD]; · mt_frame
        mt_intro %hbot; exact False.elim (by omega)
    · mt_cases hbot as ⟨%hf, _⟩; cases hf.2.2

/-- Consumer observes `g_q_count = 0` and `g_prod_done ≥ 2` inside `g_q_mu`, certifying
    `ghostVar g.γAllPop .discard 1` and updating `FinalInv` to `allPopped = true`. -/
public theorem cons_done_ghost (g : ProdconsGhosts) (dataBytes : List (BitVec 8))
    {head tail : Nat} {arr : Fin 8 → BitVec 64 × BitVec 64} {q : List Nat}
    {done0 done1 : Bool} {p0 p1 c0 c1 : Nat}
    (hhead : head < 8) (htail : tail < 8) (hq0 : q.length = 0)
    (hteq : tail = (head + q.length) % 8)
    (hm : RingQueueMatches dataBytes.length ((dataBytes.length + 255) / 256) head arr q)
    (hbal : p0 + p1 = c0 + c1 + q.length)
    (hdone : (if done0 then 1 else 0) + (if done1 then 1 else 0) ≥ 2) :
    let nchunks := (dataBytes.length + 255) / 256
    iprop(inv nFin.mask (FinalInv (Extra := Extra) g dataBytes) ∗
          ptsTo32 gQHeadAddr (.own 1) (BitVec.ofNat 32 head) ∗
          ptsTo32 gQTailAddr (.own 1) (BitVec.ofNat 32 tail) ∗
          ptsTo32 gQCountAddr (.own 1) (BitVec.ofNat 32 q.length) ∗
          ptsTo32 gProdDoneAddr (.own 1)
            (BitVec.ofNat 32 ((if done0 then 1 else 0) + (if done1 then 1 else 0))) ∗
          ptsToRing arr ∗
          sepBigMt (q.map (fun i => setElem g.γRem i)) ∗
          ghostHalf g.γPush0 p0 ∗ ghostHalf g.γPush1 p1 ∗
          ghostVar g.γPop0 (.own Qp.quarter) c0 ∗ ghostVar g.γPop1 (.own Qp.quarter) c1 ∗
          (if done0 then iprop(exclTok g.γPDone0 ∗ ⌜p0 = prodCount ⟨0, by omega⟩ nchunks⌝) else iprop(emp)) ∗
          (if done1 then iprop(exclTok g.γPDone1 ∗ ⌜p1 = prodCount ⟨1, by omega⟩ nchunks⌝) else iprop(emp)) ∗
          (ghostHalf g.γAllPop 0 ∨
            (⌜done0 = true ∧ done1 = true ∧ q = []⌝ ∗ ghostVar g.γAllPop .discard 1))) ⊢
      |={⊤, ⊤}=> iprop(QInv g dataBytes.length nchunks ∗ ghostVar g.γAllPop .discard 1) := by
  intro nchunks
  have hqnil : q = [] := List.eq_nil_of_length_eq_zero hq0
  subst hqnil
  have hd0t : done0 = true := by cases done0 <;> cases done1 <;> simp at hdone ⊢
  have hd1t : done1 = true := by cases done0 <;> cases done1 <;> simp at hdone ⊢
  subst hd0t hd1t
  simp only [↓reduceIte]
  mt_start as ⟨#hInv, ⟨hqh, ⟨hqt, ⟨hqc, ⟨hpd, ⟨harr, ⟨hqs, ⟨hp0, ⟨hp1, ⟨hc0, ⟨hc1,
    ⟨⟨htok0, %hp0eq⟩, ⟨⟨htok1, %hp1eq⟩, hall⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hcSum : c0 + c1 = nchunks := by
    have hps := prodCount_sum nchunks
    simp only [List.length_nil, Nat.add_zero] at hbal
    omega
  mt_cases hall as (hall0 | hall1)
  · mt_inv hInv as hF, hClose
    mt_apply (entails_cut (finalInv_open g dataBytes))
    mt_splitl [hF]; · mt_exact hF
    mt_intro hF
    mt_cases hF as ⟨%fp0, hF⟩; mt_cases hF as ⟨%fp1, hF⟩
    mt_cases hF as ⟨%fa0, hF⟩; mt_cases hF as ⟨%fa1, hF⟩
    mt_cases hF as ⟨%allP, ⟨hfp0, ⟨hfp1, ⟨hfa0, ⟨hfa1, ⟨hallF, htotF⟩⟩⟩⟩⟩⟩
    mt_cases hallF as (hallF0 | hallF1)
    · mt_cases hallF0 as ⟨_, hallB⟩
      mt_apply (entails_cut (ghostHalf_agree_keep g.γPop0 (.own Qp.quarter) (.own Qp.quarter) c0 fp0))
      mt_splitl [hc0, hfp0]; · mt_frame
      mt_intro ⟨%heq0, ⟨hc0', hfp0'⟩⟩
      mt_apply (entails_cut (ghostHalf_agree_keep g.γPop1 (.own Qp.quarter) (.own Qp.quarter) c1 fp1))
      mt_splitl [hc1, hfp1]; · mt_frame
      mt_intro ⟨%heq1, ⟨hc1', hfp1'⟩⟩
      mt_apply (fupd_bupd_cut ((ghostHalf_combine (Extra := Extra) g.γAllPop 0).trans (ghostVar_update g.γAllPop 0 1)))
      mt_splitl [hall0, hallB]; · mt_frame
      mt_intro hall1Own
      mt_apply (fupd_bupd_cut (ghostVar_persist (Extra := Extra) g.γAllPop (.own 1) 1))
      mt_splitl [hall1Own]; · mt_exact hall1Own
      mt_intro #hallD
      have hClose' : iprop(ghostVar (Extra := Extra) g.γPop0 (.own Qp.quarter) fp0 ∗
          ghostVar g.γPop1 (.own Qp.quarter) fp1 ∗
          ghostVar g.γAcc0 (.own Qp.quarter) fa0 ∗
          ghostVar g.γAcc1 (.own Qp.quarter) fa1 ∗
          ghostVar g.γAllPop .discard 1 ∗
          (⌜fa0 + fa1 < nchunks⌝ ∨ ⌜fa0 + fa1 = nchunks⌝ ∗ TotalsFrozen dataBytes)) ⊢
          FinalInv g dataBytes := by
        mt_start as ⟨a1, ⟨a2, ⟨a3, ⟨a4, ⟨a5, a6⟩⟩⟩⟩⟩
        unfold FinalInv
        mt_exists fp0, fp1, fa0, fa1, true
        mt_splitl [a1]; · mt_exact a1
        mt_splitl [a2]; · mt_exact a2
        mt_splitl [a3]; · mt_exact a3
        mt_splitl [a4]; · mt_exact a4
        mt_splitl [a5]
        · mt_apply mtOrR; mt_splitl []; · mt_pure; exact ⟨rfl, by omega⟩
          mt_exact a5
        · mt_exact a6
      mt_apply (entails_cut hClose')
      mt_splitl [hfp0', hfp1', hfa0, hfa1, htotF]
      · mt_splitl [hfp0']; · mt_exact hfp0'
        mt_splitl [hfp1']; · mt_exact hfp1'
        mt_splitl [hfa0]; · mt_exact hfa0
        mt_splitl [hfa1]; · mt_exact hfa1
        mt_splitl []; · mt_exact hallD
        mt_exact htotF
      mt_intro hFinNew
      mt_specialize hClose with hFinNew
      mt_mod hClose as hClosed
      mt_modintro
      mt_splitr []
      · unfold QInv
        mt_exists head, tail, arr, ([] : List Nat), true, true, p0, p1, c0, c1
        simp only [↓reduceIte]
        mt_splitl []; · mt_pure; exact ⟨hhead, htail, by omega, hteq, hm, hbal⟩
        mt_splitl [hqh]; · mt_exact hqh
        mt_splitl [hqt]; · mt_exact hqt
        mt_splitl [hqc]; · mt_exact hqc
        mt_splitl [hpd]; · mt_exact hpd
        mt_splitl [harr]; · mt_exact harr
        mt_splitl [hqs]; · mt_exact hqs
        mt_splitl [hp0]; · mt_exact hp0
        mt_splitl [hp1]; · mt_exact hp1
        mt_splitl [hc0']; · mt_exact hc0'
        mt_splitl [hc1']; · mt_exact hc1'
        mt_splitl [htok0]; · mt_splitl [htok0]; · mt_exact htok0
                             mt_pure; exact hp0eq
        mt_splitl [htok1]; · mt_splitl [htok1]; · mt_exact htok1
                             mt_pure; exact hp1eq
        mt_apply mtOrR; mt_splitl []; · mt_pure; exact ⟨trivial, trivial, trivial⟩
        mt_exact hallD
      · mt_exact hallD
    · mt_cases hallF1 as ⟨_, hallD⟩
      mt_apply (entails_cut (ghostVar_agree (Extra := Extra) g.γAllPop (.own (Qp.half 1)) .discard 0 1))
      mt_splitl [hall0, hallD]; · mt_frame
      mt_intro %hbot; exact False.elim (by omega)
  · mt_cases hall1 as ⟨_, #hallD⟩
    mt_modintro
    mt_splitr []
    · unfold QInv
      mt_exists head, tail, arr, ([] : List Nat), true, true, p0, p1, c0, c1
      simp only [↓reduceIte]
      mt_splitl []; · mt_pure; exact ⟨hhead, htail, by omega, hteq, hm, hbal⟩
      mt_splitl [hqh]; · mt_exact hqh
      mt_splitl [hqt]; · mt_exact hqt
      mt_splitl [hqc]; · mt_exact hqc
      mt_splitl [hpd]; · mt_exact hpd
      mt_splitl [harr]; · mt_exact harr
      mt_splitl [hqs]; · mt_exact hqs
      mt_splitl [hp0]; · mt_exact hp0
      mt_splitl [hp1]; · mt_exact hp1
      mt_splitl [hc0]; · mt_exact hc0
      mt_splitl [hc1]; · mt_exact hc1
      mt_splitl [htok0]; · mt_splitl [htok0]; · mt_exact htok0
                           mt_pure; exact hp0eq
      mt_splitl [htok1]; · mt_splitl [htok1]; · mt_exact htok1
                           mt_pure; exact hp1eq
      mt_apply mtOrR; mt_splitl []; · mt_pure; exact ⟨trivial, trivial, trivial⟩
      mt_exact hallD
    · mt_exact hallD

omit [InConstG Extra ExclTokUR] in
/-- Consumer opens `ResInv` with its exclusive chunk token `setElem g.γRem idx`. -/
public theorem resInv_open_for_accum (g : ProdconsGhosts) (dataBytes : List (BitVec 8)) (idx : Nat) :
    let nchunks := (dataBytes.length + 255) / 256
    iprop(ResInv (Extra := Extra) g dataBytes ∗ setElem g.γRem idx) ⊢
      iprop(∃ (D : List Nat) (a0 a1 : Nat),
        ⌜D.Nodup ∧ (∀ x ∈ D, x < nchunks) ∧ D.length = a0 + a1 ∧
          idx < nchunks ∧ idx ∉ D ∧ D.length < nchunks⌝ ∗
        setAuth g.γRem (fun i => i < nchunks ∧ i ∉ D) ∗
        setElem g.γRem idx ∗
        ghostVar g.γAcc0 (.own Qp.quarter) a0 ∗
        ghostVar g.γAcc1 (.own Qp.quarter) a1 ∗
        ptsTo64 gTotChunksAddr (.own 1) (BitVec.ofNat 64 D.length) ∗
        ptsTo64 gTotBytesAddr  (.own 1) (BitVec.ofNat 64 (listBytesLen dataBytes D)) ∗
        ptsTo64 gTotSumAddr    (.own 1) (listBytesSum dataBytes D) ∗
        ptsTo64 gTotXorAddr    (.own 1) (listBytesXor dataBytes D)) := by
  intro nchunks
  unfold ResInv
  mt_start as ⟨hR, hel⟩
  mt_cases hR as ⟨%D, hR⟩; mt_cases hR as ⟨%a0, hR⟩; mt_cases hR as ⟨%a1, hR⟩
  mt_cases hR as ⟨%hpure, ⟨hauth, ⟨ha0, ⟨ha1, hdisj⟩⟩⟩⟩
  mt_apply (entails_cut (setAuth_elem_mem_keep g.γRem (fun i => i < nchunks ∧ i ∉ D) idx))
  mt_splitl [hauth, hel]; · mt_frame
  mt_intro ⟨%hmem, ⟨hauth', hel'⟩⟩
  have hlt : D.length < nchunks := nodup_lt_length_lt_of_not_mem hpure.1 hpure.2.1 hmem.1 hmem.2
  mt_cases hdisj as (hmut | hdone)
  · mt_cases hmut as ⟨_, ⟨htc, ⟨htb, ⟨hts, htx⟩⟩⟩⟩
    mt_exists D, a0, a1
    mt_splitl []
    · mt_pure; exact ⟨hpure.1, hpure.2.1, hpure.2.2, hmem.1, hmem.2, hlt⟩
    · mt_frame
  · mt_cases hdone as %heq; exact False.elim (by omega)

omit [InConstG Extra ExclTokUR] in
/-- Consumer closes `ResInv` after updating `g_tot_*` for chunk `idx`. -/
public theorem resInv_close_after_accum (g : ProdconsGhosts) (dataBytes : List (BitVec 8))
    (cid : Fin 2) (k idx : Nat) {D : List Nat} {a0 a1 : Nat}
    (hnd : D.Nodup) (hltAll : ∀ x ∈ D, x < (dataBytes.length + 255) / 256)
    (hlen : D.length = a0 + a1) (hidx : idx < (dataBytes.length + 255) / 256)
    (hnot : idx ∉ D) (hdlt : D.length < (dataBytes.length + 255) / 256) :
    let nchunks := (dataBytes.length + 255) / 256
    iprop(inv nFin.mask (FinalInv (Extra := Extra) g dataBytes) ∗
          setAuth g.γRem (fun i => i < nchunks ∧ i ∉ D) ∗
          setElem g.γRem idx ∗
          ghostVar g.γAcc0 (.own Qp.quarter) a0 ∗
          ghostVar g.γAcc1 (.own Qp.quarter) a1 ∗
          ptsTo64 gTotChunksAddr (.own 1) (BitVec.ofNat 64 D.length + 1#64) ∗
          ptsTo64 gTotBytesAddr  (.own 1)
            (BitVec.ofNat 64 (listBytesLen dataBytes D) + BitVec.ofNat 64 (chunkLen dataBytes.length idx)) ∗
          ptsTo64 gTotSumAddr    (.own 1) (listBytesSum dataBytes D + sumBytes (chunkSlice dataBytes idx)) ∗
          ptsTo64 gTotXorAddr    (.own 1) (listBytesXor dataBytes D ^^^ xorBytes (chunkSlice dataBytes idx)) ∗
          ghostHalf (γAccOf g cid) k) ⊢
      |={⊤, ⊤}=> iprop(ResInv g dataBytes ∗ ghostHalf (γAccOf g cid) (k + 1)) := by
  intro nchunks
  have hnd' : (idx :: D).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
  have hltAll' : ∀ x ∈ idx :: D, x < nchunks := fun x hx => by
    simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact hidx; exact hltAll x hx
  have htcEq : BitVec.ofNat 64 D.length + 1#64 = BitVec.ofNat 64 (idx :: D).length := by
    rw [List.length_cons, BitVec.ofNat_add]
  have htbEq : BitVec.ofNat 64 (listBytesLen dataBytes D) + BitVec.ofNat 64 (chunkLen dataBytes.length idx) =
      BitVec.ofNat 64 (listBytesLen dataBytes (idx :: D)) := by
    simp only [listBytesLen, BitVec.ofNat_add]; bv_omega
  have htsEq : listBytesSum dataBytes D + sumBytes (chunkSlice dataBytes idx) =
      listBytesSum dataBytes (idx :: D) := by
    simp only [listBytesSum]; bv_omega
  have htxEq : listBytesXor dataBytes D ^^^ xorBytes (chunkSlice dataBytes idx) =
      listBytesXor dataBytes (idx :: D) := by
    simp only [listBytesXor]; exact BitVec.xor_comm _ _
  rw [htcEq, htbEq, htsEq, htxEq]
  have hDel : iprop(setAuth (Extra := Extra) g.γRem (fun i => i < nchunks ∧ i ∉ D) ∗ setElem g.γRem idx) ⊢
      |==> setAuth g.γRem (fun i => i < nchunks ∧ i ∉ (idx :: D)) := by
    refine (setAuth_delete g.γRem (fun i => i < nchunks ∧ i ∉ D) idx).trans (bupd_mono ?_)
    rw [setAuth_congr (Extra := Extra) (α := Nat) g.γRem (S2 := fun i => i < nchunks ∧ i ∉ (idx :: D))
      (fun x => by
        simp only [List.mem_cons, not_or]
        exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩)]
  have hupdateAcc :
      ∀ fa0 fa1 : Nat,
      iprop(ghostHalf (Extra := Extra) (γAccOf g cid) k ∗
            ghostVar g.γAcc0 (.own Qp.quarter) a0 ∗ ghostVar g.γAcc1 (.own Qp.quarter) a1 ∗
            ghostVar g.γAcc0 (.own Qp.quarter) fa0 ∗ ghostVar g.γAcc1 (.own Qp.quarter) fa1) ⊢
        |==> iprop(∃ a0' a1' : Nat, ⌜a0' + a1' = (idx :: D).length⌝ ∗
          ghostHalf (γAccOf g cid) (k + 1) ∗
          ghostVar g.γAcc0 (.own Qp.quarter) a0' ∗ ghostVar g.γAcc1 (.own Qp.quarter) a1' ∗
          ghostVar g.γAcc0 (.own Qp.quarter) a0' ∗ ghostVar g.γAcc1 (.own Qp.quarter) a1') := by
    intro fa0 fa1
    rcases cid with ⟨c, hc⟩
    have h01 : c = 0 ∨ c = 1 := by omega
    rcases h01 with rfl | rfl
    · simp only [γAccOf, ↓reduceIte]
      mt_start as ⟨h1, ⟨h2, ⟨h3, ⟨h4, h5⟩⟩⟩⟩
      mt_apply (entails_cut (ghostHalf_agree_keep g.γAcc1 (.own Qp.quarter) (.own Qp.quarter) a1 fa1))
      mt_splitl [h3, h5]; · mt_frame
      mt_intro ⟨%heq1, ⟨h3', h5'⟩⟩
      mt_apply (bupd_cut (ghostVar_update_3 g.γAcc0 k a0 fa0 (k + 1)))
      mt_splitl [h1, h2, h4]; · mt_frame
      mt_intro ⟨%heqs, ⟨h1', ⟨h2', h4'⟩⟩⟩
      mt_modintro
      mt_exists k + 1, a1
      subst heq1
      mt_splitl []; · mt_pure; simp only [List.length_cons]; omega
      mt_frame
    · simp only [γAccOf, Nat.one_ne_zero, ↓reduceIte]
      mt_start as ⟨h1, ⟨h2, ⟨h3, ⟨h4, h5⟩⟩⟩⟩
      mt_apply (entails_cut (ghostHalf_agree_keep g.γAcc0 (.own Qp.quarter) (.own Qp.quarter) a0 fa0))
      mt_splitl [h2, h4]; · mt_frame
      mt_intro ⟨%heq0, ⟨h2', h4'⟩⟩
      mt_apply (bupd_cut (ghostVar_update_3 g.γAcc1 k a1 fa1 (k + 1)))
      mt_splitl [h1, h3, h5]; · mt_frame
      mt_intro ⟨%heqs, ⟨h1', ⟨h3', h5'⟩⟩⟩
      mt_modintro
      mt_exists a0, k + 1
      subst heq0
      mt_splitl []; · mt_pure; simp only [List.length_cons]; omega
      mt_frame
  by_cases hfull : (idx :: D).length = nchunks
  · have hperm : (idx :: D).Perm (List.range nchunks) := nodup_lt_perm_range hnd' hltAll' hfull
    have hlenF : listBytesLen dataBytes (idx :: D) = dataBytes.length :=
      (listBytesLen_perm dataBytes hperm).trans (listBytesLen_range dataBytes)
    have hsumF : listBytesSum dataBytes (idx :: D) = sumBytes dataBytes :=
      (listBytesSum_perm dataBytes hperm).trans (listBytesSum_range dataBytes)
    have hxorF : listBytesXor dataBytes (idx :: D) = xorBytes dataBytes :=
      (listBytesXor_perm dataBytes hperm).trans (listBytesXor_range dataBytes)
    rw [hfull, hlenF, hsumF, hxorF]
    mt_start as ⟨#hInv, ⟨hauth, ⟨hel, ⟨ha0, ⟨ha1, ⟨htc, ⟨htb, ⟨hts, ⟨htx, hck⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_apply (fupd_bupd_cut hDel)
    mt_splitl [hauth, hel]; · mt_frame
    mt_intro hauth'
    mt_inv hInv as hF, hClose
    mt_apply (entails_cut (finalInv_open g dataBytes))
    mt_splitl [hF]; · mt_exact hF
    mt_intro hF
    mt_cases hF as ⟨%fp0, hF⟩; mt_cases hF as ⟨%fp1, hF⟩
    mt_cases hF as ⟨%fa0, hF⟩; mt_cases hF as ⟨%fa1, hF⟩
    mt_cases hF as ⟨%allP, ⟨hfp0, ⟨hfp1, ⟨hfa0, ⟨hfa1, ⟨hallF, _⟩⟩⟩⟩⟩⟩
    mt_apply (fupd_bupd_cut (hupdateAcc fa0 fa1))
    mt_splitl [hck, ha0, ha1, hfa0, hfa1]; · mt_frame
    mt_intro hupd; mt_cases hupd as ⟨%a0', hupd⟩; mt_cases hupd as ⟨%a1', hupd⟩
    mt_cases hupd as ⟨%hsum', ⟨hck', ⟨ha0', ⟨ha1', ⟨hfa0', hfa1'⟩⟩⟩⟩⟩
    mt_apply (fupd_bupd_cut (ptsTo64_persist gTotChunksAddr (.own 1) (BitVec.ofNat 64 nchunks)))
    mt_splitl [htc]; · mt_exact htc
    mt_intro htcD
    mt_apply (fupd_bupd_cut (ptsTo64_persist gTotBytesAddr (.own 1) (BitVec.ofNat 64 dataBytes.length)))
    mt_splitl [htb]; · mt_exact htb
    mt_intro htbD
    mt_apply (fupd_bupd_cut (ptsTo64_persist gTotSumAddr (.own 1) (sumBytes dataBytes)))
    mt_splitl [hts]; · mt_exact hts
    mt_intro htsD
    mt_apply (fupd_bupd_cut (ptsTo64_persist gTotXorAddr (.own 1) (xorBytes dataBytes)))
    mt_splitl [htx]; · mt_exact htx
    mt_intro htxD
    have hClose' : iprop(ghostVar (Extra := Extra) g.γPop0 (.own Qp.quarter) fp0 ∗
        ghostVar g.γPop1 (.own Qp.quarter) fp1 ∗
        ghostVar g.γAcc0 (.own Qp.quarter) a0' ∗
        ghostVar g.γAcc1 (.own Qp.quarter) a1' ∗
        ((⌜allP = false⌝ ∗ ghostHalf g.γAllPop 0) ∨
         (⌜allP = true ∧ fp0 + fp1 = nchunks⌝ ∗ ghostVar g.γAllPop .discard 1)) ∗
        ptsTo64 gTotChunksAddr .discard (BitVec.ofNat 64 nchunks) ∗
        ptsTo64 gTotBytesAddr  .discard (BitVec.ofNat 64 dataBytes.length) ∗
        ptsTo64 gTotSumAddr    .discard (sumBytes dataBytes) ∗
        ptsTo64 gTotXorAddr    .discard (xorBytes dataBytes)) ⊢
        FinalInv g dataBytes := by
      mt_start as ⟨b1, ⟨b2, ⟨b3, ⟨b4, ⟨b5, ⟨c1, ⟨c2, ⟨c3, c4⟩⟩⟩⟩⟩⟩⟩⟩
      unfold FinalInv TotalsFrozen
      mt_exists fp0, fp1, a0', a1', allP
      mt_splitl [b1]; · mt_exact b1
      mt_splitl [b2]; · mt_exact b2
      mt_splitl [b3]; · mt_exact b3
      mt_splitl [b4]; · mt_exact b4
      mt_splitl [b5]; · mt_exact b5
      mt_apply mtOrR; mt_splitl []; · mt_pure; omega
      mt_frame
    mt_apply (entails_cut hClose')
    mt_splitl [hfp0, hfp1, hfa0', hfa1', hallF, htcD, htbD, htsD, htxD]; · mt_frame
    mt_intro hFinNew
    mt_specialize hClose with hFinNew
    mt_mod hClose as hClosed
    mt_modintro
    mt_splitr [hck']
    · unfold ResInv
      mt_exists idx :: D, a0', a1'
      mt_splitl []; · mt_pure; exact ⟨hnd', hltAll', by omega⟩
      mt_splitl [hauth']; · mt_exact hauth'
      mt_splitl [ha0']; · mt_exact ha0'
      mt_splitl [ha1']; · mt_exact ha1'
      mt_apply mtOrR; mt_pure; exact hfull
    · mt_exact hck'
  · have hlt' : (idx :: D).length < nchunks := by simp only [List.length_cons] at hfull ⊢; omega
    mt_start as ⟨#hInv, ⟨hauth, ⟨hel, ⟨ha0, ⟨ha1, ⟨htc, ⟨htb, ⟨hts, ⟨htx, hck⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_apply (fupd_bupd_cut hDel)
    mt_splitl [hauth, hel]; · mt_frame
    mt_intro hauth'
    mt_inv hInv as hF, hClose
    mt_apply (entails_cut (finalInv_open g dataBytes))
    mt_splitl [hF]; · mt_exact hF
    mt_intro hF
    mt_cases hF as ⟨%fp0, hF⟩; mt_cases hF as ⟨%fp1, hF⟩
    mt_cases hF as ⟨%fa0, hF⟩; mt_cases hF as ⟨%fa1, hF⟩
    mt_cases hF as ⟨%allP, ⟨hfp0, ⟨hfp1, ⟨hfa0, ⟨hfa1, ⟨hallF, _⟩⟩⟩⟩⟩⟩
    mt_apply (fupd_bupd_cut (hupdateAcc fa0 fa1))
    mt_splitl [hck, ha0, ha1, hfa0, hfa1]; · mt_frame
    mt_intro hupd; mt_cases hupd as ⟨%a0', hupd⟩; mt_cases hupd as ⟨%a1', hupd⟩
    mt_cases hupd as ⟨%hsum', ⟨hck', ⟨ha0', ⟨ha1', ⟨hfa0', hfa1'⟩⟩⟩⟩⟩
    have hClose' : iprop(ghostVar (Extra := Extra) g.γPop0 (.own Qp.quarter) fp0 ∗
        ghostVar g.γPop1 (.own Qp.quarter) fp1 ∗
        ghostVar g.γAcc0 (.own Qp.quarter) a0' ∗
        ghostVar g.γAcc1 (.own Qp.quarter) a1' ∗
        ((⌜allP = false⌝ ∗ ghostHalf g.γAllPop 0) ∨
         (⌜allP = true ∧ fp0 + fp1 = nchunks⌝ ∗ ghostVar g.γAllPop .discard 1))) ⊢
        FinalInv g dataBytes := by
      mt_start as ⟨b1, ⟨b2, ⟨b3, ⟨b4, b5⟩⟩⟩⟩
      unfold FinalInv
      mt_exists fp0, fp1, a0', a1', allP
      mt_splitl [b1]; · mt_exact b1
      mt_splitl [b2]; · mt_exact b2
      mt_splitl [b3]; · mt_exact b3
      mt_splitl [b4]; · mt_exact b4
      mt_splitl [b5]; · mt_exact b5
      mt_apply mtOrL; mt_pure; omega
    mt_apply (entails_cut hClose')
    mt_splitl [hfp0, hfp1, hfa0', hfa1', hallF]; · mt_frame
    mt_intro hFinNew
    mt_specialize hClose with hFinNew
    mt_mod hClose as hClosed
    mt_modintro
    mt_splitr [hck']
    · unfold ResInv
      mt_exists idx :: D, a0', a1'
      mt_splitl []; · mt_pure; exact ⟨hnd', hltAll', by omega⟩
      mt_splitl [hauth']; · mt_exact hauth'
      mt_splitl [ha0']; · mt_exact ha0'
      mt_splitl [ha1']; · mt_exact ha1'
      mt_apply mtOrL
      mt_splitl []; · mt_pure; exact hlt'
      mt_frame
    · mt_exact hck'

omit [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR] in
/-- After `mt_wg_wait`, `c_main` opens `FinalInv` once with `bigSepFin 4 (WorkerPost g)` and
    extracts persistent `TotalsFrozen dataBytes`. -/
public theorem main_extract_totals (g : ProdconsGhosts) (dataBytes : List (BitVec 8)) :
    iprop(inv nFin.mask (FinalInv (Extra := Extra) g dataBytes) ∗ bigSepFin 4 (WorkerPost g)) ⊢
      |={⊤, ⊤}=> TotalsFrozen dataBytes := by
  have hbig : bigSepFin 4 (WorkerPost (Extra := Extra) g) ⊢
      iprop((∃ k0 : Nat, ghostHalf g.γPop0 k0 ∗ ghostHalf g.γAcc0 k0 ∗ ghostVar g.γAllPop .discard 1) ∗
            (∃ k1 : Nat, ghostHalf g.γPop1 k1 ∗ ghostHalf g.γAcc1 k1 ∗ ghostVar g.γAllPop .discard 1)) := by
    simp only [bigSepFin_succ, bigSepFin_zero, WorkerPost]
    mt_start as ⟨_, ⟨_, ⟨h2, ⟨h3, _⟩⟩⟩⟩
    mt_frame
  refine (sep_mono .rfl hbig).trans ?_
  mt_start as ⟨#hInv, ⟨hw0, hw1⟩⟩
  mt_cases hw0 as ⟨%k0, ⟨hp0C, ⟨ha0C, hallD⟩⟩⟩
  mt_cases hw1 as ⟨%k1, ⟨hp1C, ⟨ha1C, _⟩⟩⟩
  mt_inv hInv as hF, hClose
  mt_apply (entails_cut (finalInv_open g dataBytes))
  mt_splitl [hF]; · mt_exact hF
  mt_intro hF
  mt_cases hF as ⟨%fp0, hF⟩; mt_cases hF as ⟨%fp1, hF⟩
  mt_cases hF as ⟨%fa0, hF⟩; mt_cases hF as ⟨%fa1, hF⟩
  mt_cases hF as ⟨%allP, ⟨hfp0, ⟨hfp1, ⟨hfa0, ⟨hfa1, ⟨hallF, htotF⟩⟩⟩⟩⟩⟩
  mt_cases hallF as (hallF0 | hallF1)
  · mt_cases hallF0 as ⟨_, hall0⟩
    mt_apply (entails_cut (ghostVar_agree (Extra := Extra) g.γAllPop (.own (Qp.half 1)) .discard 0 1))
    mt_splitl [hall0, hallD]; · mt_frame
    mt_intro %hbot; exact False.elim (by omega)
  · mt_cases hallF1 as ⟨%hallEq, #hallDF⟩
    mt_apply (entails_cut (ghostHalf_agree_keep g.γPop0 (.own (Qp.half 1)) (.own Qp.quarter) k0 fp0))
    mt_splitl [hp0C, hfp0]; · mt_frame
    mt_intro ⟨%hkp0, ⟨_, hfp0'⟩⟩
    mt_apply (entails_cut (ghostHalf_agree_keep g.γPop1 (.own (Qp.half 1)) (.own Qp.quarter) k1 fp1))
    mt_splitl [hp1C, hfp1]; · mt_frame
    mt_intro ⟨%hkp1, ⟨_, hfp1'⟩⟩
    mt_apply (entails_cut (ghostHalf_agree_keep g.γAcc0 (.own (Qp.half 1)) (.own Qp.quarter) k0 fa0))
    mt_splitl [ha0C, hfa0]; · mt_frame
    mt_intro ⟨%hka0, ⟨_, hfa0'⟩⟩
    mt_apply (entails_cut (ghostHalf_agree_keep g.γAcc1 (.own (Qp.half 1)) (.own Qp.quarter) k1 fa1))
    mt_splitl [ha1C, hfa1]; · mt_frame
    mt_intro ⟨%hka1, ⟨_, hfa1'⟩⟩
    mt_cases htotF as (hlt | hdone)
    · mt_cases hlt as %hlt'; exact False.elim (by omega)
    · mt_cases hdone as ⟨%heqA, #htf⟩
      have hClose' : iprop(ghostVar (Extra := Extra) g.γPop0 (.own Qp.quarter) fp0 ∗
          ghostVar g.γPop1 (.own Qp.quarter) fp1 ∗
          ghostVar g.γAcc0 (.own Qp.quarter) fa0 ∗
          ghostVar g.γAcc1 (.own Qp.quarter) fa1 ∗
          ghostVar g.γAllPop .discard 1 ∗
          TotalsFrozen dataBytes) ⊢ FinalInv g dataBytes := by
        mt_start as ⟨b1, ⟨b2, ⟨b3, ⟨b4, ⟨b5, b6⟩⟩⟩⟩⟩
        unfold FinalInv
        mt_exists fp0, fp1, fa0, fa1, allP
        mt_splitl [b1]; · mt_exact b1
        mt_splitl [b2]; · mt_exact b2
        mt_splitl [b3]; · mt_exact b3
        mt_splitl [b4]; · mt_exact b4
        mt_splitl [b5]
        · mt_apply mtOrR; mt_splitl []; · mt_pure; exact hallEq
          mt_exact b5
        · mt_apply mtOrR; mt_splitl []; · mt_pure; exact heqA
          mt_exact b6
      mt_apply (entails_cut hClose')
      mt_splitl [hfp0', hfp1', hfa0', hfa1']
      · mt_splitl [hfp0']; · mt_exact hfp0'
        mt_splitl [hfp1']; · mt_exact hfp1'
        mt_splitl [hfa0']; · mt_exact hfa0'
        mt_splitl [hfa1']; · mt_exact hfa1'
        mt_splitl []; · mt_exact hallDF
        mt_exact htf
      mt_intro hFinNew
      mt_specialize hClose with hFinNew
      mt_mod hClose as hClosed
      mt_modintro; mt_exact htf

end ProtocolDefs

end CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueue
