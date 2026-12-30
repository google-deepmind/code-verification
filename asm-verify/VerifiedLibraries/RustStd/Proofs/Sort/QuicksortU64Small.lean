/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortDefs
public import VerifiedLibraries.RustStd.Generated.Sort.QuicksortU64Decomp
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Pure.DriftsortPure

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open AtomSep ProofLib ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Generated.Sort.QuicksortU64Decomp

/-! ## Section 1: Pure `BufReaches` → Tier-0 `MidProg` `wpBlockTerm` Bridge -/

private theorem wpBlockTerm_of_bufReaches_empty
    {A : V4Arch SepProp} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {fn : V4Fn} {post tailPost : List Val → SepProp}
    [hSys : HasSyscallFrame A .erased]
    {Stop : StepOutcome → BufMem → Prop} {F : SepProp}
    {b : BlockId} {vs : List Val} {m : BufMem}
    (hReach : BufReaches (promoteFn fn Mem2RegPlan.empty) (A.symAddr envCtx) ab (A.tlsBase cfg) Stop b vs [] m)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m') F)
        (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit nb nvs))
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m') F) (post vals)) :
    A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m) F)
      (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit b vs) := by
  let L := A.logic
  let fn0 : V4Fn := { fn with allocas := [] }
  have hValid : checkMem2Reg fn0 Mem2RegPlan.empty = true := checkMem2Reg_empty fn0
  suffices h : ∀ b vs rs m,
      BufReaches (promoteFn fn Mem2RegPlan.empty) (A.symAddr envCtx) ab (A.tlsBase cfg) Stop b vs rs m →
      rs = [] →
      L.Entails (L.sepConj (interpBufMem L m) F)
        (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit b vs) from
    h b vs [] m hReach rfl
  intro b vs rs m hR
  induction hR with
  | done b' vs' rs' m' hDone =>
    intro _; exact hJump b' vs' rs' m' hDone
  | stepMid b' vs' rs' m' Mid hStep hR' hJ' ih =>
    intro hrs
    subst hrs
    have hStepFunc : L.Entails (L.sepConj (interpBufMem L m') F)
        (wpFuncM A envCtx cfg onExit
          (fun out => match out with
            | .jump nb nvs nrs =>
                L.sepImp (L.pure (RegEnvWf Mem2RegPlan.empty.fields nrs ∧
                  AbsEnvMatches ab (entryAbsAt Mem2RegPlan.empty nb).reverse nvs.reverse))
                  (L.sepImp (planFieldsRes L fn0.allocas Mem2RegPlan.empty ab nrs)
                    (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit nb nvs))
            | .ret vals nrs =>
                L.sepImp (planFieldsRes L fn0.allocas Mem2RegPlan.empty ab nrs) (post vals))
          (fun vals => L.sepForallT fun nrs =>
            L.sepImp (planFieldsRes L fn0.allocas Mem2RegPlan.empty ab nrs) (tailPost vals))
          (evalPromotedBlockStep (promoteFn fn0 Mem2RegPlan.empty) (A.symAddr envCtx) ab (A.tlsBase cfg) b' vs' [])) := by
      refine wpFuncM_of_bufFuncMReaches A envCtx cfg onExit hStep ?_
      rintro (⟨nb, nvs, nrs⟩ | ⟨vals, nrs⟩) m₁ hMid
      · refine L.sepImp_intro ?_
        rw [L.sepConj_comm]
        refine L.pure_sepConj_elim_left fun ⟨hWf, _⟩ => L.sepImp_intro ?_
        have hnrs : nrs = [] := List.eq_nil_of_length_eq_zero hWf.1
        subst hnrs
        have hEmp : planFieldsRes L fn0.allocas Mem2RegPlan.empty ab [] = L.emp := rfl
        rw [hEmp, L.sepConj_emp]
        exact ih nb nvs [] m₁ hMid rfl
      · refine L.sepImp_intro ?_
        have hEmp : planFieldsRes L fn0.allocas Mem2RegPlan.empty ab nrs = L.emp := rfl
        rw [hEmp, L.sepConj_emp]
        exact hRet vals nrs m₁ (hR' vals nrs m₁ hMid)
    have hAbs : AbsEnvMatches ab (entryAbsAt Mem2RegPlan.empty b').reverse vs'.reverse := by
      intro i
      simp [entryAbsAt, Mem2RegPlan.empty, absEnvGet, AbsPtr.matches]
    have hSound := mem2reg_blockStep_sound A envCtx cfg ab onExit (hSys.frame_l cfg onExit) fn0 Mem2RegPlan.empty hValid
      (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit) post tailPost b' vs' []
      ⟨rfl, fun _ _ _ h => by simp [Mem2RegPlan.empty] at h⟩ hAbs
    have hEmp : planFieldsRes L fn0.allocas Mem2RegPlan.empty ab [] = L.emp := rfl
    refine L.entails_trans ?_ (L.entails_trans hSound (wpBlockTerm_unfold A .erased envCtx cfg fn ab post tailPost onExit b' vs'))
    rw [hEmp, L.sepConj_comm L.emp, L.sepConj_emp]
    exact hStepFunc

/-! ## Section 2: Reflected Sorting-Network Checker (`sort13_optimal` & `sort9_optimal`) -/

private inductive NetSVal where
  | param (idx : Nat)
  | ptrOff (off : Nat)
  | const64 (v : BitVec 64)
  | wire (step : Nat) (slot : Nat)
  | cmpUgt (t1 s1 t2 s2 : Nat)
  | cmpUlt (t1 s1 t2 s2 : Nat)
  deriving DecidableEq

private def netUnchanged (net : List (Nat × Nat)) (t1 t2 slot : Nat) : Bool :=
  t1 ≤ t2 && t2 ≤ net.length &&
    ((net.drop t1).take (t2 - t1)).all fun p => p.1 != slot && p.2 != slot

private def findNetStepAux (net : List (Nat × Nat)) (t1 s1 t2 s2 lo hi : Nat) :
    Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    let k := net.length - (fuel + 1)
    match net[k]? with
    | some p =>
      if p.1 == lo && p.2 == hi && netUnchanged net t1 k s1 && netUnchanged net t2 k s2 then
        some k
      else
        findNetStepAux net t1 s1 t2 s2 lo hi fuel
    | none => none

private def findNetStep (net : List (Nat × Nat)) (t1 s1 t2 s2 : Nat) : Option (Nat × Nat × Nat) :=
  if s1 != s2 then
    let lo := min s1 s2
    let hi := max s1 s2
    match findNetStepAux net t1 s1 t2 s2 lo hi net.length with
    | some k => some (k, lo, hi)
    | none => none
  else none

private def stepNetOp (n : Nat) (net : List (Nat × Nat))
    (op : Op) (senv : List NetSVal) (written : List Bool) :
    Option (List NetSVal × List Bool) :=
  match op with
  | .pure (.const .w64 v) [] => some (.const64 v :: senv, written)
  | .pure (.bin .add .w64) [a, b] =>
    match senv[a]?, senv[b]? with
    | some (.ptrOff o), some (.const64 v) => some (.ptrOff (o + v.toNat) :: senv, written)
    | some (.const64 v), some (.ptrOff o) => some (.ptrOff (o + v.toNat) :: senv, written)
    | _, _ => none
  | .load .w64 addrVar =>
    match senv[addrVar]? with
    | some (.ptrOff o) =>
      if o % 8 == 0 && o / 8 < n && written[o / 8]? == some false then
        some (.wire 0 (o / 8) :: senv, written)
      else none
    | _ => none
  | .pure (.cmp .ugt .w64) [a, b] =>
    match senv[a]?, senv[b]? with
    | some (.wire t1 s1), some (.wire t2 s2) => some (.cmpUgt t1 s1 t2 s2 :: senv, written)
    | _, _ => none
  | .pure (.cmp .ult .w64) [a, b] =>
    match senv[a]?, senv[b]? with
    | some (.wire t1 s1), some (.wire t2 s2) => some (.cmpUlt t1 s1 t2 s2 :: senv, written)
    | _, _ => none
  | .pure (.select (.int .w64)) [c, t, f] =>
    match senv[c]?, senv[t]?, senv[f]? with
    | some (.cmpUgt t1 s1 t2 s2), some (.wire t1' s1'), some (.wire t2' s2') =>
      if t1 == t1' && s1 == s1' && t2 == t2' && s2 == s2' then
        match findNetStep net t1 s1 t2 s2 with
        | some (k, _, hi) => some (.wire (k + 1) hi :: senv, written)
        | none => none
      else none
    | some (.cmpUlt t1 s1 t2 s2), some (.wire t1' s1'), some (.wire t2' s2') =>
      if t1 == t1' && s1 == s1' && t2 == t2' && s2 == s2' then
        match findNetStep net t1 s1 t2 s2 with
        | some (k, lo, _) => some (.wire (k + 1) lo :: senv, written)
        | none => none
      else none
    | _, _, _ => none
  | .store .w64 addrVar valVar =>
    match senv[addrVar]?, senv[valVar]? with
    | some (.ptrOff o), some (.wire t s) =>
      if o % 8 == 0 && o / 8 == s && s < n && netUnchanged net t net.length s then
        some (senv, written.set s true)
      else none
    | _, _ => none
  | _ => none

private def checkNetOps (n : Nat) (net : List (Nat × Nat)) :
    List Op → List NetSVal → List Bool → Option (List NetSVal × List Bool)
  | [], senv, written => some (senv, written)
  | op :: rest, senv, written =>
    match stepNetOp n net op senv written with
    | some (senv', written') => checkNetOps n net rest senv' written'
    | none => none

private def checkNetBlock (n baseParam : Nat) (net : List (Nat × Nat))
    (blk : V4Block) (tgt : BlockId) (expectedOut : List NetSVal) : Bool :=
  let initEnv : List NetSVal := (List.range blk.params.length).reverse.map fun i =>
    if i == baseParam then .ptrOff 0 else .param i
  let initWritten : List Bool := List.replicate n false
  match checkNetOps n net blk.ops initEnv initWritten with
  | some (senv', written') =>
    written'.all id &&
    match blk.term with
    | .br t argVars =>
      t == tgt && (argVars.map fun v => senv'[v]?) == expectedOut.map some
    | _ => false
  | none => false

private theorem cswapAt_getElem_self {α : Type} (key : α → Nat) (xs : List α)
    {i j k : Nat} (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length) (hne : i ≠ j) :
    (cswapAt key xs i j)[k]'(by rw [cswapAt_length]; exact hk) =
      if k = i then cmin key xs[i] xs[j]
      else if k = j then cmax key xs[i] xs[j]
      else xs[k] := by
  unfold cswapAt cmin cmax
  simp only [hi, hj, ↓reduceDIte]
  split
  · rw [listSwap_getElem xs hi hj hk]
    split
    · rename_i hkj
      simp [hkj, Ne.symm hne]
    · split
      · rename_i hki
        simp
      · rename_i hkj hki
        simp
  · split
    · rename_i hki; subst hki; rfl
    · split
      · rename_i hkj; subst hkj; rfl
      · rfl

private theorem cmin_bv64_eq_ite (a b : BitVec 64) :
    (if a.toNat < b.toNat then a else b) = cmin BitVec.toNat a b := by
  unfold cmin
  by_cases h1 : a.toNat < b.toNat
  · have h2 : ¬ b.toNat < a.toNat := by omega
    simp [h1, h2]
  · by_cases h2 : b.toNat < a.toNat
    · simp [h1, h2]
    · have heq : a = b := BitVec.eq_of_toNat_eq (by omega)
      simp [heq]

private theorem cmin_bv64_comm (a b : BitVec 64) :
    cmin BitVec.toNat a b = cmin BitVec.toNat b a := by
  unfold cmin
  by_cases h1 : b.toNat < a.toNat
  · have h2 : ¬ a.toNat < b.toNat := by omega
    simp [h1, h2]
  · by_cases h2 : a.toNat < b.toNat
    · simp [h1, h2]
    · have heq : a = b := BitVec.eq_of_toNat_eq (by omega)
      simp [heq]

private theorem cmax_bv64_comm (a b : BitVec 64) :
    cmax BitVec.toNat a b = cmax BitVec.toNat b a := by
  unfold cmax
  by_cases h1 : b.toNat < a.toNat
  · have h2 : ¬ a.toNat < b.toNat := by omega
    simp [h1, h2]
  · by_cases h2 : a.toNat < b.toNat
    · simp [h1, h2]
    · have heq : a = b := BitVec.eq_of_toNat_eq (by omega)
      simp [heq]

private theorem applyCompNet_take_succ {α : Type} (key : α → Nat) (net : List (Nat × Nat))
    (xs : List α) {k : Nat} (hk : k < net.length) :
    applyCompNet key (net.take (k + 1)) xs =
      cswapAt key (applyCompNet key (net.take k) xs) net[k].1 net[k].2 := by
  unfold applyCompNet
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem applyCompNet_unchanged {α : Type} (key : α → Nat) (net : List (Nat × Nat))
    (xs : List α) {t1 t2 slot : Nat}
    (hUnch : netUnchanged net t1 t2 slot = true) (hslot : slot < xs.length) :
    (applyCompNet key (net.take t1) xs)[slot]'(by rw [applyCompNet_length]; exact hslot) =
    (applyCompNet key (net.take t2) xs)[slot]'(by rw [applyCompNet_length]; exact hslot) := by
  simp only [netUnchanged, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at hUnch
  rcases hUnch with ⟨⟨hle, hleN⟩, hall⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  have hsub : t1 + d - t1 = d := by omega
  rw [hsub] at hall
  clear hsub
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : t1 + d < net.length := by omega
    have htake : (net.drop t1).take (d + 1) = (net.drop t1).take d ++ [net[t1 + d]] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp [List.getElem_drop]
    have ihEq := ih (fun p hp => hall p (by rw [htake]; exact List.mem_append_left _ hp)) (by omega)
    rw [ihEq]
    have hMemLast : net[t1 + d] ∈ (net.drop t1).take (d + 1) := by
      rw [htake]; simp
    have ⟨h1, h2⟩ := hall _ hMemLast
    have hEqSucc : t1 + (d + 1) = (t1 + d) + 1 := by omega
    rw [hEqSucc]
    have hStep := applyCompNet_take_succ key net xs hlt
    simp only [hStep]
    unfold cswapAt
    split
    · split
      · split
        · rw [listSwap_getElem _ ‹_› ‹_› (by rw [applyCompNet_length]; exact hslot)]
          simp [Ne.symm h1, Ne.symm h2]
        · rfl
      · rfl
    · rfl

private theorem findNetStepAux_spec {net : List (Nat × Nat)} {t1 s1 t2 s2 lo hi fuel k : Nat}
    (h : findNetStepAux net t1 s1 t2 s2 lo hi fuel = some k) :
    ∃ (hk : k < net.length),
      net[k].1 = lo ∧ net[k].2 = hi ∧
      netUnchanged net t1 k s1 = true ∧ netUnchanged net t2 k s2 = true := by
  induction fuel with
  | zero => simp [findNetStepAux] at h
  | succ fuel ih =>
    unfold findNetStepAux at h
    dsimp only at h
    split at h
    · rename_i p hp
      split at h
      · rename_i hcond
        injection h with hkEq
        subst hkEq
        have hlt : net.length - (fuel + 1) < net.length := by
          cases hlen : net.length with
          | zero => simp [hlen] at hp
          | succ m => omega
        have hpEq : net[net.length - (fuel + 1)]'hlt = p := by
          rw [List.getElem?_eq_getElem hlt] at hp
          exact Option.some.inj hp
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact ⟨hlt, by rw [hpEq]; exact hcond.1.1.1, by rw [hpEq]; exact hcond.1.1.2,
          hcond.1.2, hcond.2⟩
      · exact ih h
    · simp at h

private theorem findNetStep_spec {net : List (Nat × Nat)} {t1 s1 t2 s2 k lo hi : Nat}
    (h : findNetStep net t1 s1 t2 s2 = some (k, lo, hi)) :
    s1 ≠ s2 ∧ lo = min s1 s2 ∧ hi = max s1 s2 ∧
    ∃ (hk : k < net.length),
      net[k].1 = lo ∧ net[k].2 = hi ∧
      netUnchanged net t1 k s1 = true ∧ netUnchanged net t2 k s2 = true := by
  unfold findNetStep at h
  dsimp only at h
  split at h
  · rename_i hne
    simp only [bne_iff_ne, ne_eq] at hne
    split at h
    · rename_i k' hk'
      injection h with hEq
      have ⟨hkEq, hloEq, hhiEq⟩ : k' = k ∧ min s1 s2 = lo ∧ max s1 s2 = hi := by
        simpa [Prod.mk.injEq] using hEq
      subst hkEq hloEq hhiEq
      exact ⟨hne, rfl, rfl, findNetStepAux_spec hk'⟩
    · simp at h
  · simp at h

private def netValMatches (n : Nat) (net : List (Nat × Nat))
    (args : List Val) (subPtr : BitVec 64) (xsN : List (BitVec 64)) (hlen : xsN.length = n) :
    NetSVal → Val → Prop
  | .param p, v => args[p]? = some v
  | .ptrOff o, v => v = .int .w64 (subPtr + BitVec.ofNat 64 o)
  | .const64 c, v => v = .int .w64 c
  | .wire t s, v =>
    ∃ (hs : s < n), t ≤ net.length ∧
      v = .int .w64 ((applyCompNet BitVec.toNat (net.take t) xsN)[s]'(by rw [applyCompNet_length, hlen]; exact hs))
  | .cmpUgt t1 s1 t2 s2, v =>
    ∃ (hs1 : s1 < n) (hs2 : s2 < n), t1 ≤ net.length ∧ t2 ≤ net.length ∧
      v = .bool (decide (
        ((applyCompNet BitVec.toNat (net.take t2) xsN)[s2]'(by rw [applyCompNet_length, hlen]; exact hs2)).toNat <
        ((applyCompNet BitVec.toNat (net.take t1) xsN)[s1]'(by rw [applyCompNet_length, hlen]; exact hs1)).toNat))
  | .cmpUlt t1 s1 t2 s2, v =>
    ∃ (hs1 : s1 < n) (hs2 : s2 < n), t1 ≤ net.length ∧ t2 ≤ net.length ∧
      v = .bool (decide (
        ((applyCompNet BitVec.toNat (net.take t1) xsN)[s1]'(by rw [applyCompNet_length, hlen]; exact hs1)).toNat <
        ((applyCompNet BitVec.toNat (net.take t2) xsN)[s2]'(by rw [applyCompNet_length, hlen]; exact hs2)).toNat))

private def netMemMatches (n : Nat) (net : List (Nat × Nat))
    (xs0 cur : List (BitVec 64)) (written : List Bool) (hn : n ≤ xs0.length) : Prop :=
  ∃ (hW : written.length = n) (hC : cur.length = xs0.length),
    (∀ i (hi : i < n),
      cur[i]'(by omega) =
        if written[i]'(by omega) then
          (applyCompNet BitVec.toNat net (xs0.take n))[i]'(by rw [applyCompNet_length, List.length_take_of_le hn]; exact hi)
        else xs0[i]'(by omega)) ∧
    (∀ i (hlo : n ≤ i) (hi : i < xs0.length), cur[i]'(by omega) = xs0[i]'hi)

private theorem checkNetOps_sound {n : Nat} {net : List (Nat × Nat)}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {args : List Val} {subPtr : BitVec 64} {xs0 : List (BitVec 64)}
    (hn : n ≤ xs0.length) (hBound : 8 * xs0.length ≤ 2 ^ 64)
    {ops : List Op} {senv senv' : List NetSVal} {written written' : List Bool}
    (hCheck : checkNetOps n net ops senv written = some (senv', written'))
    {env : List Val} {cur : List (BitVec 64)} {restCells : BufMem}
    {k : List Val → RegEnv → FuncM StepOutcome} {Q : StepOutcome → BufMem → Prop}
    (hEnv : ∀ j sv, senv[j]? = some sv →
      netValMatches n net args subPtr (xs0.take n) (List.length_take_of_le hn) sv (envGet env j))
    (hMem : netMemMatches n net xs0 cur written hn)
    (hCont : ∀ env' cur',
      (∀ j sv, senv'[j]? = some sv →
        netValMatches n net args subPtr (xs0.take n) (List.length_take_of_le hn) sv (envGet env' j)) →
      netMemMatches n net xs0 cur' written' hn →
      BufFuncMReaches (BufCell.init subPtr .full (u64ListBytes cur') :: restCells) (k env' []) Q) :
    BufFuncMReaches (BufCell.init subPtr .full (u64ListBytes cur) :: restCells)
      (evalPromotedOps symAddr ab tls (ops.map PromotedOp.orig) env [] k) Q := by
  have hTakeLen : (xs0.take n).length = n := List.length_take_of_le hn
  induction ops generalizing senv written env cur with
  | nil =>
    simp only [checkNetOps, Option.some.injEq, Prod.mk.injEq] at hCheck
    rcases hCheck with ⟨rfl, rfl⟩
    exact hCont env cur hEnv hMem
  | cons op rest ih =>
    simp only [checkNetOps] at hCheck
    cases hStep : stepNetOp n net op senv written with
    | none => simp [hStep] at hCheck
    | some st =>
      rcases st with ⟨senv1, written1⟩
      simp only [hStep] at hCheck
      simp only [List.map_cons]
      -- Case split on `op`
      cases op with
      | pure pop argVars =>
        cases pop with
        | const w v =>
          cases w <;> cases argVars <;> simp [stepNetOp] at hStep
          rcases hStep with ⟨rfl, rfl⟩
          refine buf_step_pure_val (v := .int .w64 v) (by rfl) ?_
          refine ih hCheck ?_ hMem
          intro j sv hj
          cases j with
          | zero => simp at hj; subst hj; rfl
          | succ j => exact hEnv j sv hj
        | bin bop w =>
          cases bop <;> cases w <;> try (simp [stepNetOp] at hStep)
          rcases argVars with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp at hStep)
          split at hStep
          · rename_i o v ha hb
            injection hStep with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            have haV := hEnv a _ ha
            have hbV := hEnv b _ hb
            simp only [netValMatches] at haV hbV
            refine buf_step_pure_val (v := .int .w64 (subPtr + BitVec.ofNat 64 (o + v.toNat))) ?_ ?_
            · simp only [evalCorePureOp, envGetList, List.map, haV, hbV, evalBinOp, argAt, Val.asInt,
                List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
              congr 1
              rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
            · refine ih hCheck ?_ hMem
              intro j sv hj
              cases j with
              | zero => simp at hj; subst hj; rfl
              | succ j => exact hEnv j sv hj
          · rename_i v o ha hb
            injection hStep with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            have haV := hEnv a _ ha
            have hbV := hEnv b _ hb
            simp only [netValMatches] at haV hbV
            refine buf_step_pure_val (v := .int .w64 (subPtr + BitVec.ofNat 64 (o + v.toNat))) ?_ ?_
            · simp only [evalCorePureOp, envGetList, List.map, haV, hbV, evalBinOp, argAt, Val.asInt,
                List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
              congr 1
              rw [BitVec.add_comm v, BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
            · refine ih hCheck ?_ hMem
              intro j sv hj
              cases j with
              | zero => simp at hj; subst hj; rfl
              | succ j => exact hEnv j sv hj
          · simp at hStep
        | cmp pred w =>
          cases pred <;> cases w <;> try (simp [stepNetOp] at hStep)
          · -- ult
            rcases argVars with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp at hStep)
            split at hStep
            · rename_i t1 s1 t2 s2 ha hb
              injection hStep with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              have ⟨hs1, ht1, haV⟩ := hEnv a _ ha
              have ⟨hs2, ht2, hbV⟩ := hEnv b _ hb
              refine buf_step_pure_val (v := .bool (decide (
                ((applyCompNet BitVec.toNat (net.take t1) (xs0.take n))[s1]'(by rw [applyCompNet_length, hTakeLen]; exact hs1)).toNat <
                ((applyCompNet BitVec.toNat (net.take t2) (xs0.take n))[s2]'(by rw [applyCompNet_length, hTakeLen]; exact hs2)).toNat))) ?_ ?_
              · simp only [evalCorePureOp, envGetList, List.map, haV, hbV]
                rfl
              · refine ih hCheck ?_ hMem
                intro j sv hj
                cases j with
                | zero => simp at hj; subst hj; exact ⟨hs1, hs2, ht1, ht2, rfl⟩
                | succ j => exact hEnv j sv hj
            · simp at hStep
          · -- ugt
            rcases argVars with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp at hStep)
            split at hStep
            · rename_i t1 s1 t2 s2 ha hb
              injection hStep with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              have ⟨hs1, ht1, haV⟩ := hEnv a _ ha
              have ⟨hs2, ht2, hbV⟩ := hEnv b _ hb
              refine buf_step_pure_val (v := .bool (decide (
                ((applyCompNet BitVec.toNat (net.take t2) (xs0.take n))[s2]'(by rw [applyCompNet_length, hTakeLen]; exact hs2)).toNat <
                ((applyCompNet BitVec.toNat (net.take t1) (xs0.take n))[s1]'(by rw [applyCompNet_length, hTakeLen]; exact hs1)).toNat))) ?_ ?_
              · simp only [evalCorePureOp, envGetList, List.map, haV, hbV]
                rfl
              · refine ih hCheck ?_ hMem
                intro j sv hj
                cases j with
                | zero => simp at hj; subst hj; exact ⟨hs1, hs2, ht1, ht2, rfl⟩
                | succ j => exact hEnv j sv hj
            · simp at hStep
        | select ty =>
          cases ty with
          | int w =>
            cases w <;> try (simp [stepNetOp] at hStep)
            rcases argVars with _ | ⟨c, _ | ⟨t, _ | ⟨f, _ | _⟩⟩⟩ <;> try (simp at hStep)
            split at hStep
            · -- cmpUgt
              rename_i t1 s1 t2 s2 t1' s1' t2' s2' hc ht hf
              split at hStep
              · rename_i hEqVars
                rcases hEqVars with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
                split at hStep
                · rename_i k lo hi hFind
                  injection hStep with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                  have ⟨hne, hlo, hhi, hk, hnk1, hnk2, hU1, hU2⟩ := findNetStep_spec hFind
                  have ⟨hs1, hs2, ht1, ht2, hcV⟩ := hEnv c _ hc
                  have ⟨_, _, htV⟩ := hEnv t _ ht
                  have ⟨_, _, hfV⟩ := hEnv f _ hf
                  have hloLt : lo < n := by omega
                  have hhiLt : hi < n := by omega
                  have hEq1 := applyCompNet_unchanged BitVec.toNat net (xs0.take n) hU1 (by rw [hTakeLen]; exact hs1)
                  have hEq2 := applyCompNet_unchanged BitVec.toNat net (xs0.take n) hU2 (by rw [hTakeLen]; exact hs2)
                  have hValEq : (if decide (
                      ((applyCompNet BitVec.toNat (net.take t2) (xs0.take n))[s2]'(by rw [applyCompNet_length, hTakeLen]; exact hs2)).toNat <
                      ((applyCompNet BitVec.toNat (net.take t1) (xs0.take n))[s1]'(by rw [applyCompNet_length, hTakeLen]; exact hs1)).toNat) then
                      Val.int .w64 ((applyCompNet BitVec.toNat (net.take t1) (xs0.take n))[s1]'(by rw [applyCompNet_length, hTakeLen]; exact hs1))
                    else
                      Val.int .w64 ((applyCompNet BitVec.toNat (net.take t2) (xs0.take n))[s2]'(by rw [applyCompNet_length, hTakeLen]; exact hs2))) =
                    Val.int .w64 ((applyCompNet BitVec.toNat (net.take (k + 1)) (xs0.take n))[hi]'(by rw [applyCompNet_length, hTakeLen]; exact hhiLt)) := by
                    rw [hEq1, hEq2]
                    have hStepK := applyCompNet_take_succ BitVec.toNat net (xs0.take n) hk
                    simp only [hStepK, hnk1, hnk2]
                    rw [cswapAt_getElem_self BitVec.toNat _ (by rw [applyCompNet_length, hTakeLen]; exact hloLt)
                      (by rw [applyCompNet_length, hTakeLen]; exact hhiLt)
                      (by rw [applyCompNet_length, hTakeLen]; exact hhiLt) (by omega)]
                    have hhiNeLo : hi ≠ lo := by omega
                    simp only [hhiNeLo, ↓reduceIte]
                    have hMax : (if ((applyCompNet BitVec.toNat (net.take k) (xs0.take n))[s2]'(by rw [applyCompNet_length, hTakeLen]; exact hs2)).toNat <
                        ((applyCompNet BitVec.toNat (net.take k) (xs0.take n))[s1]'(by rw [applyCompNet_length, hTakeLen]; exact hs1)).toNat then
                        (applyCompNet BitVec.toNat (net.take k) (xs0.take n))[s1]'(by rw [applyCompNet_length, hTakeLen]; exact hs1)
                      else
                        (applyCompNet BitVec.toNat (net.take k) (xs0.take n))[s2]'(by rw [applyCompNet_length, hTakeLen]; exact hs2)) =
                      cmax BitVec.toNat
                        ((applyCompNet BitVec.toNat (net.take k) (xs0.take n))[lo]'(by rw [applyCompNet_length, hTakeLen]; exact hloLt))
                        ((applyCompNet BitVec.toNat (net.take k) (xs0.take n))[hi]'(by rw [applyCompNet_length, hTakeLen]; exact hhiLt)) := by
                      change cmax BitVec.toNat _ _ = _
                      by_cases hltS : s1 < s2
                      · have h1 : lo = s1 := by omega
                        have h2 : hi = s2 := by omega
                        subst h1 h2; rfl
                      · have h1 : lo = s2 := by omega
                        have h2 : hi = s1 := by omega
                        subst h1 h2; exact cmax_bv64_comm _ _
                    by_cases hCmp : ((applyCompNet BitVec.toNat (net.take k) (xs0.take n))[s2]'(by rw [applyCompNet_length, hTakeLen]; exact hs2)).toNat <
                        ((applyCompNet BitVec.toNat (net.take k) (xs0.take n))[s1]'(by rw [applyCompNet_length, hTakeLen]; exact hs1)).toNat
                    · simp only [hCmp, decide_true, ↓reduceIte] at hMax ⊢; exact congrArg (Val.int .w64) hMax
                    · simp only [hCmp, decide_false, Bool.false_eq_true, ↓reduceIte] at hMax ⊢; exact congrArg (Val.int .w64) hMax
                  refine buf_step_pure_val (v := .int .w64 ((applyCompNet BitVec.toNat (net.take (k + 1)) (xs0.take n))[hi]'(by rw [applyCompNet_length, hTakeLen]; exact hhiLt))) ?_ ?_
                  · simp only [evalCorePureOp, envGetList, List.map, hcV, htV, hfV, argAt, Val.asBool,
                      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                    rw [hValEq]
                    rfl
                  · refine ih hCheck ?_ hMem
                    intro j sv hj
                    cases j with
                    | zero => simp at hj; subst hj; exact ⟨hhiLt, by omega, rfl⟩
                    | succ j => exact hEnv j sv hj
                · simp at hStep
              · simp at hStep
            · -- cmpUlt
              rename_i t1 s1 t2 s2 t1' s1' t2' s2' hc ht hf
              split at hStep
              · rename_i hEqVars
                rcases hEqVars with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
                split at hStep
                · rename_i k lo hi hFind
                  injection hStep with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                  have ⟨hne, hlo, hhi, hk, hnk1, hnk2, hU1, hU2⟩ := findNetStep_spec hFind
                  have ⟨hs1, hs2, ht1, ht2, hcV⟩ := hEnv c _ hc
                  have ⟨_, _, htV⟩ := hEnv t _ ht
                  have ⟨_, _, hfV⟩ := hEnv f _ hf
                  have hloLt : lo < n := by omega
                  have hhiLt : hi < n := by omega
                  have hEq1 := applyCompNet_unchanged BitVec.toNat net (xs0.take n) hU1 (by rw [hTakeLen]; exact hs1)
                  have hEq2 := applyCompNet_unchanged BitVec.toNat net (xs0.take n) hU2 (by rw [hTakeLen]; exact hs2)
                  have hValEq : (if decide (
                      ((applyCompNet BitVec.toNat (net.take t1) (xs0.take n))[s1]'(by rw [applyCompNet_length, hTakeLen]; exact hs1)).toNat <
                      ((applyCompNet BitVec.toNat (net.take t2) (xs0.take n))[s2]'(by rw [applyCompNet_length, hTakeLen]; exact hs2)).toNat) then
                      Val.int .w64 ((applyCompNet BitVec.toNat (net.take t1) (xs0.take n))[s1]'(by rw [applyCompNet_length, hTakeLen]; exact hs1))
                    else
                      Val.int .w64 ((applyCompNet BitVec.toNat (net.take t2) (xs0.take n))[s2]'(by rw [applyCompNet_length, hTakeLen]; exact hs2))) =
                    Val.int .w64 ((applyCompNet BitVec.toNat (net.take (k + 1)) (xs0.take n))[lo]'(by rw [applyCompNet_length, hTakeLen]; exact hloLt)) := by
                    rw [hEq1, hEq2]
                    have hStepK := applyCompNet_take_succ BitVec.toNat net (xs0.take n) hk
                    simp only [hStepK, hnk1, hnk2]
                    rw [cswapAt_getElem_self BitVec.toNat _ (by rw [applyCompNet_length, hTakeLen]; exact hloLt)
                      (by rw [applyCompNet_length, hTakeLen]; exact hhiLt)
                      (by rw [applyCompNet_length, hTakeLen]; exact hloLt) (by omega)]
                    simp only [↓reduceIte]
                    have hMin : (if ((applyCompNet BitVec.toNat (net.take k) (xs0.take n))[s1]'(by rw [applyCompNet_length, hTakeLen]; exact hs1)).toNat <
                        ((applyCompNet BitVec.toNat (net.take k) (xs0.take n))[s2]'(by rw [applyCompNet_length, hTakeLen]; exact hs2)).toNat then
                        (applyCompNet BitVec.toNat (net.take k) (xs0.take n))[s1]'(by rw [applyCompNet_length, hTakeLen]; exact hs1)
                      else
                        (applyCompNet BitVec.toNat (net.take k) (xs0.take n))[s2]'(by rw [applyCompNet_length, hTakeLen]; exact hs2)) =
                      cmin BitVec.toNat
                        ((applyCompNet BitVec.toNat (net.take k) (xs0.take n))[lo]'(by rw [applyCompNet_length, hTakeLen]; exact hloLt))
                        ((applyCompNet BitVec.toNat (net.take k) (xs0.take n))[hi]'(by rw [applyCompNet_length, hTakeLen]; exact hhiLt)) := by
                      rw [cmin_bv64_eq_ite]
                      by_cases hltS : s1 < s2
                      · have h1 : lo = s1 := by omega
                        have h2 : hi = s2 := by omega
                        subst h1 h2; rfl
                      · have h1 : lo = s2 := by omega
                        have h2 : hi = s1 := by omega
                        subst h1 h2; exact cmin_bv64_comm _ _
                    by_cases hCmp : ((applyCompNet BitVec.toNat (net.take k) (xs0.take n))[s1]'(by rw [applyCompNet_length, hTakeLen]; exact hs1)).toNat <
                        ((applyCompNet BitVec.toNat (net.take k) (xs0.take n))[s2]'(by rw [applyCompNet_length, hTakeLen]; exact hs2)).toNat
                    · simp only [hCmp, decide_true, ↓reduceIte] at hMin ⊢; exact congrArg (Val.int .w64) hMin
                    · simp only [hCmp, decide_false, Bool.false_eq_true, ↓reduceIte] at hMin ⊢; exact congrArg (Val.int .w64) hMin
                  refine buf_step_pure_val (v := .int .w64 ((applyCompNet BitVec.toNat (net.take (k + 1)) (xs0.take n))[lo]'(by rw [applyCompNet_length, hTakeLen]; exact hloLt))) ?_ ?_
                  · simp only [evalCorePureOp, envGetList, List.map, hcV, htV, hfV, argAt, Val.asBool,
                      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                    rw [hValEq]
                    rfl
                  · refine ih hCheck ?_ hMem
                    intro j sv hj
                    cases j with
                    | zero => simp at hj; subst hj; exact ⟨hloLt, by omega, rfl⟩
                    | succ j => exact hEnv j sv hj
                · simp at hStep
              · simp at hStep
            · simp at hStep
          | _ => simp [stepNetOp] at hStep
        | _ => simp [stepNetOp] at hStep
      | load w addrVar =>
        cases w <;> try (simp [stepNetOp] at hStep)
        split at hStep
        · rename_i o ha
          split at hStep
          · rename_i hcond
            injection hStep with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            rcases hcond with ⟨⟨hmod, hlt⟩, hNotW⟩
            have haV := hEnv addrVar _ ha
            simp only [netValMatches] at haV
            have hoEq : o = 8 * (o / 8) := by omega
            have hCurLen := hMem.2.1
            have hWLen := hMem.1
            have hWFalse : written[o / 8]'(by omega) = false := by
              rw [List.getElem?_eq_getElem (by omega)] at hNotW
              exact Option.some.inj hNotW
            have hCurEq : cur[o / 8]'(by omega) = xs0[o / 8]'(by omega) := by
              have h := hMem.2.2.1 (o / 8) hlt
              simpa [hWFalse] using h
            refine buf_step_load_at 0 (v := .int .w64 (cur[o / 8]'(by omega)))
              (by rw [haV]) rfl
              (bufCell_read_u64List_addr subPtr (subPtr + BitVec.ofNat 64 o) .full cur
                (by congr 2) (by omega) (by omega)) ?_
            refine ih hCheck ?_ hMem
            intro j sv hj
            cases j with
            | zero =>
              simp at hj; subst hj
              refine ⟨hlt, Nat.zero_le _, ?_⟩
              simp [applyCompNet, hCurEq]
            | succ j => exact hEnv j sv hj
          · simp at hStep
        · simp at hStep
      | store w addrVar valVar =>
        cases w <;> try (simp [stepNetOp] at hStep)
        split at hStep
        · rename_i o t s ha hv
          split at hStep
          · rename_i hcond
            injection hStep with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            rcases hcond with ⟨⟨⟨hmod, hdiv⟩, hlt⟩, hUnch⟩
            have haV := hEnv addrVar _ ha
            have ⟨hs, ht, hvV⟩ := hEnv valVar _ hv
            simp only [netValMatches] at haV
            have hoEq : o = 8 * s := by omega
            have hCurLen := hMem.2.1
            have hWLen := hMem.1
            have hEqFin := applyCompNet_unchanged BitVec.toNat net (xs0.take n) hUnch (by rw [hTakeLen]; exact hs)
            simp only [List.take_length] at hEqFin
            have hvFin : envGet env valVar = .int .w64 ((applyCompNet BitVec.toNat net (xs0.take n))[s]'(by rw [applyCompNet_length, hTakeLen]; exact hs)) := by
              rw [hvV, hEqFin]
            have hWriteCell := bufCell_write_u64List_addr subPtr (subPtr + BitVec.ofNat 64 o) cur
              ((applyCompNet BitVec.toNat net (xs0.take n))[s]'(by rw [applyCompNet_length, hTakeLen]; exact hs))
              (by rw [hoEq]) (by omega) (by omega)
            refine buf_step_store_at 0 (by rw [haV]) hvFin rfl hWriteCell ?_
            simp only [BufMem.replaceAt_zero, List.singleton_append]
            refine ih hCheck hEnv ?_
            refine ⟨by simp [hWLen], by simp [hCurLen], ?_, ?_⟩
            · intro i hi
              by_cases his : i = s
              · subst his; simp [List.getElem_set_self]
              · rw [List.getElem_set_ne (Ne.symm his), List.getElem_set_ne (Ne.symm his)]
                exact hMem.2.2.1 i hi
            · intro i hlo hi
              rw [List.getElem_set_ne (by omega)]
              exact hMem.2.2.2 i hlo hi
          · simp at hStep
        · simp at hStep
      | undef _ => simp [stepNetOp] at hStep
      | assert _ => simp [stepNetOp] at hStep
      | loadAtm _ _ _ => simp [stepNetOp] at hStep
      | storeAtm _ _ _ _ => simp [stepNetOp] at hStep
      | rmwAtm _ _ _ _ _ => simp [stepNetOp] at hStep
      | casAtm _ _ _ _ _ => simp [stepNetOp] at hStep
      | loadExcl _ _ _ => simp [stepNetOp] at hStep
      | storeExcl _ _ _ _ => simp [stepNetOp] at hStep
      | call _ _ _ => simp [stepNetOp] at hStep
      | callInd _ _ _ => simp [stepNetOp] at hStep
      | syscall _ _ => simp [stepNetOp] at hStep
      | isaRaw _ _ => simp [stepNetOp] at hStep

private theorem bufReaches_of_checkNetBlock {fn : V4Fn} {bid tgt : BlockId} {blk : V4Block}
    (hBlk : fn.blocks[bid]? = some blk)
    {n baseParam : Nat} {net : List (Nat × Nat)}
    {expectedOut : List NetSVal}
    (hCheck : checkNetBlock n baseParam net blk tgt expectedOut = true)
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {args : List Val} (hArgsLen : args.length = blk.params.length)
    {subPtr : BitVec 64} (hBase : args[baseParam]? = some (.int .w64 subPtr))
    {xs0 : List (BitVec 64)} (hn : n ≤ xs0.length) (hBound : 8 * xs0.length ≤ 2 ^ 64)
    {restCells : BufMem} {Stop : StepOutcome → BufMem → Prop}
    {outArgs : List Val}
    (hOutLen : outArgs.length = expectedOut.length)
    (hOutEq : ∀ (i : Nat) (hi : i < expectedOut.length),
        match expectedOut[i] with
        | .param p => args[p]? = some (outArgs[i]'(by omega))
        | .ptrOff o => outArgs[i]'(by omega) = .int .w64 (subPtr + BitVec.ofNat 64 o)
        | .const64 c => outArgs[i]'(by omega) = .int .w64 c
        | _ => False)
    (hCont : BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tgt outArgs []
      (BufCell.init subPtr .full (u64ListBytes (applyCompNet BitVec.toNat net (xs0.take n) ++ xs0.drop n)) :: restCells)) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bid args []
      (BufCell.init subPtr .full (u64ListBytes xs0) :: restCells) := by
  unfold checkNetBlock at hCheck
  dsimp only at hCheck
  split at hCheck
  · rename_i senv' written' hOps
    simp only [Bool.and_eq_true, List.all_eq_true, id_eq] at hCheck
    rcases hCheck with ⟨hAllW, hTerm⟩
    cases hBlkTerm : blk.term with
    | br t argVars =>
      simp only [hBlkTerm, Bool.and_eq_true, beq_iff_eq] at hTerm
      rcases hTerm with ⟨rfl, hArgMap⟩
      refine BufReaches.step_blk_eq hBlk (promoteBlock_ops_empty Mem2RegPlan.empty bid blk rfl rfl) ?_
      have hInitEnv : ∀ (j : Nat) sv,
          (((List.range blk.params.length).reverse.map fun i =>
              if i == baseParam then NetSVal.ptrOff 0 else .param i))[j]? = some sv →
          netValMatches n net args subPtr (xs0.take n) (List.length_take_of_le hn) sv (envGet args.reverse j) := by
        intro j sv hj
        by_cases hjlt : j < blk.params.length
        · have hrev : (List.range blk.params.length).reverse[j]? = some (blk.params.length - 1 - j) := by
            rw [List.getElem?_reverse (by rw [List.length_range]; exact hjlt)]
            simp only [List.length_range]
            exact List.getElem?_range (by omega)
          simp only [List.getElem?_map, hrev, Option.map_some, Option.some.injEq] at hj
          subst hj
          have hEnvGet : envGet args.reverse j = args[blk.params.length - 1 - j]'(by omega) := by
            simp only [envGet, List.getD_eq_getElem?_getD,
              List.getElem?_reverse (by rw [hArgsLen]; exact hjlt), hArgsLen]
            rw [List.getElem?_eq_getElem (by omega)]
            rfl
          split
          · rename_i hbp
            simp only [beq_iff_eq] at hbp
            rw [hEnvGet]
            have hBase' : args[blk.params.length - 1 - j]'(by omega) = .int .w64 subPtr := by
              rw [← hbp, List.getElem?_eq_getElem (by omega)] at hBase
              exact Option.some.inj hBase
            simp [netValMatches, hBase']
          · simp only [netValMatches, hEnvGet]
            rw [List.getElem?_eq_getElem (by omega)]
        · have hnone : (((List.range blk.params.length).reverse.map fun i =>
              if i == baseParam then NetSVal.ptrOff 0 else .param i))[j]? = none :=
            List.getElem?_eq_none (by simp; omega)
          rw [hnone] at hj; simp at hj
      have hInitMem : netMemMatches n net xs0 xs0 (List.replicate n false) hn := by
        refine ⟨by simp, rfl, ?_, fun _ _ _ => rfl⟩
        intro i hi; simp
      refine checkNetOps_sound hn hBound hOps hInitEnv hInitMem ?_
      intro env' cur' hEnv' hMem'
      have hCurEq : cur' = applyCompNet BitVec.toNat net (xs0.take n) ++ xs0.drop n := by
        have hCurLen := hMem'.2.1
        apply List.ext_getElem
        · rw [hCurLen, List.length_append, applyCompNet_length, List.length_take_of_le hn, List.length_drop]
          omega
        · intro i h1 h2
          by_cases hi : i < n
          · have hWTrue : written'[i]'(by rw [hMem'.1]; exact hi) = true :=
              hAllW _ (List.getElem_mem _)
            have h := hMem'.2.2.1 i hi
            simp only [hWTrue, ↓reduceIte] at h
            rw [h, List.getElem_append_left (by rw [applyCompNet_length, List.length_take_of_le hn]; exact hi)]
          · have h := hMem'.2.2.2 i (by omega) (by omega)
            rw [h, List.getElem_append_right (by rw [applyCompNet_length, List.length_take_of_le hn]; omega)]
            simp [applyCompNet_length, List.length_take_of_le hn]
            congr 1; omega
      have hVsEq : envGetList env' argVars = outArgs := by
        have hLenEq : argVars.length = outArgs.length := by
          have := congrArg List.length hArgMap
          simp only [List.length_map] at this
          omega
        apply List.ext_getElem (by simp [envGetList, hLenEq])
        intro i h1 h2
        simp only [envGetList, List.getElem_map]
        have hiE : i < expectedOut.length := by omega
        have hiA : i < argVars.length := by omega
        have hAt : senv'[argVars[i]'hiA]? = some (expectedOut[i]'hiE) := by
          have hG := congrArg (fun l => l[i]?) hArgMap
          simp only [List.getElem?_map, List.getElem?_eq_getElem hiA, List.getElem?_eq_getElem hiE,
            Option.map_some, Option.some.injEq] at hG
          exact hG
        have hM := hEnv' _ _ hAt
        have hO := hOutEq i hiE
        cases hSV : expectedOut[i] with
        | param p =>
          rw [hSV] at hM hO
          simp only [netValMatches] at hM
          rw [hO] at hM
          exact Option.some.inj hM.symm
        | ptrOff o =>
          rw [hSV] at hM hO
          simp only [netValMatches] at hM
          rw [hM, hO]
        | const64 c =>
          rw [hSV] at hM hO
          simp only [netValMatches] at hM
          rw [hM, hO]
        | wire _ _ => rw [hSV] at hO; exact False.elim hO
        | cmpUgt _ _ _ _ => rw [hSV] at hO; exact False.elim hO
        | cmpUlt _ _ _ _ => rw [hSV] at hO; exact False.elim hO
      rw [hBlkTerm, hCurEq]
      simp only [evalPromotedTerm, hVsEq]
      exact BufFuncMReaches.ret hCont
    | condBr _ _ _ _ _ => simp [hBlkTerm] at hTerm
    | switch _ _ _ => simp [hBlkTerm] at hTerm
    | ret _ => simp [hBlkTerm] at hTerm
    | tailCall _ _ _ => simp [hBlkTerm] at hTerm
    | tailCallInd _ _ _ => simp [hBlkTerm] at hTerm
    | unreachable => simp [hBlkTerm] at hTerm
  · simp at hCheck

private theorem sort13_check :
    checkNetBlock 13 2 Pure.sort13Pairs (quicksortU64_l2.blocks[4]'(by decide)) 8
      [.param 0, .param 1, .ptrOff 0, .param 3, .const64 13#64, .param 4, .param 5] = true := by
  decide +kernel

private theorem sort9_check :
    checkNetBlock 9 2 Pure.sort9Pairs (quicksortU64_l2.blocks[6]'(by decide)) 8
      [.param 0, .param 1, .ptrOff 0, .param 3, .const64 9#64, .param 4, .param 5] = true := by
  decide +kernel

/-! ## Section 3: Insertion Sort (`blk 8..21 -> blk 10`) & Single-Half Sort (`blk 3 -> blk 10`) -/

private theorem bv64_add_ofNat_inj {base : BitVec 64} {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    base + BitVec.ofNat 64 a = base + BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have h1 : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
      have := congrArg (fun x => x - base) h
      simpa using this
    have h2 := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat] at h2
    omega
  · rintro rfl; rfl

private theorem bv64_add_neg8_eq {base : BitVec 64} {k : Nat} (hk : 1 ≤ k) (_hBound : 8 * k < 2 ^ 64) :
    (base + BitVec.ofNat 64 (8 * k)) + 0xfffffffffffffff8#64 = base + BitVec.ofNat 64 (8 * (k - 1)) := by
  have h1 : BitVec.ofNat 64 (8 * k) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * (k - 1)) := by
    have hkEq : 8 * k = 8 * (k - 1) + 8 := by omega
    have h0 : BitVec.ofNat 64 8 + (0xfffffffffffffff8#64 : BitVec 64) = 0#64 := rfl
    rw [hkEq, BitVec.ofNat_add, BitVec.add_assoc, h0, BitVec.add_zero]
  rw [BitVec.add_assoc, h1]

private theorem bv64_add_neg16_eq {base : BitVec 64} {k : Nat} (hk : 2 ≤ k) (_hBound : 8 * k < 2 ^ 64) :
    (base + BitVec.ofNat 64 (8 * k)) + 0xfffffffffffffff0#64 = base + BitVec.ofNat 64 (8 * (k - 2)) := by
  have h1 : BitVec.ofNat 64 (8 * k) + 0xfffffffffffffff0#64 = BitVec.ofNat 64 (8 * (k - 2)) := by
    have hkEq : 8 * k = 8 * (k - 2) + 16 := by omega
    have h0 : BitVec.ofNat 64 16 + (0xfffffffffffffff0#64 : BitVec 64) = 0#64 := rfl
    rw [hkEq, BitVec.ofNat_add, BitVec.add_assoc, h0, BitVec.add_zero]
  rw [BitVec.add_assoc, h1]

private theorem bv64_sub8_eq {k : Nat} (hk : 1 ≤ k) (hBound : 8 * k < 2 ^ 64) :
    BitVec.ofNat 64 (8 * k) - 8#64 = BitVec.ofNat 64 (8 * (k - 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem bv64_add8_eq {k : Nat} (_hBound : 8 * (k + 1) < 2 ^ 64) :
    BitVec.ofNat 64 (8 * k) + 8#64 = BitVec.ofNat 64 (8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv64_add_add8_eq {base : BitVec 64} {k : Nat} (hBound : 8 * (k + 1) < 2 ^ 64) :
    (base + BitVec.ofNat 64 (8 * k)) + 8#64 = base + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc, bv64_add8_eq hBound]

/-- Store `cur` into `dst` (`blk 15 -> blk 16`) and advance outer loop (`blk 16 -> blk 10 | blk 17`). -/
private theorem ins_store_finish_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {midPtr half subPtr ptr len : BitVec 64} {xs0 xs : List (BitVec 64)}
    {hole stop : Nat} {cur : BitVec 64} {restCells : BufMem}
    {Stop : StepOutcome → BufMem → Prop}
    (hSubLen : xs.length ≤ 32) (hStopLt : stop < xs.length) (hHoleLe : hole ≤ stop)
    (hInv : InsShiftHoleInv BitVec.toNat xs0 xs cur hole stop)
    (hDone : hole = 0 ∨ ∀ hlt : hole - 1 < xs.length, (xs[hole - 1]'hlt).toNat ≤ cur.toNat)
    (hBlk10 : ∀ xs', xs'.Perm xs0 → xs'.length = xs.length →
      Driftsort.SortedByKey BitVec.toNat (xs'.take (stop + 1)) →
      stop + 1 = xs.length →
      BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls Stop
        10 [.int .w64 midPtr, .int .w64 half, .int .w64 subPtr, .int .w64 ptr, .int .w64 len] []
        (BufCell.init subPtr .full (u64ListBytes xs') :: restCells))
    (hBlk17 : ∀ xs', xs'.Perm xs0 → xs'.length = xs.length →
      Driftsort.SortedByKey BitVec.toNat (xs'.take (stop + 1)) →
      stop + 1 < xs.length →
      BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls Stop
        17 [.int .w64 midPtr, .int .w64 half, .int .w64 subPtr,
            .int .w64 (subPtr + BitVec.ofNat 64 (8 * xs.length)),
            .int .w64 (BitVec.ofNat 64 (8 * (stop + 1))),
            .int .w64 (subPtr + BitVec.ofNat 64 (8 * (stop + 1))),
            .int .w64 ptr, .int .w64 len] []
        (BufCell.init subPtr .full (u64ListBytes xs') :: restCells)) :
    BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls Stop
      15 [.int .w64 midPtr, .int .w64 half, .int .w64 subPtr,
          .int .w64 (subPtr + BitVec.ofNat 64 (8 * xs.length)),
          .int .w64 (BitVec.ofNat 64 (8 * stop)),
          .int .w64 (subPtr + BitVec.ofNat 64 (8 * stop)),
          .int .w64 cur,
          .int .w64 (subPtr + BitVec.ofNat 64 (8 * hole)),
          .int .w64 ptr, .int .w64 len] []
      (BufCell.init subPtr .full (u64ListBytes xs) :: restCells) := by
  have ⟨hPerm, hSorted⟩ := insShiftHole_finish hInv hDone
  have hLenSet : (xs.set hole cur).length = xs.length := List.length_set
  -- blk 15: store cur at subPtr + 8 * hole, br 16
  buf_enter
  buf_store 0
  · exact bufCell_write_u64List_addr subPtr (subPtr + BitVec.ofNat 64 (8 * hole)) xs cur
      rfl (by omega) (by omega)
  simp only [List.singleton_append]
  buf_br
  -- blk 16: curPtr += 8, off += 8, cmp eq curPtr' endPtr -> 10 | 17
  buf_enter
  buf_pure
  have hCur' : (subPtr + BitVec.ofNat 64 (8 * stop)) + 8#64 = subPtr + BitVec.ofNat 64 (8 * (stop + 1)) :=
    bv64_add_add8_eq (by omega)
  have hOff' : BitVec.ofNat 64 (8 * stop) + 8#64 = BitVec.ofNat 64 (8 * (stop + 1)) :=
    bv64_add8_eq (by omega)
  buf_branch
  · rename_i hEq
    simp only [beq_iff_eq] at hEq
    have hEq' : stop + 1 = xs.length := by
      rw [hCur'] at hEq
      have := (bv64_add_ofNat_inj (base := subPtr) (by omega) (by omega)).mp hEq
      omega
    exact hBlk10 (xs.set hole cur) hPerm hLenSet hSorted hEq'
  · rename_i hNe
    simp only [beq_iff_eq] at hNe
    have hLt' : stop + 1 < xs.length := by
      rw [hCur'] at hNe
      have : stop + 1 ≠ xs.length := fun h => hNe (by rw [h])
      omega
    rw [hCur', hOff']
    exact hBlk17 (xs.set hole cur) hPerm hLenSet hSorted hLt'

/-- Inner shift loop (`blk 19 -> blk 14/20/21 -> blk 15 -> blk 16 -> blk 10 | blk 17`). -/
private theorem ins_inner_loop_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {midPtr half subPtr ptr len : BitVec 64} {xs0 : List (BitVec 64)}
    {stop : Nat} {cur : BitVec 64} {restCells : BufMem}
    {Stop : StepOutcome → BufMem → Prop}
    (hLen0 : xs0.length ≤ 32) (hStopPos : 0 < stop) (hStopLt : stop < xs0.length)
    (hBlk10 : ∀ xs', xs'.Perm xs0 → xs'.length = xs0.length →
      Driftsort.SortedByKey BitVec.toNat (xs'.take (stop + 1)) →
      stop + 1 = xs0.length →
      BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls Stop
        10 [.int .w64 midPtr, .int .w64 half, .int .w64 subPtr, .int .w64 ptr, .int .w64 len] []
        (BufCell.init subPtr .full (u64ListBytes xs') :: restCells))
    (hBlk17 : ∀ xs', xs'.Perm xs0 → xs'.length = xs0.length →
      Driftsort.SortedByKey BitVec.toNat (xs'.take (stop + 1)) →
      stop + 1 < xs0.length →
      BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls Stop
        17 [.int .w64 midPtr, .int .w64 half, .int .w64 subPtr,
            .int .w64 (subPtr + BitVec.ofNat 64 (8 * xs0.length)),
            .int .w64 (BitVec.ofNat 64 (8 * (stop + 1))),
            .int .w64 (subPtr + BitVec.ofNat 64 (8 * (stop + 1))),
            .int .w64 ptr, .int .w64 len] []
        (BufCell.init subPtr .full (u64ListBytes xs') :: restCells)) :
    ∀ (h : Nat) (xs : List (BitVec 64))
      (_hh1 : 1 ≤ h) (_hhLe : h ≤ stop) (hLen : xs.length = xs0.length),
      (∀ (hlt : h - 1 < xs.length), cur.toNat < (xs[h - 1]'hlt).toNat) →
      (h < stop → InsShiftHoleInv BitVec.toNat xs0 xs cur h stop) →
      (h = stop → xs.Perm xs0 ∧ Driftsort.SortedByKey BitVec.toNat (xs.take stop) ∧ xs[stop]'(by omega) = cur) →
      BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls Stop
        19 [.int .w64 midPtr, .int .w64 half, .int .w64 subPtr,
            .int .w64 (subPtr + BitVec.ofNat 64 (8 * xs0.length)),
            .int .w64 (BitVec.ofNat 64 (8 * stop)),
            .int .w64 (subPtr + BitVec.ofNat 64 (8 * stop)),
            .int .w64 cur,
            .int .w64 (xs[h - 1]'(by omega)),
            .int .w64 (BitVec.ofNat 64 (8 * h)),
            .int .w64 ptr, .int .w64 len] []
        (BufCell.init subPtr .full (u64ListBytes xs) :: restCells) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro xs hh1 hhLe hLen hCmp hInvLt hInitEq
    have hInvNext : InsShiftHoleInv BitVec.toNat xs0 (xs.set h (xs[h - 1]'(by omega))) cur (h - 1) stop := by
      by_cases hEqStop : h = stop
      · subst hEqStop
        have ⟨hP, hS, hCurEq⟩ := hInitEq rfl
        have hCmp' : (xs[h]'(by omega)).toNat < (xs[h - 1]'(by omega)).toNat := by
          rw [hCurEq]; exact hCmp (by omega)
        have := insShiftHole_init hP hStopPos (by omega) hS hCmp'
        simpa [hCurEq] using this
      · have hInv := hInvLt (by omega)
        exact insShiftHole_step hInv (by omega) (hCmp (by omega))
    have hLenNext : (xs.set h (xs[h - 1]'(by omega))).length = xs0.length := by
      rw [List.length_set, hLen]
    -- blk 19: sub nextHole = 8*h - 8, cmp eq (8*h) 8, store prev at subPtr + 8*h
    buf_enter
    buf_pure
    buf_store 0
    · exact bufCell_write_u64List_addr subPtr (subPtr + BitVec.ofNat 64 (8 * h)) xs (xs[h - 1]'(by omega))
        rfl (by omega) (by omega)
    simp only [List.singleton_append]
    have hSub8 : BitVec.ofNat 64 (8 * h) - 8#64 = BitVec.ofNat 64 (8 * (h - 1)) :=
      bv64_sub8_eq hh1 (by omega)
    buf_branch
    · -- h = 1 -> blk 14 -> blk 15
      rename_i hEq8
      simp only [beq_iff_eq] at hEq8
      have hhEq1 : h = 1 := by
        have := congrArg BitVec.toNat hEq8
        simp only [BitVec.toNat_ofNat] at this
        omega
      buf_enter
      buf_pure
      have hSubZero : subPtr = subPtr + BitVec.ofNat 64 (8 * (h - 1)) := by
        rw [hhEq1]; simp
      have hSubLenNext : (xs.set h (xs[h - 1]'(by omega))).length = xs0.length := hLenNext
      have hGoal := ins_store_finish_bufReaches (symAddr := symAddr) (ab := ab) (tls := tls)
        (midPtr := midPtr) (half := half) (subPtr := subPtr) (ptr := ptr) (len := len)
        (xs0 := xs0) (xs := xs.set h (xs[h - 1]'(by omega))) (hole := h - 1) (stop := stop)
        (cur := cur) (restCells := restCells) (Stop := Stop)
        (by omega) (by omega) (by omega) hInvNext (Or.inl (by omega))
        (fun xs' hp hl hs he => hBlk10 xs' hp (by omega) hs (by omega))
        (fun xs' hp hl hs hl' => by
          rw [hSubLenNext]
          exact hBlk17 xs' hp (by omega) hs (by omega))
      rw [hSubLenNext, ← hSubZero] at hGoal
      exact hGoal
    · -- h ≥ 2 -> blk 20
      rename_i hNe8
      simp only [beq_iff_eq] at hNe8
      have hhGe2 : 2 ≤ h := by
        have hNe1 : h ≠ 1 := fun h1 => hNe8 (by rw [h1])
        omega
      rw [hSub8]
      buf_enter
      buf_pure
      have hPrevAddr : (subPtr + BitVec.ofNat 64 (8 * h)) + 0xfffffffffffffff0#64 =
          subPtr + BitVec.ofNat 64 (8 * (h - 2)) := bv64_add_neg16_eq hhGe2 (by omega)
      buf_load 0
      · exact bufCell_read_u64List_addr subPtr _ .full (xs.set h (xs[h - 1]'(by omega)))
          hPrevAddr (by omega) (by omega)
      buf_pure
      buf_branch
      · -- cur < prev' -> loop back to blk 19 with h - 1
        rename_i hLtPrev
        have hLtNat : cur.toNat < ((xs.set h (xs[h - 1]'(by omega)))[h - 2]'(by omega)).toNat := by
          simpa [BitVec.ult] using hLtPrev
        have hGetEq : (xs.set h (xs[h - 1]'(by omega)))[h - 2]'(by omega) =
            (xs.set h (xs[h - 1]'(by omega)))[h - 1 - 1]'(by omega) := by
          congr 1
        rw [hGetEq]
        exact ih (h - 1) (by omega) (xs.set h (xs[h - 1]'(by omega))) (by omega) (by omega) hLenNext
          (fun _ => by simpa [hGetEq] using hLtNat)
          (fun _ => hInvNext) (fun hEq => by omega)
      · -- prev' ≤ cur -> blk 21 -> blk 15
        rename_i hGePrev
        have hGeNat : ((xs.set h (xs[h - 1]'(by omega)))[h - 2]'(by omega)).toNat ≤ cur.toNat := by
          have : ¬ cur.toNat < ((xs.set h (xs[h - 1]'(by omega)))[h - 2]'(by omega)).toNat := by
            simpa [BitVec.ult] using hGePrev
          omega
        buf_enter
        buf_pure
        have hSubLenNext : (xs.set h (xs[h - 1]'(by omega))).length = xs0.length := hLenNext
        rw [← hSubLenNext]
        exact ins_store_finish_bufReaches (by omega) (by omega) (by omega) hInvNext
          (Or.inr fun hlt => by
            have hEq : (xs.set h (xs[h - 1]'(by omega)))[h - 1 - 1]'hlt =
                (xs.set h (xs[h - 1]'(by omega)))[h - 2]'(by omega) := by congr 1
            rw [hEq]; exact hGeNat)
          (fun xs' hp hl hs he => hBlk10 xs' hp (by omega) hs (by omega))
          (fun xs' hp hl hs hl' => by
            rw [hSubLenNext]
            exact hBlk17 xs' hp (by omega) hs (by omega))

/-- Outer insertion-sort loop (`blk 17 -> blk 10`). -/
private theorem ins_outer_loop_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {midPtr half subPtr ptr len : BitVec 64} {xs0 : List (BitVec 64)}
    {restCells : BufMem} {Stop : StepOutcome → BufMem → Prop}
    (hLen0 : xs0.length ≤ 32)
    (hDone : ∀ ys, UnstableSortedByKey BitVec.toNat xs0 ys →
      Stop (.jump 10 [.int .w64 midPtr, .int .w64 half, .int .w64 subPtr, .int .w64 ptr, .int .w64 len] [])
        (BufCell.init subPtr .full (u64ListBytes ys) :: restCells)) :
    ∀ (rem : Nat) (stop : Nat) (xs : List (BitVec 64)),
      rem = xs0.length - stop → 1 ≤ stop → stop < xs0.length → xs.length = xs0.length →
      xs.Perm xs0 → Driftsort.SortedByKey BitVec.toNat (xs.take stop) →
      BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls Stop
        17 [.int .w64 midPtr, .int .w64 half, .int .w64 subPtr,
            .int .w64 (subPtr + BitVec.ofNat 64 (8 * xs0.length)),
            .int .w64 (BitVec.ofNat 64 (8 * stop)),
            .int .w64 (subPtr + BitVec.ofNat 64 (8 * stop)),
            .int .w64 ptr, .int .w64 len] []
        (BufCell.init subPtr .full (u64ListBytes xs) :: restCells) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro stop xs hRem hStop1 hStopLt hLen hPerm hSorted
    have hPrevAddr : (subPtr + BitVec.ofNat 64 (8 * stop)) + 0xfffffffffffffff8#64 =
        subPtr + BitVec.ofNat 64 (8 * (stop - 1)) := bv64_add_neg8_eq hStop1 (by omega)
    have hCurAddr : ((subPtr + BitVec.ofNat 64 (8 * stop)) + 0xfffffffffffffff8#64) + 8#64 =
        subPtr + BitVec.ofNat 64 (8 * stop) := by
      rw [hPrevAddr, bv64_add_add8_eq (by omega)]
      congr 2; omega
    -- blk 17: load xs[stop - 1], load xs[stop], cmp uge cur prev
    buf_enter
    buf_pure
    buf_load 0
    · exact bufCell_read_u64List_addr subPtr _ .full xs hPrevAddr (by omega) (by omega)
    buf_pure
    buf_load 0
    · exact bufCell_read_u64List_addr subPtr _ .full xs hCurAddr (by omega) (by omega)
    buf_pure
    buf_branch
    · -- xs[stop] ≥ xs[stop - 1] -> blk 16
      rename_i hGe
      have hGeNat : (xs[stop - 1]'(by omega)).toNat ≤ (xs[stop]'(by omega)).toNat := by
        simpa [BitVec.ule] using hGe
      have hSorted' := insShift_outer_skip (by omega) (by omega) hSorted hGeNat
      buf_enter
      buf_pure
      have hCur' : (subPtr + BitVec.ofNat 64 (8 * stop)) + 8#64 = subPtr + BitVec.ofNat 64 (8 * (stop + 1)) :=
        bv64_add_add8_eq (by omega)
      have hOff' : BitVec.ofNat 64 (8 * stop) + 8#64 = BitVec.ofNat 64 (8 * (stop + 1)) :=
        bv64_add8_eq (by omega)
      buf_branch
      · rename_i hEq
        simp only [beq_iff_eq] at hEq
        have hEq' : stop + 1 = xs0.length := by
          rw [hCur'] at hEq
          have := (bv64_add_ofNat_inj (base := subPtr) (by omega) (by omega)).mp hEq
          omega
        have hFullSorted : Driftsort.SortedByKey BitVec.toNat xs := by
          have : xs.take (stop + 1) = xs := List.take_of_length_le (by omega)
          rwa [this] at hSorted'
        exact BufReaches.done _ _ _ _ (hDone xs ⟨hPerm, hFullSorted⟩)
      · rename_i hNe
        simp only [beq_iff_eq] at hNe
        have hLt' : stop + 1 < xs0.length := by
          rw [hCur'] at hNe
          have : stop + 1 ≠ xs0.length := fun h => hNe (by rw [h])
          omega
        rw [hCur', hOff']
        exact ih (xs0.length - (stop + 1)) (by omega) (stop + 1) xs rfl (by omega) hLt' hLen hPerm hSorted'
    · -- xs[stop] < xs[stop - 1] -> blk 18 -> blk 19
      rename_i hLt
      have hLtNat : (xs[stop]'(by omega)).toNat < (xs[stop - 1]'(by omega)).toNat := by
        have : ¬ (xs[stop - 1]'(by omega)).toNat ≤ (xs[stop]'(by omega)).toNat := by
          simpa [BitVec.ule] using hLt
        omega
      buf_enter
      buf_pure
      exact ins_inner_loop_bufReaches hLen0 (by omega) hStopLt
        (fun xs' hp hl hs he => by
          have hFullSorted : Driftsort.SortedByKey BitVec.toNat xs' := by
            have : xs'.take (stop + 1) = xs' := List.take_of_length_le (by omega)
            rwa [this] at hs
          exact BufReaches.done _ _ _ _ (hDone xs' ⟨hp, hFullSorted⟩))
        (fun xs' hp hl hs hl' =>
          ih (xs0.length - (stop + 1)) (by omega) (stop + 1) xs' rfl (by omega) hl' hl hp hs)
        stop xs hStop1 (Nat.le_refl _) hLen
        (fun _ => hLtNat) (fun h => by omega) (fun _ => ⟨hPerm, hSorted, rfl⟩)

/-- Insertion-sort entry (`blk 8 -> blk 10`). -/
private theorem blk8_to_blk10_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {midPtr half subPtr ptr len : BitVec 64} {xs0 xs : List (BitVec 64)}
    {sorted : Nat} {restCells : BufMem} {Stop : StepOutcome → BufMem → Prop}
    (hLen0 : xs0.length ≤ 32) (hLen : xs.length = xs0.length) (hPerm : xs.Perm xs0)
    (hSortLo : 1 ≤ sorted) (hSortHi : sorted ≤ xs0.length)
    (hSorted : Driftsort.SortedByKey BitVec.toNat (xs.take sorted))
    (hDone : ∀ ys, UnstableSortedByKey BitVec.toNat xs0 ys →
      Stop (.jump 10 [.int .w64 midPtr, .int .w64 half, .int .w64 subPtr, .int .w64 ptr, .int .w64 len] [])
        (BufCell.init subPtr .full (u64ListBytes ys) :: restCells)) :
    BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls Stop
      8 [.int .w64 midPtr, .int .w64 half, .int .w64 subPtr,
         .int .w64 (BitVec.ofNat 64 xs0.length),
         .int .w64 (BitVec.ofNat 64 sorted),
         .int .w64 ptr, .int .w64 len] []
      (BufCell.init subPtr .full (u64ListBytes xs) :: restCells) := by
  buf_enter
  buf_pure
  buf_branch
  · -- sorted > subLen: impossible
    rename_i hGt
    exfalso
    have : xs0.length < sorted := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hGt
      omega
    omega
  · -- blk 9: condBr (sorted == subLen) 10 13
    rename_i _
    buf_enter
    buf_branch
    · rename_i hEq
      simp only [beq_iff_eq] at hEq
      have hEqNat : sorted = xs0.length := by
        have := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat] at this
        omega
      have hFullSorted : Driftsort.SortedByKey BitVec.toNat xs := by
        have : xs.take sorted = xs := List.take_of_length_le (by omega)
        rwa [this] at hSorted
      exact BufReaches.done _ _ _ _ (hDone xs ⟨hPerm, hFullSorted⟩)
    · rename_i hNe
      simp only [beq_iff_eq] at hNe
      have hLtNat : sorted < xs0.length := by
        have : sorted ≠ xs0.length := fun h => hNe (by rw [h])
        omega
      -- blk 13 -> blk 17
      buf_enter
      buf_pure
      rw [bv64_ofNat_shl3 (by omega), bv64_ofNat_shl3 (by omega)]
      exact ins_outer_loop_bufReaches hLen0 hDone (xs0.length - sorted) sorted xs rfl hSortLo hLtNat hLen hPerm hSorted

private theorem blk6_sort9_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {midPtr half subPtr ptr len : BitVec 64} {xs : List (BitVec 64)}
    {restCells : BufMem} {Stop : StepOutcome → BufMem → Prop}
    (hGe9 : 9 ≤ xs.length) (hBound : 8 * xs.length ≤ 2 ^ 64)
    (hCont : ∀ xs9, xs9.length = xs.length → xs9.Perm xs →
      Driftsort.SortedByKey BitVec.toNat (xs9.take 9) →
      BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls Stop
        8 [.int .w64 midPtr, .int .w64 half, .int .w64 subPtr,
           .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 9),
           .int .w64 ptr, .int .w64 len] []
        (BufCell.init subPtr .full (u64ListBytes xs9) :: restCells)) :
    BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls Stop
      6 [.int .w64 midPtr, .int .w64 half, .int .w64 subPtr,
         .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 ptr, .int .w64 len] []
      (BufCell.init subPtr .full (u64ListBytes xs) :: restCells) := by
  have hBlk6 : quicksortU64_l2.blocks[6]? = some (quicksortU64_l2.blocks[6]'(by decide)) :=
    List.getElem?_eq_getElem (by decide)
  have hNet9 := Pure.sort9Net_unstable BitVec.toNat (xs := xs.take 9) (List.length_take_of_le hGe9)
  have hLen9 : (applyCompNet BitVec.toNat Pure.sort9Pairs (xs.take 9)).length = 9 := by
    rw [applyCompNet_length, List.length_take_of_le hGe9]
  refine bufReaches_of_checkNetBlock hBlk6 sort9_check rfl rfl hGe9 hBound
    (outArgs := [.int .w64 midPtr, .int .w64 half, .int .w64 subPtr,
      .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 9),
      .int .w64 ptr, .int .w64 len])
    rfl (by intro i hi; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp) ?_
  generalize hS9 : applyCompNet BitVec.toNat Pure.sort9Pairs (xs.take 9) = s9 at hNet9 hLen9 ⊢
  have hPerm : (s9 ++ xs.drop 9).Perm xs := by
    have hP := hNet9.1.append_right (xs.drop 9)
    rwa [List.take_append_drop] at hP
  have hTake : (s9 ++ xs.drop 9).take 9 = s9 := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  exact hCont (s9 ++ xs.drop 9) hPerm.length_eq hPerm (by rw [hTake]; exact hNet9.2)

private theorem blk4_sort13_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {midPtr half subPtr ptr len : BitVec 64} {xs : List (BitVec 64)}
    {restCells : BufMem} {Stop : StepOutcome → BufMem → Prop}
    (hGe13 : 13 ≤ xs.length) (hBound : 8 * xs.length ≤ 2 ^ 64)
    (hCont : ∀ xs13, xs13.length = xs.length → xs13.Perm xs →
      Driftsort.SortedByKey BitVec.toNat (xs13.take 13) →
      BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls Stop
        8 [.int .w64 midPtr, .int .w64 half, .int .w64 subPtr,
           .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 13),
           .int .w64 ptr, .int .w64 len] []
        (BufCell.init subPtr .full (u64ListBytes xs13) :: restCells)) :
    BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls Stop
      4 [.int .w64 midPtr, .int .w64 half, .int .w64 subPtr,
         .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 ptr, .int .w64 len] []
      (BufCell.init subPtr .full (u64ListBytes xs) :: restCells) := by
  have hBlk4 : quicksortU64_l2.blocks[4]? = some (quicksortU64_l2.blocks[4]'(by decide)) :=
    List.getElem?_eq_getElem (by decide)
  have hNet13 := Pure.sort13Net_unstable BitVec.toNat (xs := xs.take 13) (List.length_take_of_le hGe13)
  have hLen13 : (applyCompNet BitVec.toNat Pure.sort13Pairs (xs.take 13)).length = 13 := by
    rw [applyCompNet_length, List.length_take_of_le hGe13]
  refine bufReaches_of_checkNetBlock hBlk4 sort13_check rfl rfl hGe13 hBound
    (outArgs := [.int .w64 midPtr, .int .w64 half, .int .w64 subPtr,
      .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 13),
      .int .w64 ptr, .int .w64 len])
    rfl (by intro i hi; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp) ?_
  generalize hS13 : applyCompNet BitVec.toNat Pure.sort13Pairs (xs.take 13) = s13 at hNet13 hLen13 ⊢
  have hPerm : (s13 ++ xs.drop 13).Perm xs := by
    have hP := hNet13.1.append_right (xs.drop 13)
    rwa [List.take_append_drop] at hP
  have hTake : (s13 ++ xs.drop 13).take 13 = s13 := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  exact hCont (s13 ++ xs.drop 13) hPerm.length_eq hPerm (by rw [hTake]; exact hNet13.2)

/-- Single-half sort (`blk 3 -> blk 10`): dispatches `sort13` (`≥ 13`), `sort9` (`9..12`), or `1` (`2..8`),
    then finishes with `insertion_sort_shift_left`. -/
private theorem blk3_to_blk10_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {midPtr half subPtr ptr len : BitVec 64} {xs : List (BitVec 64)}
    {restCells : BufMem} {Stop : StepOutcome → BufMem → Prop}
    (hLo : 2 ≤ xs.length) (hHi : xs.length ≤ 17)
    (hDone : ∀ ys, UnstableSortedByKey BitVec.toNat xs ys →
      Stop (.jump 10 [.int .w64 midPtr, .int .w64 half, .int .w64 subPtr, .int .w64 ptr, .int .w64 len] [])
        (BufCell.init subPtr .full (u64ListBytes ys) :: restCells)) :
    BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls Stop
      3 [.int .w64 midPtr, .int .w64 half, .int .w64 subPtr,
         .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 ptr, .int .w64 len] []
      (BufCell.init subPtr .full (u64ListBytes xs) :: restCells) := by
  buf_enter
  buf_pure
  buf_branch
  · -- subLen ≤ 12 -> blk 5
    rename_i hLe12
    have hLe12Nat : xs.length ≤ 12 := by
      simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hLe12; omega
    buf_enter
    buf_pure
    buf_branch
    · -- subLen ≤ 8 -> blk 7 (sorted = 1) -> blk 8
      rename_i hLe8
      buf_enter
      buf_pure
      have hSort1 : Driftsort.SortedByKey BitVec.toNat (xs.take 1) := by
        cases xs with
        | nil => simp at hLo
        | cons a _ => simp
      exact blk8_to_blk10_bufReaches (by omega) rfl (List.Perm.refl xs) (by omega) (by omega) hSort1 hDone
    · -- 9 ≤ subLen ≤ 12 -> blk 6 (sort9_optimal) -> blk 8
      rename_i hGt8
      have hGe9 : 9 ≤ xs.length := by
        simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hGt8; omega
      exact blk6_sort9_bufReaches hGe9 (by omega) fun xs9 hLen9 hPerm9 hSort9 =>
        blk8_to_blk10_bufReaches (by omega) hLen9 hPerm9 (by omega) hGe9 hSort9 hDone
  · -- 13 ≤ subLen ≤ 17 -> blk 4 (sort13_optimal) -> blk 8
    rename_i hGt12
    have hGe13 : 13 ≤ xs.length := by
      simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hGt12; omega
    exact blk4_sort13_bufReaches hGe13 (by omega) fun xs13 hLen13 hPerm13 hSort13 =>
      blk8_to_blk10_bufReaches (by omega) hLen13 hPerm13 (by omega) hGe13 hSort13 hDone

/-! ## Section 4: Bidirectional Merge (`blk 52..57 -> blk 58`) -/

private theorem arm64ProgN_wpBlockTerm_of_bufReaches
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {d : Nat}
    {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop} {F : SepProp}
    {b : BlockId} {vs : List Val} {m : BufMem}
    (hReach : BufReaches (promoteFn fn Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase Stop b vs [] m)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab post tailPost onExit nb nvs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ post vals) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab post tailPost onExit b vs := by
  haveI : HasSyscallFrame (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased :=
    ⟨fun c o => (instHasSyscallFrameArm64 .erased).frame_l c o⟩
  exact wpBlockTerm_of_bufReaches_empty (A := progArchN arm64V4Arch .erased P ext cfg onExit d) hReach hJump hRet

private theorem fwdMerge_succ {α : Type} (key : α → Nat) (xs ys : List α) (k : Nat)
    (hl : (Driftsort.fwdMerge key xs ys k).1 < xs.length)
    (hr : (Driftsort.fwdMerge key xs ys k).2.1 < ys.length) :
    let f0 := Driftsort.fwdMerge key xs ys k
    Driftsort.fwdMerge key xs ys (k + 1) =
      if key (ys[f0.2.1]'hr) < key (xs[f0.1]'hl) then
        (f0.1, f0.2.1 + 1, f0.2.2 ++ [ys[f0.2.1]'hr])
      else
        (f0.1 + 1, f0.2.1, f0.2.2 ++ [xs[f0.1]'hl]) := by
  dsimp only [Driftsort.fwdMerge]
  generalize Driftsort.fwdMerge key xs ys k = r at hl hr ⊢
  rcases r with ⟨l, rr, acc⟩
  dsimp only at hl hr ⊢
  rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr]

private theorem bwdMerge_succ {α : Type} (key : α → Nat) (xs ys : List α) (k : Nat)
    (hl : (Driftsort.bwdMerge key xs ys k).1 - 1 < xs.length)
    (hr : (Driftsort.bwdMerge key xs ys k).2.1 - 1 < ys.length) :
    let b0 := Driftsort.bwdMerge key xs ys k
    Driftsort.bwdMerge key xs ys (k + 1) =
      if key (ys[b0.2.1 - 1]'hr) < key (xs[b0.1 - 1]'hl) then
        (b0.1 - 1, b0.2.1, xs[b0.1 - 1]'hl :: b0.2.2)
      else
        (b0.1, b0.2.1 - 1, ys[b0.2.1 - 1]'hr :: b0.2.2) := by
  dsimp only [Driftsort.bwdMerge]
  generalize Driftsort.bwdMerge key xs ys k = r at hl hr ⊢
  rcases r with ⟨l, rr, acc⟩
  dsimp only at hl hr ⊢
  rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr]

private theorem fwdMerge_bounds {α : Type} (key : α → Nat) (xs ys : List α)
    (k : Nat) (hkx : k ≤ xs.length) (hky : k ≤ ys.length) :
    (Driftsort.fwdMerge key xs ys k).1 + (Driftsort.fwdMerge key xs ys k).2.1 = k ∧
    (Driftsort.fwdMerge key xs ys k).2.2.length = k := by
  induction k with
  | zero => simp [Driftsort.fwdMerge]
  | succ k ih =>
    have ⟨hsum, hlen⟩ := ih (by omega) (by omega)
    rw [fwdMerge_succ key xs ys k (by omega) (by omega)]
    split <;> simp <;> omega

private theorem bwdMerge_bounds {α : Type} (key : α → Nat) (xs ys : List α)
    (k : Nat) (hkx : k ≤ xs.length) (hky : k ≤ ys.length) :
    (Driftsort.bwdMerge key xs ys k).1 ≤ xs.length ∧
    (Driftsort.bwdMerge key xs ys k).2.1 ≤ ys.length ∧
    (xs.length - (Driftsort.bwdMerge key xs ys k).1) +
      (ys.length - (Driftsort.bwdMerge key xs ys k).2.1) = k ∧
    (Driftsort.bwdMerge key xs ys k).2.2.length = k := by
  induction k with
  | zero => simp [Driftsort.bwdMerge]
  | succ k ih =>
    have ⟨hl, hr, hsum, hlen⟩ := ih (by omega) (by omega)
    rw [bwdMerge_succ key xs ys k (by omega) (by omega)]
    split <;> simp <;> omega

private theorem fwdMerge_snoc {α : Type} (key : α → Nat) (xs ys : List α) (k : Nat)
    (hkx : k < xs.length) (hky : k < ys.length) :
    let f0 := Driftsort.fwdMerge key xs ys k
    let f1 := Driftsort.fwdMerge key xs ys (k + 1)
    f1.2.2 = f0.2.2 ++ [f1.2.2[k]'(by
      have hLen : f1.2.2.length = k + 1 := (fwdMerge_bounds key xs ys (k + 1) (by omega) (by omega)).2
      omega)] := by
  have ⟨hsum, hlen⟩ := fwdMerge_bounds key xs ys k (by omega) (by omega)
  have h1 : (Driftsort.fwdMerge key xs ys k).1 < xs.length := by omega
  have h2 : (Driftsort.fwdMerge key xs ys k).2.1 < ys.length := by omega
  have hDef := fwdMerge_succ key xs ys k h1 h2
  dsimp only
  simp only [hDef]
  split <;> (rw [List.getElem_append_right (by omega)]; simp [hlen])

private theorem bwdMerge_cons {α : Type} (key : α → Nat) (xs ys : List α) (k : Nat)
    (hkx : k < xs.length) (hky : k < ys.length) :
    let b0 := Driftsort.bwdMerge key xs ys k
    let b1 := Driftsort.bwdMerge key xs ys (k + 1)
    b1.2.2 = b1.2.2[0]'(by
      have hLen : b1.2.2.length = k + 1 := (bwdMerge_bounds key xs ys (k + 1) (by omega) (by omega)).2.2.2
      omega) :: b0.2.2 := by
  have ⟨hl, hr, hsum, _⟩ := bwdMerge_bounds key xs ys k (by omega) (by omega)
  have h1 : (Driftsort.bwdMerge key xs ys k).1 - 1 < xs.length := by omega
  have h2 : (Driftsort.bwdMerge key xs ys k).2.1 - 1 < ys.length := by omega
  have hDef := bwdMerge_succ key xs ys k h1 h2
  dsimp only
  simp only [hDef]
  split <;> rfl

private theorem ptsToUninit_split_ends (base : BitVec 64) (k len : Nat)
    (hk : 2 * (k + 1) ≤ len) (hLen : len ≤ 32) :
    ptsToUninit (base + BitVec.ofNat 64 (8 * k)) (8 * (len - 2 * k)) =
      ptsToUninit (base + BitVec.ofNat 64 (8 * k)) 8 ∗
      ptsToUninit (base + BitVec.ofNat 64 (8 * (k + 1))) (8 * (len - 2 * (k + 1))) ∗
      ptsToUninit (base + BitVec.ofNat 64 (8 * (len - 1 - k))) 8 := by
  have hA : 8 * (len - 2 * k) = 8 + (8 * (len - 2 * (k + 1)) + 8) := by omega
  have hB : 8 * k + 8 = 8 * (k + 1) := by omega
  have hC : 8 * (k + 1) + 8 * (len - 2 * (k + 1)) = 8 * (len - 1 - k) := by omega
  rw [hA, ptsToUninit_split_at base (8 * k) 8 (8 * (len - 2 * (k + 1)) + 8) (by omega),
    hB, ptsToUninit_split_at base (8 * (k + 1)) (8 * (len - 2 * (k + 1))) 8 (by omega),
    hC]

private theorem arm64_interpBufMem_nil : interpBufMem arm64V4Arch.logic [] = emp := rfl

private theorem arm64_interpBufMem_cons (c : BufCell) (cs : BufMem) :
    interpBufMem arm64V4Arch.logic (c :: cs) =
      interpBufCell arm64V4Arch.logic c ∗ interpBufMem arm64V4Arch.logic cs := rfl

private theorem arm64_interpBufCell_init (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    interpBufCell arm64V4Arch.logic (.init a dq bs) = ptsTo a dq bs := rfl

private theorem arm64_interpBufCell_uninit (a : BitVec 64) (n : Nat) :
    interpBufCell arm64V4Arch.logic (.uninit a n) = ptsToUninit a n := rfl

private theorem bv64_ofNat_and_one (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& 1#64) = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.and_one_is_mod,
    Nat.mod_eq_of_lt (by omega : n % 2 < 2 ^ 64)]

private theorem bv64_add_toNat_noWrap {base : BitVec 64} {off : Nat}
    (h : base.toNat + off < 2 ^ 64) :
    (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv64_neg1_shl3 : (0xffffffffffffffff#64 : BitVec 64) <<< 3 = 0xfffffffffffffff8#64 := rfl
private theorem bv64_zero_shl3 : (0#64 : BitVec 64) <<< 3 = 0#64 := rfl
private theorem bv64_one_shl3 : (1#64 : BitVec 64) <<< 3 = 8#64 := rfl

private theorem bv64_u64_bwd_csel (a b : BitVec 64) :
    (if a.toNat > b.toNat then a else b) = if a.toNat < b.toNat then b else a := by
  by_cases h1 : a.toNat < b.toNat
  · have h2 : ¬ a.toNat > b.toNat := by omega
    simp [h1, h2]
  · by_cases h2 : a.toNat > b.toNat
    · simp [h1, h2]
    · have heq : a = b := BitVec.eq_of_toNat_eq (by omega)
      simp [heq]

private theorem u64List_getElem_append_left (xs ys : List (BitVec 64)) {i : Nat} (hi : i < xs.length) :
    (xs ++ ys)[i]'(by simp; omega) = xs[i]'hi :=
  List.getElem_append_left hi

private theorem u64List_getElem_append_right (xs ys : List (BitVec 64)) {i : Nat} (hi : i < ys.length) :
    (xs ++ ys)[xs.length + i]'(by simp; omega) = ys[i]'hi := by
  rw [List.getElem_append_right (by omega)]
  congr 1; omega

private theorem bv64_sub8_of_add {base : BitVec 64} {m : Nat} (hm : 1 ≤ m) (hBound : 8 * m < 2 ^ 64) :
    (base + BitVec.ofNat 64 (8 * m)) - 8#64 = base + BitVec.ofNat 64 (8 * (m - 1)) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, bv64_sub8_eq hm hBound]

private theorem bv64_sub8_add_neg8 {base : BitVec 64} {m : Nat} (hm : 1 ≤ m) (hBound : 8 * m < 2 ^ 64) :
    ((base + BitVec.ofNat 64 (8 * m)) - 8#64) + 0xfffffffffffffff8#64 =
      (base + BitVec.ofNat 64 (8 * (m - 1))) - 8#64 := by
  have hNeg : (0xfffffffffffffff8#64 : BitVec 64) = -8#64 := rfl
  have h1 : (base + BitVec.ofNat 64 (8 * m)) - 8#64 = base + BitVec.ofNat 64 (8 * (m - 1)) :=
    bv64_sub8_of_add hm hBound
  rw [h1, hNeg, ← BitVec.sub_eq_add_neg]

/-- Single iteration of the bidirectional merge loop (`blk 53 -> blk 53 | blk 54`) in pure `BufReaches`. -/
private theorem blk53_step_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {ptr : BitVec 64} {xs ys : List (BitVec 64)} {k : Nat}
    {Stop : StepOutcome → BufMem → Prop}
    (hMidLo : 9 ≤ xs.length) (hMidHi : xs.length ≤ 16)
    (hYsLen : ys.length = xs.length ∨ ys.length = xs.length + 1)
    (hkLt : k < xs.length) :
    let mid := xs.length
    let len := xs.length + ys.length
    let f0 := Driftsort.fwdMerge BitVec.toNat xs ys k
    let b0 := Driftsort.bwdMerge BitVec.toNat xs ys k
    let f1 := Driftsort.fwdMerge BitVec.toNat xs ys (k + 1)
    let b1 := Driftsort.bwdMerge BitVec.toNat xs ys (k + 1)
    let fwdVal := f1.2.2[k]'(by
      have hLen : f1.2.2.length = k + 1 :=
        (fwdMerge_bounds BitVec.toNat xs ys (k + 1) (by omega) (by omega)).2
      omega)
    let bwdVal := b1.2.2[0]'(by
      have hLen : b1.2.2.length = k + 1 :=
        (bwdMerge_bounds BitVec.toNat xs ys (k + 1) (by omega) (by omega)).2.2.2
      omega)
    let m1 : BufMem :=
      [BufCell.init ptr .full (u64ListBytes (xs ++ ys)),
       BufCell.init (ab 0 + BitVec.ofNat 64 (8 * k)) .full (Arm64.leBytes64 fwdVal),
       BufCell.init (ab 0 + BitVec.ofNat 64 (8 * (len - 1 - k))) .full (Arm64.leBytes64 bwdVal)]
    (k + 1 < mid →
      Stop (.jump 53
        [.int .w64 (BitVec.ofNat 64 (8 * len)),
         .int .w64 (ptr + BitVec.ofNat 64 (8 * (mid + f1.2.1))),
         .int .w64 (BitVec.ofNat 64 mid),
         .int .w64 ((ptr + BitVec.ofNat 64 (8 * (mid + b1.2.1))) - 8#64),
         .int .w64 (ptr + BitVec.ofNat 64 (8 * f1.1)),
         .int .w64 (BitVec.ofNat 64 (k + 1)),
         .int .w64 (BitVec.ofNat 64 (8 * (len - 1 - (k + 1)))),
         .int .w64 ((ptr + BitVec.ofNat 64 (8 * b1.1)) - 8#64),
         .int .w64 (ab 0),
         .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 len)] []) m1) →
    (k + 1 = mid →
      Stop (.jump 54
        [.int .w64 (BitVec.ofNat 64 (8 * len)),
         .int .w64 (ptr + BitVec.ofNat 64 (8 * (mid + f1.2.1))),
         .int .w64 ((ptr + BitVec.ofNat 64 (8 * (mid + b1.2.1))) - 8#64),
         .int .w64 (ptr + BitVec.ofNat 64 (8 * f1.1)),
         .int .w64 (BitVec.ofNat 64 (k + 1)),
         .int .w64 ((ptr + BitVec.ofNat 64 (8 * b1.1)) - 8#64),
         .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 len)] []) m1) →
    BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls Stop
      53 [.int .w64 (BitVec.ofNat 64 (8 * len)),
          .int .w64 (ptr + BitVec.ofNat 64 (8 * (mid + f0.2.1))),
          .int .w64 (BitVec.ofNat 64 mid),
          .int .w64 ((ptr + BitVec.ofNat 64 (8 * (mid + b0.2.1))) - 8#64),
          .int .w64 (ptr + BitVec.ofNat 64 (8 * f0.1)),
          .int .w64 (BitVec.ofNat 64 k),
          .int .w64 (BitVec.ofNat 64 (8 * (len - 1 - k))),
          .int .w64 ((ptr + BitVec.ofNat 64 (8 * b0.1)) - 8#64),
          .int .w64 (ab 0),
          .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 len)] []
      [BufCell.init ptr .full (u64ListBytes (xs ++ ys)),
       BufCell.uninit (ab 0 + BitVec.ofNat 64 (8 * k)) 8,
       BufCell.uninit (ab 0 + BitVec.ofNat 64 (8 * (len - 1 - k))) 8] := by
  intro mid len f0 b0 f1 b1 fwdVal bwdVal m1 hLoop hExit
  have hf0B := fwdMerge_bounds BitVec.toNat xs ys k (by omega) (by omega)
  change f0.1 + f0.2.1 = k ∧ f0.2.2.length = k at hf0B
  rcases hf0B with ⟨hfSum, hfLen⟩
  have hb0B := bwdMerge_bounds BitVec.toNat xs ys k (by omega) (by omega)
  change b0.1 ≤ xs.length ∧ b0.2.1 ≤ ys.length ∧
      (xs.length - b0.1) + (ys.length - b0.2.1) = k ∧ b0.2.2.length = k at hb0B
  rcases hb0B with ⟨hbL, hbR, hbSum, hbLen⟩
  have hflLt : f0.1 < xs.length := by omega
  have hfrLt : f0.2.1 < ys.length := by omega
  have hblPos : 1 ≤ b0.1 := by omega
  have hbrPos : 1 ≤ b0.2.1 := by omega
  have hXYLen : (xs ++ ys).length = len := List.length_append
  have hRBAddr : (ptr + BitVec.ofNat 64 (8 * (mid + b0.2.1))) - 8#64 =
      ptr + BitVec.ofNat 64 (8 * (mid + b0.2.1 - 1)) := bv64_sub8_of_add (by omega) (by omega)
  have hLBAddr : (ptr + BitVec.ofNat 64 (8 * b0.1)) - 8#64 =
      ptr + BitVec.ofNat 64 (8 * (b0.1 - 1)) := bv64_sub8_of_add hblPos (by omega)
  buf_enter
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full (xs ++ ys) rfl (by omega) (by omega)
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full (xs ++ ys) rfl (by omega) (by omega)
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full (xs ++ ys) hRBAddr (by omega) (by omega)
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full (xs ++ ys) hLBAddr (by omega) (by omega)
  buf_pure
  have hKShl : BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (8 * k) := bv64_ofNat_shl3 (by omega)
  rw [hKShl]
  buf_store 1
  · exact BufCell.write_uninit_zero_eq (ab 0 + BitVec.ofNat 64 (8 * k)) .w64 _
  buf_pure
  buf_store 2
  · exact BufCell.write_uninit_zero_eq (ab 0 + BitVec.ofNat 64 (8 * (len - 1 - k))) .w64 _
  buf_pure
  have hvR : (xs ++ ys)[mid + f0.2.1]'(by omega) = ys[f0.2.1]'hfrLt :=
    u64List_getElem_append_right xs ys hfrLt
  have hvL : (xs ++ ys)[f0.1]'(by omega) = xs[f0.1]'hflLt :=
    u64List_getElem_append_left xs ys hflLt
  have hvRB : (xs ++ ys)[mid + b0.2.1 - 1]'(by omega) = ys[b0.2.1 - 1]'(by omega) := by
    have hIdx : mid + b0.2.1 - 1 = xs.length + (b0.2.1 - 1) := by omega
    simp only [hIdx]
    exact u64List_getElem_append_right xs ys (by omega)
  have hvLB : (xs ++ ys)[b0.1 - 1]'(by omega) = xs[b0.1 - 1]'(by omega) :=
    u64List_getElem_append_left xs ys (by omega)
  have hf1Def : f1 = if (ys[f0.2.1]'hfrLt).toNat < (xs[f0.1]'hflLt).toNat then
      (f0.1, f0.2.1 + 1, f0.2.2 ++ [ys[f0.2.1]'hfrLt])
    else
      (f0.1 + 1, f0.2.1, f0.2.2 ++ [xs[f0.1]'hflLt]) :=
    fwdMerge_succ BitVec.toNat xs ys k hflLt hfrLt
  have hb1Def : b1 = if (ys[b0.2.1 - 1]'(by omega)).toNat < (xs[b0.1 - 1]'(by omega)).toNat then
      (b0.1 - 1, b0.2.1, xs[b0.1 - 1]'(by omega) :: b0.2.2)
    else
      (b0.1, b0.2.1 - 1, ys[b0.2.1 - 1]'(by omega) :: b0.2.2) :=
    bwdMerge_succ BitVec.toNat xs ys k (by change b0.1 - 1 < xs.length; omega) (by change b0.2.1 - 1 < ys.length; omega)
  have hK1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hBwdOff1 : BitVec.ofNat 64 (8 * (len - 1 - k)) - 8#64 = BitVec.ofNat 64 (8 * (len - 1 - (k + 1))) := by
    have hEq := bv64_sub8_eq (k := len - 1 - k) (by omega) (by omega)
    have hSub : len - 1 - k - 1 = len - 1 - (k + 1) := by omega
    rwa [hSub] at hEq
  have hFwdAll :
      (if (xs ++ ys)[mid + f0.2.1].ult (xs ++ ys)[f0.1] then (xs ++ ys)[mid + f0.2.1] else (xs ++ ys)[f0.1]) = fwdVal ∧
      (ptr + BitVec.ofNat 64 (8 * (mid + f0.2.1))) +
        (BitVec.zeroExtend 64 (if (xs ++ ys)[f0.1].ule (xs ++ ys)[mid + f0.2.1] then 0#32 else 1#32) <<< 3) =
        ptr + BitVec.ofNat 64 (8 * (mid + f1.2.1)) ∧
      (ptr + BitVec.ofNat 64 (8 * f0.1)) +
        (BitVec.zeroExtend 64 (if (xs ++ ys)[mid + f0.2.1].ult (xs ++ ys)[f0.1] then 0#32 else 1#32) <<< 3) =
        ptr + BitVec.ofNat 64 (8 * f1.1) := by
    rw [hvR, hvL]
    by_cases hFwd : (ys[f0.2.1]'hfrLt).toNat < (xs[f0.1]'hflLt).toNat
    · have hUlt : (ys[f0.2.1]'hfrLt).ult (xs[f0.1]'hflLt) = true := by simp [BitVec.ult, hFwd]
      have hUle : (xs[f0.1]'hflLt).ule (ys[f0.2.1]'hfrLt) = false := by simp [BitVec.ule]; omega
      have hF1 : f1 = (f0.1, f0.2.1 + 1, f0.2.2 ++ [ys[f0.2.1]'hfrLt]) := by simp only [hf1Def, hFwd, ↓reduceIte]
      have hVal : fwdVal = ys[f0.2.1]'hfrLt := by
        dsimp only [fwdVal]; simp only [hF1]
        rw [List.getElem_append_right (by omega)]; simp [hfLen]
      refine ⟨by simp [hUlt, hVal], ?_, ?_⟩
      · simp only [hUle, Bool.false_eq_true, ↓reduceIte, hF1]
        have hZ : BitVec.zeroExtend 64 (1#32) <<< 3 = 8#64 := rfl
        rw [hZ, bv64_add_add8_eq (by omega), Nat.add_assoc]
      · simp only [hUlt, ↓reduceIte, hF1]
        have hZ : BitVec.zeroExtend 64 (0#32) <<< 3 = 0#64 := rfl
        rw [hZ, BitVec.add_zero]
    · have hUlt : (ys[f0.2.1]'hfrLt).ult (xs[f0.1]'hflLt) = false := by simp [BitVec.ult, hFwd]
      have hUle : (xs[f0.1]'hflLt).ule (ys[f0.2.1]'hfrLt) = true := by simp [BitVec.ule]; omega
      have hF1 : f1 = (f0.1 + 1, f0.2.1, f0.2.2 ++ [xs[f0.1]'hflLt]) := by simp only [hf1Def, hFwd, ↓reduceIte]
      have hVal : fwdVal = xs[f0.1]'hflLt := by
        dsimp only [fwdVal]; simp only [hF1]
        rw [List.getElem_append_right (by omega)]; simp [hfLen]
      refine ⟨by simp [hUlt, hVal], ?_, ?_⟩
      · simp only [hUle, ↓reduceIte, hF1]
        have hZ : BitVec.zeroExtend 64 (0#32) <<< 3 = 0#64 := rfl
        rw [hZ, BitVec.add_zero]
      · simp only [hUlt, Bool.false_eq_true, ↓reduceIte, hF1]
        have hZ : BitVec.zeroExtend 64 (1#32) <<< 3 = 8#64 := rfl
        rw [hZ, bv64_add_add8_eq (by omega)]
  have hBwdAll :
      (if (xs ++ ys)[b0.1 - 1].ult (xs ++ ys)[mid + b0.2.1 - 1] then (xs ++ ys)[mid + b0.2.1 - 1] else (xs ++ ys)[b0.1 - 1]) = bwdVal ∧
      ((ptr + BitVec.ofNat 64 (8 * (mid + b0.2.1))) - 8#64) +
        ((if (xs ++ ys)[mid + b0.2.1 - 1].ult (xs ++ ys)[b0.1 - 1] then 0#64 else 0xffffffffffffffff#64) <<< 3) =
        (ptr + BitVec.ofNat 64 (8 * (mid + b1.2.1))) - 8#64 ∧
      ((ptr + BitVec.ofNat 64 (8 * b0.1)) - 8#64) +
        ((if (xs ++ ys)[b0.1 - 1].ule (xs ++ ys)[mid + b0.2.1 - 1] then 0#64 else 0xffffffffffffffff#64) <<< 3) =
        (ptr + BitVec.ofNat 64 (8 * b1.1)) - 8#64 := by
    rw [hvRB, hvLB]
    by_cases hBwd : (ys[b0.2.1 - 1]'(by omega)).toNat < (xs[b0.1 - 1]'(by omega)).toNat
    · have hUlt : (ys[b0.2.1 - 1]'(by omega)).ult (xs[b0.1 - 1]'(by omega)) = true := by simp [BitVec.ult, hBwd]
      have hUgt : (xs[b0.1 - 1]'(by omega)).ult (ys[b0.2.1 - 1]'(by omega)) = false := by simp [BitVec.ult]; omega
      have hUle : (xs[b0.1 - 1]'(by omega)).ule (ys[b0.2.1 - 1]'(by omega)) = false := by simp [BitVec.ule]; omega
      have hB1 : b1 = (b0.1 - 1, b0.2.1, xs[b0.1 - 1]'(by omega) :: b0.2.2) := by simp only [hb1Def, hBwd, ↓reduceIte]
      have hVal : bwdVal = xs[b0.1 - 1]'(by omega) := by dsimp only [bwdVal]; simp [hB1]
      refine ⟨by simp [hUgt, hVal], ?_, ?_⟩
      · simp only [hUlt, ↓reduceIte, hB1, bv64_zero_shl3, BitVec.add_zero]
      · simp only [hUle, Bool.false_eq_true, ↓reduceIte, hB1, bv64_neg1_shl3]
        exact bv64_sub8_add_neg8 hblPos (by omega)
    · have hUlt : (ys[b0.2.1 - 1]'(by omega)).ult (xs[b0.1 - 1]'(by omega)) = false := by simp [BitVec.ult, hBwd]
      have hUle : (xs[b0.1 - 1]'(by omega)).ule (ys[b0.2.1 - 1]'(by omega)) = true := by simp [BitVec.ule]; omega
      have hB1 : b1 = (b0.1, b0.2.1 - 1, ys[b0.2.1 - 1]'(by omega) :: b0.2.2) := by simp only [hb1Def, hBwd, ↓reduceIte]
      have hVal : bwdVal = ys[b0.2.1 - 1]'(by omega) := by dsimp only [bwdVal]; simp [hB1]
      refine ⟨?_, ?_, ?_⟩
      · rw [hVal]
        by_cases hGt : (xs[b0.1 - 1]'(by omega)).toNat < (ys[b0.2.1 - 1]'(by omega)).toNat
        · have hUgt : (xs[b0.1 - 1]'(by omega)).ult (ys[b0.2.1 - 1]'(by omega)) = true := by simp [BitVec.ult, hGt]
          simp [hUgt]
        · have hUgt : (xs[b0.1 - 1]'(by omega)).ult (ys[b0.2.1 - 1]'(by omega)) = false := by simp [BitVec.ult, hGt]
          simp [hUgt]
          exact BitVec.eq_of_toNat_eq (by omega)
      · simp only [hUlt, Bool.false_eq_true, ↓reduceIte, hB1, bv64_neg1_shl3]
        have := bv64_sub8_add_neg8 (base := ptr) (m := mid + b0.2.1) (by omega) (by omega)
        have hSub : mid + b0.2.1 - 1 = mid + (b0.2.1 - 1) := by omega
        rwa [hSub] at this
      · simp only [hUle, ↓reduceIte, hB1, bv64_zero_shl3, BitVec.add_zero]
  buf_branch
  · rename_i hNe
    simp only [bne_iff_ne, ne_eq] at hNe
    rw [hK1] at hNe
    have hLt : k + 1 < mid := by
      have : mid ≠ k + 1 := fun h => hNe (by rw [h])
      omega
    rw [hFwdAll.1, hFwdAll.2.1, hFwdAll.2.2, hBwdAll.1, hBwdAll.2.1, hBwdAll.2.2, hK1, hBwdOff1]
    exact BufReaches.done _ _ _ _ (hLoop hLt)
  · rename_i hEq
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hEq
    rw [hK1] at hEq
    have hEqNat : k + 1 = mid := by
      have := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [hFwdAll.1, hFwdAll.2.1, hFwdAll.2.2, hBwdAll.1, hBwdAll.2.1, hBwdAll.2.2, hK1]
    exact BufReaches.done _ _ _ _ (hExit hEqNat)

/-- Even tail (`blk 54 -> blk 56 -> blk 57 -> blk 58`) in pure `BufReaches`. -/
private theorem blk54_even_to_blk58_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {ptr : BitVec 64} {xs ys : List (BitVec 64)} {restCells : BufMem}
    {Stop : StepOutcome → BufMem → Prop}
    (hMidLo : 9 ≤ xs.length) (hMidHi : xs.length ≤ 16)
    (hSortX : Driftsort.SortedByKey BitVec.toNat xs)
    (hSortY : Driftsort.SortedByKey BitVec.toNat ys)
    (hEqLen : xs.length = ys.length) :
    let mid := xs.length
    let len := xs.length + ys.length
    let f := Driftsort.fwdMerge BitVec.toNat xs ys mid
    let b := Driftsort.bwdMerge BitVec.toNat xs ys mid
    Stop (.jump 58 [.int .w64 (BitVec.ofNat 64 (8 * len)), .int .w64 ptr] []) restCells →
    BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls Stop
      54 [.int .w64 (BitVec.ofNat 64 (8 * len)),
          .int .w64 (ptr + BitVec.ofNat 64 (8 * (mid + f.2.1))),
          .int .w64 ((ptr + BitVec.ofNat 64 (8 * (mid + b.2.1))) - 8#64),
          .int .w64 (ptr + BitVec.ofNat 64 (8 * f.1)),
          .int .w64 (BitVec.ofNat 64 mid),
          .int .w64 ((ptr + BitVec.ofNat 64 (8 * b.1)) - 8#64),
          .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 len)] [] restCells := by
  intro mid len f b hStop
  have ⟨hEqL, hEqR, _⟩ := Driftsort.bidirectional_merge_even hSortX hSortY hEqLen
  have hEven : (BitVec.ofNat 64 len &&& 1#64) = 0#64 := by
    rw [bv64_ofNat_and_one len (by omega)]
    have hMod : len % 2 = 0 := by omega
    rw [hMod]
  buf_enter
  buf_pure
  buf_branch
  · rename_i _
    buf_enter
    buf_pure
    buf_branch
    · rename_i hNe
      exfalso
      simp only [bne_iff_ne, ne_eq] at hNe
      exact hNe (by rw [hEqL])
    · rename_i _
      buf_enter
      buf_pure
      buf_branch
      · rename_i hNe
        exfalso
        simp only [bne_iff_ne, ne_eq] at hNe
        exact hNe (by rw [hEqR])
      · rename_i _
        exact BufReaches.done _ _ _ _ hStop
  · rename_i hNeEven
    exfalso
    simp only [beq_iff_eq] at hNeEven
    exact hNeEven hEven

/-- Odd tail (`blk 54 -> blk 55 -> blk 56 -> blk 57 -> blk 58`) in pure `BufReaches`. -/
private theorem blk54_odd_to_blk58_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {ptr : BitVec 64} {xs ys : List (BitVec 64)}
    {Stop : StepOutcome → BufMem → Prop}
    (hMidLo : 9 ≤ xs.length) (hMidHi : xs.length ≤ 16)
    (hSortX : Driftsort.SortedByKey BitVec.toNat xs)
    (hSortY : Driftsort.SortedByKey BitVec.toNat ys)
    (hOddLen : ys.length = xs.length + 1)
    (hPtrBound : ptr.toNat + 8 * (xs.length + ys.length) < 2 ^ 64) :
    let mid := xs.length
    let len := xs.length + ys.length
    let f := Driftsort.fwdMerge BitVec.toNat xs ys mid
    let b := Driftsort.bwdMerge BitVec.toNat xs ys mid
    let midElem := if f.1 < b.1 then xs[f.1]?.getD (ys[0]'(by omega))
                   else ys[f.2.1]?.getD (ys[0]'(by omega))
    Stop (.jump 58 [.int .w64 (BitVec.ofNat 64 (8 * len)), .int .w64 ptr] [])
      [BufCell.init ptr .full (u64ListBytes (xs ++ ys)),
       BufCell.init (ab 0 + BitVec.ofNat 64 (8 * mid)) .full (Arm64.leBytes64 midElem)] →
    BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls Stop
      54 [.int .w64 (BitVec.ofNat 64 (8 * len)),
          .int .w64 (ptr + BitVec.ofNat 64 (8 * (mid + f.2.1))),
          .int .w64 ((ptr + BitVec.ofNat 64 (8 * (mid + b.2.1))) - 8#64),
          .int .w64 (ptr + BitVec.ofNat 64 (8 * f.1)),
          .int .w64 (BitVec.ofNat 64 mid),
          .int .w64 ((ptr + BitVec.ofNat 64 (8 * b.1)) - 8#64),
          .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 len)] []
      [BufCell.init ptr .full (u64ListBytes (xs ++ ys)),
       BufCell.uninit (ab 0 + BitVec.ofNat 64 (8 * mid)) 8] := by
  intro mid len f b midElem hStop
  have ⟨hOddLt, hOddGe⟩ := Driftsort.bidirectional_merge_odd hSortX hSortY hOddLen
  have hfB := fwdMerge_bounds BitVec.toNat xs ys mid (Nat.le_refl _) (by omega)
  change f.1 + f.2.1 = mid ∧ f.2.2.length = mid at hfB
  rcases hfB with ⟨hfSum, _⟩
  have hbB := bwdMerge_bounds BitVec.toNat xs ys mid (Nat.le_refl _) (by omega)
  change b.1 ≤ xs.length ∧ b.2.1 ≤ ys.length ∧
      (xs.length - b.1) + (ys.length - b.2.1) = mid ∧ b.2.2.length = mid at hbB
  rcases hbB with ⟨hbL, hbR, hbSum, _⟩
  have hOddBit : (BitVec.ofNat 64 len &&& 1#64) ≠ 0#64 := by
    rw [bv64_ofNat_and_one len (by omega)]
    have hMod : len % 2 = 1 := by omega
    rw [hMod]; decide
  have hXYLen : (xs ++ ys).length = len := List.length_append
  buf_enter
  buf_pure
  buf_branch
  · rename_i hEq0
    exfalso; simp only [beq_iff_eq] at hEq0; exact hOddBit hEq0
  · rename_i _
    have hCmpUlt : (ptr + BitVec.ofNat 64 (8 * f.1)).ult (ptr + BitVec.ofNat 64 (8 * b.1)) = decide (f.1 < b.1) := by
      simp only [BitVec.ult]
      rw [bv64_add_toNat_noWrap (by omega), bv64_add_toNat_noWrap (by omega)]
      by_cases h : f.1 < b.1 <;> simp [h] <;> omega
    have hCmpUle : (ptr + BitVec.ofNat 64 (8 * b.1)).ule (ptr + BitVec.ofNat 64 (8 * f.1)) = decide (¬ f.1 < b.1) := by
      simp only [BitVec.ule]
      rw [bv64_add_toNat_noWrap (by omega), bv64_add_toNat_noWrap (by omega)]
      by_cases h : f.1 < b.1 <;> simp [h] <;> omega
    buf_enter
    buf_pure
    by_cases hFLt : f.1 < b.1
    · have ⟨hflt, hf1Eq, hf2Eq, _⟩ := hOddLt hFLt
      have hflt' : f.1 < xs.length := hflt
      have hMidEq : midElem = xs[f.1]'hflt' := by
        dsimp only [midElem]
        simp only [hFLt, ↓reduceIte]
        rw [List.getElem?_eq_getElem hflt']
        rfl
      have hSrcEq : (if (ptr + BitVec.ofNat 64 (8 * f.1)).ult (ptr + BitVec.ofNat 64 (8 * b.1)) then
          ptr + BitVec.ofNat 64 (8 * f.1) else ptr + BitVec.ofNat 64 (8 * (mid + f.2.1))) =
          ptr + BitVec.ofNat 64 (8 * f.1) := by simp [hCmpUlt, hFLt]
      buf_load 0
      · exact bufCell_read_u64List_addr ptr _ .full (xs ++ ys) hSrcEq (by omega) (by omega)
      buf_pure
      have hMidShl : BitVec.ofNat 64 mid <<< 3 = BitVec.ofNat 64 (8 * mid) := bv64_ofNat_shl3 (by omega)
      rw [hMidShl]
      buf_store 1
      · exact BufCell.write_uninit_zero_eq (ab 0 + BitVec.ofNat 64 (8 * mid)) .w64 _
      buf_pure
      simp only [hCmpUlt, hCmpUle, hFLt, decide_true, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hZ0 : BitVec.zeroExtend 64 (0#32) <<< 3 = 0#64 := rfl
      have hZ1 : BitVec.zeroExtend 64 (1#32) <<< 3 = 8#64 := rfl
      rw [hZ0, BitVec.add_zero, hZ1, bv64_add_add8_eq (by omega)]
      have hF1B1 : f.1 + 1 = b.1 := hf1Eq
      have hF2B2 : f.2.1 = b.2.1 := hf2Eq
      rw [hF1B1, hF2B2]
      buf_enter; buf_pure; buf_branch
      · rename_i hNe; exfalso; simp at hNe
      · rename_i _
        buf_enter; buf_pure; buf_branch
        · rename_i hNe; exfalso; simp at hNe
        · rename_i _
          have hvEq : (xs ++ ys)[f.1]'(by omega) = midElem := by
            rw [hMidEq]; exact u64List_getElem_append_left xs ys hflt'
          rw [hvEq]
          exact BufReaches.done _ _ _ _ hStop
    · have ⟨hfrlt, hf1Eq, hf2Eq, _⟩ := hOddGe hFLt
      have hfrlt' : f.2.1 < ys.length := hfrlt
      have hMidEq : midElem = ys[f.2.1]'hfrlt' := by
        dsimp only [midElem]
        simp only [hFLt, ↓reduceIte]
        rw [List.getElem?_eq_getElem hfrlt']
        rfl
      have hSrcEq : (if (ptr + BitVec.ofNat 64 (8 * f.1)).ult (ptr + BitVec.ofNat 64 (8 * b.1)) then
          ptr + BitVec.ofNat 64 (8 * f.1) else ptr + BitVec.ofNat 64 (8 * (mid + f.2.1))) =
          ptr + BitVec.ofNat 64 (8 * (mid + f.2.1)) := by simp [hCmpUlt, hFLt]
      buf_load 0
      · exact bufCell_read_u64List_addr ptr _ .full (xs ++ ys) hSrcEq (by omega) (by omega)
      buf_pure
      have hMidShl : BitVec.ofNat 64 mid <<< 3 = BitVec.ofNat 64 (8 * mid) := bv64_ofNat_shl3 (by omega)
      rw [hMidShl]
      buf_store 1
      · exact BufCell.write_uninit_zero_eq (ab 0 + BitVec.ofNat 64 (8 * mid)) .w64 _
      buf_pure
      simp only [hCmpUlt, hCmpUle, hFLt, decide_false, not_false_eq_true, decide_true, Bool.false_eq_true, ↓reduceIte]
      have hZ0 : BitVec.zeroExtend 64 (0#32) <<< 3 = 0#64 := rfl
      have hZ1 : BitVec.zeroExtend 64 (1#32) <<< 3 = 8#64 := rfl
      rw [hZ0, BitVec.add_zero, hZ1, bv64_add_add8_eq (by omega)]
      have hF1B1 : f.1 = b.1 := hf1Eq
      have hF2B2 : mid + f.2.1 + 1 = mid + b.2.1 := by
        change f.2.1 + 1 = b.2.1 at hf2Eq; omega
      rw [hF1B1, hF2B2]
      buf_enter; buf_pure; buf_branch
      · rename_i hNe; exfalso; simp at hNe
      · rename_i _
        buf_enter; buf_pure; buf_branch
        · rename_i hNe; exfalso; simp at hNe
        · rename_i _
          have hvEq : (xs ++ ys)[mid + f.2.1]'(by omega) = midElem := by
            rw [hMidEq]; exact u64List_getElem_append_right xs ys hfrlt'
          rw [hvEq]
          exact BufReaches.done _ _ _ _ hStop

/-! ## Section 5: `memcpy` Epilogue (`blk 58 -> blk 59`) & Main Public Theorem -/

/-- `blk 58 -> blk 59`: calls external `memcpy(ptr, ab 0, 8 * len)`, reclaims `ab 0` to `ptsToUninit (ab 0) 256`,
    and discharges `post []`. -/
private theorem blk58_memcpy_ret_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {d memcpyStack : Nat} {ptr : BitVec 64} {orig cur merged : List (BitVec 64)} {R : SepProp}
    (hP3 : P.fns 3 = none)
    (hMemcpy : ∀ dstBs srcBs : List (BitVec 8),
      ext.calls 3 15 (V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)))
    (hLenLo : 1 ≤ cur.length) (hLenHi : cur.length ≤ 32)
    (hMergedLen : merged.length = cur.length)
    (hSort : UnstableSortedByKey BitVec.toNat orig merged)
    (hPost : ∀ ys : List (BitVec 64), UnstableSortedByKey BitVec.toNat orig ys →
      (|==> (ptsTo ptr .full (u64ListBytes ys) ∗ ptsToUninit (ab 0) 256 ∗ R)) ⊢ post []) :
    (ptsTo ptr .full (u64ListBytes cur) ∗
     ptsTo (ab 0) .full (u64ListBytes merged) ∗
     ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * cur.length)) (256 - 8 * cur.length) ∗ R) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU64_l2 ab post tailPost onExit
        58 [.int .w64 (BitVec.ofNat 64 (8 * cur.length)), .int .w64 ptr] := by
  have hNeCur : u64ListBytes cur ≠ [] := by
    intro h; have := congrArg List.length h; simp [u64ListBytes_length] at this; omega
  have hNeMerged : u64ListBytes merged ≠ [] := by
    intro h; have := congrArg List.length h; simp [u64ListBytes_length] at this; omega
  -- Extract VA bounds for ptr and ab 0 without consuming ptsTo
  refine Entails.trans (sepConj_mono (assert_pure_left (ptsTo_va_bound hNeCur))
    (sepConj_mono (assert_pure_left (ptsTo_va_bound hNeMerged)) (Entails.refl _))) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hPtrVa => ?_
  rw [sepConj_left_comm (ptsTo ptr _ _), sepConj_assoc]
  refine pure_sepConj_elim_left fun hAbVa => ?_
  have hPtrLim : ptr.toNat + (BitVec.ofNat 64 (8 * cur.length)).toNat ≤ 2 ^ 64 := by
    simp only [u64ListBytes_length] at hPtrVa
    simp only [BitVec.toNat_ofNat]
    have hU : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  have hAbLim : (ab 0).toNat + (BitVec.ofNat 64 (8 * cur.length)).toNat ≤ 2 ^ 64 := by
    simp only [u64ListBytes_length] at hAbVa
    simp only [BitVec.toNat_ofNat]
    have hU : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  -- Enter blk 58, step pure ops 0..2, call external memcpy (sym=3, cc=15)
  prog_enter
  prog_pure_n 3
  refine wpProgOps_call_depth_ext (A := arm64V4Arch) hP3 (hMemcpy (u64ListBytes cur) (u64ListBytes merged))
    (F := ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * cur.length)) (256 - 8 * cur.length) ∗ R) ?_ ?_
  · simp only [V4CallSpec.ofCallSpecExact, ipnsortMemcpySpec, ABI.V2.CallSpec.fn3_void,
      Bridges.mkV4GprSpec, Bridges.matchGprList, ABI.V2.CallSpec.a64,
      envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]
    change (ptsTo (ab 0) .full (u64ListBytes merged) ∗ ptsTo ptr .full (u64ListBytes cur) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * cur.length)) (256 - 8 * cur.length) ∗ R) ⊢
      ((⌜(u64ListBytes cur).length = (BitVec.ofNat 64 (8 * cur.length)).toNat ∧
          (u64ListBytes merged).length = (BitVec.ofNat 64 (8 * cur.length)).toNat ∧
          ptr.toNat + (BitVec.ofNat 64 (8 * cur.length)).toNat ≤ 2 ^ 64 ∧
          (ab 0).toNat + (BitVec.ofNat 64 (8 * cur.length)).toNat ≤ 2 ^ 64⌝ ∗
        ptsTo ptr .full (u64ListBytes cur) ∗ ptsTo (ab 0) .full (u64ListBytes merged)) ∗
        (ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * cur.length)) (256 - 8 * cur.length) ∗ R))
    rw [sepConj_assoc]
    refine pure_sepConj_intro_left ⟨by simp only [u64ListBytes_length, BitVec.toNat_ofNat]; omega,
      by simp only [u64ListBytes_length, BitVec.toNat_ofNat, hMergedLen]; omega,
      hPtrLim, hAbLim⟩ ?_
    sep_perm
  intro rets
  simp only [V4CallSpec.ofCallSpecExact, ipnsortMemcpySpec, ABI.V2.CallSpec.fn3_void,
    Bridges.mkV4GprSpec, Bridges.matchGprList, ABI.V2.CallSpec.a64,
    envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  cases rets with
  | cons _ _ =>
    change (⌜False⌝ ∗ _) ⊢ _
    exact pure_sepConj_elim_left False.elim
  | nil =>
    change ((ptsTo ptr .full (u64ListBytes merged) ∗ ptsTo (ab 0) .full (u64ListBytes merged)) ∗
        (ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * cur.length)) (256 - 8 * cur.length) ∗ R)) ⊢ _
    -- br 59 -> Term.ret []
    prog_steps
    -- Reclaim ptsTo (ab 0) .full (u64ListBytes merged) into |==> ptsToUninit (ab 0) 256
    refine Entails.trans ?_ (hPost merged hSort)
    have hRec : (ptsTo (ab 0) .full (u64ListBytes merged) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * cur.length)) (256 - 8 * cur.length)) ⊢
        |==> ptsToUninit (ab 0) 256 := by
      refine Entails.trans (sepConj_mono (AtomSep.IPM.ptsTo_to_uninit (ab 0) (u64ListBytes merged)) (Entails.refl _)) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      simp only [u64ListBytes_length, hMergedLen]
      exact AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails rfl (by omega)
    have hReorg : ((ptsTo ptr .full (u64ListBytes merged) ∗ ptsTo (ab 0) .full (u64ListBytes merged)) ∗
        (ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * cur.length)) (256 - 8 * cur.length) ∗ R)) ⊢
        (ptsTo ptr .full (u64ListBytes merged) ∗
         ((ptsTo (ab 0) .full (u64ListBytes merged) ∗
           ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * cur.length)) (256 - 8 * cur.length)) ∗ R)) := by
      sep_perm
    refine Entails.trans hReorg ?_
    refine Entails.trans (sepConj_mono (Entails.refl _)
      (Entails.trans (sepConj_mono hRec (Entails.refl _)) (bupd_frame_r _ _))) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
    sep_perm

/-- Exit tail of bidirectional merge (`blk 54 -> blk 58 -> blk 59`) in Tier-0 `MidProg` `wpBlockTerm`. -/
private theorem blk54_exit_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {d memcpyStack : Nat} {ptr : BitVec 64} {orig xs ys : List (BitVec 64)} {R : SepProp}
    (hP3 : P.fns 3 = none)
    (hMemcpy : ∀ dstBs srcBs : List (BitVec 8),
      ext.calls 3 15 (V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)))
    (hMidLo : 9 ≤ xs.length) (hMidHi : xs.length ≤ 16)
    (hLenLe32 : xs.length + ys.length ≤ 32)
    (hYsLen : ys.length = xs.length ∨ ys.length = xs.length + 1)
    (hPermOrig : (xs ++ ys).Perm orig)
    (hSortX : Driftsort.SortedByKey BitVec.toNat xs)
    (hSortY : Driftsort.SortedByKey BitVec.toNat ys)
    (hPtrBound : ptr.toNat + 8 * (xs.length + ys.length) < 2 ^ 64)
    (hPost : ∀ zs : List (BitVec 64), UnstableSortedByKey BitVec.toNat orig zs →
      (|==> (ptsTo ptr .full (u64ListBytes zs) ∗ ptsToUninit (ab 0) 256 ∗ R)) ⊢ post []) :
    let mid := xs.length
    let len := xs.length + ys.length
    let fM := Driftsort.fwdMerge BitVec.toNat xs ys mid
    let bM := Driftsort.bwdMerge BitVec.toNat xs ys mid
    (ptsTo ptr .full (u64ListBytes (xs ++ ys)) ∗
     ptsTo (ab 0) .full (u64ListBytes fM.2.2) ∗
     ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * mid)) (8 * (len - 2 * mid)) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (8 * (len - mid))) .full (u64ListBytes bM.2.2) ∗
     ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * len)) (256 - 8 * len) ∗ R) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU64_l2 ab post tailPost onExit
        54 [.int .w64 (BitVec.ofNat 64 (8 * len)),
            .int .w64 (ptr + BitVec.ofNat 64 (8 * (mid + fM.2.1))),
            .int .w64 ((ptr + BitVec.ofNat 64 (8 * (mid + bM.2.1))) - 8#64),
            .int .w64 (ptr + BitVec.ofNat 64 (8 * fM.1)),
            .int .w64 (BitVec.ofNat 64 mid),
            .int .w64 ((ptr + BitVec.ofNat 64 (8 * bM.1)) - 8#64),
            .int .w64 ptr,
            .int .w64 (BitVec.ofNat 64 len)] := by
  intro mid len fM bM
  have hfMB := fwdMerge_bounds BitVec.toNat xs ys mid (Nat.le_refl _) (by omega)
  change fM.1 + fM.2.1 = mid ∧ fM.2.2.length = mid at hfMB
  rcases hfMB with ⟨_, hfMLen⟩
  have hbMB := bwdMerge_bounds BitVec.toNat xs ys mid (Nat.le_refl _) (by omega)
  change bM.1 ≤ xs.length ∧ bM.2.1 ≤ ys.length ∧
      (xs.length - bM.1) + (ys.length - bM.2.1) = mid ∧ bM.2.2.length = mid at hbMB
  rcases hbMB with ⟨_, _, _, hbMLen⟩
  have hLenEq : (xs ++ ys).length = len := List.length_append
  rcases hYsLen with hEvenLen | hOddLen
  · have hSortMerged : UnstableSortedByKey BitVec.toNat orig (fM.2.2 ++ bM.2.2) := by
      have hBi := UnstableSortedByKey.biMerge_even hSortX hSortY hEvenLen.symm
      exact UnstableSortedByKey.of_perm_left hPermOrig hBi
    have hMergedLen : (fM.2.2 ++ bM.2.2).length = (xs ++ ys).length := by
      simp [hfMLen, hbMLen]; omega
    have hMergeAll : ptsTo (ab 0) .full (u64ListBytes fM.2.2) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (8 * (len - mid))) .full (u64ListBytes bM.2.2) =
        ptsTo (ab 0) .full (u64ListBytes (fM.2.2 ++ bM.2.2)) := by
      rw [u64ListBytes_append, ptsTo_append (by simp [u64ListBytes_length, hfMLen, hbMLen]; omega)]
      simp only [u64ListBytes_length, hfMLen]
      have hMidEq : len - mid = mid := by omega
      rw [hMidEq]
    have hTail := blk54_even_to_blk58_bufReaches (symAddr := ext.symAddr) (ab := ab) (tls := cfg.tlsBase)
      (ptr := ptr) (xs := xs) (ys := ys) (restCells := [])
      (Stop := fun out m => m = [] ∧ out = .jump 58 [.int .w64 (BitVec.ofNat 64 (8 * len)), .int .w64 ptr] [])
      hMidLo hMidHi hSortX hSortY hEvenLen.symm ⟨rfl, rfl⟩
    let F58 := ptsTo ptr .full (u64ListBytes (xs ++ ys)) ∗
      ptsTo (ab 0) .full (u64ListBytes (fM.2.2 ++ bM.2.2)) ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * len)) (256 - 8 * len) ∗ R
    refine Entails.trans ?_ (arm64ProgN_wpBlockTerm_of_bufReaches (F := F58) hTail ?_
      (by rintro _ _ _ ⟨_, h⟩; cases h))
    · simp only [arm64_interpBufMem_nil, emp_sepConj, F58]
      have hZeroU : len - 2 * mid = 0 := by omega
      rw [hZeroU, Nat.mul_zero, ptsToUninit_zero, ← hMergeAll]
      sep_perm
    rintro nb' nvs' nrs' m'' ⟨rfl, hJ58⟩
    injection hJ58 with hNb' hNvs' hNrs'; subst hNb' hNvs'
    simp only [arm64_interpBufMem_nil, emp_sepConj, F58]
    rw [← hLenEq]
    exact blk58_memcpy_ret_wp hP3 hMemcpy (by omega) (by omega) hMergedLen hSortMerged hPost
  · have hYsPos : 0 < ys.length := by rw [hOddLen]; exact Nat.succ_pos _
    let midElem := if fM.1 < bM.1 then xs[fM.1]?.getD (ys[0]'hYsPos)
                   else ys[fM.2.1]?.getD (ys[0]'hYsPos)
    have hSortMerged : UnstableSortedByKey BitVec.toNat orig (fM.2.2 ++ [midElem] ++ bM.2.2) := by
      have hBi := UnstableSortedByKey.biMerge_odd hSortX hSortY hOddLen
      exact UnstableSortedByKey.of_perm_left hPermOrig hBi
    have hTail := blk54_odd_to_blk58_bufReaches (symAddr := ext.symAddr) (ab := ab) (tls := cfg.tlsBase)
      (ptr := ptr) (xs := xs) (ys := ys)
      (Stop := fun out m =>
        m = [BufCell.init ptr .full (u64ListBytes (xs ++ ys)),
             BufCell.init (ab 0 + BitVec.ofNat 64 (8 * mid)) .full (Arm64.leBytes64 midElem)] ∧
        out = .jump 58 [.int .w64 (BitVec.ofNat 64 (8 * len)), .int .w64 ptr] [])
      hMidLo hMidHi hSortX hSortY hOddLen hPtrBound ⟨rfl, rfl⟩
    let F55 := ptsTo (ab 0) .full (u64ListBytes fM.2.2) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (8 * (len - mid))) .full (u64ListBytes bM.2.2) ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * len)) (256 - 8 * len) ∗ R
    refine Entails.trans ?_ (arm64ProgN_wpBlockTerm_of_bufReaches (F := F55) hTail ?_
      (by rintro _ _ _ ⟨_, h⟩; cases h))
    · simp only [arm64_interpBufMem_cons, arm64_interpBufMem_nil, arm64_interpBufCell_init,
        arm64_interpBufCell_uninit, sepConj_emp, F55]
      have hOneU : 8 * (len - 2 * mid) = 8 := by omega
      rw [hOneU]
      sep_perm
    rintro nb' nvs' nrs' m'' ⟨rfl, hJ58⟩
    injection hJ58 with hNb' hNvs' hNrs'; subst hNb' hNvs'
    have hMergedLen : (fM.2.2 ++ [midElem] ++ bM.2.2).length = (xs ++ ys).length := by
      simp [hfMLen, hbMLen]; omega
    have hMerge3 : ptsTo (ab 0) .full (u64ListBytes fM.2.2) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (8 * mid)) .full (Arm64.leBytes64 midElem) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (8 * (len - mid))) .full (u64ListBytes bM.2.2) =
        ptsTo (ab 0) .full (u64ListBytes (fM.2.2 ++ [midElem] ++ bM.2.2)) := by
      rw [u64ListBytes_append, u64ListBytes_append, u64ListBytes_cons, u64ListBytes_nil, List.append_nil,
        ptsTo_append (by simp [u64ListBytes_length, hfMLen, hbMLen]; omega),
        ptsTo_append (by simp [u64ListBytes_length, hfMLen]; omega)]
      simp only [List.length_append, u64ListBytes_length, length_leBytes64, hfMLen]
      have hIdx : 8 * mid + 8 = 8 * (len - mid) := by omega
      rw [hIdx, sepConj_assoc]
    rw [← hLenEq]
    refine Entails.trans ?_ (blk58_memcpy_ret_wp hP3 hMemcpy (cur := xs ++ ys) (orig := orig)
      (merged := fM.2.2 ++ [midElem] ++ bM.2.2) (by omega) (by omega) hMergedLen hSortMerged hPost)
    · simp only [arm64_interpBufMem_cons, arm64_interpBufMem_nil, arm64_interpBufCell_init,
        sepConj_emp, F55, hLenEq]
      rw [← hMerge3]
      sep_perm

/-- Full bidirectional merge (`blk 52 -> blk 59`) in Tier-0 `MidProg` `wpBlockTerm`. -/
private theorem blk52_merge_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {d memcpyStack : Nat} {ptr : BitVec 64} {orig xs ys : List (BitVec 64)} {R : SepProp}
    (hP3 : P.fns 3 = none)
    (hMemcpy : ∀ dstBs srcBs : List (BitVec 8),
      ext.calls 3 15 (V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)))
    (hMidLo : 9 ≤ xs.length) (hMidHi : xs.length ≤ 16)
    (hLenLe32 : xs.length + ys.length ≤ 32)
    (hYsLen : ys.length = xs.length ∨ ys.length = xs.length + 1)
    (hPermOrig : (xs ++ ys).Perm orig)
    (hSortX : Driftsort.SortedByKey BitVec.toNat xs)
    (hSortY : Driftsort.SortedByKey BitVec.toNat ys)
    (hPtrBound : ptr.toNat + 8 * (xs.length + ys.length) < 2 ^ 64)
    (hPost : ∀ zs : List (BitVec 64), UnstableSortedByKey BitVec.toNat orig zs →
      (|==> (ptsTo ptr .full (u64ListBytes zs) ∗ ptsToUninit (ab 0) 256 ∗ R)) ⊢ post []) :
    (ptsTo ptr .full (u64ListBytes (xs ++ ys)) ∗ ptsToUninit (ab 0) 256 ∗ R) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU64_l2 ab post tailPost onExit
        52 [.int .w64 (ptr + BitVec.ofNat 64 (8 * xs.length)),
            .int .w64 (BitVec.ofNat 64 xs.length),
            .int .w64 ptr,
            .int .w64 (BitVec.ofNat 64 (xs.length + ys.length))] := by
  let mid := xs.length
  let len := xs.length + ys.length
  have hBlk52 : BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase
      (fun out m => m = [] ∧ out = .jump 53
        [.int .w64 (BitVec.ofNat 64 (8 * len)),
         .int .w64 (ptr + BitVec.ofNat 64 (8 * (mid + 0))),
         .int .w64 (BitVec.ofNat 64 mid),
         .int .w64 ((ptr + BitVec.ofNat 64 (8 * (mid + ys.length))) - 8#64),
         .int .w64 (ptr + BitVec.ofNat 64 (8 * 0)),
         .int .w64 (BitVec.ofNat 64 0),
         .int .w64 (BitVec.ofNat 64 (8 * (len - 1 - 0))),
         .int .w64 ((ptr + BitVec.ofNat 64 (8 * mid)) - 8#64),
         .int .w64 (ab 0),
         .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 len)] [])
      52 [.int .w64 (ptr + BitVec.ofNat 64 (8 * mid)),
          .int .w64 (BitVec.ofNat 64 mid),
          .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 len)] [] [] := by
    buf_enter
    buf_pure
    refine BufReaches.done _ _ _ _ ⟨rfl, ?_⟩
    have hShl : BitVec.ofNat 64 len <<< 3 = BitVec.ofNat 64 (8 * len) := bv64_ofNat_shl3 (by omega)
    have hSub8 : BitVec.ofNat 64 (8 * len) - 8#64 = BitVec.ofNat 64 (8 * (len - 1)) := bv64_sub8_eq (by omega) (by omega)
    have hRB : ptr + (BitVec.ofNat 64 (8 * len) - 8#64) = (ptr + BitVec.ofNat 64 (8 * (mid + ys.length))) - 8#64 := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    simp only [hShl, Nat.add_zero, Nat.sub_zero, BitVec.add_zero, Nat.mul_zero]
    rw [hRB, hSub8]
  refine Entails.trans ?_ (arm64ProgN_wpBlockTerm_of_bufReaches
    (F := ptsTo ptr .full (u64ListBytes (xs ++ ys)) ∗ ptsToUninit (ab 0) 256 ∗ R) hBlk52 ?_
    (by rintro _ _ _ ⟨_, h⟩; cases h))
  · simp only [arm64_interpBufMem_nil, emp_sepConj]; exact Entails.refl _
  rintro nb nvs nrs m' ⟨rfl, hOut⟩
  injection hOut with hNb hNvs hNrs
  subst hNb hNvs
  simp only [arm64_interpBufMem_nil, emp_sepConj]
  have hSplitAlloca : ptsToUninit (ab 0) 256 =
      ptsToUninit (ab 0) (8 * len) ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * len)) (256 - 8 * len) := by
    have h256 : (256 : Nat) = 8 * len + (256 - 8 * len) := by omega
    conv => lhs; rw [h256]
    exact ptsToUninit_split (ab 0) (8 * len) (256 - 8 * len) (by omega)
  suffices hLoop : ∀ (rem k : Nat), rem = mid - k → k < mid →
      let f := Driftsort.fwdMerge BitVec.toNat xs ys k
      let b := Driftsort.bwdMerge BitVec.toNat xs ys k
      (ptsTo ptr .full (u64ListBytes (xs ++ ys)) ∗
       ptsTo (ab 0) .full (u64ListBytes f.2.2) ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * k)) (8 * (len - 2 * k)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (8 * (len - k))) .full (u64ListBytes b.2.2) ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * len)) (256 - 8 * len) ∗ R) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU64_l2 ab post tailPost onExit
        53 [.int .w64 (BitVec.ofNat 64 (8 * len)),
            .int .w64 (ptr + BitVec.ofNat 64 (8 * (mid + f.2.1))),
            .int .w64 (BitVec.ofNat 64 mid),
            .int .w64 ((ptr + BitVec.ofNat 64 (8 * (mid + b.2.1))) - 8#64),
            .int .w64 (ptr + BitVec.ofNat 64 (8 * f.1)),
            .int .w64 (BitVec.ofNat 64 k),
            .int .w64 (BitVec.ofNat 64 (8 * (len - 1 - k))),
            .int .w64 ((ptr + BitVec.ofNat 64 (8 * b.1)) - 8#64),
            .int .w64 (ab 0),
            .int .w64 ptr,
            .int .w64 (BitVec.ofNat 64 len)] by
    refine Entails.trans ?_ (hLoop mid 0 (by omega) (by omega))
    rw [hSplitAlloca]
    simp only [Driftsort.fwdMerge, Driftsort.bwdMerge, u64ListBytes_nil, ptsTo_nil,
      Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    sep_perm
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro k hRem hkLt
    dsimp only
    let f0 := Driftsort.fwdMerge BitVec.toNat xs ys k
    let b0 := Driftsort.bwdMerge BitVec.toNat xs ys k
    let f1 := Driftsort.fwdMerge BitVec.toNat xs ys (k + 1)
    let b1 := Driftsort.bwdMerge BitVec.toNat xs ys (k + 1)
    have hf0B := fwdMerge_bounds BitVec.toNat xs ys k (by omega) (by omega)
    change f0.1 + f0.2.1 = k ∧ f0.2.2.length = k at hf0B
    rcases hf0B with ⟨hf0Sum, hf0Len⟩
    have hb0B := bwdMerge_bounds BitVec.toNat xs ys k (by omega) (by omega)
    change b0.1 ≤ xs.length ∧ b0.2.1 ≤ ys.length ∧
        (xs.length - b0.1) + (ys.length - b0.2.1) = k ∧ b0.2.2.length = k at hb0B
    rcases hb0B with ⟨hb0L, hb0R, hb0Sum, hb0Len⟩
    have hf1B := fwdMerge_bounds BitVec.toNat xs ys (k + 1) (by omega) (by omega)
    change f1.1 + f1.2.1 = k + 1 ∧ f1.2.2.length = k + 1 at hf1B
    rcases hf1B with ⟨_, hf1Len⟩
    have hb1B := bwdMerge_bounds BitVec.toNat xs ys (k + 1) (by omega) (by omega)
    change b1.1 ≤ xs.length ∧ b1.2.1 ≤ ys.length ∧
        (xs.length - b1.1) + (ys.length - b1.2.1) = k + 1 ∧ b1.2.2.length = k + 1 at hb1B
    rcases hb1B with ⟨_, _, _, hb1Len⟩
    have hf1Snoc : f1.2.2 = f0.2.2 ++ [f1.2.2[k]'(by omega)] :=
      fwdMerge_snoc BitVec.toNat xs ys k hkLt (by omega)
    have hb1Cons : b1.2.2 = b1.2.2[0]'(by omega) :: b0.2.2 :=
      bwdMerge_cons BitVec.toNat xs ys k hkLt (by omega)
    have hSplitMid : ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * k)) (8 * (len - 2 * k)) =
        ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * k)) 8 ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * (k + 1))) (8 * (len - 2 * (k + 1))) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * (len - 1 - k))) 8 :=
      ptsToUninit_split_ends (ab 0) k len (by omega) hLenLe32
    let fwdVal := f1.2.2[k]'(by omega)
    let bwdVal := b1.2.2[0]'(by omega)
    let m1 : BufMem :=
      [BufCell.init ptr .full (u64ListBytes (xs ++ ys)),
       BufCell.init (ab 0 + BitVec.ofNat 64 (8 * k)) .full (Arm64.leBytes64 fwdVal),
       BufCell.init (ab 0 + BitVec.ofNat 64 (8 * (len - 1 - k))) .full (Arm64.leBytes64 bwdVal)]
    let F := ptsTo (ab 0) .full (u64ListBytes f0.2.2) ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * (k + 1))) (8 * (len - 2 * (k + 1))) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (8 * (len - k))) .full (u64ListBytes b0.2.2) ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * len)) (256 - 8 * len) ∗ R
    have hStep := blk53_step_bufReaches (symAddr := ext.symAddr) (ab := ab) (tls := cfg.tlsBase)
      (ptr := ptr) (xs := xs) (ys := ys) (k := k) hMidLo hMidHi hYsLen hkLt
      (Stop := fun out m => m = m1 ∧
        ((k + 1 < mid ∧ out = .jump 53
          [.int .w64 (BitVec.ofNat 64 (8 * len)),
           .int .w64 (ptr + BitVec.ofNat 64 (8 * (mid + f1.2.1))),
           .int .w64 (BitVec.ofNat 64 mid),
           .int .w64 ((ptr + BitVec.ofNat 64 (8 * (mid + b1.2.1))) - 8#64),
           .int .w64 (ptr + BitVec.ofNat 64 (8 * f1.1)),
           .int .w64 (BitVec.ofNat 64 (k + 1)),
           .int .w64 (BitVec.ofNat 64 (8 * (len - 1 - (k + 1)))),
           .int .w64 ((ptr + BitVec.ofNat 64 (8 * b1.1)) - 8#64),
           .int .w64 (ab 0),
           .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 len)] []) ∨
         (k + 1 = mid ∧ out = .jump 54
          [.int .w64 (BitVec.ofNat 64 (8 * len)),
           .int .w64 (ptr + BitVec.ofNat 64 (8 * (mid + f1.2.1))),
           .int .w64 ((ptr + BitVec.ofNat 64 (8 * (mid + b1.2.1))) - 8#64),
           .int .w64 (ptr + BitVec.ofNat 64 (8 * f1.1)),
           .int .w64 (BitVec.ofNat 64 (k + 1)),
           .int .w64 ((ptr + BitVec.ofNat 64 (8 * b1.1)) - 8#64),
           .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 len)] [])))
      (fun hLt => ⟨rfl, Or.inl ⟨hLt, rfl⟩⟩)
      (fun hEq => ⟨rfl, Or.inr ⟨hEq, rfl⟩⟩)
    have hMergeFwd : ptsTo (ab 0) .full (u64ListBytes f0.2.2) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (8 * k)) .full (Arm64.leBytes64 fwdVal) =
        ptsTo (ab 0) .full (u64ListBytes f1.2.2) := by
      conv => rhs; rw [hf1Snoc]
      rw [u64ListBytes_append, u64ListBytes_cons, u64ListBytes_nil, List.append_nil,
        ptsTo_append (by simp [u64ListBytes_length, hf0Len]; omega)]
      simp only [u64ListBytes_length, hf0Len]; rfl
    have hMergeBwd : ptsTo (ab 0 + BitVec.ofNat 64 (8 * (len - 1 - k))) .full (Arm64.leBytes64 bwdVal) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (8 * (len - k))) .full (u64ListBytes b0.2.2) =
        ptsTo (ab 0 + BitVec.ofNat 64 (8 * (len - (k + 1)))) .full (u64ListBytes b1.2.2) := by
      conv => rhs; rw [hb1Cons]
      have hIdx : len - 1 - k = len - (k + 1) := by omega
      rw [u64ListBytes_cons, hIdx, ptsTo_append (by simp [u64ListBytes_length, hb0Len]; omega)]
      simp only [length_leBytes64]
      rw [bv64_add_add8_eq (by omega)]
      have hIdx2 : len - (k + 1) + 1 = len - k := by omega
      rw [hIdx2]
    refine Entails.trans ?_ (arm64ProgN_wpBlockTerm_of_bufReaches (F := F) hStep ?_ (by rintro _ _ _ ⟨_, (⟨_, h⟩ | ⟨_, h⟩)⟩ <;> cases h))
    · rw [hSplitMid]
      simp only [arm64_interpBufMem_cons, arm64_interpBufMem_nil, arm64_interpBufCell_init,
        arm64_interpBufCell_uninit, sepConj_emp, F]
      sep_perm
    rintro nb nvs nrs m' ⟨rfl, (⟨hLt, hJ⟩ | ⟨hEq, hJ⟩)⟩
    · injection hJ with hNb hNvs hNrs; subst hNb hNvs
      refine Entails.trans ?_ (ih (mid - (k + 1)) (by omega) (k + 1) rfl hLt)
      simp only [arm64_interpBufMem_cons, arm64_interpBufMem_nil, arm64_interpBufCell_init,
        sepConj_emp, F, m1]
      rw [← hMergeFwd, ← hMergeBwd]
      sep_perm
    · injection hJ with hNb hNvs hNrs; subst hNb hNvs
      have hExit54 := blk54_exit_wp (cfg := cfg) (onExit := onExit) (tailPost := tailPost) (d := d)
        hP3 hMemcpy hMidLo hMidHi hLenLe32 hYsLen hPermOrig hSortX hSortY hPtrBound hPost
      have hExit54' :
          (ptsTo ptr .full (u64ListBytes (xs ++ ys)) ∗
           ptsTo (ab 0) .full (u64ListBytes f1.2.2) ∗
           ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * (k + 1))) (8 * (len - 2 * (k + 1))) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (8 * (len - (k + 1)))) .full (u64ListBytes b1.2.2) ∗
           ptsToUninit (ab 0 + BitVec.ofNat 64 (8 * len)) (256 - 8 * len) ∗ R) ⊢
          wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
            quicksortU64_l2 ab post tailPost onExit
            54 [.int .w64 (BitVec.ofNat 64 (8 * len)),
                .int .w64 (ptr + BitVec.ofNat 64 (8 * (mid + f1.2.1))),
                .int .w64 ((ptr + BitVec.ofNat 64 (8 * (mid + b1.2.1))) - 8#64),
                .int .w64 (ptr + BitVec.ofNat 64 (8 * f1.1)),
                .int .w64 (BitVec.ofNat 64 (k + 1)),
                .int .w64 ((ptr + BitVec.ofNat 64 (8 * b1.1)) - 8#64),
                .int .w64 ptr,
                .int .w64 (BitVec.ofNat 64 len)] := by
        simpa only [f1, b1, hEq] using hExit54
      refine Entails.trans ?_ hExit54'
      simp only [arm64_interpBufMem_cons, arm64_interpBufMem_nil, arm64_interpBufCell_init,
        sepConj_emp, F, m1]
      rw [← hMergeFwd, ← hMergeBwd]
      sep_perm

/-- Main exported Tier-0 `MidProg` specification for the inlined `small_sort_network` (`len < 33`)
    sub-CFG of `quicksortU64_l2` starting at block `1` (`PC 0x30`, args `[ptr, len]`). -/
public theorem quicksortU64_small_sort_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {d memcpyStack : Nat} {ptr : BitVec 64} {xs : List (BitVec 64)} {R : SepProp}
    (hP3 : P.fns 3 = none)
    (hMemcpy : ∀ dstBs srcBs : List (BitVec 8),
      ext.calls 3 15 (V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)))
    (hSmall : xs.length < 33)
    (hPost : ∀ ys : List (BitVec 64), UnstableSortedByKey BitVec.toNat xs ys →
      (|==> (ptsTo ptr .full (u64ListBytes ys) ∗ ptsToUninit (ab 0) 256 ∗ R)) ⊢ post []) :
    (ptsTo ptr .full (u64ListBytes xs) ∗ ptsToUninit (ab 0) 256 ∗ R) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU64_l2 ab post tailPost onExit
        1 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length)] := by
  by_cases hLt2 : xs.length < 2
  · -- Case 1: len < 2 -> blk 1 -> blk 59 (ret)
    have hSorted : UnstableSortedByKey BitVec.toNat xs xs := by
      cases xs with
      | nil => exact UnstableSortedByKey.nil
      | cons a tl =>
        cases tl with
        | nil => exact UnstableSortedByKey.singleton a
        | cons _ _ => simp only [List.length_cons] at hLt2; omega
    have hReach : BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase
        (fun out m => m = [] ∧ out = .ret [] [])
        1 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length)] [] [] := by
      buf_enter; buf_pure; buf_branch
      · buf_enter; buf_ret; exact ⟨rfl, rfl⟩
      · rename_i hGe2; exfalso
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hGe2; omega
    refine Entails.trans ?_ (arm64ProgN_wpBlockTerm_of_bufReaches
      (F := ptsTo ptr .full (u64ListBytes xs) ∗ ptsToUninit (ab 0) 256 ∗ R) hReach
      (by rintro _ _ _ _ ⟨_, h⟩; cases h) ?_)
    · simp only [arm64_interpBufMem_nil, emp_sepConj]; exact Entails.refl _
    rintro vals nrs m' ⟨rfl, hRet⟩
    injection hRet with hVals _; subst hVals
    simp only [arm64_interpBufMem_nil, emp_sepConj]
    exact Entails.trans (bupd_intro _) (hPost xs hSorted)
  · have hGe2 : 2 ≤ xs.length := by omega
    have hNeNil : u64ListBytes xs ≠ [] := by
      intro h; have := congrArg List.length h; simp [u64ListBytes_length] at this; omega
    -- Extract ptr.toNat + 8 * xs.length ≤ USER_VA_LIMIT < 2^64 without consuming ptsTo
    refine Entails.trans (sepConj_mono (assert_pure_left (ptsTo_va_bound hNeNil)) (Entails.refl _)) ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hPtrVa => ?_
    simp only [u64ListBytes_length] at hPtrVa
    have hPtrBound : ptr.toNat + 8 * xs.length < 2 ^ 64 := by
      have hU : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
      omega
    let mid := xs.length / 2
    have hLshr : BitVec.ofNat 64 xs.length >>> 1 = BitVec.ofNat 64 mid := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      have h1 : xs.length % 2 ^ 64 = xs.length := by omega
      have h2 : mid % 2 ^ 64 = mid := by omega
      simp only [h1, h2, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      rfl
    have hMidShl : BitVec.ofNat 64 mid <<< 3 = BitVec.ofNat 64 (8 * mid) := bv64_ofNat_shl3 (by omega)
    by_cases hLt18 : xs.length < 18
    · -- Case 2: 2 ≤ len < 18 -> blk 1 -> blk 2 -> blk 3 -> blk 10 -> blk 59 (ret)
      have hPass : BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase
          (fun out m => ∃ ys, UnstableSortedByKey BitVec.toNat xs ys ∧
            m = [BufCell.init ptr .full (u64ListBytes ys)] ∧
            out = .jump 10 [.int .w64 (ptr + BitVec.ofNat 64 (8 * mid)),
                            .int .w64 (BitVec.ofNat 64 mid),
                            .int .w64 ptr,
                            .int .w64 ptr,
                            .int .w64 (BitVec.ofNat 64 xs.length)] [])
          1 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length)] []
          [BufCell.init ptr .full (u64ListBytes xs)] := by
        buf_enter; buf_pure; buf_branch
        · rename_i hLt; exfalso
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hLt; omega
        · rename_i _
          buf_enter; buf_pure
          have hCmp18 : (BitVec.ofNat 64 xs.length).ult 18#64 = true := by
            simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
          simp only [hLshr, hMidShl, hCmp18, ↓reduceIte]
          refine blk3_to_blk10_bufReaches hGe2 (by omega) ?_
          intro ys hSort
          exact ⟨ys, hSort, rfl, rfl⟩
      refine Entails.trans ?_ (arm64ProgN_wpBlockTerm_of_bufReaches
        (F := ptsToUninit (ab 0) 256 ∗ R) hPass ?_ (by rintro _ _ _ ⟨_, _, _, h⟩; cases h))
      · simp only [arm64_interpBufMem_cons, arm64_interpBufMem_nil, arm64_interpBufCell_init, sepConj_emp]; sep_perm
      rintro nb nvs nrs m' ⟨ys, hSort, rfl, hJ10⟩
      injection hJ10 with hNb hNvs hNrs; subst hNb hNvs
      have hRet : BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase
          (fun out m => m = [] ∧ out = .ret [] [])
          10 [.int .w64 (ptr + BitVec.ofNat 64 (8 * mid)),
              .int .w64 (BitVec.ofNat 64 mid),
              .int .w64 ptr,
              .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 xs.length)] [] [] := by
        buf_enter; buf_pure; buf_branch
        · buf_enter; buf_ret; exact ⟨rfl, rfl⟩
        · rename_i hGe18; exfalso
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hGe18; omega
      refine Entails.trans ?_ (arm64ProgN_wpBlockTerm_of_bufReaches
        (F := ptsTo ptr .full (u64ListBytes ys) ∗ ptsToUninit (ab 0) 256 ∗ R) hRet
        (by rintro _ _ _ _ ⟨_, h⟩; cases h) ?_)
      · simp only [arm64_interpBufMem_cons, arm64_interpBufMem_nil, arm64_interpBufCell_init,
          sepConj_emp, emp_sepConj]; sep_perm
      rintro vals nrs' m'' ⟨rfl, hR⟩
      injection hR with hVals _; subst hVals
      simp only [arm64_interpBufMem_nil, emp_sepConj]
      exact Entails.trans (bupd_intro _) (hPost ys hSort)
    · -- Case 3: 18 ≤ len ≤ 32 -> sort left half [0..mid), sort right half [mid..len), merge in blk 52..59
      have hGe18 : 18 ≤ xs.length := by omega
      have hMidLo : 9 ≤ mid := by omega
      have hMidHi : mid ≤ 16 := by omega
      have hRightLo : 9 ≤ xs.length - mid := by omega
      have hRightHi : xs.length - mid ≤ 16 := by omega
      let xsL := xs.take mid
      let xsR := xs.drop mid
      have hLenL : xsL.length = mid := List.length_take_of_le (by omega)
      have hLenR : xsR.length = xs.length - mid := List.length_drop
      have hSplitPtr : ptsTo ptr .full (u64ListBytes xs) =
          ptsTo ptr .full (u64ListBytes xsL) ∗
          ptsTo (ptr + BitVec.ofNat 64 (8 * mid)) .full (u64ListBytes xsR) :=
        u64Array_split_at ptr .full xs mid (by omega) (by omega)
      -- Step 3a: blk 1 -> blk 2 -> blk 3 -> blk 10 -> blk 11 -> blk 3 (sorting left half xsL)
      have hPass1 : BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase
          (fun out m => ∃ ysL, UnstableSortedByKey BitVec.toNat xsL ysL ∧
            m = [BufCell.init ptr .full (u64ListBytes ysL)] ∧
            out = .jump 10 [.int .w64 (ptr + BitVec.ofNat 64 (8 * mid)),
                            .int .w64 (BitVec.ofNat 64 mid),
                            .int .w64 ptr,
                            .int .w64 ptr,
                            .int .w64 (BitVec.ofNat 64 xs.length)] [])
          1 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length)] []
          [BufCell.init ptr .full (u64ListBytes xsL)] := by
        buf_enter; buf_pure; buf_branch
        · rename_i hLt; exfalso
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hLt; omega
        · rename_i _
          buf_enter; buf_pure
          have hCmp18 : (BitVec.ofNat 64 xs.length).ult 18#64 = false := by
            simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
          simp only [hLshr, hMidShl, hCmp18, Bool.false_eq_true, ↓reduceIte]
          rw [← hLenL]
          refine blk3_to_blk10_bufReaches (by omega) (by omega) ?_
          intro ysL hSortL
          exact ⟨ysL, hSortL, rfl, rfl⟩
      refine Entails.trans ?_ (arm64ProgN_wpBlockTerm_of_bufReaches
        (F := ptsTo (ptr + BitVec.ofNat 64 (8 * mid)) .full (u64ListBytes xsR) ∗ ptsToUninit (ab 0) 256 ∗ R)
        hPass1 ?_ (by rintro _ _ _ ⟨_, _, _, h⟩; cases h))
      · rw [hSplitPtr]
        simp only [arm64_interpBufMem_cons, arm64_interpBufMem_nil, arm64_interpBufCell_init, sepConj_emp]
        sep_perm
      rintro nb1 nvs1 nrs1 m1 ⟨ysL, hSortL, rfl, hJ10⟩
      injection hJ10 with hNb1 hNvs1 hNrs1; subst hNb1 hNvs1
      -- Step 3b: blk 10 -> blk 11 -> blk 3 -> blk 10 -> blk 11 -> blk 12 -> blk 52 (sorting right half xsR)
      have hMidNePtr : ptr + BitVec.ofNat 64 (8 * mid) ≠ ptr := by
        intro h
        have hSub : BitVec.ofNat 64 (8 * mid) = 0#64 := by
          have := congrArg (fun x => x - ptr) h
          rw [BitVec.add_comm ptr, BitVec.add_sub_cancel, BitVec.sub_self] at this
          exact this
        have hN := congrArg BitVec.toNat hSub
        simp only [BitVec.toNat_ofNat] at hN
        omega
      have hLenSubMid : BitVec.ofNat 64 xs.length - BitVec.ofNat 64 mid = BitVec.ofNat 64 xsR.length := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hLenR]
        omega
      have hPass2a : BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase
          (fun out m => ∃ ysR, UnstableSortedByKey BitVec.toNat xsR ysR ∧
            m = [BufCell.init (ptr + BitVec.ofNat 64 (8 * mid)) .full (u64ListBytes ysR)] ∧
            out = .jump 10 [.int .w64 (ptr + BitVec.ofNat 64 (8 * mid)),
                            .int .w64 (BitVec.ofNat 64 mid),
                            .int .w64 (ptr + BitVec.ofNat 64 (8 * mid)),
                            .int .w64 ptr,
                            .int .w64 (BitVec.ofNat 64 xs.length)] [])
          10 [.int .w64 (ptr + BitVec.ofNat 64 (8 * mid)),
              .int .w64 (BitVec.ofNat 64 mid),
              .int .w64 ptr,
              .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 xs.length)] []
          [BufCell.init (ptr + BitVec.ofNat 64 (8 * mid)) .full (u64ListBytes xsR)] := by
        buf_enter; buf_pure; buf_branch
        · rename_i hLt; exfalso
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hLt; omega
        · rename_i _
          buf_enter; buf_pure; buf_branch
          · rename_i _
            rw [hLenSubMid]
            refine blk3_to_blk10_bufReaches (by omega) (by omega) ?_
            intro ysR hSortR
            exact ⟨ysR, hSortR, rfl, rfl⟩
          · rename_i hNe; exfalso
            simp only [beq_self_eq_true, not_true_eq_false] at hNe
      refine Entails.trans ?_ (arm64ProgN_wpBlockTerm_of_bufReaches
        (F := ptsTo ptr .full (u64ListBytes ysL) ∗ ptsToUninit (ab 0) 256 ∗ R)
        hPass2a ?_ (by rintro _ _ _ ⟨_, _, _, h⟩; cases h))
      · simp only [arm64_interpBufMem_cons, arm64_interpBufMem_nil, arm64_interpBufCell_init, sepConj_emp]; sep_perm
      rintro nb2 nvs2 nrs2 m2 ⟨ysR, hSortR, rfl, hJ10'⟩
      injection hJ10' with hNb2 hNvs2 hNrs2; subst hNb2 hNvs2
      -- Step 3c: blk 10 -> blk 11 -> blk 12 -> blk 52
      have hTo52 : BufReaches (promoteFn quicksortU64_l2 Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase
          (fun out m => m = [] ∧
            out = .jump 52 [.int .w64 (ptr + BitVec.ofNat 64 (8 * mid)),
                            .int .w64 (BitVec.ofNat 64 mid),
                            .int .w64 ptr,
                            .int .w64 (BitVec.ofNat 64 xs.length)] [])
          10 [.int .w64 (ptr + BitVec.ofNat 64 (8 * mid)),
              .int .w64 (BitVec.ofNat 64 mid),
              .int .w64 (ptr + BitVec.ofNat 64 (8 * mid)),
              .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 xs.length)] [] [] := by
        buf_enter; buf_pure; buf_branch
        · rename_i hLt; exfalso
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hLt; omega
        · rename_i _
          buf_enter; buf_pure; buf_branch
          · rename_i hEq; exfalso
            simp only [beq_iff_eq] at hEq; exact hMidNePtr hEq
          · rename_i _
            buf_enter; buf_pure
            exact BufReaches.done _ _ _ _ ⟨rfl, rfl⟩
      have hYsLLen : ysL.length = mid := by rw [hSortL.length_eq, hLenL]
      have hYsRLen : ysR.length = xs.length - mid := by rw [hSortR.length_eq, hLenR]
      have hPermXY : (ysL ++ ysR).Perm xs := by
        have hP := hSortL.1.append hSortR.1
        rwa [List.take_append_drop] at hP
      have hMergePtr : ptsTo ptr .full (u64ListBytes ysL) ∗
          ptsTo (ptr + BitVec.ofNat 64 (8 * mid)) .full (u64ListBytes ysR) =
          ptsTo ptr .full (u64ListBytes (ysL ++ ysR)) := by
        rw [u64ListBytes_append, ptsTo_append (by simp [u64ListBytes_length, hYsLLen, hYsRLen]; omega)]
        simp [u64ListBytes_length, hYsLLen]
      refine Entails.trans ?_ (arm64ProgN_wpBlockTerm_of_bufReaches
        (F := ptsTo ptr .full (u64ListBytes (ysL ++ ysR)) ∗ ptsToUninit (ab 0) 256 ∗ R)
        hTo52 ?_ (by rintro _ _ _ ⟨_, h⟩; cases h))
      · simp only [arm64_interpBufMem_cons, arm64_interpBufMem_nil, arm64_interpBufCell_init,
          sepConj_emp, emp_sepConj]
        rw [← hMergePtr]; sep_perm
      rintro nb3 nvs3 nrs3 m3 ⟨rfl, hJ52⟩
      injection hJ52 with hNb3 hNvs3 hNrs3; subst hNb3 hNvs3
      simp only [arm64_interpBufMem_nil, emp_sepConj]
      have hSumLen : ysL.length + ysR.length = xs.length := by omega
      have hYsLR : ysR.length = ysL.length ∨ ysR.length = ysL.length + 1 := by omega
      rw [← hYsLLen, ← hSumLen]
      exact blk52_merge_wp hP3 hMemcpy (by omega) (by omega) (by omega) hYsLR hPermXY hSortL.2 hSortR.2 (by omega) hPost

end VerifiedLibraries.RustStd.Sort
