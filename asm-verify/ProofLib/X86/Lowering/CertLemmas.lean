/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Lowering.CertDefs

import ProofLib.X86.V4.L0Machine
import ProofLib.X86.Lowering.RulesSimd
import ProofLib.X86.Logic.Hoare
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Core.V4.Core.Eval

/-!
# Shared Lowering Certificate Soundness Lemmas (`ProofLib.X86.Lowering.CertLemmas`)

Symbolic-location, op-stream, stack-frame, bitvector, flag, and memory helper lemmas used privately
by the instruction-family lowering soundness modules.
-/

set_option autoImplicit false

namespace ProofLib.X86.Lowering

open _root_.X86 (Reg64 Reg8 XmmReg CondCode X86Regs OpSize baseDispAddr)
open _root_.X86.ObjLink (CodeAtom RelocSite TargetRef LinkPlacement CodeAtomLoaded
  codeAtomRealizesSlice codeAtomRealizesSlice_bounds)
open AtomSep AtomSep.IPM
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Core.V5
open ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open scoped X86.SepNotation

/-! ## 5. Core Symbolic-Location, Op-Stream, Ghost-Tail, & Stack-Frame Lemmas -/
public theorem reg64_toNat_inj {a b : Reg64} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [Reg64.toNat] at h)
private theorem reg64_toNat_list_inj {as bs : List Reg64}
    (h : as.map Reg64.toNat = bs.map Reg64.toNat) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs with | nil => rfl | cons _ _ => simp at h
  | cons a as ih =>
      cases bs with
      | nil => simp at h
      | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at h; rw [reg64_toNat_inj h.1, ih h.2]
public theorem x86LocIdx_list_inj {as bs : List X86Loc}
    (h : as.map x86LocIdx = bs.map x86LocIdx) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs with | nil => rfl | cons _ _ => simp at h
  | cons a as ih =>
      cases bs with
      | nil => simp at h
      | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at h; rw [x86LocIdx_inj h.1, ih h.2]
public theorem regInList_iff (r : Reg64) (rs : List Reg64) :
    regInList r rs = true ↔ r ∈ rs := by
  induction rs with
  | nil => simp [regInList]
  | cons r' rest ih =>
      simp only [regInList, List.any_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons] at ih ⊢
      exact ⟨fun h => h.elim (fun he => Or.inl (reg64_toNat_inj he).symm) (fun hr => Or.inr (ih.mp hr)),
             fun h => h.elim (fun he => Or.inl (he ▸ rfl)) (fun hr => Or.inr (ih.mpr hr))⟩
public theorem regNotRsp_sound {r : Reg64} (h : regNotRsp r = true) : r ≠ .rsp := by
  intro he; subst he; simp [regNotRsp] at h
public theorem X86FrameState.beq_eq {a b : X86FrameState}
    (h : X86FrameState.beq a b = true) : a = b := by
  cases a; cases b
  simp only [X86FrameState.beq, Bool.and_eq_true, beq_iff_eq] at h; rw [reg64_toNat_list_inj h.1, h.2]
public theorem notTlsPairedBool_sound {relocs : List RelocSite} {r : RelocSite}
    (h : notTlsPairedBool relocs r = true) : notTlsPaired relocs r := by
  intro r1 hr1
  have hall := List.all_eq_true.mp h r1 hr1
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hall
  constructor
  · intro hk
    rcases hall.1 with hne | hoff
    · exact absurd hk hne
    · exact hoff
  · intro hk
    rcases hall.2 with hne | ⟨h5, h6⟩
    · exact absurd hk hne
    · exact ⟨h5, h6⟩
public theorem SymLocs.lookup_kill (m : SymLocs) (l l' : X86Loc) :
    (m.kill l).lookup l' = if l' = l then none else m.lookup l' := by
  induction m with
  | nil => simp [SymLocs.kill, SymLocs.lookup]
  | cons p rest ih =>
      rcases p with ⟨l0, v0⟩
      simp only [SymLocs.kill, List.filter_cons]
      by_cases h0 : x86LocIdx l0 = x86LocIdx l
      · have heq0 : l0 = l := x86LocIdx_inj h0
        subst heq0; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, SymLocs.lookup]
        change (SymLocs.kill rest l0).lookup l' = _
        rw [ih]
        by_cases hl : l' = l0
        · subst hl; simp
        · have hidx : x86LocIdx l0 ≠ x86LocIdx l' := fun h => hl (x86LocIdx_inj h).symm
          simp [hl, beq_eq_false_iff_ne.mpr hidx]
      · have hne0 : (x86LocIdx l0 != x86LocIdx l) = true := bne_iff_ne.mpr h0
        simp only [hne0, ↓reduceIte, SymLocs.lookup]
        change (if (x86LocIdx l0 == x86LocIdx l') = true then some v0 else (SymLocs.kill rest l).lookup l') = _
        by_cases h1 : x86LocIdx l0 = x86LocIdx l'
        · have heq1 : l0 = l' := x86LocIdx_inj h1
          subst heq1
          have hne' : l0 ≠ l := fun h => h0 (congrArg x86LocIdx h)
          simp [hne']
        · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte, ih]
public theorem SymLocs.toMap_kill (m : SymLocs) (l : X86Loc) :
    (m.kill l).toMap = killLocMap m.toMap l := by
  funext l'; exact SymLocs.lookup_kill m l l'
public theorem SymLocs.toMap_set (m : SymLocs) (l : X86Loc) (v : VarId) :
    (m.set l v).toMap = setLocMap m.toMap l v := by
  funext l'
  simp only [SymLocs.toMap, SymLocs.set, SymLocs.lookup, setLocMap]
  by_cases h : l' = l
  · subst h; simp
  · have hidx : x86LocIdx l ≠ x86LocIdx l' := fun he => h (x86LocIdx_inj he).symm
    simp only [beq_eq_false_iff_ne.mpr hidx, Bool.false_eq_true, ↓reduceIte, h,
      SymLocs.lookup_kill]
public theorem SymLocs.toMap_shift (k : Nat) (m : SymLocs) :
    (m.shift k).toMap = shiftLocMap k m.toMap := by
  funext l'
  induction m with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l0, v0⟩
      simp only [SymLocs.toMap, SymLocs.shift, List.map_cons, SymLocs.lookup, shiftLocMap] at ih ⊢
      by_cases h : x86LocIdx l0 = x86LocIdx l'
      · simp [h]
      · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte, ih]
public theorem SymLocs.lookup_set_self (m : SymLocs) (l : X86Loc) (v : VarId) :
    (m.set l v).lookup l = some v := by
  have h := congrFun (SymLocs.toMap_set m l v) l
  simpa [SymLocs.toMap, setLocMap] using h
public theorem SymLocs.lookup_set_ne (m : SymLocs) {l l' : X86Loc} (v : VarId) (hNe : l' ≠ l) :
    (m.set l v).lookup l' = m.lookup l' := by
  have h := congrFun (SymLocs.toMap_set m l v) l'
  simpa [SymLocs.toMap, setLocMap, hNe] using h
public theorem SymLocs.lookup_shift (k : Nat) (m : SymLocs) (l : X86Loc) :
    (m.shift k).lookup l = (m.lookup l).map (· + k) := by
  have h := congrFun (SymLocs.toMap_shift k m) l
  simpa [SymLocs.toMap, shiftLocMap] using h
public theorem SymLocs.toMap_setMany (m : SymLocs) (us : List (X86Loc × VarId)) :
    (m.setMany us).toMap = setLocsMap m.toMap us := by
  induction us generalizing m with
  | nil => rfl
  | cons p rest ih =>
      change ((m.set p.1 p.2).setMany rest).toMap = setLocsMap (setLocMap m.toMap p.1 p.2) rest
      rw [ih, SymLocs.toMap_set]
public theorem SymLocs.lookup_killAll (m : SymLocs) (ls : List X86Loc) (l : X86Loc) :
    (m.killAll ls).lookup l = if ls.any (fun x => x86LocIdx x == x86LocIdx l) then none else m.lookup l := by
  induction ls generalizing m with
  | nil => rfl
  | cons x rest ih =>
      change ((m.kill x).killAll rest).lookup l = _
      rw [ih, SymLocs.lookup_kill, List.any_cons]
      by_cases hr : rest.any (fun y => x86LocIdx y == x86LocIdx l) = true
      · simp [hr]
      · simp only [hr, Bool.or_false]
        by_cases hx : l = x
        · subst hx; simp
        · have hidx : x86LocIdx x ≠ x86LocIdx l := fun h => hx (x86LocIdx_inj h).symm
          simp [hx, beq_eq_false_iff_ne.mpr hidx]
public theorem symAluFlags_toMap (m : SymLocs) (dst : Reg64) (n : Nat)
    (vRes vCf vPf vZf vSf vOf : VarId) :
    (symAluFlags m dst n vRes vCf vPf vZf vSf vOf).toMap =
      aluFlagsLocMap m.toMap dst n vRes vCf vPf vZf vSf vOf := by
  unfold symAluFlags aluFlagsLocMap; rw [SymLocs.toMap_setMany, SymLocs.toMap_kill, SymLocs.toMap_shift]
  funext l
  cases l with
  | gpr r => simp [setLocsMap, setLocMap, killLocMap]
  | xmm x | ymmHi x => simp [setLocsMap, setLocMap, killLocMap]
  | flag f => cases f <;> simp [setLocsMap, setLocMap, killLocMap]
public theorem condFlagsOkBool_sound {cc : CondCode} {m : SymLocs}
    (h : condFlagsOkBool cc m = true) : condFlagsOk cc m.toMap := by
  cases cc <;> simp_all [condFlagsOkBool, condFlagsOk, SymLocs.toMap]
public theorem cert_condFlagsOk_shift {cc : CondCode} {locMap : X86LocMap} (n : Nat)
    (h : condFlagsOk cc locMap) : condFlagsOk cc (shiftLocMap n locMap) := by
  cases cc <;> simp_all [condFlagsOk, shiftLocMap]
public theorem cert_wpOps_append (ctx : X86L1Ctx x86V4Arch) (ops1 ops2 : List Op)
    (env : List Val) (k : List Val → X86.SepProp) :
    wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (ops1 ++ ops2) env k =
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops1 env
        (fun env' => wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops2 env' k) := by
  induction ops1 generalizing env with
  | nil => rfl
  | cons o os ih =>
      simp only [List.cons_append, wpOps]
      congr 1; funext env'; exact ih env'
private theorem eq_of_beqOp {a b : Op} (h : beqOp a b = true) : a = b := by
  let fnA : V4Fn := { cc := 0, entry := 0, allocas := [], blocks := [{ params := [], ops := [a], term := .unreachable }] }
  let fnB : V4Fn := { cc := 0, entry := 0, allocas := [], blocks := [{ params := [], ops := [b], term := .unreachable }] }
  have hFn : beqV4Fn fnA fnB = true := by
    simp [fnA, fnB, beqV4Fn, beqList, beqV4Block, beqTerm, h]
  have hEq := (beqV4Fn_eq_true_iff fnA fnB).mp hFn
  have hBlk := congrArg V4Fn.blocks hEq
  simp only [fnA, fnB, List.cons.injEq, and_true] at hBlk
  have hOps := congrArg V4Block.ops hBlk
  simpa using hOps
public theorem stripPrefixOps_sound {exp actual rest : List Op}
    (h : stripPrefixOps exp actual = some rest) : actual = exp ++ rest := by
  induction exp generalizing actual with
  | nil =>
      simp only [stripPrefixOps, Option.some.injEq] at h; simp [h]
  | cons e es ih =>
      cases actual with
      | nil => simp [stripPrefixOps] at h
      | cons a as =>
          simp only [stripPrefixOps] at h
          cases hEq : beqOp e a with
          | false => simp [hEq] at h
          | true =>
              simp only [hEq, ↓reduceIte] at h; rw [eq_of_beqOp hEq, ih h]; rfl
public theorem checkRawTableEntries_sound {entries : List RawTableEntry}
    (h : checkRawTableEntries entries = true) :
    RawTableConsistent x86V4Arch (rawTableLookup entries) := by
  intro id entry hLk; unfold rawTableLookup at hLk
  cases hFind : entries.find? (fun e => e.id == id) with
  | none => simp [hFind] at hLk
  | some e =>
      simp only [hFind, Option.some.injEq] at hLk; subst hLk
      have hMem : e ∈ entries := List.mem_of_find?_eq_some hFind
      have hId : e.id = id := beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hFind).1
      have hAll := List.all_eq_true.mp h e hMem
      rw [hId] at hAll
      cases hTab : x86RawTable id with
      | none => simp [hTab] at hAll
      | some triple =>
          rcases triple with ⟨eff', timing', retTys'⟩
          simp only [hTab, Bool.and_eq_true] at hAll
          rcases hAll with ⟨⟨h1, h2⟩, h3⟩
          have he1 : e.eff = eff' := by
            have hAux : ∀ a b : RawEffect, (a == b) = true → a = b := fun a b h => by
              cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)
            exact hAux _ _ h1
          have he2 : e.timing = timing' := by
            have hAux : ∀ a b : RawTiming, (a == b) = true → a = b := fun a b h => by
              cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)
            exact hAux _ _ h2
          have he3 : e.retTys = retTys' := by
            have hTy : ∀ a b : Ty, (a == b) = true → a = b := fun a b h => by
              cases a with
              | bool => cases b with | bool => rfl | _ => simp [BEq.beq] at h
              | v128 => cases b with | v128 => rfl | _ => simp [BEq.beq] at h
              | int w1 =>
                  cases b with
                  | int w2 =>
                      cases w1 <;> cases w2 <;> first | rfl | (exfalso; revert h; decide)
                  | _ => simp [BEq.beq] at h
            have hList : ∀ (xs ys : List Ty), (xs == ys) = true → xs = ys := by
              intro xs
              induction xs with
              | nil => intro ys h; cases ys with | nil => rfl | cons _ _ => simp at h
              | cons x xs ih =>
                  intro ys h
                  cases ys with
                  | nil => simp at h
                  | cons y ys =>
                      simp only [BEq.beq, List.beq, Bool.and_eq_true] at h; rw [hTy x y h.1, ih ys h.2]
            exact hList _ _ h3
          change x86RawTable id = some (e.eff, e.timing, e.retTys)
          rw [hTab, he1, he2, he3]

/-- Ghost tail appended to every block's SSA environment to track `rsp`, `df`, and all six
    System V callee-saved GPRs (`rbx, rbp, r12..r15`) through existing `l1_rule_*` theorems. -/
@[expose] public def blockTail (rb0 : X86Regs) (fs : X86FrameState) : List Val :=
  [ .int .w64 (rb0.readReg64 .rsp - BitVec.ofNat 64 fs.totalOff)
  , .bool rb0.rflags.df
  , .int .w64 (rb0.readReg64 .rbx)
  , .int .w64 (rb0.readReg64 .rbp)
  , .int .w64 (rb0.readReg64 .r12)
  , .int .w64 (rb0.readReg64 .r13)
  , .int .w64 (rb0.readReg64 .r14)
  , .int .w64 (rb0.readReg64 .r15) ]
public theorem envGet_append_lt {env tail : List Val} {v : VarId} (hv : v < env.length) :
    envGet (env ++ tail) v = envGet env v := by
  simp only [envGet, List.getD, List.getElem?_append_left hv]
public theorem envGet_append_ge {env tail : List Val} {k : Nat} :
    envGet (env ++ tail) (env.length + k) = envGet tail k := by
  rw [Nat.add_comm]; exact envGet_append_shift env tail k
private theorem envGetList_append_lt {env tail : List Val} {vs : List VarId}
    (hvs : varsInBounds env.length vs = true) :
    envGetList (env ++ tail) vs = envGetList env vs := by
  unfold envGetList
  apply List.map_congr_left
  intro v hv
  have hlt := List.all_eq_true.mp hvs v hv
  exact envGet_append_lt (of_decide_eq_true hlt)
private theorem SymLocs.lookup_ofParamsAux (locs : List X86Loc) (acc : SymLocs) (l : X86Loc) :
    ((SymLocs.ofParamsAux locs acc).lookup l =
      match locs.reverse.findIdx? (fun x => x86LocIdx x == x86LocIdx l) with
      | some i => some i
      | none => (acc.lookup l).map (· + locs.length)) := by
  induction locs generalizing acc with
  | nil => simp [SymLocs.ofParamsAux]
  | cons x rest ih =>
      simp only [SymLocs.ofParamsAux, ih, List.reverse_cons, List.length_cons]
      have hset : ((acc.shift 1).set x 0).lookup l =
          if x86LocIdx x == x86LocIdx l then some 0 else (acc.lookup l).map (· + 1) := by
        have h1 := congrFun (SymLocs.toMap_set (acc.shift 1) x 0) l
        have h2 := congrFun (SymLocs.toMap_shift 1 acc) l
        simp only [SymLocs.toMap, setLocMap, shiftLocMap] at h1 h2; rw [h1, h2]
        by_cases hx : l = x
        · subst hx; simp
        · have hidx : x86LocIdx x ≠ x86LocIdx l := fun he => hx (x86LocIdx_inj he).symm
          simp [hx, beq_eq_false_iff_ne.mpr hidx]
      rw [hset]
      cases hf : rest.reverse.findIdx? (fun y => x86LocIdx y == x86LocIdx l) with
      | some i =>
          have hApp : (rest.reverse ++ [x]).findIdx? (fun y => x86LocIdx y == x86LocIdx l) = some i := by
            rw [List.findIdx?_append, hf]; rfl
          simp [hApp]
      | none =>
          rw [List.findIdx?_append, hf]
          by_cases hx : (x86LocIdx x == x86LocIdx l) = true
          · simp [hx]
          · simp only [hx, Option.or_none, List.findIdx?_cons, Bool.false_eq_true, ↓reduceIte,
              List.findIdx?_nil, Option.map_none]
            cases acc.lookup l with
            | none => rfl
            | some v => simp [Nat.add_assoc, Nat.add_comm 1]
private theorem findIdx?_some_spec {α : Type} {p : α → Bool} {ls : List α} {idx : Nat}
    (h : ls.findIdx? p = some idx) :
    ∃ hlt : idx < ls.length, p ls[idx] = true := by
  induction ls generalizing idx with
  | nil => simp at h
  | cons a rest ih =>
      simp only [List.findIdx?_cons] at h
      cases hp : p a with
      | true =>
          simp only [hp, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨Nat.zero_lt_succ _, hp⟩
      | false =>
          simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
          rcases h with ⟨j, hj, rfl⟩
          rcases ih hj with ⟨hlt, hpred⟩
          exact ⟨Nat.succ_lt_succ hlt, hpred⟩
public theorem SymLocs.mkBlockEntry_agrees {pLocs : List X86Loc} {fs : X86FrameState}
    {rb0 rb : X86Regs} {args : List Val}
    (hArgsLen : args.length = pLocs.length)
    (hArgs : ∀ (i : Nat) (l : X86Loc) (v : Val), pLocs[i]? = some l → args[i]? = some v → v = x86LocEnv rb l)
    (hRsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - BitVec.ofNat 64 fs.totalOff)
    (hDf : rb.rflags.df = rb0.rflags.df)
    (hSaved : ∀ r, calleeSavedIdx? r ≠ none → r ∉ fs.pushed → rb.readReg64 r = rb0.readReg64 r) :
    x86EnvAgrees (SymLocs.mkBlockEntry pLocs fs).toMap (args.reverse ++ blockTail rb0 fs) rb := by
  have hSavedAgree : ∀ (saved : List (Reg64 × Nat)) (m0 : SymLocs),
      x86EnvAgrees m0.toMap (args.reverse ++ blockTail rb0 fs) rb →
      (∀ r slot, (r, slot) ∈ saved →
        calleeSavedIdx? r ≠ none ∧
        envGet (blockTail rb0 fs) slot = .int .w64 (rb0.readReg64 r)) →
      x86EnvAgrees
        (saved.foldl
          (fun acc (r, slot) =>
            if regInList r fs.pushed then acc else acc.set (.gpr r) (pLocs.length + slot)) m0).toMap
        (args.reverse ++ blockTail rb0 fs) rb := by
    intro saved
    induction saved with
    | nil => intro m0 hm0 _; exact hm0
    | cons p rest ih =>
        intro m0 hm0 hS
        rcases p with ⟨r, slot⟩
        simp only [List.foldl_cons]
        refine ih _ ?_ (fun r' s' hm => hS r' s' (List.mem_cons_of_mem _ hm))
        by_cases hPush : regInList r fs.pushed = true
        · simp only [hPush, ↓reduceIte]; exact hm0
        · simp only [hPush, Bool.false_eq_true, ↓reduceIte, SymLocs.toMap_set]
          have hNotMem : r ∉ fs.pushed := fun hm => hPush ((regInList_iff r fs.pushed).mpr hm)
          rcases hS r slot List.mem_cons_self with ⟨hCs, hSlot⟩
          refine x86EnvAgrees_set hm0 ?_
          have hRevLen : args.reverse.length = pLocs.length := by rw [List.length_reverse, hArgsLen]
          rw [← hRevLen, envGet_append_ge, hSlot, ← hSaved r hCs hNotMem]; rfl
  unfold SymLocs.mkBlockEntry
  refine hSavedAgree _ _ ?_ ?_
  · rw [SymLocs.toMap_set, SymLocs.toMap_set]
    refine x86EnvAgrees_set (x86EnvAgrees_set ?_ ?_) ?_
    · intro l v hl
      change (SymLocs.ofParamsAux pLocs []).lookup l = some v at hl
      rw [SymLocs.lookup_ofParamsAux] at hl
      cases hf : pLocs.reverse.findIdx? (fun x => x86LocIdx x == x86LocIdx l) with
      | none => simp [hf, SymLocs.lookup] at hl
      | some idx =>
          simp only [hf, Option.some.injEq] at hl; subst hl
          rcases findIdx?_some_spec hf with ⟨hlt, hpred⟩
          have hEqLoc : pLocs.reverse[idx] = l := x86LocIdx_inj (beq_iff_eq.mp hpred)
          have hLenR : pLocs.reverse.length = pLocs.length := List.length_reverse
          have hlt' : idx < args.reverse.length := by rw [List.length_reverse, hArgsLen]; omega
          rw [envGet_append_lt hlt']
          have hRevIdx : pLocs.length - 1 - idx < pLocs.length := by omega
          have hGetL : pLocs[pLocs.length - 1 - idx]? = some l := by
            rw [List.getElem?_eq_getElem hRevIdx]
            have hR := List.getElem_reverse (l := pLocs) (i := idx) (by omega)
            rw [← hEqLoc, hR]
          have hGetV : args[pLocs.length - 1 - idx]? = some args.reverse[idx] := by
            have hRevA : pLocs.length - 1 - idx < args.length := by omega
            rw [List.getElem?_eq_getElem hRevA]
            have hR := List.getElem_reverse (l := args) (i := idx) (by omega)
            simp only [hArgsLen] at hR; rw [hR]
          have hEnv : envGet args.reverse idx = args.reverse[idx] := by
            simp [envGet, List.getElem?_eq_getElem hlt']
          rw [hEnv]
          exact hArgs _ l _ hGetL hGetV
    · have h0 : pLocs.length = args.reverse.length + 0 := by simp [hArgsLen]
      rw [h0, envGet_append_ge]; simp [blockTail, envGet, x86LocEnv, hRsp]
    · have hRevLen : args.reverse.length = pLocs.length := by rw [List.length_reverse, hArgsLen]
      rw [← hRevLen, envGet_append_ge]; simp [blockTail, envGet, x86LocEnv, hDf]
  · intro r slot hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨by decide, rfl⟩
public theorem SymLocs.preservesFrame_sound {m : SymLocs} {env : List Val}
    {rb0 rb : X86Regs} {fs : X86FrameState}
    (hag : x86EnvAgrees m.toMap (env ++ blockTail rb0 fs) rb)
    (hPres : m.preservesFrame env.length fs = true) :
    rb.readReg64 .rsp = rb0.readReg64 .rsp - BitVec.ofNat 64 fs.totalOff ∧
    rb.rflags.df = rb0.rflags.df ∧
    (∀ r, calleeSavedIdx? r ≠ none → r ∉ fs.pushed → rb.readReg64 r = rb0.readReg64 r) := by
  simp only [SymLocs.preservesFrame, Bool.and_eq_true, beq_iff_eq] at hPres
  rcases hPres with ⟨⟨hRspL, hDfL⟩, hSavedL⟩
  have hRsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - BitVec.ofNat 64 fs.totalOff := by
    have h1 := x86EnvAgrees_lookup hag (l := .gpr .rsp) (v := env.length) hRspL
    have h0 : env.length = env.length + 0 := (Nat.add_zero _).symm
    rw [h0, envGet_append_ge] at h1
    change Val.int .w64 (rb0.readReg64 .rsp - BitVec.ofNat 64 fs.totalOff) =
      Val.int .w64 (rb.readReg64 .rsp) at h1
    simpa using h1.symm
  have hDf : rb.rflags.df = rb0.rflags.df := by
    have h1 := x86EnvAgrees_lookup hag (l := .flag .df) (v := env.length + 1) hDfL
    rw [envGet_append_ge] at h1
    change Val.bool rb0.rflags.df = Val.bool rb.rflags.df at h1
    simpa using h1.symm
  refine ⟨hRsp, hDf, fun r hCs hNotPush => ?_⟩
  have hCheck : ∀ (slot : Nat), (r, slot) ∈ [(.rbx, 2), (.rbp, 3), (.r12, 4), (.r13, 5), (.r14, 6), (.r15, 7)] →
      envGet (blockTail rb0 fs) slot = .int .w64 (rb0.readReg64 r) →
      rb.readReg64 r = rb0.readReg64 r := by
    intro slot hmem hSlot
    have hall := List.all_eq_true.mp hSavedL (r, slot) hmem
    simp only [Bool.or_eq_true, beq_iff_eq] at hall
    rcases hall with hP | hLk
    · exact absurd ((regInList_iff r fs.pushed).mp hP) hNotPush
    · have h1 := x86EnvAgrees_lookup hag (l := .gpr r) (v := env.length + slot) hLk
      rw [envGet_append_ge, hSlot] at h1
      simpa [x86LocEnv] using h1.symm
  cases r with
  | rbx => exact hCheck 2 (by simp) rfl
  | rbp => exact hCheck 3 (by simp) rfl
  | r12 => exact hCheck 4 (by simp) rfl
  | r13 => exact hCheck 5 (by simp) rfl
  | r14 => exact hCheck 6 (by simp) rfl
  | r15 => exact hCheck 7 (by simp) rfl
  | _ => simp [calleeSavedIdx?] at hCs
public theorem checkLocsMatchVars_sound {m : SymLocs} {env tail : List Val} {rb : X86Regs}
    {locs : List X86Loc} {vars : List VarId}
    (hag : x86EnvAgrees m.toMap (env ++ tail) rb)
    (hMatch : checkLocsMatchVars m env.length locs vars = true) :
    envGetList env vars = locs.map (x86LocEnv rb) := by
  induction locs generalizing vars with
  | nil =>
      cases vars with
      | nil => rfl
      | cons _ _ => simp [checkLocsMatchVars] at hMatch
  | cons l ls ih =>
      cases vars with
      | nil => simp [checkLocsMatchVars] at hMatch
      | cons v vs =>
          simp only [checkLocsMatchVars, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMatch
          rcases hMatch with ⟨⟨hlt, hLk⟩, hRest⟩
          have hv : envGet env v = x86LocEnv rb l := by
            rw [← envGet_append_lt hlt]
            exact x86EnvAgrees_lookup hag hLk
          simp only [envGetList, List.map_cons]
          congr 1
          exact ih hRest

/-- Callee-saved register slots pushed on stack below `rsp0` (head = lowest address). -/
@[expose] public def savedSlotsRes (rb0 : X86Regs) (rsp0 : BitVec 64) : List Reg64 → X86.SepProp
  | [] => X86.emp
  | r :: rest =>
      X86.ptsToU64 (rsp0 - BitVec.ofNat 64 (8 * (rest.length + 1))) .full (rb0.readReg64 r) ∗
      savedSlotsRes rb0 rsp0 rest

/-- Full stack-frame resource invariant tracked across every instruction of a function body. -/
@[expose] public def frameRes (rb0 : X86Regs) (cap : Nat) (fs : X86FrameState) : X86.SepProp :=
  let rsp0 := rb0.readReg64 .rsp
  X86.stackBytes (rsp0 - BitVec.ofNat 64 fs.totalOff) (cap - fs.totalOff) ∗
  X86.ptsToUninit (rsp0 - BitVec.ofNat 64 fs.totalOff) fs.frameBytes ∗
  savedSlotsRes rb0 rsp0 fs.pushed
private theorem frameRes_empty (rb0 : X86Regs) (cap : Nat) :
    frameRes rb0 cap {} = X86.stackBytes (rb0.readReg64 .rsp) cap := by
  unfold frameRes savedSlotsRes X86FrameState.totalOff
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
    BitVec.sub_zero, X86.ptsToUninit_zero, X86.sepConj_emp]

/-- Stack-frame resource invariant supporting both `allocas = []` (`allocSz = 0`, full `frameRes`)
    and singleton `allocas = [d]` (`allocSz = d.size`, with the `allocSz`-byte local buffer
    `[rsp0 - frameSize, rsp0 - (frameSize - allocSz))` owned by `midAllocaRes`). -/
@[expose] public def frameResFor (rb0 : X86Regs) (cap frameSize allocSz : Nat) (fs : X86FrameState) :
    X86.SepProp :=
  let rsp0 := rb0.readReg64 .rsp
  if allocSz == 0 then
    frameRes rb0 cap fs
  else
    let savedCap := frameSize - allocSz
    X86.stackBytes (rsp0 - BitVec.ofNat 64 frameSize) (cap - frameSize) ∗
    X86.stackBytes (rsp0 - BitVec.ofNat 64 (8 * fs.pushed.length)) (savedCap - 8 * fs.pushed.length) ∗
    savedSlotsRes rb0 rsp0 fs.pushed
public theorem frameStateOk_totalOff {cert : X86AtomCert} {fs : X86FrameState}
    (hAllocLe : certAllocaSize cert ≤ cert.frameSize)
    (hOk : frameStateOk cert fs = true) : fs.totalOff ≤ cert.frameSize := by
  unfold frameStateOk at hOk
  by_cases h0 : certAllocaSize cert == 0
  · simp only [h0, ↓reduceIte, decide_eq_true_eq] at hOk
    exact hOk
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hOk
    rcases hOk with ⟨hPushLe, hFb | ⟨hFb, hPushEq⟩⟩
    · simp [X86FrameState.totalOff, hFb]; omega
    · simp [X86FrameState.totalOff, hPushEq]; omega
public theorem frameResFor_entry_split {rb0 : X86Regs} {cap frameSize : Nat}
    {allocas : List AllocaSlot}
    (hAllocOk : match allocas with
      | [] => True
      | [d] => 0 < d.size ∧ d.size ≤ frameSize
      | _ => False)
    (hFrameLe : frameSize ≤ cap) (hCapRsp : cap ≤ (rb0.readReg64 .rsp).toNat)
    (hCap264 : cap ≤ 2 ^ 64) :
    let allocSz := match allocas with | [d] => d.size | _ => 0
    let ab : AllocaId → BitVec 64 :=
      if allocSz == 0 then fun _ => 0#64
      else fun _ => rb0.readReg64 .rsp - BitVec.ofNat 64 frameSize
    X86.stackBytes (rb0.readReg64 .rsp) cap ⊢
      (midAllocaRes x86V4Arch.logic allocas ab ∗ frameResFor rb0 cap frameSize allocSz {}) := by
  cases allocas with
  | nil =>
      simp only [midAllocaRes_nil, frameResFor, beq_self_eq_true, ↓reduceIte, frameRes_empty]
      exact X86.Entails.of_eq (X86.emp_sepConj _).symm
  | cons d rest =>
      cases rest with
      | cons _ _ => exact False.elim hAllocOk
      | nil =>
          rcases hAllocOk with ⟨hPos, hSzLe⟩
          have hNe0 : (d.size == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
          dsimp only [midAllocaRes_singleton, frameResFor, savedSlotsRes]
          simp only [hNe0, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.mul_zero,
            Nat.sub_zero, BitVec.sub_zero, X86.sepConj_emp]
          let rsp0 := rb0.readReg64 .rsp
          let savedCap := frameSize - d.size
          have hSplit1 := X86.stackBytes_split_eq (rsp := rsp0) (cap := cap) (frame := savedCap)
            (by omega) hCap264
          have hSplit2 := X86.stackBytes_split_eq
            (rsp := rsp0 - BitVec.ofNat 64 savedCap) (cap := cap - savedCap) (frame := d.size)
            (by omega) (by omega)
          have hAddr : (rsp0 - BitVec.ofNat 64 savedCap) - BitVec.ofNat 64 d.size =
              rsp0 - BitVec.ofNat 64 frameSize := by
            rw [BitVec.sub_sub, ← BitVec.ofNat_add]
            congr 1; congr 1; omega
          have hCapSub : cap - savedCap - d.size = cap - frameSize := by omega
          rw [hAddr, hCapSub] at hSplit2
          have hUninitSaved : X86.ptsToUninit (rsp0 - BitVec.ofNat 64 savedCap) savedCap =
              X86.stackBytes rsp0 savedCap := rfl
          have hBound : (rsp0 - BitVec.ofNat 64 frameSize).toNat + d.size ≤ 2 ^ 64 := by
            have hlt := rsp0.isLt
            have hRspGe : frameSize ≤ rsp0.toNat := by dsimp only [rsp0]; omega
            have hsub : (rsp0 - BitVec.ofNat 64 frameSize).toNat = rsp0.toNat - frameSize := by
              rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
              have hmod : frameSize % 2 ^ 64 = frameSize := Nat.mod_eq_of_lt (by omega)
              rw [hmod]
              have hrew : 2 ^ 64 - frameSize + rsp0.toNat = (rsp0.toNat - frameSize) + 2 ^ 64 := by omega
              rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          change X86.stackBytes rsp0 cap ⊢
            ((⌜(rsp0 - BitVec.ofNat 64 frameSize).toNat + d.size ≤ 2 ^ 64⌝ ∗
              X86.ptsToUninit (rsp0 - BitVec.ofNat 64 frameSize) d.size ∗ X86.emp) ∗
              (X86.stackBytes (rsp0 - BitVec.ofNat 64 frameSize) (cap - frameSize) ∗
                X86.stackBytes rsp0 savedCap))
          rw [hSplit1, hSplit2, hUninitSaved]
          refine X86.Entails.trans ?_
            (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left hBound X86.Entails.rfl))
          sep_perm
public theorem frameResFor_exit_join {rb0 : X86Regs} {cap frameSize : Nat}
    {allocas : List AllocaSlot}
    (hAllocOk : match allocas with
      | [] => True
      | [d] => 0 < d.size ∧ d.size ≤ frameSize
      | _ => False)
    (hFrameLe : frameSize ≤ cap) (hCap264 : cap ≤ 2 ^ 64) :
    let allocSz := match allocas with | [d] => d.size | _ => 0
    let ab : AllocaId → BitVec 64 :=
      if allocSz == 0 then fun _ => 0#64
      else fun _ => rb0.readReg64 .rsp - BitVec.ofNat 64 frameSize
    (frameResFor rb0 cap frameSize allocSz {} ∗ midAllocaRes x86V4Arch.logic allocas ab) ⊢
      X86.stackBytes (rb0.readReg64 .rsp) cap := by
  cases allocas with
  | nil =>
      simp only [midAllocaRes_nil, frameResFor, beq_self_eq_true, ↓reduceIte, frameRes_empty]
      exact X86.Entails.of_eq (X86.sepConj_emp _)
  | cons d rest =>
      cases rest with
      | cons _ _ => exact False.elim hAllocOk
      | nil =>
          rcases hAllocOk with ⟨hPos, hSzLe⟩
          have hNe0 : (d.size == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
          dsimp only [midAllocaRes_singleton, frameResFor, savedSlotsRes]
          simp only [hNe0, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.mul_zero,
            Nat.sub_zero, BitVec.sub_zero, X86.sepConj_emp]
          let rsp0 := rb0.readReg64 .rsp
          let savedCap := frameSize - d.size
          have hSplit1 := X86.stackBytes_split_eq (rsp := rsp0) (cap := cap) (frame := savedCap)
            (by omega) hCap264
          have hSplit2 := X86.stackBytes_split_eq
            (rsp := rsp0 - BitVec.ofNat 64 savedCap) (cap := cap - savedCap) (frame := d.size)
            (by omega) (by omega)
          have hAddr : (rsp0 - BitVec.ofNat 64 savedCap) - BitVec.ofNat 64 d.size =
              rsp0 - BitVec.ofNat 64 frameSize := by
            rw [BitVec.sub_sub, ← BitVec.ofNat_add]
            congr 1; congr 1; omega
          have hCapSub : cap - savedCap - d.size = cap - frameSize := by omega
          rw [hAddr, hCapSub] at hSplit2
          have hUninitSaved : X86.ptsToUninit (rsp0 - BitVec.ofNat 64 savedCap) savedCap =
              X86.stackBytes rsp0 savedCap := rfl
          change ((X86.stackBytes (rsp0 - BitVec.ofNat 64 frameSize) (cap - frameSize) ∗
              X86.stackBytes rsp0 savedCap) ∗
            (⌜(rsp0 - BitVec.ofNat 64 frameSize).toNat + d.size ≤ 2 ^ 64⌝ ∗
              X86.ptsToUninit (rsp0 - BitVec.ofNat 64 frameSize) d.size ∗ X86.emp)) ⊢
            X86.stackBytes rsp0 cap
          rw [hSplit1, hSplit2, hUninitSaved]
          refine X86.Entails.trans
            (by sep_perm : _ ⊢ (⌜(rsp0 - BitVec.ofNat 64 frameSize).toNat + d.size ≤ 2 ^ 64⌝ ∗
              ((X86.stackBytes (rsp0 - BitVec.ofNat 64 frameSize) (cap - frameSize) ∗
                X86.ptsToUninit (rsp0 - BitVec.ofNat 64 frameSize) d.size) ∗
                X86.stackBytes rsp0 savedCap))) ?_
          exact X86.pure_sepConj_elim_left fun _ => X86.Entails.rfl
private theorem x86LocEnv_ty (rb : X86Regs) (l : X86Loc) :
    (x86LocEnv rb l).ty = x86LocTy l := by
  cases l with
  | gpr _ => rfl
  | xmm _ | ymmHi _ => rfl
  | flag f => cases f <;> rfl
private theorem ty_eq_of_beq {a b : Ty} (h : (a == b) = true) : a = b := by
  cases a with
  | bool => cases b with | bool => rfl | _ => simp [BEq.beq] at h
  | v128 => cases b with | v128 => rfl | _ => simp [BEq.beq] at h
  | int w1 =>
      cases b with
      | int w2 => cases w1 <;> cases w2 <;> first | rfl | (exfalso; revert h; decide)
      | _ => simp [BEq.beq] at h

/-- Soundness of `consumeUndefLocs`: peels leading `.undef` ops by instantiating each universally
    quantified value to the actual live architectural value `x86LocEnv rb l`. -/
public theorem consumeUndefLocs_sound {lm : LeakModel} {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {v4Cfg : X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {rb0 rb : X86Regs} {fs : X86FrameState}
    {m mPre : SymLocs} {env : List Val} {depthPre : Nat} {locs : List X86Loc}
    {remOps remAfter : List Op} {k : List Val → X86.SepProp}
    (hag : x86EnvAgrees m.toMap (env ++ blockTail rb0 fs) rb)
    (hCons : consumeUndefLocs m env.length fs locs remOps = some (mPre, depthPre, remAfter)) :
    ∃ xs : List Val,
      xs.length + env.length = depthPre ∧
      x86EnvAgrees mPre.toMap ((xs ++ env) ++ blockTail rb0 fs) rb ∧
      (wpOps x86V4Arch lm envCtx v4Cfg ab onExit remOps env k ⊢
        wpOps x86V4Arch lm envCtx v4Cfg ab onExit remAfter (xs ++ env) k) := by
  induction locs generalizing m env remOps with
  | nil =>
      simp only [consumeUndefLocs, Option.some.injEq, Prod.mk.injEq] at hCons
      rcases hCons with ⟨rfl, rfl, rfl⟩
      exact ⟨[], by simp, hag, X86.Entails.rfl⟩
  | cons l ls ih =>
      simp only [consumeUndefLocs] at hCons
      cases hLk : m.lookup l with
      | some v =>
          rw [hLk] at hCons; dsimp only at hCons
          split at hCons
          · exact ih hag hCons
          · split at hCons
            · cases hCons
            · cases remOps with
              | nil => cases hCons
              | cons op0 restOps =>
                  cases op0 with
                  | undef ty =>
                      dsimp only at hCons
                      split at hCons
                      · rename_i hTy
                        have hTyEq : ty = x86LocTy l := ty_eq_of_beq hTy
                        let v0 : Val := x86LocEnv rb l
                        have hag1 : x86EnvAgrees (((m.shift 1).set l 0).toMap)
                            ((v0 :: env) ++ blockTail rb0 fs) rb := by
                          rw [SymLocs.toMap_set, SymLocs.toMap_shift]
                          exact x86EnvAgrees_pushBind hag rfl (fun _ _ _ => rfl)
                        have hLen1 : (v0 :: env).length = env.length + 1 := rfl
                        obtain ⟨xs1, hLenXs, hag2, hWp⟩ := ih hag1 (by rw [hLen1]; exact hCons)
                        refine ⟨xs1 ++ [v0], by simp at hLenXs ⊢; omega,
                          by simpa [List.append_assoc] using hag2, ?_⟩
                        simp only [wpOps, wpOp]
                        have hStep0 :
                            (∀ₛ v : Val, ⌜v.ty = ty⌝ -∗
                              wpOps x86V4Arch lm envCtx v4Cfg ab onExit restOps (v :: env) k) ⊢
                            wpOps x86V4Arch lm envCtx v4Cfg ab onExit restOps (v0 :: env) k := by
                          refine X86.Entails.trans (X86.sepForall_elim _ v0) ?_
                          refine X86.Entails.trans
                            (X86.pure_sepConj_intro_left (φ := v0.ty = ty)
                              (hTyEq ▸ x86LocEnv_ty rb l) X86.Entails.rfl) ?_
                          exact X86.sepImp_mp_symm _ _
                        exact X86.Entails.trans hStep0 (by simpa [List.append_assoc] using hWp)
                      · cases hCons
                  | _ => cases hCons
      | none =>
          rw [hLk] at hCons; dsimp only at hCons
          split at hCons
          · cases hCons
          · cases remOps with
            | nil => cases hCons
            | cons op0 restOps =>
                cases op0 with
                | undef ty =>
                    dsimp only at hCons
                    split at hCons
                    · rename_i hTy
                      have hTyEq : ty = x86LocTy l := ty_eq_of_beq hTy
                      let v0 : Val := x86LocEnv rb l
                      have hag1 : x86EnvAgrees (((m.shift 1).set l 0).toMap)
                          ((v0 :: env) ++ blockTail rb0 fs) rb := by
                        rw [SymLocs.toMap_set, SymLocs.toMap_shift]
                        exact x86EnvAgrees_pushBind hag rfl (fun _ _ _ => rfl)
                      have hLen1 : (v0 :: env).length = env.length + 1 := rfl
                      obtain ⟨xs1, hLenXs, hag2, hWp⟩ := ih hag1 (by rw [hLen1]; exact hCons)
                      refine ⟨xs1 ++ [v0], by simp at hLenXs ⊢; omega,
                        by simpa [List.append_assoc] using hag2, ?_⟩
                      simp only [wpOps, wpOp]
                      have hStep0 :
                          (∀ₛ v : Val, ⌜v.ty = ty⌝ -∗
                            wpOps x86V4Arch lm envCtx v4Cfg ab onExit restOps (v :: env) k) ⊢
                          wpOps x86V4Arch lm envCtx v4Cfg ab onExit restOps (v0 :: env) k := by
                        refine X86.Entails.trans (X86.sepForall_elim _ v0) ?_
                        refine X86.Entails.trans
                          (X86.pure_sepConj_intro_left (φ := v0.ty = ty)
                            (hTyEq ▸ x86LocEnv_ty rb l) X86.Entails.rfl) ?_
                        exact X86.sepImp_mp_symm _ _
                      exact X86.Entails.trans hStep0 (by simpa [List.append_assoc] using hWp)
                    · cases hCons
                | _ => cases hCons

/-- Any `X86.stackBytes rsp cap` entails `cap ≤ rsp.toNat ∧ cap ≤ 2 ^ 64` (no extra user hypotheses). -/
public theorem stackBytes_cap_le_rsp (rsp : BitVec 64) (cap : Nat) :
    X86.stackBytes rsp cap ⊢ ⌜cap ≤ rsp.toNat ∧ cap ≤ 2 ^ 64⌝ := by
  by_cases h0 : cap = 0
  · subst h0
    rw [X86.stackBytes_zero]
    exact X86.pure_intro ⟨Nat.zero_le _, by decide⟩
  · have hpos : 0 < cap := Nat.pos_of_ne_zero h0
    refine X86.Entails.trans (X86.extract_pers (X86.stackBytes_length_le rsp cap)) ?_
    refine X86.pure_sepConj_elim_left fun h264 => ?_
    refine X86.Entails.trans (X86.stackBytes_va_bound hpos) ?_
    refine X86.pure_elim fun hva => X86.pure_intro ⟨?_, h264⟩
    have hlim : X86.X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    have hlt := rsp.isLt
    have hsub : (rsp - BitVec.ofNat 64 cap).toNat =
        (2 ^ 64 - cap % 2 ^ 64 + rsp.toNat) % 2 ^ 64 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hcapLt : cap < 2 ^ 64 := by omega
    have hmod : cap % 2 ^ 64 = cap := Nat.mod_eq_of_lt hcapLt
    rw [hmod] at hsub
    by_cases hle : cap ≤ rsp.toNat
    · exact hle
    · have hwrap : (2 ^ 64 - cap + rsp.toNat) % 2 ^ 64 = 2 ^ 64 - cap + rsp.toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hwrap] at hsub; omega

private theorem wpOp_append_tail (lm : LeakModel) (envCtx : ProofLib.X86.V4.X86EnvCtx)
    (v4Cfg : X86CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop)
    (op : Op) (env tail : List Val) (k : List Val → X86.SepProp)
    (hB : nonCallOpInBounds env.length op = true) :
    wpOp x86V4Arch lm envCtx v4Cfg ab onExit op env k ⊢
      wpOp x86V4Arch lm envCtx v4Cfg ab onExit op (env ++ tail)
        (fun env1T =>
          ∃ₛ xs : List Val, ⌜xs.length = opPushCount op ∧ env1T = xs ++ env ++ tail⌝ ∗
            k (xs ++ env)) := by
  have pack : ∀ (xs : List Val), xs.length = opPushCount op →
      k (xs ++ env) ⊢
        (∃ₛ xs' : List Val, ⌜xs'.length = opPushCount op ∧ (xs ++ env) ++ tail = xs' ++ env ++ tail⌝ ∗
          k (xs' ++ env)) := fun xs hlen => by
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ xs)
    exact X86.pure_sepConj_intro_left ⟨hlen, rfl⟩ (X86.Entails.refl _)
  have pack1 : ∀ (v : Val), 1 = opPushCount op →
      k (v :: env) ⊢
        (∃ₛ xs' : List Val, ⌜xs'.length = opPushCount op ∧ v :: (env ++ tail) = xs' ++ env ++ tail⌝ ∗
          k (xs' ++ env)) := fun v hlen => by
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ [v])
    exact X86.pure_sepConj_intro_left ⟨hlen, rfl⟩ (X86.Entails.refl _)
  have pack0 : 0 = opPushCount op →
      k env ⊢
        (∃ₛ xs' : List Val, ⌜xs'.length = opPushCount op ∧ env ++ tail = xs' ++ env ++ tail⌝ ∗
          k (xs' ++ env)) := fun hlen => by
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ [])
    exact X86.pure_sepConj_intro_left ⟨hlen, rfl⟩ (X86.Entails.refl _)
  cases op with
  | pure pop args =>
      simp only [nonCallOpInBounds] at hB
      have hArgs := envGetList_append_lt (tail := tail) hB
      simp only [wpOp, hArgs]
      cases pop with
      | bin bop w =>
          by_cases hd : bop.isDiv = true
          · simp only [hd, ↓reduceIte]
            cases lm
            · exact X86.sepConj_mono_right _ (pack1 _ rfl)
            · exact x86V4Arch.emitLeakTraced_mono _ _ _ (pack1 _ rfl)
          · simp only [hd, Bool.false_eq_true, ↓reduceIte]
            exact pack1 _ rfl
      | _ => exact pack1 _ rfl
  | undef ty =>
      simp only [wpOp]
      exact X86.sepForall_mono fun v => X86.sepImp_mono X86.Entails.rfl (pack1 v rfl)
  | assert cond =>
      simp only [nonCallOpInBounds, decide_eq_true_eq] at hB; simp only [wpOp, envGet_append_lt hB]
      exact X86.sepConj_mono_right _ (pack0 rfl)
  | load w addr =>
      simp only [nonCallOpInBounds, decide_eq_true_eq] at hB; simp only [wpOp, envGet_append_lt hB]
      have hBody :
          ((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8), ⌜bs.length = w.bytes⌝ ∗
              X86.ptsTo (envGet env addr).as64 dq bs ∗
              (X86.ptsTo (envGet env addr).as64 dq bs -∗ k (Val.decodeLE w bs :: env))) ∨ₛ
           (X86.ptsToUninit (envGet env addr).as64 w.bytes ∗
              ∀ₛ bs : List (BitVec 8), ⌜bs.length = w.bytes⌝ -∗
                X86.ptsTo (envGet env addr).as64 .full bs -∗ k (Val.decodeLE w bs :: env))) ⊢
          ((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8), ⌜bs.length = w.bytes⌝ ∗
              X86.ptsTo (envGet env addr).as64 dq bs ∗
              (X86.ptsTo (envGet env addr).as64 dq bs -∗
                ∃ₛ xs : List Val, ⌜xs.length = opPushCount (.load w addr) ∧
                  Val.decodeLE w bs :: (env ++ tail) = xs ++ env ++ tail⌝ ∗ k (xs ++ env))) ∨ₛ
           (X86.ptsToUninit (envGet env addr).as64 w.bytes ∗
              ∀ₛ bs : List (BitVec 8), ⌜bs.length = w.bytes⌝ -∗
                X86.ptsTo (envGet env addr).as64 .full bs -∗
                  ∃ₛ xs : List Val, ⌜xs.length = opPushCount (.load w addr) ∧
                    Val.decodeLE w bs :: (env ++ tail) = xs ++ env ++ tail⌝ ∗ k (xs ++ env))) := by
        refine X86.sepOr_elim
          (X86.Entails.trans ?_ (X86.sepOr_intro_left _ _))
          (X86.Entails.trans ?_ (X86.sepOr_intro_right _ _))
        · exact X86.sepExists_mono fun _ => X86.sepExists_mono fun _ =>
            X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl)))
        · exact X86.sepConj_mono_right _ (X86.sepForall_mono fun _ =>
            X86.sepImp_mono X86.Entails.rfl (X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl)))
      cases lm
      · exact X86.sepConj_mono_right _ (uninitBupd_mono x86IpmLogic hBody)
      · exact x86V4Arch.emitLeakTraced_mono _ _ _ hBody
  | store w addr val =>
      simp only [nonCallOpInBounds, Bool.and_eq_true, decide_eq_true_eq] at hB
      simp only [wpOp, envGet_append_lt hB.1, envGet_append_lt hB.2]
      cases lm
      · exact X86.sepConj_mono_right _ (X86.bupd_mono (X86.sepConj_mono_right _
          (X86.sepImp_mono X86.Entails.rfl (pack0 rfl))))
      · exact x86V4Arch.emitLeakTraced_mono _ _ _ (X86.bupd_mono (X86.sepConj_mono_right _
          (X86.sepImp_mono X86.Entails.rfl (pack0 rfl))))
  | loadAtm w ord addr =>
      simp only [nonCallOpInBounds, decide_eq_true_eq] at hB; simp only [wpOp, envGet_append_lt hB]
      cases lm
      · exact X86.sepConj_mono_right _ (X86.sepExists_mono fun _ => X86.sepExists_mono fun _ =>
          X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl))))
      · exact x86V4Arch.emitLeakTraced_mono _ _ _ (X86.sepExists_mono fun _ => X86.sepExists_mono fun _ =>
          X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl))))
  | storeAtm w ord addr val =>
      simp only [nonCallOpInBounds, Bool.and_eq_true, decide_eq_true_eq] at hB
      simp only [wpOp, envGet_append_lt hB.1, envGet_append_lt hB.2]
      cases lm
      · exact X86.sepConj_mono_right _ (X86.bupd_mono (X86.sepConj_mono_right _
          (X86.sepImp_mono X86.Entails.rfl (pack0 rfl))))
      · exact x86V4Arch.emitLeakTraced_mono _ _ _ (X86.bupd_mono (X86.sepConj_mono_right _
          (X86.sepImp_mono X86.Entails.rfl (pack0 rfl))))
  | rmwAtm rop w ord addr val =>
      simp only [nonCallOpInBounds, Bool.and_eq_true, decide_eq_true_eq] at hB
      simp only [wpOp, envGet_append_lt hB.1, envGet_append_lt hB.2]
      cases lm
      · exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepExists_mono fun _ =>
          X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl)))))
      · exact x86V4Arch.emitLeakTraced_mono _ _ _ (x86V4Arch.emitLeakTraced_mono _ _ _ (X86.sepExists_mono fun _ =>
          X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl)))))
  | casAtm w os of addr exp des =>
      simp only [nonCallOpInBounds, Bool.and_eq_true, decide_eq_true_eq] at hB
      simp only [wpOp, envGet_append_lt hB.1.1, envGet_append_lt hB.1.2, envGet_append_lt hB.2]
      cases lm
      · exact X86.sepConj_mono_right _ (X86.sepExists_mono fun _ =>
          X86.sepConj_mono_right _ (by split <;> exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl)))))
      · exact x86V4Arch.emitLeakTraced_mono _ _ _ (X86.sepExists_mono fun _ =>
          X86.sepConj_mono_right _ (by
            split
            · exact x86V4Arch.emitLeakTraced_mono _ _ _ (X86.sepConj_mono_right _
                (X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl)))
            · exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                (X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl)))))
  | loadExcl w ord addr =>
      simp only [nonCallOpInBounds, decide_eq_true_eq] at hB; simp only [wpOp, envGet_append_lt hB]
      cases lm
      · exact X86.sepConj_mono_right _ (X86.sepExists_mono fun _ => X86.sepExists_mono fun _ =>
          X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl))))
      · exact x86V4Arch.emitLeakTraced_mono _ _ _ (X86.sepExists_mono fun _ => X86.sepExists_mono fun _ =>
          X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl))))
  | storeExcl w ord addr val =>
      simp only [nonCallOpInBounds, Bool.and_eq_true, decide_eq_true_eq] at hB
      simp only [wpOp, envGet_append_lt hB.1, envGet_append_lt hB.2]
      refine X86.sepExists_mono fun _ => X86.sepConj_mono_right _ ?_
      cases lm
      · refine X86.sepConj_mono_right _ (X86.sepOr_elim
          (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepForall_mono fun b => by
            cases b
            · exact X86.sepImp_mono X86.Entails.rfl (X86.sepImp_mono X86.Entails.rfl (X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl)))
            · exact X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl))) (X86.sepOr_intro_left _ _))
          (X86.Entails.trans (X86.sepExists_mono fun _ => X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepForall_mono fun b => by
            cases b
            · exact X86.sepImp_mono X86.Entails.rfl (X86.sepImp_mono X86.Entails.rfl (X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl)))
            · exact X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl)))) (X86.sepOr_intro_right _ _)))
      · refine x86V4Arch.emitLeakTraced_mono _ _ _ (X86.sepOr_elim
          (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepForall_mono fun b => by
            cases b
            · exact X86.sepImp_mono X86.Entails.rfl (X86.sepImp_mono X86.Entails.rfl (X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl)))
            · exact X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl))) (X86.sepOr_intro_left _ _))
          (X86.Entails.trans (X86.sepExists_mono fun _ => X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepForall_mono fun b => by
            cases b
            · exact X86.sepImp_mono X86.Entails.rfl (X86.sepImp_mono X86.Entails.rfl (X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl)))
            · exact X86.sepImp_mono X86.Entails.rfl (pack1 _ rfl)))) (X86.sepOr_intro_right _ _)))
  | isaRaw id args =>
      simp only [nonCallOpInBounds] at hB
      have hArgs := envGetList_append_lt (tail := tail) hB
      simp only [wpOp, hArgs]; dsimp only [x86V4Arch, x86V4ArchWith]
      cases hTab : x86IslandSpec.table id with
      | none => exact X86.Entails.rfl
      | some triple =>
          rcases triple with ⟨eff, timing, retTys⟩
          have hRawBody :
              (∀ₛ outs : List Val,
                ⌜x86IslandSpec.rawRel v4Cfg id (envGetList env args) outs ∧ outs.length = retTys.length⌝ -∗
                  k (outs.reverse ++ env)) ⊢
              (∀ₛ outs : List Val,
                ⌜x86IslandSpec.rawRel v4Cfg id (envGetList env args) outs ∧ outs.length = retTys.length⌝ -∗
                  ∃ₛ xs : List Val, ⌜xs.length = opPushCount (.isaRaw id args) ∧
                    outs.reverse ++ (env ++ tail) = xs ++ env ++ tail⌝ ∗ k (xs ++ env)) := by
            refine X86.sepForall_mono fun outs => ?_
            refine X86.sepImp_intro (X86.pure_sepConj_elim_right fun hRel => ?_)
            refine X86.Entails.trans (X86.pure_sepConj_intro_right hRel X86.Entails.rfl) ?_
            refine X86.Entails.trans (X86.sepImp_mp _ _) ?_
            have hTab' : x86RawTable id = some (eff, timing, retTys) := hTab
            have hLen : outs.reverse.length = opPushCount (.isaRaw id args) := by
              simp [opPushCount, hTab', hRel.2]
            simpa [List.append_assoc] using pack outs.reverse hLen
          cases timing
          · exact X86.sepConj_mono_right _ hRawBody
          · cases lm
            · exact X86.sepConj_mono_right _ hRawBody
            · exact x86EmitLeakTraced_mono _ _ _ hRawBody
          · cases lm
            · exact X86.sepConj_mono_right _ hRawBody
            · exact x86EmitLeakTraced_mono _ _ _ hRawBody
  | call _ _ _ | callInd _ _ _ | syscall _ _ => simp [nonCallOpInBounds] at hB

/-- Lift a sequence of in-bounds non-call V4 ops from `env` to `env ++ tail`, exposing the exact
    pushed values `xs` of length `n` in the post-continuation. -/
public theorem wpOps_append_tail (lm : LeakModel) (envCtx : ProofLib.X86.V4.X86EnvCtx)
    (v4Cfg : X86CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop)
    (ops : List Op) (env tail : List Val) (n : Nat) (k : List Val → X86.SepProp)
    (hPush : nonCallOpsPushCount env.length ops = some n) :
    wpOps x86V4Arch lm envCtx v4Cfg ab onExit ops env k ⊢
      wpOps x86V4Arch lm envCtx v4Cfg ab onExit ops (env ++ tail)
        (fun env1T =>
          ∃ₛ xs : List Val, ⌜xs.length = n ∧ env1T = xs ++ env ++ tail⌝ ∗
            k (xs ++ env)) := by
  induction ops generalizing env n with
  | nil =>
      simp only [nonCallOpsPushCount, Option.some.injEq] at hPush; subst hPush; simp only [wpOps]
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ ([] : List Val))
      exact X86.pure_sepConj_intro_left ⟨rfl, rfl⟩ X86.Entails.rfl
  | cons op rest ih =>
      simp only [nonCallOpsPushCount] at hPush
      cases hB : nonCallOpInBounds env.length op with
      | false => simp [hB] at hPush
      | true =>
          simp only [hB, ↓reduceIte, Option.map_eq_some_iff] at hPush
          rcases hPush with ⟨m, hm, rfl⟩
          simp only [wpOps]
          refine X86.Entails.trans (wpOp_append_tail lm envCtx v4Cfg ab onExit op env tail _ hB) ?_
          refine wpOp_mono x86V4Arch lm envCtx v4Cfg ab (fun _ _ h => h) op (env ++ tail) fun env1T => ?_
          refine X86.sepExists_elim fun xs1 => X86.pure_sepConj_elim_left fun ⟨hLen1, hEq1⟩ => ?_
          subst hEq1
          have hLenE : (xs1 ++ env).length = env.length + opPushCount op := by
            rw [List.length_append, hLen1, Nat.add_comm]
          rw [← hLenE] at hm
          have hSub := ih (xs1 ++ env) m hm
          refine X86.Entails.trans hSub ?_
          refine wpOps_mono x86V4Arch lm envCtx v4Cfg ab (fun _ _ h => h) rest ((xs1 ++ env) ++ tail) fun env2T => ?_
          refine X86.sepExists_elim fun xs2 => X86.pure_sepConj_elim_left fun ⟨hLen2, hEq2⟩ => ?_
          subst hEq2
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ (xs2 ++ xs1))
          refine X86.pure_sepConj_intro_left ⟨by simp [hLen2, hLen1], by simp [List.append_assoc]⟩ ?_
          simpa [List.append_assoc] using X86.Entails.rfl

public theorem list_eq_4 {α : Type} {xs : List α} (h : xs.length = 4) :
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, rfl⟩
public abbrev addrEff (rb : X86Regs) (addr : X86.MemAddr) : BitVec 64 :=
  (match addr.base with | some r => rb.readReg64 r | none => 0#64) +
  (match addr.index with | some (r, sc) => rb.readReg64 r <<< sc.shift | none => 0#64) +
  addr.disp
public theorem sep_mono7_r {A B C D E F G P Q : X86.SepProp} (h : P ⊢ Q) :
    (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ P) ⊢ (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ Q) :=
  X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ h))))))
public theorem sep_mono7_l {A B C D E F P Q R : X86.SepProp} (h : P ⊢ Q) :
    (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ P ∗ R) ⊢ (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ Q ∗ R) :=
  X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_left _ h))))))
private theorem sep_mono4_l {A B C P Q R : X86.SepProp} (h : P ⊢ Q) :
    (A ∗ B ∗ C ∗ P ∗ R) ⊢ (A ∗ B ∗ C ∗ Q ∗ R) :=
  X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_left _ h)))
public theorem sep_dup_code4 {A B C D E : X86.SepProp} {base : BitVec 64} {bs : List (BitVec 8)}
    (h : X86.codeAt base bs ⊢ D) :
    (A ∗ B ∗ C ∗ X86.codeAt base bs ∗ E) ⊢ (A ∗ B ∗ C ∗ (D ∗ X86.codeAt base bs) ∗ E) :=
  sep_mono4_l (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup (X86.codeAt base bs)))
    (X86.sepConj_mono_left _ h))
public theorem bv32_append_eq_word32OfBytesLE (b0 b1 b2 b3 : BitVec 8) :
    (b3 ++ b2 ++ b1 ++ b0 : BitVec 32) = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := rfl
public theorem word32OfBytesLE_cons4 (xs : List (BitVec 8)) (off : Nat)
    {b0 b1 b2 b3 : BitVec 8}
    (h : (xs.drop off).take 4 = [b0, b1, b2, b3]) :
    X86.Obj.word32OfBytesLE xs off = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
  have hget : ∀ k, k < 4 → xs.getD (off + k) 0#8 = ([b0, b1, b2, b3] : List (BitVec 8)).getD k 0#8 := by
    intro k hk
    have h1 : ((xs.drop off).take 4).getD k 0#8 = ([b0, b1, b2, b3] : List (BitVec 8)).getD k 0#8 := by
      rw [h]
    simpa [List.getD, List.getElem?_take, List.getElem?_drop, hk] using h1
  unfold X86.Obj.word32OfBytesLE
  have h0 := hget 0 (by decide)
  have h1 := hget 1 (by decide)
  have h2 := hget 2 (by decide)
  have h3 := hget 3 (by decide)
  simp only [Nat.add_zero] at h0; rw [h0, h1, h2, h3]
public theorem take_eq_list_of_len {xs : List (BitVec 8)} {off len : Nat}
    (h : off + len ≤ xs.length) : ((xs.drop off).take len).length = len := by
  rw [List.length_take, List.length_drop]
  exact Nat.min_eq_left (by omega)
public theorem take_one_drop_getD {xs : List (BitVec 8)} {off : Nat} (h : off < xs.length) :
    (xs.drop off).take 1 = [xs.getD off 0#8] := by
  have hlen : ((xs.drop off).take 1).length = 1 := take_eq_list_of_len (by omega)
  cases ht : (xs.drop off).take 1 with
  | nil => simp [ht] at hlen
  | cons a rest =>
      cases rest with
      | cons _ _ => simp [ht] at hlen
      | nil =>
          have h0 : ((xs.drop off).take 1).getD 0 0#8 = a := by rw [ht]; rfl
          rw [← h0]; simp [List.getD, List.getElem?_drop]

public theorem cert_stepSim_to_guard {ctx : X86L1Ctx x86V4Arch} {codeCtx : X86.SepProp}
    {pc : BitVec 64} {G : X86Regs → List Val → Prop}
    {pcPost : BitVec 64 → X86Regs → List Val → Prop} {locMap locMap' : X86LocMap} {ops : List Op}
    (h : X86L1StepSim ctx codeCtx pc pcPost locMap locMap' ops) :
    X86L1StepSimG ctx codeCtx pc G pcPost locMap locMap' ops :=
  fun rb env k _ => h rb env k trivial
public theorem cert_parity8_eq (b : BitVec 8) :
    X86.parity8 b = (bvPopcnt b % 2 == 0) := by
  have hall : ∀ i : Fin 256,
      X86.parity8 (BitVec.ofNat 8 i.val) = (bvPopcnt (BitVec.ofNat 8 i.val) % 2 == 0) := by decide +kernel
  simpa [BitVec.ofNat_toNat] using hall ⟨b.toNat, b.isLt⟩
public theorem cert_getLsbD_last_eq_slt (w : W) (x : BitVec w.bits) :
    x.getLsbD (w.bits - 1) = evalCmpPred .slt w x (BitVec.ofNat w.bits 0) := by
  cases w <;>
  · rw [show x.getLsbD _ = x.msb from (BitVec.msb_eq_getLsbD_last (x := x)).symm, BitVec.msb_eq_toInt]
    simp [evalCmpPred, BitVec.slt]
public theorem cert_addU_cf_eq (w : W) (a b : BitVec w.bits) :
    decide (a.toNat + b.toNat ≥ 1 <<< w.bits) = evalOvfPred .addU w a b := by
  cases w <;> simp [evalOvfPred, W.bits, Nat.shiftLeft_eq]
public theorem cert_subU_cf_eq (w : W) (a b : BitVec w.bits) :
    decide (a.toNat < b.toNat) = evalOvfPred .subU w a b := by
  cases w <;> simp [evalOvfPred]
private theorem cert_bmod_neg_iff (k : Nat) (x : Int)
    (hlo : -(2 ^ (k + 1) : Int) ≤ x) (hhi : x < 2 ^ (k + 1)) :
    (x.bmod (2 ^ (k + 1)) < 0 ↔ ((x < 0 ∧ -(2 ^ k : Int) ≤ x) ∨ (2 ^ k : Int) ≤ x)) := by
  have hpow : (2 ^ (k + 1) : Int) = 2 * (2 ^ k : Int) := by rw [Int.pow_succ]; omega
  have hdiv : ((2 ^ (k + 1) : Nat) : Int) / 2 = (2 ^ k : Int) := by
    have : (2 ^ (k + 1) : Int) = 2 * (2 ^ k : Int) := hpow
    have hcast : ((2 ^ (k + 1) : Nat) : Int) = (2 ^ (k + 1) : Int) := by norm_cast
    omega
  have hceil : (((2 ^ (k + 1) : Nat) : Int) + 1) / 2 = (2 ^ k : Int) := by
    have hcast : ((2 ^ (k + 1) : Nat) : Int) = (2 ^ (k + 1) : Int) := by norm_cast
    omega
  by_cases h1 : x < -(2 ^ k : Int)
  · have hEq : x.bmod (2 ^ (k + 1)) = x + (2 ^ (k + 1) : Nat) := by
      rw [← Int.add_bmod_right x (2 ^ (k + 1))]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [hEq]; omega
  · by_cases h2 : (2 ^ k : Int) ≤ x
    · have hEq : x.bmod (2 ^ (k + 1)) = x - (2 ^ (k + 1) : Nat) := by
        rw [← Int.sub_bmod_right x (2 ^ (k + 1))]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      rw [hEq]; omega
    · rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega
public theorem cert_addS_of_eq (w : W) (a b : BitVec w.bits) :
    ((a.getLsbD (w.bits - 1) == b.getLsbD (w.bits - 1)) &&
      ((a + b).getLsbD (w.bits - 1) != a.getLsbD (w.bits - 1))) = evalOvfPred .addS w a b := by
  have hmsb : ∀ {n : Nat} (x : BitVec n), x.getLsbD (n - 1) = decide (x.toInt < 0) := fun x => by
    rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_toInt]
  cases w
  · have ha1 := a.le_toInt; have ha2 := a.toInt_lt; have hb1 := b.le_toInt; have hb2 := b.toInt_lt
    simp only [W.bits] at ha1 ha2 hb1 hb2
    apply Bool.eq_iff_iff.mpr
    simp only [W.bits, evalOvfPred, hmsb, BitVec.toInt_add, Bool.and_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
    rw [cert_bmod_neg_iff 7 (a.toInt + b.toInt) (by omega) (by omega)]; omega
  · have ha1 := a.le_toInt; have ha2 := a.toInt_lt; have hb1 := b.le_toInt; have hb2 := b.toInt_lt
    simp only [W.bits] at ha1 ha2 hb1 hb2
    apply Bool.eq_iff_iff.mpr
    simp only [W.bits, evalOvfPred, hmsb, BitVec.toInt_add, Bool.and_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
    rw [cert_bmod_neg_iff 15 (a.toInt + b.toInt) (by omega) (by omega)]; omega
  · have ha1 := a.le_toInt; have ha2 := a.toInt_lt; have hb1 := b.le_toInt; have hb2 := b.toInt_lt
    simp only [W.bits] at ha1 ha2 hb1 hb2
    apply Bool.eq_iff_iff.mpr
    simp only [W.bits, evalOvfPred, hmsb, BitVec.toInt_add, Bool.and_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
    rw [cert_bmod_neg_iff 31 (a.toInt + b.toInt) (by omega) (by omega)]; omega
  · have ha1 := a.le_toInt; have ha2 := a.toInt_lt; have hb1 := b.le_toInt; have hb2 := b.toInt_lt
    simp only [W.bits] at ha1 ha2 hb1 hb2
    apply Bool.eq_iff_iff.mpr
    simp only [W.bits, evalOvfPred, hmsb, BitVec.toInt_add, Bool.and_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
    rw [cert_bmod_neg_iff 63 (a.toInt + b.toInt) (by omega) (by omega)]; omega
public theorem cert_subS_of_eq (w : W) (a b : BitVec w.bits) :
    ((a.getLsbD (w.bits - 1) != b.getLsbD (w.bits - 1)) &&
      ((a - b).getLsbD (w.bits - 1) != a.getLsbD (w.bits - 1))) = evalOvfPred .subS w a b := by
  have hmsb : ∀ {n : Nat} (x : BitVec n), x.getLsbD (n - 1) = decide (x.toInt < 0) := fun x => by
    rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_toInt]
  cases w
  · have ha1 := a.le_toInt; have ha2 := a.toInt_lt; have hb1 := b.le_toInt; have hb2 := b.toInt_lt
    simp only [W.bits] at ha1 ha2 hb1 hb2
    apply Bool.eq_iff_iff.mpr
    simp only [W.bits, evalOvfPred, hmsb, BitVec.toInt_sub, Bool.and_eq_true,
      bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
    rw [cert_bmod_neg_iff 7 (a.toInt - b.toInt) (by omega) (by omega)]; omega
  · have ha1 := a.le_toInt; have ha2 := a.toInt_lt; have hb1 := b.le_toInt; have hb2 := b.toInt_lt
    simp only [W.bits] at ha1 ha2 hb1 hb2
    apply Bool.eq_iff_iff.mpr
    simp only [W.bits, evalOvfPred, hmsb, BitVec.toInt_sub, Bool.and_eq_true,
      bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
    rw [cert_bmod_neg_iff 15 (a.toInt - b.toInt) (by omega) (by omega)]; omega
  · have ha1 := a.le_toInt; have ha2 := a.toInt_lt; have hb1 := b.le_toInt; have hb2 := b.toInt_lt
    simp only [W.bits] at ha1 ha2 hb1 hb2
    apply Bool.eq_iff_iff.mpr
    simp only [W.bits, evalOvfPred, hmsb, BitVec.toInt_sub, Bool.and_eq_true,
      bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
    rw [cert_bmod_neg_iff 31 (a.toInt - b.toInt) (by omega) (by omega)]; omega
  · have ha1 := a.le_toInt; have ha2 := a.toInt_lt; have hb1 := b.le_toInt; have hb2 := b.toInt_lt
    simp only [W.bits] at ha1 ha2 hb1 hb2
    apply Bool.eq_iff_iff.mpr
    simp only [W.bits, evalOvfPred, hmsb, BitVec.toInt_sub, Bool.and_eq_true,
      bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
    rw [cert_bmod_neg_iff 63 (a.toInt - b.toInt) (by omega) (by omega)]; omega
public theorem cert_and_mask8 (x : BitVec 64) :
    x &&& 0x00000000000000ff#64 = (x.truncate 8).zeroExtend 64 := by
  have hm : ∀ i : Fin 64, (0x00000000000000ff#64).getLsbD i.val = decide (i.val < 8) := by decide +kernel
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_and, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hm ⟨i, hi⟩]
  by_cases h8 : i < 8 <;> simp [h8, hi]
public theorem cert_and_mask16 (x : BitVec 64) :
    x &&& 0x000000000000ffff#64 = (x.truncate 16).zeroExtend 64 := by
  have hm : ∀ i : Fin 64, (0x000000000000ffff#64).getLsbD i.val = decide (i.val < 16) := by decide +kernel
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_and, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hm ⟨i, hi⟩]
  by_cases h16 : i < 16 <;> simp [h16, hi]
public theorem cert_and_mask32 (x : BitVec 64) :
    x &&& 0x00000000ffffffff#64 = (x.truncate 32).zeroExtend 64 := by
  have hm : ∀ i : Fin 64, (0x00000000ffffffff#64).getLsbD i.val = decide (i.val < 32) := by decide +kernel
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_and, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hm ⟨i, hi⟩]
  by_cases h32 : i < 32 <;> simp [h32, hi]
public theorem cert_and_mask64 (x : BitVec 64) :
    x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
public theorem cert_zext_eq_zero {n : Nat} (hn : n ≤ 64) (x : BitVec n) :
    (x.zeroExtend 64 == 0#64) = (x == BitVec.ofNat n 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    have hlt : x.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hn)
    simpa [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt] using h1
  · intro h; rw [h]; apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]
public theorem cert_zext_trunc8 {n : Nat} (hn : 8 ≤ n) (x : BitVec n) :
    (x.zeroExtend 64).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi,
    show i < n by omega]
public theorem cert_zext_getLsbD_last {n : Nat} (hn : n ≤ 64) (x : BitVec n) (hpos : 1 ≤ n) :
    (x.zeroExtend 64).getLsbD (n - 1) = x.getLsbD (n - 1) := by simp [BitVec.zeroExtend, show n - 1 < 64 by omega]
public theorem cert_zext_toNat {n : Nat} (hn : n ≤ 64) (x : BitVec n) :
    (x.zeroExtend 64).toNat = x.toNat := by
  have hlt : x.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hn)
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
public theorem trunc_zext_of_le {src dst : W} (h : src.bits ≤ dst.bits) (x : BitVec src.bits) :
    (x.zeroExtend dst.bits).truncate src.bits = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi,
    Nat.lt_of_lt_of_le hi h]
private theorem cert_bvInsertBits_low8 (old : BitVec 64) (v : BitVec 8) :
    bvInsertBits 0 8 old (v.zeroExtend 64) = (old &&& 0xffffffffffffff00#64) ||| v.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bvInsertBits_getLsbD 0 8 old (v.zeroExtend 64) hi]
  have hm : ∀ k : Fin 64, (0xffffffffffffff00#64).getLsbD k.val = decide (8 ≤ k.val) := by decide +kernel
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    Nat.zero_le, true_and, Nat.sub_zero, hi, decide_true, Bool.true_and, hm ⟨i, hi⟩]
  by_cases h8 : i < 8 <;> simp [h8, show (8 ≤ i) ↔ ¬(i < 8) by omega]
private theorem cert_bvInsertBits_low16 (old : BitVec 64) (v : BitVec 16) :
    bvInsertBits 0 16 old (v.zeroExtend 64) = (old &&& 0xffffffffffff0000#64) ||| v.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bvInsertBits_getLsbD 0 16 old (v.zeroExtend 64) hi]
  have hm : ∀ k : Fin 64, (0xffffffffffff0000#64).getLsbD k.val = decide (16 ≤ k.val) := by decide +kernel
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    Nat.zero_le, true_and, Nat.sub_zero, hi, decide_true, Bool.true_and, hm ⟨i, hi⟩]
  by_cases h16 : i < 16 <;> simp [h16, show (16 ≤ i) ↔ ¬(i < 16) by omega]
public theorem reg64_eq_of_beq {a b : Reg64} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)
public theorem cert_zext_add_mask {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    ((BitVec.ofNat 64 (a.toNat + b.toNat)).truncate n).zeroExtend 64 = (a + b).zeroExtend 64 := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn)]
public theorem cert_zext_sub_mask {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    ((a.zeroExtend 64 - b.zeroExtend 64).truncate n).zeroExtend 64 = (a - b).zeroExtend 64 := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  have hle : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hn
  have ha64 : (a.zeroExtend 64).toNat = a.toNat := cert_zext_toNat hn a
  have hb64 : (b.zeroExtend 64).toNat = b.toNat := cert_zext_toNat hn b
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub, ha64, hb64]
  have hdvd : 2 ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hn
  rw [Nat.mod_mod_of_dvd _ hdvd]
  rcases hdvd with ⟨k, hk⟩
  have hk1 : k ≥ 1 := by
    cases k with | zero => simp at hk | succ _ => omega
  have hrew : 2 ^ 64 - b.toNat + a.toNat = (2 ^ n - b.toNat + a.toNat) + 2 ^ n * (k - 1) := by
    have : 2 ^ n * k = 2 ^ n + 2 ^ n * (k - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
    omega
  rw [hrew, Nat.add_mul_mod_self_left]
public theorem cert_readReg8_low {OsExt VmExt : Type} (s : X86.CpuState OsExt VmExt)
    {r : Reg8} (hLow : r.isHigh = false) :
    s.readReg8 r = (s.readReg64 r.toReg64).truncate 8 := by
  cases r <;> simp [Reg8.isHigh] at hLow <;> rfl
public theorem cert_writeReg8_low {OsExt VmExt : Type} (s : X86.CpuState OsExt VmExt)
    {r : Reg8} (hLow : r.isHigh = false) (v : BitVec 8) :
    s.writeReg8 r v =
      s.writeReg64 r.toReg64 (bvInsertBits 0 8 (s.readReg64 r.toReg64) (v.zeroExtend 64)) := by
  rw [cert_bvInsertBits_low8]; simp [X86.CpuState.writeReg8, X86.CpuState.writeReg64, X86.CpuState.readReg64, hLow]
public theorem cert_writeReg16_eq {OsExt VmExt : Type} (s : X86.CpuState OsExt VmExt)
    (r : Reg64) (v : BitVec 16) :
    s.writeReg16 r v =
      s.writeReg64 r (bvInsertBits 0 16 (s.readReg64 r) (v.zeroExtend 64)) := by
  rw [cert_bvInsertBits_low16]; rfl
public theorem cert_wpOps_pure_cons (ctx : X86L1Ctx x86V4Arch) (pop : CorePureOp)
    (args : List VarId) (rest : List Op) (env : List Val) (k : List Val → X86.SepProp)
    (hNoDiv : pop.isDiv = false) :
    wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      (.pure pop args :: rest) env k =
    wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest
      (evalCorePureOp (x86V4Arch.symAddr ctx.envCtx) ctx.ab (x86V4Arch.tlsBase ctx.v4Cfg)
        pop (envGetList env args) :: env) k := by
  simp only [wpOps, wpOp]
  cases pop with
  | bin bop w =>
      have hbd : bop.isDiv = false := hNoDiv
      simp only [hbd, Bool.false_eq_true, ↓reduceIte]
  | _ => rfl
public theorem cert_envGet_zero (x : Val) (env : List Val) :
    envGet (x :: env) 0 = x := rfl
public theorem cert_envGet_cons_zero (x : Val) (env : List Val) :
    envGet (x :: env) 0 = x := rfl
public theorem cert_envGet_cons_succ (x : Val) (env : List Val) (i : Nat) :
    envGet (x :: env) (i + 1) = envGet env i := rfl
public theorem cert_wpOps_nil (ctx : X86L1Ctx x86V4Arch) (env : List Val)
    (k : List Val → X86.SepProp) :
    wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [] env k = k env := rfl
@[expose] public def certEvalPureOps (ctx : X86L1Ctx x86V4Arch) :
    List Op → List Val → List Val → Option (List Val × List Op)
  | .pure pop args :: rest, xs, env =>
      if pop.isDiv then none
      else
        let v := evalCorePureOp (x86V4Arch.symAddr ctx.envCtx) ctx.ab
          (x86V4Arch.tlsBase ctx.v4Cfg) pop (envGetList (xs ++ env) args)
        certEvalPureOps ctx rest (v :: xs) env
  | rest, xs, _ => some (xs, rest)
private theorem cert_wpOps_evalPureOps (ctx : X86L1Ctx x86V4Arch)
    (ops rest : List Op) (xs xs' env : List Val) (k : List Val → X86.SepProp)
    (h : certEvalPureOps ctx ops xs env = some (xs', rest)) :
    wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops (xs ++ env) k =
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (xs' ++ env) k := by
  induction ops generalizing xs with
  | nil => simp [certEvalPureOps] at h; rcases h with ⟨rfl, rfl⟩; rfl
  | cons op tl ih =>
      cases op with
      | pure pop args =>
          unfold certEvalPureOps at h
          cases hdiv : pop.isDiv with
          | true => simp [hdiv] at h
          | false =>
              simp only [hdiv, Bool.false_eq_true, ↓reduceIte] at h
              rw [cert_wpOps_pure_cons ctx pop args tl (xs ++ env) k hdiv, ← List.cons_append]
              exact ih _ h
      | _ => simp [certEvalPureOps] at h; rcases h with ⟨rfl, rfl⟩; rfl
public theorem cert_wpOps_evalPureOps_nil (ctx : X86L1Ctx x86V4Arch)
    (ops : List Op) (xs env : List Val) (k : List Val → X86.SepProp)
    (h : certEvalPureOps ctx ops [] env = some (xs, [])) :
    wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops env k = k (xs ++ env) := by
  simpa [wpOps] using cert_wpOps_evalPureOps ctx ops [] [] xs env k h
public theorem cert_wpOps_evalPureOps_rest (ctx : X86L1Ctx x86V4Arch)
    (ops rest : List Op) (xs env : List Val) (k : List Val → X86.SepProp)
    (h : certEvalPureOps ctx ops [] env = some (xs, rest)) :
    wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops env k =
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (xs ++ env) k := by
  simpa using cert_wpOps_evalPureOps ctx ops rest [] xs env k h
public theorem cert_ofState_readReg64 (s : X86.State) (r : Reg64) :
    (X86Regs.ofState s).readReg64 r = s.readReg64 r := rfl
public theorem cert_ofState_rflags (s : X86.State) :
    (X86Regs.ofState s).rflags = s.rflags := rfl
public theorem cert_lookup_gpr {m : SymLocs} {env : List Val} {rb : X86Regs}
    {r : Reg64} {v : VarId}
    (hag : x86EnvAgrees m.toMap env rb) (hlk : m.lookup (.gpr r) = some v) :
    env[v]?.getD (.int .w64 0#64) = .int .w64 (rb.readReg64 r) :=
  x86EnvAgrees_lookup_gpr hag hlk
private theorem cert_wpOps_undef_singleton (ctx : X86L1Ctx x86V4Arch) (ty : Ty)
    (env : List Val) (k : List Val → X86.SepProp) (v : Val) (hty : v.ty = ty) :
    wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.undef ty] env k ⊢
      k (v :: env) := by
  simp only [wpOps, wpOp]
  refine X86.Entails.trans (X86.sepForall_elim _ v) ?_
  refine X86.Entails.trans (X86.pure_sepConj_intro_left hty X86.Entails.rfl) ?_
  exact X86.sepImp_mp_symm _ _
public theorem cert_reaches_strip_agreeExcept {cfg : X86.RunCfg} {pc nextPc : BitVec 64}
    {P R : X86.SepProp} {rb' : X86Regs}
    (h : X86.Reaches cfg pc P
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbF, ⌜X86Regs.agreeExcept 0#16 X86.RFlagsMask.none rb' rbF⌝ ∗ X86.regsOwn rbF) ∗ R)) :
    X86.Reaches cfg pc P (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ R) := by
  refine X86.Reaches.conseq X86.Entails.rfl (fun pc' => ?_) h
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_)
  refine X86.sepExists_elim fun rbF => X86.pure_sepConj_elim_left fun hag => ?_
  rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
public theorem cert_envAgrees_gpr {m : SymLocs} {env xs : List Val} {rb : X86Regs}
    {n : Nat} {dst : Reg64} {v : BitVec 64}
    (hag : x86EnvAgrees m.toMap env rb) (hLen : xs.length = n)
    (hHead : envGet (xs ++ env) 0 = .int .w64 v) :
    x86EnvAgrees ((m.shift n).set (.gpr dst) 0).toMap (xs ++ env) (rb.writeReg64 dst v) := by
  rw [SymLocs.toMap_set, SymLocs.toMap_shift, ← hLen]
  exact x86EnvAgrees_update hag (xs := xs) (us := [(.gpr dst, 0)]) (rb' := rb.writeReg64 dst v)
    (fun l w hm => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      rw [hHead]; cases dst <;> rfl)
    (fun l hNot _ => x86LocEnv_writeReg64_ne rb (fun h => hNot 0 (by simp [h])) v)
private theorem cert_envAgrees_alu_flags {m : SymLocs} {env xs : List Val}
    {rb rbF : X86Regs} {dst : Reg64} {vRes : BitVec 64} {rf : X86.RFlags}
    {n vR vCf vPf vZf vSf vOf : Nat} {afUndef : Bool}
    (hag : x86EnvAgrees m.toMap env rb) (hLen : xs.length = n) (hDf : rf.df = rb.rflags.df)
    (hAg : X86Regs.agreeExcept 0#16 { af := afUndef } ((rb.writeReg64 dst vRes).setRFlags rf) rbF)
    (hR : envGet (xs ++ env) vR = .int .w64 vRes)
    (hCf : envGet (xs ++ env) vCf = .bool rf.cf)
    (hPf : envGet (xs ++ env) vPf = .bool rf.pf)
    (hZf : envGet (xs ++ env) vZf = .bool rf.zf)
    (hSf : envGet (xs ++ env) vSf = .bool rf.sf)
    (hOf : envGet (xs ++ env) vOf = .bool rf.of) :
    x86EnvAgrees (symAluFlags m dst n vR vCf vPf vZf vSf vOf).toMap (xs ++ env) rbF := by
  unfold symAluFlags; rw [SymLocs.toMap_setMany, SymLocs.toMap_kill, SymLocs.toMap_shift]
  have hSK : x86EnvAgrees (killLocMap (shiftLocMap n m.toMap) (.flag .af)) (xs ++ env) rb := by
    rw [← hLen]; exact x86EnvAgrees_kill (x86EnvAgrees_push_list hag xs) (.flag .af)
  have hW : (rb.writeReg64 dst vRes).readReg64 dst = vRes := by cases dst <;> rfl
  refine x86EnvAgrees_setLocs _ (fun l v hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hR]
      have hEq := x86LocEnv_eq_of_agreeExcept hAg (l := .gpr dst) (by simp [agreeExceptPreservesLoc])
      rw [hEq]
      change Val.int .w64 vRes = Val.int .w64 ((rb.writeReg64 dst vRes).readReg64 dst)
      rw [hW]
    · rw [hCf]
      simpa [x86LocEnv, X86Regs.setRFlags] using
        (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .cf) rfl).symm
    · rw [hPf]
      simpa [x86LocEnv, X86Regs.setRFlags] using
        (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .pf) rfl).symm
    · rw [hZf]
      simpa [x86LocEnv, X86Regs.setRFlags] using
        (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .zf) rfl).symm
    · rw [hSf]
      simpa [x86LocEnv, X86Regs.setRFlags] using
        (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .sf) rfl).symm
    · rw [hOf]
      simpa [x86LocEnv, X86Regs.setRFlags] using
        (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .of) rfl).symm)
    (fun l v hl hNot => by
      rw [x86EnvAgrees_lookup hSK hl]
      cases l with
      | gpr g =>
          have hne : X86Loc.gpr g ≠ .gpr dst := fun h => by
            cases h; exact hNot vR (by simp)
          have hEq := x86LocEnv_eq_of_agreeExcept hAg (l := .gpr g)
            (by simp [agreeExceptPreservesLoc])
          rw [hEq]
          exact (x86LocEnv_writeReg64_ne rb hne vRes).symm
      | xmm x =>
          exact (x86LocEnv_eq_of_agreeExcept hAg (l := .xmm x) rfl).symm
      | ymmHi x =>
          exact (x86LocEnv_eq_of_agreeExcept hAg (l := .ymmHi x) rfl).symm
      | flag fl =>
          cases fl with
          | df =>
              simpa [x86LocEnv, X86Regs.setRFlags, hDf] using
                (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .df) rfl).symm
          | af => simp [killLocMap] at hl
          | cf => exact absurd (by simp) (hNot vCf)
          | pf => exact absurd (by simp) (hNot vPf)
          | zf => exact absurd (by simp) (hNot vZf)
          | sf => exact absurd (by simp) (hNot vSf)
          | of => exact absurd (by simp) (hNot vOf))
private theorem cert_envAgrees_cmp_flags {m : SymLocs} {env xs : List Val} {rb : X86Regs}
    {rf : X86.RFlags} {n vCf vZf vSf vOf vPf : Nat}
    (hag : x86EnvAgrees m.toMap env rb) (hLen : xs.length = n) (hDf : rf.df = rb.rflags.df)
    (hCf : envGet (xs ++ env) vCf = .bool rf.cf)
    (hZf : envGet (xs ++ env) vZf = .bool rf.zf)
    (hSf : envGet (xs ++ env) vSf = .bool rf.sf)
    (hOf : envGet (xs ++ env) vOf = .bool rf.of)
    (hPf : envGet (xs ++ env) vPf = .bool rf.pf) :
    x86EnvAgrees
      (((m.shift n).kill (.flag .af)).setMany
        [(.flag .cf, vCf), (.flag .zf, vZf), (.flag .sf, vSf), (.flag .of, vOf), (.flag .pf, vPf)]).toMap
      (xs ++ env) (rb.setRFlags rf) := by
  rw [SymLocs.toMap_setMany, SymLocs.toMap_kill, SymLocs.toMap_shift]
  have hSK : x86EnvAgrees (killLocMap (shiftLocMap n m.toMap) (.flag .af)) (xs ++ env) rb := by
    rw [← hLen]; exact x86EnvAgrees_kill (x86EnvAgrees_push_list hag xs) (.flag .af)
  refine x86EnvAgrees_setLocs _ (fun l v hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simpa [x86LocEnv, X86Regs.setRFlags] using ‹_›)
    (fun l v hl hNot => by
      rw [x86EnvAgrees_lookup hSK hl]
      cases l with
      | gpr _ | xmm _ | ymmHi _ => rfl
      | flag fl =>
          cases fl with
          | df => simp [x86LocEnv, X86Regs.setRFlags, hDf]
          | af => simp [killLocMap] at hl
          | cf => exact absurd (by simp) (hNot vCf)
          | zf => exact absurd (by simp) (hNot vZf)
          | sf => exact absurd (by simp) (hNot vSf)
          | of => exact absurd (by simp) (hNot vOf)
          | pf => exact absurd (by simp) (hNot vPf))
private theorem cert_envAgrees_test_flags {m : SymLocs} {env xs : List Val}
    {rb rbF : X86Regs} {rf : X86.RFlags} {n vCf vZf vSf vOf vPf : Nat}
    (hag : x86EnvAgrees m.toMap env rb) (hLen : xs.length = n) (hDf : rf.df = rb.rflags.df)
    (hAg : X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rbF)
    (hCf : envGet (.bool rbF.rflags.af :: (xs ++ env)) vCf = .bool rf.cf)
    (hZf : envGet (.bool rbF.rflags.af :: (xs ++ env)) vZf = .bool rf.zf)
    (hSf : envGet (.bool rbF.rflags.af :: (xs ++ env)) vSf = .bool rf.sf)
    (hOf : envGet (.bool rbF.rflags.af :: (xs ++ env)) vOf = .bool rf.of)
    (hPf : envGet (.bool rbF.rflags.af :: (xs ++ env)) vPf = .bool rf.pf) :
    x86EnvAgrees
      ((m.shift (n + 1)).setMany
        [(.flag .cf, vCf), (.flag .zf, vZf), (.flag .sf, vSf),
         (.flag .of, vOf), (.flag .pf, vPf), (.flag .af, 0)]).toMap
      (.bool rbF.rflags.af :: (xs ++ env)) rbF := by
  rw [SymLocs.toMap_setMany, SymLocs.toMap_shift]
  have hSh : x86EnvAgrees (shiftLocMap (n + 1) m.toMap) (.bool rbF.rflags.af :: (xs ++ env)) rb := by
    have hL : (.bool rbF.rflags.af :: xs).length = n + 1 := by simp [hLen]
    rw [← hL, ← List.cons_append]
    exact x86EnvAgrees_push_list hag (.bool rbF.rflags.af :: xs)
  refine x86EnvAgrees_setLocs _ (fun l v hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hCf]; simpa [x86LocEnv, X86Regs.setRFlags] using
        (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .cf) rfl).symm
    · rw [hZf]; simpa [x86LocEnv, X86Regs.setRFlags] using
        (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .zf) rfl).symm
    · rw [hSf]; simpa [x86LocEnv, X86Regs.setRFlags] using
        (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .sf) rfl).symm
    · rw [hOf]; simpa [x86LocEnv, X86Regs.setRFlags] using
        (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .of) rfl).symm
    · rw [hPf]; simpa [x86LocEnv, X86Regs.setRFlags] using
        (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .pf) rfl).symm
    · rfl)
    (fun l v hl hNot => by
      rw [x86EnvAgrees_lookup hSh hl]
      cases l with
      | gpr g =>
          have hEq := x86LocEnv_eq_of_agreeExcept hAg (l := .gpr g)
            (by simp [agreeExceptPreservesLoc])
          simpa [x86LocEnv, X86Regs.setRFlags, X86Regs.readReg64] using hEq.symm
      | xmm x =>
          exact (x86LocEnv_eq_of_agreeExcept hAg (l := .xmm x) rfl).symm
      | ymmHi x =>
          exact (x86LocEnv_eq_of_agreeExcept hAg (l := .ymmHi x) rfl).symm
      | flag fl =>
          cases fl with
          | df =>
              simpa [x86LocEnv, X86Regs.setRFlags, hDf] using
                (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .df) rfl).symm
          | cf => exact absurd (by simp) (hNot vCf)
          | zf => exact absurd (by simp) (hNot vZf)
          | sf => exact absurd (by simp) (hNot vSf)
          | of => exact absurd (by simp) (hNot vOf)
          | pf => exact absurd (by simp) (hNot vPf)
          | af => exact absurd (by simp) (hNot 0))

/-- Evaluate any `memAddrOps` sequence to `X86.evalEffectiveOffset s addr insnLen`. -/
public theorem wpOps_memAddrOps (ctx : X86L1Ctx x86V4Arch)
    {m : SymLocs} {rspAllocaOff? : Option Int} {addr : X86.MemAddr}
    {aOps : List Op} {nA : Nat} {rb : X86Regs} {env : List Val}
    {rest : List Op} {k : List Val → X86.SepProp}
    (hag : x86EnvAgrees m.toMap env rb)
    (hRsp : ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
    (hAddr : memAddrOps m rspAllocaOff? addr = some (aOps, nA)) :
    let eff := addrEff rb addr
    addr.seg = .none ∧ addr.ripRel = false ∧ addr.addr32 = false ∧
    ∃ xs : List Val,
      xs.length + 1 = nA ∧
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (aOps ++ rest) env k =
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest
          (.int .w64 eff :: (xs ++ env)) k := by
  intro eff; dsimp only [eff, addrEff]
  have hScMod : ∀ sc : X86.Scale, sc.shift % 2 ^ W.w64.bits % W.w64.bits = sc.shift := fun sc => by cases sc <;> decide
  unfold memAddrOps at hAddr; split at hAddr
  · cases hAddr
  · rename_i hBad
    have hBadF := Bool.eq_false_iff.mpr hBad; simp only [Bool.or_eq_false_iff] at hBadF; rcases hBadF with ⟨⟨hSegB, hRip⟩, hA32⟩
    refine ⟨by cases hs : addr.seg <;> first | rfl | (rw [hs] at hSegB; exfalso; revert hSegB; decide), hRip, hA32, ?_⟩
    cases hBase : addr.base with
    | none =>
        rw [hBase] at hAddr
        cases hIdx : addr.index with
        | none =>
            rw [hIdx] at hAddr; simp only [Option.some.injEq, Prod.mk.injEq] at hAddr; rcases hAddr with ⟨rfl, rfl⟩
            exact ⟨[], rfl, by simp [wpOps, wpOp, evalCorePureOp, BitVec.zero_add]⟩
        | some idxPair =>
            rcases idxPair with ⟨idx, sc⟩; rw [hIdx] at hAddr; dsimp only at hAddr
            cases hLkI : m.lookup (.gpr idx) with
            | none => simp [hLkI] at hAddr
            | some vI =>
                rw [hLkI] at hAddr; dsimp only at hAddr; have hVI := cert_lookup_gpr hag hLkI
                cases hS0 : (sc.shift == 0) with
                | true =>
                  simp only [hS0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAddr; rcases hAddr with ⟨rfl, rfl⟩
                  exact ⟨[.int .w64 addr.disp], rfl, by simp [beq_iff_eq.mp hS0, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVI, evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.zero_add, BitVec.shiftLeft_zero]⟩
                | false =>
                  simp only [hS0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAddr; rcases hAddr with ⟨rfl, rfl⟩
                  exact ⟨[.int .w64 addr.disp, .int .w64 (rb.readReg64 idx <<< sc.shift), .int .w64 (BitVec.ofNat 64 sc.shift)], rfl,
                    by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVI, evalCorePureOp, hScMod, evalBinOp, argAt, Val.asInt, BitVec.zero_add]⟩
    | some base =>
        rw [hBase] at hAddr
        cases hIdx : addr.index with
        | none =>
            rw [hIdx] at hAddr; dsimp only at hAddr
            have hBaseDisp : (match m.lookup (.gpr base) with | some vB => some (baseDispOps addr.disp vB, 2) | none => none) = some (aOps, nA) →
                ∃ xs : List Val, xs.length + 1 = nA ∧ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (aOps ++ rest) env k = wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (.int .w64 (rb.readReg64 base + 0#64 + addr.disp) :: (xs ++ env)) k := fun hB => by
              cases hLkB : m.lookup (.gpr base) with
              | none => simp [hLkB] at hB
              | some vB =>
                simp only [hLkB, Option.some.injEq, Prod.mk.injEq] at hB; rcases hB with ⟨rfl, rfl⟩
                exact ⟨[.int .w64 addr.disp], rfl, by simp [baseDispOps, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, cert_lookup_gpr hag hLkB, evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.add_zero]⟩
            cases h1 : (base == .rsp) <;> cases h2 : rspAllocaOff? <;> (rw [h1, h2] at hAddr; dsimp only at hAddr)
            · exact hBaseDisp hAddr
            · exact hBaseDisp hAddr
            · exact hBaseDisp hAddr
            · rename_i off; simp only [Option.some.injEq, Prod.mk.injEq] at hAddr; rcases hAddr with ⟨rfl, rfl⟩
              exact ⟨[.int .w64 addr.disp, .int .w64 (rb.readReg64 .rsp)], rfl,
                by simp [reg64_eq_of_beq h1, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, evalBinOp, argAt, Val.asInt, ← hRsp off h2, BitVec.add_zero]⟩
        | some idxPair =>
            rcases idxPair with ⟨idx, sc⟩; rw [hIdx] at hAddr; dsimp only at hAddr
            cases hLkI : m.lookup (.gpr idx) with
            | none => simp [hLkI] at hAddr
            | some vI =>
                rw [hLkI] at hAddr; dsimp only at hAddr; have hVI := cert_lookup_gpr hag hLkI
                have hNormalSib : (match m.lookup (.gpr base) with
                    | none => none
                    | some vB => if sc.shift == 0 then some ([.pure (.bin .add .w64) [vB, vI], .pure (.const .w64 addr.disp) [], .pure (.bin .add .w64) [1, 0]], 3)
                      else some ([.pure (.const .w64 (BitVec.ofNat 64 sc.shift)) [], .pure (.bin .shl .w64) [vI + 1, 0], .pure (.bin .add .w64) [vB + 2, 0], .pure (.const .w64 addr.disp) [], .pure (.bin .add .w64) [1, 0]], 5)) = some (aOps, nA) →
                    ∃ xs : List Val, xs.length + 1 = nA ∧ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (aOps ++ rest) env k = wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (.int .w64 (rb.readReg64 base + (rb.readReg64 idx <<< sc.shift) + addr.disp) :: (xs ++ env)) k := fun hN => by
                  cases hLkB : m.lookup (.gpr base) with
                  | none => simp [hLkB] at hN
                  | some vB =>
                    rw [hLkB] at hN; dsimp only at hN; have hVB := cert_lookup_gpr hag hLkB
                    cases hS0 : (sc.shift == 0) with
                    | true =>
                      simp only [hS0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hN; rcases hN with ⟨rfl, rfl⟩
                      exact ⟨[.int .w64 addr.disp, .int .w64 (rb.readReg64 base + rb.readReg64 idx)], rfl,
                        by simp [beq_iff_eq.mp hS0, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVB, hVI, evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.shiftLeft_zero]⟩
                    | false =>
                      simp only [hS0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hN; rcases hN with ⟨rfl, rfl⟩
                      exact ⟨[.int .w64 addr.disp, .int .w64 (rb.readReg64 base + (rb.readReg64 idx <<< sc.shift)), .int .w64 (rb.readReg64 idx <<< sc.shift), .int .w64 (BitVec.ofNat 64 sc.shift)], rfl,
                        by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVB, hVI, evalCorePureOp, hScMod, evalBinOp, argAt, Val.asInt]⟩
                cases h1 : (base == .rsp) <;> cases h2 : rspAllocaOff? <;> (rw [h1, h2] at hAddr; dsimp only at hAddr)
                · exact hNormalSib hAddr
                · exact hNormalSib hAddr
                · exact hNormalSib hAddr
                · rename_i off; have hbEq := reg64_eq_of_beq h1; have hRspEq := hRsp off h2
                  cases hS0 : (sc.shift == 0) with
                  | true =>
                    simp only [hS0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAddr; rcases hAddr with ⟨rfl, rfl⟩
                    exact ⟨[.int .w64 addr.disp, .int .w64 (rb.readReg64 .rsp + rb.readReg64 idx), .int .w64 (rb.readReg64 .rsp)], rfl,
                      by simp [hbEq, beq_iff_eq.mp hS0, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVI, evalCorePureOp, evalBinOp, argAt, Val.asInt, ← hRspEq, BitVec.shiftLeft_zero]⟩
                  | false =>
                    simp only [hS0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAddr; rcases hAddr with ⟨rfl, rfl⟩
                    exact ⟨[.int .w64 addr.disp, .int .w64 (rb.readReg64 .rsp + (rb.readReg64 idx <<< sc.shift)), .int .w64 (rb.readReg64 idx <<< sc.shift), .int .w64 (BitVec.ofNat 64 sc.shift), .int .w64 (rb.readReg64 .rsp)], rfl,
                      by simp [hbEq, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVI, evalCorePureOp, hScMod, evalBinOp, argAt, Val.asInt, ← hRspEq]⟩
public theorem cert_read8_of_memBs {m : X86.Memory} {addr : BitVec 64} {memBs : List (BitVec 8)}
    (hlen : memBs.length = 1)
    (hread : ∀ (i : Nat) (hi : i < memBs.length), m.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) :
    m.read8 addr = memBs.getD 0 0#8 := by
  have h0 := hread 0 (by omega); simp only [BitVec.add_zero] at h0; rw [h0]
  cases memBs with | nil => simp at hlen | cons _ _ => rfl
public theorem cert_read16_of_memBs {m : X86.Memory} {addr : BitVec 64} {memBs : List (BitVec 8)}
    (hlen : memBs.length = 2)
    (hread : ∀ (i : Nat) (hi : i < memBs.length), m.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) :
    m.read16 addr = AsmCore.word16OfBytesLE memBs 0 := by
  rcases memBs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> try simp at hlen
  simp only [AsmCore.Mem.read16, AsmCore.word16OfBytesLE]; rw [hread 0 (by simp), hread 1 (by simp)]; rfl
public theorem cert_read32_of_memBs {m : X86.Memory} {addr : BitVec 64} {memBs : List (BitVec 8)}
    (hlen : memBs.length = 4)
    (hread : ∀ (i : Nat) (hi : i < memBs.length), m.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) :
    m.read32 addr = AsmCore.word32OfBytesLE memBs 0 := by
  rcases memBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try simp at hlen
  simp only [AsmCore.Mem.read32, AsmCore.word32OfBytesLE]
  rw [hread 0 (by simp), hread 1 (by simp), hread 2 (by simp), hread 3 (by simp)]; rfl
public theorem cert_read64_of_memBs {m : X86.Memory} {addr : BitVec 64} {memBs : List (BitVec 8)}
    (hlen : memBs.length = 8)
    (hread : ∀ (i : Nat) (hi : i < memBs.length), m.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) :
    m.read64 addr = AsmCore.word64OfBytesLE memBs 0 := by
  rcases memBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at hlen
  simp only [AsmCore.Mem.read64, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [hread 0 (by simp), hread 1 (by simp), hread 2 (by simp), hread 3 (by simp),
      hread 4 (by simp), hread 5 (by simp), hread 6 (by simp), hread 7 (by simp)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hc with h | h | h | h | h | h | h | h <;>
    (simp only [BitVec.getLsbD_append, List.getElem_cons_zero, List.getElem_cons_succ]
     repeat first
       | rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
       | rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
     try first | rfl | (congr 1; omega))
public theorem cert_writeBytes_eq_writeOpSize {m : X86.Memory} {addr : BitVec 64}
    (_hCan : m.canWrite addr 1 = true) (b : BitVec 8) :
    m.write8 addr b = m.writeBytes addr (Val.encodeLE .w8 (.int .w8 b)) := by
  simp [Val.encodeLE, Val.asInt, AsmCore.Mem.writeBytes]
public theorem cert_write16_eq_writeBytes {m : X86.Memory} {addr : BitVec 64} (v : BitVec 16) :
    m.write16 addr v = m.writeBytes addr (Val.encodeLE .w16 (.int .w16 v)) := by
  simp [Val.encodeLE, Val.asInt, AsmCore.leBytes16, AsmCore.Mem.write16, AsmCore.Mem.writeBytes,
    BitVec.add_zero]
public theorem cert_write32_eq_writeBytes {m : X86.Memory} {addr : BitVec 64} (v : BitVec 32) :
    m.write32 addr v = m.writeBytes addr (Val.encodeLE .w32 (.int .w32 v)) := by
  have h2 : addr + 1#64 + 1#64 = addr + 2#64 := by bv_omega
  have h3 : addr + 1#64 + 1#64 + 1#64 = addr + 3#64 := by bv_omega
  simp only [Val.encodeLE, Val.asInt, ↓reduceDIte, AsmCore.leBytes32, AsmCore.Mem.write32,
    AsmCore.Mem.writeBytes, BitVec.add_zero]
  rw [h3, h2]
public theorem cert_write64_eq_writeBytes {m : X86.Memory} {addr : BitVec 64} (v : BitVec 64) :
    m.write64 addr v = m.writeBytes addr (Val.encodeLE .w64 (.int .w64 v)) := by
  have h2 : addr + 1#64 + 1#64 = addr + 2#64 := by bv_omega
  have h3 : addr + 1#64 + 1#64 + 1#64 = addr + 3#64 := by bv_omega
  have h4 : addr + 1#64 + 1#64 + 1#64 + 1#64 = addr + 4#64 := by bv_omega
  have h5 : addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = addr + 5#64 := by bv_omega
  have h6 : addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = addr + 6#64 := by bv_omega
  have h7 : addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = addr + 7#64 := by bv_omega
  simp only [Val.encodeLE, Val.as64, AsmCore.leBytes64, AsmCore.Mem.write64, AsmCore.Mem.writeBytes,
    BitVec.add_zero]
  rw [h7, h6, h5, h4, h3, h2]

/-- Generic SIB memory load step lifting rule over `wpOps_memAddrOps`. -/
public theorem cert_l1_sib_load (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {m mNext : SymLocs}
    {rspAllocaOff? : Option Int} {addr : X86.MemAddr} {aOps tail : List Op}
    {nA : Nat} {mw : MemW} {inst : X86.Instr}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hAddr : memAddrOps m rspAllocaOff? addr = some (aOps, nA))
    (hBody : ∀ (rb : X86Regs) (env xs : List Val) (k : List Val → X86.SepProp) (memBs : List (BitVec 8)),
      let eff :=
        (match addr.base with | some r => rb.readReg64 r | none => 0#64) +
        (match addr.index with | some (r, sc) => rb.readReg64 r <<< sc.shift | none => 0#64) +
        addr.disp
      addr.seg = .none → addr.ripRel = false → addr.addr32 = false →
      x86EnvAgrees m.toMap env rb → xs.length + 1 = nA → memBs.length = mw.bytes →
      ∃ rb' env',
        (∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
          s.mem.canRead eff mw.bytes = true →
          (∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (eff + BitVec.ofNat 64 i) = memBs[i]'hi) →
          (let res := X86.execInstPure inst bs.length s
           res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧
           X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
           res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧
           res.undefGpr = 0#16 ∧ res.undefFlags = X86.RFlagsMask.none)) ∧
        (wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tail
          (Val.decodeLE mw memBs :: .int .w64 eff :: (xs ++ env)) k ⊢ k env') ∧
        x86EnvAgrees mNext.toMap env' rb')
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap
      (aOps ++ (.load mw 0 :: tail)) := by
  intro rb env k hG
  refine l1_start fun hag => ?_
  obtain ⟨hSeg, hRip, hA32, xs, hXsLen, hWp⟩ := wpOps_memAddrOps ctx hag hG hAddr
  rw [hWp, wpOps]
  have hWpLoad : wpOp x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.load mw 0)
      (.int .w64 (addrEff rb addr) :: (xs ++ env))
      (fun env' => wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tail env' k) ⊢
      (x86V4Arch.emitLeak ctx.lm (.memRead (addrEff rb addr) mw) ∗
        uninitBupd x86IpmLogic
          ((∃ₛ dq : Dfrac, ∃ₛ memBs : List (BitVec 8), ⌜memBs.length = mw.bytes⌝ ∗
            X86.ptsTo (addrEff rb addr) dq memBs ∗ (X86.ptsTo (addrEff rb addr) dq memBs -∗
              wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tail
                (Val.decodeLE mw memBs :: .int .w64 (addrEff rb addr) :: (xs ++ env)) k)) ∨ₛ
           (X86.ptsToUninit (addrEff rb addr) mw.bytes ∗
            ∀ₛ memBs : List (BitVec 8), ⌜memBs.length = mw.bytes⌝ -∗ X86.ptsTo (addrEff rb addr) .full memBs -∗
              wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tail
                (Val.decodeLE mw memBs :: .int .w64 (addrEff rb addr) :: (xs ++ env)) k))) := by
    cases hlm : ctx.lm
    · exact X86.Entails.rfl
    · simp only [wpOp, ctx.emitLeakTraced_eq hlm]
      exact X86.sepConj_mono_right _ (uninitBupd_intro x86IpmLogic _)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hWpLoad))) ?_
  refine reaches_lift_load fun dq memBs hlen => ?_
  obtain ⟨rb', env', hev, hk, hag'⟩ := hBody rb env xs k memBs hSeg hRip hA32 hag hXsLen hlen
  refine ⟨pc + BitVec.ofNat 64 bs.length, rb', env', ?_, hk, hag', rfl⟩
  exact cert_reaches_strip_agreeExcept
    (X86.Reaches.step_mem_read (rb' := rb') hext hpos hle15 hdec (fun s h1 h2 h3 h4 h5 =>
      hev s h1 h2 h3 (by rw [← hlen]; exact h4) h5) hdet hnoHi32 hnoLdmxcsr)
public theorem reaches_peel_wpLoad {cfg : X86.RunCfg} {pc : BitVec 64}
    {lm : LeakModel} {addr : BitVec 64} {mw : MemW}
    {F : X86.SepProp} {kPost : List (BitVec 8) → X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hBody : ∀ (dq : Dfrac) (bs0 : List (BitVec 8)), bs0.length = mw.bytes →
      X86.Reaches cfg pc (F ∗ X86.ptsTo addr dq bs0 ∗ (X86.ptsTo addr dq bs0 -∗ kPost bs0)) Q) :
    X86.Reaches cfg pc
      (F ∗ (x86V4Arch.emitLeak lm (.memRead addr mw) ∗
        uninitBupd x86IpmLogic
          ((∃ₛ dq : Dfrac, ∃ₛ bs0 : List (BitVec 8), ⌜bs0.length = mw.bytes⌝ ∗
            X86.ptsTo addr dq bs0 ∗ (X86.ptsTo addr dq bs0 -∗ kPost bs0)) ∨ₛ
           (X86.ptsToUninit addr mw.bytes ∗
            ∀ₛ bs0 : List (BitVec 8), ⌜bs0.length = mw.bytes⌝ -∗ X86.ptsTo addr .full bs0 -∗ kPost bs0))))
      Q := by
  refine X86.Reaches.mono_pre
    (X86.Entails.trans
      (by sep_perm : _ ⊢ (x86V4Arch.emitLeak lm (.memRead addr mw) ∗
        (F ∗ uninitBupd x86IpmLogic
          ((∃ₛ dq : Dfrac, ∃ₛ bs0 : List (BitVec 8), ⌜bs0.length = mw.bytes⌝ ∗
              X86.ptsTo addr dq bs0 ∗ (X86.ptsTo addr dq bs0 -∗ kPost bs0)) ∨ₛ
            (X86.ptsToUninit addr mw.bytes ∗
              ∀ₛ bs0 : List (BitVec 8), ⌜bs0.length = mw.bytes⌝ -∗ X86.ptsTo addr .full bs0 -∗ kPost bs0)))))
      (X86.sepConj_elim_right (x86V4Arch.emitLeak lm (.memRead addr mw)) _)) ?_
  refine reaches_uninitBupd_elim ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_comm _ _)) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepOr_sepConj_left _ _ _)) ?_
  refine X86.Reaches.or_left ?_ ?_
  · refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.Reaches.exists_left fun dq => ?_
    refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.Reaches.exists_left fun bs0 => ?_
    refine X86.Reaches.mono_pre (by sep_perm) ?_
    refine X86.Reaches.pure_left fun hLen => ?_
    exact X86.Reaches.mono_pre (by sep_perm) (hBody dq bs0 hLen)
  · refine X86.Reaches.mono_pre
      (by sep_perm : _ ⊢ (X86.ptsToUninit addr mw.bytes ∗
        (F ∗ ∀ₛ bs0 : List (BitVec 8), ⌜bs0.length = mw.bytes⌝ -∗ X86.ptsTo addr .full bs0 -∗ kPost bs0))) ?_
    refine X86.Reaches.ptsToUninit_to_ptsTo addr mw.bytes fun bs0 hLen => ?_
    refine X86.Reaches.mono_pre ?_ (hBody .full bs0 hLen)
    refine X86.Entails.trans
      (by sep_perm : _ ⊢
        (F ∗ X86.ptsTo addr .full bs0 ∗
          (∀ₛ bs : List (BitVec 8), ⌜bs.length = mw.bytes⌝ -∗ X86.ptsTo addr .full bs -∗ kPost bs))) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
    refine X86.Entails.trans (X86.sepForall_elim _ bs0) ?_
    refine X86.Entails.trans (X86.pure_sepConj_intro_left hLen X86.Entails.rfl) ?_
    exact X86.sepImp_mp_symm _ _

/-- Generic SIB memory store step lifting rule over `wpOps_memAddrOps`. -/
public theorem cert_l1_sib_store (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {m : SymLocs}
    {rspAllocaOff? : Option Int} {addr : X86.MemAddr} {aOps pre : List Op}
    {nA : Nat} {mw : MemW} {vAddr vVal : VarId} {inst : X86.Instr}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hAddr : memAddrOps m rspAllocaOff? addr = some (aOps, nA))
    (hBody : ∀ (rb : X86Regs) (env xs : List Val) (k : List Val → X86.SepProp),
      let eff :=
        (match addr.base with | some r => rb.readReg64 r | none => 0#64) +
        (match addr.index with | some (r, sc) => rb.readReg64 r <<< sc.shift | none => 0#64) +
        addr.disp
      addr.seg = .none → addr.ripRel = false → addr.addr32 = false →
      x86EnvAgrees m.toMap env rb → xs.length + 1 = nA →
      ∃ ys vStore,
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
          (pre ++ [.store mw vAddr vVal]) (.int .w64 eff :: (xs ++ env)) k =
          (x86V4Arch.emitLeak ctx.lm (.memWrite eff mw) ∗
            |==> (wpWritable x86IpmLogic eff mw.bytes ∗
              (X86.ptsTo eff .full (Val.encodeLE mw vStore) -∗ k (ys ++ env)))) ∧
        ys.length = pre.length + nA ∧
        (∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
          s.mem.canWrite eff mw.bytes = true →
          (let res := X86.execInstPure inst bs.length s
           res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧
           X86Regs.ofState res.state = rb ∧
           res.state.mem = s.mem.writeBytes eff (Val.encodeLE mw vStore) ∧
           res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧
           res.undefGpr = 0#16 ∧ res.undefFlags = X86.RFlagsMask.none)))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      m.toMap (m.shift (pre.length + nA)).toMap (aOps ++ (pre ++ [.store mw vAddr vVal])) := by
  intro rb env k hG
  refine l1_start fun hag => ?_
  let eff := addrEff rb addr
  obtain ⟨hSeg, hRip, hA32, xs, hXsLen, hWp⟩ := wpOps_memAddrOps ctx hag hG hAddr
  rw [hWp]
  obtain ⟨ys, vStore, hwpS, hYsLen, hev⟩ := hBody rb env xs k hSeg hRip hA32 hag hXsLen
  rw [hwpS, SymLocs.toMap_shift]
  have hBound : (Val.encodeLE mw vStore).length ≤ 2 ^ 64 := by rw [Val.encodeLE_length]; cases mw <;> decide
  have hStep : X86.Reaches ctx.runCfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit eff mw.bytes)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb ∗
        X86.ptsTo eff .full (Val.encodeLE mw vStore)) := by
    rw [← Val.encodeLE_length mw vStore]
    exact cert_reaches_strip_agreeExcept
      (X86.Reaches.step_mem_write_uninit hext hpos hle15 hdec (fun s h1 h2 h3 h4 => by
        have h4' : s.mem.canWrite eff mw.bytes = true := by simpa [Val.encodeLE_length] using h4
        have ⟨a1, a2, a3, am, a4, a5, a6, a7, a8⟩ := hev s h1 h2 h3 h4'
        exact ⟨a1, a2, a3,
          fun a => am ▸ X86.mem_writeBytes_perm s.mem _ _ a,
          fun a => am ▸ X86.mem_writeBytes_anon s.mem _ _ a,
          fun i hi => am ▸ X86.mem_writeBytes_in s.mem _ _ hBound i hi,
          fun a ho => am ▸ X86.mem_writeBytes_cells_out s.mem _ _ hBound ho,
          a4, a5, a6, a7, a8⟩) hdet hnoHi32 hnoLdmxcsr)
  exact reaches_lift_store hStep
    (by rw [← hYsLen]; exact x86EnvAgrees_push_list hag ys) rfl

/-- Evaluate `memAddrSymOps` in `wpOps` to `base? + index? + ctx.envCtx.symAddr symId`. -/
public theorem wpOps_memAddrSymOps (ctx : X86L1Ctx x86V4Arch)
    {m : SymLocs} {rspAllocaOff? : Option Int} {symId : SymId}
    {base? : Option Reg64} {index? : Option (Reg64 × X86.Scale)}
    {aOps rest : List Op} {nA : Nat}
    {rb : X86Regs} {env : List Val} {k : List Val → X86.SepProp}
    (hag : x86EnvAgrees m.toMap env rb)
    (hRsp : ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
    (hAddr : memAddrSymOps m rspAllocaOff? symId base? index? = some (aOps, nA)) :
    ∃ xs : List Val, xs.length + 1 = nA ∧
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (aOps ++ rest) env k =
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest
          (.int .w64
            ((match base? with | some r => rb.readReg64 r | none => 0#64) +
             (match index? with | some (r, sc) => rb.readReg64 r <<< sc.shift | none => 0#64) +
             ctx.envCtx.symAddr symId) :: (xs ++ env)) k := by
  unfold memAddrSymOps at hAddr
  have hSym : x86V4Arch.symAddr ctx.envCtx symId = ctx.envCtx.symAddr symId := rfl
  cases base? with
  | none =>
      cases index? with
      | none =>
          dsimp only at hAddr; simp only [Option.some.injEq, Prod.mk.injEq] at hAddr; rcases hAddr with ⟨rfl, rfl⟩
          exact ⟨[], rfl, by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, hSym, BitVec.zero_add, BitVec.add_zero]⟩
      | some p =>
          rcases p with ⟨idx, sc⟩; dsimp only at hAddr
          cases hLkI : m.lookup (.gpr idx) with
          | none => simp [hLkI] at hAddr
          | some vI =>
              simp only [hLkI] at hAddr; have hVI := cert_lookup_gpr hag hLkI
              have hScMod : sc.shift % 2 ^ W.w64.bits % W.w64.bits = sc.shift := by cases sc <;> decide
              cases hS0 : (sc.shift == 0) with
              | true =>
                  simp only [hS0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAddr; rcases hAddr with ⟨rfl, rfl⟩
                  exact ⟨[.int .w64 (ctx.envCtx.symAddr symId)], rfl, by simp [beq_iff_eq.mp hS0, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVI, evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.shiftLeft_zero, hSym, BitVec.zero_add, BitVec.add_zero]⟩
              | false =>
                  simp only [hS0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAddr; rcases hAddr with ⟨rfl, rfl⟩
                  exact ⟨[.int .w64 (ctx.envCtx.symAddr symId), .int .w64 (rb.readReg64 idx <<< sc.shift), .int .w64 (BitVec.ofNat 64 sc.shift)], rfl,
                    by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVI, evalCorePureOp, evalBinOp, argAt, Val.asInt, hScMod, hSym, BitVec.zero_add, BitVec.add_zero]⟩
  | some base =>
      cases index? with
      | none =>
          have hNormal : (match m.lookup (.gpr base) with | some vB => some ([.pure (.symAddr symId 0) [], .pure (.bin .add .w64) [vB + 1, 0]], 2) | none => none) = some (aOps, nA) →
              ∃ xs : List Val, xs.length + 1 = nA ∧ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (aOps ++ rest) env k = wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (.int .w64 (rb.readReg64 base + 0#64 + ctx.envCtx.symAddr symId) :: (xs ++ env)) k := fun hN => by
            cases hLkB : m.lookup (.gpr base) with
            | none => simp [hLkB] at hN
            | some vB =>
              simp only [hLkB, Option.some.injEq, Prod.mk.injEq] at hN; rcases hN with ⟨rfl, rfl⟩
              exact ⟨[.int .w64 (ctx.envCtx.symAddr symId)], rfl, by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, cert_lookup_gpr hag hLkB, evalCorePureOp, evalBinOp, argAt, Val.asInt, hSym, BitVec.add_zero]⟩
          cases h1 : (base == .rsp) with
          | false => simp only [h1] at hAddr; exact hNormal hAddr
          | true =>
              cases rspAllocaOff? with
              | none => simp only [h1] at hAddr; exact hNormal hAddr
              | some off =>
                  simp only [h1, Option.some.injEq, Prod.mk.injEq] at hAddr; rcases hAddr with ⟨rfl, rfl⟩
                  exact ⟨[.int .w64 (ctx.envCtx.symAddr symId), .int .w64 (rb.readReg64 .rsp)], rfl,
                    by simp [reg64_eq_of_beq h1, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, evalBinOp, argAt, Val.asInt, hSym, ← hRsp off rfl, BitVec.add_zero]⟩
      | some p =>
          rcases p with ⟨idx, sc⟩
          cases hLkI : m.lookup (.gpr idx) with
          | none => simp [hLkI] at hAddr
          | some vI =>
              simp only [hLkI] at hAddr; have hVI := cert_lookup_gpr hag hLkI
              have hScMod : sc.shift % 2 ^ W.w64.bits % W.w64.bits = sc.shift := by cases sc <;> decide
              have hNormalSib : (match m.lookup (.gpr base) with
                  | none => none
                  | some vB => if sc.shift == 0 then some ([.pure (.bin .add .w64) [vB, vI], .pure (.symAddr symId 0) [], .pure (.bin .add .w64) [1, 0]], 3)
                    else some ([.pure (.const .w64 (BitVec.ofNat 64 sc.shift)) [], .pure (.bin .shl .w64) [vI + 1, 0], .pure (.bin .add .w64) [vB + 2, 0], .pure (.symAddr symId 0) [], .pure (.bin .add .w64) [1, 0]], 5)) = some (aOps, nA) →
                  ∃ xs : List Val, xs.length + 1 = nA ∧ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (aOps ++ rest) env k = wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (.int .w64 (rb.readReg64 base + (rb.readReg64 idx <<< sc.shift) + ctx.envCtx.symAddr symId) :: (xs ++ env)) k := fun hN => by
                cases hLkB : m.lookup (.gpr base) with
                | none => simp [hLkB] at hN
                | some vB =>
                  simp only [hLkB] at hN; have hVB := cert_lookup_gpr hag hLkB
                  cases hS0 : (sc.shift == 0) with
                  | true =>
                    simp only [hS0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hN; rcases hN with ⟨rfl, rfl⟩
                    exact ⟨[.int .w64 (ctx.envCtx.symAddr symId), .int .w64 (rb.readReg64 base + rb.readReg64 idx)], rfl,
                      by simp [beq_iff_eq.mp hS0, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVB, hVI, evalCorePureOp, evalBinOp, argAt, Val.asInt, hSym, BitVec.shiftLeft_zero]⟩
                  | false =>
                    simp only [hS0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hN; rcases hN with ⟨rfl, rfl⟩
                    exact ⟨[.int .w64 (ctx.envCtx.symAddr symId), .int .w64 (rb.readReg64 base + (rb.readReg64 idx <<< sc.shift)), .int .w64 (rb.readReg64 idx <<< sc.shift), .int .w64 (BitVec.ofNat 64 sc.shift)], rfl,
                      by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVB, hVI, evalCorePureOp, hScMod, hSym, evalBinOp, argAt, Val.asInt]⟩
              cases h1 : (base == .rsp) with
              | false => simp only [h1] at hAddr; exact hNormalSib hAddr
              | true =>
                  cases rspAllocaOff? with
                  | none => simp only [h1] at hAddr; exact hNormalSib hAddr
                  | some off =>
                      simp only [h1] at hAddr; have hbEq := reg64_eq_of_beq h1; have hRspEq := hRsp off rfl
                      cases hS0 : (sc.shift == 0) with
                      | true =>
                        simp only [hS0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAddr; rcases hAddr with ⟨rfl, rfl⟩
                        exact ⟨[.int .w64 (ctx.envCtx.symAddr symId), .int .w64 (rb.readReg64 .rsp + rb.readReg64 idx), .int .w64 (rb.readReg64 .rsp)], rfl,
                          by simp [hbEq, beq_iff_eq.mp hS0, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVI, evalCorePureOp, evalBinOp, argAt, Val.asInt, hSym, ← hRspEq, BitVec.shiftLeft_zero]⟩
                      | false =>
                        simp only [hS0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAddr; rcases hAddr with ⟨rfl, rfl⟩
                        exact ⟨[.int .w64 (ctx.envCtx.symAddr symId), .int .w64 (rb.readReg64 .rsp + (rb.readReg64 idx <<< sc.shift)), .int .w64 (rb.readReg64 idx <<< sc.shift), .int .w64 (BitVec.ofNat 64 sc.shift), .int .w64 (rb.readReg64 .rsp)], rfl,
                          by simp [hbEq, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, hVI, evalCorePureOp, hScMod, hSym, evalBinOp, argAt, Val.asInt, ← hRspEq]⟩

/-- Generic memory-load lifting rule allowing arbitrary `undefGpr`/`undefFlags` and arbitrary
    address-computation prefix (`memAddrOps` or `memAddrSymOps`). -/
public theorem cert_l1_mem_load_undef (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {m mNext : SymLocs}
    {guard : X86Regs → List Val → Prop}
    {aOps tail : List Op} {mw : MemW} {inst : X86.Instr}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hBody : ∀ (rb : X86Regs) (env : List Val) (k : List Val → X86.SepProp),
      guard rb env → x86EnvAgrees m.toMap env rb →
      ∃ (eff : BitVec 64) (xs : List Val),
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (aOps ++ (.load mw 0 :: tail)) env k =
          wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.load mw 0 :: tail)
            (.int .w64 eff :: (xs ++ env)) k ∧
        (∀ (memBs : List (BitVec 8)), memBs.length = mw.bytes →
          ∃ (rb' : X86Regs) (ug : BitVec 16) (uf : X86.RFlagsMask),
            (∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
              s.mem.canRead eff mw.bytes = true →
              (∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (eff + BitVec.ofNat 64 i) = memBs[i]'hi) →
              (let res := X86.execInstPure inst bs.length s
               res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧
               X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
               res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧
               res.undefGpr = ug ∧ res.undefFlags = uf)) ∧
            (∀ rbF : X86Regs, X86Regs.agreeExcept ug uf rb' rbF →
              ∃ env' : List Val,
                (wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tail
                  (Val.decodeLE mw memBs :: .int .w64 eff :: (xs ++ env)) k ⊢ k env') ∧
                x86EnvAgrees mNext.toMap env' rbF)))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap
      (aOps ++ (.load mw 0 :: tail)) := by
  intro rb env k hG
  refine l1_start fun hag => ?_
  obtain ⟨eff, xs, hWpAddr, hMem⟩ := hBody rb env k hG hag
  rw [hWpAddr, wpOps]
  let rest : List (BitVec 8) → X86.SepProp := fun memBs =>
    wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tail
      (Val.decodeLE mw memBs :: .int .w64 eff :: (xs ++ env)) k
  have hStepPts : ∀ (dq : Dfrac) (memBs : List (BitVec 8)), memBs.length = mw.bytes →
      X86.Reaches ctx.runCfg pc
        (X86.ptsTo eff dq memBs ∗ (X86.ptsTo eff dq memBs -∗ rest memBs) ∗
          (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm))
        (fun pc' => X86.codeAt pc bs ∗ ∃ₛ rb1 : X86Regs, ∃ₛ env1 : List Val,
          ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
          x86EnvMatch x86V4Arch ctx.lm mNext.toMap env1 rb1 ∗ k env1) := fun dq memBs hlen => by
    obtain ⟨rb', ug, uf, hev, hPost⟩ := hMem memBs hlen
    have hstep := X86.Reaches.step_mem_read (rb' := rb') (q := dq) (ug := ug) (uf := uf)
      hext hpos hle15 hdec (fun s h1 h2 h3 h4 h5 => hev s h1 h2 h3 (by rw [← hlen]; exact h4) h5) hdet hnoHi32 hnoLdmxcsr
    have hdup : X86.codeAt pc bs ⊢ (X86.codeAt pc bs ∗ X86.codeAt pc bs) :=
      X86.extract_pers (X86.Entails.refl _)
    refine X86.Reaches.conseq
      (X86.Entails.trans (Q := X86.codeAt pc bs ∗ (X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗
        X86.ptsTo eff dq memBs ∗ (X86.ptsTo eff dq memBs -∗ rest memBs))) (by sep_perm)
        (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)))
      (fun pc' => ?_)
      (X86.Reaches.frame (X86.codeAt pc bs ∗ x86V4Arch.ditInv ctx.lm ∗
        (X86.ptsTo eff dq memBs -∗ rest memBs)) hstep)
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.pure_sepConj_elim_left fun hpc' => hpc' ▸ ?_)
    refine X86.Entails.trans
      (by sep_perm : _ ⊢
        ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
         (X86.codeAt pc bs ∗ x86V4Arch.ditInv ctx.lm ∗
          (X86.ptsTo eff dq memBs ∗ (X86.ptsTo eff dq memBs -∗ rest memBs))))) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _))
      (X86.sepExists_elim fun rbFinal => ?_)
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.pure_sepConj_elim_left fun hAg => ?_)
    obtain ⟨env', hRest, hAg'⟩ := hPost rbFinal hAg
    refine X86.Entails.trans
      (by sep_perm : _ ⊢
        ((X86.codeAt pc bs ∗ X86.regsOwn rbFinal ∗ x86V4Arch.ditInv ctx.lm) ∗
         (X86.ptsTo eff dq memBs ∗ (X86.ptsTo eff dq memBs -∗ rest memBs)))) ?_
    refine X86.Entails.trans
      (X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepImp_mp_symm _ _) hRest)) ?_
    refine X86.Entails.trans (by sep_perm) (X86.sepConj_mono_right _ ?_)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbFinal)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ env')
    exact X86.pure_sepConj_intro_left rfl
      (X86.Entails.trans (by sep_perm)
        (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left hAg' X86.Entails.rfl)))
  have hWpLoad : wpOp x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.load mw 0)
      (.int .w64 eff :: (xs ++ env))
      (fun env' => wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tail env' k) ⊢
      (x86V4Arch.emitLeak ctx.lm (.memRead eff mw) ∗
        uninitBupd x86IpmLogic
          ((∃ₛ dq : Dfrac, ∃ₛ memBs : List (BitVec 8), ⌜memBs.length = mw.bytes⌝ ∗
            X86.ptsTo eff dq memBs ∗ (X86.ptsTo eff dq memBs -∗ rest memBs)) ∨ₛ
           (X86.ptsToUninit eff mw.bytes ∗
            ∀ₛ memBs : List (BitVec 8), ⌜memBs.length = mw.bytes⌝ -∗ X86.ptsTo eff .full memBs -∗ rest memBs))) := by
    dsimp only [rest]; cases hlm : ctx.lm
    · exact X86.Entails.rfl
    · simp only [wpOp, ctx.emitLeakTraced_eq hlm]
      exact X86.sepConj_mono_right _ (uninitBupd_intro x86IpmLogic _)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hWpLoad))) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _)))) ?_
  refine X86.Reaches.mono_pre (P' :=
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm) ∗
      uninitBupd x86IpmLogic
        ((∃ₛ dq : Dfrac, ∃ₛ memBs : List (BitVec 8),
          ⌜memBs.length = mw.bytes⌝ ∗ X86.ptsTo eff dq memBs ∗ (X86.ptsTo eff dq memBs -∗ rest memBs)) ∨ₛ
         (X86.ptsToUninit eff mw.bytes ∗
          ∀ₛ memBs : List (BitVec 8), ⌜memBs.length = mw.bytes⌝ -∗ X86.ptsTo eff .full memBs -∗ rest memBs))) (by sep_perm) ?_
  refine reaches_uninitBupd_elim ?_
  refine X86.Reaches.mono_pre (P' :=
      (((∃ₛ dq : Dfrac, ∃ₛ memBs : List (BitVec 8),
        ⌜memBs.length = mw.bytes⌝ ∗ X86.ptsTo eff dq memBs ∗ (X86.ptsTo eff dq memBs -∗ rest memBs)) ∨ₛ
       (X86.ptsToUninit eff mw.bytes ∗
        ∀ₛ memBs : List (BitVec 8), ⌜memBs.length = mw.bytes⌝ -∗ X86.ptsTo eff .full memBs -∗ rest memBs)) ∗
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm))) (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepOr_sepConj_left _ _ _))
    (X86.Reaches.or_left ?_ ?_)
  · refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _))
      (X86.Reaches.exists_left fun dq => ?_)
    refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _))
      (X86.Reaches.exists_left fun memBs => ?_)
    refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.pure_left fun hlen => ?_)
    exact X86.Reaches.mono_pre (by sep_perm) (hStepPts dq memBs hlen)
  · refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.ptsToUninit_to_ptsTo eff mw.bytes fun memBs hlen => ?_)
    have hElim : (∀ₛ bs' : List (BitVec 8), ⌜bs'.length = mw.bytes⌝ -∗ X86.ptsTo eff .full bs' -∗ rest bs') ⊢
        (X86.ptsTo eff .full memBs -∗ rest memBs) :=
      X86.Entails.trans (X86.sepForall_elim _ memBs)
        (X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp _).symm)
          (X86.Entails.trans (X86.sepConj_mono_right _ (X86.pure_intro hlen)) (X86.sepImp_mp _ _)))
    exact X86.Reaches.mono_pre
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hElim)) (by sep_perm))
      (hStepPts .full memBs hlen)

/-- Generic pure-instruction lifting rule allowing arbitrary `undefGpr`/`undefFlags`. -/
public theorem cert_l1_pure_undef (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {inst : X86.Instr}
    {m mNext : SymLocs} {ops : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hBody : ∀ (rb : X86Regs) (env : List Val) (k : List Val → X86.SepProp),
      x86EnvAgrees m.toMap env rb →
      ∃ (rb' : X86Regs) (ug : BitVec 16) (uf : X86.RFlagsMask),
        (∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
          (let res := X86.execInstPure inst bs.length s
           res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧
           X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
           res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧
           res.undefGpr = ug ∧ res.undefFlags = uf)) ∧
        (∀ rbF : X86Regs, X86Regs.agreeExcept ug uf rb' rbF →
          ∃ env' : List Val,
            (wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops env k ⊢ k env') ∧
            x86EnvAgrees mNext.toMap env' rbF))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap ops := by
  intro rb env k _
  refine l1_start fun hag => ?_
  obtain ⟨rb', ug, uf, hev, hPost⟩ := hBody rb env k hag
  refine reaches_lift_undef
    (X86.Reaches.step_pure (rb' := rb') (ug := ug) (uf := uf) hext hpos hle15 hdec hev hdet hnoHi32)
    (fun rbF hAg => by
      obtain ⟨env', hk, hag'⟩ := hPost rbF hAg
      exact ⟨env', hk, hag', rfl⟩)

/-- Exact evaluation of `truncGprSizeOps sz v` in `wpOps`. -/
public theorem cert_wpOps_truncGprSizeOps (ctx : X86L1Ctx x86V4Arch)
    (sz : OpSize) (v : VarId) (x64 : BitVec 64)
    {env : List Val} {rest : List Op} {k : List Val → X86.SepProp}
    (hv : envGet env v = .int .w64 x64) :
    let (ops, n, vOut) := truncGprSizeOps sz v
    ∃ xs : List Val, xs.length = n ∧
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (ops ++ rest) env k =
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (xs ++ env) k ∧
      envGet (xs ++ env) vOut = .int (opSizeW sz) (x64.truncate (opSizeW sz).bits) := by
  cases sz with
  | Q64 => exact ⟨[], rfl, rfl, by simpa [opSizeW] using hv⟩
  | D32 =>
      refine ⟨[.int .w32 (x64.truncate 32)], rfl, ?_, rfl⟩
      simp only [List.cons_append, List.nil_append, cert_wpOps_pure_cons,
        CorePureOp.isDiv, envGetList, List.map, hv,
        evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some,
        Val.asInt, ↓reduceDIte, BitVec.truncate, W.bits]
  | W16 =>
      refine ⟨[.int .w16 (x64.truncate 16)], rfl, ?_, rfl⟩
      simp only [List.cons_append, List.nil_append, cert_wpOps_pure_cons,
        CorePureOp.isDiv, envGetList, List.map, hv,
        evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some,
        Val.asInt, ↓reduceDIte, BitVec.truncate, W.bits]
  | B8 =>
      refine ⟨[.int .w8 (x64.truncate 8)], rfl, ?_, rfl⟩
      simp only [List.cons_append, List.nil_append, cert_wpOps_pure_cons,
        CorePureOp.isDiv, envGetList, List.map, hv,
        evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some,
        Val.asInt, ↓reduceDIte, BitVec.truncate, W.bits]

/-- Exact evaluation of `writeGprSizeOps sz vDstOld vRes` in `wpOps`. -/
public theorem cert_envGet_append_ge {xs env : List Val} {v : Nat} (hge : xs.length ≤ v) :
    envGet (xs ++ env) v = envGet env (v - xs.length) := by
  have h1 := envGet_append_right (vs := xs) (env := env) (v := v - xs.length)
  rwa [Nat.sub_add_cancel hge] at h1
@[expose] public def certRes64 (old64 : BitVec 64) : (sz : OpSize) → BitVec (opSizeW sz).bits → BitVec 64
  | .Q64, r => r
  | .D32, r => r.zeroExtend 64
  | .W16, r => (old64 &&& 0xFFFFFFFFFFFF0000#64) ||| r.zeroExtend 64
  | .B8,  r => (old64 &&& 0xFFFFFFFFFFFFFF00#64) ||| r.zeroExtend 64
public theorem cert_wpOps_writeGprSizeOps (ctx : X86L1Ctx x86V4Arch)
    (sz : OpSize) (vDstOld vRes : VarId) (old64 : BitVec 64) (resW : BitVec (opSizeW sz).bits)
    {env : List Val} {rest : List Op} {k : List Val → X86.SepProp}
    (hOld : envGet env vDstOld = .int .w64 old64)
    (hRes : envGet env vRes = .int (opSizeW sz) resW) :
    let (ops, n, vOut) := writeGprSizeOps sz vDstOld vRes
    ∃ xs : List Val, xs.length = n ∧
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (ops ++ rest) env k =
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (xs ++ env) k ∧
      envGet (xs ++ env) vOut = .int .w64 (certRes64 old64 sz resW) := by
  cases sz with
  | Q64 => exact ⟨[], rfl, rfl, hRes⟩
  | D32 =>
      refine ⟨[.int .w64 (resW.zeroExtend 64)], rfl, ?_, rfl⟩
      simp only [opSizeW, List.cons_append, List.nil_append, cert_wpOps_pure_cons,
        CorePureOp.isDiv, envGetList, List.map, hRes,
        evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some,
        Val.asInt, ↓reduceDIte, BitVec.zeroExtend, W.bits]
  | W16 =>
      refine ⟨[.int .w64 ((old64 &&& 0xFFFFFFFFFFFF0000#64) ||| resW.zeroExtend 64),
               .int .w64 (resW.zeroExtend 64)], rfl, ?_, rfl⟩
      simp only [opSizeW, List.cons_append, List.nil_append, cert_wpOps_pure_cons,
        CorePureOp.isDiv, envGetList, List.map,
        cert_envGet_cons_succ, cert_envGet_cons_zero, hOld, hRes,
        evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.asInt, ↓reduceDIte, BitVec.zeroExtend, W.bits]
      have hIns := cert_bvInsertBits_low16 old64 resW
      exact congrArg (fun x => wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest
        (.int .w64 x :: .int .w64 (BitVec.setWidth 64 resW) :: env) k) hIns
  | B8 =>
      refine ⟨[.int .w64 ((old64 &&& 0xFFFFFFFFFFFFFF00#64) ||| resW.zeroExtend 64),
               .int .w64 (resW.zeroExtend 64)], rfl, ?_, rfl⟩
      simp only [opSizeW, List.cons_append, List.nil_append, cert_wpOps_pure_cons,
        CorePureOp.isDiv, envGetList, List.map,
        cert_envGet_cons_succ, cert_envGet_cons_zero, hOld, hRes,
        evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.asInt, ↓reduceDIte, BitVec.zeroExtend, W.bits]
      have hIns := cert_bvInsertBits_low8 old64 resW
      exact congrArg (fun x => wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest
        (.int .w64 x :: .int .w64 (BitVec.setWidth 64 resW) :: env) k) hIns

/-- Exact evaluation of `constSizeOp sz imm` in `wpOps`. -/
public theorem cert_wpOps_constSizeOp (ctx : X86L1Ctx x86V4Arch)
    (sz : OpSize) (imm : BitVec 64) {env : List Val} {rest : List Op} {k : List Val → X86.SepProp} :
    wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (constSizeOp sz imm :: rest) env k =
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest
        (.int (opSizeW sz) (imm.truncate (opSizeW sz).bits) :: env) k := by
  cases sz <;>
    simp [constSizeOp, opSizeW, cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp]

/-- Exact width-generic equivalence between `computeAdd` and `evalAdc`/`evalAdcCarry`/`evalAdcOvf`. -/
public theorem cert_computeAdd_all (sz : OpSize) (a b : BitVec (opSizeW sz).bits)
    (cin df : Bool) :
    let w := opSizeW sz
    let resW : BitVec w.bits := evalAdc w a b cin
    let pair := X86.computeAdd sz (a.zeroExtend 64) (b.zeroExtend 64) cin df
    pair.1 = resW.zeroExtend 64 ∧
    pair.2.cf = evalAdcCarry w a b cin ∧
    pair.2.pf = (bvPopcnt (resW.truncate 8) % 2 == 0) ∧
    pair.2.zf = (resW == BitVec.ofNat w.bits 0) ∧
    pair.2.sf = evalCmpPred .slt w resW (BitVec.ofNat w.bits 0) ∧
    pair.2.of = evalAdcOvf w a b cin ∧
    pair.2.df = df := by
  have hle : (opSizeW sz).bits ≤ 64 := by cases sz <;> decide
  have hge8 : 8 ≤ (opSizeW sz).bits := by cases sz <;> decide
  have hszEq : sz.bits = (opSizeW sz).bits := by cases sz <;> rfl
  have hMask : ∀ x : BitVec (opSizeW sz).bits, x.zeroExtend 64 &&& X86.opSizeMask sz = x.zeroExtend 64 := by
    intro x
    have htr : ∀ (n : Nat) (hn : n ≤ 64) (y : BitVec n), (y.zeroExtend 64).truncate n = y := fun n hn y => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.truncate, BitVec.zeroExtend, hi, show i < 64 by omega]
    cases sz with
    | B8  => rw [X86.opSizeMask, cert_and_mask8]; exact congrArg (BitVec.zeroExtend 64) (htr 8 (by decide) x)
    | W16 => rw [X86.opSizeMask, cert_and_mask16]; exact congrArg (BitVec.zeroExtend 64) (htr 16 (by decide) x)
    | D32 => rw [X86.opSizeMask, cert_and_mask32]; exact congrArg (BitVec.zeroExtend 64) (htr 32 (by decide) x)
    | Q64 => rw [X86.opSizeMask, cert_and_mask64]
  have hResEq :
      BitVec.ofNat 64 ((a.zeroExtend 64).toNat + (b.zeroExtend 64).toNat + (if cin then 1 else 0)) &&&
        X86.opSizeMask sz = (evalAdc (opSizeW sz) a b cin).zeroExtend 64 := by
    have hAdc : evalAdc (opSizeW sz) a b cin =
        BitVec.ofNat (opSizeW sz).bits (a.toNat + b.toNat + (if cin then 1 else 0)) := by
      unfold evalAdc
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : (if cin then 1 else 0) % 2 ^ (opSizeW sz).bits = (if cin then 1 else 0) := by
        cases sz <;> cases cin <;> decide
      rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hA : (a.zeroExtend 64).toNat = a.toNat := cert_zext_toNat hle a
    have hB : (b.zeroExtend 64).toNat = b.toNat := cert_zext_toNat hle b
    rw [hAdc, hA, hB]
    cases sz with
    | B8 =>
        rw [X86.opSizeMask, cert_and_mask8]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, opSizeW, W.bits, BitVec.toNat_ofNat]
    | W16 =>
        rw [X86.opSizeMask, cert_and_mask16]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, opSizeW, W.bits, BitVec.toNat_ofNat]
    | D32 =>
        rw [X86.opSizeMask, cert_and_mask32]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, opSizeW, W.bits, BitVec.toNat_ofNat]
    | Q64 => rw [X86.opSizeMask, cert_and_mask64]; rfl
  have hOvfEq :
      (((a.zeroExtend 64).getLsbD ((opSizeW sz).bits - 1) == (b.zeroExtend 64).getLsbD ((opSizeW sz).bits - 1)) &&
       (((evalAdc (opSizeW sz) a b cin).zeroExtend 64).getLsbD ((opSizeW sz).bits - 1) !=
         (a.zeroExtend 64).getLsbD ((opSizeW sz).bits - 1))) =
      evalAdcOvf (opSizeW sz) a b cin := by
    rw [cert_zext_getLsbD_last hle a (by omega), cert_zext_getLsbD_last hle b (by omega),
      cert_zext_getLsbD_last hle _ (by omega)]
    have hOvfAux : ∀ (w : W) (x y : BitVec w.bits), 1 ≤ w.bits →
        (((x.getLsbD (w.bits - 1) == y.getLsbD (w.bits - 1)) &&
          ((evalAdc w x y cin).getLsbD (w.bits - 1) != x.getLsbD (w.bits - 1)))) =
        evalAdcOvf w x y cin := by
      intro w x y hw1
      have hmsb : ∀ {n : Nat} (z : BitVec n), z.getLsbD (n - 1) = decide (z.toInt < 0) := fun z => by
        rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_toInt]
      have hResInt : (evalAdc w x y cin).toInt =
          (x.toInt + y.toInt + (if cin then 1 else 0)).bmod (2 ^ w.bits) := by
        have hOf : evalAdc w x y cin =
            BitVec.ofInt w.bits (x.toInt + y.toInt + (if cin then 1 else 0)) := by
          unfold evalAdc; rw [BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
          cases cin <;> rfl
        rw [hOf, BitVec.toInt_ofInt]
      have hx1 := x.le_toInt; have hx2 := x.toInt_lt; have hy1 := y.le_toInt; have hy2 := y.toInt_lt
      apply Bool.eq_iff_iff.mpr
      simp only [evalAdcOvf, hmsb, hResInt, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
        decide_eq_decide, decide_eq_true_eq]
      cases w <;>
        (simp only [W.bits] at hx1 hx2 hy1 hy2 ⊢
         first
         | (rw [cert_bmod_neg_iff 7 (x.toInt + y.toInt + (if cin then 1 else 0)) (by split <;> omega) (by split <;> omega)]; split <;> omega)
         | (rw [cert_bmod_neg_iff 15 (x.toInt + y.toInt + (if cin then 1 else 0)) (by split <;> omega) (by split <;> omega)]; split <;> omega)
         | (rw [cert_bmod_neg_iff 31 (x.toInt + y.toInt + (if cin then 1 else 0)) (by split <;> omega) (by split <;> omega)]; split <;> omega)
         | (rw [cert_bmod_neg_iff 63 (x.toInt + y.toInt + (if cin then 1 else 0)) (by split <;> omega) (by split <;> omega)]; split <;> omega))
    exact hOvfAux (opSizeW sz) a b (by omega)
  dsimp only; unfold X86.computeAdd; simp only [hszEq, hMask, hResEq]
  refine ⟨trivial, ?_, ?_, ?_, ?_, hOvfEq, trivial⟩
  · simp [evalAdcCarry, cert_zext_toNat hle, Nat.shiftLeft_eq]
  · rw [cert_zext_trunc8 hge8]; exact cert_parity8_eq _
  · simp [cert_zext_eq_zero hle]
  · rw [cert_zext_getLsbD_last hle _ (by omega), cert_getLsbD_last_eq_slt]
public theorem cert_ag_gpr {ug : BitVec 16} {uf : X86.RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept ug uf rb1 rb2) (r : Reg64) (hb : ug.getLsbD r.toNat = false) :
    rb2.readReg64 r = rb1.readReg64 r := (h.1 r hb).symm
public theorem cert_ag_xmm {ug : BitVec 16} {uf : X86.RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept ug uf rb1 rb2) (x : XmmReg) :
    rb2.readXmm x = rb1.readXmm x := congrArg (fun f => f.get x) h.2.1
public theorem cert_ag_vecHi {ug : BitVec 16} {uf : X86.RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept ug uf rb1 rb2) (x : XmmReg) :
    rb2.readYmmHi x = rb1.readYmmHi x := by
  simp only [X86Regs.readYmmHi, h.2.2.2.2]
public theorem cert_ag_cf {ug : BitVec 16} {uf : X86.RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept ug uf rb1 rb2) (hb : uf.cf = false) : rb1.rflags.cf = rb2.rflags.cf := h.2.2.1.1 hb
public theorem cert_ag_pf {ug : BitVec 16} {uf : X86.RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept ug uf rb1 rb2) (hb : uf.pf = false) : rb1.rflags.pf = rb2.rflags.pf := h.2.2.1.2.1 hb
public theorem cert_ag_af {ug : BitVec 16} {uf : X86.RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept ug uf rb1 rb2) (hb : uf.af = false) : rb1.rflags.af = rb2.rflags.af := h.2.2.1.2.2.1 hb
public theorem cert_ag_zf {ug : BitVec 16} {uf : X86.RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept ug uf rb1 rb2) (hb : uf.zf = false) : rb1.rflags.zf = rb2.rflags.zf := h.2.2.1.2.2.2.1 hb
public theorem cert_ag_sf {ug : BitVec 16} {uf : X86.RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept ug uf rb1 rb2) (hb : uf.sf = false) : rb1.rflags.sf = rb2.rflags.sf := h.2.2.1.2.2.2.2.1 hb
public theorem cert_ag_of {ug : BitVec 16} {uf : X86.RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept ug uf rb1 rb2) (hb : uf.of = false) : rb1.rflags.of = rb2.rflags.of := h.2.2.1.2.2.2.2.2.1 hb
public theorem cert_ag_df {ug : BitVec 16} {uf : X86.RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept ug uf rb1 rb2) : rb1.rflags.df = rb2.rflags.df := h.2.2.1.2.2.2.2.2.2

@[simp] public theorem cert_readReg64_setRFlags (rb : X86Regs) (f : X86.RFlags) (r : Reg64) :
    (rb.setRFlags f).readReg64 r = rb.readReg64 r := rfl

@[simp] public theorem cert_readXmm_setRFlags (rb : X86Regs) (f : X86.RFlags) (x : XmmReg) :
    (rb.setRFlags f).readXmm x = rb.readXmm x := rfl

@[simp] public theorem cert_readXmm_writeReg64 (rb : X86Regs) (d : Reg64) (v : BitVec 64) (x : XmmReg) :
    (rb.writeReg64 d v).readXmm x = rb.readXmm x := rfl

@[simp] public theorem cert_readReg64_writeReg64_self (rb : X86Regs) (d : Reg64) (v : BitVec 64) :
    (rb.writeReg64 d v).readReg64 d = v := by cases d <;> rfl

@[simp] public theorem cert_rflags_setRFlags (rb : X86Regs) (f : X86.RFlags) :
    (rb.setRFlags f).rflags = f := rfl
public theorem cert_regFile_ext {r1 r2 : X86.RegFile} (h : ∀ r, r1.get r = r2.get r) : r1 = r2 := by
  cases r1; cases r2
  have h0 := h .rax; have h1 := h .rcx; have h2 := h .rdx; have h3 := h .rbx
  have h4 := h .rsp; have h5 := h .rbp; have h6 := h .rsi; have h7 := h .rdi
  have h8 := h .r8; have h9 := h .r9; have h10 := h .r10; have h11 := h .r11
  have h12 := h .r12; have h13 := h .r13; have h14 := h .r14; have h15 := h .r15
  dsimp only [X86.RegFile.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  subst_vars; rfl
public theorem cert_regFile_set_get_self (rf : X86.RegFile) (r : Reg64) : rf.set r (rf.get r) = rf := by
  cases r <;> rfl

@[simp] public theorem cert_regFile_get_set_self (rf : X86.RegFile) (r : Reg64) (v : BitVec 64) :
    (rf.set r v).get r = v := by
  cases r <;> rfl
public theorem cert_regFile_get_set_ne (rf : X86.RegFile) {r d : Reg64} (v : BitVec 64) (h : r ≠ d) :
    (rf.set d v).get r = rf.get r := by
  cases r <;> cases d <;> first | exact absurd rfl h | rfl
public theorem cert_cpu_writeReg64_readReg64 {OsExt VmExt : Type} (s : X86.CpuState OsExt VmExt) (r : Reg64) :
    s.writeReg64 r (s.readReg64 r) = s := by
  cases s; simp [X86.CpuState.writeReg64, X86.CpuState.readReg64, cert_regFile_set_get_self]
public theorem cert_readReg64_writeReg64_ne {rb : X86Regs} {r d : Reg64} {v : BitVec 64} (h : r ≠ d) :
    (rb.writeReg64 d v).readReg64 r = rb.readReg64 r := by
  cases rb; cases r <;> cases d <;> first | exact absurd rfl h | rfl
public theorem cert_readXmm_writeXmm_ne {rb : X86Regs} {x d : XmmReg} {v : BitVec 128} (h : x ≠ d) :
    (rb.writeXmm d v).readXmm x = rb.readXmm x := by
  cases rb; cases x <;> cases d <;> first | exact absurd rfl h | rfl
public theorem cert_readXmm_writeXmm_self (rb : X86Regs) (d : XmmReg) (v : BitVec 128) :
    (rb.writeXmm d v).readXmm d = v := by
  cases rb; cases d <;> rfl
private theorem cert_trunc_sub_8 (u v : BitVec 64) : (u - v).truncate 8 = u.truncate 8 - v.truncate 8 := by
  have hu := u.isLt; have hv := v.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 64)]
  omega
private theorem cert_trunc_sub_16 (u v : BitVec 64) : (u - v).truncate 16 = u.truncate 16 - v.truncate 16 := by
  have hu := u.isLt; have hv := v.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 64)]
  omega
private theorem cert_trunc_sub_32 (u v : BitVec 64) : (u - v).truncate 32 = u.truncate 32 - v.truncate 32 := by
  have hu := u.isLt; have hv := v.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
  omega

/-- Exact width-generic equivalence between `computeSub` and `evalSbb`/`evalSbbBorrow`/`evalSbbOvf`. -/
public theorem cert_computeSub_all (sz : OpSize) (a b : BitVec (opSizeW sz).bits)
    (bin df : Bool) :
    let w := opSizeW sz
    let resW : BitVec w.bits := evalSbb w a b bin
    let pair := X86.computeSub sz (a.zeroExtend 64) (b.zeroExtend 64) bin df
    pair.1 = resW.zeroExtend 64 ∧
    pair.2.cf = evalSbbBorrow w a b bin ∧
    pair.2.pf = (bvPopcnt (resW.truncate 8) % 2 == 0) ∧
    pair.2.zf = (resW == BitVec.ofNat w.bits 0) ∧
    pair.2.sf = evalCmpPred .slt w resW (BitVec.ofNat w.bits 0) ∧
    pair.2.of = evalSbbOvf w a b bin ∧
    pair.2.df = df := by
  have hle : (opSizeW sz).bits ≤ 64 := by cases sz <;> decide
  have hge8 : 8 ≤ (opSizeW sz).bits := by cases sz <;> decide
  have hszEq : sz.bits = (opSizeW sz).bits := by cases sz <;> rfl
  have hMask : ∀ x : BitVec (opSizeW sz).bits, x.zeroExtend 64 &&& X86.opSizeMask sz = x.zeroExtend 64 := by
    intro x
    have htr : ∀ (n : Nat) (hn : n ≤ 64) (y : BitVec n), (y.zeroExtend 64).truncate n = y := fun n hn y => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.truncate, BitVec.zeroExtend, hi, show i < 64 by omega]
    cases sz with
    | B8  => rw [X86.opSizeMask, cert_and_mask8]; exact congrArg (BitVec.zeroExtend 64) (htr 8 (by decide) x)
    | W16 => rw [X86.opSizeMask, cert_and_mask16]; exact congrArg (BitVec.zeroExtend 64) (htr 16 (by decide) x)
    | D32 => rw [X86.opSizeMask, cert_and_mask32]; exact congrArg (BitVec.zeroExtend 64) (htr 32 (by decide) x)
    | Q64 => rw [X86.opSizeMask, cert_and_mask64]
  have hResEq :
      (a.zeroExtend 64 - b.zeroExtend 64 - (if bin then 1#64 else 0#64)) &&& X86.opSizeMask sz =
        (evalSbb (opSizeW sz) a b bin).zeroExtend 64 := by
    have hTrunc : ∀ (x : BitVec 64) (y : BitVec (opSizeW sz).bits),
        x.truncate (opSizeW sz).bits = y →
        x &&& X86.opSizeMask sz = y.zeroExtend 64 := by
      intro x y hxy
      cases sz with
      | B8  => rw [X86.opSizeMask, cert_and_mask8]; exact congrArg (BitVec.zeroExtend 64) hxy
      | W16 => rw [X86.opSizeMask, cert_and_mask16]; exact congrArg (BitVec.zeroExtend 64) hxy
      | D32 => rw [X86.opSizeMask, cert_and_mask32]; exact congrArg (BitVec.zeroExtend 64) hxy
      | Q64 => rw [X86.opSizeMask, cert_and_mask64]; exact hxy
    apply hTrunc
    unfold evalSbb
    have hSubT : ∀ (u v : BitVec 64),
        (u - v).truncate (opSizeW sz).bits = u.truncate (opSizeW sz).bits - v.truncate (opSizeW sz).bits := fun u v => by
      cases sz with
      | B8  => exact cert_trunc_sub_8 u v
      | W16 => exact cert_trunc_sub_16 u v
      | D32 => exact cert_trunc_sub_32 u v
      | Q64 => rfl
    rw [hSubT, hSubT]
    have hTA : (a.zeroExtend 64).truncate (opSizeW sz).bits = a := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.truncate, BitVec.zeroExtend, hi, show i < 64 by omega]
    have hTB : (b.zeroExtend 64).truncate (opSizeW sz).bits = b := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.truncate, BitVec.zeroExtend, hi, show i < 64 by omega]
    rw [hTA, hTB]
    cases sz <;> cases bin <;> rfl
  have hOvfEq :
      (((a.zeroExtend 64).getLsbD ((opSizeW sz).bits - 1) != (b.zeroExtend 64).getLsbD ((opSizeW sz).bits - 1)) &&
       (((evalSbb (opSizeW sz) a b bin).zeroExtend 64).getLsbD ((opSizeW sz).bits - 1) !=
         (a.zeroExtend 64).getLsbD ((opSizeW sz).bits - 1))) =
      evalSbbOvf (opSizeW sz) a b bin := by
    rw [cert_zext_getLsbD_last hle a (by omega), cert_zext_getLsbD_last hle b (by omega),
      cert_zext_getLsbD_last hle _ (by omega)]
    have hOvfAux : ∀ (w : W) (x y : BitVec w.bits), 1 ≤ w.bits →
        (((x.getLsbD (w.bits - 1) != y.getLsbD (w.bits - 1)) &&
          ((evalSbb w x y bin).getLsbD (w.bits - 1) != x.getLsbD (w.bits - 1)))) =
        evalSbbOvf w x y bin := by
      intro w x y hw1
      have hmsb : ∀ {n : Nat} (z : BitVec n), z.getLsbD (n - 1) = decide (z.toInt < 0) := fun z => by
        rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_toInt]
      have hOfIntSub : ∀ (n : Nat) (u v : Int), BitVec.ofInt n (u - v) = BitVec.ofInt n u - BitVec.ofInt n v := by
        intro n u v; rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
      have hResInt : (evalSbb w x y bin).toInt =
          (x.toInt - y.toInt - (if bin then 1 else 0)).bmod (2 ^ w.bits) := by
        have hOf : evalSbb w x y bin =
            BitVec.ofInt w.bits (x.toInt - y.toInt - (if bin then 1 else 0)) := by
          unfold evalSbb; rw [hOfIntSub, hOfIntSub, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
          cases bin <;> rfl
        rw [hOf, BitVec.toInt_ofInt]
      have hx1 := x.le_toInt; have hx2 := x.toInt_lt; have hy1 := y.le_toInt; have hy2 := y.toInt_lt
      apply Bool.eq_iff_iff.mpr
      simp only [evalSbbOvf, hmsb, hResInt, Bool.and_eq_true, bne_iff_ne, ne_eq,
        decide_eq_decide, decide_eq_true_eq]
      cases w <;>
        (simp only [W.bits] at hx1 hx2 hy1 hy2 ⊢
         first
         | (rw [cert_bmod_neg_iff 7 (x.toInt - y.toInt - (if bin then 1 else 0)) (by split <;> omega) (by split <;> omega)]; split <;> omega)
         | (rw [cert_bmod_neg_iff 15 (x.toInt - y.toInt - (if bin then 1 else 0)) (by split <;> omega) (by split <;> omega)]; split <;> omega)
         | (rw [cert_bmod_neg_iff 31 (x.toInt - y.toInt - (if bin then 1 else 0)) (by split <;> omega) (by split <;> omega)]; split <;> omega)
         | (rw [cert_bmod_neg_iff 63 (x.toInt - y.toInt - (if bin then 1 else 0)) (by split <;> omega) (by split <;> omega)]; split <;> omega))
    exact hOvfAux (opSizeW sz) a b (by omega)
  dsimp only; unfold X86.computeSub; simp only [hszEq, hMask, hResEq]
  refine ⟨trivial, ?_, ?_, ?_, ?_, hOvfEq, trivial⟩
  · simp [evalSbbBorrow, cert_zext_toNat hle]
  · rw [cert_zext_trunc8 hge8]; exact cert_parity8_eq _
  · simp [cert_zext_eq_zero hle]
  · rw [cert_zext_getLsbD_last hle _ (by omega), cert_getLsbD_last_eq_slt]

/-- Exact width-generic equivalence for `computeLogicFlags`. -/
public theorem cert_computeLogic_all (sz : OpSize) (r : BitVec (opSizeW sz).bits) (df : Bool) :
    let w := opSizeW sz
    let pair := X86.computeLogicFlags sz (r.zeroExtend 64) df
    pair.1.cf = false ∧
    pair.1.pf = (bvPopcnt (r.truncate 8) % 2 == 0) ∧
    pair.1.zf = (r == BitVec.ofNat w.bits 0) ∧
    pair.1.sf = evalCmpPred .slt w r (BitVec.ofNat w.bits 0) ∧
    pair.1.of = false ∧
    pair.1.df = df ∧
    pair.2 = { af := true } := by
  have hle : (opSizeW sz).bits ≤ 64 := by cases sz <;> decide
  have hge8 : 8 ≤ (opSizeW sz).bits := by cases sz <;> decide
  have hszEq : sz.bits = (opSizeW sz).bits := by cases sz <;> rfl
  have hMask : r.zeroExtend 64 &&& X86.opSizeMask sz = r.zeroExtend 64 := by
    have htr : ∀ (n : Nat) (hn : n ≤ 64) (y : BitVec n), (y.zeroExtend 64).truncate n = y := fun n hn y => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.truncate, BitVec.zeroExtend, hi, show i < 64 by omega]
    cases sz with
    | B8  => rw [X86.opSizeMask, cert_and_mask8]; exact congrArg (BitVec.zeroExtend 64) (htr 8 (by decide) r)
    | W16 => rw [X86.opSizeMask, cert_and_mask16]; exact congrArg (BitVec.zeroExtend 64) (htr 16 (by decide) r)
    | D32 => rw [X86.opSizeMask, cert_and_mask32]; exact congrArg (BitVec.zeroExtend 64) (htr 32 (by decide) r)
    | Q64 => rw [X86.opSizeMask, cert_and_mask64]
  dsimp only [X86.computeLogicFlags]; rw [hMask, hszEq]
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · rw [cert_zext_trunc8 hge8]; exact cert_parity8_eq _
  · exact cert_zext_eq_zero hle r
  · rw [cert_zext_getLsbD_last hle r (by omega), cert_getLsbD_last_eq_slt]

@[simp, expose] public def certAluResW (op : X86.AluOp) (w : W) (a b : BitVec w.bits) (cin : Bool) : BitVec w.bits :=
  match op with
  | .add => a + b
  | .adc => evalAdc w a b cin
  | .sub | .cmp => a - b
  | .sbb => evalSbb w a b cin
  | .and => a &&& b
  | .or  => a ||| b
  | .xor => a ^^^ b

@[simp, expose] public def certAluCfOut (op : X86.AluOp) (w : W) (a b : BitVec w.bits) (cin : Bool) : Bool :=
  match op with
  | .add => evalOvfPred .addU w a b
  | .adc => evalAdcCarry w a b cin
  | .sub | .cmp => evalOvfPred .subU w a b
  | .sbb => evalSbbBorrow w a b cin
  | .and | .or | .xor => false

@[simp, expose] public def certAluOfOut (op : X86.AluOp) (w : W) (a b : BitVec w.bits) (cin : Bool) : Bool :=
  match op with
  | .add => evalOvfPred .addS w a b
  | .adc => evalAdcOvf w a b cin
  | .sub | .cmp => evalOvfPred .subS w a b
  | .sbb => evalSbbOvf w a b cin
  | .and | .or | .xor => false

/-- Exact evaluation of `aluCoreOps` in `wpOps`, returning the resulting value and all 5 flags. -/
public theorem cert_wpOps_aluCoreOps (ctx : X86L1Ctx x86V4Arch)
    {op : X86.AluOp} {sz : OpSize} {va vb : VarId} {vCf? : Option VarId}
    {cOps rest : List Op} {nC vRes vCf vPf vZf vSf vOf : Nat}
    {env : List Val} {k : List Val → X86.SepProp}
    {a b : BitVec (opSizeW sz).bits} {cin : Bool}
    (hCore : aluCoreOps op (opSizeW sz) va vb vCf? = some (cOps, nC, vRes, vCf, vPf, vZf, vSf, vOf))
    (hA : envGet env va = .int (opSizeW sz) a)
    (hB : envGet env vb = .int (opSizeW sz) b)
    (hCf : ∀ v, vCf? = some v → envGet env v = .bool cin) :
    let w := opSizeW sz
    let resW : BitVec w.bits := certAluResW op w a b cin
    let cfOut : Bool := certAluCfOut op w a b cin
    let ofOut : Bool := certAluOfOut op w a b cin
    ∃ xs : List Val, xs.length = nC ∧
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (cOps ++ rest) env k =
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (xs ++ env) k ∧
      envGet (xs ++ env) vRes = .int w resW ∧
      envGet (xs ++ env) vCf = .bool cfOut ∧
      envGet (xs ++ env) vPf = .bool (bvPopcnt (resW.truncate 8) % 2 == 0) ∧
      envGet (xs ++ env) vZf = .bool (resW == BitVec.ofNat w.bits 0) ∧
      envGet (xs ++ env) vSf = .bool (evalCmpPred .slt w resW (BitVec.ofNat w.bits 0)) ∧
      envGet (xs ++ env) vOf = .bool ofOut := by
  intro w resW cfOut ofOut; unfold aluCoreOps at hCore
  have hAddAdd : (X86.AluOp.add == X86.AluOp.add) = true := rfl
  have hSubAdd : (X86.AluOp.sub == X86.AluOp.add) = false := rfl
  have hCmpAdd : (X86.AluOp.cmp == X86.AluOp.add) = false := rfl
  have hAdcSbb : (X86.AluOp.adc == X86.AluOp.sbb) = false := rfl
  have hSbbSbb : (X86.AluOp.sbb == X86.AluOp.sbb) = true := rfl
  cases op with
  | add | sub | cmp =>
      dsimp only at hCore
      cases sz with
      | B8 =>
          simp only [opSizeW, hAddAdd, hSubAdd, hCmpAdd, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at hCore
          rcases hCore with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          refine ⟨[.bool (bvPopcnt (resW.truncate 8) % 2 == 0), .bool ofOut, .bool cfOut, .bool (evalCmpPred .slt w resW (BitVec.ofNat w.bits 0)), .bool (resW == BitVec.ofNat w.bits 0), .int w (BitVec.ofNat w.bits 0), .int w resW], rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
          simp only [w, resW, cfOut, ofOut, certAluResW, certAluCfOut, certAluOfOut, opSizeW, List.cons_append, List.nil_append, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, cert_envGet_cons_succ, cert_envGet_cons_zero, hA, hB, evalCorePureOp, evalBinOp, evalCmpPred, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, BitVec.truncate, W.bits]; rfl
      | W16 | D32 | Q64 =>
          simp only [opSizeW, hAddAdd, hSubAdd, hCmpAdd, reduceCtorEq, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at hCore
          rcases hCore with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          refine ⟨[.bool (bvPopcnt (resW.truncate 8) % 2 == 0), .int .w8 (resW.truncate 8), .bool ofOut, .bool cfOut, .bool (evalCmpPred .slt w resW (BitVec.ofNat w.bits 0)), .bool (resW == BitVec.ofNat w.bits 0), .int w (BitVec.ofNat w.bits 0), .int w resW], rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
          simp only [w, resW, cfOut, ofOut, certAluResW, certAluCfOut, certAluOfOut, opSizeW, List.cons_append, List.nil_append, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, cert_envGet_cons_succ, cert_envGet_cons_zero, hA, hB, evalCorePureOp, evalBinOp, evalCmpPred, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, BitVec.truncate, W.bits]; rfl
  | and | or | xor =>
      dsimp only at hCore
      cases sz with
      | B8 =>
          simp only [opSizeW, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCore
          rcases hCore with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          refine ⟨[.bool (bvPopcnt (resW.truncate 8) % 2 == 0), .bool false, .bool (evalCmpPred .slt w resW (BitVec.ofNat w.bits 0)), .bool (resW == BitVec.ofNat w.bits 0), .int w (BitVec.ofNat w.bits 0), .int w resW], rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
          simp only [w, resW, certAluResW, opSizeW, List.cons_append, List.nil_append, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, cert_envGet_cons_succ, cert_envGet_cons_zero, hA, hB, evalCorePureOp, evalBinOp, evalCmpPred, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, BitVec.truncate, W.bits]; rfl
      | W16 | D32 | Q64 =>
          simp only [opSizeW, reduceCtorEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hCore
          rcases hCore with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          refine ⟨[.bool (bvPopcnt (resW.truncate 8) % 2 == 0), .int .w8 (resW.truncate 8), .bool false, .bool (evalCmpPred .slt w resW (BitVec.ofNat w.bits 0)), .bool (resW == BitVec.ofNat w.bits 0), .int w (BitVec.ofNat w.bits 0), .int w resW], rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
          simp only [w, resW, certAluResW, opSizeW, List.cons_append, List.nil_append, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, cert_envGet_cons_succ, cert_envGet_cons_zero, hA, hB, evalCorePureOp, evalBinOp, evalCmpPred, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, BitVec.truncate, W.bits]; rfl
  | adc | sbb =>
      dsimp only at hCore
      cases vCf? with
      | none => simp at hCore
      | some vCfIn =>
          have hCfVal := hCf vCfIn rfl
          cases sz with
          | B8 =>
              simp only [opSizeW, hAdcSbb, hSbbSbb, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at hCore
              rcases hCore with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              refine ⟨[.bool (bvPopcnt (resW.truncate 8) % 2 == 0), .bool (evalCmpPred .slt w resW (BitVec.ofNat w.bits 0)), .bool (resW == BitVec.ofNat w.bits 0), .int w (BitVec.ofNat w.bits 0), .bool ofOut, .bool cfOut, .int w resW], rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
              simp only [w, resW, cfOut, ofOut, certAluResW, certAluCfOut, certAluOfOut, opSizeW, List.cons_append, List.nil_append, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, cert_envGet_cons_succ, cert_envGet_cons_zero, hA, hB, hCfVal, evalCorePureOp, evalCmpPred, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, Val.asBool, ↓reduceDIte, BitVec.truncate, W.bits]; rfl
          | W16 | D32 | Q64 =>
              simp only [opSizeW, hAdcSbb, hSbbSbb, reduceCtorEq, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at hCore
              rcases hCore with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              refine ⟨[.bool (bvPopcnt (resW.truncate 8) % 2 == 0), .int .w8 (resW.truncate 8), .bool (evalCmpPred .slt w resW (BitVec.ofNat w.bits 0)), .bool (resW == BitVec.ofNat w.bits 0), .int w (BitVec.ofNat w.bits 0), .bool ofOut, .bool cfOut, .int w resW], rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
              simp only [w, resW, cfOut, ofOut, certAluResW, certAluCfOut, certAluOfOut, opSizeW, List.cons_append, List.nil_append, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, cert_envGet_cons_succ, cert_envGet_cons_zero, hA, hB, hCfVal, evalCorePureOp, evalCmpPred, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, Val.asBool, ↓reduceDIte, BitVec.truncate, W.bits]; rfl

/-- Helper: `evalAdc`/`evalAdcCarry`/`evalAdcOvf` at `cin = false` equals `add`/`addU`/`addS`. -/
public theorem cert_evalAdc_false (w : W) (a b : BitVec w.bits) :
    evalAdc w a b false = a + b ∧
    evalAdcCarry w a b false = evalOvfPred .addU w a b ∧
    evalAdcOvf w a b false = evalOvfPred .addS w a b := by simp [evalAdc, evalAdcCarry, evalAdcOvf, evalOvfPred]

/-- Helper: `evalSbb`/`evalSbbBorrow`/`evalSbbOvf` at `bin = false` equals `sub`/`subU`/`subS`. -/
public theorem cert_evalSbb_false (w : W) (a b : BitVec w.bits) :
    evalSbb w a b false = a - b ∧
    evalSbbBorrow w a b false = evalOvfPred .subU w a b ∧
    evalSbbOvf w a b false = evalOvfPred .subS w a b := by simp [evalSbb, evalSbbBorrow, evalSbbOvf, evalOvfPred]

open Classical in
private theorem cert_toMap_killAll (m : SymLocs) (ks : List X86Loc) (l : X86Loc) :
    (m.killAll ks).toMap l = if l ∈ ks then none else m.toMap l := by
  induction ks generalizing m with
  | nil => simp [SymLocs.killAll]
  | cons k ks ih =>
      have hStep : (m.killAll (k :: ks)) = (m.kill k).killAll ks := rfl
      rw [hStep, ih (m.kill k), SymLocs.toMap_kill, List.mem_cons]
      by_cases hMem : l ∈ ks
      · simp [hMem]
      · simp only [hMem, or_false, ↓reduceIte, killLocMap]

/-- General `x86EnvAgrees` preservation theorem for `((m.shift n).killAll ks).setMany updates`. -/
public theorem cert_envAgrees_killAll_setMany {m : SymLocs} {env xs : List Val}
    {rb rbF : X86Regs} {n : Nat}
    {ks : List X86Loc} {updates : List (X86Loc × VarId)}
    (hag : x86EnvAgrees m.toMap env rb) (hlen : xs.length = n)
    (hUpd : ∀ l v, (l, v) ∈ updates → envGet (xs ++ env) v = x86LocEnv rbF l)
    (hPres : ∀ l, l ∉ updates.map Prod.fst → l ∉ ks → x86LocEnv rbF l = x86LocEnv rb l) :
    x86EnvAgrees (((m.shift n).killAll ks).setMany updates).toMap (xs ++ env) rbF := by
  intro l v hlk; rw [SymLocs.toMap_setMany] at hlk; unfold setLocsMap at hlk
  have hNotSet : ∀ (base : X86LocMap) (us : List (X86Loc × VarId)),
      l ∉ us.map Prod.fst →
      (us.foldl (fun acc p => setLocMap acc p.1 p.2) base) l = base l := by
    intro base us
    induction us generalizing base with
    | nil => intro _; rfl
    | cons p us ih =>
        intro hnot; simp only [List.map_cons, List.mem_cons, not_or] at hnot; rw [List.foldl_cons, ih _ hnot.2]
        simp [setLocMap, hnot.1]
  by_cases hMem : l ∈ updates.map Prod.fst
  · have hFind : ∀ (base : X86LocMap) (us : List (X86Loc × VarId)),
        (∀ l' v', (l', v') ∈ us → envGet (xs ++ env) v' = x86LocEnv rbF l') →
        l ∈ us.map Prod.fst →
        (us.foldl (fun acc p => setLocMap acc p.1 p.2) base) l = some v →
        envGet (xs ++ env) v = x86LocEnv rbF l := by
      intro base us
      induction us generalizing base with
      | nil => intro _ hm; simp at hm
      | cons p us ih =>
          intro hU hm hF; rw [List.foldl_cons] at hF
          by_cases hInTail : l ∈ us.map Prod.fst
          · exact ih _ (fun l' v' h => hU l' v' (List.mem_cons_of_mem _ h)) hInTail hF
          · rw [hNotSet _ us hInTail] at hF
            simp only [List.map_cons, List.mem_cons] at hm
            have heq : l = p.1 := hm.resolve_right hInTail
            subst heq; simp only [setLocMap, ↓reduceIte, Option.some.injEq] at hF; subst hF
            exact hU _ _ (List.mem_cons_self ..)
    exact hFind _ updates hUpd hMem hlk
  · rw [hNotSet _ updates hMem, cert_toMap_killAll] at hlk
    by_cases hK : l ∈ ks
    · simp [hK] at hlk
    · simp only [hK, ↓reduceIte, SymLocs.toMap_shift, shiftLocMap] at hlk
      cases h0 : m.toMap l with
      | none => rw [h0] at hlk; cases hlk
      | some v0 =>
          rw [h0] at hlk; simp only [Option.map_some, Option.some.injEq] at hlk; subst hlk
          rw [← hlen, envGet_append_right, hag _ _ h0, hPres l hMem hK]
public theorem cert_envAgrees_dst_cf_of {m : SymLocs} {env xs : List Val} {rb rbF : X86Regs}
    {dst : Reg64} {n : Nat} {vDst vCf vOf : VarId} {res64 : BitVec 64} {cfV ofV : Bool}
    (hag : x86EnvAgrees m.toMap env rb) (hlen : xs.length = n)
    (hAg : X86Regs.agreeExcept 0#16 X86.mulUndefFlags
      ((rb.writeReg64 dst res64).setRFlags { rb.rflags with cf := cfV, of := ofV }) rbF)
    (hDst : envGet (xs ++ env) vDst = .int .w64 res64)
    (hCf : envGet (xs ++ env) vCf = .bool cfV)
    (hOf : envGet (xs ++ env) vOf = .bool ofV) :
    x86EnvAgrees (((m.shift n).killAll [.flag .sf, .flag .zf, .flag .af, .flag .pf]).setMany
      [(.gpr dst, vDst), (.flag .cf, vCf), (.flag .of, vOf)]).toMap (xs ++ env) rbF := by
  refine cert_envAgrees_killAll_setMany (ks := [.flag .sf, .flag .zf, .flag .af, .flag .pf]) hag hlen ?_ ?_
  · intro l v hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hDst]; simp [x86LocEnv, cert_ag_gpr hAg dst (by simp)]
    · rw [hCf]; simp [x86LocEnv, ← cert_ag_cf hAg (by rfl)]
    · rw [hOf]; simp [x86LocEnv, ← cert_ag_of hAg (by rfl)]
  · intro l hNotU hNotK
    cases l with
    | gpr r =>
        have hNe : r ≠ dst := fun heq => hNotU (by simp [heq])
        simp [x86LocEnv, cert_ag_gpr hAg r (by simp), cert_readReg64_writeReg64_ne hNe]
    | xmm x => simp [x86LocEnv, cert_ag_xmm hAg x]
    | ymmHi x => simp only [x86LocEnv, cert_ag_vecHi hAg x]; rfl
    | flag f => cases f with
      | df => simp [x86LocEnv, ← cert_ag_df hAg]
      | cf | of => simp at hNotU
      | sf | zf | af | pf => simp at hNotK
public theorem cert_envAgrees_dst_cf_zf {m : SymLocs} {env xs : List Val} {rb rbF : X86Regs}
    {dst : Reg64} {n : Nat} {vDst vCf vZf : VarId} {res64 : BitVec 64} {cfV zfV : Bool}
    (hag : x86EnvAgrees m.toMap env rb) (hlen : xs.length = n)
    (hAg : X86Regs.agreeExcept 0#16 X86.cntUndefFlags
      ((rb.writeReg64 dst res64).setRFlags { rb.rflags with cf := cfV, zf := zfV }) rbF)
    (hDst : envGet (xs ++ env) vDst = .int .w64 res64)
    (hCf : envGet (xs ++ env) vCf = .bool cfV)
    (hZf : envGet (xs ++ env) vZf = .bool zfV) :
    x86EnvAgrees (((m.shift n).killAll [.flag .pf, .flag .af, .flag .sf, .flag .of]).setMany
      [(.gpr dst, vDst), (.flag .cf, vCf), (.flag .zf, vZf)]).toMap (xs ++ env) rbF := by
  refine cert_envAgrees_killAll_setMany (ks := [.flag .pf, .flag .af, .flag .sf, .flag .of]) hag hlen ?_ ?_
  · intro l v hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hDst]; simp [x86LocEnv, cert_ag_gpr hAg dst (by simp)]
    · rw [hCf]; simp [x86LocEnv, ← cert_ag_cf hAg (by rfl)]
    · rw [hZf]; simp [x86LocEnv, ← cert_ag_zf hAg (by rfl)]
  · intro l hNotU hNotK
    cases l with
    | gpr r =>
        have hNe : r ≠ dst := fun heq => hNotU (by simp [heq])
        simp [x86LocEnv, cert_ag_gpr hAg r (by simp), cert_readReg64_writeReg64_ne hNe]
    | xmm x => simp [x86LocEnv, cert_ag_xmm hAg x]
    | ymmHi x => simp only [x86LocEnv, cert_ag_vecHi hAg x]; rfl
    | flag f => cases f with
      | df => simp [x86LocEnv, ← cert_ag_df hAg]
      | cf | zf => simp at hNotU
      | pf | af | sf | of => simp at hNotK
public theorem cert_envAgrees_rax_rdx_cf_of {m : SymLocs} {env xs : List Val} {rb rbF : X86Regs}
    {n : Nat} {vA vD vCf vOf : VarId} {lo64 hi64 : BitVec 64} {cfV ofV : Bool}
    (hag : x86EnvAgrees m.toMap env rb) (hlen : xs.length = n)
    (hAg : X86Regs.agreeExcept 0#16 X86.mulUndefFlags
      (((rb.writeReg64 .rax lo64).writeReg64 .rdx hi64).setRFlags { rb.rflags with cf := cfV, of := ofV }) rbF)
    (hA : envGet (xs ++ env) vA = .int .w64 lo64) (hD : envGet (xs ++ env) vD = .int .w64 hi64)
    (hCf : envGet (xs ++ env) vCf = .bool cfV) (hOf : envGet (xs ++ env) vOf = .bool ofV) :
    x86EnvAgrees (((m.shift n).killAll [.flag .sf, .flag .zf, .flag .af, .flag .pf]).setMany
      [(.gpr .rax, vA), (.gpr .rdx, vD), (.flag .cf, vCf), (.flag .of, vOf)]).toMap (xs ++ env) rbF := by
  refine cert_envAgrees_killAll_setMany (ks := [.flag .sf, .flag .zf, .flag .af, .flag .pf]) hag hlen ?_ ?_
  · intro l v hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hA]; simp [x86LocEnv, cert_ag_gpr hAg .rax (by simp), cert_readReg64_writeReg64_ne (r := .rax) (d := .rdx) (by decide)]
    · rw [hD]; simp [x86LocEnv, cert_ag_gpr hAg .rdx (by simp)]
    · rw [hCf]; simp [x86LocEnv, ← cert_ag_cf hAg (by rfl)]
    · rw [hOf]; simp [x86LocEnv, ← cert_ag_of hAg (by rfl)]
  · intro l hNotU hNotK
    cases l with
    | gpr r =>
        have hNeA : r ≠ .rax := fun heq => hNotU (by simp [heq])
        have hNeD : r ≠ .rdx := fun heq => hNotU (by simp [heq])
        simp [x86LocEnv, cert_ag_gpr hAg r (by simp),
          cert_readReg64_writeReg64_ne hNeD, cert_readReg64_writeReg64_ne hNeA]
    | xmm x => simp [x86LocEnv, cert_ag_xmm hAg x]
    | ymmHi x => simp only [x86LocEnv, cert_ag_vecHi hAg x]; rfl
    | flag f => cases f with
      | df => simp [x86LocEnv, ← cert_ag_df hAg]
      | cf | of => simp at hNotU
      | sf | zf | af | pf => simp at hNotK
public theorem cert_envAgrees_rax_rdx_allFlags {m : SymLocs} {env xs : List Val} {rb rbF : X86Regs}
    {n : Nat} {vA vD : VarId} {q64 r64 : BitVec 64}
    (hag : x86EnvAgrees m.toMap env rb) (hlen : xs.length = n)
    (hAg : X86Regs.agreeExcept 0#16 X86.RFlagsMask.all
      ((rb.writeReg64 .rax q64).writeReg64 .rdx r64) rbF)
    (hA : envGet (xs ++ env) vA = .int .w64 q64) (hD : envGet (xs ++ env) vD = .int .w64 r64) :
    x86EnvAgrees (((m.shift n).killAll [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]).setMany
      [(.gpr .rax, vA), (.gpr .rdx, vD)]).toMap (xs ++ env) rbF := by
  refine cert_envAgrees_killAll_setMany
    (ks := [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]) hag hlen ?_ ?_
  · intro l v hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hA]; simp [x86LocEnv, cert_ag_gpr hAg .rax (by simp), cert_readReg64_writeReg64_ne (r := .rax) (d := .rdx) (by decide)]
    · rw [hD]; simp [x86LocEnv, cert_ag_gpr hAg .rdx (by simp)]
  · intro l hNotU hNotK
    cases l with
    | gpr r =>
        have hNeA : r ≠ .rax := fun heq => hNotU (by simp [heq])
        have hNeD : r ≠ .rdx := fun heq => hNotU (by simp [heq])
        simp [x86LocEnv, cert_ag_gpr hAg r (by simp),
          cert_readReg64_writeReg64_ne hNeD, cert_readReg64_writeReg64_ne hNeA]
    | xmm x => simp [x86LocEnv, cert_ag_xmm hAg x]
    | ymmHi x => simp only [x86LocEnv, cert_ag_vecHi hAg x]; rfl
    | flag f => cases f with
      | df => simp [x86LocEnv, ← cert_ag_df hAg, X86Regs.writeReg64]
      | cf | pf | af | zf | sf | of => simp at hNotK
public theorem cert_envAgrees_popcnt {m : SymLocs} {env xs : List Val} {rb : X86Regs}
    {dst : Reg64} {n : Nat} {vDst vZf vFalse : VarId} {cnt64 : BitVec 64} {zfV : Bool}
    (hag : x86EnvAgrees m.toMap env rb) (hlen : xs.length = n)
    (hDst : envGet (xs ++ env) vDst = .int .w64 cnt64)
    (hZf : envGet (xs ++ env) vZf = .bool zfV)
    (hF : envGet (xs ++ env) vFalse = .bool false) :
    x86EnvAgrees ((m.shift n).setMany
      [(.gpr dst, vDst), (.flag .zf, vZf), (.flag .cf, vFalse), (.flag .pf, vFalse),
       (.flag .af, vFalse), (.flag .sf, vFalse), (.flag .of, vFalse)]).toMap (xs ++ env)
      ((rb.writeReg64 dst cnt64).setRFlags
        { cf := false, pf := false, af := false, zf := zfV, sf := false, of := false, df := rb.rflags.df }) := by
  change x86EnvAgrees (((m.shift n).killAll []).setMany _).toMap _ _
  refine cert_envAgrees_killAll_setMany (ks := []) hag hlen ?_ ?_
  · intro l v hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hDst]; simp [x86LocEnv]
    · rw [hZf]; simp [x86LocEnv]
    all_goals (rw [hF]; simp [x86LocEnv])
  · intro l hNotU _
    cases l with
    | gpr r =>
        have hNe : r ≠ dst := fun heq => hNotU (by simp [heq])
        simp [x86LocEnv, cert_readReg64_writeReg64_ne hNe]
    | xmm _ | ymmHi _ => rfl
    | flag f => cases f with
      | df => simp [x86LocEnv]
      | cf | pf | af | zf | sf | of => simp at hNotU
public theorem cert_sext64_trunc32 {n : Nat} (_hn : n ≤ 32) (v : BitVec n) :
    (v.signExtend 64).truncate 32 = v.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
    hi, show i < 64 by omega, decide_true, Bool.true_and]
public theorem cert_evalAddr_of_none {OsExt VmExt : Type} (s : X86.CpuState OsExt VmExt)
    {addr : X86.MemAddr} {n : Nat}
    (hSeg : addr.seg = .none) (hRip : addr.ripRel = false) (hA32 : addr.addr32 = false) :
    X86.evalAddr s addr n =
      (match addr.base with | some r => s.readReg64 r | none => 0#64) +
      (match addr.index with | some (r, sc) => s.readReg64 r <<< sc.shift | none => 0#64) +
      addr.disp := by
  unfold X86.evalAddr X86.evalEffectiveOffset; rw [hSeg, hRip, hA32]; rfl
public theorem cert_evalOff_of_none {OsExt VmExt : Type} (s : X86.CpuState OsExt VmExt)
    {addr : X86.MemAddr} {n : Nat}
    (hRip : addr.ripRel = false) (hA32 : addr.addr32 = false) :
    X86.evalEffectiveOffset s addr n =
      (match addr.base with | some r => s.readReg64 r | none => 0#64) +
      (match addr.index with | some (r, sc) => s.readReg64 r <<< sc.shift | none => 0#64) +
      addr.disp := by
  unfold X86.evalEffectiveOffset; rw [hRip, hA32]; rfl
public theorem cert_eff_eq_of_ofState {s : X86.State} {rb : X86Regs}
    (hRb : X86Regs.ofState s = rb) (addr : X86.MemAddr) :
    (match addr.base with | some r => s.readReg64 r | none => 0#64) +
    (match addr.index with | some (r, sc) => s.readReg64 r <<< sc.shift | none => 0#64) +
    addr.disp =
    (match addr.base with | some r => rb.readReg64 r | none => 0#64) +
    (match addr.index with | some (r, sc) => rb.readReg64 r <<< sc.shift | none => 0#64) +
    addr.disp := by subst hRb; rfl

/-- Generic pure GPR-write rule with `X86L1StepSimG`. -/
public theorem cert_l1_gpr_det (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {inst : X86.Instr}
    {m : SymLocs} {dst : Reg64} {ops : List Op} {n : Nat}
    {G : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (fVal : X86Regs → BitVec 64)
    (hStep : ∀ (rb : X86Regs) (s : X86.State),
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      X86.execInstPure inst bs.length s =
        X86.EvalResult.pure ((s.writeReg64 dst (fVal rb)).setRip (pc + BitVec.ofNat 64 bs.length)))
    (hWp : ∀ (rb : X86Regs) (env : List Val) (k : List Val → X86.SepProp),
      G rb env → x86EnvAgrees m.toMap env rb →
      ∃ xs : List Val,
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops env k = k (xs ++ env) ∧
        xs.length = n ∧ envGet (xs ++ env) 0 = .int .w64 (fVal rb))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc G
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      m.toMap ((m.shift n).set (.gpr dst) 0).toMap ops := by
  intro rb env k hG
  refine l1_start fun hag => ?_
  obtain ⟨xs, hwp, hLen, hHead⟩ := hWp rb env k hG hag
  rw [hwp]
  refine reaches_lift_det
    (X86.reaches_step_pure_det (rb' := rb.writeReg64 dst (fVal rb)) hext hpos hle15 hdec
      (fun s hRun hRip hRb => by
        rw [hStep rb s hRun hRip hRb]
        exact ⟨hRun, rfl, by subst hRb; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hdet hnoHi32)
    (cert_envAgrees_gpr hag hLen hHead) rfl

/-- Generic ALU (GPR + flags, optional `af := true` undef) step rule. -/
public theorem cert_l1_alu_flags (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {inst : X86.Instr}
    {m : SymLocs} {dst : Reg64} {ops : List Op}
    {n vR vCf vPf vZf vSf vOf : Nat} {afUndef : Bool}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (fRes : X86Regs → BitVec 64 × X86.RFlags)
    (hDf : ∀ rb, (fRes rb).2.df = rb.rflags.df)
    (hStep : ∀ (rb : X86Regs) (s : X86.State),
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      X86.execInstPure inst bs.length s =
        { state := ((s.writeReg64 dst (fRes rb).1).setRFlags (fRes rb).2).setRip
            (pc + BitVec.ofNat 64 bs.length)
          undefFlags := { af := afUndef }
          undefGpr := 0#16 })
    (hWp : ∀ (rb : X86Regs) (env : List Val) (k : List Val → X86.SepProp),
      x86EnvAgrees m.toMap env rb →
      ∃ xs : List Val,
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops env k = k (xs ++ env) ∧
        xs.length = n ∧
        envGet (xs ++ env) vR = .int .w64 (fRes rb).1 ∧
        envGet (xs ++ env) vCf = .bool (fRes rb).2.cf ∧
        envGet (xs ++ env) vPf = .bool (fRes rb).2.pf ∧
        envGet (xs ++ env) vZf = .bool (fRes rb).2.zf ∧
        envGet (xs ++ env) vSf = .bool (fRes rb).2.sf ∧
        envGet (xs ++ env) vOf = .bool (fRes rb).2.of)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      m.toMap (symAluFlags m dst n vR vCf vPf vZf vSf vOf).toMap ops := by
  intro rb env k _
  refine l1_start fun hag => ?_
  obtain ⟨xs, hwp, hLen, hR, hCf, hPf, hZf, hSf, hOf⟩ := hWp rb env k hag
  rw [hwp]
  refine reaches_lift_undef
    (X86.Reaches.step_pure (rb' := (rb.writeReg64 dst (fRes rb).1).setRFlags (fRes rb).2)
      (ug := 0#16) (uf := { af := afUndef }) hext hpos hle15 hdec
      (fun s hRun hRip hRb => by
        rw [hStep rb s hRun hRip hRb]
        exact ⟨hRun, rfl, by subst hRb; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hdet hnoHi32)
    (fun rbF hAg => ⟨xs ++ env, X86.Entails.rfl,
      cert_envAgrees_alu_flags hag hLen (hDf rb) hAg hR hCf hPf hZf hSf hOf, rfl⟩)

/-- Generic flags-only `cmp` step rule. -/
public theorem cert_l1_cmp (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {inst : X86.Instr}
    {m : SymLocs} {ops : List Op} {n vCf vZf vSf vOf vPf : Nat}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (fFlags : X86Regs → X86.RFlags)
    (hDf : ∀ rb, (fFlags rb).df = rb.rflags.df)
    (hStep : ∀ (rb : X86Regs) (s : X86.State),
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      X86.execInstPure inst bs.length s =
        X86.EvalResult.pure ((s.setRFlags (fFlags rb)).setRip (pc + BitVec.ofNat 64 bs.length)))
    (hWp : ∀ (rb : X86Regs) (env : List Val) (k : List Val → X86.SepProp),
      x86EnvAgrees m.toMap env rb →
      ∃ xs : List Val,
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops env k = k (xs ++ env) ∧
        xs.length = n ∧
        envGet (xs ++ env) vCf = .bool (fFlags rb).cf ∧
        envGet (xs ++ env) vZf = .bool (fFlags rb).zf ∧
        envGet (xs ++ env) vSf = .bool (fFlags rb).sf ∧
        envGet (xs ++ env) vOf = .bool (fFlags rb).of ∧
        envGet (xs ++ env) vPf = .bool (fFlags rb).pf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap
      (((m.shift n).kill (.flag .af)).setMany
        [(.flag .cf, vCf), (.flag .zf, vZf), (.flag .sf, vSf),
         (.flag .of, vOf), (.flag .pf, vPf)]).toMap ops := by
  intro rb env k _
  refine l1_start fun hag => ?_
  obtain ⟨xs, hwp, hLen, hCf, hZf, hSf, hOf, hPf⟩ := hWp rb env k hag
  rw [hwp]
  refine reaches_lift_det
    (X86.reaches_step_pure_det (rb' := rb.setRFlags (fFlags rb)) hext hpos hle15 hdec
      (fun s hRun hRip hRb => by
        rw [hStep rb s hRun hRip hRb]
        exact ⟨hRun, rfl, by subst hRb; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hdet hnoHi32)
    (cert_envAgrees_cmp_flags hag hLen (hDf rb) hCf hZf hSf hOf hPf) rfl

/-- Generic flags-only `test` step rule (`ops` ending in `.undef .bool`). -/
public theorem cert_l1_test (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bs : List (BitVec 8)} {inst : X86.Instr}
    {m : SymLocs} {ops : List Op} {n vCf vZf vSf vOf vPf : Nat}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (fFlags : X86Regs → X86.RFlags)
    (hDf : ∀ rb, (fFlags rb).df = rb.rflags.df)
    (hStep : ∀ (rb : X86Regs) (s : X86.State),
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      X86.execInstPure inst bs.length s =
        { state := (s.setRFlags (fFlags rb)).setRip (pc + BitVec.ofNat 64 bs.length)
          undefFlags := { af := true }
          undefGpr := 0#16 })
    (hWp : ∀ (rb : X86Regs) (env : List Val) (k : List Val → X86.SepProp),
      x86EnvAgrees m.toMap env rb →
      ∃ xs : List Val,
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops env k =
          wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.undef .bool] (xs ++ env) k ∧
        xs.length = n ∧
        (∀ afVal : Bool,
          envGet (.bool afVal :: (xs ++ env)) vCf = .bool (fFlags rb).cf ∧
          envGet (.bool afVal :: (xs ++ env)) vZf = .bool (fFlags rb).zf ∧
          envGet (.bool afVal :: (xs ++ env)) vSf = .bool (fFlags rb).sf ∧
          envGet (.bool afVal :: (xs ++ env)) vOf = .bool (fFlags rb).of ∧
          envGet (.bool afVal :: (xs ++ env)) vPf = .bool (fFlags rb).pf))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap
      ((m.shift (n + 1)).setMany
        [(.flag .cf, vCf), (.flag .zf, vZf), (.flag .sf, vSf),
         (.flag .of, vOf), (.flag .pf, vPf), (.flag .af, 0)]).toMap
      ops := by
  intro rb env k _
  refine l1_start fun hag => ?_
  obtain ⟨xs, hwp, hLen, hFl⟩ := hWp rb env k hag
  rw [hwp]
  refine reaches_lift_undef
    (X86.Reaches.step_pure (rb' := rb.setRFlags (fFlags rb))
      (ug := 0#16) (uf := { af := true }) hext hpos hle15 hdec
      (fun s hRun hRip hRb => by
        rw [hStep rb s hRun hRip hRb]
        exact ⟨hRun, rfl, by subst hRb; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hdet hnoHi32)
    (fun rbF hAg => by
      obtain ⟨hCf, hZf, hSf, hOf, hPf⟩ := hFl rbF.rflags.af
      exact ⟨.bool rbF.rflags.af :: (xs ++ env),
        cert_wpOps_undef_singleton ctx .bool (xs ++ env) k (.bool rbF.rflags.af) rfl,
        cert_envAgrees_test_flags hag hLen (hDf rb) hAg hCf hZf hSf hOf hPf, rfl⟩)

public theorem cert_decodeLE_readOpSize {sz : OpSize} {memBs : List (BitVec 8)}
    (hlen : memBs.length = (opSizeMemW sz).bytes) :
    ∃ aW : BitVec (opSizeW sz).bits,
      Val.decodeLE (opSizeMemW sz) memBs = .int (opSizeW sz) aW ∧
      ∀ (mM : X86.Memory) (eff : BitVec 64), mM.canRead eff (opSizeMemW sz).bytes = true →
        (∀ i (hi : i < memBs.length), mM.read8 (eff + BitVec.ofNat 64 i) = memBs[i]'hi) →
        X86.readOpSize mM sz eff = some (aW.zeroExtend 64) := by
  cases sz with
  | B8 =>
      refine ⟨memBs.getD 0 0#8, by simp [opSizeMemW, opSizeW, Val.decodeLE], fun mM eff hCan hRead => ?_⟩
      simp [X86.readOpSize, opSizeMemW, MemW.bytes, BitVec.zeroExtend] at hCan ⊢
      simp [hCan, cert_read8_of_memBs hlen hRead]; rfl
  | W16 =>
      refine ⟨AsmCore.word16OfBytesLE memBs 0, by simp [opSizeMemW, opSizeW, Val.decodeLE], fun mM eff hCan hRead => ?_⟩
      simp [X86.readOpSize, opSizeMemW, MemW.bytes, BitVec.zeroExtend] at hCan ⊢
      simp [hCan, cert_read16_of_memBs hlen hRead]; rfl
  | D32 =>
      refine ⟨AsmCore.word32OfBytesLE memBs 0, by simp [opSizeMemW, opSizeW, Val.decodeLE], fun mM eff hCan hRead => ?_⟩
      simp [X86.readOpSize, opSizeMemW, MemW.bytes, BitVec.zeroExtend] at hCan ⊢
      simp [hCan, cert_read32_of_memBs hlen hRead]; rfl
  | Q64 =>
      refine ⟨AsmCore.word64OfBytesLE memBs 0, by simp [opSizeMemW, opSizeW, Val.decodeLE], fun mM eff hCan hRead => ?_⟩
      simp [X86.readOpSize, opSizeMemW, MemW.bytes, BitVec.zeroExtend] at hCan ⊢
      simp [hCan, cert_read64_of_memBs hlen hRead]; rfl

/-- Width-generic helper relating `rmRegOfSize?` to `readRmOperand` and `writeRmOperand`. -/
public theorem cert_rmRegOfSize_spec {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    (s : X86.CpuState OsExt VmExt) {sz : OpSize} {dst : X86.RmOperand} {d : Reg64} {n : Nat}
    (hRm : rmRegOfSize? sz dst = some d) :
    X86.readRmOperand s sz dst n = .ok (((s.readReg64 d).truncate (opSizeW sz).bits).zeroExtend 64) ∧
    (∀ resW : BitVec (opSizeW sz).bits,
      X86.writeRmOperand s sz dst (resW.zeroExtend 64) n =
        .ok (s.writeReg64 d (certRes64 (s.readReg64 d) sz resW))) := by
  cases dst with
  | mem _ => simp [rmRegOfSize?] at hRm
  | reg r =>
      cases sz with
      | B8 => dsimp [rmRegOfSize?] at hRm; cases hRm
      | W16 =>
          dsimp [rmRegOfSize?] at hRm; injection hRm with hEq; subst hEq
          constructor
          · simp [X86.readRmOperand, X86.CpuState.readRegSize, X86.CpuState.readReg16, opSizeW]; rfl
          · intro resW
            have hIns : bvInsertBits 0 16 (s.readReg64 r) (BitVec.setWidth 64 (BitVec.setWidth 16 resW)) =
                (s.readReg64 r &&& 0xFFFFFFFFFFFF0000#64) ||| BitVec.setWidth 64 resW := by
              have hSw : BitVec.setWidth 16 resW = resW := by
                apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]; rfl
              rw [hSw]
              exact cert_bvInsertBits_low16 (s.readReg64 r) resW
            simp [X86.writeRmOperand, X86.CpuState.writeRegSize, cert_writeReg16_eq, BitVec.zeroExtend, hIns, certRes64]
      | D32 =>
          dsimp [rmRegOfSize?] at hRm; injection hRm with hEq; subst hEq
          constructor
          · simp [X86.readRmOperand, X86.CpuState.readRegSize, X86.CpuState.readReg32, opSizeW]; rfl
          · intro resW
            have hSw : BitVec.setWidth 32 (BitVec.setWidth 64 resW) = resW := by
              apply BitVec.eq_of_getLsbD_eq; intro i hi
              simp [hi]; rfl
            simp [X86.writeRmOperand, X86.CpuState.writeRegSize, X86.CpuState.writeReg32,
              X86.CpuState.writeReg64, BitVec.zeroExtend, hSw, certRes64]; rfl
      | Q64 =>
          dsimp [rmRegOfSize?] at hRm; injection hRm with hEq; subst hEq
          constructor
          · simp [X86.readRmOperand, X86.CpuState.readRegSize, opSizeW]
          · intro resW
            have hSw : BitVec.setWidth 64 resW = resW := by
              apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]; rfl
            simp [X86.writeRmOperand, X86.CpuState.writeRegSize, BitVec.zeroExtend, hSw, certRes64]
  | reg8 r =>
      cases sz with
      | W16 | D32 | Q64 => dsimp [rmRegOfSize?] at hRm; cases hRm
      | B8 =>
          simp only [rmRegOfSize?] at hRm
          split at hRm
          · rename_i hLow
            have hLowF := (Bool.not_eq_true' _).mp hLow
            simp only [Option.some.injEq] at hRm; subst hRm
            constructor
            · simp [X86.readRmOperand, cert_readReg8_low s hLowF, opSizeW]
            · intro resW
              have hIns : bvInsertBits 0 8 (s.readReg64 r.toReg64) (BitVec.setWidth 64 (BitVec.setWidth 8 resW)) =
                  (s.readReg64 r.toReg64 &&& 0xFFFFFFFFFFFFFF00#64) ||| BitVec.setWidth 64 resW := by
                have hSw : BitVec.setWidth 8 resW = resW := by
                  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]; rfl
                rw [hSw]
                exact cert_bvInsertBits_low8 (s.readReg64 r.toReg64) resW
              simp [X86.writeRmOperand, cert_writeReg8_low s hLowF, BitVec.zeroExtend, hIns, certRes64]
          · cases hRm

/-- Width-generic helper for `evalAlu` register/immediate source operand evaluation in `wpOps`. -/
public theorem cert_wpOps_aluSrcNonMem (ctx : X86L1Ctx x86V4Arch)
    {m : SymLocs} {sz : OpSize} {src : X86.Operand}
    {env prefixVals : List Val} {rb : X86Regs} {shift : Nat}
    {bOps rest : List Op} {nB vb : Nat} {k : List Val → X86.SepProp}
    (hag : x86EnvAgrees m.toMap env rb) (hPreLen : prefixVals.length = shift)
    (hB : (match src with
           | .imm imm => some ([constSizeOp sz imm], 1, 0)
           | .reg s =>
               if sz == .B8 then none
               else match m.lookup (.gpr s) with
               | some vS => some (truncGprSizeOps sz (vS + shift))
               | none => none
           | .reg8 s =>
               if sz == .B8 && !s.isHigh then
                 match m.lookup (.gpr s.toReg64) with
                 | some vS => some (truncGprSizeOps .B8 (vS + shift))
                 | none => none
               else none
           | .mem _ => none) = some (bOps, nB, vb)) :
    ∃ (bW : BitVec (opSizeW sz).bits) (xs : List Val),
      xs.length = nB ∧
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (bOps ++ rest) (prefixVals ++ env) k =
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (xs ++ prefixVals ++ env) k ∧
      envGet (xs ++ prefixVals ++ env) vb = .int (opSizeW sz) bW ∧
      (∀ (s : X86.State) (n : Nat), X86Regs.ofState s = rb →
        X86.readOperand s sz src n = .ok (bW.zeroExtend 64)) := by
  cases src with
  | mem _ => simp at hB
  | imm imm =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hB
      rcases hB with ⟨rfl, rfl, rfl⟩
      refine ⟨imm.truncate (opSizeW sz).bits, [.int (opSizeW sz) (imm.truncate (opSizeW sz).bits)], rfl,
        by simpa using cert_wpOps_constSizeOp ctx sz imm, rfl, fun s n _ => ?_⟩
      cases sz <;>
        simp [X86.readOperand, X86.opSizeMask, opSizeW, cert_and_mask8, cert_and_mask16,
          cert_and_mask32, cert_and_mask64]
  | reg sReg =>
      cases hSz : sz with
      | B8 =>
          rw [hSz] at hB
          exact absurd (by simp at hB; exact hB.1) (by decide)
      | W16 | D32 | Q64 =>
          have hNeB8 : (sz == OpSize.B8) = false := by rw [hSz]; rfl
          simp only [hNeB8, Bool.false_eq_true, ↓reduceIte] at hB
          cases hLk : m.lookup (.gpr sReg) with
          | none => simp [hLk] at hB
          | some vS =>
              simp only [hLk, Option.some.injEq] at hB
              have hVS : envGet (prefixVals ++ env) (vS + shift) = .int .w64 (rb.readReg64 sReg) := by
                rw [← hPreLen, envGet_append_right]; exact hag (.gpr sReg) vS hLk
              have hT := cert_wpOps_truncGprSizeOps ctx sz (vS + shift) (rb.readReg64 sReg) (rest := rest) (k := k) hVS
              rw [hB] at hT; dsimp only at hT
              rcases hT with ⟨xs, hxs, hwp, hget⟩
              subst hSz
              refine ⟨(rb.readReg64 sReg).truncate _, xs, hxs,
                by simpa [List.append_assoc] using hwp, by simpa [List.append_assoc] using hget,
                fun s n hRb => ?_⟩
              subst hRb
              simp [X86.readOperand, X86.CpuState.readRegSize, X86.CpuState.readReg16,
                X86.CpuState.readReg32, X86.CpuState.readReg64, X86Regs.ofState, X86Regs.readReg64, opSizeW]; try rfl
  | reg8 sReg =>
      cases sz with
      | W16 | D32 | Q64 => exact absurd (by simp at hB; exact hB.1.1) (by decide)
      | B8 =>
          simp only [] at hB
          split at hB
          · rename_i hLow
            have hLowF := (Bool.not_eq_true' _).mp hLow
            cases hLk : m.lookup (.gpr sReg.toReg64) with
            | none => simp [hLk] at hB
            | some vS =>
                simp only [hLk, Option.some.injEq] at hB
                have hVS : envGet (prefixVals ++ env) (vS + shift) = .int .w64 (rb.readReg64 sReg.toReg64) := by
                  rw [← hPreLen, envGet_append_right]; exact hag (.gpr sReg.toReg64) vS hLk
                have hT := cert_wpOps_truncGprSizeOps ctx .B8 (vS + shift) (rb.readReg64 sReg.toReg64) (rest := rest) (k := k) hVS
                rw [hB] at hT; dsimp only at hT
                rcases hT with ⟨xs, hxs, hwp, hget⟩
                refine ⟨(rb.readReg64 sReg.toReg64).truncate 8, xs, hxs,
                  by simpa [List.append_assoc] using hwp, by simpa [opSizeW, W.bits, List.append_assoc] using hget,
                  fun s n hRb => ?_⟩
                subst hRb
                simp [X86.readOperand, cert_readReg8_low s hLowF, X86.CpuState.readReg64, X86Regs.ofState,
                  X86Regs.readReg64, opSizeW]
          · cases hB

/-- Helper connecting `evalAlu` core computation to `aluCoreOps` results across all ops and widths. -/
public theorem cert_zeroExtend64_eq (x : BitVec 64) : x.zeroExtend 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.zeroExtend, hi]
public theorem cert_evalAlu_core_match (op : X86.AluOp) (sz : OpSize)
    (a b : BitVec (opSizeW sz).bits) (cin df : Bool) :
    let w := opSizeW sz
    let resW : BitVec w.bits := certAluResW op w a b cin
    let cfOut : Bool := certAluCfOut op w a b cin
    let ofOut : Bool := certAluOfOut op w a b cin
    let r64 := resW.zeroExtend 64
    let (r, f, u, wb) :=
      match op with
      | .add => let (r, f) := X86.computeAdd sz (a.zeroExtend 64) (b.zeroExtend 64) false df; (r, f, X86.RFlagsMask.none, true)
      | .adc => let (r, f) := X86.computeAdd sz (a.zeroExtend 64) (b.zeroExtend 64) cin df; (r, f, X86.RFlagsMask.none, true)
      | .sub => let (r, f) := X86.computeSub sz (a.zeroExtend 64) (b.zeroExtend 64) false df; (r, f, X86.RFlagsMask.none, true)
      | .sbb => let (r, f) := X86.computeSub sz (a.zeroExtend 64) (b.zeroExtend 64) cin df; (r, f, X86.RFlagsMask.none, true)
      | .cmp => let (r, f) := X86.computeSub sz (a.zeroExtend 64) (b.zeroExtend 64) false df; (r, f, X86.RFlagsMask.none, false)
      | .and => let r := (a.zeroExtend 64 &&& b.zeroExtend 64) &&& X86.opSizeMask sz; let (f, u) := X86.computeLogicFlags sz r df; (r, f, u, true)
      | .or  => let r := (a.zeroExtend 64 ||| b.zeroExtend 64) &&& X86.opSizeMask sz; let (f, u) := X86.computeLogicFlags sz r df; (r, f, u, true)
      | .xor => let r := (a.zeroExtend 64 ^^^ b.zeroExtend 64) &&& X86.opSizeMask sz; let (f, u) := X86.computeLogicFlags sz r df; (r, f, u, true)
    r = r64 ∧ f.cf = cfOut ∧ f.pf = (bvPopcnt (resW.truncate 8) % 2 == 0) ∧
    f.zf = (resW == BitVec.ofNat w.bits 0) ∧
    f.sf = evalCmpPred .slt w resW (BitVec.ofNat w.bits 0) ∧
    f.of = ofOut ∧ f.df = df ∧
    (u = X86.RFlagsMask.none ∨ u = { af := true }) ∧ wb = (op != .cmp) := by
  have hle : (opSizeW sz).bits ≤ 64 := by cases sz <;> decide
  have hMask : ∀ x : BitVec (opSizeW sz).bits, x.zeroExtend 64 &&& X86.opSizeMask sz = x.zeroExtend 64 := by
    intro x
    have htr : ∀ (n : Nat) (hn : n ≤ 64) (y : BitVec n), (y.zeroExtend 64).truncate n = y := fun n hn y => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.truncate, BitVec.zeroExtend, hi, show i < 64 by omega]
    cases sz with
    | B8  => rw [X86.opSizeMask, cert_and_mask8]; exact congrArg (BitVec.zeroExtend 64) (htr 8 (by decide) x)
    | W16 => rw [X86.opSizeMask, cert_and_mask16]; exact congrArg (BitVec.zeroExtend 64) (htr 16 (by decide) x)
    | D32 => rw [X86.opSizeMask, cert_and_mask32]; exact congrArg (BitVec.zeroExtend 64) (htr 32 (by decide) x)
    | Q64 => rw [X86.opSizeMask, cert_and_mask64]
  cases op with
  | add =>
      rcases cert_computeAdd_all sz a b false df with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rcases cert_evalAdc_false (opSizeW sz) a b with ⟨ea, ec, eo⟩
      simp only [ea, ec, eo] at h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5, h6, h7, Or.inl rfl, rfl⟩
  | adc =>
      rcases cert_computeAdd_all sz a b cin df with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, Or.inl rfl, rfl⟩
  | sub =>
      rcases cert_computeSub_all sz a b false df with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rcases cert_evalSbb_false (opSizeW sz) a b with ⟨ea, ec, eo⟩
      simp only [ea, ec, eo] at h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5, h6, h7, Or.inl rfl, rfl⟩
  | sbb =>
      rcases cert_computeSub_all sz a b cin df with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, Or.inl rfl, rfl⟩
  | cmp =>
      rcases cert_computeSub_all sz a b false df with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rcases cert_evalSbb_false (opSizeW sz) a b with ⟨ea, ec, eo⟩
      simp only [ea, ec, eo] at h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5, h6, h7, Or.inl rfl, rfl⟩
  | and =>
      have hB : (a.zeroExtend 64 &&& b.zeroExtend 64) &&& X86.opSizeMask sz = (a &&& b).zeroExtend 64 := by
        have hEq : a.zeroExtend 64 &&& b.zeroExtend 64 = (a &&& b).zeroExtend 64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
        rw [hEq, hMask]
      dsimp only; rw [hB]
      rcases cert_computeLogic_all sz (a &&& b) df with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨rfl, h1, h2, h3, h4, h5, h6, Or.inr h7, rfl⟩
  | or =>
      have hB : (a.zeroExtend 64 ||| b.zeroExtend 64) &&& X86.opSizeMask sz = (a ||| b).zeroExtend 64 := by
        have hEq : a.zeroExtend 64 ||| b.zeroExtend 64 = (a ||| b).zeroExtend 64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or]
        rw [hEq, hMask]
      dsimp only; rw [hB]
      rcases cert_computeLogic_all sz (a ||| b) df with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨rfl, h1, h2, h3, h4, h5, h6, Or.inr h7, rfl⟩
  | xor =>
      have hB : (a.zeroExtend 64 ^^^ b.zeroExtend 64) &&& X86.opSizeMask sz = (a ^^^ b).zeroExtend 64 := by
        have hEq : a.zeroExtend 64 ^^^ b.zeroExtend 64 = (a ^^^ b).zeroExtend 64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor]
        rw [hEq, hMask]
      dsimp only; rw [hB]
      rcases cert_computeLogic_all sz (a ^^^ b) df with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨rfl, h1, h2, h3, h4, h5, h6, Or.inr h7, rfl⟩
@[expose] public def certAluQuad (op : X86.AluOp) (sz : OpSize)
    (a b : BitVec (opSizeW sz).bits) (cin df : Bool) : BitVec 64 × X86.RFlags × X86.RFlagsMask × Bool :=
  match op with
  | .add => let (r, f) := X86.computeAdd sz (a.zeroExtend 64) (b.zeroExtend 64) false df; (r, f, X86.RFlagsMask.none, true)
  | .adc => let (r, f) := X86.computeAdd sz (a.zeroExtend 64) (b.zeroExtend 64) cin df; (r, f, X86.RFlagsMask.none, true)
  | .sub => let (r, f) := X86.computeSub sz (a.zeroExtend 64) (b.zeroExtend 64) false df; (r, f, X86.RFlagsMask.none, true)
  | .sbb => let (r, f) := X86.computeSub sz (a.zeroExtend 64) (b.zeroExtend 64) cin df; (r, f, X86.RFlagsMask.none, true)
  | .cmp => let (r, f) := X86.computeSub sz (a.zeroExtend 64) (b.zeroExtend 64) false df; (r, f, X86.RFlagsMask.none, false)
  | .and => let r := (a.zeroExtend 64 &&& b.zeroExtend 64) &&& X86.opSizeMask sz; let (f, u) := X86.computeLogicFlags sz r df; (r, f, u, true)
  | .or  => let r := (a.zeroExtend 64 ||| b.zeroExtend 64) &&& X86.opSizeMask sz; let (f, u) := X86.computeLogicFlags sz r df; (r, f, u, true)
  | .xor => let r := (a.zeroExtend 64 ^^^ b.zeroExtend 64) &&& X86.opSizeMask sz; let (f, u) := X86.computeLogicFlags sz r df; (r, f, u, true)
public theorem certAluQuad_noU (op : X86.AluOp) (sz : OpSize)
    (a b : BitVec (opSizeW sz).bits) (cin df : Bool) :
    let u := (certAluQuad op sz a b cin df).2.2.1
    u.cf = false ∧ u.pf = false ∧ u.zf = false ∧ u.sf = false ∧ u.of = false := by
  cases op <;> simp [certAluQuad, X86.computeLogicFlags, X86.RFlagsMask.none]
public theorem cert_rmRegOfSize_low (sz : OpSize) (r : X86.Reg64) :
    rmRegOfSize? sz (if sz == .B8 then .reg8 (Reg8.lowOfReg64 r) else .reg r) = some r := by
  cases sz <;> (try rfl); cases r <;> rfl
public theorem cert_envAgrees_killAf_flags {m : SymLocs} {env xs : List Val} {rb rbF : X86Regs}
    {fNew : X86.RFlags} {u : X86.RFlagsMask} {n : Nat} {vCf vPf vZf vSf vOf : VarId}
    {cfB pfB zfB sfB ofB : Bool}
    (hag : x86EnvAgrees m.toMap env rb) (hlen : xs.length = n)
    (hAg : X86Regs.agreeExcept 0#16 u (rb.setRFlags fNew) rbF)
    (hNoU : u.cf = false ∧ u.pf = false ∧ u.zf = false ∧ u.sf = false ∧ u.of = false)
    (hCf : envGet (xs ++ env) vCf = .bool cfB) (hPf : envGet (xs ++ env) vPf = .bool pfB)
    (hZf : envGet (xs ++ env) vZf = .bool zfB) (hSf : envGet (xs ++ env) vSf = .bool sfB)
    (hOf : envGet (xs ++ env) vOf = .bool ofB)
    (hmCf : fNew.cf = cfB) (hmPf : fNew.pf = pfB) (hmZf : fNew.zf = zfB)
    (hmSf : fNew.sf = sfB) (hmOf : fNew.of = ofB) (hmDf : fNew.df = rb.rflags.df) :
    x86EnvAgrees (((m.shift n).killAll [.flag .af]).setMany
      [(.flag .cf, vCf), (.flag .pf, vPf), (.flag .zf, vZf), (.flag .sf, vSf), (.flag .of, vOf)]).toMap
      (xs ++ env) rbF := by
  refine cert_envAgrees_killAll_setMany (ks := [.flag .af]) hag hlen ?_ ?_
  · intro l v hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hCf]; simp [x86LocEnv, ← cert_ag_cf hAg hNoU.1, X86Regs.setRFlags, hmCf]
    · rw [hPf]; simp [x86LocEnv, ← cert_ag_pf hAg hNoU.2.1, X86Regs.setRFlags, hmPf]
    · rw [hZf]; simp [x86LocEnv, ← cert_ag_zf hAg hNoU.2.2.1, X86Regs.setRFlags, hmZf]
    · rw [hSf]; simp [x86LocEnv, ← cert_ag_sf hAg hNoU.2.2.2.1, X86Regs.setRFlags, hmSf]
    · rw [hOf]; simp [x86LocEnv, ← cert_ag_of hAg hNoU.2.2.2.2, X86Regs.setRFlags, hmOf]
  · intro l hNotU hNotK
    cases l with
    | gpr r => simp only [x86LocEnv, cert_ag_gpr hAg r (by simp)]; rfl
    | xmm x => simp only [x86LocEnv, cert_ag_xmm hAg x]; rfl
    | ymmHi x => simp only [x86LocEnv, cert_ag_vecHi hAg x]; rfl
    | flag f => cases f with
      | df => simp only [x86LocEnv, (cert_ag_df hAg).symm, X86Regs.setRFlags]; exact congrArg Val.bool hmDf
      | _ => simp at hNotU hNotK
public theorem cert_envAgrees_killAf_reg_flags {m : SymLocs} {env xs : List Val} {rb rbF : X86Regs}
    {d : X86.Reg64} {res64 : BitVec 64} {fNew : X86.RFlags} {u : X86.RFlagsMask}
    {n : Nat} {vNew vCf vPf vZf vSf vOf : VarId} {cfB pfB zfB sfB ofB : Bool}
    (hag : x86EnvAgrees m.toMap env rb) (hlen : xs.length = n)
    (hAg : X86Regs.agreeExcept 0#16 u ((rb.writeReg64 d res64).setRFlags fNew) rbF)
    (hNoU : u.cf = false ∧ u.pf = false ∧ u.zf = false ∧ u.sf = false ∧ u.of = false)
    (hReg : envGet (xs ++ env) vNew = .int .w64 res64)
    (hCf : envGet (xs ++ env) vCf = .bool cfB) (hPf : envGet (xs ++ env) vPf = .bool pfB)
    (hZf : envGet (xs ++ env) vZf = .bool zfB) (hSf : envGet (xs ++ env) vSf = .bool sfB)
    (hOf : envGet (xs ++ env) vOf = .bool ofB)
    (hmCf : fNew.cf = cfB) (hmPf : fNew.pf = pfB) (hmZf : fNew.zf = zfB)
    (hmSf : fNew.sf = sfB) (hmOf : fNew.of = ofB) (hmDf : fNew.df = rb.rflags.df) :
    x86EnvAgrees (((m.shift n).killAll [.flag .af]).setMany
      [(.gpr d, vNew), (.flag .cf, vCf), (.flag .pf, vPf), (.flag .zf, vZf), (.flag .sf, vSf), (.flag .of, vOf)]).toMap
      (xs ++ env) rbF := by
  refine cert_envAgrees_killAll_setMany (ks := [.flag .af]) hag hlen ?_ ?_
  · intro l v hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hReg]; simp [x86LocEnv, cert_ag_gpr hAg d (by simp)]
    · rw [hCf]; simp [x86LocEnv, ← cert_ag_cf hAg hNoU.1, X86Regs.setRFlags, hmCf]
    · rw [hPf]; simp [x86LocEnv, ← cert_ag_pf hAg hNoU.2.1, X86Regs.setRFlags, hmPf]
    · rw [hZf]; simp [x86LocEnv, ← cert_ag_zf hAg hNoU.2.2.1, X86Regs.setRFlags, hmZf]
    · rw [hSf]; simp [x86LocEnv, ← cert_ag_sf hAg hNoU.2.2.2.1, X86Regs.setRFlags, hmSf]
    · rw [hOf]; simp [x86LocEnv, ← cert_ag_of hAg hNoU.2.2.2.2, X86Regs.setRFlags, hmOf]
  · intro l hNotU hNotK
    cases l with
    | gpr r =>
        have hNe : r ≠ d := fun he => by subst he; simp at hNotU
        simp [x86LocEnv, cert_ag_gpr hAg r (by simp), cert_readReg64_writeReg64_ne hNe]
    | xmm x => simp only [x86LocEnv, cert_ag_xmm hAg x]; rfl
    | ymmHi x => simp only [x86LocEnv, cert_ag_vecHi hAg x]; rfl
    | flag f => cases f with
      | df => simp only [x86LocEnv, (cert_ag_df hAg).symm, X86Regs.setRFlags]; exact congrArg Val.bool hmDf
      | _ => simp at hNotU hNotK
public theorem cert_wpOps_align32_peel (ctx : X86L1Ctx x86V4Arch)
    (eff : BitVec 64) (tail : List Op) (env : List Val) (k : List Val → X86.SepProp) :
    wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      (.pure (.const .w64 31#64) [] :: .pure (.bin .and .w64) [1, 0] ::
       .pure (.const .w64 0#64) [] :: .pure (.cmp .eq .w64) [1, 0] :: .assert 0 :: tail)
      (.int .w64 eff :: env) k =
    (⌜(eff &&& 31#64 == 0#64) = true⌝ ∗
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tail
        (.bool (eff &&& 31#64 == 0#64) :: .int .w64 0#64 :: .int .w64 (eff &&& 31#64) ::
         .int .w64 31#64 :: .int .w64 eff :: env) k) := by
  simp only [evalCorePureOp, evalBinOp, evalCmpPred, envGetList, List.map_cons, List.map_nil,
    cert_envGet_cons_zero, cert_envGet_cons_succ, argAt, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Val.asInt, Val.asBool, wpOps, wpOp]
  rfl

public theorem cert_wpOps_align16_peel (ctx : X86L1Ctx x86V4Arch)
    (eff : BitVec 64) (tail : List Op) (env : List Val) (k : List Val → X86.SepProp) :
    wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      (.pure (.const .w64 15#64) [] :: .pure (.bin .and .w64) [1, 0] ::
       .pure (.const .w64 0#64) [] :: .pure (.cmp .eq .w64) [1, 0] :: .assert 0 :: tail)
      (.int .w64 eff :: env) k =
    (⌜(eff &&& 15#64 == 0#64) = true⌝ ∗
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tail
        (.bool (eff &&& 15#64 == 0#64) :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) ::
         .int .w64 15#64 :: .int .w64 eff :: env) k) := by
  simp only [evalCorePureOp, evalBinOp, evalCmpPred, envGetList, List.map_cons, List.map_nil,
    cert_envGet_cons_zero, cert_envGet_cons_succ, argAt, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Val.asInt, Val.asBool, wpOps, wpOp]
  rfl
public theorem cert_evalRmwVal_opSize_eq (op : X86.AluOp) (rop : RmwOp)
    (hR : aluOpToRmw? op = some rop) (sz : OpSize) (a b : BitVec (opSizeW sz).bits) :
    evalRmwVal rop (opSizeMemW sz) (.int (opSizeW sz) a) (.int (opSizeW sz) b) =
      .int (opSizeW sz) (certAluResW op (opSizeW sz) a b false) := by
  cases sz <;> cases op <;> simp only [aluOpToRmw?, Option.some.injEq, reduceCtorEq] at hR
  all_goals subst hR; rfl
public theorem cert_writeOpSize_eq_writeBytes_encodeLE (m : X86.Memory) (sz : OpSize)
    (addr : BitVec 64) (v : BitVec (opSizeW sz).bits)
    (hcanW : m.canWrite addr sz.bytes = true) :
    X86.writeOpSize m sz addr (v.zeroExtend 64) =
      some (m.writeBytes addr (Val.encodeLE (opSizeMemW sz) (.int (opSizeW sz) v))) := by
  cases sz with
  | B8 => exact writeOpSize_eq_writeBytes_encodeLE m .B8 addr v hcanW
  | W16 => exact writeOpSize_eq_writeBytes_encodeLE m .W16 addr v hcanW
  | D32 => exact writeOpSize_eq_writeBytes_encodeLE m .D32 addr v hcanW
  | Q64 => exact writeOpSize_eq_writeBytes_encodeLE m .Q64 addr v hcanW

public theorem cert_opSizeMask_getLsbD (sz : OpSize) (i : Nat) (hi : i < 64) :
    (X86.opSizeMask sz).getLsbD i = decide (i < (opSizeW sz).bits) := by
  have h8 : ∀ j : Fin 64, (0xFF#64 : BitVec 64).getLsbD j.val = decide (j.val < 8) := by decide
  have h16 : ∀ j : Fin 64, (0xFFFF#64 : BitVec 64).getLsbD j.val = decide (j.val < 16) := by decide
  have h32 : ∀ j : Fin 64, (0xFFFFFFFF#64 : BitVec 64).getLsbD j.val = decide (j.val < 32) := by decide
  have h64 : ∀ j : Fin 64, (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD j.val = decide (j.val < 64) := by decide
  cases sz with
  | B8 => exact h8 ⟨i, hi⟩
  | W16 => exact h16 ⟨i, hi⟩
  | D32 => exact h32 ⟨i, hi⟩
  | Q64 => exact h64 ⟨i, hi⟩
public theorem cert_getLsbD_ge {w : Nat} (x : BitVec w) (i : Nat) (h : w ≤ i) :
    x.getLsbD i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h))


public theorem callPost_agrees {calleeCc : CallConv X86Loc} {m : SymLocs} {fs : X86FrameState}
    {rb0 rb rb' : X86Regs} {env : List Val}
    (hag : x86EnvAgrees m.toMap (env ++ blockTail rb0 fs) rb)
    (hNodup : SymLocs.locsNodup calleeCc.retLocs = true)
    (hValid : SymLocs.paramLocsValid calleeCc.retLocs fs = true)
    (hRsp : rb'.readReg64 .rsp = rb0.readReg64 .rsp - BitVec.ofNat 64 fs.totalOff)
    (hDf : rb'.rflags.df = rb0.rflags.df)
    (hSavedAll : ∀ r, calleeSavedIdx? r ≠ none → rb'.readReg64 r = rb.readReg64 r)
    (hSavedUnpushed : ∀ r, calleeSavedIdx? r ≠ none → r ∉ fs.pushed → rb'.readReg64 r = rb0.readReg64 r) :
    x86EnvAgrees (callPostLocs m env.length fs calleeCc).toMap
      (((readCallConvRets calleeCc rb').reverse ++ env) ++ blockTail rb0 fs) rb' := by
  let nRet := calleeCc.retLocs.length
  let depth := env.length
  have hBase :
      x86EnvAgrees
        ((([(.rbx, 2), (.rbp, 3), (.r12, 4), (.r13, 5), (.r14, 6), (.r15, 7)] :
            List (Reg64 × Nat)).foldl
          (fun acc (r, slot) =>
            if regInList r fs.pushed then
              match m.lookup (.gpr r) with
              | some v => acc.set (.gpr r) (v + nRet)
              | none => acc
            else acc.set (.gpr r) (depth + nRet + slot))
          (((SymLocs.ofParamsAux [] []).set (.gpr .rsp) (depth + nRet)).set (.flag .df) (depth + nRet + 1)))).toMap
        (((readCallConvRets calleeCc rb').reverse ++ env) ++ blockTail rb0 fs) rb' := by
    have hLen : ((readCallConvRets calleeCc rb').reverse ++ env).length = depth + nRet := by
      simp [depth, nRet, Nat.add_comm]
    have hRetRevLen : (readCallConvRets calleeCc rb').reverse.length = nRet := by simp [nRet]
    have hFold : ∀ (saved : List (Reg64 × Nat)) (m0 : SymLocs),
        x86EnvAgrees m0.toMap (((readCallConvRets calleeCc rb').reverse ++ env) ++ blockTail rb0 fs) rb' →
        (∀ r slot, (r, slot) ∈ saved →
          calleeSavedIdx? r ≠ none ∧
          envGet (blockTail rb0 fs) slot = .int .w64 (rb0.readReg64 r)) →
        x86EnvAgrees
          (saved.foldl
            (fun acc (r, slot) =>
              if regInList r fs.pushed then
                match m.lookup (.gpr r) with
                | some v => acc.set (.gpr r) (v + nRet)
                | none => acc
              else acc.set (.gpr r) (depth + nRet + slot)) m0).toMap
          (((readCallConvRets calleeCc rb').reverse ++ env) ++ blockTail rb0 fs) rb' := by
      intro saved
      induction saved with
      | nil => intro m0 hm0 _; exact hm0
      | cons p rest ih =>
          intro m0 hm0 hS
          rcases p with ⟨r, slot⟩
          simp only [List.foldl_cons]
          refine ih _ ?_ (fun r' s' hm => hS r' s' (List.mem_cons_of_mem _ hm))
          rcases hS r slot List.mem_cons_self with ⟨hCs, hSlot⟩
          by_cases hPush : regInList r fs.pushed = true
          · simp only [hPush, ↓reduceIte]
            cases hLk : m.lookup (.gpr r) with
            | none => exact hm0
            | some v =>
                rw [SymLocs.toMap_set]
                refine x86EnvAgrees_set hm0 ?_
                rw [List.append_assoc, ← hRetRevLen, envGet_append_shift]
                have hv := x86EnvAgrees_lookup hag hLk
                simpa [x86LocEnv, hSavedAll r hCs] using hv
          · simp only [hPush, Bool.false_eq_true, ↓reduceIte, SymLocs.toMap_set]
            have hNotMem : r ∉ fs.pushed := fun hm => hPush ((regInList_iff r fs.pushed).mpr hm)
            refine x86EnvAgrees_set hm0 ?_
            rw [← hLen, envGet_append_ge, hSlot, ← hSavedUnpushed r hCs hNotMem]; rfl
    refine hFold _ _ ?_ ?_
    · rw [SymLocs.toMap_set, SymLocs.toMap_set]
      refine x86EnvAgrees_set (x86EnvAgrees_set (fun l v hl => by simp [SymLocs.toMap, SymLocs.ofParamsAux, SymLocs.lookup] at hl) ?_) ?_
      · have h0 : depth + nRet = ((readCallConvRets calleeCc rb').reverse ++ env).length + 0 := by omega
        rw [h0, envGet_append_ge]; simp [blockTail, envGet, x86LocEnv, hRsp]
      · rw [← hLen, envGet_append_ge]
        simp [blockTail, envGet, x86LocEnv, hDf]
    · intro r slot hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨by decide, rfl⟩
  have hRetFold : ∀ (pairs : List (X86Loc × Nat)) (m0 : SymLocs),
      x86EnvAgrees m0.toMap (((readCallConvRets calleeCc rb').reverse ++ env) ++ blockTail rb0 fs) rb' →
      (∀ l i, (l, i) ∈ pairs → i < nRet ∧ calleeCc.retLocs[i]? = some l) →
      x86EnvAgrees
        (pairs.foldl (fun acc (l, i) => acc.set l (nRet - 1 - i)) m0).toMap
        (((readCallConvRets calleeCc rb').reverse ++ env) ++ blockTail rb0 fs) rb' := by
    intro pairs
    induction pairs with
    | nil => intro m0 hm0 _; exact hm0
    | cons p rest ih =>
        intro m0 hm0 hP
        rcases p with ⟨l, i⟩
        simp only [List.foldl_cons]
        refine ih _ ?_ (fun l' i' hm => hP l' i' (List.mem_cons_of_mem _ hm))
        rw [SymLocs.toMap_set]
        refine x86EnvAgrees_set hm0 ?_
        rcases hP l i List.mem_cons_self with ⟨hiLt, hGet⟩
        have hlt1 : nRet - 1 - i < (readCallConvRets calleeCc rb').reverse.length := by simp [nRet]; omega
        have hlt2 : nRet - 1 - i < ((readCallConvRets calleeCc rb').reverse ++ env).length := by
          simp only [List.length_append]; omega
        rw [envGet_append_lt hlt2, envGet_append_lt hlt1]
        have hRev := List.getElem_reverse (l := readCallConvRets calleeCc rb') (i := nRet - 1 - i) hlt1
        have hiLen : i < (readCallConvRets calleeCc rb').length := by rw [readCallConvRets_length]; exact hiLt
        have hIdx : (readCallConvRets calleeCc rb').length - 1 - (nRet - 1 - i) = i := by simp [nRet]; omega
        have hEnvGet : envGet (readCallConvRets calleeCc rb').reverse (nRet - 1 - i) =
            (readCallConvRets calleeCc rb')[i] := by
          simp only [envGet, List.getD, List.getElem?_eq_getElem hlt1, Option.getD_some, hRev]
          congr 1
        rw [hEnvGet]
        have hMap : (readCallConvRets calleeCc rb')[i]? = some (x86LocEnv rb' l) := by
          simp [readCallConvRets, List.getElem?_map, hGet]
        have hEq := List.getElem?_eq_getElem hiLen
        rw [hMap] at hEq
        exact Option.some.inj hEq.symm
  have _ := hNodup; have _ := hValid
  unfold callPostLocs
  refine hRetFold _ _ hBase fun l i hMem => ?_
  have hZip := List.mem_zipIdx hMem
  rcases hZip with ⟨hGe, hLt, hGet⟩
  simp only [Nat.zero_add, Nat.sub_zero] at hLt hGet
  exact ⟨hLt, by rw [List.getElem?_eq_getElem hLt, hGet]⟩
public theorem x86CertCallConvTable_of_base {ccId : CallConvId} {cc : CallConv X86Loc}
    (h : x86CallConvTable.lookup ccId = some cc) :
    x86CertCallConvTable.lookup ccId = some cc := by
  have hlt : ccId < x86CallConvs.length := (List.getElem?_eq_some_iff.mp h).1
  have hEq : x86CertCallConvs[ccId]? = x86CallConvs[ccId]? := by
    simp only [x86CertCallConvs, List.getElem?_append_left hlt]
  simpa [CallConvTable.lookup, x86CertCallConvTable, x86CallConvTable, hEq] using h
public theorem x86CertCallConvTable_to_base {ccId : CallConvId} {cc : CallConv X86Loc}
    (hlt : ccId < 8) (h : x86CertCallConvTable.lookup ccId = some cc) :
    x86CallConvTable.lookup ccId = some cc := by
  have hlt' : ccId < x86CallConvs.length := by simpa [x86CallConvs] using hlt
  have hEq : x86CertCallConvs[ccId]? = x86CallConvs[ccId]? := by
    simp only [x86CertCallConvs, List.getElem?_append_left hlt']
  simpa [CallConvTable.lookup, x86CertCallConvTable, x86CallConvTable, hEq] using h
public theorem certCallConv_invariants {ccId : CallConvId} {cc : CallConv X86Loc}
    (h : x86CertCallConvTable.lookup ccId = some cc) :
    cc.stackAlign = 16 ∧ cc.callerReturnSlot = true ∧
    (cc.retLocs.all fun l => x86LocIdx l != x86LocIdx (.gpr .rsp)) = true ∧
    cc.preservedLocs = x86PreservedLocs ∧
    X86Loc.gpr .rsp ∉ cc.argLocs := by
  have h12 : ∀ n, n < 12 →
      match x86CertCallConvs[n]? with
      | some c =>
          c.stackAlign = 16 ∧ c.callerReturnSlot = true ∧
          (c.retLocs.all fun l => x86LocIdx l != x86LocIdx (.gpr .rsp)) = true ∧
          c.preservedLocs = x86PreservedLocs ∧
          X86Loc.gpr .rsp ∉ c.argLocs
      | none => True := by
    intro n hn
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
        exact ⟨rfl, rfl, by decide, rfl, by simp [mkX86Cc]⟩
    | _ + 12 => omega
  have hlt : ccId < 12 := by
    have hlt' : ccId < x86CertCallConvs.length := (List.getElem?_eq_some_iff.mp h).1
    rw [show x86CertCallConvs.length = 12 from rfl] at hlt'; exact hlt'
  have hRes := h12 ccId hlt
  change x86CertCallConvs[ccId]? = some cc at h
  rw [h] at hRes; exact hRes
public theorem certSysvPreserved_gprs {ccId : CallConvId} {cc : CallConv X86Loc}
    {rbBefore rbAfter : X86Regs}
    (hCc : x86CertCallConvTable.lookup ccId = some cc)
    (hPres : SysvPreserved cc rbBefore rbAfter) :
    rbAfter.readReg64 .rbx = rbBefore.readReg64 .rbx ∧
    rbAfter.readReg64 .rbp = rbBefore.readReg64 .rbp ∧
    rbAfter.readReg64 .r12 = rbBefore.readReg64 .r12 ∧
    rbAfter.readReg64 .r13 = rbBefore.readReg64 .r13 ∧
    rbAfter.readReg64 .r14 = rbBefore.readReg64 .r14 ∧
    rbAfter.readReg64 .r15 = rbBefore.readReg64 .r15 := by
  have hLocs := (certCallConv_invariants hCc).2.2.2.1
  have hMem : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
      rbAfter.readReg64 r = rbBefore.readReg64 r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have h1 := hPres.2.2 (.gpr r) (by rw [hLocs]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [x86PreservedLocs])
    simpa [x86LocEnv] using h1
  exact ⟨hMem .rbx (by simp), hMem .rbp (by simp), hMem .r12 (by simp),
    hMem .r13 (by simp), hMem .r14 (by simp), hMem .r15 (by simp)⟩
public theorem sysvPreserved_of_frame {ccId : CallConvId} {cc : CallConv X86Loc}
    {rb0 rb' : X86Regs}
    (hCc : x86CertCallConvTable.lookup ccId = some cc)
    (hRsp : rb'.readReg64 .rsp = rb0.readReg64 .rsp + 8#64)
    (hDf : rb'.rflags.df = rb0.rflags.df)
    (hSaved : ∀ r, calleeSavedIdx? r ≠ none → rb'.readReg64 r = rb0.readReg64 r) :
    SysvPreserved cc rb0 rb' := by
  refine ⟨hRsp, hDf, fun loc hmem => ?_⟩
  have hLocs := (certCallConv_invariants hCc).2.2.2.1
  rw [hLocs] at hmem; simp only [x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [x86LocEnv, hSaved .rbx (by decide)]
  · simp [x86LocEnv, hSaved .rbp (by decide)]
  · simp [x86LocEnv, hSaved .r12 (by decide)]
  · simp [x86LocEnv, hSaved .r13 (by decide)]
  · simp [x86LocEnv, hSaved .r14 (by decide)]
  · simp [x86LocEnv, hSaved .r15 (by decide)]
public theorem readCallConvRets_writeRsp {cc : CallConv X86Loc} (rb : X86Regs) (v : BitVec 64)
    (hNoRsp : (cc.retLocs.all fun l => x86LocIdx l != x86LocIdx (.gpr .rsp)) = true) :
    readCallConvRets cc (rb.writeReg64 .rsp v) = readCallConvRets cc rb := by
  unfold readCallConvRets
  apply List.map_congr_left
  intro l hl
  have hne : x86LocIdx l ≠ x86LocIdx (.gpr .rsp) := bne_iff_ne.mp (List.all_eq_true.mp hNoRsp l hl)
  exact x86LocEnv_writeReg64_ne rb (fun heq => hne (congrArg x86LocIdx heq)) v
public theorem SymLocs.lookup_filter_key (m : SymLocs) (pred : X86Loc → Bool)
    (hCong : ∀ a b, x86LocIdx a = x86LocIdx b → pred a = pred b) (l : X86Loc) :
    SymLocs.lookup (m.filter fun p => pred p.1) l = if pred l then m.lookup l else none := by
  induction m with
  | nil => simp [SymLocs.lookup]
  | cons p rest ih =>
      rcases p with ⟨l0, v0⟩
      simp only [List.filter_cons]
      by_cases hp : pred l0 = true
      · simp only [hp, ↓reduceIte, SymLocs.lookup]
        by_cases hIdx : x86LocIdx l0 = x86LocIdx l
        · have hpl : pred l = true := (hCong l0 l hIdx).symm.trans hp
          simp [hIdx, hpl]
        · simp only [beq_eq_false_iff_ne.mpr hIdx, Bool.false_eq_true, ↓reduceIte]
          exact ih
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, SymLocs.lookup]
        by_cases hIdx : x86LocIdx l0 = x86LocIdx l
        · have hpl : pred l = false := by rw [← hCong l0 l hIdx]; cases h0 : pred l0 <;> simp_all
          simp only [hpl, Bool.false_eq_true, ↓reduceIte]
          simpa [hpl] using ih
        · simp only [beq_eq_false_iff_ne.mpr hIdx, Bool.false_eq_true, ↓reduceIte]
          exact ih
public theorem SymLocs.lookup_killVar_some {m : SymLocs} {k : VarId} {l : X86Loc} {v : VarId}
    (h : (m.killVar k).lookup l = some v) :
    v ≠ k ∧ m.lookup l = some v := by
  have hF := SymLocs.lookup_filter_key m (fun x => m.lookup x != some k)
    (fun a b hab => by rw [x86LocIdx_inj hab]) l
  change SymLocs.lookup (m.filter fun p => m.lookup p.1 != some k) l = some v at h
  rw [hF] at h
  cases hPred : (m.lookup l != some k) with
  | false => simp [hPred] at h
  | true =>
      simp only [hPred, ↓reduceIte] at h
      have hne : m.lookup l ≠ some k := bne_iff_ne.mp hPred
      exact ⟨fun hv => hne (hv ▸ h), h⟩
public theorem envGet_blockTail_change {env : List Val} {rb0 : X86Regs}
    {fs fs' : X86FrameState} {v : VarId} (hne : v ≠ env.length) :
    envGet (env ++ blockTail rb0 fs') v = envGet (env ++ blockTail rb0 fs) v := by
  by_cases hv : v < env.length
  · rw [envGet_append_lt hv, envGet_append_lt hv]
  · have hge : env.length < v := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hv) hne.symm
    have hSub : v = env.length + ((v - env.length - 1) + 1) := by dsimp only [VarId] at *; omega
    rw [hSub, envGet_append_ge, envGet_append_ge]; rfl
public theorem envAgrees_push_saved {m : SymLocs} {env : List Val}
    {rb0 rb : X86Regs} {fs : X86FrameState} {r : Reg64}
    (hag : x86EnvAgrees m.toMap (env ++ blockTail rb0 fs) rb)
    (hFb0 : fs.frameBytes = 0)
    (hRspOld : rb.readReg64 .rsp = rb0.readReg64 .rsp - BitVec.ofNat 64 fs.totalOff) :
    let fs' : X86FrameState := { pushed := r :: fs.pushed, frameBytes := 0 }
    let m' : SymLocs := ((m.killVar env.length).kill (.gpr r)).set (.gpr .rsp) env.length
    x86EnvAgrees m'.toMap (env ++ blockTail rb0 fs')
      (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) := by
  intro fs' m'
  have hNewRsp : rb.readReg64 .rsp - 8#64 = rb0.readReg64 .rsp - BitVec.ofNat 64 fs'.totalOff := by
    rw [hRspOld, BitVec.sub_sub, ← BitVec.ofNat_add]
    congr 1; congr 1
    simp [fs', X86FrameState.totalOff, hFb0]; omega
  intro l v hl
  change m'.lookup l = some v at hl
  have hSet := congrFun (SymLocs.toMap_set ((m.killVar env.length).kill (.gpr r)) (.gpr .rsp) env.length) l
  simp only [SymLocs.toMap, setLocMap] at hSet; rw [hSet] at hl
  by_cases hRspL : l = .gpr .rsp
  · subst hRspL
    simp only [↓reduceIte, Option.some.injEq] at hl; subst hl
    have h0 : env.length = env.length + 0 := (Nat.add_zero _).symm
    rw [h0, envGet_append_ge]
    change Val.int .w64 (rb0.readReg64 .rsp - BitVec.ofNat 64 fs'.totalOff) =
      Val.int .w64 ((rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)).readReg64 .rsp)
    rw [← hNewRsp]; rfl
  · simp only [hRspL, ↓reduceIte] at hl
    rw [SymLocs.lookup_kill] at hl
    by_cases hRL : l = .gpr r
    · simp [hRL] at hl
    · simp only [hRL, ↓reduceIte] at hl
      rcases SymLocs.lookup_killVar_some hl with ⟨hne, hOldLk⟩
      rw [envGet_blockTail_change hne, x86LocEnv_writeReg64_ne rb hRspL]
      exact x86EnvAgrees_lookup hag hOldLk
public theorem envAgrees_pop_saved {m : SymLocs} {env : List Val}
    {rb0 rb : X86Regs} {r : Reg64} {restPushed : List Reg64} {slot : Nat}
    (hag : x86EnvAgrees m.toMap (env ++ blockTail rb0 { pushed := r :: restPushed, frameBytes := 0 }) rb)
    (hCs : calleeSavedIdx? r = some slot)
    (hRspOld : rb.readReg64 .rsp = rb0.readReg64 .rsp - BitVec.ofNat 64 (8 * (restPushed.length + 1))) :
    let fs' : X86FrameState := { pushed := restPushed, frameBytes := 0 }
    let m' : SymLocs := ((m.killVar env.length).set (.gpr r) (env.length + 2 + slot)).set (.gpr .rsp) env.length
    x86EnvAgrees m'.toMap (env ++ blockTail rb0 fs')
      ((rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).writeReg64 r (rb0.readReg64 r)) := by
  intro fs' m'
  have hNeRsp : r ≠ .rsp := by intro he; subst he; simp [calleeSavedIdx?] at hCs
  have hNewRsp : rb.readReg64 .rsp + 8#64 = rb0.readReg64 .rsp - BitVec.ofNat 64 fs'.totalOff := by
    rw [hRspOld]
    have h8 : 8 * (restPushed.length + 1) = fs'.totalOff + 8 := by simp [fs', X86FrameState.totalOff]; omega
    rw [h8, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have hSlotVal : envGet (blockTail rb0 fs') (2 + slot) = .int .w64 (rb0.readReg64 r) := by
    cases r <;> simp [calleeSavedIdx?] at hCs
    all_goals (subst hCs; rfl)
  intro l v hl
  change m'.lookup l = some v at hl
  have hSet1 := congrFun (SymLocs.toMap_set ((m.killVar env.length).set (.gpr r) (env.length + 2 + slot)) (.gpr .rsp) env.length) l
  simp only [SymLocs.toMap, setLocMap] at hSet1; rw [hSet1] at hl
  by_cases hRspL : l = .gpr .rsp
  · subst hRspL
    simp only [↓reduceIte, Option.some.injEq] at hl; subst hl
    have h0 : env.length = env.length + 0 := (Nat.add_zero _).symm
    rw [h0, envGet_append_ge]
    have h1 := x86LocEnv_writeReg64_ne (rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64))
      (r := r) (loc := .gpr .rsp) (fun he => hNeRsp (X86Loc.gpr.inj he).symm) (rb0.readReg64 r)
    rw [h1]
    change Val.int .w64 (rb0.readReg64 .rsp - BitVec.ofNat 64 fs'.totalOff) =
      Val.int .w64 ((rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).readReg64 .rsp)
    rw [← hNewRsp]; rfl
  · simp only [hRspL, ↓reduceIte] at hl
    have hSet2 := congrFun (SymLocs.toMap_set (m.killVar env.length) (.gpr r) (env.length + 2 + slot)) l
    simp only [SymLocs.toMap, setLocMap] at hSet2; rw [hSet2] at hl
    by_cases hRL : l = .gpr r
    · subst hRL
      simp only [↓reduceIte, Option.some.injEq] at hl; subst hl; rw [Nat.add_assoc, envGet_append_ge, hSlotVal]
      have hW : ((rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).writeReg64 r (rb0.readReg64 r)).readReg64 r =
          rb0.readReg64 r := by cases r <;> rfl
      simp [x86LocEnv, hW]
    · simp only [hRL, ↓reduceIte] at hl
      rcases SymLocs.lookup_killVar_some hl with ⟨hne, hOldLk⟩
      rw [envGet_blockTail_change hne,
          x86LocEnv_writeReg64_ne _ hRL, x86LocEnv_writeReg64_ne _ hRspL]
      exact x86EnvAgrees_lookup hag hOldLk
public theorem envAgrees_rsp_frame {m : SymLocs} {env : List Val}
    {rb0 rb : X86Regs} {fs fs' : X86FrameState} {newRsp : BitVec 64} {rf : X86.RFlags}
    (hag : x86EnvAgrees m.toMap (env ++ blockTail rb0 fs) rb)
    (hNewRsp : newRsp = rb0.readReg64 .rsp - BitVec.ofNat 64 fs'.totalOff)
    (hDf : rf.df = rb.rflags.df) :
    let m' : SymLocs :=
      ((m.killVar env.length).killAll
        [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]).set (.gpr .rsp) env.length
    x86EnvAgrees m'.toMap (env ++ blockTail rb0 fs')
      ((rb.writeReg64 .rsp newRsp).setRFlags rf) := by
  intro m' l v hl
  change m'.lookup l = some v at hl
  have hSet := congrFun (SymLocs.toMap_set ((m.killVar env.length).killAll
    [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]) (.gpr .rsp) env.length) l
  simp only [SymLocs.toMap, setLocMap] at hSet; rw [hSet] at hl
  by_cases hRspL : l = .gpr .rsp
  · subst hRspL
    simp only [↓reduceIte, Option.some.injEq] at hl; subst hl
    have h0 : env.length = env.length + 0 := (Nat.add_zero _).symm
    rw [h0, envGet_append_ge]
    change Val.int .w64 (rb0.readReg64 .rsp - BitVec.ofNat 64 fs'.totalOff) =
      Val.int .w64 (((rb.writeReg64 .rsp newRsp).setRFlags rf).readReg64 .rsp)
    rw [← hNewRsp]; rfl
  · simp only [hRspL, ↓reduceIte] at hl
    rw [SymLocs.lookup_killAll] at hl
    cases hAny : ([X86Loc.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of].any
        fun x => x86LocIdx x == x86LocIdx l) with
    | true => simp [hAny] at hl
    | false =>
        simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hl
        rcases SymLocs.lookup_killVar_some hl with ⟨hne, hOldLk⟩
        rw [envGet_blockTail_change hne]
        have hLocEq : x86LocEnv ((rb.writeReg64 .rsp newRsp).setRFlags rf) l = x86LocEnv rb l := by
          cases l with
          | gpr r => exact x86LocEnv_writeReg64_ne rb hRspL newRsp
          | xmm _ | ymmHi _ => rfl
          | flag f =>
              cases f with
              | df => simp [x86LocEnv, X86Regs.setRFlags, hDf]
              | cf | pf | af | zf | sf | of => simp [x86LocIdx, x86FlagIdx] at hAny
        rw [hLocEq]
        exact x86EnvAgrees_lookup hag hOldLk
public theorem wpOps_append_x86 (lm : LeakModel)
    (envCtx : ProofLib.X86.V4.X86EnvCtx) (v4Cfg : X86CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop)
    (ops1 ops2 : List Op) (env : List Val) (k : List Val → X86.SepProp) :
    wpOps x86V4Arch lm envCtx v4Cfg ab onExit (ops1 ++ ops2) env k =
    wpOps x86V4Arch lm envCtx v4Cfg ab onExit ops1 env (fun env1 => wpOps x86V4Arch lm envCtx v4Cfg ab onExit ops2 env1 k) := by
  induction ops1 generalizing env with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, wpOps]; congr 1; funext env1; exact ih env1
@[expose] public def frameRestFor (rb0 : X86Regs) (frameSize allocSz : Nat) (fs : X86FrameState) :
    X86.SepProp :=
  let rsp0 := rb0.readReg64 .rsp
  if allocSz == 0 then
    X86.ptsToUninit (rsp0 - BitVec.ofNat 64 fs.totalOff) fs.frameBytes ∗
    savedSlotsRes rb0 rsp0 fs.pushed
  else
    X86.stackBytes (rsp0 - BitVec.ofNat 64 (8 * fs.pushed.length))
      (frameSize - allocSz - 8 * fs.pushed.length) ∗
    savedSlotsRes rb0 rsp0 fs.pushed
public theorem frameResFor_eq_call {rb0 : X86Regs} {cap frameSize allocSz : Nat} {fs : X86FrameState}
    (hAllocTot : allocSz ≠ 0 → fs.totalOff = frameSize) :
    frameResFor rb0 cap frameSize allocSz fs =
      (X86.stackBytes (rb0.readReg64 .rsp - BitVec.ofNat 64 fs.totalOff) (cap - fs.totalOff) ∗
        frameRestFor rb0 frameSize allocSz fs) := by
  unfold frameResFor frameRestFor frameRes
  by_cases h0 : allocSz == 0
  · simp [h0]
  · have hne : allocSz ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
    have hEq := hAllocTot hne
    simp [h0, hEq]
public theorem frameResFor_push_step {rb0 : X86Regs} {cap frameSize allocSz : Nat}
    {fs : X86FrameState} {r : Reg64}
    (hFb0 : fs.frameBytes = 0)
    (hAllocLe : allocSz ≤ frameSize)
    (hFrameLe : frameSize ≤ cap) (hCap264 : cap ≤ 2 ^ 64)
    (hPushLe : 8 * fs.pushed.length + 8 ≤ frameSize - allocSz) :
    let fs' : X86FrameState := { pushed := r :: fs.pushed, frameBytes := 0 }
    let rsp0 := rb0.readReg64 .rsp
    ∃ R : X86.SepProp,
      frameResFor rb0 cap frameSize allocSz fs =
        (X86.ptsToUninit (rsp0 - BitVec.ofNat 64 fs'.totalOff) 8 ∗ R) ∧
      (X86.ptsToU64 (rsp0 - BitVec.ofNat 64 fs'.totalOff) .full (rb0.readReg64 r) ∗ R) ⊢
        frameResFor rb0 cap frameSize allocSz fs' := by
  intro fs' rsp0
  have hTot : fs.totalOff = 8 * fs.pushed.length := by simp [X86FrameState.totalOff, hFb0]
  have hTot' : fs'.totalOff = 8 * (fs.pushed.length + 1) := by simp [fs', X86FrameState.totalOff]
  by_cases h0 : allocSz == 0
  · have hEq0 : allocSz = 0 := beq_iff_eq.mp h0
    refine ⟨X86.stackBytes (rsp0 - BitVec.ofNat 64 fs'.totalOff) (cap - fs'.totalOff) ∗
        savedSlotsRes rb0 rsp0 fs.pushed, ?_, ?_⟩
    · have hSplit := X86.stackBytes_split_eq (rsp := rsp0 - BitVec.ofNat 64 fs.totalOff)
        (cap := cap - fs.totalOff) (frame := 8) (by omega) (by omega)
      have hAddr : (rsp0 - BitVec.ofNat 64 fs.totalOff) - 8#64 = rsp0 - BitVec.ofNat 64 fs'.totalOff := by
        rw [BitVec.sub_sub, ← BitVec.ofNat_add, show fs.totalOff + 8 = fs'.totalOff by omega]
      have hCapSub : cap - fs.totalOff - 8 = cap - fs'.totalOff := by omega
      rw [hAddr, hCapSub] at hSplit; dsimp only [frameResFor, frameRes, rsp0]
      simp only [h0, ↓reduceIte, hFb0, X86.ptsToUninit_zero]; rw [hSplit]; sep_perm
    · dsimp only [frameResFor, frameRes, savedSlotsRes, fs', rsp0]
      simp only [h0, ↓reduceIte, X86.ptsToUninit_zero]; rw [hTot']
      sep_perm
  · let savedCap := frameSize - allocSz
    refine ⟨X86.stackBytes (rsp0 - BitVec.ofNat 64 frameSize) (cap - frameSize) ∗
        X86.stackBytes (rsp0 - BitVec.ofNat 64 (8 * (fs.pushed.length + 1)))
          (savedCap - 8 * (fs.pushed.length + 1)) ∗
        savedSlotsRes rb0 rsp0 fs.pushed, ?_, ?_⟩
    · have hSplit := X86.stackBytes_split_eq (rsp := rsp0 - BitVec.ofNat 64 (8 * fs.pushed.length))
        (cap := savedCap - 8 * fs.pushed.length) (frame := 8) (by omega) (by omega)
      have hAddr : (rsp0 - BitVec.ofNat 64 (8 * fs.pushed.length)) - 8#64 =
          rsp0 - BitVec.ofNat 64 (8 * (fs.pushed.length + 1)) := by
        rw [BitVec.sub_sub, ← BitVec.ofNat_add,
            show 8 * fs.pushed.length + 8 = 8 * (fs.pushed.length + 1) by omega]
      have hCapSub : savedCap - 8 * fs.pushed.length - 8 = savedCap - 8 * (fs.pushed.length + 1) := by omega
      rw [hAddr, hCapSub] at hSplit; dsimp only [frameResFor, rsp0]; simp only [h0, Bool.false_eq_true, ↓reduceIte, hTot']
      change (X86.stackBytes (rsp0 - BitVec.ofNat 64 frameSize) (cap - frameSize) ∗
        X86.stackBytes (rsp0 - BitVec.ofNat 64 (8 * fs.pushed.length)) (savedCap - 8 * fs.pushed.length) ∗
        savedSlotsRes rb0 rsp0 fs.pushed) = _
      rw [hSplit]; sep_perm
    · dsimp only [frameResFor, savedSlotsRes, fs', rsp0]
      simp only [h0, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      sep_perm
public theorem frameResFor_pop_step {rb0 : X86Regs} {cap frameSize allocSz : Nat}
    {r : Reg64} {restPushed : List Reg64}
    (hAllocLe : allocSz ≤ frameSize)
    (hFrameLe : frameSize ≤ cap) (hCap264 : cap ≤ 2 ^ 64)
    (hPushLe : 8 * (restPushed.length + 1) ≤ frameSize - allocSz) :
    let fs : X86FrameState := { pushed := r :: restPushed, frameBytes := 0 }
    let fs' : X86FrameState := { pushed := restPushed, frameBytes := 0 }
    let rsp0 := rb0.readReg64 .rsp
    ∃ R : X86.SepProp,
      frameResFor rb0 cap frameSize allocSz fs =
        (X86.ptsToU64 (rsp0 - BitVec.ofNat 64 (8 * (restPushed.length + 1))) .full (rb0.readReg64 r) ∗ R) ∧
      (X86.ptsToU64 (rsp0 - BitVec.ofNat 64 (8 * (restPushed.length + 1))) .full (rb0.readReg64 r) ∗ R) ⊢
        |==> frameResFor rb0 cap frameSize allocSz fs' := by
  intro fs fs' rsp0
  have hTot : fs.totalOff = 8 * (restPushed.length + 1) := by simp [fs, X86FrameState.totalOff]
  have hTot' : fs'.totalOff = 8 * restPushed.length := by simp [fs', X86FrameState.totalOff]
  by_cases h0 : allocSz == 0
  · have hEq0 : allocSz = 0 := beq_iff_eq.mp h0
    refine ⟨X86.stackBytes (rsp0 - BitVec.ofNat 64 fs.totalOff) (cap - fs.totalOff) ∗
        savedSlotsRes rb0 rsp0 restPushed, ?_, ?_⟩
    · dsimp only [frameResFor, frameRes, savedSlotsRes, fs, rsp0]
      simp only [h0, ↓reduceIte, X86.ptsToUninit_zero]
      sep_perm
    · have hToUninit :
          X86.ptsToU64 (rsp0 - BitVec.ofNat 64 (8 * (restPushed.length + 1))) .full (rb0.readReg64 r) ⊢
            |==> X86.ptsToUninit (rsp0 - BitVec.ofNat 64 (8 * (restPushed.length + 1))) 8 :=
        X86.retSlot_to_uninit _ _
      refine X86.Entails.trans (X86.sepConj_mono_left _ hToUninit) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
      have hJoin := X86.stackBytes_join (rsp := rsp0 - BitVec.ofNat 64 fs'.totalOff)
        (cap := cap - fs'.totalOff) (frame := 8) (by omega) (by omega)
      have hAddr : (rsp0 - BitVec.ofNat 64 fs'.totalOff) - 8#64 =
          rsp0 - BitVec.ofNat 64 (8 * (restPushed.length + 1)) := by
        rw [BitVec.sub_sub, ← BitVec.ofNat_add,
            show fs'.totalOff + 8 = 8 * (restPushed.length + 1) by omega]
      have hSub : cap - fs'.totalOff - 8 = cap - 8 * (restPushed.length + 1) := by omega
      rw [hAddr, hSub] at hJoin; dsimp only [frameResFor, frameRes, fs', rsp0]
      simp only [h0, ↓reduceIte, X86.ptsToUninit_zero, hTot]
      refine X86.Entails.trans
        (by sep_perm : _ ⊢ ((X86.stackBytes (rsp0 - BitVec.ofNat 64 (8 * (restPushed.length + 1)))
            (cap - 8 * (restPushed.length + 1)) ∗
          X86.ptsToUninit (rsp0 - BitVec.ofNat 64 (8 * (restPushed.length + 1))) 8) ∗
          savedSlotsRes rb0 rsp0 restPushed)) ?_
      rw [hJoin]; sep_perm
  · let savedCap := frameSize - allocSz
    refine ⟨X86.stackBytes (rsp0 - BitVec.ofNat 64 frameSize) (cap - frameSize) ∗
        X86.stackBytes (rsp0 - BitVec.ofNat 64 (8 * (restPushed.length + 1)))
          (savedCap - 8 * (restPushed.length + 1)) ∗
        savedSlotsRes rb0 rsp0 restPushed, ?_, ?_⟩
    · dsimp only [frameResFor, savedSlotsRes, fs, rsp0]
      simp only [h0, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      sep_perm
    · have hToUninit :
          X86.ptsToU64 (rsp0 - BitVec.ofNat 64 (8 * (restPushed.length + 1))) .full (rb0.readReg64 r) ⊢
            |==> X86.ptsToUninit (rsp0 - BitVec.ofNat 64 (8 * (restPushed.length + 1))) 8 :=
        X86.retSlot_to_uninit _ _
      refine X86.Entails.trans (X86.sepConj_mono_left _ hToUninit) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
      have hJoin := X86.stackBytes_join (rsp := rsp0 - BitVec.ofNat 64 (8 * restPushed.length))
        (cap := savedCap - 8 * restPushed.length) (frame := 8) (by omega) (by omega)
      have hAddr : (rsp0 - BitVec.ofNat 64 (8 * restPushed.length)) - 8#64 =
          rsp0 - BitVec.ofNat 64 (8 * (restPushed.length + 1)) := by
        rw [BitVec.sub_sub, ← BitVec.ofNat_add,
            show 8 * restPushed.length + 8 = 8 * (restPushed.length + 1) by omega]
      have hSub : savedCap - 8 * restPushed.length - 8 = savedCap - 8 * (restPushed.length + 1) := by omega
      rw [hAddr, hSub] at hJoin; dsimp only [frameResFor, fs', rsp0]; simp only [h0, Bool.false_eq_true, ↓reduceIte]
      refine X86.Entails.trans
        (by sep_perm : _ ⊢ (X86.stackBytes (rsp0 - BitVec.ofNat 64 frameSize) (cap - frameSize) ∗
          (X86.stackBytes (rsp0 - BitVec.ofNat 64 (8 * (restPushed.length + 1)))
            (savedCap - 8 * (restPushed.length + 1)) ∗
           X86.ptsToUninit (rsp0 - BitVec.ofNat 64 (8 * (restPushed.length + 1))) 8) ∗
          savedSlotsRes rb0 rsp0 restPushed)) ?_
      rw [hJoin]; sep_perm
public theorem frameResFor_subRsp_eq {rb0 : X86Regs} {cap frameSize allocSz immNat : Nat}
    {fs : X86FrameState}
    (hFb0 : allocSz = 0 → fs.frameBytes = 0)
    (hFrameLe : frameSize ≤ cap) (hCap264 : cap ≤ 2 ^ 64)
    (hTotLe : allocSz = 0 → fs.totalOff + immNat ≤ frameSize) :
    frameResFor rb0 cap frameSize allocSz fs =
      frameResFor rb0 cap frameSize allocSz { fs with frameBytes := fs.frameBytes + immNat } := by
  by_cases h0 : allocSz == 0
  · have hEq0 : allocSz = 0 := beq_iff_eq.mp h0
    have hFb : fs.frameBytes = 0 := hFb0 hEq0
    have hLe := hTotLe hEq0
    let fs' : X86FrameState := { fs with frameBytes := fs.frameBytes + immNat }
    have hTot' : fs'.totalOff = fs.totalOff + immNat := by simp [fs', X86FrameState.totalOff, hFb]
    let rsp0 := rb0.readReg64 .rsp
    have hSplit := X86.stackBytes_split_eq (rsp := rsp0 - BitVec.ofNat 64 fs.totalOff)
      (cap := cap - fs.totalOff) (frame := immNat) (by omega) (by omega)
    have hAddr : (rsp0 - BitVec.ofNat 64 fs.totalOff) - BitVec.ofNat 64 immNat =
        rsp0 - BitVec.ofNat 64 fs'.totalOff := by rw [BitVec.sub_sub, ← BitVec.ofNat_add, hTot']
    have hCapSub : cap - fs.totalOff - immNat = cap - fs'.totalOff := by omega
    rw [hAddr, hCapSub] at hSplit
    have hFsEq : ({ fs with frameBytes := fs.frameBytes + immNat } : X86FrameState) = fs' := rfl
    rw [hFsEq]; simp only [frameResFor, h0, ↓reduceIte, frameRes]
    change X86.stackBytes (rsp0 - BitVec.ofNat 64 fs.totalOff) (cap - fs.totalOff) ∗
        X86.ptsToUninit (rsp0 - BitVec.ofNat 64 fs.totalOff) fs.frameBytes ∗ savedSlotsRes rb0 rsp0 fs.pushed =
      X86.stackBytes (rsp0 - BitVec.ofNat 64 fs'.totalOff) (cap - fs'.totalOff) ∗
        X86.ptsToUninit (rsp0 - BitVec.ofNat 64 fs'.totalOff) fs'.frameBytes ∗ savedSlotsRes rb0 rsp0 fs'.pushed
    rw [hFb, X86.ptsToUninit_zero, X86.emp_sepConj, hSplit,
      show fs'.frameBytes = immNat by simp [fs', hFb],
      show fs'.pushed = fs.pushed from rfl, X86.sepConj_assoc]
  · simp [frameResFor, h0]
public theorem frameResFor_addRsp_eq {rb0 : X86Regs} {cap frameSize allocSz immNat : Nat}
    {fs : X86FrameState}
    (hFbEq : allocSz = 0 → fs.frameBytes = immNat)
    (hFrameLe : frameSize ≤ cap) (hCap264 : cap ≤ 2 ^ 64)
    (hTotLe : allocSz = 0 → fs.totalOff ≤ frameSize) :
    frameResFor rb0 cap frameSize allocSz fs =
      frameResFor rb0 cap frameSize allocSz { fs with frameBytes := fs.frameBytes - immNat } := by
  by_cases h0 : allocSz == 0
  · have hEq0 : allocSz = 0 := beq_iff_eq.mp h0
    have hFb : fs.frameBytes = immNat := hFbEq hEq0
    have h1 := frameResFor_subRsp_eq (rb0 := rb0) (cap := cap) (frameSize := frameSize)
      (allocSz := allocSz) (immNat := immNat) (fs := { fs with frameBytes := 0 }) (fun _ => rfl) hFrameLe hCap264
      (fun h0' => by
        have hL := hTotLe h0'
        simp only [X86FrameState.totalOff] at hL ⊢; omega)
    have hEqFs : let fs0 : X86FrameState := { fs with frameBytes := 0 };
        { fs0 with frameBytes := fs0.frameBytes + immNat } = fs := by
      cases fs; simp_all
    have hEqSub : { fs with frameBytes := fs.frameBytes - immNat } = { fs with frameBytes := 0 } := by
      cases fs; simp_all
    rw [hEqFs] at h1; rw [hEqSub]; exact h1.symm
  · simp [frameResFor, h0]

public theorem cert_wpOps_load_x86 (ctx : X86L1Ctx x86V4Arch) (mw : MemW) (a : VarId)
    (ops : List Op) (env : List Val) (k : List Val → X86.SepProp) :
    wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.load mw a :: ops) env k ⊢
      (x86V4Arch.emitLeak ctx.lm (.memRead (envGet env a).as64 mw) ∗
        uninitBupd x86IpmLogic
          ((∃ₛ (q : Dfrac) (bs : List (BitVec 8)), ⌜bs.length = mw.bytes⌝ ∗ X86.ptsTo (envGet env a).as64 q bs ∗
              (X86.ptsTo (envGet env a).as64 q bs -∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops (Val.decodeLE mw bs :: env) k)) ∨ₛ
           (X86.ptsToUninit (envGet env a).as64 mw.bytes ∗ ∀ₛ bs : List (BitVec 8), ⌜bs.length = mw.bytes⌝ -∗
              X86.ptsTo (envGet env a).as64 .full bs -∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops (Val.decodeLE mw bs :: env) k))) := by
  cases hlm : ctx.lm
  · exact X86.Entails.rfl
  · simp only [wpOps, wpOp, ctx.emitLeakTraced_eq hlm]
    exact X86.sepConj_mono_right _ (uninitBupd_intro x86IpmLogic _)

public theorem cert_wpOps_store_x86 (ctx : X86L1Ctx x86V4Arch) (mw : MemW) (a v : VarId)
    (ops : List Op) (env : List Val) (k : List Val → X86.SepProp) :
    wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.store mw a v :: ops) env k =
      (x86V4Arch.emitLeak ctx.lm (.memWrite (envGet env a).as64 mw) ∗
        |==> (wpWritable x86IpmLogic (envGet env a).as64 mw.bytes ∗
          (X86.ptsTo (envGet env a).as64 .full (Val.encodeLE mw (envGet env v)) -∗
            wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops env k))) := by
  cases hlm : ctx.lm
  · rfl
  · simp only [wpOps, wpOp, ctx.emitLeakTraced_eq hlm]; rfl

end ProofLib.X86.Lowering
