/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairAtoms
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairV5Helpers
import VerifiedLibraries.RustStd.Generated.Sort.Median3RecU32UsizeDecomp

/-!
# ProofLib V5 Machine-Code Proof for Rust 1.98.1 `median3_rec<(u32, usize)>`

Self-recursive ProofLib V5 proof of
`core::slice::sort::shared::pivot::median3_rec<(u32, usize), PartialOrd::lt>`
(`62` insns, `0` relocs, `frameSize = 64`), returning a valid in-bounds pointer
`base + 16 * idx` (`lo ≤ idx < hi`) while preserving `ptsTo base dq bs` unmodified.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.Median3RecU32UsizeDecomp

private theorem median3RecU32Usize_blk2_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (len : Nat)
    (hlen : bs.length = 16 * len) (hlim : 16 * len < 2 ^ 64)
    {ia ib ic : Nat} (ha : ia < len) (hb : ib < len) (hc : ic < len) :
    BufReaches (promoteFn median3RecU32Usize_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        ∃ r nrs, (r = ia ∨ r = ib ∨ r = ic) ∧
          out = .ret [.int .w64 (base + BitVec.ofNat 64 (16 * r))] nrs ∧
          m' = [.init base dq bs])
      2 [.int .w64 (base + BitVec.ofNat 64 (16 * ia)),
         .int .w64 (base + BitVec.ofNat 64 (16 * ib)),
         .int .w64 (base + BitVec.ofNat 64 (16 * ic))] [] [.init base dq bs] := by
  let pfn := promoteFn median3RecU32Usize_l2 Mem2RegPlan.empty
  let Stop (out : StepOutcome) (m' : BufMem) : Prop :=
    ∃ r nrs, (r = ia ∨ r = ib ∨ r = ic) ∧
      out = .ret [.int .w64 (base + BitVec.ofNat 64 (16 * r))] nrs ∧
      m' = [.init base dq bs]
  have h10 : ∀ r, (r = ia ∨ r = ib ∨ r = ic) →
      BufReaches pfn symAddr ab 0#64 Stop 10
        [.int .w64 (base + BitVec.ofNat 64 (16 * r))] [] [.init base dq bs] := fun r hr => by
    buf_enter; buf_ret; exact ⟨r, [], hr, rfl, rfl⟩
  have h9 : ∀ j1 j2 (b : Bool) (p3 : BitVec 64),
      (j1 = ia ∨ j1 = ib ∨ j1 = ic) → (j2 = ia ∨ j2 = ib ∨ j2 = ic) →
      BufReaches pfn symAddr ab 0#64 Stop 9
        [.int .w64 (base + BitVec.ofNat 64 (16 * j1)),
         .int .w64 (base + BitVec.ofNat 64 (16 * j2)),
         .bool b, .int .w64 p3] [] [.init base dq bs] := fun j1 j2 b p3 hj1 hj2 => by
    buf_enter; buf_pure
    by_cases hcond : ((BitVec.truncate 32 p3 ^^^ if b = true then 0#32 else 1#32) != 0#32) = true
    · simp only [hcond, ↓reduceIte]; exact h10 j1 hj1
    · simp only [hcond]; exact h10 j2 hj2
  have h7 : ∀ j1 j2 p2 p3 p4, j1 < len → j2 < len →
      (j1 = ia ∨ j1 = ib ∨ j1 = ic) → (j2 = ia ∨ j2 = ib ∨ j2 = ic) →
      BufReaches pfn symAddr ab 0#64 Stop 7
        [.int .w64 (base + BitVec.ofNat 64 (16 * j1)),
         .int .w64 (base + BitVec.ofNat 64 (16 * j2)),
         .int .w64 p2, .int .w64 p3, .int .w64 p4] [] [.init base dq bs] :=
    fun j1 j2 p2 p3 p4 h1 h2 hj1 hj2 => by
      buf_enter; buf_pure; buf_branch
      · exact h9 j1 j2 _ _ hj1 hj2
      · buf_enter; buf_pure; rw [ptr_add_add]
        buf_load 0
        · exact bufCell_read_raw_w64 base _ dq bs rfl (by omega) (by omega)
        buf_pure; rw [ptr_add_add]
        buf_load 0
        · exact bufCell_read_raw_w64 base _ dq bs rfl (by omega) (by omega)
        buf_pure; exact h9 j1 j2 _ _ hj1 hj2
  have h6 : ∀ j0 j1 j2 p3 (b : Bool) p5 p6, j1 < len → j2 < len →
      (j0 = ia ∨ j0 = ib ∨ j0 = ic) →
      (j1 = ia ∨ j1 = ib ∨ j1 = ic) →
      (j2 = ia ∨ j2 = ib ∨ j2 = ic) →
      BufReaches pfn symAddr ab 0#64 Stop 6
        [.int .w64 (base + BitVec.ofNat 64 (16 * j0)),
         .int .w64 (base + BitVec.ofNat 64 (16 * j1)),
         .int .w64 (base + BitVec.ofNat 64 (16 * j2)),
         .int .w64 p3, .bool b, .int .w64 p5, .int .w64 p6] [] [.init base dq bs] :=
    fun j0 j1 j2 p3 b p5 p6 h1 h2 hj0 hj1 hj2 => by
      buf_enter; buf_pure; buf_branch
      · split; exact h10 j0 hj0; exact h7 j1 j2 _ _ _ h1 h2 hj1 hj2
      · split; exact h10 j0 hj0; exact h7 j1 j2 _ _ _ h1 h2 hj1 hj2
  have h4 : ∀ j0 j1 j2 p3 p4 (b : Bool), j0 < len → j1 < len → j2 < len →
      (j0 = ia ∨ j0 = ib ∨ j0 = ic) →
      (j1 = ia ∨ j1 = ib ∨ j1 = ic) →
      (j2 = ia ∨ j2 = ib ∨ j2 = ic) →
      BufReaches pfn symAddr ab 0#64 Stop 4
        [.int .w64 (base + BitVec.ofNat 64 (16 * j0)),
         .int .w64 (base + BitVec.ofNat 64 (16 * j1)),
         .int .w64 (base + BitVec.ofNat 64 (16 * j2)),
         .int .w64 p3, .int .w64 p4, .bool b] [] [.init base dq bs] :=
    fun j0 j1 j2 p3 p4 b h0 h1 h2 hj0 hj1 hj2 => by
      buf_enter
      buf_load 0
      · exact bufCell_read_raw_w32 base _ dq bs rfl (by omega) (by omega)
      buf_pure; buf_branch
      · exact h6 j0 j1 j2 _ _ _ _ h1 h2 hj0 hj1 hj2
      · buf_enter; buf_pure; rw [ptr_add_add]
        buf_load 0
        · exact bufCell_read_raw_w64 base _ dq bs rfl (by omega) (by omega)
        buf_pure; rw [ptr_add_add]
        buf_load 0
        · exact bufCell_read_raw_w64 base _ dq bs rfl (by omega) (by omega)
        buf_pure; exact h6 j0 j1 j2 _ _ _ _ h1 h2 hj0 hj1 hj2
  buf_enter
  buf_load 0
  · exact bufCell_read_raw_w32 base _ dq bs rfl (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_raw_w32 base _ dq bs rfl (by omega) (by omega)
  buf_pure; buf_branch
  · exact h4 ia ib ic _ _ _ ha hb hc (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  · buf_enter; buf_pure; rw [ptr_add_add]
    buf_load 0
    · exact bufCell_read_raw_w64 base _ dq bs rfl (by omega) (by omega)
    buf_pure; rw [ptr_add_add]
    buf_load 0
    · exact bufCell_read_raw_w64 base _ dq bs rfl (by omega) (by omega)
    buf_pure
    exact h4 ia ib ic _ _ _ ha hb hc (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))

private theorem matchGprList_succ_elim {n : Nat} {args : List Val}
    {k : List (BitVec 64) → SepProp} {Q : SepProp}
    (h : ∀ v rest, args = .int .w64 v :: rest → matchGprList n rest (fun vs => k (v :: vs)) ⊢ Q) :
    matchGprList (n + 1) args k ⊢ Q := by
  cases args with
  | nil => exact pure_elim False.elim
  | cons hd tl =>
    cases hd with
    | int w v =>
      cases w with
      | w64 => exact h v tl rfl
      | _ => exact pure_elim False.elim
    | _ => exact pure_elim False.elim

private theorem matchGprList_zero_elim {args : List Val}
    {k : List (BitVec 64) → SepProp} {Q : SepProp}
    (h : args = [] → k [] ⊢ Q) :
    matchGprList 0 args k ⊢ Q := by
  cases args with
  | nil => exact h rfl
  | cons _ _ => exact pure_elim False.elim

private theorem matchGprList_4_elim {args : List Val} {k : List (BitVec 64) → SepProp}
    {Q : SepProp}
    (h : ∀ a b c d : BitVec 64, args = [.int .w64 a, .int .w64 b, .int .w64 c, .int .w64 d] →
      k [a, b, c, d] ⊢ Q) :
    matchGprList 4 args k ⊢ Q :=
  matchGprList_succ_elim fun a _ h0 =>
    matchGprList_succ_elim fun b _ h1 =>
      matchGprList_succ_elim fun c _ h2 =>
        matchGprList_succ_elim fun d _ h3 =>
          matchGprList_zero_elim fun h4 => by
            subst h4; subst h3; subst h2; subst h1; subst h0
            exact h a b c d rfl

private theorem ruststd_median3_rec_u32_usize_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (base : BitVec 64) (bs : List (BitVec 8))
    (len lo hi iA iB iC n stackNeed : Nat)
    (hStack : median3StackNeed n ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded median3RecU32UsizeCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded median3RecU32UsizeCanonAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr median3RecU32UsizeCanonAtom.id)
      (median3RecU32UsizeSpec dq base bs len lo hi iA iB iC n stackNeed) := by
  let ext : Arm64EnvCtx :=
    { symAddr := fun _ => pl.atomAddr median3RecU32UsizeCanonAtom.id
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := median3RecU32Usize_ccTable }
  let P : MidProg := MidProg.add MidProg.empty 0 { fn := median3RecU32Usize_l2, cc := 0 }
  let stackOf : Nat → SymId → Nat := fun d _ => 64 * d
  have hLinked : Arm64ProgLinkedDepth onExit ctx P ext stackOf .sysv :=
    arm64ProgLinkedDepth_single (sym := 0) (ccId := 0) (cc := median3RecU32Usize_cc)
      (fn := median3RecU32Usize_l2) (fun _ _ _ _ _ _ h => False.elim h) rfl
      fun d envCtx _ _ _ hEnvCalls => by
        have hL := (median3RecU32Usize_lowerSoundWith onExit pl ctx envCtx
          (64 * d) (fun _ => 64 * d) hCode hVen (fun _ _ => Nat.le_refl _)
          fun desc calleeCc sig spec hmem hcc hsig hcall => by
            simp only [median3RecU32Usize_hints, List.mem_singleton] at hmem
            subst hmem
            refine ⟨rfl, ?_⟩
            rw [LinkPlacement.resolveTarget_atom_zero]
            exact hEnvCalls 0 0 calleeCc sig spec hcc hsig hcall).forget
        have hEq : median3RecU32Usize_hints.frameSize + 64 * d = stackOf (d + 1) 0 := by
          dsimp only [median3RecU32Usize_hints, stackOf]; omega
        rwa [hEq] at hL
  let inv (d : Nat) (args : List Val) : SepProp :=
    ∃ₛ (ia ib ic m : Nat),
      ⌜d = driftsortMedian3Depth m ∧
        args = [.int .w64 (base + BitVec.ofNat 64 (16 * ia)),
                .int .w64 (base + BitVec.ofNat 64 (16 * ib)),
                .int .w64 (base + BitVec.ofNat 64 (16 * ic)),
                .int .w64 (BitVec.ofNat 64 m)] ∧
        bs.length = 16 * len ∧ 16 * len < 2 ^ 64 ∧ m < 2 ^ 64 ∧
        lo ≤ ia ∧ ia < hi ∧ ia + m ≤ hi ∧
        lo ≤ ib ∧ ib < hi ∧ ib + m ≤ hi ∧
        lo ≤ ic ∧ ic < hi ∧ ic + m ≤ hi ∧
        hi ≤ len⌝ ∗
      ptsTo base dq bs
  let post (_ : Nat) (_ : List Val) (rets : List Val) : SepProp :=
    ∃ₛ idx : Nat,
      ⌜lo ≤ idx ∧ idx < hi ∧ rets = [.int .w64 (base + BitVec.ofNat 64 (16 * idx))]⌝ ∗
      ptsTo base dq bs
  have hRec := arm64_wpProgCallN_rec_gen (onExit := onExit) (P := P) (ext := ext)
    (cfg := { tlsBase := 0#64 }) (sym := 0) (cc := 0) inv post fun d args ih => by
      dsimp only [inv]
      refine sepExists_elim fun ia => sepExists_elim fun ib => sepExists_elim fun ic =>
        sepExists_elim fun m => ?_
      refine pure_sepConj_elim_left fun ⟨hd, hargs, hlen, hlim, hm64,
        hlia, hiah, hiaM, hlib, hibh, hibM, hlic, hich, hicM, hhi⟩ => ?_
      subst hargs
      refine wpProgCallN_enter (A := arm64V4Arch) (P := P) (sym := 0)
        (mf := { fn := median3RecU32Usize_l2, cc := 0 })
        (MidProg.lookup_add_eq MidProg.empty 0 _) rfl fun ab _ => ?_
      rw [midAllocaRes_eq_boundedAllocas]
      let args0 : List Val :=
        [.int .w64 (base + BitVec.ofNat 64 (16 * ia)),
         .int .w64 (base + BitVec.ofNat 64 (16 * ib)),
         .int .w64 (base + BitVec.ofNat 64 (16 * ic)),
         .int .w64 (BitVec.ofNat 64 m)]
      refine wpFnTerm_of_wpPromotedBlock_noKept
        (A := progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d)
        (envCtx := ext) (cfg := { tlsBase := 0#64 }) (ab := ab) (onExit := fun o _ => onExit o)
        median3RecU32Usize_l2 Mem2RegPlan.empty (checkMem2Reg_empty _) rfl
        (ptsTo base dq bs) (post d args0) (post d args0) args0 ?_
      have hblk2 : ∀ ja jb jc, lo ≤ ja → lo ≤ jb → lo ≤ jc → ja < hi → jb < hi → jc < hi →
          ptsTo base dq bs ⊢
            wpPromotedBlock
              (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d)
              ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
              median3RecU32Usize_l2 Mem2RegPlan.empty (post d args0) (post d args0) 2
              [.int .w64 (base + BitVec.ofNat 64 (16 * ja)),
               .int .w64 (base + BitVec.ofNat 64 (16 * jb)),
               .int .w64 (base + BitVec.ofNat 64 (16 * jc))] [] :=
        fun ja jb jc hja1 hjb1 hjc1 hja2 hjb2 hjc2 => by
          have hreach := median3RecU32Usize_blk2_buf ext.symAddr ab base dq bs len hlen hlim
            (ia := ja) (ib := jb) (ic := jc) (by omega) (by omega) (by omega)
          haveI : BufRawSound BufRawSem.empty
              (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d)
              { tlsBase := 0#64 } := instBufRawSoundEmptyProgArchN
          have hwp := wpPromotedBlock_of_bufReaches
            (A := progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d)
            (envCtx := ext) (cfg := { tlsBase := 0#64 }) (ab := ab) (onExit := fun o _ => onExit o)
            (hSysFrame := arm64WpSyscall_frame_l .erased { tlsBase := 0#64 } (fun o _ => onExit o))
            (raw := BufRawSem.empty)
            median3RecU32Usize_l2 Mem2RegPlan.empty (checkMem2Reg_empty _)
            (post d args0) (post d args0) _ emp hreach
            (fun _ _ _ _ h => by rcases h with ⟨_, _, _, h, _⟩; cases h)
            (fun vals _ m' ⟨r, _, hr, hret, hm'⟩ => by
              cases hret; subst hm'
              have hrlo : lo ≤ r ∧ r < hi := by rcases hr with rfl | rfl | rfl <;> omega
              change (ptsTo base dq bs ∗ emp) ∗ emp ⊢
                |==> (emp ∗ ∃ₛ idx : Nat,
                  ⌜lo ≤ idx ∧ idx < hi ∧
                    [Val.int .w64 (base + BitVec.ofNat 64 (16 * r))] =
                      [Val.int .w64 (base + BitVec.ofNat 64 (16 * idx))]⌝ ∗
                  ptsTo base dq bs)
              refine Entails.trans ?_ (bupd_intro _)
              refine Entails.trans ?_ (sepConj_mono (.refl _) (sepExists_intro _ r))
              sep_frame)
          exact Entails.trans (by change ptsTo base dq bs ⊢ (ptsTo base dq bs ∗ emp) ∗ emp; sep_frame) hwp
      funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
      funcm_steps
      by_cases hlt8 : m < 8
      · funcm_branch
        · exact hblk2 ia ic ib hlia hlic hlib hiah hich hibh
        · exfalso
          simp only [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hm64] at *
          omega
      · have h8 : 8 ≤ m := by omega
        funcm_branch
        · exfalso
          simp only [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hm64] at *
          omega
        · funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
          funcm_steps
          rw [bv64_shr (s := 3) hm64, bv64_shl 7, bv64_shl 6, bv64_shl4,
            ofNat64_sub_ofNat (by omega : 16 * (m / 2 ^ 3) ≤ 2 ^ 7 * (m / 2 ^ 3))]
          have hstep : ∀ j,
              (base + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 (2 ^ 6 * (m / 2 ^ 3)) =
                base + BitVec.ofNat 64 (16 * (j + 4 * (m / 8)))) ∧
              (base + BitVec.ofNat 64 (16 * j) +
                BitVec.ofNat 64 (2 ^ 7 * (m / 2 ^ 3) - 16 * (m / 2 ^ 3)) =
                base + BitVec.ofNat 64 (16 * (j + 7 * (m / 8)))) :=
            fun j => ⟨by rw [ptr_add_add]; congr 2; omega, by rw [ptr_add_add]; congr 2; omega⟩
          rw [(hstep ia).1, (hstep ia).2, show m / 2 ^ 3 = m / 8 by omega]
          have hd_lt : driftsortMedian3Depth (m / 8) < d := by
            rw [hd, driftsortMedian3Depth_ge8 h8]; omega
          have hcall_step : ∀ ja jb jc (postF : StepOutcome → SepProp)
              (tailPostF : List Val → SepProp) (k : List Val → FuncM StepOutcome),
              lo ≤ ja → ja < hi → ja + m / 8 ≤ hi →
              lo ≤ jb → jb < hi → jb + m / 8 ≤ hi →
              lo ≤ jc → jc < hi → jc + m / 8 ≤ hi →
              (∀ r, lo ≤ r → r < hi →
                ptsTo base dq bs ⊢
                  wpFuncM
                    (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d)
                    ext { tlsBase := 0#64 } (fun o _ => onExit o) postF tailPostF
                    (k [.int .w64 (base + BitVec.ofNat 64 (16 * r))])) →
              ptsTo base dq bs ⊢
                wpFuncM
                  (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d)
                  ext { tlsBase := 0#64 } (fun o _ => onExit o) postF tailPostF
                  (.call 0 0
                    [.int .w64 (base + BitVec.ofNat 64 (16 * ja)),
                     .int .w64 (base + BitVec.ofNat 64 (16 * jb)),
                     .int .w64 (base + BitVec.ofNat 64 (16 * jc)),
                     .int .w64 (BitVec.ofNat 64 (m / 8))] k) :=
            fun ja jb jc postF tailPostF k h1 h2 h3 h4 h5 h6 h7 h8' h9 hk => by
              let callArgs : List Val :=
                [.int .w64 (base + BitVec.ofNat 64 (16 * ja)),
                 .int .w64 (base + BitVec.ofNat 64 (16 * jb)),
                 .int .w64 (base + BitVec.ofNat 64 (16 * jc)),
                 .int .w64 (BitVec.ofNat 64 (m / 8))]
              let callSpec : V4CallSpec SepProp :=
                { cc := 0
                  pre := fun a => ⌜a = callArgs⌝ ∗ ptsTo base dq bs
                  post := fun _ rs => post (driftsortMedian3Depth (m / 8)) callArgs rs }
              have hCall :
                  (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 }
                    (fun o _ => onExit o) d).hasCall ext 0 0 callSpec := fun a => by
                dsimp only [callSpec]
                refine pure_sepConj_elim_left fun ha => ?_; subst ha
                refine Entails.trans ?_ (ih (driftsortMedian3Depth (m / 8)) callArgs hd_lt)
                refine Entails.trans ?_ (sepExists_intro _ ja)
                refine Entails.trans ?_ (sepExists_intro _ jb)
                refine Entails.trans ?_ (sepExists_intro _ jc)
                refine Entails.trans ?_ (sepExists_intro _ (m / 8))
                have hPure :
                    driftsortMedian3Depth (m / 8) = driftsortMedian3Depth (m / 8) ∧
                    callArgs =
                      [.int .w64 (base + BitVec.ofNat 64 (16 * ja)),
                       .int .w64 (base + BitVec.ofNat 64 (16 * jb)),
                       .int .w64 (base + BitVec.ofNat 64 (16 * jc)),
                       .int .w64 (BitVec.ofNat 64 (m / 8))] ∧
                    bs.length = 16 * len ∧ 16 * len < 2 ^ 64 ∧ m / 8 < 2 ^ 64 ∧
                    lo ≤ ja ∧ ja < hi ∧ ja + m / 8 ≤ hi ∧
                    lo ≤ jb ∧ jb < hi ∧ jb + m / 8 ≤ hi ∧
                    lo ≤ jc ∧ jc < hi ∧ jc + m / 8 ≤ hi ∧
                    hi ≤ len :=
                  ⟨rfl, rfl, hlen, hlim, by omega, h1, h2, h3, h4, h5, h6, h7, h8', h9, hhi⟩
                sep_frame <;> exact hPure
              refine Entails.trans
                (by change ptsTo base dq bs ⊢ (⌜callArgs = callArgs⌝ ∗ ptsTo base dq bs) ∗ emp; sep_frame)
                (wpFuncM_call_intro
                  (A := progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d)
                  (envCtx := ext) (cfg := { tlsBase := 0#64 }) (onExit := fun o _ => onExit o)
                  callSpec hCall fun rs => by
                    change emp ∗ (∃ₛ idx : Nat,
                      ⌜lo ≤ idx ∧ idx < hi ∧
                        rs = [.int .w64 (base + BitVec.ofNat 64 (16 * idx))]⌝ ∗
                      ptsTo base dq bs) ⊢ _
                    rw [emp_sepConj]
                    refine sepExists_elim fun r => pure_sepConj_elim_left fun ⟨hr1, hr2, hrs⟩ => ?_
                    subst hrs
                    exact hk r hr1 hr2)
          refine hcall_step ia (ia + 4 * (m / 8)) (ia + 7 * (m / 8)) _ _ _
            hlia (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) fun r1 hr1l hr1h => ?_
          funcm_steps; rw [(hstep ib).1, (hstep ib).2]
          refine hcall_step ib (ib + 4 * (m / 8)) (ib + 7 * (m / 8)) _ _ _
            hlib (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) fun r2 hr2l hr2h => ?_
          funcm_steps; rw [(hstep ic).1, (hstep ic).2]
          refine hcall_step ic (ic + 4 * (m / 8)) (ic + 7 * (m / 8)) _ _ _
            hlic (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) fun r3 hr3l hr3h => ?_
          funcm_pure; exact hblk2 r1 r3 r2 hr1l hr3l hr2l hr1h hr3h hr2h
  let spec := median3RecU32UsizeSpec dq base bs len lo hi iA iB iC n stackNeed
  let v4Spec := V4CallSpec.ofCallSpecExact 0 4 1 spec
  have hAbiOk := abiCallOk_of_wpProgCallN_noTpidr hLinked (sym := 0) (ccId := 0)
    (cc := median3RecU32Usize_cc)
    (sig := CallSig.c 4 1 (stackOf (driftsortMedian3Depth n + 1) 0) .sysv)
    (spec := v4Spec) (driftsortMedian3Depth n + 1) rfl rfl fun args => by
      dsimp only [v4Spec, V4CallSpec.ofCallSpecExact, mkV4GprSpec]
      refine matchGprList_4_elim fun pA pB pC aN hArgs => ?_
      subst hArgs
      dsimp only [spec, median3RecU32UsizeSpec, CallSpec.fn4, CallSpec.a64, CallSpec.listGetD,
        AbiVal.as64, List.map]
      refine pure_sepConj_elim_left fun ⟨hpA, hpB, hpC, haN, hlen, hlim, hn64,
        hlia, hiah, hiaN, hlib, hibh, hibN, hlic, hich, hicN, hhi⟩ => ?_
      subst hpA; subst hpB; subst hpC; subst haN
      let initArgs : List Val :=
        [.int .w64 (base + BitVec.ofNat 64 (16 * iA)),
         .int .w64 (base + BitVec.ofNat 64 (16 * iB)),
         .int .w64 (base + BitVec.ofNat 64 (16 * iC)),
         .int .w64 (BitVec.ofNat 64 n)]
      refine Entails.trans
        (Q := wpProgCallN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)
          (driftsortMedian3Depth n + 1) 0 0 initArgs (post (driftsortMedian3Depth n) initArgs))
        ?_
        (wpProgCallN_mono_k arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)
          (driftsortMedian3Depth n + 1) ?_ 0 0 initArgs)
      · refine Entails.trans ?_ (hRec (driftsortMedian3Depth n) initArgs)
        dsimp only [inv]
        refine Entails.trans ?_ (sepExists_intro _ iA)
        refine Entails.trans ?_ (sepExists_intro _ iB)
        refine Entails.trans ?_ (sepExists_intro _ iC)
        refine Entails.trans ?_ (sepExists_intro _ n)
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono_left _ (pure_intro ?_))
        exact ⟨rfl, rfl, hlen, hlim, hn64, hlia, hiah, hiaN, hlib, hibh, hibN, hlic, hich, hicN, hhi⟩
      · intro rets
        dsimp only [post]
        refine sepExists_elim fun idx => pure_sepConj_elim_left fun ⟨hlo, hhi', hrets⟩ => ?_
        subst hrets
        dsimp only [matchGprList, spec, median3RecU32UsizeSpec, CallSpec.fn4, CallSpec.a64,
          CallSpec.listGetD, AbiVal.as64, List.map]
        refine Entails.trans ?_ (sepExists_intro _ idx)
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
          (sepConj_mono_left _ (pure_intro ⟨hlo, hhi', rfl⟩))
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact rfl hStack hAbiOk

/-! ## Exported Public Specifications -/

public theorem ruststd_median3_rec_u32_usize_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (hMatch : isMedian3RecU32UsizeAtom atom = true)
    (dq : Dfrac) (base : BitVec 64) (bs : List (BitVec 8))
    (len lo hi iA iB iC n stackNeed : Nat)
    (hStack : median3StackNeed n ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (median3RecU32UsizeSpec dq base bs len lo hi iA iB iC n stackNeed) := by
  simp only [isMedian3RecU32UsizeAtom, isZeroRelocSortAtom, Bool.and_eq_true, beq_iff_eq,
    List.isEmpty_iff] at hMatch
  rcases hMatch with ⟨⟨hbytes, hrels⟩, halign⟩
  let idMap := ipnsortIdMap1 canonMedian3RecU32UsizeAtomId atom.id
  let pl' := pullPlacement0 pl idMap id
  have hidCanon : median3RecU32UsizeCanonAtom.id = canonMedian3RecU32UsizeAtomId := rfl
  have hrelsCanon : median3RecU32UsizeCanonAtom.relocs = [] := rfl
  have hid : atom.id = idMap median3RecU32UsizeCanonAtom.id := by
    rw [hidCanon]; simp [idMap, ipnsortIdMap1]
  have hrels' : atom.relocs = median3RecU32UsizeCanonAtom.relocs.map (remapReloc0 idMap id) := by
    rw [hrelsCanon]; exact hrels
  have hCode' : ctx ⊢ CodeAtomLoaded median3RecU32UsizeCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match hid rfl halign hbytes hrels' rfl)
  have hVen' : ctx ⊢ AtomVeneersLoaded median3RecU32UsizeCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_retag0 hid hrels')
  have hRes := ruststd_median3_rec_u32_usize_canon_fnSpecAt (onExit := onExit) (pl := pl')
    dq base bs len lo hi iA iB iC n stackNeed hStack hCode' hVen'
  have hAddr : pl'.atomAddr median3RecU32UsizeCanonAtom.id = pl.atomAddr atom.id := by
    change pl.atomAddr (idMap median3RecU32UsizeCanonAtom.id) = pl.atomAddr atom.id
    rw [← hid]
  rwa [hAddr] at hRes

public theorem ruststd_median3_rec_u32_usize_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (hMatch : isMedian3RecU32UsizeAtom atom = true)
    (dq : Dfrac) (base : BitVec 64) (bs : List (BitVec 8))
    (len lo hi iA iB iC n stackNeed : Nat)
    (hStack : median3StackNeed n ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (median3RecU32UsizeSpec dq base bs len lo hi iA iB iC n stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (ruststd_median3_rec_u32_usize_fnSpecAt atom hMatch dq base bs len lo hi iA iB iC n stackNeed
      hStack hCode hVen)

end VerifiedLibraries.RustStd.Sort
