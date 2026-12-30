/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexDefs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexAtoms
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.V5
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16V5Helpers
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexCmp
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexSortCommon
import VerifiedLibraries.Libcxx.Generated.StdSort4Pod16LexDecomp

/-!
# ProofLib V5 Verification of `libc++` `__sort4` (16-Byte Lexicographical Slice Sort)

Proves placement-generic `FnSpecAt` and `AbiCallOk` specifications for LLVM 22 `libc++`
`std::__1::__sort4` (`100` insns, `1` reloc `BL sort3`) instantiated on 16-byte `(data, len)`
byte slices with an inlined unsigned lexicographical comparator over `SliceBytesReader`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdSort4Pod16LexDecomp

public section

/-- Decidable (`by decide`) matcher for `std::__1::__sort4` parameterized by `sort3Sym`
    (definitionally equal to `isStdSort4Pod16LexAtom` when `sort3Sym = stdSort3Pod16LexSym`). -/
@[expose] def isStdSort4Pod16LexAtomFor (atom : CodeAtom)
    (sort3Sym : String := stdSort3Pod16LexSym) : Bool :=
  let idMap := sortIdMap1 canonStdSort4Pod16LexId atom.id
  let symMap := pod16LexSymMap (sort3Sym := sort3Sym)
  atom.bytes == stdSort4Pod16LexCanonAtom.bytes &&
  atom.relocs == stdSort4Pod16LexCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

end

private theorem sort4_retag_parts {atom : CodeAtom} {sort3Sym : String}
    (h : isStdSort4Pod16LexAtomFor atom sort3Sym = true) :
    atom.bytes = stdSort4Pod16LexCanonAtom.bytes ∧
    atom.relocs = stdSort4Pod16LexCanonAtom.relocs.map
      (remapReloc0 (sortIdMap1 canonStdSort4Pod16LexId atom.id)
        (pod16LexSymMap (sort3Sym := sort3Sym))) ∧
    Nat.max atom.align 4 % 4 = 0 := by
  unfold isStdSort4Pod16LexAtomFor at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem sortedBy_4 {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {x0 x1 x2 x3 : α}
    (h01 : lt x1 x0 = false) (h12 : lt x2 x1 = false) (h23 : lt x3 x2 = false) :
    SortedBy lt [x0, x1, x2, x3] := by
  refine sortedBy_of_adjacent hord fun i hi => ?_
  match i with
  | 0 => exact h01
  | 1 => exact h12
  | 2 => exact h23

private theorem sortedBy_3_adj {α : Type} {lt : α → α → Bool} {b0 b1 b2 : α}
    (hs : SortedBy lt [b0, b1, b2]) :
    lt b1 b0 = false ∧ lt b2 b1 = false := by
  have h := sortedBy_iff_forall_lt.mp hs
  exact ⟨h 0 1 (by simp) (by simp) (by omega), h 1 2 (by simp) (by simp) (by omega)⟩

private theorem sort4_cmp3
    (c : MidBlockCtx arm64V4Arch .erased) (hFn : c.fn = stdSort4Pod16Lex_l2)
    (reader : SliceBytesReader) (p0 p1 p2 p3 : BitVec 64)
    (a0 a1 a2 a3 b0 b1 b2 : Pod16)
    (hv0 : reader.valid b0) (hv3 : reader.valid a3)
    (hPerm3 : [b0, b1, b2].Perm [a0, a1, a2])
    (h01 : reader.lexLt b1 b0 = false) (h12 : reader.lexLt b2 b1 = false)
    (h31 : reader.lexLt a3 b1 = true)
    (hRetPairs : ∀ c0 c1 c2 c3 : Pod16,
      [c0, c1, c2, c3].Perm [a0, a1, a2, a3] → SortedBy reader.lexLt [c0, c1, c2, c3] →
      (pod16PairMem p0 c0 ∗ pod16PairMem p1 c1 ∗ pod16PairMem p2 c2 ∗ pod16PairMem p3 c3 ∗
        reader.mem) ⊢ c.post []) :
    (pod16PairMem p0 b0 ∗ pod16PairMem p1 b1 ∗ pod16PairMem p2 a3 ∗ pod16PairMem p3 b2 ∗
      reader.mem) ⊢
      c.wpBlk 16 [.int .w64 p1, .int .w64 p0, .int .w64 p2] := by
  have hord := strictWeakOrder_lexLt reader
  cases c with
  | mk prog ext cfg onExit fn ab post tailPost =>
    dsimp only at hFn; subst hFn
    let c : MidBlockCtx arm64V4Arch .erased :=
      ⟨prog, ext, cfg, onExit, stdSort4Pod16Lex_l2, ab, post, tailPost⟩
    dsimp only [pod16PairMem] at hRetPairs ⊢
    rw [ptsToPod16_pair_eq_u128 p1, ptsToPod16_pair_eq_u128 p2]
    prog_steps_block
    rw [ptsToPod16_encodeLE_w128_eq_pair p1, ptsToPod16_encodeLE_w128_eq_pair p2]
    have hPermBase : [b0, b1, b2, a3].Perm [a0, a1, a2, a3] :=
      List.Perm.append_right [a3] hPerm3
    have hCmp3T : reader.lexLt a3 b0 = true →
        ((ptsToU64 p2 .full b1.1 ∗ ptsToU64 (p2 + 8#64) .full b1.2) ∗
         (ptsToU64 p1 .full a3.1 ∗ ptsToU64 (p1 + 8#64) .full a3.2) ∗
         (ptsToU64 p0 .full b0.1 ∗ ptsToU64 (p0 + 8#64) .full b0.2) ∗
         (ptsToU64 p3 .full b2.1 ∗ ptsToU64 (p3 + 8#64) .full b2.2) ∗ reader.mem) ⊢
        c.wpBlk 24 [.int .w64 p1, .int .w64 p0] := by
      intro h30
      rw [ptsToPod16_pair_eq_u128 p0, ptsToPod16_pair_eq_u128 p1]
      prog_steps
      rw [ptsToPod16_encodeLE_w128_eq_pair p0, ptsToPod16_encodeLE_w128_eq_pair p1]
      have hPerm : [a3, b0, b1, b2].Perm [a0, a1, a2, a3] :=
        ((List.Perm.swap b0 a3 [b1, b2]).trans
          ((List.Perm.cons b0 (List.Perm.swap b1 a3 [b2])).trans
            (List.Perm.cons b0 (List.Perm.cons b1 (List.Perm.swap b2 a3 []))))).trans hPermBase
      exact Entails.trans (by sep_perm)
        (hRetPairs a3 b0 b1 b2 hPerm (sortedBy_4 hord (hord.le_of_lt h30) h01 h12))
    have hCmp3F : reader.lexLt a3 b0 = false →
        ((ptsToU64 p2 .full b1.1 ∗ ptsToU64 (p2 + 8#64) .full b1.2) ∗
         (ptsToU64 p1 .full a3.1 ∗ ptsToU64 (p1 + 8#64) .full a3.2) ∗
         (ptsToU64 p0 .full b0.1 ∗ ptsToU64 (p0 + 8#64) .full b0.2) ∗
         (ptsToU64 p3 .full b2.1 ∗ ptsToU64 (p3 + 8#64) .full b2.2) ∗ reader.mem) ⊢
        c.wpBlk 25 [] := by
      intro h30
      prog_steps_block
      have hPerm : [b0, a3, b1, b2].Perm [a0, a1, a2, a3] :=
        ((List.Perm.cons b0 (List.Perm.swap b1 a3 [b2])).trans
          (List.Perm.cons b0 (List.Perm.cons b1 (List.Perm.swap b2 a3 [])))).trans hPermBase
      exact Entails.trans (by sep_perm)
        (hRetPairs b0 a3 b1 b2 hPerm (sortedBy_4 hord h30 (hord.le_of_lt h31) h12))
    lex_cmp_std_fast reader a3 b0 hv3 hv0 19
      ((ptsToU64 p2 .full b1.1 ∗ ptsToU64 (p2 + 8#64) .full b1.2) ∗
       (ptsToU64 p1 .full a3.1 ∗ ptsToU64 (p1 + 8#64) .full a3.2) ∗
       (ptsToU64 p0 .full b0.1 ∗ ptsToU64 (p0 + 8#64) .full b0.2) ∗
       (ptsToU64 p3 .full b2.1 ∗ ptsToU64 (p3 + 8#64) .full b2.2))
      (fun i =>
        [.int .w64 p1, .int .w64 p0,
         .int .w64 (BitVec.ofNat 64 (a3.2.toNat - 1 - i)),
         .int .w64 (BitVec.ofNat 64 (b0.2.toNat - 1 - i)),
         .int .w64 (a3.1 + BitVec.ofNat 64 i),
         .int .w64 (b0.1 + BitVec.ofNat 64 i)])
      hCmp3T hCmp3F

private theorem sort4_cmp2
    (c : MidBlockCtx arm64V4Arch .erased) (hFn : c.fn = stdSort4Pod16Lex_l2)
    (reader : SliceBytesReader) (p0 p1 p2 p3 : BitVec 64)
    (a0 a1 a2 a3 b0 b1 b2 : Pod16)
    (hv0 : reader.valid b0) (hv1 : reader.valid b1) (hv3 : reader.valid a3)
    (hPerm3 : [b0, b1, b2].Perm [a0, a1, a2])
    (h01 : reader.lexLt b1 b0 = false) (h12 : reader.lexLt b2 b1 = false)
    (h32 : reader.lexLt a3 b2 = true)
    (hRetPairs : ∀ c0 c1 c2 c3 : Pod16,
      [c0, c1, c2, c3].Perm [a0, a1, a2, a3] → SortedBy reader.lexLt [c0, c1, c2, c3] →
      (pod16PairMem p0 c0 ∗ pod16PairMem p1 c1 ∗ pod16PairMem p2 c2 ∗ pod16PairMem p3 c3 ∗
        reader.mem) ⊢ c.post []) :
    (pod16PairMem p0 b0 ∗ pod16PairMem p1 b1 ∗ pod16PairMem p2 b2 ∗ pod16PairMem p3 a3 ∗
      reader.mem) ⊢
      c.wpBlk 8 [.int .w64 p1, .int .w64 p0, .int .w64 p2, .int .w64 p3] := by
  have hord := strictWeakOrder_lexLt reader
  cases c with
  | mk prog ext cfg onExit fn ab post tailPost =>
    dsimp only at hFn; subst hFn
    let c : MidBlockCtx arm64V4Arch .erased :=
      ⟨prog, ext, cfg, onExit, stdSort4Pod16Lex_l2, ab, post, tailPost⟩
    have hCmp2T : reader.lexLt a3 b1 = true →
        ((ptsToU64 p3 .full b2.1 ∗ ptsToU64 (p3 + 8#64) .full b2.2) ∗
         (ptsToU64 p2 .full a3.1 ∗ ptsToU64 (p2 + 8#64) .full a3.2) ∗
         (ptsToU64 p0 .full b0.1 ∗ ptsToU64 (p0 + 8#64) .full b0.2) ∗
         (ptsToU64 p1 .full b1.1 ∗ ptsToU64 (p1 + 8#64) .full b1.2) ∗ reader.mem) ⊢
        c.wpBlk 16 [.int .w64 p1, .int .w64 p0, .int .w64 p2] := by
      intro h31
      have hSub := sort4_cmp3 c rfl reader p0 p1 p2 p3 a0 a1 a2 a3 b0 b1 b2
        hv0 hv3 hPerm3 h01 h12 h31 hRetPairs
      dsimp only [pod16PairMem] at hSub
      exact Entails.trans (by sep_perm) hSub
    have hCmp2F : reader.lexLt a3 b1 = false →
        ((ptsToU64 p3 .full b2.1 ∗ ptsToU64 (p3 + 8#64) .full b2.2) ∗
         (ptsToU64 p2 .full a3.1 ∗ ptsToU64 (p2 + 8#64) .full a3.2) ∗
         (ptsToU64 p0 .full b0.1 ∗ ptsToU64 (p0 + 8#64) .full b0.2) ∗
         (ptsToU64 p1 .full b1.1 ∗ ptsToU64 (p1 + 8#64) .full b1.2) ∗ reader.mem) ⊢
        c.wpBlk 25 [] := by
      intro h31
      prog_steps_block
      have hPerm : [b0, b1, a3, b2].Perm [a0, a1, a2, a3] :=
        (List.Perm.cons b0 (List.Perm.cons b1 (List.Perm.swap b2 a3 []))).trans
          (List.Perm.append_right [a3] hPerm3)
      have hDone := hRetPairs b0 b1 a3 b2 hPerm (sortedBy_4 hord h01 h31 (hord.le_of_lt h32))
      dsimp only [pod16PairMem] at hDone
      exact Entails.trans (by sep_perm) hDone
    dsimp only [pod16PairMem] at hRetPairs ⊢
    rw [ptsToPod16_pair_eq_u128 p2, ptsToPod16_pair_eq_u128 p3]
    prog_steps_block
    rw [ptsToPod16_encodeLE_w128_eq_pair p2, ptsToPod16_encodeLE_w128_eq_pair p3]
    lex_cmp_std_fast reader a3 b1 hv3 hv1 11
      ((ptsToU64 p3 .full b2.1 ∗ ptsToU64 (p3 + 8#64) .full b2.2) ∗
       (ptsToU64 p2 .full a3.1 ∗ ptsToU64 (p2 + 8#64) .full a3.2) ∗
       (ptsToU64 p0 .full b0.1 ∗ ptsToU64 (p0 + 8#64) .full b0.2) ∗
       (ptsToU64 p1 .full b1.1 ∗ ptsToU64 (p1 + 8#64) .full b1.2))
      (fun i =>
        [.int .w64 p1, .int .w64 p0, .int .w64 p2,
         .int .w64 (BitVec.ofNat 64 (a3.2.toNat - 1 - i)),
         .int .w64 (BitVec.ofNat 64 (b1.2.toNat - 1 - i)),
         .int .w64 (a3.1 + BitVec.ofNat 64 i),
         .int .w64 (b1.1 + BitVec.ofNat 64 i)])
      hCmp2T hCmp2F

public section

/-- Placement-generic `FnSpecAt` for `std::__1::__sort4` on 16-byte slices with an inlined
    unsigned lexicographical comparator over `SliceBytesReader`. -/
theorem libcxx_std_sort4_pod16_lex_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (a0 a1 a2 a3 : Pod16)
    (sort3Sym : String := stdSort3Pod16LexSym)
    {atom : CodeAtom}
    (hMatch : isStdSort4Pod16LexAtomFor atom sort3Sym = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hWeak : pl.isUndefWeakTarget (.sym sort3Sym true) = false)
    (hSort3 : ∀ x0 x1 x2 : Pod16,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort3Sym) (stdSort3Pod16LexSpec reader x0 x1 x2)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (stdSort4Pod16LexSpec reader a0 a1 a2 a3) := by
  let idMap := sortIdMap1 canonStdSort4Pod16LexId atom.id
  let symMap := pod16LexSymMap (sort3Sym := sort3Sym)
  let pl' := pullPlacement0 pl idMap symMap
  have ⟨hBytes, hRels, hAlign⟩ := sort4_retag_parts hMatch
  have hId : atom.id = idMap stdSort4Pod16LexCanonAtom.id := by
    change atom.id = sortIdMap1 canonStdSort4Pod16LexId atom.id canonStdSort4Pod16LexId
    simp [sortIdMap1]
  have hCode' : ctx ⊢ CodeAtomLoaded stdSort4Pod16LexCanonAtom pl' :=
    hCode.trans (codeAtomLoaded_of_retag0_match hId rfl hAlign hBytes hRels (by decide))
  have hVen' : ctx ⊢ AtomVeneersLoaded stdSort4Pod16LexCanonAtom pl' :=
    hVen.trans (atomVeneersLoaded_of_retag0 hId hRels)
  have hEntry : pl'.atomAddr stdSort4Pod16LexCanonAtom.id = pl.atomAddr atom.id := by
    change pl.atomAddr (sortIdMap1 canonStdSort4Pod16LexId atom.id canonStdSort4Pod16LexId) =
      pl.atomAddr atom.id
    simp [sortIdMap1]
  have hSort3Addr : pl'.symAddr stdSort3Pod16LexSym = pl.symAddr sort3Sym := by
    change pl.symAddr (symMap stdSort3Pod16LexSym) = pl.symAddr sort3Sym
    simp [symMap, pod16LexSymMap, stdSort3Pod16LexSym, stdIntrosortPod16LexSym]
  have hWeak' : pl'.isUndefWeakTarget (.sym stdSort3Pod16LexSym true) = false := by
    change pl.isUndefWeakTarget (.sym (symMap stdSort3Pod16LexSym) true) = false
    simpa [symMap, pod16LexSymMap, stdSort3Pod16LexSym, stdIntrosortPod16LexSym] using hWeak
  rw [← hEntry]
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl'.symAddr stdSort3Pod16LexSym
    else pl'.atomAddr stdSort4Pod16LexCanonAtom.id
  let stackOf : SymId → Nat := fun s => if s == 0 then 80 else 176
  let sort3V4Spec := V4CallSpec.ofCallSpecExact 1 4 0 (stdSort3Pod16LexSpec reader a0 a1 a2)
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr stdSort4Pod16Lex_ccTable).withCall 0 1 sort3V4Spec
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_callSpec
      (arm64ExtSound_empty symAddr stdSort4Pod16Lex_ccTable stackOf)
      rfl rfl (Nat.le_refl 80)
      (by simpa [Arm64EnvCtx.empty, symAddr, hSort3Addr] using hSort3 a0 a1 a2)
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr (ext := ext) (stackOf := stackOf)
    (sym := 1) (ccId := 0) (nArgs := 5) (nRets := 0) (sn := 176) (fn := stdSort4Pod16Lex_l2)
    hExt rfl rfl (Nat.le_refl 176)
    (fun envCtx _ _ _ hEnvCalls =>
      (stdSort4Pod16Lex_lowerSoundWith onExit pl' ctx envCtx 80 (fun _ => 80) hCode' hVen'
        (fun _ _ => Nat.le_refl 80)
        (fun desc calleeCc sig spec hMem hCc hSig hCall => by
          simp only [stdSort4Pod16Lex_hints, List.mem_singleton] at hMem
          subst hMem
          dsimp only at hCc hSig hCall ⊢
          have hRes : pl'.resolveTarget (TargetRef.sym stdSort3Pod16LexSym true) 0 =
              ext.symAddr 0 := by
            dsimp [ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr]
            simp
          refine ⟨hWeak', ?_⟩
          change ctx ⊢ FnSpecAt onExit
            (pl'.resolveTarget (TargetRef.sym stdSort3Pod16LexSym true) 0) _
          rw [hRes]
          exact hEnvCalls 0 1 calleeCc sig spec hCc hSig hCall)).forget)
    (fun args => by
      dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec]
      let postOf : List Val → List Val → SepProp := fun args rets =>
        matchGprList 5 args fun xs => matchGprList 0 rets fun rs =>
          (stdSort4Pod16LexSpec reader a0 a1 a2 a3).post (xs.map AbiVal.gpr) (rs.map AbiVal.gpr)
      refine matchGprList_elim 5 args _
        (fun args => wpProgCall arm64V4Arch .erased
          (MidProg.add MidProg.empty 1 { fn := stdSort4Pod16Lex_l2, cc := 0 }) ext
          { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 args (postOf args))
        fun xs hLen => ?_
      rcases xs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨comp, _ | _⟩⟩⟩⟩⟩ <;>
        simp only [List.length_nil, List.length_cons, Nat.reduceAdd,
          Nat.succ.injEq, Nat.zero_ne_add_one, Nat.add_one_ne_zero] at hLen
      let post4 : List Val → SepProp := postOf [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 comp]
      change _ ⊢ wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 1 { fn := stdSort4Pod16Lex_l2, cc := 0 }) ext
        { tlsBase := 0#64 } (fun o _ => onExit o) 1 0
        [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 comp] post4
      dsimp only [stdSort4Pod16LexSpec, CallSpec.fn5_void, CallSpec.a64, CallSpec.listGetD,
        AbiVal.as64, List.map]
      refine pure_sepConj_elim_left fun ⟨hv0, hv1, hv2, hv3⟩ => ?_
      prog_inline
      intro ab _
      prog_steps_block
      prog_ext_call! => _
      dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun b0 => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun b1 => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun b2 => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hPerm3, hSorted3⟩ => ?_
      have hVal3 : ∀ x ∈ [b0, b1, b2], reader.valid x :=
        valid_of_perm (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption) hPerm3
      have hvB0 : reader.valid b0 := hVal3 b0 (by simp)
      have hvB1 : reader.valid b1 := hVal3 b1 (by simp)
      have hvB2 : reader.valid b2 := hVal3 b2 (by simp)
      have ⟨h01, h12⟩ := sortedBy_3_adj hSorted3
      let c : MidBlockCtx arm64V4Arch .erased :=
        ⟨MidProg.add MidProg.empty 1 { fn := stdSort4Pod16Lex_l2, cc := 0 }, ext,
         { tlsBase := 0#64 }, (fun o _ => onExit o), stdSort4Pod16Lex_l2, ab, post4, post4⟩
      have hRetPairs : ∀ c0 c1 c2 c3 : Pod16,
          [c0, c1, c2, c3].Perm [a0, a1, a2, a3] → SortedBy reader.lexLt [c0, c1, c2, c3] →
          (pod16PairMem p0 c0 ∗ pod16PairMem p1 c1 ∗ pod16PairMem p2 c2 ∗ pod16PairMem p3 c3 ∗
            reader.mem) ⊢ c.post [] := by
        intro c0 c1 c2 c3 hP hS
        dsimp only [c, post4, postOf, stdSort4Pod16LexSpec, CallSpec.fn5_void, CallSpec.a64,
          CallSpec.listGetD, AbiVal.as64, List.map, pod16PairMem, matchGprList]
        rw [← ptsToPod16_eq_pair64 p0, ← ptsToPod16_eq_pair64 p1,
          ← ptsToPod16_eq_pair64 p2, ← ptsToPod16_eq_pair64 p3]
        refine Entails.trans ?_ (sepExists_intro _ c0)
        refine Entails.trans ?_ (sepExists_intro _ c1)
        refine Entails.trans ?_ (sepExists_intro _ c2)
        refine Entails.trans ?_ (sepExists_intro _ c3)
        ipm enter as [h0, h1, h2, h3, hR']
        ipm goal split
        · ipm goal pure; exact ⟨hP, hS⟩
        · ipm frame!
      have hord := strictWeakOrder_lexLt reader
      have hCmp1T : reader.lexLt a3 b2 = true →
          (pod16PairMem p0 b0 ∗ pod16PairMem p1 b1 ∗ pod16PairMem p2 b2 ∗ pod16PairMem p3 a3 ∗
            reader.mem) ⊢
          c.wpBlk 8 [.int .w64 p1, .int .w64 p0, .int .w64 p2, .int .w64 p3] :=
        fun h32 => sort4_cmp2 c rfl reader p0 p1 p2 p3 a0 a1 a2 a3 b0 b1 b2
          hvB0 hvB1 hv3 hPerm3 h01 h12 h32 hRetPairs
      have hCmp1F : reader.lexLt a3 b2 = false →
          (pod16PairMem p0 b0 ∗ pod16PairMem p1 b1 ∗ pod16PairMem p2 b2 ∗ pod16PairMem p3 a3 ∗
            reader.mem) ⊢
          c.wpBlk 25 [] := by
        intro h32
        prog_steps_block
        exact hRetPairs b0 b1 b2 a3 (List.Perm.append_right [a3] hPerm3)
          (sortedBy_4 hord h01 h12 h32)
      refine Entails.trans (Q := pod16PairMem p0 b0 ∗ pod16PairMem p1 b1 ∗ pod16PairMem p2 b2 ∗
          pod16PairMem p3 a3 ∗ reader.mem)
        (by dsimp only [pod16PairMem]
            rw [← ptsToPod16_eq_pair64 p0, ← ptsToPod16_eq_pair64 p1,
              ← ptsToPod16_eq_pair64 p2, ← ptsToPod16_eq_pair64 p3]
            sep_perm) ?_
      dsimp only [pod16PairMem] at hCmp1T hCmp1F ⊢
      lex_cmp_std_fast reader a3 b2 hv3 hvB2 3
        ((ptsToU64 p0 .full b0.1 ∗ ptsToU64 (p0 + 8#64) .full b0.2) ∗
         (ptsToU64 p1 .full b1.1 ∗ ptsToU64 (p1 + 8#64) .full b1.2) ∗
         (ptsToU64 p2 .full b2.1 ∗ ptsToU64 (p2 + 8#64) .full b2.2) ∗
         (ptsToU64 p3 .full a3.1 ∗ ptsToU64 (p3 + 8#64) .full a3.2))
        (fun i =>
          [.int .w64 p1, .int .w64 p0, .int .w64 p2, .int .w64 p3,
           .int .w64 (BitVec.ofNat 64 (a3.2.toNat - 1 - i)),
           .int .w64 (BitVec.ofNat 64 (b2.2.toNat - 1 - i)),
           .int .w64 (a3.1 + BitVec.ofNat 64 i),
           .int .w64 (b2.1 + BitVec.ofNat 64 i)])
        hCmp1T hCmp1F)

/-- Placement-generic `AbiCallOk` for `std::__1::__sort4` on 16-byte slices with an inlined
    unsigned lexicographical comparator over `SliceBytesReader`. -/
theorem libcxx_std_sort4_pod16_lex_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (a0 a1 a2 a3 : Pod16)
    (sort3Sym : String := stdSort3Pod16LexSym)
    {atom : CodeAtom}
    (hMatch : isStdSort4Pod16LexAtomFor atom sort3Sym = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hWeak : pl.isUndefWeakTarget (.sym sort3Sym true) = false)
    (hSort3 : ∀ x0 x1 x2 : Pod16,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort3Sym) (stdSort3Pod16LexSpec reader x0 x1 x2)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stdSort4Pod16LexSpec reader a0 a1 a2 a3).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_sort4_pod16_lex_fnSpecAt reader a0 a1 a2 a3 sort3Sym hMatch hCode hVen hWeak hSort3)

end

end VerifiedLibraries.Libcxx.Sort
