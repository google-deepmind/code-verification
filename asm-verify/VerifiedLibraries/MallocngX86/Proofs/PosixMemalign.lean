/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Lowering.Cert
public import VerifiedLibraries.MallocngX86.Proofs.Spec

import ProofLib.X86.Program.Tiers
import VerifiedLibraries.MallocngX86.Generated.X86.PosixMemalignCert

/-!
# ProofLib V5 Proof of `posix_memalign` (`VerifiedLibraries.MallocngX86.Proofs.PosixMemalign`)

Verifies `posix_memalignAtom` over arbitrary `pl : LinkPlacement` from `posix_memalignCert`
(`ProofLib.X86.Program` Tier 0 `MidProg`), proving `posixMemalignFnSpec` (valid alignment
`8 ≤ align` delegating to `aligned_alloc`, storing the returned pointer into `*res`, and
returning `0#64`), polymorphic over `aligned_alloc`'s `stackNeed`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering VerifiedLibraries.MallocngX86.Generated.X86.PosixMemalignCert
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

private theorem checkInsnStream_with_stackNeed (cert : X86AtomCert) (s : Nat) (lm : LeakModel)
    (cc : CallConv X86Loc) (curOff : BitVec 64) (m : SymLocs) (depth : Nat) (fs : X86FrameState)
    (remOps : List Op) (term : Term) (stream : List (List (BitVec 8) × BitVec 64)) :
    checkInsnStream { cert with stackNeed := s } lm cc curOff m depth fs remOps term stream =
      checkInsnStream cert lm cc curOff m depth fs remOps term stream := by
  induction stream generalizing curOff m depth fs remOps with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨_, _⟩; unfold checkInsnStream
      have hF : (fun a b c d e => checkInsnStream { cert with stackNeed := s } lm cc a b c d e term rest) =
          (fun a b c d e => checkInsnStream cert lm cc a b c d e term rest) := by
        funext a b c d e; exact ih a b c d e
      rw [hF]; rfl

private theorem checkZipIdx_congr {α β : Type} {f g : α → Nat → β → Bool}
    (h : ∀ a idx b, f a idx b = g a idx b) :
    ∀ idx xs ys, ProofLib.V4.L1.ListForall2.checkZipIdx f idx xs ys =
      ProofLib.V4.L1.ListForall2.checkZipIdx g idx xs ys
  | _, [], [] | _, [], _ :: _ | _, _ :: _, [] => rfl
  | idx, x :: xs, y :: ys => by
      simp only [ProofLib.V4.L1.ListForall2.checkZipIdx, h, checkZipIdx_congr h (idx + 1) xs ys]

public section

/-- `checkX86AtomCert` is monotone in `cert.stackNeed` (raise stack budget without re-running `decide`). -/
theorem checkX86AtomCert_mono_stackNeed {cert : X86AtomCert} {lm : LeakModel} {s : Nat}
    (hChk : checkX86AtomCert cert lm = true) (hle : cert.stackNeed ≤ s) :
    checkX86AtomCert { cert with stackNeed := s } lm = true := by
  unfold checkX86AtomCert ProofLib.V4.L1.checkL0L1 at hChk ⊢
  simp only [Bool.and_eq_true] at hChk ⊢
  refine ⟨?_, ?_⟩
  · have hHdr := hChk.1; dsimp only [x86AtomCheckData, checkX86AtomCertHeader] at hHdr ⊢
    cases hcc : x86CertCallConvTable.lookup cert.ccId with
    | none => simp [hcc] at hHdr
    | some _ =>
        simp only [hcc, Bool.and_eq_true, decide_eq_true_eq] at hHdr ⊢
        rcases hHdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, Nat.le_trans h4 hle⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  · rw [checkZipIdx_congr (g := fun mb idx blk => (x86AtomCheckData cert lm).checkBlock cert.machCfg cert.l1Fn idx mb blk)
      (fun _ _ _ => by dsimp only [x86AtomCheckData, checkX86Block]; cases x86CertCallConvTable.lookup cert.ccId with
        | none => rfl | some _ => simp only [checkInsnStream_with_stackNeed]; rfl)]
    exact hChk.2

private theorem posix_memalignCert_stackNeed_eq : posix_memalignCert.stackNeed = 16 := rfl

private theorem posix_memalignCert_frameSize_eq : posix_memalignCert.frameSize = 8 := rfl

private theorem posix_memalignCert_dataRefs_eq : posix_memalignCert.dataRefs = [] := rfl

private theorem posix_memalignCert_base :
    (posix_memalignCert.callees.all fun c => !c.isGot && decide (c.ccId < 8)) = true := by decide

private theorem posix_memalignCert_callees_mem :
    ∀ c ∈ posix_memalignCert.callees,
      (c.symId = 1 ∧ c.target = .sym "aligned_alloc" false ∧
        c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧ c.isTail = false) ∨
      (c.symId = 2 ∧ c.target = .sym "___errno_location" false ∧
        c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧ c.isTail = false) := by
  decide

/-- Any `sysv6Cc` `FnSpecAt` receives exactly 6 arguments from `readCallConvArgs sysv6Cc rb`. -/
theorem fnSpecAt_of_sysv6_len6 {cfg : X86.RunCfg} {addr : BitVec 64} {ctx : X86.SepProp}
    {s : FnSpec} (hcc : s.cc = sysv6Cc)
    (h : FnSpecAt cfg addr ctx
      { s with spec := { s.spec with pre := fun args => ⌜args.length = 6⌝ ∗ s.spec.pre args } }) :
    FnSpecAt cfg addr ctx s := by
  intro rb retAddr cap hAlign hdf hcap
  have h1 := h rb retAddr cap hAlign hdf hcap
  dsimp only at h1
  have hlen : (readCallConvArgs s.cc rb).length = 6 := by rw [hcc]; rfl
  exact X86.Reaches.mono_pre
    (X86.Entails.trans (X86.pure_sepConj_intro_left hlen X86.Entails.rfl) (by sep_perm)) h1

/-- Full ProofLib V5 proof of `posix_memalign(res, align, len)` on valid alignment (`8 ≤ align`):
    delegates to `aligned_alloc(align, len)`, writes the non-null returned pointer into `*res`,
    and returns `0#64`. -/
theorem posix_memalign_fnSpecAt {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx]
    {heap : Nat → Nat → X86.SepProp} {block : BitVec 64 → Nat → X86.SepProp}
    (resPtr : BitVec 64) (physAvail slotsAvail alignedStackNeed : Nat)
    (maxReq : Nat := Pure.MAX_MALLOC_REQ)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCode : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hAlignedDef : pl.isUndefWeakTarget (.sym "aligned_alloc" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hAligned : FnSpecAt runCfg (pl.symAddr "aligned_alloc") ctx
      (alignedAllocFnSpec heap block physAvail slotsAvail alignedStackNeed maxReq)) :
    FnSpecAt runCfg (pl.atomAddr posix_memalignAtomId) ctx
      (posixMemalignFnSpec heap block resPtr physAvail slotsAvail (alignedStackNeed + 16) maxReq) := by
  refine fnSpecAt_of_sysv6_len6 rfl ?_
  let sn := alignedStackNeed + 16
  let cert : X86AtomCert := { posix_memalignCert with stackNeed := sn }
  have hCertOk : checkX86AtomCert cert .erased = true :=
    checkX86AtomCert_mono_stackNeed posix_memalignCert_ok (by rw [posix_memalignCert_stackNeed_eq]; omega)
  let alignedSpec := (alignedAllocFnSpec heap block physAvail slotsAvail alignedStackNeed maxReq).spec
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr posix_memalignAtomId
        else if s = 1 then pl.symAddr "aligned_alloc"
        else pl.symAddr "___errno_location"
      calls := fun s cId sp => s = 1 ∧ cId = ccSysv6 ∧ sp = alignedSpec
      callsInd := fun _ _ _ => False
      ctx := ctx
      ctxPers := inferInstance
      stackOf := fun s => if s = 0 then sn else if s = 1 then alignedStackNeed else 0
      tls := none }
  let P : MidProg := MidProg.empty.add 0 cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_sysv6Cc (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, rfl⟩
      rw [show env.callConvs = x86CallConvTable from rfl, lookup_sysv6Cc] at hLk
      cases hLk
      exact hAligned
    · exact x86LowerCert_of_check lookup_sysv6Cc hCertOk (calleeStack := env.stackOf)
        { codeLoaded := hCode
          noExtern := hNoExt
          calleeAddrs := fun c hc => by
            rcases posix_memalignCert_callees_mem c hc with ⟨hId, hTgt, hOff, _⟩ | ⟨hId, hTgt, hOff, _⟩
            · rw [hTgt, hOff]; exact ⟨hAlignedDef, by rw [hSym, hId]; simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
            · rw [hTgt, hOff]; exact ⟨hErrnoDef, by rw [hSym, hId]; simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeStacks := fun c hc => by
            rcases posix_memalignCert_callees_mem c hc with ⟨hId, _, _, hTail⟩ | ⟨hId, _, _, hTail⟩
            · dsimp only [cert]; rw [hTail, hId, posix_memalignCert_frameSize_eq]; simp [env, sn]
            · dsimp only [cert]; rw [hTail, hId, posix_memalignCert_frameSize_eq]; simp [env, sn]
          dataRefAddrs := fun _ hd => by
            change _ ∈ posix_memalignCert.dataRefs at hd
            rw [posix_memalignCert_dataRefs_eq] at hd
            cases hd }
        posix_memalignCert_base
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  dsimp only [posixMemalignFnSpec]
  refine X86.pure_sepConj_elim_left fun hArgsLen => ?_
  refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
  split
  · rename_i res alignBv lenBv rest
    rcases rest with _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _⟩⟩⟩⟩ <;> simp at hArgsLen
    refine X86.pure_sepConj_elim_left fun hPre => ?_
    rcases hPre with ⟨hResEq, hAlign8, hPow2, hAlignLe, hLen1, hReqMax, hPhys, hSlots⟩
    subst hResEq
    rw [X86.sepExists_sepConj_left]
    refine X86.sepExists_elim fun oldVal => ?_
    dsimp only [cert, X86AtomCert.toMidFn]
    prog_steps
    split
    · rename_i hLe7
      exfalso
      have hUle : alignBv.toNat ≤ 7 := by
        simpa [BitVec.ule, W.bits] using hLe7
      omega
    · prog_steps
      refine wpProgOps_call_ext (A := x86V4Arch) (ext := env.toV4) (P := P)
        (sym := 1) (cc := ccSysv6) (spec := alignedSpec)
        (F := X86.ptsToU64 res .full oldVal)
        (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty])
        ⟨rfl, rfl, rfl⟩ ?_ (fun rets => ?_)
      · change _ ⊢ (_ ∗ _)
        dsimp only [alignedSpec, alignedAllocFnSpec, envGetList, envGet,
          List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (heap physAvail slotsAvail ∗ X86.ptsToU64 res .full oldVal)) ?_
        exact X86.sepConj_mono_left _
          (X86.pure_sepConj_intro_left ⟨hPow2, hAlignLe, hLen1, hReqMax, hPhys, hSlots⟩
            X86.Entails.rfl)
      · change (_ ∗ _) ⊢ _
        dsimp only [alignedSpec, alignedAllocFnSpec, envGetList, envGet,
          L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.reverse, List.reverseAux, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        rcases rets with _ | ⟨r0, _ | ⟨_, _⟩⟩
        · exact X86.pure_sepConj_elim_left False.elim
        · cases r0 with
          | int wr ptr =>
            cases wr with
            | w64 =>
              rw [X86.sepConj_assoc]
              refine X86.pure_sepConj_elim_left fun hPtr => ?_
              rcases hPtr with ⟨hPtrNe, hPtrAlign, hPtr16, hPtrVa, hPtr64⟩
              prog_steps
              have hNe0 : (ptr &&& ptr == 0#64) = false := by
                simp [BitVec.and_self, hPtrNe]
              simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
              prog_steps
              dsimp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
                List.getD, List.getElem?_cons_zero, Option.getD_some]
              refine X86.pure_sepConj_intro_left rfl ?_
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ ptr)
              refine X86.pure_sepConj_intro_left
                ⟨hPtrNe, hPtrAlign, hPtr16, hPtrVa, hPtr64⟩ ?_
              dsimp only [X86.ptsToU64]
              sep_perm
            | w8 | w16 | w32 =>
              change (⌜False⌝ ∗ _) ⊢ _; exact X86.pure_sepConj_elim_left False.elim
          | _ =>
            change (⌜False⌝ ∗ _) ⊢ _; exact X86.pure_sepConj_elim_left False.elim
        · cases r0 with
          | int w _ => cases w <;> exact X86.pure_sepConj_elim_left False.elim
          | _ => exact X86.pure_sepConj_elim_left False.elim
  · exact X86.pure_elim False.elim

end

end VerifiedLibraries.MallocngX86
