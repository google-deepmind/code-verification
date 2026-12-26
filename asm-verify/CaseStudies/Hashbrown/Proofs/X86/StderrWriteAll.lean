/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.Base

import CaseStudies.Hashbrown.Generated.X86.HbStderrCerts
import ProofLib.X86.Program.Link
import ProofLib.X86.Program.Tiers
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V5.MidProg.Rules
import ProofLib.Core.V5.MidProg.Tactics

/-!
# ProofLib V5 Proof of `std::io::Write::write_all` for `Stderr` (`CaseStudies.Hashbrown.Proofs.X86.StderrWriteAll`)

Proves the 9-instruction `Stderr::write_all` forwarding wrapper
(`_RNvXso_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StderrNtB7_5Write9write_all`):
stores `self` (`rdi`) into an 8-byte stack slot, calls `(&Stderr)::write_all`
(`_RNvXsp_NtNtCsiaXzZB6mOEP_3std2io5stdioRNtB5_6StderrNtB7_5Write9write_all`) via GOT with
`(&slot, bufPtr, bufLen)`, and returns its result verbatim.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded GotSlotFrozen)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbStderrCerts
open scoped X86.SepNotation

public section

/-- Generic V4 contract for `(&Stderr)::write_all` parameterized by the caller's resource
    transformation `P → Q` over `(bufPtr, bufLen)`. The `selfRef` slot (`rdi`) is framed
    transparently as read-only or preserved bytes by the caller. -/
@[expose] def stderrRefWriteAllV4Spec (selfRef bufPtr bufLen : BitVec 64)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp) : V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 r, .int .w64 p, .int .w64 n, _, _, _] =>
      ⌜r = selfRef ∧ p = bufPtr ∧ n = bufLen⌝ ∗ P
    | _ => ⌜False⌝
  post := fun _ rets =>
    ∃ₛ ret : BitVec 64, ⌜rets = [.int .w64 ret]⌝ ∗ Q ret

/-- Generic V4 contract for `Stderr::write_all(self, bufPtr, bufLen)` forwarding to
    `(&Stderr)::write_all(&selfSlot, bufPtr, bufLen)`. -/
@[expose] def stderrWriteAllV4Spec (selfPtr bufPtr bufLen : BitVec 64)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp) : V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 s, .int .w64 p, .int .w64 n, _, _, _] =>
      ⌜s = selfPtr ∧ p = bufPtr ∧ n = bufLen⌝ ∗ P
    | _ => ⌜False⌝
  post := fun _ rets =>
    ∃ₛ ret : BitVec 64, ⌜rets = [.int .w64 ret]⌝ ∗ Q ret

/-- ABI `FnSpec` for `Stderr::write_all`. -/
@[expose] def stderrWriteAllFnSpec (selfPtr bufPtr bufLen : BitVec 64)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 2048
  tls := tls
  spec := stderrWriteAllV4Spec selfPtr bufPtr bufLen P Q

set_option maxRecDepth 4000 in
/-- Whole-atom ProofLib V5 proof of `Stderr::write_all`. -/
theorem stderrWriteAll_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (selfPtr bufPtr bufLen : BitVec 64) (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp)
    (calleeStackNeed : Nat) (hStack : calleeStackNeed + 32 ≤ 2048)
    (hCode : ctx ⊢ CodeAtomLoaded stderrWriteAllAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRefDef : pl.isUndefWeakTarget (.sym stderrRefWriteAllSym false) = false)
    (hRefGot : ctx ⊢ GotSlotFrozen pl (.sym stderrRefWriteAllSym false))
    (hRef : ∀ selfRef : BitVec 64,
      FnSpecAt runCfg (pl.symAddr stderrRefWriteAllSym) ctx
        { cc := sysv6Cc
          stackNeed := calleeStackNeed
          tls := tls
          spec := stderrRefWriteAllV4Spec selfRef bufPtr bufLen
            (X86.ptsTo selfRef .full (AsmCore.leBytes64 selfPtr) ∗ P)
            (fun ret => X86.ptsTo selfRef .full (AsmCore.leBytes64 selfPtr) ∗ Q ret) }) :
    FnSpecAt runCfg (pl.atomAddr stderrWriteAllAtom.id) ctx
      (stderrWriteAllFnSpec selfPtr bufPtr bufLen P Q tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr stderrWriteAllAtom.id
        else pl.symAddr stderrRefWriteAllSym
      calls := fun s cId sp =>
        s = 1 ∧ cId = ccSysv6 ∧ ∃ selfRef : BitVec 64,
          sp = stderrRefWriteAllV4Spec selfRef bufPtr bufLen
            (X86.ptsTo selfRef .full (AsmCore.leBytes64 selfPtr) ∗ P)
            (fun ret => X86.ptsTo selfRef .full (AsmCore.leBytes64 selfPtr) ∗ Q ret)
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 2048 else calleeStackNeed
      tls := tls }
  let Prog : MidProg := MidProg.empty.add 0
    rNvXso_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StderrNtB7_5Write9write_allCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased Prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_cert_sysv6Cc
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, selfRef, rfl⟩
      rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_cert_sysv6Cc] at hLk; cases hLk
      exact hRef selfRef
    · exact rNvXso_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StderrNtB7_5Write9write_allLowerCert
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvXso_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StderrNtB7_5Write9write_allCert,
              List.mem_singleton] at hc
            subst hc; exact ⟨hRefDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc _ => by
            simp only [rNvXso_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StderrNtB7_5Write9write_allCert,
              List.mem_singleton] at hc
            subst hc
            have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym stderrRefWriteAllSym false)) =
                AsmCore.leBytes64 (envCtx.symAddr 1) := by
              rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
            have hG : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym stderrRefWriteAllSym false)) .discarded
                (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym stderrRefWriteAllSym false))) := hRefGot
            rw [hBytes] at hG; exact hG
          calleeStacks := fun c hc => by
            simp only [rNvXso_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StderrNtB7_5Write9write_allCert,
              List.mem_singleton] at hc
            subst hc
            simpa [env, rNvXso_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StderrNtB7_5Write9write_allCert] using hStack
          dataRefAddrs := fun _ hd => by
            simp [rNvXso_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StderrNtB7_5Write9write_allCert] at hd
          dataRefGotSlots := fun _ hd => by
            simp [rNvXso_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StderrNtB7_5Write9write_allCert] at hd
          callIndSound := fun h => by
            simp [rNvXso_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StderrNtB7_5Write9write_allCert] at h
          switchTables := fun _ hsw => by
            simp [rNvXso_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StderrNtB7_5Write9write_allCert] at hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_cert_sysv6Cc fun args => ?_
  dsimp only [stderrWriteAllV4Spec]; split
  · rename_i s p n a3 a4 a5
    refine X86.pure_sepConj_elim_left fun ⟨hs, hp, hn⟩ => ?_
    subst hs; subst hp; subst hn
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    have hAllocas : rNvXso_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StderrNtB7_5Write9write_allCert.toMidFn.fn.allocas =
        [{ size := 16, align := 8 }] := rfl
    rw [hAllocas]
    dsimp only [midAllocaRes, midAllocaResAux]
    change (P ∗ (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 16 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp]
    refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ (P ∗ X86.ptsToUninit (ab 0) 16))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    have hSplit16 : X86.ptsToUninit (ab 0) 16 =
        (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 8) := by
      rw [show (16 : Nat) = 8 + 8 from rfl, X86.ptsToUninit_add (by omega)]
    rw [hSplit16]
    prog_steps 4
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsToUninit (ab 0 + 8#64) 8 ∗ (P ∗ X86.ptsToUninit (ab 0) 8))) ?_
    refine ProofLib.V4.Tactics.wpOps_store_uninit_erased
      (A := progArch x86V4Arch .erased Prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
      (w := .w64) (a := ab 0 + 8#64) (F := P ∗ X86.ptsToUninit (ab 0) 8) rfl ?_
    change (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 s) ∗ _) ⊢ _
    prog_steps
    refine wpProgOps_call_ext (A := x86V4Arch) (P := Prog) (ext := env.toV4) (sym := 1) (cc := ccSysv6)
      (spec := stderrRefWriteAllV4Spec (ab 0 + 8#64) p n
        (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 s) ∗ P)
        (fun ret => X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 s) ∗ Q ret))
      (F := X86.ptsToUninit (ab 0) 8)
      (by simp [Prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
      ⟨rfl, rfl, ab 0 + 8#64, rfl⟩ ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [stderrRefWriteAllV4Spec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 s) ∗ P) ∗ X86.ptsToUninit (ab 0) 8)) ?_
      refine X86.sepConj_mono_left _ ?_
      exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial⟩ X86.Entails.rfl
    · intro rets
      change (_ ∗ _) ⊢ _
      dsimp only [stderrRefWriteAllV4Spec]
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
      refine X86.sepExists_elim fun ret => ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜rets = [.int .w64 ret]⌝ ∗
         (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 s) ∗ Q ret ∗ X86.ptsToUninit (ab 0) 8))) ?_
      refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
      prog_steps
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit _ _)) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
      rw [show (AsmCore.leBytes64 s).length = 8 from rfl]
      change _ ⊢ ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 16 ∗ X86.emp)) ∗ _)
      rw [X86.sepConj_emp, hSplit16]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 8) ∗ Q ret)) ?_
      refine X86.sepConj_mono ?_ ?_
      · exact X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl
      · refine X86.Entails.trans ?_ (X86.sepExists_intro _ ret)
        exact X86.pure_sepConj_intro_left rfl X86.Entails.rfl
  · exact X86.pure_elim False.elim

end

end CaseStudies.Hashbrown.X86
