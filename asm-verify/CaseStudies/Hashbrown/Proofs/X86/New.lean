/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.MapSpecs

import CaseStudies.Hashbrown.Generated.X86.HbBasicCerts
import ProofLib.X86.Program.Tiers

/-!
# ProofLib V5 Proof of `hashbrown_new` (`CaseStudies.Hashbrown.Proofs.X86.New`)

Verifies `hbNewAtom` (`mov rax, rdi; movups xmm0, [rip+tmpl+16]; movups [rdi+16], xmm0;
movups xmm0, [rip+tmpl]; movups [rdi], xmm0; ret`) directly from `hashbrown_newLowerCert`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbBasicCerts
open scoped X86.SepNotation

local macro "norm_l2_alias" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte])

public section

/-- Whole-atom ProofLib V5 proof of `hashbrown_new`. -/
theorem hbNew_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (block : BitVec 64 → Nat → X86.SepProp) (mapPtr : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded hbNewAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hTmplDef : pl.isUndefWeakTarget (.atom hbNewTemplateDataAtom.id 0) = false)
    (hTmplHi : ctx ⊢ X86.ptsTo (pl.atomAddr hbNewTemplateDataAtom.id + 16#64) .discarded
      (AsmCore.leBytes64 0#64 ++ AsmCore.leBytes64 0#64))
    (hTmplLo : ctx ⊢ X86.ptsTo (pl.atomAddr hbNewTemplateDataAtom.id) .discarded
      (AsmCore.leBytes64 (pl.atomAddr hbEmptyCtrlDataAtom.id) ++ AsmCore.leBytes64 0#64))
    (hEmptyCtrl : ctx ⊢ X86.ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded
      (List.replicate 16 Pure.TAG_EMPTY))
    (hCtrlNe : pl.atomAddr hbEmptyCtrlDataAtom.id ≠ 0#64)
    (hCtrlAl : (pl.atomAddr hbEmptyCtrlDataAtom.id).toNat % 16 = 0)
    (hCtrlBd : (pl.atomAddr hbEmptyCtrlDataAtom.id).toNat + 16 ≤ 2 ^ 64) :
    FnSpecAt runCfg (pl.atomAddr hbNewAtom.id) ctx (hbNewFnSpec block mapPtr tls) := by
  let ctrlAddr := pl.atomAddr hbEmptyCtrlDataAtom.id
  let tmplAddr := pl.atomAddr hbNewTemplateDataAtom.id
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr hbNewAtom.id
        else if s = 1 then tmplAddr + 16#64
        else tmplAddr
      calls := fun _ _ _ => False, callsInd := fun _ _ _ => False
      ctx := ctx, ctxPers := inferInstance, stackOf := fun _ => 0, tls := tls }
  let P : MidProg := MidProg.empty.add 0 hashbrown_newCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun _ _ _ _ h _ => False.elim h) lookup_sysv6Cc
      (fun envCtx hSym _ _ => hashbrown_newLowerCert (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun _ hc => by simp [hashbrown_newCert] at hc
          calleeSound := fun _ hc => by simp [hashbrown_newCert] at hc
          calleeStacks := fun _ hc => by simp [hashbrown_newCert] at hc
          dataRefAddrs := fun d hd => by
            simp only [hashbrown_newCert, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl
            · refine ⟨hTmplDef, ?_⟩
              rw [hSym]; simp [env, X86DataRefSite.effAddend, tmplAddr, X86.ObjLink.LinkPlacement.targetBase]; rfl
            · refine ⟨hTmplDef, ?_⟩
              rw [hSym]; simp [env, X86DataRefSite.effAddend, tmplAddr, X86.ObjLink.LinkPlacement.targetBase]; rfl })
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  dsimp only [hbNewV4Spec]; split
  · rename_i p a1 a2 a3 a4 a5
    have hCtxExtract : ctx ⊢
        (X86.ptsTo (tmplAddr + 16#64) .discarded (AsmCore.leBytes64 0#64 ++ AsmCore.leBytes64 0#64) ∗
         X86.ptsTo tmplAddr .discarded (AsmCore.leBytes64 ctrlAddr ++ AsmCore.leBytes64 0#64) ∗
         X86.ptsTo ctrlAddr .discarded (List.replicate 16 Pure.TAG_EMPTY)) := by
      refine X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) ?_
      refine X86.Entails.trans (X86.sepConj_mono hTmplHi (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
      exact X86.sepConj_mono_right _ (X86.sepConj_mono hTmplLo hEmptyCtrl)
    refine X86.Entails.trans (X86.sepConj_mono_left _ hCtxExtract) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜p = mapPtr ∧ mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
       (X86.ptsTo (tmplAddr + 16#64) .discarded (AsmCore.leBytes64 0#64 ++ AsmCore.leBytes64 0#64) ∗
        X86.ptsTo tmplAddr .discarded (AsmCore.leBytes64 ctrlAddr ++ AsmCore.leBytes64 0#64) ∗
        X86.ptsTo ctrlAddr .discarded (List.replicate 16 Pure.TAG_EMPTY) ∗
        X86.ptsToUninit mapPtr 32))) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hp, hNe, hAl, hBd⟩ => ?_; subst hp
    refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    have hSplit32 : X86.ptsToUninit p 32 = (X86.ptsToUninit p 16 ∗ X86.ptsToUninit (p + 16#64) 16) := by
      rw [show (32 : Nat) = 16 + 16 from rfl]; exact X86.ptsToUninit_add (by omega)
    rw [hSplit32]
    let A := progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
    prog_steps
    rw [Val.encodeLE_decodeLE .w128 (by simp [AsmCore.leBytes64, MemW.bytes]),
        Val.encodeLE_decodeLE .w128 (by simp [AsmCore.leBytes64, MemW.bytes])]
    have hJoin0 : X86.ptsTo p .full (AsmCore.leBytes64 ctrlAddr ++ AsmCore.leBytes64 0#64) =
        (X86.ptsToU64 p .full ctrlAddr ∗ X86.ptsToU64 (p + 8#64) .full 0#64) := by
      unfold X86.ptsToU64
      rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]
      simp [AsmCore.leBytes64]
    have hJoin16 : X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 0#64 ++ AsmCore.leBytes64 0#64) =
        (X86.ptsToU64 (p + 16#64) .full 0#64 ∗ X86.ptsToU64 (p + 24#64) .full 0#64) := by
      unfold X86.ptsToU64
      rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]
      simp [AsmCore.leBytes64, BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
    rw [hJoin0, hJoin16]
    let hdr : RawMapHdr := { ctrl := ctrlAddr, bucketMask := 0#64, growthLeft := 0#64, items := 0#64 }
    refine X86.pure_sepConj_intro_left rfl ?_
    unfold U64MapOwn rawMapHdrOwn TableBackingOwn
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ hdr)
    refine X86.pure_sepConj_intro_left
      ⟨hNe, hAl, hBd, SwissTableInv16_empty, RefinesAssocMap_replicate_empty 0⟩ ?_
    dsimp only [List.isEmpty, hdr]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ((X86.ptsToU64 p .full ctrlAddr ∗ X86.ptsToU64 (p + 8#64) .full 0#64 ∗
        X86.ptsToU64 (p + 16#64) .full 0#64 ∗ X86.ptsToU64 (p + 24#64) .full 0#64) ∗
       (X86.ptsTo ctrlAddr .discarded (List.replicate 16 Pure.TAG_EMPTY) ∗
        (X86.ptsTo tmplAddr .discarded (AsmCore.leBytes64 ctrlAddr ++ AsmCore.leBytes64 0#64) ∗
         X86.ptsTo (tmplAddr + 16#64) .discarded (AsmCore.leBytes64 0#64 ++ AsmCore.leBytes64 0#64))))) ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, hCtrlNe, hCtrlAl, hCtrlBd⟩ ?_
    exact X86.sepConj_elim_left _ _
  · exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.pure_elim False.elim)

end

end CaseStudies.Hashbrown.X86
