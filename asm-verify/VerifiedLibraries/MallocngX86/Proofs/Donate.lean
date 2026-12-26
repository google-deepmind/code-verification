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
public import VerifiedLibraries.MallocngX86.Proofs.Deps
public import VerifiedLibraries.MallocngX86.Proofs.PosixMemalign
public import VerifiedLibraries.MallocngX86.Proofs.HeapOps

import ProofLib.X86.Program.Tiers
import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.MallocngX86.Generated.X86.DonateCert

/-!
# ProofLib V5 Proof of `__malloc_donate` (`VerifiedLibraries.MallocngX86.Proofs.Donate`)

Verifies `malloc_donateAtom` (`__malloc_donate(char *start, char *end)`) over arbitrary
`pl : LinkPlacement` from `malloc_donateCert` (`ProofLib.X86.Program` Tier 0 `MidProg`):
for any `[start, end)` whose 16-byte-aligned interior `[a, b)` has width `< 80` bytes
(covering both `start = end` and small `< 80`-byte sub-slot intervals), `__malloc_donate`
zeroes `[start, end)` via `memset(start, 0, end - start)`, scans the 12 size classes
`sc = 47, 43, ..., 3` in `__malloc_size_classes`, and returns cleanly without invoking
`__malloc_alloc_meta` or mutating `__malloc_context`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open AtomSep (Dfrac)
open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering VerifiedLibraries.MallocngX86.Generated.X86.DonateCert
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

/-! ## 1. Closed `DonateCert` Metadata Facts -/

private theorem donateCert_stackNeed : malloc_donateCert.stackNeed = 48 := by decide
private theorem donateCert_frameSize : malloc_donateCert.frameSize = 40 := by decide
private theorem donateCert_base :
    (malloc_donateCert.callees.all fun c => !c.isGot && decide (c.ccId < 8)) = true := by decide

private theorem donateCert_callees_mem :
    ∀ c ∈ malloc_donateCert.callees,
      (c.symId = 2 ∧ c.target = .sym "memset" false ∧
        c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧ c.isTail = false) ∨
      (c.symId = 3 ∧ c.target = .sym "__malloc_alloc_meta" false ∧
        c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧ c.isTail = false) := by
  decide

private theorem donateCert_dataRefs_mem :
    ∀ d ∈ malloc_donateCert.dataRefs,
      (d.symId = 1 ∧ d.target = .sym "__malloc_size_classes" false ∧ d.effAddend = 0) ∨
      (d.symId = 4 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 80) := by
  decide

local dsimproc reduceResolveAliasD (L2.Fact.resolveAlias _ _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← Lean.Meta.withTransparency .default (Lean.Meta.whnf e))

local dsimproc reduceResolveAliasAuxD (L2.Fact.resolveAliasAux _ _ _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← Lean.Meta.withTransparency .default (Lean.Meta.whnf e))

local macro "norm_l2" : tactic =>
  `(tactic| simp only [reduceResolveAliasD, reduceResolveAliasAuxD,
    List.reverse, List.reverseAux, List.map,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte])

/-! ## 2. Contract & Aligned-Span Arithmetic -/

/-- Aligned start `a = start + ((-start) &&& 15)` computed by `__malloc_donate`. -/
@[expose] public def donateAlignStart (s : BitVec 64) : BitVec 64 :=
  s + ((-s) &&& 15#64)

/-- Aligned end `b = end &&& (-16)` computed by `__malloc_donate`. -/
@[expose] public def donateAlignEnd (e : BitVec 64) : BitVec 64 :=
  e &&& 0xfffffffffffffff0#64

/-- System V AMD64 contract for `__malloc_donate(start, end)` on small/empty intervals where the
    16-byte-aligned interior `[donateAlignStart start, donateAlignEnd end)` has width `< 80` bytes:
    zeroes `[start, end)` via `memset` and returns without allocating metadata or touching
    `__malloc_context`. -/
@[expose] public def mallocDonateSmallFnSpec (startPtr endPtr : BitVec 64)
    (stackNeed : Nat := 48) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 s :: .int .w64 e :: _ =>
          let a := donateAlignStart s
          let b := donateAlignEnd e
          ⌜s = startPtr ∧ e = endPtr ∧
            s.toNat ≤ e.toNat ∧
            (b.ule a = true ∨ (b - a).toNat < 80)⌝ ∗
          X86.ptsToUninit startPtr (endPtr.toNat - startPtr.toNat)
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.ptsTo startPtr .full (List.replicate (endPtr.toNat - startPtr.toNat) 0#8) }

private theorem pure_sep_left_elim {φ : Prop} {P Q R : X86.SepProp}
    (h : φ → (P ∗ Q) ⊢ R) : ((⌜φ⌝ ∗ P) ∗ Q) ⊢ R := by
  refine X86.Entails.trans (by sep_perm : ((⌜φ⌝ ∗ P) ∗ Q) ⊢ (⌜φ⌝ ∗ (P ∗ Q))) ?_
  exact X86.pure_sepConj_elim_left h

private theorem sizeClassUnits_donate_ge4 (k : Nat) (hk : k < 12) :
    4 ≤ Pure.sizeClassUnits (4 * k + 3) ∧ Pure.sizeClassUnits (4 * k + 3) ≤ 8191 := by
  have hfin : k = (⟨k, hk⟩ : Fin 12).val := rfl
  rw [hfin]
  generalize (⟨k, hk⟩ : Fin 12) = i
  revert i
  decide +kernel

private theorem donate_aligned_start_eq (s : BitVec 64) :
    s + BitVec.setWidth 64 ((BitVec.setWidth 32 (-s)) &&& 15#32) = donateAlignStart s := by
  unfold donateAlignStart
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h15_32 : (15#32 : BitVec 32).getLsbD i = decide (i < 4) := by
    have hfin : i = (⟨i, hi⟩ : Fin 64).val := rfl
    rw [hfin]; generalize (⟨i, hi⟩ : Fin 64) = j; revert j; decide +kernel
  have h15_64 : (15#64 : BitVec 64).getLsbD i = decide (i < 4) := by
    have hfin : i = (⟨i, hi⟩ : Fin 64).val := rfl
    rw [hfin]; generalize (⟨i, hi⟩ : Fin 64) = j; revert j; decide +kernel
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
    h15_32, h15_64]
  by_cases h4 : i < 4
  · have h32 : i < 32 := by omega
    simp [hi, h32, h4]
  · simp [h4]

private theorem donate_class_bytes_ge80 {k : Nat} (hk : k < 12) :
    let u : BitVec 16 := BitVec.ofNat 16 (Pure.sizeClassUnits (4 * k + 3))
    let stride64 : BitVec 64 := BitVec.signExtend 64 ((BitVec.setWidth 32 u + 1#32) <<< 4)
    80 ≤ stride64.toNat ∧ stride64.toNat ≤ 131072 := by
  have hfin : k = (⟨k, hk⟩ : Fin 12).val := rfl
  rw [hfin]
  generalize (⟨k, hk⟩ : Fin 12) = i
  revert i
  decide +kernel

/-! ## 3. Cert-Backed Proof of `__malloc_donate` on Small/Empty Intervals -/

private theorem donate_aligned_start_eq' (s : BitVec 64) :
    BitVec.zeroExtend W.w64.bits (BitVec.truncate W.w32.bits (-s) &&& 15#32) + s = donateAlignStart s := by
  rw [BitVec.add_comm]
  exact donate_aligned_start_eq s

set_option maxRecDepth 4096 in
private theorem donate_small_scan_loop {runCfg : X86.RunCfg} {P : MidProg}
    {pl : LinkPlacement} {env : ProofLib.X86.Program.X86EnvCtx} {ab : AllocaId → BitVec 64}
    {postDonate : List Val → X86.SepProp} {R : X86.SepProp}
    {a b : BitVec 64}
    (hSmall : b.ule a = true ∨ (b - a).toNat < 80)
    (hExit : ∀ retVal, R ⊢ postDonate [retVal]) :
    ∀ (k : Nat), k ≤ 12 → ∀ (v0 v1 : Val),
      let r13 : BitVec 64 := if k = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (4 * k - 1)
      (RODataAtomLoaded malloc_size_classesAtom pl ∗ R) ⊢
      wpBlockTerm
        (progArch x86V4Arch LeakModel.erased P env.toV4 env.callCfg fun o _ => runCfg.onExit o)
        LeakModel.erased env.toV4 env.callCfg malloc_donateCert.l2Fn ab
        postDonate postDonate (fun o _ => runCfg.onExit o) 4
        [v0, v1, Val.int W.w64 a, Val.int W.w64 b, Val.int W.w64 r13,
         Val.int W.w64 (pl.atomAddr malloc_size_classesAtomId)] := by
  intro k
  induction k with
  | zero =>
    intro _ v0 v1
    dsimp only
    simp only [↓reduceIte]
    prog_steps
    norm_l2
    simp only [show ((BitVec.truncate W.w32.bits 0xffffffffffffffff#64 &&&
        BitVec.truncate W.w32.bits 0xffffffffffffffff#64 == 0#32) ||
        (BitVec.truncate W.w32.bits 0xffffffffffffffff#64 &&&
          BitVec.truncate W.w32.bits 0xffffffffffffffff#64).slt 0#32) = true by decide, ↓reduceIte]
    prog_steps
    exact X86.Entails.trans (X86.sepConj_elim_right _ _) (hExit _)
  | succ k' ih =>
    intro hkLe v0 v1
    dsimp only
    simp only [show ¬(k' + 1 = 0) from Nat.succ_ne_zero k', ↓reduceIte]
    have hScEq : 4 * (k' + 1) - 1 = 4 * k' + 3 := by omega
    rw [hScEq]
    prog_steps
    norm_l2
    have hGt0 : ((BitVec.truncate W.w32.bits (BitVec.ofNat 64 (4 * k' + 3)) &&&
        BitVec.truncate W.w32.bits (BitVec.ofNat 64 (4 * k' + 3)) == 0#32) ||
        (BitVec.truncate W.w32.bits (BitVec.ofNat 64 (4 * k' + 3)) &&&
          BitVec.truncate W.w32.bits (BitVec.ofNat 64 (4 * k' + 3))).slt 0#32) = false := by
      have hk12 : k' < 12 := by omega
      have hfin : k' = (⟨k', hk12⟩ : Fin 12).val := rfl
      rw [hfin]; generalize (⟨k', hk12⟩ : Fin 12) = i; revert i; decide +kernel
    simp only [hGt0, Bool.false_eq_true, ↓reduceIte]
    prog_steps
    by_cases hLe : b.ule a = true
    · simp only [hLe, ↓reduceIte]
      prog_steps
      exact X86.Entails.trans (X86.sepConj_elim_right _ _) (hExit _)
    · have hLt80 : (b - a).toNat < 80 := by
        rcases hSmall with h | h
        · exact absurd h hLe
        · exact h
      have hNotLe : b.ule a = false := Bool.eq_false_iff.mpr hLe
      simp only [hNotLe, Bool.false_eq_true, ↓reduceIte]
      have hScLt48 : 4 * k' + 3 < 48 := by omega
      have hRoDup :
          (RODataAtomLoaded malloc_size_classesAtom pl ∗ R) ⊢
          (X86.ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (4 * k' + 3)))
              .discarded (BitVec.ofNat 16 (Pure.sizeClassUnits (4 * k' + 3))) ∗
            (RODataAtomLoaded malloc_size_classesAtom pl ∗ R)) := by
        exact X86.Entails.trans
          (X86.Entails.of_eq (X86.pers_dup_left (RODataAtomLoaded malloc_size_classesAtom pl) R))
          (X86.sepConj_mono_left _ (rodata_size_classes_u16 pl hScLt48))
      refine X86.Entails.trans hRoDup ?_
      have hAddrEq :
          pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (4 * k' + 3) * 2#64 =
          pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (4 * k' + 3)) := by
        congr 1; bv_omega
      rw [← hAddrEq]
      dsimp only [X86.ptsToU16]
      prog_steps
      have hStrideGe :
          let u : BitVec 16 := BitVec.ofNat 16 (Pure.sizeClassUnits (4 * k' + 3))
          (b - a).ult (BitVec.signExtend W.w64.bits ((BitVec.zeroExtend W.w32.bits u + 1#32) <<< 4)) = true := by
        dsimp only
        rcases donate_class_bytes_ge80 (k := k') (by omega) with ⟨h80, _⟩
        rw [BitVec.ult]
        exact decide_eq_true (by
          change (b - a).toNat < (BitVec.signExtend 64 ((BitVec.setWidth 32 _ + 1#32) <<< 4)).toNat
          omega)
      simp only [hStrideGe, ↓reduceIte]
      prog_steps_block
      have hNextR13 :
          BitVec.ofNat 64 (4 * k' + 3) - 4#64 =
          if k' = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (4 * k' - 1) := by
        cases k' with
        | zero => decide
        | succ k'' =>
          simp only [show ¬(k'' + 1 = 0) from Nat.succ_ne_zero k'', ↓reduceIte]
          rw [show 4 * (k'' + 1) + 3 = (4 * (k'' + 1) - 1) + 4 by omega, BitVec.ofNat_add]
          bv_omega
      rw [hNextR13]
      exact X86.Entails.trans (X86.sepConj_elim_right _ _) (ih (by omega) _ _)

set_option maxRecDepth 4096 in
/-- Verified `__malloc_donate(start, end)` on small/empty intervals (`b ≤ a` or `b - a < 80`):
    zeroes `[start, end)` via `memset` and exits the 12-class loop cleanly without invoking
    `__malloc_alloc_meta`. -/
public theorem malloc_donate_small_fnSpecAt {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {startPtr endPtr : BitVec 64}
    (hNoExt : ∀ addr, runCfg.prog.externAt? addr = none)
    (hCode : ctx ⊢ CodeAtomLoaded malloc_donateAtom pl)
    (hRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hSymSc : pl.symAddr "__malloc_size_classes" = pl.atomAddr malloc_size_classesAtomId)
    (hMemsetDef : pl.isUndefWeakTarget (.sym "memset" false) = false)
    (hAllocMetaDef : pl.isUndefWeakTarget (.sym "__malloc_alloc_meta" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hMemset : FnSpecAt runCfg (pl.symAddr "memset") ctx
      (memsetUninitFnSpec startPtr 0#8 (endPtr.toNat - startPtr.toNat))) :
    FnSpecAt runCfg (pl.atomAddr malloc_donateAtomId) ctx
      (mallocDonateSmallFnSpec startPtr endPtr 48) := by
  let sn := 48
  refine fnSpecAt_of_sysv6_len6 rfl ?_
  let cert : X86AtomCert := { malloc_donateCert with stackNeed := sn }
  have hCertOk : checkX86AtomCert cert .erased = true :=
    checkX86AtomCert_mono_stackNeed malloc_donateCert_ok (by rw [donateCert_stackNeed]; omega)
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr malloc_donateAtomId
        else if s = 1 then pl.symAddr "__malloc_size_classes"
        else if s = 2 then pl.symAddr "memset"
        else if s = 3 then pl.symAddr "__malloc_alloc_meta"
        else pl.symAddr "__malloc_context" + 80#64
      calls := fun s cId sp =>
        cId = ccSysv6 ∧ s = 2 ∧
        sp = (memsetUninitFnSpec startPtr 0#8 (endPtr.toNat - startPtr.toNat)).spec
      callsInd := fun _ _ _ => False
      ctx := ctx
      ctxPers := inferInstance
      stackOf := fun s =>
        if s = 0 then sn
        else 0
      tls := none }
  let P : MidProg := MidProg.empty.add 0 cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_sysv6Cc (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, rfl⟩
      rw [show env.callConvs = x86CallConvTable from rfl, lookup_sysv6Cc] at hLk
      cases hLk
      exact hMemset
    · exact x86LowerCert_of_check lookup_sysv6Cc hCertOk (calleeStack := env.stackOf)
        { codeLoaded := hCode
          noExtern := hNoExt
          calleeAddrs := fun c hc => by
            rcases donateCert_callees_mem c hc with ⟨hId, hTgt, hOff, _⟩ | ⟨hId, hTgt, hOff, _⟩
            · rw [hTgt, hOff]
              exact ⟨hMemsetDef, by rw [hSym, hId]; simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
            · rw [hTgt, hOff]
              exact ⟨hAllocMetaDef, by rw [hSym, hId]; simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeStacks := fun c hc => by
            rcases donateCert_callees_mem c hc with ⟨hId, _, _, hTail⟩ | ⟨hId, _, _, hTail⟩ <;>
            · dsimp only [cert]; rw [hTail, hId, donateCert_frameSize]; simp [env, sn]; try omega
          dataRefAddrs := fun d hd => by
            rcases donateCert_dataRefs_mem d hd with ⟨hId, hTgt, hOff⟩ | ⟨hId, hTgt, hOff⟩
            · rw [hTgt, hOff]
              exact ⟨hScDef, by rw [hSym, hId]; simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
            · rw [hTgt, hOff]
              exact ⟨hCtxDef, by
                rw [hSym, hId]
                simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩ }
        donateCert_base
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  dsimp only [mallocDonateSmallFnSpec]
  rw [X86.sepConj_comm, X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun hArgsLen => ?_
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hArgsLen
  cases a0 with
  | int w0 s =>
    cases w0 with
    | w64 =>
      cases a1 with
      | int w1 e =>
        cases w1 with
        | w64 =>
          rw [X86.sepConj_assoc]
          refine X86.pure_sepConj_elim_left fun hPre => ?_
          rcases hPre with ⟨rfl, rfl, hLe, hSmall⟩
          refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
          dsimp only [cert, X86AtomCert.toMidFn]
          prog_steps
          refine wpProgOps_call_ext (A := x86V4Arch) (ext := env.toV4) (P := P)
            (sym := 2) (cc := ccSysv6)
            (spec := (memsetUninitFnSpec s 0#8 (e.toNat - s.toNat)).spec)
            (F := env.ctx)
            (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty])
            ⟨rfl, rfl, rfl⟩ ?_ (fun msRets => ?_)
          · change _ ⊢ (_ ∗ _)
            dsimp only [memsetUninitFnSpec, envGetList, envGet]
            norm_l2
            refine X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ?_ X86.Entails.rfl)
            refine ⟨trivial, rfl, ?_, ?_⟩
            · exact BitVec.toNat_sub_of_le (x := e) (y := s) hLe
            · have heLt : e.toNat < 2 ^ 64 := e.isLt; omega
          · change (_ ∗ _) ⊢ _
            dsimp only [memsetUninitFnSpec, envGetList, envGet]
            norm_l2
            refine pure_sep_left_elim fun hMs => ?_
            subst hMs
            prog_steps_block 2
            rw [donate_aligned_start_eq']
            have hScBase :
                (progArch x86V4Arch LeakModel.erased P env.toV4 env.callCfg fun o _ => runCfg.onExit o).symAddr env.toV4 1 =
                  pl.atomAddr malloc_size_classesAtomId := by
              change pl.symAddr "__malloc_size_classes" = _
              rw [hSymSc]
            rw [hScBase]
            refine X86.Entails.trans (X86.sepConj_mono_right _ hRodata) ?_
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗
                X86.ptsTo s .full (List.replicate (e.toNat - s.toNat) 0#8))) ?_
            exact donate_small_scan_loop (pl := pl) (env := env) hSmall (fun _ => X86.Entails.rfl)
              12 (Nat.le_refl 12) _ _
        | _ => exact X86.pure_sepConj_elim_left False.elim
      | _ => exact X86.pure_sepConj_elim_left False.elim
    | _ => exact X86.pure_sepConj_elim_left False.elim
  | _ => exact X86.pure_sepConj_elim_left False.elim

end VerifiedLibraries.MallocngX86
